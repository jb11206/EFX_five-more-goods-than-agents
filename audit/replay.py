#!/usr/bin/env python3
"""Run from the package root: lake env python3 audit/replay.py
Python 3.9+; no additional Python packages. Uses the locked dependency builds.
Every project module is compiled in a new directory, without project objects.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "1c2b10a86a3d90d4c7f0ab5ac509e2e3b7b8da31a60584075394df3d2c252e29",
    "lake-manifest.json": "5adf1503e3646bcf18c502d2df2703b13941bb513a74ef74ce3d70321ab51b27",
    "audit/sources.sha256": "e931efda06a69ce25d4ea7493f5addf605c9db3e09d26d8f161c877d7facc89b",
    "audit/LiteralAudit.lean": "4018f69067945ef48519012fca38a2d315fd2abfa024c426512be964b366321d",
    "audit/LiteralCorollary.lean": "c56b1673da65e255d98bb637c81e3c2d8f853c052cab6d7b7bf87993ee83c6f5",
}
GOALS = {"EFXNPlusFive.excess_five", "LiteralAudit.exact_test", "LiteralAudit.allocated",
         "LiteralAudit.at_most", "LiteralAudit.deletion_regression"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT_FILE = "EFXNPlusFive.lean"

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def source(name, expected):
    data = (ROOT / name).read_bytes().replace(b"\r\n", b"\n")
    require(sha(data) == expected, "Source fingerprint mismatch: " + name)
    return data

def command(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    require(not result.returncode, f"Failed: {args}\n{result.stdout}")
    return result.stdout.strip()

def replay(tmp, args):
    start = time.monotonic()
    env = os.environ.copy()
    files = {f: source(f, pin) for f, pin in PINS.items()}
    packages = json.loads(files["lake-manifest.json"])["packages"]
    root = Path(command(["lean", "--print-prefix"], ROOT, env)).resolve()
    exe = ".exe" if os.name == "nt" else ""
    lean = root / "bin" / ("lean" + exe)
    version = command([lean, "--version"], ROOT, env)
    require("4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,
            "Incorrect Lean toolchain: " + version)
    print(version, flush=True)
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    allowed, revisions = set(), {}
    for pkg in packages:
        name = pkg["name"]
        repo = ROOT / ".lake" / "packages" / name
        head = command(["git", "rev-parse", "HEAD"], repo, env)
        require(head == pkg["rev"], f"Wrong revision in {name}: {head}")
        command(["git", "diff", "--quiet", "HEAD", "--"], repo, env)
        revisions[name] = head
        allowed.add((repo / ".lake/build/lib/lean").resolve())
    libs = [p for p in paths if p in allowed]
    require(set(libs) == allowed, "Run via lake env python3 audit/replay.py after fetching dependencies")
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp] + libs))
    env["LEAN_NUM_THREADS"] = "1"
    print("Dependency revisions checked:", len(revisions), "Mathlib:", revisions["mathlib"], flush=True)

    (tmp / "EFXNPlusFive").mkdir()
    graph, depth = {}, {}
    for line in files["audit/sources.sha256"].decode().splitlines():
        pin, name = line.split("  ")
        require(re.fullmatch(r"EFXNPlusFive(?:/\w+)?\.lean", name) and name not in graph, name)
        data = source(name, pin)
        (tmp / name).write_bytes(data)
        imports = re.findall(rb"(?m)^\s*(?:public\s+)?import\s+(EFXNPlusFive\.\w+)", data)
        graph[name] = {mod.decode().replace(".", "/") + ".lean" for mod in imports}
    def visit(f, n):
        if n <= depth.get(f, 0):
            return
        require(n <= len(graph), "Cyclic import")
        depth[f] = n
        for dep in graph[f]:
            visit(dep, n + 1)
    visit(ROOT_FILE, 1)
    require(len(depth) == len(graph) == 622, "Unexpected project closure")
    print("Fresh project modules:", len(graph), "workers:", args.jobs, flush=True)

    def build(name, expected_deps, client=False):
        deps = command([lean, "--deps", name], tmp, env).splitlines()
        local = set()
        for dep in deps:
            d = Path(dep).resolve()
            require(d.is_file(), "Missing dependency, fetch the Mathlib cache first: " + dep)
            if d.is_relative_to(tmp):
                local.add(d.relative_to(tmp).with_suffix(".lean").as_posix())
            else:
                require(d.is_relative_to(root / "lib/lean") or any(d.is_relative_to(p) for p in libs),
                        "Dependency outside the isolated build: " + dep)
        require(local == expected_deps, f"Unexpected imports for {name}: {local}")
        obj = Path(name).with_suffix(".olean").as_posix()
        log = command([lean, "--trust=0", "-j1", "-o", obj, name], tmp, env)
        require("sorryAx" not in log and "uses 'sorry'" not in log, f"Placeholder in {name}")
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        for theorem, raw in reports:
            used = {a.strip() for a in raw.split(",") if a.strip()}
            require(used <= AXIOMS, f"Unexpected axioms for {theorem}: {used}")
        if client:
            print(log, flush=True)
        return obj, sha((tmp / obj).read_bytes()), [t for t, _ in reports]

    pending = sorted(graph, key=lambda f: (-depth[f], f))
    running, objects, ready = {}, {}, set()
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            while len(running) < args.jobs:
                f = next((n for n in pending if graph[n] <= ready), None)
                if f is None:
                    break
                pending.remove(f)
                running[pool.submit(build, f, graph[f])] = f
            require(running, "No ready module")
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                obj, digest, _ = job.result()
                objects[obj] = digest
                ready.add(running.pop(job))
                if len(ready) % 25 == 0 or len(ready) in (1, len(graph)):
                    print(f"Compiled {len(ready)}/{len(graph)}", flush=True)
    clients = set()
    for name, dep in [("LiteralAudit.lean", ROOT_FILE), ("LiteralCorollary.lean", "LiteralAudit.lean")]:
        (tmp / name).write_bytes(files["audit/" + name])
        _, _, checked = build(name, {dep}, True)
        clients.update(checked)
    require(clients == GOALS, f"Unexpected client report: {clients}")
    if args.fresh:
        print("Replaying the literal client and its imports in an empty Lean kernel...", flush=True)
        print(command([root / "bin" / ("leanchecker" + exe), "--fresh", "-v", "LiteralAudit"], tmp, env))
    obj_list = "".join(f"{objects[k]}  {k}\n" for k in sorted(objects))
    return {"compiler": version, "revisions": revisions, "modules": len(ready),
            "source_manifest_sha256": PINS["audit/sources.sha256"],
            "object_manifest_sha256": sha(obj_list.encode()),
            "script_sha256": sha(Path(__file__).read_bytes()), "checks": sorted(clients),
            "permitted_axioms": sorted(AXIOMS), "fresh_kernel": args.fresh,
            "seconds": round(time.monotonic() - start, 1)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="concurrent single-threaded Lean jobs")
    parser.add_argument("--fresh", action="store_true", help="also run bundled leanchecker --fresh")
    parser.add_argument("--receipt", type=Path, help="optional new JSON file for the success report")
    args = parser.parse_args()
    require(args.jobs > 0, "--jobs must be positive")
    require(not args.receipt or not args.receipt.exists(), "Receipt path already exists")
    with tempfile.TemporaryDirectory(prefix="efx-check-") as folder:
        result = replay(Path(folder).resolve(), args)
    report = json.dumps(result, indent=2, sort_keys=True)
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8") as out:
            out.write(report + "\n")
    print("PASS\n" + report)

if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError) as exc:
        sys.exit("Replay failed: " + str(exc))
