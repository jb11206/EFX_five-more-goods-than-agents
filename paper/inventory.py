#!/usr/bin/env python3
"""Regenerate the inventory figure (optional). Run from the TeX directory."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
fonts = Path('/usr/share/fonts/truetype/liberation')
if fonts.is_dir():
    for name, variant in [('Text','Regular'),('Math','Italic')]:
        pdfmetrics.registerFont(TTFont(name,str(fonts/('LiberationSerif-'+variant+'.ttf'))))
    text, math = 'Text', 'Math'
else:
    text, math = 'Times-Roman', 'Times-Italic'
c=canvas.Canvas('Core-packets.pdf',pagesize=(420,82),pageCompression=1,invariant=1,initialFontName=text)
c.setTitle('Two disjoint groupings of the same eight goods')
c.setAuthor('')
ink='#17293C'; grey='#47596C'
cols=['#EDF4F9','#F5F0E9','#F4F4F4','#E7F2EF']
def centre(label,x,y,ty=text,pt=10,col=ink):
    c.setFillColor(HexColor(col));c.setFont(ty,pt);c.drawCentredString(x,y,label)
def edge(lo,hi,ty,label,above):
    x=68+lo*43.5;y=45 if above else 17
    width=43.5*(hi-lo)-4
    c.setFillColor(HexColor(cols[ty]));c.setStrokeColor(HexColor('#8CA0AC'));c.setLineWidth(.55)
    c.roundRect(x,y,width,20,2,stroke=1,fill=1)
    centre(label,x+.5*width,y+24 if above else y-12,text,9.7,grey)
    for j in range(lo,hi):
        centre('abxyzghu'[j],68+(j+.5)*43.5-2,y+6.5,math,12)
        if j>lo:
            c.setStrokeColor(HexColor('#B3BFC7'));c.setLineWidth(.4)
            c.line(68+j*43.5-2,y+3.5,68+j*43.5-2,y+16.5)
for lo,hi,cc,lab in [(0,2,0,'pair P'),(2,5,1,'triple T'),(5,6,2,'spare'),(6,8,3,'pair M')]:edge(lo,hi,cc,lab,True)
for lo,hi,cc,lab in [(0,3,0,'P with x'),(3,6,1,'g with y and z'),(6,8,3,'pair M')]:edge(lo,hi,cc,lab,False)
centre("Original",30,51.5,text,10.6)
centre("Reassigned",30,23.5,text,10.6)
c.save()
