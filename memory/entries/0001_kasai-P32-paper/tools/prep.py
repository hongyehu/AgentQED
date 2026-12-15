from geometry import *
import struct
for s in ['X','Z']:
 qi,raw=load(s)
 with open('grid'+s,'wb') as o:
  def dump(r): o.write(struct.pack('='+str(len(r))+'H',*r))
  for a,b,d,t in itertools.product(range(8),range(8),range(8),range(32)):
   q=qi[a*64+b*8+d]
   l=(t+raw[q][0][1])%32
   dump([32*q+l,32*b+(l-raw[q][2][1])%32,256+32*d+(l-raw[q][1][1])%32])
  for row in c['hz' if s=='Z' else 'hx']: dump(row)
