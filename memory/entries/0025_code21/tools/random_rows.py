"""Export row coordinates for the randomized four-exception upper search."""
import json,sys
p,sector,out=sys.argv[1:4]; c=json.load(open(p)); h=c['hx' if sector=='Z' else 'hz']; opp=c['hz' if sector=='Z' else 'hx']
assert len(h)==356 and c['n']==1068
with open(out,'w') as f:
 print(c['n'],len(h),len(opp),file=f)
 for row in h+opp:print(len(row),*row,file=f)
