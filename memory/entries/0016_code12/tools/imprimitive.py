"""Inspect the sum of the period-7 and period-13 factor subcodes."""
from geometry import *
from itertools import combinations
from collections import Counter
import sys
m,A,*_=geom('code.json','Z');C=cols(A,7);cnt=Counter()
for wt in range(1,5):
    for Q in combinations(range(49),wt):
        h=0
        for q in Q:h^=C[q]
        if all((h>>(7*r)&127) in (0,127) for r in range(3)):
            cnt[wt,h]+=1
print('period-7 minority supports of weight <=4 with constant group syndrome',dict(cnt))
# If the set is empty, any weight <=64 in the sum of the two periodic subcodes must have period 13:
# on fibre f each minority bit in its period-7 constituent forces at least 13 full positions in the distance to period 13.
