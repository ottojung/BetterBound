from collections import defaultdict
class Pl:
    def __init__(s,d): s.d={k:v for k,v in d.items() if v}
    def __add__(a,b):
        b=c(b); r=defaultdict(int)
        for x in (a.d,b.d):
            for k,v in x.items(): r[k]+=v
        return Pl(r)
    __radd__=__add__
    def __mul__(a,b):
        b=c(b); r=defaultdict(int)
        for k,v in a.d.items():
            for K,V in b.d.items(): r[k[0]+K[0],k[1]+K[1]]+=v*V
        return Pl(r)
    __rmul__=__mul__
def c(x): return x if isinstance(x,Pl) else Pl({(0,0):x})
n=Pl({(1,0):1}); L=Pl({(0,1):1})
def cost(k,w): return k*(23+3*c(k)+2*c(w))+2*c(k)+12
def rest(K,o,u): return cost(o,K)+cost(o+K,3)+cost(o+K,0)+cost(o,2)+2*(o+K)+u+o+60
def each(K,o,u,w,j,k): return 2*rest(K,o,u)+2*((4*(o+K)+2*o+2)*(c(w)+j*(o+K)))+(4*(o+K)+2*o+2)*(o+K)*k
def wide(o,k): return 3+k*(o+5)
def wider(o,k,k2): return wide(o,k)+8+k2*(o+16)
def sumCost(o,u,k,k2): return k*each(5,o,u,3,0,k)+k2*each(16,o,u,wide(o,k)+8,0,k2)+2*(cost(3,wide(o,k))+2*cost(8,wide(o,k)+3)+2*(wide(o,k)+11))+200
def once(w): return 2*w+30
def nxt(w,l): return 9*once(w)+(w+cost(4,w)+l+30)
def tryCost(n,o,u,l,k,k2):
    w=wider(o,k,k2); return sumCost(o,u,k,k2)+2*(3*once(w)+n*nxt(w,l)+(4*w+cost(30,w)+50)+30)
o=L+1;l=L+1;u=L+4
T=tryCost(n,o,u,l,n+8,n+3)+tryCost(n,o,u,l,34*n+541,10*n+156)+2*(cost(2,l)+cost(8,l)+4*L+200)
ml=max(k[1] for k in T.d); 
css=[[T.d.get((i,j),0) for i in range(1+max(a for a,b in T.d if b==j))] for j in range(ml+1)]
print(css)
m=1000
from math import factorial,log2
def pm(d): return m*(2*m+1) if d==2 else (m if d==1 else 1)
Lx=log2(68*2000+1200)
print(sum(v*pm(k[0])*Lx**k[1] for k,v in T.d.items())/2/1e12)
