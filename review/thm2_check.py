from fractions import Fraction as F
W=3232819590
assert W==2*3*5*7**3*11*13**4
for b in [(1183,1617,1690),(1274,1365,1859)]:
    x,y,z=b; assert x*y*z==W; print(b, x*y+y*z+x*z)
print("1479^3",1479**3, 1479**3>W, 1478**3<W)
print("0.0020555W", F(20555,10**7)*W, F(20555,10**7)*W>6644911)
for r,c in [(F(12599,10000),2),(F(14422,10000),3),(F(15874,10000),4)]:
    print(c, r, r**3, r**3<c)
mu=F(6644911,W)
# exact-ish: chain of claims
a=3*F(12599,10000)/1479; print("m=2:",float(a),a>F(25555,10**7))
a=3*F(14422,10000)/1479-F(20555,10**7); print("m=3:",float(a),a>F(86,10**5), F(86,10**5)>F(2,3000))
a=3*F(15874,10000)/1479-F(20555,10**7); print("m>=4:",float(a),a>F(115,10**5))
print("half surface q=1009:", W+1009*6644911)
# direct: check (*) with true mu_3(W/m) for all m | W, q=1000 boundary, using exact enumeration
def divs(n):
    d=[1]
    for p,e in [(2,1),(3,1),(5,1),(7,3),(11,1),(13,4)]:
        if n% p: continue
    return d
