import itertools, json
DX=[1,0,-1,0]; DY=[0,1,0,-1]
def period(k): return 4*k if k%2 else 2*k
def pos(k,S):
    x=y=0; P=[(0,0)]
    for s in range(S):
        l=s%k+1; x+=l*DX[s%4]; y+=l*DY[s%4]; P.append((x,y))
    return P
def wind(k,P,c):
    cx,cy=c; w=0
    for s in range(period(k)):
        (x1,y1),(x2,y2)=P[s],P[s+1]
        if x1>cx and min(y1,y2)<=cy<max(y1,y2): w+= 1 if y1<y2 else -1
    return w
def fit(f):  # f(j,a)-> int ; affine c0 + cj*j + ca*a
    c0=f(4,1); cj=f(5,1)-c0; ca=f(4,2)-c0; c0-=4*cj+ca
    for j in range(1,7):
        for a in range(0,j+1):
            try: v=f(j,a)
            except IndexError: continue
            assert v==c0+cj*j+ca*a,(j,a)
    return (c0,cj,ca)
def blocks(r): return 4 if r%2 else 2
def posforms(r):
    F={}
    for t in range(blocks(r)):
        for b in range(4):
            def g(j,a,i): 
                k=4*j+r; P=pos(k,period(k)); m=4*a+b
                if m>k: raise IndexError
                return P[t*k+m][i]
            F[(t,b)]=(fit(lambda j,a:g(j,a,0)),fit(lambda j,a:g(j,a,1)))
    return F
if __name__=="__main__":
    for r in (1,2,3):
        print(r,posforms(r))
