from model import *
def nxt(F,t,b):
    if b<3: return F[(t,b+1)]
    (x,y)=F[(t,0)]
    sh=lambda f:(f[0]+f[2],f[1],f[2])
    return (sh(x),sh(y))
def ev(f,j,a): return f[0]+f[1]*j+f[2]*a
def families(r):
    F=posforms(r); out=[]
    for t in range(blocks(r)):
        for b in range(4):
            (x1,y1)=F[(t,b)]; (x2,y2)=nxt(F,t,b)
            if x1!=x2: 
                assert y1==y2; continue
            d=ev(y2,3,1)-ev(y1,3,1); sign=1 if d>0 else -1
            lo,hi=(y1,y2) if sign>0 else (y2,y1)
            # conditions alpha*a+beta>=0 ; beta = (c0, cj, ccx, ccy)
            conds=[(x1[2],(x1[0]-1,x1[1],-1,0)),      # X-cx-1>=0
                   (-lo[2],(-lo[0],-lo[1],0,1)),      # cy-lo>=0
                   (hi[2],(hi[0]-1,hi[1],0,-1))]      # hi-cy-1>=0
            out.append(dict(t=t,b=b,sign=sign,conds=conds))
    return out
def count(fm,j,M,cx,cy):
    A=(M+3-fm['b'])//4
    L=0;U=A
    for al,(c0,cj,ccx,ccy) in fm['conds']:
        beta=c0+cj*j+ccx*cx+ccy*cy
        assert al!=0
        if al>0: L=max(L,-(beta//al))
        else: U=min(U,beta//(-al)+1)
    return max(0,U-L)
def H(r,j,cx,cy,fams):
    k=4*j+r
    return sum(f['sign']*count(f,j,k,cx,cy) for f in fams)
if __name__=="__main__":
    for r in (1,2,3):
        fams=families(r)
        for j in range(0,7):
            k=4*j+r; P=pos(k,period(k)); B=3*k+6
            area=0
            for cx in range(-B,B):
                for cy in range(-B,B):
                    w=wind(k,P,(cx,cy)); assert w==H(r,j,cx,cy,fams),(r,j,cx,cy,w); assert w>=0
                    area+= w!=0
            print(r,j,area,[48*j*j+8*j+1,28*j*j+10*j+2,48*j*j+40*j+8][r-1])
        print(len(fams),fams[:2])
