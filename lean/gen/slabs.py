from fams import *
def rows(r,j):
    k=4*j+r; P=pos(k,period(k)); B=3*k+6; R={}
    for cy in range(-B,B):
        xs=[cx for cx in range(-B,B) if wind(k,P,(cx,cy))!=0]
        if xs:
            assert xs==list(range(xs[0],xs[-1]+1)); R[cy]=(xs[0],xs[-1]+1)
    return R
def slabs_at(r,j):
    R=rows(r,j); out=[]
    for cy in sorted(R):
        if out and out[-1][1]==cy and out[-1][2:]==list(R[cy]): out[-1][1]=cy+1
        else: out.append([cy,cy+1,*R[cy]])
    return out
def slabs(r):
    S={j:slabs_at(r,j) for j in range(3,7)}
    n=len(S[3]); assert all(len(S[j])==n for j in S),[len(S[j]) for j in S]
    res=[]
    for i in range(n):
        sl=[]
        for q in range(4):
            c1=S[4][i][q]-S[3][i][q]; c0=S[3][i][q]-3*c1
            assert all(S[j][i][q]==c0+c1*j for j in S)
            sl.append((c0,c1))
        res.append(sl)
    return res
def inreg(sl,j,cx,cy):
    e=lambda p:p[0]+p[1]*j
    return any(e(s[0])<=cy<e(s[1]) and e(s[2])<=cx<e(s[3]) for s in sl)
if __name__=="__main__":
    for r in (1,2,3):
        sl=slabs(r); print(r,sl)
        fams=families(r)
        for j in range(0,9):
            k=4*j+r; B=3*k+6
            bad=[(cx,cy) for cx in range(-B,B) for cy in range(-B,B) if (H(r,j,cx,cy,fams)!=0)!=inreg(sl,j,cx,cy)]
            print(' j',j,'bad',len(bad))
