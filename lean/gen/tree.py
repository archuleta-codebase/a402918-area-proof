from fams import *
import z3, sys
u,v,j=z3.Ints('u v j')
def aff(t): return t[0]+t[1]*u+t[2]*v+t[3]*j
def sub(a,b): return tuple(p-q for p,q in zip(a,b))
def famforms(r,e,f):
    out=[]
    for fm in families(r):
        k_c=r  # k=4j+r ; A=(k+3-b)//4 = j + (r+3-b)//4
        A=((r+3-fm['b'])//4,0,0,1)
        Ls=[(0,0,0,0)];Us=[A]
        for al,(c0,cj,ccx,ccy) in fm['conds']:
            # beta = c0+cj*j+ccx*(2u+e)+ccy*(2v+f); divide by |al|=2
            assert abs(al)==2 and cj%2==0
            const=c0+ccx*e+ccy*f
            q=(const//2, ccx, ccy, cj//2)   # floor(beta/2)
            if al>0: Ls.append(tuple(-t for t in q))
            else: Us.append((q[0]+1,q[1],q[2],q[3]))
        out.append((fm['sign'],Ls,Us))
    return out
class T:
    def __init__(s): s.s=z3.Solver(); s.s.add(j>=0); s.leaves=0; s.q=0
    def implied(s,cond):
        s.q+=1; s.s.push(); s.s.add(z3.Not(cond)); r=s.s.check()==z3.unsat; s.s.pop(); return r
    def best(s,items,ismax):
        for a in items:
            if all(a==b or s.implied(aff(a)>=aff(b) if ismax else aff(a)<=aff(b)) for b in items): return a,None
        for a in items:
            for b in items:
                if a!=b and not s.implied(aff(a)<=aff(b)) and not s.implied(aff(b)<=aff(a)):
                    return None,(a,b)
        raise Exception
    def build(s,fams):
        if s.s.check()==z3.unsat: return ('absurd',)
        for sg,Ls,Us in fams:
            lo,pr=s.best(Ls,True)
            if lo is None: return s.split(pr,fams)
            hi,pr=s.best(Us,False)
            if hi is None: return s.split(pr,fams)
            if not s.implied(aff(hi)<=aff(lo)) and not s.implied(aff(lo)<=aff(hi)):
                return s.split((hi,lo),fams)
        vals=[]
        for sg,Ls,Us in fams:
            lo,_=s.best(Ls,True); hi,_=s.best(Us,False)
            vals.append((0,0,0,0) if s.implied(aff(hi)<=aff(lo)) else sub(hi,lo))
        s.leaves+=1
        return ('leaf',vals)
    def split(s,pr,fams):
        a,b=pr; d=sub(b,a)  # a<=b  <=> 0<=d
        s.s.push(); s.s.add(aff(a)<=aff(b)); t1=s.build(fams); s.s.pop()
        s.s.push(); s.s.add(aff(a)>aff(b)); t2=s.build(fams); s.s.pop()
        return ('split',d,t1,t2)
def order(fams):
    return fams
if __name__=="__main__":
    for r in (2,1,3):
        for e in (0,1):
            for f in (0,1):
                t=T(); tr=t.build(famforms(r,e,f)); print(r,e,f,'leaves',t.leaves,'queries',t.q); sys.stdout.flush()
