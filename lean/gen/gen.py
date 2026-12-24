from slabs import *
def lin(c0,terms):
    # terms: list of (coef, name)
    s=str(c0)
    for c,n in terms:
        if c==0: continue
        s+= (" + " if c>0 else " - ")+ (f"{abs(c)}*{n}")
    return "("+s+")"
def posexpr(f): return lin(f[0],[(f[1],"(j:ℤ)"),(f[2],"((M/4 : ℕ) : ℤ)")])
def countparts(fm,Mname):
    A=f"(((({Mname} + {3-fm['b']})/4 : ℕ)) : ℤ)"
    Ls=[];Us=[]
    for al,(c0,cj,ccx,ccy) in fm['conds']:
        beta=lin(c0,[(cj,"(j:ℤ)"),(ccx,"x"),(ccy,"y")])
        if al>0: Ls.append(f"(-({beta} / {al}))")
        else: Us.append(f"({beta} / {-al} + 1)")
    return A,Ls,Us
def countexpr(fm,Mname):
    A,Ls,Us=countparts(fm,Mname)
    return f"cnt {A} [{', '.join(Ls)}] [{', '.join(Us)}]"
HEAD='''import Mathlib
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

/-- Length of step `s` (steps are numbered from 0): the lengths repeat 1, 2, ..., k. -/
def len (k s : ℕ) : ℤ := ((s % k : ℕ) : ℤ) + 1
/-- Heading of step `s`: east, north, west, south, repeating (a left turn after every step). -/
def dx (s : ℕ) : ℤ := if s % 4 = 0 then 1 else if s % 4 = 2 then -1 else 0
def dy (s : ℕ) : ℤ := if s % 4 = 1 then 1 else if s % 4 = 3 then -1 else 0
/-- Position after `s` steps, starting at the origin. -/
def px (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | s+1 => px k s + len k s * dx s
def py (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | s+1 => py k s + len k s * dy s
/-- Contribution of step `s` to the winding number about the unit square with lower left
corner `(x, y)`: a ray from the centre of the square to the right crosses the step. -/
def crossing (k : ℕ) (x y : ℤ) (s : ℕ) : ℤ :=
  if x < px k s ∧ px k s = px k (s+1) ∧ min (py k s) (py k (s+1)) ≤ y ∧ y < max (py k s) (py k (s+1))
  then (if py k s < py k (s+1) then 1 else -1) else 0
/-- Number of steps until the walk closes: `4k` for odd `k`, `2k` for `k ≡ 2 (mod 4)`. -/
def period (k : ℕ) : ℕ := if k % 2 = 1 then 4*k else 2*k
/-- Winding number of the closed walk about the unit square with lower left corner `c`. -/
def wind (k : ℕ) (c : ℤ × ℤ) : ℤ := ∑ s ∈ Finset.range (period k), crossing k c.1 c.2 s

theorem len_block (k t M s : ℕ) (h : M < k) (hs : s = t*k+M) : len k s = (M:ℤ)+1 := by
  subst hs; unfold len; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]

/-- Number of integers `a` with `0 ≤ a < A`, `l ≤ a` for all `l ∈ L`, and `a < u` for all `u ∈ U`
(as a closed form). -/
def cnt (A : ℤ) (L U : List ℤ) : ℤ := max 0 (U.foldl min A - L.foldl max 0)
def ok (A : ℤ) (L U : List ℤ) : Prop := (∀ l ∈ L, l ≤ A) ∧ (∀ u ∈ U, A < u)
instance (A : ℤ) (L U : List ℤ) : Decidable (ok A L U) := by unfold ok; infer_instance

theorem foldl_max_le (L : List ℤ) : ∀ (b A : ℤ), L.foldl max b ≤ A ↔ b ≤ A ∧ ∀ l ∈ L, l ≤ A := by
  induction L with
  | nil => intro b A; simp
  | cons a L ih => intro b A; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, max_le_iff]; tauto
theorem lt_foldl_min (U : List ℤ) : ∀ (b A : ℤ), A < U.foldl min b ↔ A < b ∧ ∀ u ∈ U, A < u := by
  induction U with
  | nil => intro b A; simp
  | cons a U ih => intro b A; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, lt_min_iff]; tauto
theorem foldl_min_succ (U : List ℤ) : ∀ (b : ℤ), U.foldl min (b+1) = U.foldl min b ∨ (U.foldl min (b+1) = b+1 ∧ U.foldl min b = b) := by
  induction U with
  | nil => intro b; simp
  | cons a U ih =>
    intro b; simp only [List.foldl_cons]
    rcases le_or_gt a b with h | h
    · left; rw [min_eq_right (by omega), min_eq_right h]
    · rw [min_eq_left (by omega : b + 1 ≤ a), min_eq_left (by omega : b ≤ a)]; exact ih b
theorem cnt_zero (L U : List ℤ) : cnt 0 L U = 0 := by
  unfold cnt
  have h1 : U.foldl min 0 ≤ 0 := by
    by_contra h; push Not at h; have := (lt_foldl_min U 0 0).1 h; omega
  have h2 : 0 ≤ L.foldl max 0 := by
    by_contra h; push Not at h
    have := (foldl_max_le L 0 (-1)).1 (by omega); omega
  omega
theorem cnt_succ (A : ℤ) (hA : 0 ≤ A) (L U : List ℤ) :
    cnt (A+1) L U = cnt A L U + (if ok A L U then 1 else 0) := by
  unfold cnt ok
  have hL := foldl_max_le L 0 A
  have hU := lt_foldl_min U (A+1) A
  have hm := foldl_min_succ U A
  have h3 : U.foldl min A ≤ A := by
    by_contra h; push Not at h; have := (lt_foldl_min U A A).1 h; omega
  have h4 : U.foldl min (A+1) ≤ A + 1 := by
    by_contra h; push Not at h; have := (lt_foldl_min U (A+1) (A+1)).1 h; omega
  have h5 : 0 ≤ L.foldl max 0 := by
    by_contra h; push Not at h
    have := (foldl_max_le L 0 (-1)).1 (by omega); omega
  by_cases hl : ∀ l ∈ L, l ≤ A
  · by_cases hu : ∀ u ∈ U, A < u
    · rw [if_pos (show _ ∧ _ from ⟨hl, hu⟩)]
      have a1 := hL.2 ⟨hA, hl⟩
      have a2 := hU.2 ⟨by omega, hu⟩
      rcases hm with h | ⟨h, h'⟩ <;> omega
    · rw [if_neg (fun h => hu h.2)]
      have a2 : ¬ (A < U.foldl min (A+1)) := fun h => hu (hU.1 h).2
      rcases hm with h | ⟨h, h'⟩ <;> omega
  · rw [if_neg (fun h => hl h.1)]
    have a1 : ¬ (L.foldl max 0 ≤ A) := fun h => hl (hL.1 h).2
    rcases hm with h | ⟨h, h'⟩ <;> omega

theorem card_rect (x0 x1 y0 y1 : ℤ) (m n : ℕ) (hx : x1 = x0 + m) (hy : y1 = y0 + n) :
    ((Finset.Ico x0 x1) ×ˢ (Finset.Ico y0 y1)).card = m*n := by
  subst hx hy; simp
'''
def stepcases(r,t,fams):
    acc=["p1.1","p1.2.1","p1.2.2.1","p1.2.2.2"]; acc2=[a.replace("p1","p2") for a in acc]
    fs=[f for f in fams if f['t']==t]
    o="    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with h4 | h4 | h4 | h4\n"
    for b in range(4):
        o+=f"    · obtain ⟨e1, e2⟩ := {acc[b]} h4\n      obtain ⟨e3, e4⟩ := {acc2[(b+1)%4]} (by omega)\n      clear p1 p2 ih\n"
        for f in fs:
            c=3-f['b']
            if f['b']==b:
                o+=f"      rw [show ((((M + 1 + {c})/4 : ℕ)) : ℤ) = ((((M + {c})/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]\n"
            else:
                o+=f"      rw [show ((((M + 1 + {c})/4 : ℕ)) : ℤ) = ((((M + {c})/4 : ℕ)) : ℤ) by omega]\n"
        o+="      unfold crossing\n      try unfold ok\n      rw [e1, e2, e3, e4]\n      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]\n      split_ifs <;> omega\n"
    return o
DEPTH=3
SUBS={}
def gen_r(r):
    F=posforms(r); fams=families(r); nb=blocks(r); out=[]
    P=out.append
    for t in range(nb):
        body=" ∧\n    ".join(f"(M % 4 = {b} → px k s = {posexpr(F[(t,b)][0])} ∧ py k s = {posexpr(F[(t,b)][1])})" for b in range(4))
        P(f"theorem pos_{r}_{t} (j k : ℕ) (hk : k = 4*j+{r}) : ∀ M s : ℕ, M ≤ k → s = {t}*k+M →\n    {body} := by")
        P("  intro M")
        P("  induction M with")
        if t==0:
            P("  | zero => intro s _ hs; have h0 : s = 0 := by omega\n            subst h0; simp [px, py]")
        else:
            P(f"  | zero => intro s _ hs; have h := pos_{r}_{t-1} j k hk k s le_rfl (by omega); omega")
        P(f"""  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨{t}*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have hl := len_block k {t} M s' (by omega) (by omega)
    have ex : px k (s'+1) = px k s' + len k s' * dx s' := rfl
    have ey : py k (s'+1) = py k s' + len k s' * dy s' := rfl
    rw [hl] at ex ey
    unfold dx at ex; unfold dy at ey
    split_ifs at ex ey <;> omega
""")
    # winding partial sums
    Hn=[]
    for t in range(nb):
        fs=[f for f in fams if f['t']==t]
        for f in fs:
            P(f"def C_{r}_{t}_{f['b']} (j M : ℕ) (x y : ℤ) : ℤ :=\n  {countexpr(f,'M')}\n")
        expr=" + ".join(f"({f['sign']}) * C_{r}_{t}_{f['b']} j M x y" for f in fs)
        P(f"def H_{r}_{t} (j M : ℕ) (x y : ℤ) : ℤ :=\n  {expr}\n")
        prev=" + ".join([f"H_{r}_{u} j (4*j+{r}) x y" for u in range(t)]) or "0"
        P(f"theorem wind_{r}_{t} (j k : ℕ) (hk : k = 4*j+{r}) (x y : ℤ) : ∀ M s : ℕ, M ≤ k → s = {t}*k+M →\n    ∑ i ∈ Finset.range s, crossing k x y i = {prev} + H_{r}_{t} j M x y := by")
        P("  intro M")
        P("  induction M with")
        if t==0:
            P(f"  | zero => intro s _ hs; have h0 : s = 0 := by omega\n            subst h0; simp [H_{r}_0, {', '.join(f"C_{r}_{t}_{f['b']}" for f in fs)}, cnt_zero]")
        else:
            P(f"  | zero => intro s _ hs; have h := wind_{r}_{t-1} j k hk x y k s le_rfl (by omega)\n            rw [h]; subst hk; simp [H_{r}_{t}, {', '.join(f"C_{r}_{t}_{f['b']}" for f in fs)}, cnt_zero]")
        P(f"""  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨{t}*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have p1 := pos_{r}_{t} j k hk M s' (by omega) (by omega)
    have p2 := pos_{r}_{t} j k hk (M+1) (s'+1) (by omega) (by omega)
    rw [Finset.sum_range_succ, ih]
    unfold H_{r}_{t} CNAMES
STEPCASES""".replace("STEPCASES",stepcases(r,t,fams)).replace("CNAMES"," ".join(f"C_{r}_{t}_{f['b']}" for f in fs)))
    tot=" + ".join(f"H_{r}_{u} j (4*j+{r}) x y" for u in range(nb))
    P(f"def W_{r} (j : ℕ) (x y : ℤ) : ℤ := {tot}\n")
    P(f"""theorem wind_eq_{r} (j : ℕ) (c : ℤ × ℤ) : wind (4*j+{r}) c = W_{r} j c.1 c.2 := by
  have h := wind_{r}_{nb-1} j (4*j+{r}) rfl c.1 c.2 (4*j+{r}) (period (4*j+{r})) le_rfl (by unfold period; split_ifs <;> omega)
  unfold wind W_{r}; rw [h]
""")
    sl=slabs(r)
    e=lambda p:lin(p[0],[(p[1],"(j:ℤ)")])
    reg=" ∨\n    ".join(f"({e(s[0])} ≤ y ∧ y < {e(s[1])} ∧ {e(s[2])} ≤ x ∧ x < {e(s[3])})" for s in sl)
    P(f"def Reg_{r} (j : ℕ) (x y : ℤ) : Prop :=\n    {reg}\n")
    import tree
    def a3(t): return lin(t[0],[(t[1],"u"),(t[2],"v"),(t[3],"(j:ℤ)")])
    cn=[f"C_{r}_{f['t']}_{f['b']}" for f in fams]
    for e in (0,1):
        for f in (0,1):
            T=tree.T(); tr=T.build(tree.famforms(r,e,f))
            P(f"theorem region_{r}_{e}{f} (j : ℕ) (u v : ℤ) : W_{r} j (2*u+{e}) (2*v+{f}) ≠ 0 ↔ Reg_{r} j (2*u+{e}) (2*v+{f}) := by")
            P(f"  unfold W_{r} Reg_{r} {' '.join(f'H_{r}_{u}' for u in range(nb))}")
            cnt=[0]; subs=[]
            goal=f"W_{r} j (2*u+{e}) (2*v+{f}) ≠ 0 ↔ Reg_{r} j (2*u+{e}) (2*v+{f})"
            unf=f"  unfold W_{r} Reg_{r} {' '.join(f'H_{r}_{u}' for u in range(nb))}"
            def emit(t,ind,P,depth,hyps):
                if t[0]=='absurd': P(ind+"exfalso; omega"); return
                if t[0]=='leaf':
                    for nm,val in zip(cn,t[1]):
                        P(ind+f"have : {nm} j (4*j+{r}) (2*u+{e}) (2*v+{f}) = {a3(val)} := by")
                        P(ind+f"  unfold {nm}; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega")
                    P(ind+"omega"); return
                if depth==DEPTH:
                    n=len(subs); L=[]
                    L.append(f"theorem region_{r}_{e}{f}_s{n} (j : ℕ) (u v : ℤ) "+" ".join(f"({h} : {p})" for h,p in hyps)+f" :\n    {goal} := by")
                    L.append(unf)
                    subs.append(L)
                    emit(t,"  ",L.append,depth+1,hyps)
                    P(ind+f"exact region_{r}_{e}{f}_s{n} j u v "+" ".join(h for h,p in hyps)); return
                cnt[0]+=1; h=f"h{cnt[0]}"; prop=f"0 ≤ {a3(t[1])}"
                P(ind+f"by_cases {h} : {prop}")
                P(ind+"·"); emit(t[2],ind+"  ",P,depth+1,hyps+[(h,prop)])
                P(ind+"·"); emit(t[3],ind+"  ",P,depth+1,hyps+[(h,"¬ "+prop)])
            emit(tr,"  ",P,0,[])
            SUBS[(r,e,f)]=subs
            P("")
    P(f"""theorem region_{r} (j : ℕ) (x y : ℤ) : W_{r} j x y ≠ 0 ↔ Reg_{r} j x y := by
  obtain ⟨u, hu⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, y = 2*v+0 ∨ y = 2*v+1 := ⟨y/2, by omega⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact region_{r}_00 j u v
  · exact region_{r}_01 j u v
  · exact region_{r}_10 j u v
  · exact region_{r}_11 j u v
""")
    # ---- counting the region
    FORM={1:"48*J^2 + 8*J + 1",2:"28*J^2 + 10*J + 2",3:"48*J^2 + 40*J + 8"}[r]
    if r in (1,2):
        jn="(i+1)"; sh=1; var="i"
    else:
        jn="j"; sh=0; var="j"
    def ez(p):   # integer expression at j = jn
        return lin(p[0],[(p[1],f"(({jn} : ℕ) : ℤ)")])
    def nat(c0,c1):  # natural c0 + c1*j with j=var+sh
        c0=c0+c1*sh; assert c0>=0 and c1>=0,(c0,c1)
        return f"({c0} + {c1}*{var})"
    fin=[f"((Finset.Ico {ez(s[2])} {ez(s[3])}) ×ˢ (Finset.Ico {ez(s[0])} {ez(s[1])}))" for s in sl]
    def un(l): return l[0] if len(l)==1 else f"({l[0]} ∪ {un(l[1:])})"
    P(f"theorem ncard_{r} ({var} : ℕ) : {{c : ℤ × ℤ | wind (4*{jn}+{r}) c ≠ 0}}.ncard = {FORM.replace('J',jn)} := by")
    P(f"  have hset : {{c : ℤ × ℤ | wind (4*{jn}+{r}) c ≠ 0}} = ↑({un(fin)} : Finset (ℤ × ℤ)) := by")
    P(f"    ext ⟨x, y⟩")
    P(f"    simp only [Set.mem_setOf_eq, wind_eq_{r}, region_{r}, Reg_{r}, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]")
    P(f"    omega")
    P(f"  rw [hset, Set.ncard_coe_finset]")
    for q in range(len(fin)-1):
        P(f"  rw [Finset.card_union_of_disjoint (by")
        P(f"    rw [Finset.disjoint_left]; rintro ⟨x, y⟩")
        P(f"    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]")
    for s in sl:
        m=nat(s[3][0]-s[2][0],s[3][1]-s[2][1]); n=nat(s[1][0]-s[0][0],s[1][1]-s[0][1])
        P(f"  rw [card_rect _ _ _ _ {m} {n} (by push_cast; omega) (by push_cast; omega)]")
    P("  ring\n")
    if r==2:
        P("""theorem ncard_2_zero : {c : ℤ × ℤ | wind (4*0+2) c ≠ 0}.ncard = 2 := by
  have hset : {c : ℤ × ℤ | wind (4*0+2) c ≠ 0} = {((0:ℤ), (0:ℤ)), ((0:ℤ), (1:ℤ))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_2, region_2, Reg_2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [hset, Set.ncard_pair (by simp)]
""")
    if r==1:
        P("""theorem ncard_1_zero : {c : ℤ × ℤ | wind (4*0+1) c ≠ 0}.ncard = 1 := by
  have hset : {c : ℤ × ℤ | wind (4*0+1) c ≠ 0} = {((0:ℤ), (0:ℤ))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_1, region_1, Reg_1, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [hset, Set.ncard_singleton]
""")
    return "\n".join(out)
MAIN = """import A402918.Case1
import A402918.Case2
import A402918.Case3
namespace A402918

/-- The walk is back at the origin, heading east, after `period k` steps. -/
theorem closes (k : ℕ) (hk : ¬ 4 ∣ k) :
    px k (period k) = 0 ∧ py k (period k) = 0 ∧ period k % 4 = 0 ∧ period k % k = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 4*j+1 ∨ k = 4*j+2 ∨ k = 4*j+3 := ⟨k/4, by omega⟩
  have hp : period k % k = 0 := by unfold period; split_ifs <;> simp
  rcases hj with rfl | rfl | rfl
  · have h := pos_1_3 j (4*j+1) rfl (4*j+1) (period (4*j+1)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+1) = 4*(4*j+1) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega
  · have h := pos_2_1 j (4*j+2) rfl (4*j+2) (period (4*j+2)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+2) = 2*(4*j+2) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega
  · have h := pos_3_3 j (4*j+3) rfl (4*j+3) (period (4*j+3)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+3) = 4*(4*j+3) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega

/-- **Main theorem.** For `k` not divisible by 4, the number of unit squares with nonzero winding
number about the closed walk is given by the formula, with `j = k / 4` (rounded down). -/
theorem area_formula (k : ℕ) (hk : ¬ 4 ∣ k) :
    {c : ℤ × ℤ | wind k c ≠ 0}.ncard =
      if k % 4 = 1 then 48*(k/4)^2 + 8*(k/4) + 1
      else if k % 4 = 2 then 28*(k/4)^2 + 10*(k/4) + 2
      else 48*(k/4)^2 + 40*(k/4) + 8 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 4*j+1 ∨ k = 4*j+2 ∨ k = 4*j+3 := ⟨k/4, by omega⟩
  rcases hj with rfl | rfl | rfl
  · rw [show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
    rcases j with _ | i
    · exact ncard_1_zero
    · exact ncard_1 i
  · rw [show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
    rcases j with _ | i
    · exact ncard_2_zero
    · exact ncard_2 i
  · rw [show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide), if_neg (by decide)]
    exact ncard_3 j

/-- OEIS A402918: `a n` is the number of unit squares with nonzero winding number about the closed
walk for `k` = the `n`-th positive integer not divisible by 4, that is `k = n + (n-1)/3`. -/
noncomputable def a (n : ℕ) : ℕ := {c : ℤ × ℤ | wind (n + (n-1)/3) c ≠ 0}.ncard

/-- The formula conjectured in OEIS A402918, in the indexing of the entry. -/
theorem oeis_formula (n : ℕ) (hn : 1 ≤ n) :
    (n % 3 = 1 → 3 * (a n : ℤ) = 16*n^2 - 24*n + 11) ∧
    (n % 3 = 2 → 9 * (a n : ℤ) = 28*n^2 - 82*n + 70) ∧
    (n % 3 = 0 → 3 * (a n : ℤ) = 16*n^2 - 56*n + 48) := by
  unfold a
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+1 := ⟨n/3, by omega⟩
    have e : 3*j+1 + (3*j+1-1)/3 = 4*j+1 := by omega
    rw [e, area_formula _ (by omega), show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+2 := ⟨n/3, by omega⟩
    have e : 3*j+2 + (3*j+2-1)/3 = 4*j+2 := by omega
    rw [e, area_formula _ (by omega), show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+3 := ⟨n/3-1, by omega⟩
    have e : 3*j+3 + (3*j+3-1)/3 = 4*j+3 := by omega
    rw [e, area_formula _ (by omega), show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide), if_neg (by decide)]
    push_cast; ring

theorem a_one (j : ℕ) : a (3*j+1) = 48*j^2 + 8*j + 1 := by
  unfold a
  rw [show 3*j+1 + (3*j+1-1)/3 = 4*j+1 by omega, area_formula _ (by omega),
    show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
theorem a_two (j : ℕ) : a (3*j+2) = 28*j^2 + 10*j + 2 := by
  unfold a
  rw [show 3*j+2 + (3*j+2-1)/3 = 4*j+2 by omega, area_formula _ (by omega),
    show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
theorem a_three (j : ℕ) : a (3*j+3) = 48*j^2 + 40*j + 8 := by
  unfold a
  rw [show 3*j+3 + (3*j+3-1)/3 = 4*j+3 by omega, area_formula _ (by omega),
    show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide),
    if_neg (by decide)]

/-- The first nine terms, as listed in the OEIS entry. -/
theorem oeis_initial : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 8 ∧ a 4 = 57 ∧ a 5 = 40 ∧ a 6 = 96 ∧
    a 7 = 209 ∧ a 8 = 134 ∧ a 9 = 280 :=
  ⟨a_one 0, a_two 0, a_three 0, a_one 1, a_two 1, a_three 1, a_one 2, a_two 2, a_three 2⟩

/-- The recurrence equivalent to the conjectured generating function having denominator
`(1 - x^3)^3`. Together with `oeis_initial` it determines the generating function
`x(1 + 2x + 8x^2 + 54x^3 + 34x^4 + 72x^5 + 41x^6 + 20x^7 + 16x^8)/(1 - x^3)^3`. -/
theorem oeis_recurrence (n : ℕ) (hn : 10 ≤ n) : a n + 3 * a (n-6) = 3 * a (n-3) + a (n-9) := by
  obtain ⟨j, hj⟩ : ∃ j, n = 3*(j+3)+1 ∨ n = 3*(j+3)+2 ∨ n = 3*(j+3)+3 := ⟨(n-1)/3-3, by omega⟩
  rcases hj with rfl | rfl | rfl
  · rw [show 3*(j+3)+1-6 = 3*(j+1)+1 by omega, show 3*(j+3)+1-3 = 3*(j+2)+1 by omega,
      show 3*(j+3)+1-9 = 3*j+1 by omega, a_one, a_one, a_one, a_one]; ring
  · rw [show 3*(j+3)+2-6 = 3*(j+1)+2 by omega, show 3*(j+3)+2-3 = 3*(j+2)+2 by omega,
      show 3*(j+3)+2-9 = 3*j+2 by omega, a_two, a_two, a_two, a_two]; ring
  · rw [show 3*(j+3)+3-6 = 3*(j+1)+3 by omega, show 3*(j+3)+3-3 = 3*(j+2)+3 by omega,
      show 3*(j+3)+3-9 = 3*j+3 by omega, a_three, a_three, a_three, a_three]; ring

end A402918
"""
if __name__=="__main__":
    D='../A402918/'
    open(D+'Defs.lean','w').write(HEAD+"\nend A402918\n")
    OPT="set_option maxHeartbeats 4000000\nset_option maxRecDepth 4000\nset_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false\nset_option linter.style.longLine false\nset_option linter.deprecated false\nnamespace A402918\n\n"
    for r in (1,2,3):
        txt=gen_r(r)
        a=txt.index(f"theorem region_{r}_00"); b=txt.index(f"theorem region_{r} (j")
        open(D+f'Case{r}W.lean','w').write("import A402918.Defs\n"+OPT+txt[:a]+"\nend A402918\n")
        mid=txt[a:b]; parts=mid.split(f"theorem region_{r}_")[1:]
        for p in parts:
            tag=p[:2]; subs=SUBS[(r,int(tag[0]),int(tag[1]))]
            for n,L in enumerate(subs):
                open(D+f'Case{r}R{tag}s{n}.lean','w').write(f"import A402918.Case{r}W\n"+OPT+"\n".join(L)+"\n\nend A402918\n")
            im="".join(f"import A402918.Case{r}R{tag}s{n}\n" for n in range(len(subs)))
            open(D+f'Case{r}R{tag}.lean','w').write(im+OPT+f"theorem region_{r}_"+p+"\nend A402918\n")
        imps="".join(f"import A402918.Case{r}R{e}{f}\n" for e in (0,1) for f in (0,1))
        open(D+f'Case{r}.lean','w').write(imps+OPT+txt[b:]+"\nend A402918\n")
    open(D+'Main.lean','w').write(MAIN)
    open('../A402918.lean','w').write("import A402918.Main\n")
