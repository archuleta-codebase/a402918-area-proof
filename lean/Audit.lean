import A402918
open A402918
#print axioms area_formula
#print axioms oeis_formula
#print axioms closes
/-- Brute-force count straight from the definitions, for comparison with the OEIS data. -/
def brute (k : ℕ) : ℕ :=
  let B : ℤ := 3*k+3
  ((List.range (2*B.toNat)).map fun i => ((List.range (2*B.toNat)).filter fun i' =>
    wind k ((i:ℤ)-B, (i':ℤ)-B) ≠ 0).length).sum
#eval [1,2,3,5,6,7,9,10,11,13,14,15].map brute
