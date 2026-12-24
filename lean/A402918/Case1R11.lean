import A402918.Case1R11s0
import A402918.Case1R11s1
import A402918.Case1R11s2
import A402918.Case1R11s3
import A402918.Case1R11s4
import A402918.Case1R11s5
import A402918.Case1R11s6
import A402918.Case1R11s7
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1_11 (j : ℕ) (u v : ℤ) : W_1 j (2*u+1) (2*v+1) ≠ 0 ↔ Reg_1 j (2*u+1) (2*v+1) := by
  unfold W_1 Reg_1 H_1_0 H_1_1 H_1_2 H_1_3
  by_cases h1 : 0 ≤ (1 + 1*u)
  ·
    by_cases h2 : 0 ≤ (0 - 1*v)
    ·
      by_cases h3 : 0 ≤ (-1 - 1*u - 1*v)
      ·
        exact region_1_11_s0 j u v h1 h2 h3
      ·
        exact region_1_11_s1 j u v h1 h2 h3
    ·
      by_cases h42 : 0 ≤ (-1 - 1*u + 1*v)
      ·
        exact region_1_11_s2 j u v h1 h2 h42
      ·
        exact region_1_11_s3 j u v h1 h2 h42
  ·
    by_cases h62 : 0 ≤ (0 - 1*v)
    ·
      by_cases h63 : 0 ≤ (0 - 1*v - 1*(j:ℤ))
      ·
        exact region_1_11_s4 j u v h1 h62 h63
      ·
        exact region_1_11_s5 j u v h1 h62 h63
    ·
      by_cases h75 : 0 ≤ (0 + 1*v - 1*(j:ℤ))
      ·
        exact region_1_11_s6 j u v h1 h62 h75
      ·
        exact region_1_11_s7 j u v h1 h62 h75


end A402918
