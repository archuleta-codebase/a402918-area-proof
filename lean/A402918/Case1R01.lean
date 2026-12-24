import A402918.Case1R01s0
import A402918.Case1R01s1
import A402918.Case1R01s2
import A402918.Case1R01s3
import A402918.Case1R01s4
import A402918.Case1R01s5
import A402918.Case1R01s6
import A402918.Case1R01s7
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1_01 (j : ℕ) (u v : ℤ) : W_1 j (2*u+0) (2*v+1) ≠ 0 ↔ Reg_1 j (2*u+0) (2*v+1) := by
  unfold W_1 Reg_1 H_1_0 H_1_1 H_1_2 H_1_3
  by_cases h1 : 0 ≤ (0 + 1*u)
  ·
    by_cases h2 : 0 ≤ (0 - 1*v)
    ·
      by_cases h3 : 0 ≤ (0 - 1*u - 1*v)
      ·
        exact region_1_01_s0 j u v h1 h2 h3
      ·
        exact region_1_01_s1 j u v h1 h2 h3
    ·
      by_cases h39 : 0 ≤ (0 - 1*u + 1*v)
      ·
        exact region_1_01_s2 j u v h1 h2 h39
      ·
        exact region_1_01_s3 j u v h1 h2 h39
  ·
    by_cases h56 : 0 ≤ (0 - 1*v)
    ·
      by_cases h57 : 0 ≤ (0 - 1*v - 1*(j:ℤ))
      ·
        exact region_1_01_s4 j u v h1 h56 h57
      ·
        exact region_1_01_s5 j u v h1 h56 h57
    ·
      by_cases h69 : 0 ≤ (0 + 1*v - 1*(j:ℤ))
      ·
        exact region_1_01_s6 j u v h1 h56 h69
      ·
        exact region_1_01_s7 j u v h1 h56 h69


end A402918
