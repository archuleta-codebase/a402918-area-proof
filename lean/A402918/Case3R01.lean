import A402918.Case3R01s0
import A402918.Case3R01s1
import A402918.Case3R01s2
import A402918.Case3R01s3
import A402918.Case3R01s4
import A402918.Case3R01s5
import A402918.Case3R01s6
import A402918.Case3R01s7
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_3_01 (j : ℕ) (u v : ℤ) : W_3 j (2*u+0) (2*v+1) ≠ 0 ↔ Reg_3 j (2*u+0) (2*v+1) := by
  unfold W_3 Reg_3 H_3_0 H_3_1 H_3_2 H_3_3
  by_cases h1 : 0 ≤ (0 + 1*u)
  ·
    by_cases h2 : 0 ≤ (0 - 1*v)
    ·
      by_cases h3 : 0 ≤ (0 - 1*u - 1*v)
      ·
        exact region_3_01_s0 j u v h1 h2 h3
      ·
        exact region_3_01_s1 j u v h1 h2 h3
    ·
      by_cases h13 : 0 ≤ (0 - 1*u + 1*v)
      ·
        exact region_3_01_s2 j u v h1 h2 h13
      ·
        exact region_3_01_s3 j u v h1 h2 h13
  ·
    by_cases h28 : 0 ≤ (0 - 1*v)
    ·
      by_cases h29 : 0 ≤ (-1 - 1*v - 1*(j:ℤ))
      ·
        exact region_3_01_s4 j u v h1 h28 h29
      ·
        exact region_3_01_s5 j u v h1 h28 h29
    ·
      by_cases h38 : 0 ≤ (-1 + 1*v - 1*(j:ℤ))
      ·
        exact region_3_01_s6 j u v h1 h28 h38
      ·
        exact region_3_01_s7 j u v h1 h28 h38


end A402918
