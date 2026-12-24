import A402918.Case1R00s0
import A402918.Case1R00s1
import A402918.Case1R00s2
import A402918.Case1R00s3
import A402918.Case1R00s4
import A402918.Case1R00s5
import A402918.Case1R00s6
import A402918.Case1R00s7
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1_00 (j : ℕ) (u v : ℤ) : W_1 j (2*u+0) (2*v+0) ≠ 0 ↔ Reg_1 j (2*u+0) (2*v+0) := by
  unfold W_1 Reg_1 H_1_0 H_1_1 H_1_2 H_1_3
  by_cases h1 : 0 ≤ (0 + 1*u)
  ·
    by_cases h2 : 0 ≤ (0 - 1*v)
    ·
      by_cases h3 : 0 ≤ (0 - 1*u - 1*v)
      ·
        exact region_1_00_s0 j u v h1 h2 h3
      ·
        exact region_1_00_s1 j u v h1 h2 h3
    ·
      by_cases h30 : 0 ≤ (0 - 1*u + 1*v)
      ·
        exact region_1_00_s2 j u v h1 h2 h30
      ·
        exact region_1_00_s3 j u v h1 h2 h30
  ·
    by_cases h47 : 0 ≤ (0 - 1*v)
    ·
      by_cases h48 : 0 ≤ (0 - 1*v - 1*(j:ℤ))
      ·
        exact region_1_00_s4 j u v h1 h47 h48
      ·
        exact region_1_00_s5 j u v h1 h47 h48
    ·
      by_cases h59 : 0 ≤ (0 + 1*v - 1*(j:ℤ))
      ·
        exact region_1_00_s6 j u v h1 h47 h59
      ·
        exact region_1_00_s7 j u v h1 h47 h59


end A402918
