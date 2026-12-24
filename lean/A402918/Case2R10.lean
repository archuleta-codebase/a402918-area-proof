import A402918.Case2R10s0
import A402918.Case2R10s1
import A402918.Case2R10s2
import A402918.Case2R10s3
import A402918.Case2R10s4
import A402918.Case2R10s5
import A402918.Case2R10s6
import A402918.Case2R10s7
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_2_10 (j : ℕ) (u v : ℤ) : W_2 j (2*u+1) (2*v+0) ≠ 0 ↔ Reg_2 j (2*u+1) (2*v+0) := by
  unfold W_2 Reg_2 H_2_0 H_2_1
  by_cases h1 : 0 ≤ (1 + 1*u)
  ·
    by_cases h2 : 0 ≤ (0 - 1*v)
    ·
      by_cases h3 : 0 ≤ (-1 - 1*u - 1*v)
      ·
        exact region_2_10_s0 j u v h1 h2 h3
      ·
        exact region_2_10_s1 j u v h1 h2 h3
    ·
      by_cases h11 : 0 ≤ (-1 - 1*u + 1*v)
      ·
        exact region_2_10_s2 j u v h1 h2 h11
      ·
        exact region_2_10_s3 j u v h1 h2 h11
  ·
    by_cases h20 : 0 ≤ (0 - 1*v)
    ·
      by_cases h21 : 0 ≤ (-1 - 1*v - 1*(j:ℤ))
      ·
        exact region_2_10_s4 j u v h1 h20 h21
      ·
        exact region_2_10_s5 j u v h1 h20 h21
    ·
      by_cases h27 : 0 ≤ (-1 + 1*v - 1*(j:ℤ))
      ·
        exact region_2_10_s6 j u v h1 h20 h27
      ·
        exact region_2_10_s7 j u v h1 h20 h27


end A402918
