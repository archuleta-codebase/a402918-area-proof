import A402918.Case1W
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1_00_s1 (j : ℕ) (u v : ℤ) (h1 : 0 ≤ (0 + 1*u)) (h2 : 0 ≤ (0 - 1*v)) (h3 : ¬ 0 ≤ (0 - 1*u - 1*v)) :
    W_1 j (2*u+0) (2*v+0) ≠ 0 ↔ Reg_1 j (2*u+0) (2*v+0) := by
  unfold W_1 Reg_1 H_1_0 H_1_1 H_1_2 H_1_3
  by_cases h12 : 0 ≤ (0 + 1*u - 1*(j:ℤ))
  ·
    by_cases h13 : 0 ≤ (-1 - 1*v)
    ·
      by_cases h14 : 0 ≤ (0 - 1*v - 1*(j:ℤ))
      ·
        by_cases h15 : 0 ≤ (-1 + 1*u - 2*(j:ℤ))
        ·
          by_cases h16 : 0 ≤ (-1 - 1*v - 1*(j:ℤ))
          ·
            by_cases h17 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
            ·
              by_cases h18 : 0 ≤ (0 - 1*u - 1*v + 2*(j:ℤ))
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
            ·
              have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
          ·
            by_cases h19 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
            ·
              by_cases h20 : 0 ≤ (0 - 1*u - 1*v + 2*(j:ℤ))
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
            ·
              have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
        ·
          by_cases h21 : 0 ≤ (-1 - 1*v - 1*(j:ℤ))
          ·
            have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 2*(j:ℤ)) := by
              unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
          ·
            have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 2*(j:ℤ)) := by
              unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
      ·
        by_cases h22 : 0 ≤ (0 - 1*u + 1*v + 2*(j:ℤ))
        ·
          have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*v) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0 - 1*u + 1*v + 2*(j:ℤ)) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*v + 1*(j:ℤ)) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
        ·
          by_cases h23 : 0 ≤ (-1 + 1*u - 2*(j:ℤ))
          ·
            by_cases h24 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
            ·
              by_cases h25 : 0 ≤ (0 - 1*u - 1*v + 2*(j:ℤ))
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*v + 1*(j:ℤ)) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 3*(j:ℤ)) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
            ·
              by_cases h26 : 0 ≤ (-1 + 1*u - 3*(j:ℤ))
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
              ·
                have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 3*(j:ℤ)) := by
                  unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
                  unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
          ·
            have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 2*(j:ℤ)) := by
              unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*v + 1*(j:ℤ)) := by
              unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
              unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
    ·
      by_cases h27 : 0 ≤ (0 - 1*u + 1*v + 2*(j:ℤ))
      ·
        have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
          unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
          unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*v) := by
          unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
          unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0 - 1*u + 2*(j:ℤ)) := by
          unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*(j:ℤ)) := by
          unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
          unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
          unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        by_cases h28 : 0 ≤ (-1 + 1*u - 3*(j:ℤ))
        ·
          have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
        ·
          have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*u + 3*(j:ℤ)) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
  ·
    by_cases h29 : 0 ≤ (-1 - 1*v)
    ·
      have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0 - 1*u + 1*(j:ℤ)) := by
        unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*v) := by
        unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*v + 1*(j:ℤ)) := by
        unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*v + 1*(j:ℤ)) := by
        unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      omega
    ·
      have : C_1_0_1 j (4*j+1) (2*u+0) (2*v+0) = (0 - 1*u + 1*(j:ℤ)) := by
        unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_0_3 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_1_0 j (4*j+1) (2*u+0) (2*v+0) = (1 - 1*v) := by
        unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_1_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_2_1 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*(j:ℤ)) := by
        unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_2_3 j (4*j+1) (2*u+0) (2*v+0) = (0 + 1*(j:ℤ)) := by
        unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_3_0 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_1_3_2 j (4*j+1) (2*u+0) (2*v+0) = (0) := by
        unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      omega

end A402918
