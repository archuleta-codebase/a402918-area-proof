import A402918.Case3W
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_3_10_s6 (j : ℕ) (u v : ℤ) (h1 : ¬ 0 ≤ (1 + 1*u)) (h33 : ¬ 0 ≤ (0 - 1*v)) (h46 : 0 ≤ (-1 + 1*v - 1*(j:ℤ))) :
    W_3 j (2*u+1) (2*v+0) ≠ 0 ↔ Reg_3 j (2*u+1) (2*v+0) := by
  unfold W_3 Reg_3 H_3_0 H_3_1 H_3_2 H_3_3
  by_cases h47 : 0 ≤ (-1 - 1*u - 1*(j:ℤ))
  ·
    by_cases h48 : 0 ≤ (-2 - 1*u - 2*(j:ℤ))
    ·
      by_cases h49 : 0 ≤ (-1 + 1*v - 2*(j:ℤ))
      ·
        by_cases h50 : 0 ≤ (-2 + 1*v - 2*(j:ℤ))
        ·
          by_cases h51 : 0 ≤ (-2 + 1*v - 3*(j:ℤ))
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
        ·
          have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
            unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (1 + 1*(j:ℤ)) := by
            unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (0 + 1*(j:ℤ)) := by
            unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
            unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
            unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
      ·
        have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (1 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0 + 1*v - 1*(j:ℤ)) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
    ·
      by_cases h52 : 0 ≤ (1 + 1*u + 1*v)
      ·
        by_cases h53 : 0 ≤ (-2 + 1*v - 2*(j:ℤ))
        ·
          by_cases h54 : 0 ≤ (-2 - 1*u - 1*(j:ℤ))
          ·
            by_cases h55 : 0 ≤ (-2 + 1*v - 3*(j:ℤ))
            ·
              have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
            ·
              have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
                unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
                unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
          ·
            by_cases h56 : 0 ≤ (0 + 1*u + 1*v - 2*(j:ℤ))
            ·
              by_cases h57 : 0 ≤ (-2 + 1*v - 3*(j:ℤ))
              ·
                have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
              ·
                have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
                  unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                  unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
                omega
            ·
              have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0 - 1*u - 1*v + 2*(j:ℤ)) := by
                unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
                unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
                unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
        ·
          by_cases h58 : 0 ≤ (-2 - 1*u - 1*(j:ℤ))
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0 + 1*v - 1*(j:ℤ)) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (-2 - 1*u + 1*v - 2*(j:ℤ)) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
      ·
        have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (-1 - 1*u - 1*v) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0 + 1*v - 1*(j:ℤ)) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
  ·
    by_cases h59 : 0 ≤ (-2 - 1*u + 1*v - 2*(j:ℤ))
    ·
      by_cases h60 : 0 ≤ (-2 + 1*v - 2*(j:ℤ))
      ·
        by_cases h61 : 0 ≤ (0 + 1*u + 1*v - 2*(j:ℤ))
        ·
          by_cases h62 : 0 ≤ (-2 + 1*v - 3*(j:ℤ))
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
          ·
            have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
              unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
              unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
            omega
        ·
          have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0 - 1*u - 1*v + 2*(j:ℤ)) := by
            unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 3*(j:ℤ)) := by
            unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
            unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
      ·
        have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (-2 - 1*u + 1*v - 2*(j:ℤ)) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
    ·
      have : C_3_0_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
        unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_0_3 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
        unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_0 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
        unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_2 j (4*j+3) (2*u+1) (2*v+0) = (0 - 1*u) := by
        unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_1 j (4*j+3) (2*u+1) (2*v+0) = (0) := by
        unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_3 j (4*j+3) (2*u+1) (2*v+0) = (-1 + 1*v - 1*(j:ℤ)) := by
        unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_0 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
        unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_2 j (4*j+3) (2*u+1) (2*v+0) = (2 - 1*v + 2*(j:ℤ)) := by
        unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      omega

end A402918
