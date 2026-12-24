import A402918.Case1W
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1_10_s3 (j : ℕ) (u v : ℤ) (h1 : 0 ≤ (1 + 1*u)) (h2 : ¬ 0 ≤ (0 - 1*v)) (h29 : ¬ 0 ≤ (-1 - 1*u + 1*v)) :
    W_1 j (2*u+1) (2*v+0) ≠ 0 ↔ Reg_1 j (2*u+1) (2*v+0) := by
  unfold W_1 Reg_1 H_1_0 H_1_1 H_1_2 H_1_3
  by_cases h36 : 0 ≤ (1 + 1*u - 1*(j:ℤ))
  ·
    by_cases h37 : 0 ≤ (-1 - 1*u + 1*v + 2*(j:ℤ))
    ·
      by_cases h38 : 0 ≤ (0 - 1*u + 1*(j:ℤ))
      ·
        have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*v + 1*(j:ℤ)) := by
          unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (1 - 1*v + 1*(j:ℤ)) := by
          unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0 + 1*v) := by
          unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        by_cases h39 : 0 ≤ (0 + 1*u + 1*v - 2*(j:ℤ))
        ·
          by_cases h40 : 0 ≤ (-1 + 1*v - 1*(j:ℤ))
          ·
            by_cases h41 : 0 ≤ (0 + 1*u - 2*(j:ℤ))
            ·
              have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
            ·
              have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*u + 2*(j:ℤ)) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
          ·
            by_cases h42 : 0 ≤ (0 + 1*u - 2*(j:ℤ))
            ·
              have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (1 - 1*v + 1*(j:ℤ)) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
            ·
              have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (1 - 1*v + 1*(j:ℤ)) := by
                unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
                unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*u + 2*(j:ℤ)) := by
                unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
              omega
        ·
          have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*u - 1*v + 2*(j:ℤ)) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (1 - 1*v + 1*(j:ℤ)) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0 + 1*v) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
    ·
      by_cases h43 : 0 ≤ (0 + 1*u - 3*(j:ℤ))
      ·
        by_cases h44 : 0 ≤ (0 - 1*v + 1*(j:ℤ))
        ·
          have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
        ·
          have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
            unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
      ·
        have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*u + 3*(j:ℤ)) := by
          unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
          unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
  ·
    have : C_1_0_1 j (4*j+1) (2*u+1) (2*v+0) = (-1 - 1*u + 1*(j:ℤ)) := by
      unfold C_1_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_0_3 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
      unfold C_1_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_1_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
      unfold C_1_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_1_2 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
      unfold C_1_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_2_1 j (4*j+1) (2*u+1) (2*v+0) = (0 - 1*v + 1*(j:ℤ)) := by
      unfold C_1_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_2_3 j (4*j+1) (2*u+1) (2*v+0) = (1 - 1*v + 1*(j:ℤ)) := by
      unfold C_1_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_3_0 j (4*j+1) (2*u+1) (2*v+0) = (0) := by
      unfold C_1_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_1_3_2 j (4*j+1) (2*u+1) (2*v+0) = (0 + 1*v) := by
      unfold C_1_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    omega

end A402918
