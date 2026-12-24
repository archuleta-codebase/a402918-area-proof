import A402918.Case2W
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_2_01_s3 (j : ℕ) (u v : ℤ) (h1 : 0 ≤ (0 + 1*u)) (h2 : ¬ 0 ≤ (0 - 1*v)) (h11 : ¬ 0 ≤ (0 - 1*u + 1*v)) :
    W_2 j (2*u+0) (2*v+1) ≠ 0 ↔ Reg_2 j (2*u+0) (2*v+1) := by
  unfold W_2 Reg_2 H_2_0 H_2_1
  by_cases h15 : 0 ≤ (-1 + 1*u - 1*(j:ℤ))
  ·
    by_cases h16 : 0 ≤ (0 - 1*v + 1*(j:ℤ))
    ·
      by_cases h17 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
      ·
        have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (0 + 1*v) := by
          unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        by_cases h18 : 0 ≤ (-1 + 1*u - 2*(j:ℤ))
        ·
          have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
        ·
          have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
            unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (1 - 1*u + 2*(j:ℤ)) := by
            unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
          omega
    ·
      by_cases h19 : 0 ≤ (-1 + 1*u - 2*(j:ℤ))
      ·
        have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
          unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (1 - 1*u + 2*(j:ℤ)) := by
          unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
  ·
    have : C_2_0_1 j (4*j+2) (2*u+0) (2*v+1) = (1 - 1*u + 1*(j:ℤ)) := by
      unfold C_2_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_2_0_3 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
      unfold C_2_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_2_1_1 j (4*j+2) (2*u+0) (2*v+1) = (0) := by
      unfold C_2_1_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    have : C_2_1_3 j (4*j+2) (2*u+0) (2*v+1) = (0 + 1*v) := by
      unfold C_2_1_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
    omega

end A402918
