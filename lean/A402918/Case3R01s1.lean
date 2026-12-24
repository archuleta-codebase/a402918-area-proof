import A402918.Case3W
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_3_01_s1 (j : ℕ) (u v : ℤ) (h1 : 0 ≤ (0 + 1*u)) (h2 : 0 ≤ (0 - 1*v)) (h3 : ¬ 0 ≤ (0 - 1*u - 1*v)) :
    W_3 j (2*u+0) (2*v+1) ≠ 0 ↔ Reg_3 j (2*u+0) (2*v+1) := by
  unfold W_3 Reg_3 H_3_0 H_3_1 H_3_2 H_3_3
  by_cases h8 : 0 ≤ (-1 + 1*u - 1*(j:ℤ))
  ·
    by_cases h9 : 0 ≤ (-1 - 1*v)
    ·
      by_cases h10 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
      ·
        have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
    ·
      by_cases h11 : 0 ≤ (1 - 1*u - 1*v + 2*(j:ℤ))
      ·
        have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
      ·
        have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
          unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
        omega
  ·
    by_cases h12 : 0 ≤ (-1 - 1*v)
    ·
      have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (1 - 1*u + 1*(j:ℤ)) := by
        unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      omega
    ·
      have : C_3_0_1 j (4*j+3) (2*u+0) (2*v+1) = (1 - 1*u + 1*(j:ℤ)) := by
        unfold C_3_0_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_0_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_0_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_1_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_1_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_1_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_1 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_2_1; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_2_3 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_2_3; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_0 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_3_0; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      have : C_3_3_2 j (4*j+3) (2*u+0) (2*v+1) = (0) := by
        unfold C_3_3_2; simp only [cnt, List.foldl_cons, List.foldl_nil]; omega
      omega

end A402918
