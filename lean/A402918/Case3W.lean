import A402918.Defs
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem pos_3_0 (j k : ℕ) (hk : k = 4*j+3) : ∀ M s : ℕ, M ≤ k → s = 0*k+M →
    (M % 4 = 0 → px k s = (0 - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (0 - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 1 → px k s = (1 + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (0 - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 2 → px k s = (1 + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 3 → px k s = (-2 - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 2*((M/4 : ℕ) : ℤ))) := by
  intro M
  induction M with
  | zero => intro s _ hs; have h0 : s = 0 := by omega
            subst h0; simp [px, py]
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨0*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have hl := len_block k 0 M s' (by omega) (by omega)
    have ex : px k (s'+1) = px k s' + len k s' * dx s' := rfl
    have ey : py k (s'+1) = py k s' + len k s' * dy s' := rfl
    rw [hl] at ex ey
    unfold dx at ex; unfold dy at ey
    split_ifs at ex ey <;> omega

theorem pos_3_1 (j k : ℕ) (hk : k = 4*j+3) : ∀ M s : ℕ, M ≤ k → s = 1*k+M →
    (M % 4 = 0 → px k s = (-2 - 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 1 → px k s = (-2 - 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (1 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 2 → px k s = (0 - 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (1 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 3 → px k s = (0 - 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (4 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := pos_3_0 j k hk k s le_rfl (by omega); omega
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨1*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have hl := len_block k 1 M s' (by omega) (by omega)
    have ex : px k (s'+1) = px k s' + len k s' * dx s' := rfl
    have ey : py k (s'+1) = py k s' + len k s' * dy s' := rfl
    rw [hl] at ex ey
    unfold dx at ex; unfold dy at ey
    split_ifs at ex ey <;> omega

theorem pos_3_2 (j k : ℕ) (hk : k = 4*j+3) : ∀ M s : ℕ, M ≤ k → s = 2*k+M →
    (M % 4 = 0 → px k s = (0 + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (4 + 4*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 1 → px k s = (-1 - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (4 + 4*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 2 → px k s = (-1 - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 4*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 3 → px k s = (2 + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 4*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := pos_3_1 j k hk k s le_rfl (by omega); omega
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨2*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have hl := len_block k 2 M s' (by omega) (by omega)
    have ex : px k (s'+1) = px k s' + len k s' * dx s' := rfl
    have ey : py k (s'+1) = py k s' + len k s' * dy s' := rfl
    rw [hl] at ex ey
    unfold dx at ex; unfold dy at ey
    split_ifs at ex ey <;> omega

theorem pos_3_3 (j k : ℕ) (hk : k = 4*j+3) : ∀ M s : ℕ, M ≤ k → s = 3*k+M →
    (M % 4 = 0 → px k s = (2 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (2 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 1 → px k s = (2 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (3 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 2 → px k s = (0 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (3 + 2*(j:ℤ) + 2*((M/4 : ℕ) : ℤ))) ∧
    (M % 4 = 3 → px k s = (0 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ)) ∧ py k s = (0 + 2*(j:ℤ) - 2*((M/4 : ℕ) : ℤ))) := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := pos_3_2 j k hk k s le_rfl (by omega); omega
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨3*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have hl := len_block k 3 M s' (by omega) (by omega)
    have ex : px k (s'+1) = px k s' + len k s' * dx s' := rfl
    have ey : py k (s'+1) = py k s' + len k s' * dy s' := rfl
    rw [hl] at ex ey
    unfold dx at ex; unfold dy at ey
    split_ifs at ex ey <;> omega

def C_3_0_1 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 2)/4 : ℕ)) : ℤ) [(-((0 - 1*x) / 2)), (-((0 + 1*y) / 2)), (-((1 - 1*y) / 2))] []

def C_3_0_3 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 0)/4 : ℕ)) : ℤ) [(-((2 + 1*y) / 2)), (-((1 - 1*y) / 2))] [((-3 - 1*x) / 2 + 1)]

def H_3_0 (j M : ℕ) (x y : ℤ) : ℤ :=
  (1) * C_3_0_1 j M x y + (-1) * C_3_0_3 j M x y

theorem wind_3_0 (j k : ℕ) (hk : k = 4*j+3) (x y : ℤ) : ∀ M s : ℕ, M ≤ k → s = 0*k+M →
    ∑ i ∈ Finset.range s, crossing k x y i = 0 + H_3_0 j M x y := by
  intro M
  induction M with
  | zero => intro s _ hs; have h0 : s = 0 := by omega
            subst h0; simp [H_3_0, C_3_0_1, C_3_0_3, cnt_zero]
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨0*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have p1 := pos_3_0 j k hk M s' (by omega) (by omega)
    have p2 := pos_3_0 j k hk (M+1) (s'+1) (by omega) (by omega)
    rw [Finset.sum_range_succ, ih]
    unfold H_3_0 C_3_0_1 C_3_0_3
    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with h4 | h4 | h4 | h4
    · obtain ⟨e1, e2⟩ := p1.1 h4
      obtain ⟨e3, e4⟩ := p2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.2 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.2 h4
      obtain ⟨e3, e4⟩ := p2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega

def C_3_1_0 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 3)/4 : ℕ)) : ℤ) [(-((-1 - 2*(j:ℤ) + 1*y) / 2)), (-((1 + 2*(j:ℤ) - 1*y) / 2))] [((-3 - 2*(j:ℤ) - 1*x) / 2 + 1)]

def C_3_1_2 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 1)/4 : ℕ)) : ℤ) [(-((-1 - 2*(j:ℤ) - 1*x) / 2)), (-((-1 - 2*(j:ℤ) + 1*y) / 2)), (-((3 + 2*(j:ℤ) - 1*y) / 2))] []

def H_3_1 (j M : ℕ) (x y : ℤ) : ℤ :=
  (-1) * C_3_1_0 j M x y + (1) * C_3_1_2 j M x y

theorem wind_3_1 (j k : ℕ) (hk : k = 4*j+3) (x y : ℤ) : ∀ M s : ℕ, M ≤ k → s = 1*k+M →
    ∑ i ∈ Finset.range s, crossing k x y i = H_3_0 j (4*j+3) x y + H_3_1 j M x y := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := wind_3_0 j k hk x y k s le_rfl (by omega)
            rw [h]; subst hk; simp [H_3_1, C_3_1_0, C_3_1_2, cnt_zero]
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨1*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have p1 := pos_3_1 j k hk M s' (by omega) (by omega)
    have p2 := pos_3_1 j k hk (M+1) (s'+1) (by omega) (by omega)
    rw [Finset.sum_range_succ, ih]
    unfold H_3_1 C_3_1_0 C_3_1_2
    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with h4 | h4 | h4 | h4
    · obtain ⟨e1, e2⟩ := p1.1 h4
      obtain ⟨e3, e4⟩ := p2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.2 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.2 h4
      obtain ⟨e3, e4⟩ := p2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega

def C_3_2_1 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 2)/4 : ℕ)) : ℤ) [(-((-2 - 4*(j:ℤ) + 1*y) / 2)), (-((3 + 4*(j:ℤ) - 1*y) / 2))] [((-2 - 1*x) / 2 + 1)]

def C_3_2_3 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 0)/4 : ℕ)) : ℤ) [(-((1 - 1*x) / 2)), (-((-2 - 4*(j:ℤ) + 1*y) / 2)), (-((5 + 4*(j:ℤ) - 1*y) / 2))] []

def H_3_2 (j M : ℕ) (x y : ℤ) : ℤ :=
  (-1) * C_3_2_1 j M x y + (1) * C_3_2_3 j M x y

theorem wind_3_2 (j k : ℕ) (hk : k = 4*j+3) (x y : ℤ) : ∀ M s : ℕ, M ≤ k → s = 2*k+M →
    ∑ i ∈ Finset.range s, crossing k x y i = H_3_0 j (4*j+3) x y + H_3_1 j (4*j+3) x y + H_3_2 j M x y := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := wind_3_1 j k hk x y k s le_rfl (by omega)
            rw [h]; subst hk; simp [H_3_2, C_3_2_1, C_3_2_3, cnt_zero]
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨2*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have p1 := pos_3_2 j k hk M s' (by omega) (by omega)
    have p2 := pos_3_2 j k hk (M+1) (s'+1) (by omega) (by omega)
    rw [Finset.sum_range_succ, ih]
    unfold H_3_2 C_3_2_1 C_3_2_3
    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with h4 | h4 | h4 | h4
    · obtain ⟨e1, e2⟩ := p1.1 h4
      obtain ⟨e3, e4⟩ := p2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.2 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.2 h4
      obtain ⟨e3, e4⟩ := p2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 2)/4 : ℕ)) : ℤ) = ((((M + 2)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 0)/4 : ℕ)) : ℤ) = ((((M + 0)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega

def C_3_3_0 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 3)/4 : ℕ)) : ℤ) [(-((1 + 2*(j:ℤ) - 1*x) / 2)), (-((-2 - 2*(j:ℤ) + 1*y) / 2)), (-((2 + 2*(j:ℤ) - 1*y) / 2))] []

def C_3_3_2 (j M : ℕ) (x y : ℤ) : ℤ :=
  cnt ((((M + 1)/4 : ℕ)) : ℤ) [(-((0 - 2*(j:ℤ) + 1*y) / 2)), (-((2 + 2*(j:ℤ) - 1*y) / 2))] [((-1 + 2*(j:ℤ) - 1*x) / 2 + 1)]

def H_3_3 (j M : ℕ) (x y : ℤ) : ℤ :=
  (1) * C_3_3_0 j M x y + (-1) * C_3_3_2 j M x y

theorem wind_3_3 (j k : ℕ) (hk : k = 4*j+3) (x y : ℤ) : ∀ M s : ℕ, M ≤ k → s = 3*k+M →
    ∑ i ∈ Finset.range s, crossing k x y i = H_3_0 j (4*j+3) x y + H_3_1 j (4*j+3) x y + H_3_2 j (4*j+3) x y + H_3_3 j M x y := by
  intro M
  induction M with
  | zero => intro s _ hs; have h := wind_3_2 j k hk x y k s le_rfl (by omega)
            rw [h]; subst hk; simp [H_3_3, C_3_3_0, C_3_3_2, cnt_zero]
  | succ M ih =>
    intro s h hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := ⟨3*k+M, by omega⟩
    have ih := ih s' (by omega) (by omega)
    have p1 := pos_3_3 j k hk M s' (by omega) (by omega)
    have p2 := pos_3_3 j k hk (M+1) (s'+1) (by omega) (by omega)
    rw [Finset.sum_range_succ, ih]
    unfold H_3_3 C_3_3_0 C_3_3_2
    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with h4 | h4 | h4 | h4
    · obtain ⟨e1, e2⟩ := p1.1 h4
      obtain ⟨e3, e4⟩ := p2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.1 h4
      obtain ⟨e3, e4⟩ := p2.2.2.2 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) + 1 by omega, cnt_succ _ (by omega)]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := p1.2.2.2 h4
      obtain ⟨e3, e4⟩ := p2.1 (by omega)
      clear p1 p2 ih
      rw [show ((((M + 1 + 3)/4 : ℕ)) : ℤ) = ((((M + 3)/4 : ℕ)) : ℤ) by omega]
      rw [show ((((M + 1 + 1)/4 : ℕ)) : ℤ) = ((((M + 1)/4 : ℕ)) : ℤ) by omega]
      unfold crossing
      try unfold ok
      rw [e1, e2, e3, e4]
      try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, forall_const, IsEmpty.forall_iff, implies_true, and_true, true_and]
      split_ifs <;> omega

def W_3 (j : ℕ) (x y : ℤ) : ℤ := H_3_0 j (4*j+3) x y + H_3_1 j (4*j+3) x y + H_3_2 j (4*j+3) x y + H_3_3 j (4*j+3) x y

theorem wind_eq_3 (j : ℕ) (c : ℤ × ℤ) : wind (4*j+3) c = W_3 j c.1 c.2 := by
  have h := wind_3_3 j (4*j+3) rfl c.1 c.2 (4*j+3) (period (4*j+3)) le_rfl (by unfold period; split_ifs <;> omega)
  unfold wind W_3; rw [h]

def Reg_3 (j : ℕ) (x y : ℤ) : Prop :=
    ((0 - 2*(j:ℤ)) ≤ y ∧ y < (1) ∧ (0 - 2*(j:ℤ)) ≤ x ∧ x < (1 + 2*(j:ℤ))) ∨
    ((1) ≤ y ∧ y < (2) ∧ (-2 - 4*(j:ℤ)) ≤ x ∧ x < (1 + 2*(j:ℤ))) ∨
    ((2) ≤ y ∧ y < (2 + 4*(j:ℤ)) ∧ (-2 - 4*(j:ℤ)) ≤ x ∧ x < (2 + 4*(j:ℤ))) ∨
    ((2 + 4*(j:ℤ)) ≤ y ∧ y < (3 + 4*(j:ℤ)) ∧ (-1 - 2*(j:ℤ)) ≤ x ∧ x < (2 + 4*(j:ℤ))) ∨
    ((3 + 4*(j:ℤ)) ≤ y ∧ y < (4 + 6*(j:ℤ)) ∧ (-1 - 2*(j:ℤ)) ≤ x ∧ x < (0 + 2*(j:ℤ)))


end A402918
