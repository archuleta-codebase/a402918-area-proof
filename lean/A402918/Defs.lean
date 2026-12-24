import Mathlib
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

/-- Length of step `s` (steps are numbered from 0): the lengths repeat 1, 2, ..., k. -/
def len (k s : ℕ) : ℤ := ((s % k : ℕ) : ℤ) + 1
/-- Heading of step `s`: east, north, west, south, repeating (a left turn after every step). -/
def dx (s : ℕ) : ℤ := if s % 4 = 0 then 1 else if s % 4 = 2 then -1 else 0
def dy (s : ℕ) : ℤ := if s % 4 = 1 then 1 else if s % 4 = 3 then -1 else 0
/-- Position after `s` steps, starting at the origin. -/
def px (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | s+1 => px k s + len k s * dx s
def py (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | s+1 => py k s + len k s * dy s
/-- Contribution of step `s` to the winding number about the unit square with lower left
corner `(x, y)`: a ray from the centre of the square to the right crosses the step. -/
def crossing (k : ℕ) (x y : ℤ) (s : ℕ) : ℤ :=
  if x < px k s ∧ px k s = px k (s+1) ∧ min (py k s) (py k (s+1)) ≤ y ∧ y < max (py k s) (py k (s+1))
  then (if py k s < py k (s+1) then 1 else -1) else 0
/-- Number of steps until the walk closes: `4k` for odd `k`, `2k` for `k ≡ 2 (mod 4)`. -/
def period (k : ℕ) : ℕ := if k % 2 = 1 then 4*k else 2*k
/-- Winding number of the closed walk about the unit square with lower left corner `c`. -/
def wind (k : ℕ) (c : ℤ × ℤ) : ℤ := ∑ s ∈ Finset.range (period k), crossing k c.1 c.2 s

theorem len_block (k t M s : ℕ) (h : M < k) (hs : s = t*k+M) : len k s = (M:ℤ)+1 := by
  subst hs; unfold len; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]

/-- Number of integers `a` with `0 ≤ a < A`, `l ≤ a` for all `l ∈ L`, and `a < u` for all `u ∈ U`
(as a closed form). -/
def cnt (A : ℤ) (L U : List ℤ) : ℤ := max 0 (U.foldl min A - L.foldl max 0)
def ok (A : ℤ) (L U : List ℤ) : Prop := (∀ l ∈ L, l ≤ A) ∧ (∀ u ∈ U, A < u)
instance (A : ℤ) (L U : List ℤ) : Decidable (ok A L U) := by unfold ok; infer_instance

theorem foldl_max_le (L : List ℤ) : ∀ (b A : ℤ), L.foldl max b ≤ A ↔ b ≤ A ∧ ∀ l ∈ L, l ≤ A := by
  induction L with
  | nil => intro b A; simp
  | cons a L ih => intro b A; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, max_le_iff]; tauto
theorem lt_foldl_min (U : List ℤ) : ∀ (b A : ℤ), A < U.foldl min b ↔ A < b ∧ ∀ u ∈ U, A < u := by
  induction U with
  | nil => intro b A; simp
  | cons a U ih => intro b A; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, lt_min_iff]; tauto
theorem foldl_min_succ (U : List ℤ) : ∀ (b : ℤ), U.foldl min (b+1) = U.foldl min b ∨ (U.foldl min (b+1) = b+1 ∧ U.foldl min b = b) := by
  induction U with
  | nil => intro b; simp
  | cons a U ih =>
    intro b; simp only [List.foldl_cons]
    rcases le_or_gt a b with h | h
    · left; rw [min_eq_right (by omega), min_eq_right h]
    · rw [min_eq_left (by omega : b + 1 ≤ a), min_eq_left (by omega : b ≤ a)]; exact ih b
theorem cnt_zero (L U : List ℤ) : cnt 0 L U = 0 := by
  unfold cnt
  have h1 : U.foldl min 0 ≤ 0 := by
    by_contra h; push Not at h; have := (lt_foldl_min U 0 0).1 h; omega
  have h2 : 0 ≤ L.foldl max 0 := by
    by_contra h; push Not at h
    have := (foldl_max_le L 0 (-1)).1 (by omega); omega
  omega
theorem cnt_succ (A : ℤ) (hA : 0 ≤ A) (L U : List ℤ) :
    cnt (A+1) L U = cnt A L U + (if ok A L U then 1 else 0) := by
  unfold cnt ok
  have hL := foldl_max_le L 0 A
  have hU := lt_foldl_min U (A+1) A
  have hm := foldl_min_succ U A
  have h3 : U.foldl min A ≤ A := by
    by_contra h; push Not at h; have := (lt_foldl_min U A A).1 h; omega
  have h4 : U.foldl min (A+1) ≤ A + 1 := by
    by_contra h; push Not at h; have := (lt_foldl_min U (A+1) (A+1)).1 h; omega
  have h5 : 0 ≤ L.foldl max 0 := by
    by_contra h; push Not at h
    have := (foldl_max_le L 0 (-1)).1 (by omega); omega
  by_cases hl : ∀ l ∈ L, l ≤ A
  · by_cases hu : ∀ u ∈ U, A < u
    · rw [if_pos (show _ ∧ _ from ⟨hl, hu⟩)]
      have a1 := hL.2 ⟨hA, hl⟩
      have a2 := hU.2 ⟨by omega, hu⟩
      rcases hm with h | ⟨h, h'⟩ <;> omega
    · rw [if_neg (fun h => hu h.2)]
      have a2 : ¬ (A < U.foldl min (A+1)) := fun h => hu (hU.1 h).2
      rcases hm with h | ⟨h, h'⟩ <;> omega
  · rw [if_neg (fun h => hl h.1)]
    have a1 : ¬ (L.foldl max 0 ≤ A) := fun h => hl (hL.1 h).2
    rcases hm with h | ⟨h, h'⟩ <;> omega

theorem card_rect (x0 x1 y0 y1 : ℤ) (m n : ℕ) (hx : x1 = x0 + m) (hy : y1 = y0 + n) :
    ((Finset.Ico x0 x1) ×ˢ (Finset.Ico y0 y1)).card = m*n := by
  subst hx hy; simp

end A402918
