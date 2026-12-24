import A402918.Case1
import A402918.Case2
import A402918.Case3
namespace A402918

/-- The walk is back at the origin, heading east, after `period k` steps. -/
theorem closes (k : ℕ) (hk : ¬ 4 ∣ k) :
    px k (period k) = 0 ∧ py k (period k) = 0 ∧ period k % 4 = 0 ∧ period k % k = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 4*j+1 ∨ k = 4*j+2 ∨ k = 4*j+3 := ⟨k/4, by omega⟩
  have hp : period k % k = 0 := by unfold period; split_ifs <;> simp
  rcases hj with rfl | rfl | rfl
  · have h := pos_1_3 j (4*j+1) rfl (4*j+1) (period (4*j+1)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+1) = 4*(4*j+1) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega
  · have h := pos_2_1 j (4*j+2) rfl (4*j+2) (period (4*j+2)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+2) = 2*(4*j+2) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega
  · have h := pos_3_3 j (4*j+3) rfl (4*j+3) (period (4*j+3)) le_rfl (by unfold period; split_ifs <;> omega)
    have hq : period (4*j+3) = 4*(4*j+3) := by unfold period; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, hp⟩ <;> omega

/-- **Main theorem.** For `k` not divisible by 4, the number of unit squares with nonzero winding
number about the closed walk is given by the formula, with `j = k / 4` (rounded down). -/
theorem area_formula (k : ℕ) (hk : ¬ 4 ∣ k) :
    {c : ℤ × ℤ | wind k c ≠ 0}.ncard =
      if k % 4 = 1 then 48*(k/4)^2 + 8*(k/4) + 1
      else if k % 4 = 2 then 28*(k/4)^2 + 10*(k/4) + 2
      else 48*(k/4)^2 + 40*(k/4) + 8 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 4*j+1 ∨ k = 4*j+2 ∨ k = 4*j+3 := ⟨k/4, by omega⟩
  rcases hj with rfl | rfl | rfl
  · rw [show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
    rcases j with _ | i
    · exact ncard_1_zero
    · exact ncard_1 i
  · rw [show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
    rcases j with _ | i
    · exact ncard_2_zero
    · exact ncard_2 i
  · rw [show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide), if_neg (by decide)]
    exact ncard_3 j

/-- OEIS A402918: `a n` is the number of unit squares with nonzero winding number about the closed
walk for `k` = the `n`-th positive integer not divisible by 4, that is `k = n + (n-1)/3`. -/
noncomputable def a (n : ℕ) : ℕ := {c : ℤ × ℤ | wind (n + (n-1)/3) c ≠ 0}.ncard

/-- The formula conjectured in OEIS A402918, in the indexing of the entry. -/
theorem oeis_formula (n : ℕ) (hn : 1 ≤ n) :
    (n % 3 = 1 → 3 * (a n : ℤ) = 16*n^2 - 24*n + 11) ∧
    (n % 3 = 2 → 9 * (a n : ℤ) = 28*n^2 - 82*n + 70) ∧
    (n % 3 = 0 → 3 * (a n : ℤ) = 16*n^2 - 56*n + 48) := by
  unfold a
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+1 := ⟨n/3, by omega⟩
    have e : 3*j+1 + (3*j+1-1)/3 = 4*j+1 := by omega
    rw [e, area_formula _ (by omega), show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+2 := ⟨n/3, by omega⟩
    have e : 3*j+2 + (3*j+2-1)/3 = 4*j+2 := by omega
    rw [e, area_formula _ (by omega), show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3*j+3 := ⟨n/3-1, by omega⟩
    have e : 3*j+3 + (3*j+3-1)/3 = 4*j+3 := by omega
    rw [e, area_formula _ (by omega), show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide), if_neg (by decide)]
    push_cast; ring

theorem a_one (j : ℕ) : a (3*j+1) = 48*j^2 + 8*j + 1 := by
  unfold a
  rw [show 3*j+1 + (3*j+1-1)/3 = 4*j+1 by omega, area_formula _ (by omega),
    show (4*j+1) % 4 = 1 by omega, show (4*j+1) / 4 = j by omega, if_pos rfl]
theorem a_two (j : ℕ) : a (3*j+2) = 28*j^2 + 10*j + 2 := by
  unfold a
  rw [show 3*j+2 + (3*j+2-1)/3 = 4*j+2 by omega, area_formula _ (by omega),
    show (4*j+2) % 4 = 2 by omega, show (4*j+2) / 4 = j by omega, if_neg (by decide), if_pos rfl]
theorem a_three (j : ℕ) : a (3*j+3) = 48*j^2 + 40*j + 8 := by
  unfold a
  rw [show 3*j+3 + (3*j+3-1)/3 = 4*j+3 by omega, area_formula _ (by omega),
    show (4*j+3) % 4 = 3 by omega, show (4*j+3) / 4 = j by omega, if_neg (by decide),
    if_neg (by decide)]

/-- The first nine terms, as listed in the OEIS entry. -/
theorem oeis_initial : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 8 ∧ a 4 = 57 ∧ a 5 = 40 ∧ a 6 = 96 ∧
    a 7 = 209 ∧ a 8 = 134 ∧ a 9 = 280 :=
  ⟨a_one 0, a_two 0, a_three 0, a_one 1, a_two 1, a_three 1, a_one 2, a_two 2, a_three 2⟩

/-- The recurrence equivalent to the conjectured generating function having denominator
`(1 - x^3)^3`. Together with `oeis_initial` it determines the generating function
`x(1 + 2x + 8x^2 + 54x^3 + 34x^4 + 72x^5 + 41x^6 + 20x^7 + 16x^8)/(1 - x^3)^3`. -/
theorem oeis_recurrence (n : ℕ) (hn : 10 ≤ n) : a n + 3 * a (n-6) = 3 * a (n-3) + a (n-9) := by
  obtain ⟨j, hj⟩ : ∃ j, n = 3*(j+3)+1 ∨ n = 3*(j+3)+2 ∨ n = 3*(j+3)+3 := ⟨(n-1)/3-3, by omega⟩
  rcases hj with rfl | rfl | rfl
  · rw [show 3*(j+3)+1-6 = 3*(j+1)+1 by omega, show 3*(j+3)+1-3 = 3*(j+2)+1 by omega,
      show 3*(j+3)+1-9 = 3*j+1 by omega, a_one, a_one, a_one, a_one]; ring
  · rw [show 3*(j+3)+2-6 = 3*(j+1)+2 by omega, show 3*(j+3)+2-3 = 3*(j+2)+2 by omega,
      show 3*(j+3)+2-9 = 3*j+2 by omega, a_two, a_two, a_two, a_two]; ring
  · rw [show 3*(j+3)+3-6 = 3*(j+1)+3 by omega, show 3*(j+3)+3-3 = 3*(j+2)+3 by omega,
      show 3*(j+3)+3-9 = 3*j+3 by omega, a_three, a_three, a_three, a_three]; ring

end A402918
