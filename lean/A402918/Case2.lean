import A402918.Case2R00
import A402918.Case2R01
import A402918.Case2R10
import A402918.Case2R11
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_2 (j : ℕ) (x y : ℤ) : W_2 j x y ≠ 0 ↔ Reg_2 j x y := by
  obtain ⟨u, hu⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, y = 2*v+0 ∨ y = 2*v+1 := ⟨y/2, by omega⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact region_2_00 j u v
  · exact region_2_01 j u v
  · exact region_2_10 j u v
  · exact region_2_11 j u v

theorem ncard_2 (i : ℕ) : {c : ℤ × ℤ | wind (4*(i+1)+2) c ≠ 0}.ncard = 28*(i+1)^2 + 10*(i+1) + 2 := by
  have hset : {c : ℤ × ℤ | wind (4*(i+1)+2) c ≠ 0} = ↑((((Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (1 + 2*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (2))) ∪ (((Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (1 + 4*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (2) (0 + 2*(((i+1) : ℕ) : ℤ)))) ∪ ((Finset.Ico (0) (1 + 4*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 + 2*(((i+1) : ℕ) : ℤ)) (2 + 4*(((i+1) : ℕ) : ℤ)))))) : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_2, region_2, Reg_2, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [card_rect _ _ _ _ (5 + 4*i) (4 + 2*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (7 + 6*i) (0 + 2*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (5 + 4*i) (4 + 2*i) (by push_cast; omega) (by push_cast; omega)]
  ring

theorem ncard_2_zero : {c : ℤ × ℤ | wind (4*0+2) c ≠ 0}.ncard = 2 := by
  have hset : {c : ℤ × ℤ | wind (4*0+2) c ≠ 0} = {((0:ℤ), (0:ℤ)), ((0:ℤ), (1:ℤ))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_2, region_2, Reg_2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [hset, Set.ncard_pair (by simp)]

end A402918
