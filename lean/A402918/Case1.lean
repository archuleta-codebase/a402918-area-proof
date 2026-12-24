import A402918.Case1R00
import A402918.Case1R01
import A402918.Case1R10
import A402918.Case1R11
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_1 (j : ℕ) (x y : ℤ) : W_1 j x y ≠ 0 ↔ Reg_1 j x y := by
  obtain ⟨u, hu⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, y = 2*v+0 ∨ y = 2*v+1 := ⟨y/2, by omega⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact region_1_00 j u v
  · exact region_1_01 j u v
  · exact region_1_10 j u v
  · exact region_1_11 j u v

theorem ncard_1 (i : ℕ) : {c : ℤ × ℤ | wind (4*(i+1)+1) c ≠ 0}.ncard = 48*(i+1)^2 + 8*(i+1) + 1 := by
  have hset : {c : ℤ × ℤ | wind (4*(i+1)+1) c ≠ 0} = ↑((((Finset.Ico (1) (1 + 4*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 - 4*(((i+1) : ℕ) : ℤ)) (0 - 2*(((i+1) : ℕ) : ℤ)))) ∪ (((Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (1 + 4*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (1 - 2*(((i+1) : ℕ) : ℤ)))) ∪ (((Finset.Ico (0 - 2*(((i+1) : ℕ) : ℤ)) (1 + 6*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (1 - 2*(((i+1) : ℕ) : ℤ)) (0 + 2*(((i+1) : ℕ) : ℤ)))) ∪ (((Finset.Ico (0) (1 + 6*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 + 2*(((i+1) : ℕ) : ℤ)) (1 + 2*(((i+1) : ℕ) : ℤ)))) ∪ ((Finset.Ico (0) (0 + 4*(((i+1) : ℕ) : ℤ))) ×ˢ (Finset.Ico (1 + 2*(((i+1) : ℕ) : ℤ)) (1 + 4*(((i+1) : ℕ) : ℤ)))))))) : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_1, region_1, Reg_1, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega)]
  rw [card_rect _ _ _ _ (4 + 4*i) (2 + 2*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (7 + 6*i) (1 + 0*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (9 + 8*i) (3 + 4*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (7 + 6*i) (1 + 0*i) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (4 + 4*i) (2 + 2*i) (by push_cast; omega) (by push_cast; omega)]
  ring

theorem ncard_1_zero : {c : ℤ × ℤ | wind (4*0+1) c ≠ 0}.ncard = 1 := by
  have hset : {c : ℤ × ℤ | wind (4*0+1) c ≠ 0} = {((0:ℤ), (0:ℤ))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_1, region_1, Reg_1, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [hset, Set.ncard_singleton]

end A402918
