import A402918.Case3R00
import A402918.Case3R01
import A402918.Case3R10
import A402918.Case3R11
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false
namespace A402918

theorem region_3 (j : ℕ) (x y : ℤ) : W_3 j x y ≠ 0 ↔ Reg_3 j x y := by
  obtain ⟨u, hu⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, y = 2*v+0 ∨ y = 2*v+1 := ⟨y/2, by omega⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact region_3_00 j u v
  · exact region_3_01 j u v
  · exact region_3_10 j u v
  · exact region_3_11 j u v

theorem ncard_3 (j : ℕ) : {c : ℤ × ℤ | wind (4*j+3) c ≠ 0}.ncard = 48*j^2 + 40*j + 8 := by
  have hset : {c : ℤ × ℤ | wind (4*j+3) c ≠ 0} = ↑((((Finset.Ico (0 - 2*((j : ℕ) : ℤ)) (1 + 2*((j : ℕ) : ℤ))) ×ˢ (Finset.Ico (0 - 2*((j : ℕ) : ℤ)) (1))) ∪ (((Finset.Ico (-2 - 4*((j : ℕ) : ℤ)) (1 + 2*((j : ℕ) : ℤ))) ×ˢ (Finset.Ico (1) (2))) ∪ (((Finset.Ico (-2 - 4*((j : ℕ) : ℤ)) (2 + 4*((j : ℕ) : ℤ))) ×ˢ (Finset.Ico (2) (2 + 4*((j : ℕ) : ℤ)))) ∪ (((Finset.Ico (-1 - 2*((j : ℕ) : ℤ)) (2 + 4*((j : ℕ) : ℤ))) ×ˢ (Finset.Ico (2 + 4*((j : ℕ) : ℤ)) (3 + 4*((j : ℕ) : ℤ)))) ∪ ((Finset.Ico (-1 - 2*((j : ℕ) : ℤ)) (0 + 2*((j : ℕ) : ℤ))) ×ˢ (Finset.Ico (3 + 4*((j : ℕ) : ℤ)) (4 + 6*((j : ℕ) : ℤ)))))))) : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, wind_eq_3, region_3, Reg_3, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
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
  rw [card_rect _ _ _ _ (1 + 4*j) (1 + 2*j) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (3 + 6*j) (1 + 0*j) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (4 + 8*j) (0 + 4*j) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (3 + 6*j) (1 + 0*j) (by push_cast; omega) (by push_cast; omega)]
  rw [card_rect _ _ _ _ (1 + 4*j) (1 + 2*j) (by push_cast; omega) (by push_cast; omega)]
  ring

end A402918
