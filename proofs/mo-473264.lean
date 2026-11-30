import OMAStatements.S_mo_473264

namespace OMA.X_mo_473264
open OMA.S_mo_473264

theorem colOf_t {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (c : {c : ℕ × ℕ // c ∈ μ}) :
    colOf t (t c) = c.1.2 := by simp [colOf, cellOf]

theorem col_card {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (r j : ℕ) (h : (r, j) ∈ μ) :
    r + 1 ≤ (column t j).card := by
  have hmem : ∀ r' ∈ Finset.range (r + 1), (r', j) ∈ μ := fun r' hr' =>
    μ.up_left_mem (by simp at hr'; omega) le_rfl h
  calc r + 1 = (Finset.range (r + 1)).card := by simp
    _ ≤ (column t j).card := by
      apply Finset.card_le_card_of_injOn
        (fun r' => if hr : (r', j) ∈ μ then t ⟨(r', j), hr⟩ else t ⟨(r, j), h⟩)
      · intro r' hr'
        have := hmem r' hr'
        simp only [Finset.coe_range, Set.mem_Iio] at hr'
        simp only [dif_pos this, column, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, colOf_t]
      · intro a ha b hb hab
        have ha' := hmem a ha; have hb' := hmem b hb
        simp only [dif_pos ha', dif_pos hb'] at hab
        have := t.injective hab
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
        exact this.1

theorem row_lt {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (j : ℕ) (y : Fin n)
    (hy : colOf t y = j ∨ colOf t y = j + 1) : rowOf t y < (column t j).card := by
  have hc : (cellOf t y) ∈ μ := (t.symm y).2
  have hj : (rowOf t y, j) ∈ μ := by
    rcases hy with h | h
    · have : cellOf t y = (rowOf t y, j) := by
        rw [← h]; rfl
      rw [← this]; exact hc
    · have : cellOf t y = (rowOf t y, j + 1) := by
        rw [← h]; rfl
      exact μ.up_left_mem le_rfl (Nat.le_succ j) (this ▸ hc)
  have := col_card t (rowOf t y) j hj
  omega

theorem symm_col {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ colStab t) (k : ℕ) (x : Fin n) (hx : x ∈ column t k) : σ.symm x ∈ column t k := by
  have h := hσ k
  rw [← h] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simpa using hy

end OMA.X_mo_473264

open OMA.X_mo_473264 OMA.S_mo_473264 in
theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  have hrow : ∀ x : Fin n, rowOf (actOn σ t) x = rowOf t (σ.symm x) := by
    intro x; rfl
  have hmaps : ∀ x ∈ A ∪ B, rowOf (actOn σ t) x ∈ Finset.range (column t j).card := by
    intro x hx
    rw [hrow, Finset.mem_range]
    apply row_lt
    rcases Finset.mem_union.mp hx with h | h
    · left
      have := symm_col t σ hσ j x (hA h)
      simpa [column] using this
    · right
      have := symm_col t σ hσ (j + 1) x (hB h)
      simpa [column] using this
  obtain ⟨a, ha, b, hb, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hcard) hmaps
  exact ⟨a, ha, b, hb, hne, heq⟩
