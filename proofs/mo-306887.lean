import OMAStatements.S_mo_306887

namespace OMA.P_mo_306887

open OMA.S_mo_306887

theorem solution : ∀ (m : ℕ) (a l : Fin m → ℝ) (g : ℝ),
    (∀ i, 0 < l i) → 0 < g →
    let R := (∑ i, a i ^ 2 / l i) + 1 / g
    0 < 1 / R ∧ 1 / R ≤ g := by
  intro m a l g hl hg
  dsimp only
  have hsum : 0 ≤ ∑ i : Fin m, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hg_inv : 0 < 1 / g := one_div_pos.mpr hg
  have hR_ge : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  have hR_pos : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := lt_of_lt_of_le hg_inv hR_ge
  refine ⟨one_div_pos.mpr hR_pos, ?_⟩
  rw [div_le_iff₀ hR_pos]
  have h1 : 1 = g * (1 / g) := by field_simp [hg.ne']
  nlinarith

end OMA.P_mo_306887

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := OMA.P_mo_306887.solution
