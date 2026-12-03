import OMAStatements.S_mo_207060

namespace OMA.P_mo_207060

open OMA.S_mo_207060

theorem solution : ∀ v ω p q : Fin 3 → ℝ,
    p ≠ q → v + crossProduct ω p = 0 → v + crossProduct ω q = 0 →
    crossProduct ω (p - q) = 0 ∧ ¬ LinearIndependent ℝ ![ω, p - q] := by
  intro v ω p q hpq hp hq
  have hcross : crossProduct ω (p - q) = 0 := by
    rw [map_sub]
    have h1 : crossProduct ω p = -v := eq_neg_of_add_eq_zero_right hp
    have h2 : crossProduct ω q = -v := eq_neg_of_add_eq_zero_right hq
    rw [h1, h2, sub_self]
  refine ⟨hcross, ?_⟩
  intro hli
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have h0 : ω 1 * (p - q) 2 - ω 2 * (p - q) 1 = 0 := by
    simpa [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one] using congr_fun hcross 0
  have h1 : ω 2 * (p - q) 0 - ω 0 * (p - q) 2 = 0 := by
    simpa [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one] using congr_fun hcross 1
  have h2 : ω 0 * (p - q) 1 - ω 1 * (p - q) 0 = 0 := by
    simpa [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one] using congr_fun hcross 2
  have hex : ∃ i : Fin 3, (p - q) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  simp only [Pi.sub_apply] at h0 h1 h2
  have hdep : (p - q) k • ω + (-ω k) • (p - q) = 0 := by
    ext i
    fin_cases k <;> fin_cases i <;> simp <;> linarith
  have hc := Fintype.linearIndependent_iff.mp hli ![(p - q) k, -ω k]
    (by simpa [Fin.sum_univ_two] using hdep) 0
  simp at hc
  exact hk hc

end OMA.P_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := OMA.P_mo_207060.solution
