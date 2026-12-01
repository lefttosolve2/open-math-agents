import OMAStatements.S_mo_34341

open Matrix

private lemma quadratic_formula {n : ℕ} (d w x : Fin n → ℝ) :
    OMA.S_mo_34341.quadratic (diagonal d - vecMulVec w w) x =
      (∑ i : Fin n, d i * (x i) ^ 2) - (∑ i : Fin n, w i * x i) ^ 2 := by
  unfold OMA.S_mo_34341.quadratic
  simp only [dotProduct, sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  · rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem OMA.solution : type_of% @OMA.S_mo_34341.main := by
  intro n d w x hd hw hw0 hx hx0 π
  rw [quadratic_formula, quadratic_formula]
  have h1 : ∑ i : Fin n, d i * (x i) ^ 2 ≤ ∑ i : Fin n, d i * ((x ∘ π) i) ^ 2 := by
    have hanti : Antivary d (fun i => (x i) ^ 2) := by
      intro i j hij
      have hle : i ≤ j := by
        by_contra hlt
        have hji : j ≤ i := le_of_not_ge hlt
        have hxj : x j ≤ x i := hx hji
        have hsq : (x j) ^ 2 ≤ (x i) ^ 2 := by nlinarith [hx0 j, hx0 i]
        exact absurd hij (not_lt_of_ge hsq)
      exact hd hle
    simpa [smul_eq_mul, Function.comp_apply] using hanti.sum_smul_le_sum_smul_comp_perm (σ := π)
  have h2 : ∑ i : Fin n, w i * (x ∘ π) i ≤ ∑ i : Fin n, w i * x i := by
    have hmono : Monovary w x := by
      intro i j hij
      have hle : i ≤ j := by
        by_contra hlt
        have hji : j ≤ i := le_of_not_ge hlt
        exact absurd hij (not_lt_of_ge (hx hji))
      exact hw hle
    simpa [smul_eq_mul, Function.comp_apply] using hmono.sum_smul_comp_perm_le_sum_smul (σ := π)
  have h2nonneg : 0 ≤ ∑ i : Fin n, w i * (x ∘ π) i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hx0 (π i))
  have h2sq : (∑ i : Fin n, w i * (x ∘ π) i) ^ 2 ≤ (∑ i : Fin n, w i * x i) ^ 2 :=
    pow_le_pow_left₀ h2nonneg h2 2
  linarith
