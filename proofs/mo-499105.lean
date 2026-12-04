import OMAStatements.S_mo_499105

open OMA.S_mo_499105

namespace OMA.Work499105

lemma coeff_eval_pow {F : Type*} [Field F] (k : ℕ) (p : Polynomial F) (j : ℤ)
    (hj : 0 < j) :
    (Polynomial.eval₂ (HahnSeries.C : F →+* LaurentSeries F) (rootT F ^ k) p).coeff j = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, HahnSeries.coeff_add, hp, hq, add_zero]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, ← pow_mul]
    simp only [rootT, HahnSeries.C_apply, HahnSeries.single_pow, one_pow,
      HahnSeries.single_mul_single, zero_add, mul_one]
    apply HahnSeries.coeff_single_of_ne
    simp only [nsmul_eq_mul]
    have h : (↑(k * n) : ℤ) ≥ 0 := by positivity
    omega

lemma abs_le_mul {F : Type*} [Field F] [Fintype F] {d x : LaurentSeries F}
    (hd : d ≠ 0) (hx : x ≠ 0) (ho : x.order ≤ 0) :
    seriesAbs d ≤ seriesAbs (d * x) := by
  have hc : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card F by positivity),
      Real.sqrt_nonneg (Fintype.card F : ℝ)]
  simp only [seriesAbs, if_neg hd, if_neg (mul_ne_zero hd hx), HahnSeries.order_mul hd hx]
  apply zpow_le_zpow_right₀ hs
  omega

noncomputable def scale {F : Type*} [Field F] : Fin 3 → LaurentSeries F :=
  ![rootT F, rootT F, (rootT F ^ (2 : ℕ))⁻¹]

lemma scale_ne_zero {F : Type*} [Field F] (j : Fin 3) : (scale j : LaurentSeries F) ≠ 0 := by
  have h : rootT F ≠ 0 := by simp [rootT]
  fin_cases j <;> simp [scale, h]

lemma axis_mem {F : Type*} [Field F] (a : LaurentSeries F) (j : Fin 3) :
    Pi.single j (scale j) ∈ scaledPolynomials a := by
  refine ⟨Pi.single j 1, ?_⟩
  funext t
  change (Matrix.mulVec (Matrix.diagonal scale)
    (fun l => Polynomial.eval₂ HahnSeries.C a ((Pi.single j 1 : Fin 3 → Polynomial F) l))) t = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : t = j
  · subst t
    simp
  · simp [Pi.single_eq_of_ne h]

lemma axis_expand {F : Type*} [Field F] (v : Fin 3 → LaurentSeries F) :
    (∑ j : Fin 3, (v j / scale j) • Pi.single j (scale j)) = v := by
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single t]
  · simp [div_mul_cancel₀ _ (scale_ne_zero t)]
  · intro j _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

lemma span_ball_le {F : Type*} [Field F] [Fintype F] (k : ℕ) (a : LaurentSeries F)
    (r : ℝ) (hr : 0 ≤ r) :
    Submodule.span (LaurentSeries F)
        {v ∈ scaledPolynomials (rootT F ^ k) | ∀ j, seriesAbs (v j) ≤ r} ≤
      Submodule.span (LaurentSeries F)
        {v ∈ scaledPolynomials a | ∀ j, seriesAbs (v j) ≤ r} := by
  apply Submodule.span_le.mpr
  intro v hv
  have hvball : ∀ j, seriesAbs (v j) ≤ r := hv.2
  obtain ⟨p, hp⟩ := hv.1
  change Matrix.mulVec (Matrix.diagonal scale)
    (fun l => Polynomial.eval₂ HahnSeries.C (rootT F ^ k) (p l)) = v at hp
  rw [← axis_expand v]
  apply Submodule.sum_mem
  intro j _
  by_cases hz : v j = 0
  · simp [hz]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨axis_mem a j, ?_⟩
  have heq : v j = scale j * Polynomial.eval₂ HahnSeries.C (rootT F ^ k) (p j) := by
    rw [← hp, Matrix.mulVec_diagonal]
  have hx : Polynomial.eval₂ HahnSeries.C (rootT F ^ k) (p j) ≠ 0 := by
    intro h
    exact hz (by simp [heq, h])
  have ho : (Polynomial.eval₂ HahnSeries.C (rootT F ^ k) (p j)).order ≤ 0 := by
    by_contra! h
    exact hx (HahnSeries.coeff_order_eq_zero.mp (coeff_eval_pow k (p j) _ h))
  have hj : seriesAbs (scale j : LaurentSeries F) ≤ r :=
    (abs_le_mul (scale_ne_zero j) hx ho).trans (heq ▸ hvball j)
  intro t
  by_cases ht : t = j
  · subst t
    simpa using hj
  · simpa [Pi.single_eq_of_ne ht, seriesAbs] using hr

end OMA.Work499105

open OMA.Work499105

theorem OMA.solution : type_of% @OMA.S_mo_499105.main := by
  intro F _ _ i _ _
  unfold successiveMinimum
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  by_cases hr : 0 ≤ r
  · have hs : Submodule.span (LaurentSeries F)
          {v ∈ scaledPolynomials (rootT F) | ∀ j, seriesAbs (v j) ≤ r} =
        Submodule.span (LaurentSeries F)
          {v ∈ scaledPolynomials (rootT F ^ (2 : ℕ)) | ∀ j, seriesAbs (v j) ≤ r} := by
      apply le_antisymm
      · simpa only [pow_one] using span_ball_le 1 (rootT F ^ (2 : ℕ)) r hr
      · exact span_ball_le 2 (rootT F) r hr
    rw [hs]
  · simp [hr]
