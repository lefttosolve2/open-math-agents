import OMAStatements.S_mo_395670

open Polynomial

private lemma padic_three_ne_zero : (3 : ℚ_[3]) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ℚ_[3]) = 0 := by exact_mod_cast h
  exact (by norm_num : (3 : ℕ) ≠ 0) (Nat.cast_eq_zero.mp this)

private lemma padic_val_three : Padic.valuation (3 : ℚ_[3]) = 1 := by
  simp

private lemma no_sqrt_neg_three : ∀ r : ℚ_[3], r ^ 2 ≠ -3 := by
  intro r hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hr
    exact padic_three_ne_zero (neg_eq_zero.mp hr.symm)
  have hval_neg1 : Padic.valuation (-1 : ℚ_[3]) = 0 := by
    have h1 : Padic.valuation ((-1 : ℚ_[3]) * (-1)) = Padic.valuation (1 : ℚ_[3]) := by
      congr 1; ring
    rw [Padic.valuation_mul (by norm_num) (by norm_num), Padic.valuation_one] at h1
    omega
  have h1 : Padic.valuation (r ^ 2) = Padic.valuation (-3 : ℚ_[3]) := congrArg Padic.valuation hr
  rw [sq, Padic.valuation_mul hr0 hr0,
      show (-3 : ℚ_[3]) = (-1) * 3 by ring,
      Padic.valuation_mul (by norm_num) padic_three_ne_zero,
      hval_neg1, padic_val_three] at h1
  omega

private lemma no_cbrt_three : ∀ r : ℚ_[3], r ^ 3 ≠ 3 := by
  intro r hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hr
    exact padic_three_ne_zero hr.symm
  have h1 : Padic.valuation (r ^ 3) = Padic.valuation (3 : ℚ_[3]) := congrArg Padic.valuation hr
  have hpow : r ^ 3 = r * (r * r) := by ring
  rw [hpow, Padic.valuation_mul hr0 (mul_ne_zero hr0 hr0),
      Padic.valuation_mul hr0 hr0, padic_val_three] at h1
  omega

private lemma exists_root_of_natDegree_eq_one {F : Type*} [Field F] {p : F[X]}
    (hp : p.natDegree = 1) : ∃ r : F, p.eval r = 0 := by
  let a := p.coeff 1
  let b := p.coeff 0
  have ha : a ≠ 0 := by
    change p.coeff 1 ≠ 0
    rw [← hp]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hp_eq : p = C a * X + C b := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hp.le)
  refine ⟨-b / a, ?_⟩
  rw [hp_eq]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [ha]
  ring

private lemma irred_X_sq_add_three : Irreducible (X ^ 2 + C (3 : ℚ_[3])) := by
  have hdeg : (X ^ 2 + C (3 : ℚ_[3])).natDegree = 2 := by
    compute_degree!
  have hne0 : (X ^ 2 + C (3 : ℚ_[3])) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq ha0 |>.mpr ha)
    · by_cases hb : b.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hb0 |>.mpr hb)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one ha1
        have hroot : (X ^ 2 + C (3 : ℚ_[3])).eval r = 0 := by
          rw [hab, eval_mul, hr, zero_mul]
        simp only [eval_add, eval_pow, eval_X, eval_C] at hroot
        exact no_sqrt_neg_three r (eq_neg_of_add_eq_zero_left hroot)

private lemma irred_X_cube_sub_three : Irreducible (X ^ 3 - C (3 : ℚ_[3])) := by
  have hdeg : (X ^ 3 - C (3 : ℚ_[3])).natDegree = 3 := by
    compute_degree!
  have hne0 : (X ^ 3 - C (3 : ℚ_[3])) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq ha0 |>.mpr ha)
    · by_cases hb : b.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hb0 |>.mpr hb)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one ha1
          have hroot : (X ^ 3 - C (3 : ℚ_[3])).eval r = 0 := by
            rw [hab, eval_mul, hr, zero_mul]
          simp only [eval_sub, eval_pow, eval_X, eval_C] at hroot
          exact no_cbrt_three r (sub_eq_zero.mp hroot)
        · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hb1
          have hroot : (X ^ 3 - C (3 : ℚ_[3])).eval r = 0 := by
            rw [hab, eval_mul, hr, mul_zero]
          simp only [eval_sub, eval_pow, eval_X, eval_C] at hroot
          exact no_cbrt_three r (sub_eq_zero.mp hroot)

private lemma inf_eq_bot_of_coprime_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    (A B : IntermediateField F K)
    (hA : Module.finrank F A = 3) (hB : Module.finrank F B = 2) :
    A ⊓ B = ⊥ := by
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F B := Module.finite_of_finrank_pos (by omega)
  let L := A ⊓ B
  have hLA : L ≤ A := inf_le_left
  have hLB : L ≤ B := inf_le_right
  let : Algebra L A := (IntermediateField.inclusion hLA).toAlgebra
  let : Algebra L B := (IntermediateField.inclusion hLB).toAlgebra
  have : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdvdA : Module.finrank F L ∣ 3 := by
    refine ⟨Module.finrank L A, ?_⟩
    rw [Module.finrank_mul_finrank F L A, hA]
  have hdvdB : Module.finrank F L ∣ 2 := by
    refine ⟨Module.finrank L B, ?_⟩
    rw [Module.finrank_mul_finrank F L B, hB]
  have h1 : Module.finrank F L = 1 := by
    have hle1 : Module.finrank F L ≤ 2 := Nat.le_of_dvd (by norm_num) hdvdB
    have hpos : 0 < Module.finrank F L := Nat.pos_of_dvd_of_pos hdvdB (by norm_num)
    interval_cases Module.finrank F L
    · rfl
    · norm_num at hdvdA
  exact IntermediateField.finrank_eq_one_iff.mp h1

theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  let K := AlgebraicClosure ℚ_[3]
  have hdeg2 : ((X ^ 2 + C (3 : ℚ_[3])).map (algebraMap ℚ_[3] K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ_[3] K).injective]
    have : (X ^ 2 + C (3 : ℚ_[3])).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), this]
    norm_num
  have hdeg3 : ((X ^ 3 - C (3 : ℚ_[3])).map (algebraMap ℚ_[3] K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ_[3] K).injective]
    have : (X ^ 3 - C (3 : ℚ_[3])).natDegree = 3 := by compute_degree!
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), this]
    norm_num
  obtain ⟨β, hβroot⟩ := IsAlgClosed.exists_root _ hdeg2
  obtain ⟨α, hαroot⟩ := IsAlgClosed.exists_root _ hdeg3
  have hβ : β ^ 2 = -3 := by
    have h1 : aeval β (X ^ 2 + C (3 : ℚ_[3])) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map]
    simp only [map_add, map_pow, aeval_X, map_ofNat] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hα : α ^ 3 = 3 := by
    have h1 : aeval α (X ^ 3 - C (3 : ℚ_[3])) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map]
    simp only [map_sub, map_pow, aeval_X, map_ofNat] at h1
    exact sub_eq_zero.mp h1
  let γ : K := α * (β - 1) / 2
  have h2ne0 : (2 : K) ≠ 0 := by norm_num
  have hγ : γ ^ 3 = 3 := by
    dsimp only [γ]
    rw [div_pow, mul_pow, hα]
    have hcube : (β - 1) ^ 3 = 8 := by
      calc (β - 1) ^ 3 = β ^ 2 * β - 3 * β ^ 2 + 3 * β - 1 := by ring
        _ = (-3) * β - 3 * (-3) + 3 * β - 1 := by rw [hβ]
        _ = 8 := by ring
    rw [hcube]
    rw [div_eq_iff (pow_ne_zero 3 h2ne0)]
    norm_num
  have hminβ : minpoly ℚ_[3] β = X ^ 2 + C (3 : ℚ_[3]) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic irred_X_sq_add_three ?_ ?_
    · simp only [map_add, map_pow, aeval_X, map_ofNat, hβ, neg_add_cancel]
    · exact monic_X_pow_add_C 3 (by norm_num)
  have hminα : minpoly ℚ_[3] α = X ^ 3 - C (3 : ℚ_[3]) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic irred_X_cube_sub_three ?_ ?_
    · simp only [map_sub, map_pow, aeval_X, map_ofNat, hα, sub_self]
    · exact monic_X_pow_sub_C 3 (by norm_num)
  have hminγ : minpoly ℚ_[3] γ = X ^ 3 - C (3 : ℚ_[3]) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic irred_X_cube_sub_three ?_ ?_
    · simp only [map_sub, map_pow, aeval_X, map_ofNat, hγ, sub_self]
    · exact monic_X_pow_sub_C 3 (by norm_num)
  let E : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {β}
  let E₁ : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {α}
  let E₂ : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {γ}
  have hfinE : Module.finrank ℚ_[3] E = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hminβ]
    compute_degree!
  have hfinE₁ : Module.finrank ℚ_[3] E₁ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hminα]
    compute_degree!
  have hfinE₂ : Module.finrank ℚ_[3] E₂ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral γ), hminγ]
    compute_degree!
  refine ⟨E, E₁, E₂, hfinE,
    Module.finite_of_finrank_pos (by rw [hfinE₁]; norm_num),
    Module.finite_of_finrank_pos (by rw [hfinE₂]; norm_num),
    inf_eq_bot_of_coprime_finrank E₁ E hfinE₁ hfinE,
    inf_eq_bot_of_coprime_finrank E₂ E hfinE₂ hfinE,
    ?_, by rw [hfinE₁]; norm_num, by rw [hfinE₂]; norm_num⟩
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  have hαne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hα
    exact (by norm_num : (0 : K) ≠ 3) hα
  have hβeq : β = 2 * γ / α + 1 := by
    dsimp only [γ]
    have h1 : 2 * (α * (β - 1) / 2) = α * (β - 1) := mul_div_cancel₀ _ h2ne0
    rw [h1, mul_div_cancel_left₀ _ hαne0]
    ring
  rw [hβeq]
  have hαmem : α ∈ E₁ ⊔ E₂ :=
    (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (IntermediateField.subset_adjoin ℚ_[3] {α} rfl)
  have hγmem : γ ∈ E₁ ⊔ E₂ :=
    (le_sup_right : E₂ ≤ E₁ ⊔ E₂) (IntermediateField.subset_adjoin ℚ_[3] {γ} rfl)
  exact (E₁ ⊔ E₂).add_mem
    ((E₁ ⊔ E₂).div_mem ((E₁ ⊔ E₂).mul_mem (by exact_mod_cast (E₁ ⊔ E₂).natCast_mem 2) hγmem) hαmem)
    (E₁ ⊔ E₂).one_mem
