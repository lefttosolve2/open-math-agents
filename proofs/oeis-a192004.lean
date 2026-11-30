import OMAStatements.S_oeis_a192004

-- Problem: A192004: Alternating row sums of array A187360: minimal polynomial of 2*cos(Pi/n) evaluated for x=-1.
-- Upstream: formal-conjectures statements/oeis-a192004.lean:0 (declaration OMA.S_oeis_a192004.main)
-- Credit: @theogvicko (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial
open scoped BigOperators

private lemma a_one : OMA.S_oeis_a192004.a 1 = 1 := by
  unfold OMA.S_oeis_a192004.a
  have hval : (2 : ℝ) * Real.cos (Real.pi / (1 : ℕ)) = algebraMap ℚ ℝ (-2 : ℚ) := by
    simp [Real.cos_pi]
  rw [hval, minpoly.eq_X_sub_C]
  norm_num

private lemma prim_three_quad {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    η ^ 2 + η + 1 = 0 := by
  have h1 := hη.isRoot_cyclotomic (by decide : 0 < 3)
  rw [Polynomial.IsRoot.def, cyclotomic_prime ℂ 3] at h1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, eval_add, eval_one, eval_X, eval_pow] at h1
  linear_combination h1

private lemma aeval_expand' (k : ℕ) (p : Polynomial ℚ) (z : ℂ) :
    aeval z (expand ℚ k p) = aeval (z ^ k) p := by
  rw [aeval_def, eval₂_eq_eval_map, map_expand, expand_eval, ← eval₂_eq_eval_map, ← aeval_def]

private noncomputable def recipLift (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    C (P.coeff j) * X ^ (P.natDegree - j) * (X ^ 2 + 1) ^ j

private lemma recipLift_aeval (P : Polynomial ℚ) {z : ℂ} (hz : z ≠ 0) :
    aeval z (recipLift P) = z ^ P.natDegree * aeval (z + z⁻¹) P := by
  unfold recipLift
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, Algebra.smul_def]
  have hpow : z ^ (P.natDegree - j) * (z ^ 2 + 1) ^ j = z ^ P.natDegree * (z + z⁻¹) ^ j := by
    have hsplit : z ^ P.natDegree = z ^ (P.natDegree - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hsplit, mul_assoc, ← mul_pow]
    congr 1
    congr 1
    field_simp
  linear_combination (algebraMap ℚ ℂ (P.coeff j)) * hpow

private lemma recipLift_monic_and_natDegree {P : Polynomial ℚ} (hP : P.Monic) :
    (recipLift P).Monic ∧ (recipLift P).natDegree = 2 * P.natDegree := by
  unfold recipLift
  rw [Finset.sum_range_succ]
  set S := ∑ j ∈ Finset.range P.natDegree,
    C (P.coeff j) * X ^ (P.natDegree - j) * (X ^ 2 + 1) ^ j
  have hlead : C (P.coeff P.natDegree) * X ^ (P.natDegree - P.natDegree) *
      (X ^ 2 + 1) ^ P.natDegree = (X ^ 2 + 1 : Polynomial ℚ) ^ P.natDegree := by
    rw [Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff, hP.leadingCoeff, map_one,
      one_mul]
  rw [hlead]
  have hX2_monic : (X ^ 2 + 1 : Polynomial ℚ).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℚ) (show 2 ≠ 0 by decide))
  have hX2_deg : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have htop_monic : ((X ^ 2 + 1 : Polynomial ℚ) ^ P.natDegree).Monic :=
    hX2_monic.pow P.natDegree
  have htop_deg : ((X ^ 2 + 1 : Polynomial ℚ) ^ P.natDegree).natDegree = 2 * P.natDegree := by
    rw [Polynomial.natDegree_pow, hX2_deg, mul_comm]
  have hS_lt : S.degree < ((X ^ 2 + 1 : Polynomial ℚ) ^ P.natDegree).degree := by
    rw [Polynomial.degree_eq_natDegree htop_monic.ne_zero, htop_deg]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    have hjlt : j < P.natDegree := Finset.mem_range.mp hj
    have hdeg_pow : ((X ^ 2 + 1 : Polynomial ℚ) ^ j).degree = ((2 * j : ℕ) : WithBot ℕ) := by
      have hmon : ((X ^ 2 + 1 : Polynomial ℚ) ^ j).Monic := hX2_monic.pow j
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_pow, hX2_deg, mul_comm]
    have h1 : (C (P.coeff j) * X ^ (P.natDegree - j) * (X ^ 2 + 1) ^ j).degree ≤
        ((P.natDegree - j + 2 * j : ℕ) : WithBot ℕ) := by
      have hC : (C (P.coeff j)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      have hX : (X ^ (P.natDegree - j) : Polynomial ℚ).degree ≤
          ((P.natDegree - j : ℕ) : WithBot ℕ) := Polynomial.degree_X_pow_le _
      have hCX : (C (P.coeff j) * X ^ (P.natDegree - j)).degree ≤
          ((P.natDegree - j : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have := add_le_add hC hX
        simpa using this
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [hdeg_pow]
      exact add_le_add hCX (le_refl _)
    refine h1.trans_lt ?_
    exact_mod_cast (show P.natDegree - j + 2 * j < 2 * P.natDegree by omega)
  constructor
  · rw [add_comm]
    exact htop_monic.add_of_left hS_lt
  · rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hS_lt, htop_deg]

private lemma cos_minpoly_lift_eq_cyclotomic {n : ℕ} (hn : 2 ≤ n) :
    let P := minpoly ℚ ((2 : ℝ) * Real.cos (Real.pi / (n : ℝ)))
    recipLift P = cyclotomic (2 * n) ℚ ∧ 2 * P.natDegree = Nat.totient (2 * n) := by
  intro P
  have h2n_pos : 0 < 2 * n := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ))
  have hprim : IsPrimitiveRoot ζ (2 * n) := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  let xR : ℝ := 2 * Real.cos (Real.pi / (n : ℝ))
  let xC : ℂ := (xR : ℂ)
  have hζ_arg : (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) =
      ((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  have hζ_sum : ζ + ζ⁻¹ = xC := by
    dsimp [ζ, xC, xR]
    rw [hζ_arg, ← Complex.exp_neg, ← neg_mul]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hmin_eq : minpoly ℚ xC = P := by
    dsimp [P, xC, xR]
    exact minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective xR
  have hζ_int : IsIntegral ℚ ζ := (hprim.isIntegral h2n_pos).tower_top
  have hζinv_int : IsIntegral ℚ ζ⁻¹ := by
    have hpow : ζ⁻¹ = ζ ^ (2 * n - 1) := by
      apply mul_left_cancel₀ hζ_ne
      rw [mul_inv_cancel₀ hζ_ne, ← pow_succ', Nat.sub_add_cancel (by omega), hprim.pow_eq_one]
    rw [hpow]
    exact hζ_int.pow _
  have hxC_int : IsIntegral ℚ xC := by
    rw [← hζ_sum]
    exact hζ_int.add hζinv_int
  have hxR_int : IsIntegral ℚ xR := by
    have h1 : IsIntegral ℚ (IsScalarTower.toAlgHom ℚ ℝ ℂ xR) := hxC_int
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective).mp h1
  have hP_monic : P.Monic := minpoly.monic hxR_int
  have hQ_props := recipLift_monic_and_natDegree hP_monic
  have hQ_monic : (recipLift P).Monic := hQ_props.1
  have hQ_deg : (recipLift P).natDegree = 2 * P.natDegree := hQ_props.2
  have hQ_root : aeval ζ (recipLift P) = 0 := by
    rw [recipLift_aeval P hζ_ne, hζ_sum, ← hmin_eq, minpoly.aeval, mul_zero]
  have hcyc_eq : cyclotomic (2 * n) ℚ = minpoly ℚ ζ :=
    cyclotomic_eq_minpoly_rat hprim h2n_pos
  have hdvd : cyclotomic (2 * n) ℚ ∣ recipLift P := by
    rw [hcyc_eq]
    exact minpoly.dvd ℚ ζ hQ_root
  have hle1 : Nat.totient (2 * n) ≤ 2 * P.natDegree := by
    rw [← natDegree_cyclotomic (2 * n) ℚ, ← hQ_deg]
    exact Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {xC}
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [← hζ_sum]
    have hmem : ζ ∈ L := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
    exact L.add_mem hmem (L.inv_mem hmem)
  have hζ_not_K : ζ ∉ K := by
    intro hmem
    let R_sub : IntermediateField ℚ ℂ :=
      { Complex.ofRealHom.fieldRange with
        algebraMap_mem' := fun q => ⟨(q : ℝ), by simp⟩ }
    have hK_real : K ≤ R_sub := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨xR, rfl⟩
    obtain ⟨r, hr⟩ := hK_real hmem
    have him : ζ.im = Real.sin (Real.pi / (n : ℝ)) := by
      dsimp [ζ]
      rw [hζ_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        exact div_lt_self Real.pi_pos hn1
    have hr_im : (Complex.ofRealHom r).im = 0 := Complex.ofReal_im r
    rw [hr, him] at hr_im
    linarith
  have hfinK : Module.finrank ℚ K = P.natDegree := by
    rw [IntermediateField.adjoin.finrank hxC_int, hmin_eq]
  have hfinL : Module.finrank ℚ L = Nat.totient (2 * n) := by
    rw [IntermediateField.adjoin.finrank hζ_int, ← hcyc_eq, natDegree_cyclotomic]
  let _ : Algebra K L := RingHom.toAlgebra (Subsemiring.inclusion hKL)
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hζ_int
  have _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hKL_ge2 : 2 ≤ Module.finrank K L := by
    by_contra hlt
    have hne0 : Module.finrank K L ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      rw [hfinL] at hmul
      have : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr h2n_pos
      omega
    have h1 : Module.finrank K L = 1 := by omega
    have hspan : Submodule.span K ({(1 : L)} : Set L) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0), h1]
    have hζL : ζ ∈ L := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
    have hmem : (⟨ζ, hζL⟩ : L) ∈ Submodule.span K ({(1 : L)} : Set L) := by
      rw [hspan]
      trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval : (c : ℂ) = ζ := by
      have h1 : algebraMap K L c = ⟨ζ, hζL⟩ := by simpa [Algebra.smul_def] using hc
      exact congrArg Subtype.val h1
    exact hζ_not_K (hval ▸ c.property)
  have hdeg_eq : 2 * P.natDegree = Nat.totient (2 * n) := by
    rw [hfinK, hfinL] at hmul
    nlinarith
  refine ⟨?_, hdeg_eq⟩
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic (2 * n) ℚ) hQ_monic hdvd
    (by rw [hQ_deg, natDegree_cyclotomic, hdeg_eq])

private lemma master_cyclotomic_eq {n : ℕ} (hn : 2 ≤ n) {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    aeval η (cyclotomic (2 * n) ℚ) =
      η ^ (Nat.totient (2 * n) / 2) * (OMA.S_oeis_a192004.a n : ℂ) := by
  have hη_ne : η ≠ 0 := hη.ne_zero (by decide)
  have hη_quad : η ^ 2 + η + 1 = 0 := prim_three_quad hη
  have hη_sum : η + η⁻¹ = (-1 : ℂ) := by
    apply mul_left_cancel₀ hη_ne
    have hmul : η * (η + η⁻¹) = η ^ 2 + 1 := by
      rw [mul_add, mul_inv_cancel₀ hη_ne, pow_two]
    rw [hmul]
    linear_combination hη_quad
  have hlift := cos_minpoly_lift_eq_cyclotomic hn
  dsimp only at hlift
  set P := minpoly ℚ ((2 : ℝ) * Real.cos (Real.pi / (n : ℝ)))
  rw [← hlift.1, recipLift_aeval P hη_ne, hη_sum]
  have hd : P.natDegree = Nat.totient (2 * n) / 2 := by omega
  rw [hd]
  congr 1
  unfold OMA.S_oeis_a192004.a
  rw [show (-1 : ℂ) = algebraMap ℚ ℂ (-1 : ℚ) by norm_num, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rfl

private lemma totient_even_of_ge_two {n : ℕ} (hn : 2 ≤ n) : Even (Nat.totient (2 * n)) :=
  Nat.totient_even (by omega)

private lemma cyclotomic_pow_two_eval {r : ℕ} (hr : 1 ≤ r) {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    aeval η (cyclotomic (2 * 2 ^ r) ℚ) =
      η ^ (Nat.totient (2 * 2 ^ r) / 2) * (-1 : ℂ) := by
  have h2r : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
  rw [h2r]
  have hcyc : cyclotomic (2 ^ (r + 1)) ℚ = X ^ (2 ^ r) + 1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  rw [hcyc]
  simp only [map_add, map_pow, map_one, aeval_X]
  have htot : Nat.totient (2 ^ (r + 1)) / 2 = 2 ^ (r - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos r)]
    have h1 : 2 ^ r * (2 - 1) = 2 ^ (r - 1) * 2 := by
      cases r with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [Nat.succ_sub_one, h1, Nat.mul_div_cancel _ (by decide)]
  rw [htot]
  have hcop : Nat.Coprime (2 ^ r) 3 := Nat.Coprime.pow_left r (by decide)
  have hηr : IsPrimitiveRoot (η ^ (2 ^ r)) 3 := hη.pow_of_coprime (2 ^ r) hcop
  have hquad : (η ^ (2 ^ r)) ^ 2 + η ^ (2 ^ r) + 1 = 0 := prim_three_quad hηr
  have hpow_eq : (η ^ (2 ^ r)) ^ 2 = η ^ (2 ^ (r - 1)) := by
    rw [← pow_mul]
    have hexp : 2 ^ r * 2 = 3 * 2 ^ (r - 1) + 2 ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hexp, pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
  linear_combination hquad - hpow_eq

private lemma cyclotomic_three_mul_pow_two_eval (r : ℕ) {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    aeval η (cyclotomic (2 * (3 * 2 ^ r)) ℚ) =
      η ^ (Nat.totient (2 * (3 * 2 ^ r)) / 2) * (-2 : ℂ) := by
  induction r generalizing η with
  | zero =>
    have h6 : 2 * (3 * 2 ^ 0) = 6 := by norm_num
    rw [h6, cyclotomic_six]
    have htot : Nat.totient 6 / 2 = 1 := by decide
    rw [htot, pow_one]
    simp only [map_add, map_sub, map_pow, map_one, aeval_X]
    have hquad : η ^ 2 + η + 1 = 0 := prim_three_quad hη
    linear_combination hquad
  | succ k ih =>
    have hmul : 2 * (3 * 2 ^ (k + 1)) = (2 * (3 * 2 ^ k)) * 2 := by ring
    rw [hmul, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_mul_right 2 _) ℚ]
    rw [aeval_expand']
    have hη2 : IsPrimitiveRoot (η ^ 2) 3 := hη.pow_of_coprime 2 (by decide)
    rw [ih hη2, ← pow_mul]
    have htot : Nat.totient (2 * (3 * 2 ^ k) * 2) / 2 = 2 * (Nat.totient (2 * (3 * 2 ^ k)) / 2) := by
      rw [mul_comm (2 * (3 * 2 ^ k)) 2,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 _)]
      have hev : Even (Nat.totient (2 * (3 * 2 ^ k))) :=
        totient_even_of_ge_two (by have := Nat.one_le_pow k 2 (by decide); omega)
      obtain ⟨t, ht⟩ := hev
      omega
    rw [htot]

private lemma a_eq_one_of_nine_dvd {n : ℕ} (hn : 2 ≤ n) (h9 : 9 ∣ n) :
    OMA.S_oeis_a192004.a n = 1 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨m, rfl⟩ := h9
  have h3m : 2 * (9 * m) = (2 * (3 * m)) * 3 := by ring
  have h3dvd : 3 ∣ 2 * (3 * m) := ⟨2 * m, by ring⟩
  have hval : aeval ω (cyclotomic (2 * (9 * m)) ℚ) = 1 := by
    rw [h3m, ← cyclotomic_expand_eq_cyclotomic Nat.prime_three h3dvd ℚ, aeval_expand',
      hω.pow_eq_one]
    have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * (3 * m) := by
      intro p hp k heq
      have h2dvd : 2 ∣ p ^ k := by rw [heq]; exact ⟨3 * m, by ring⟩
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p |>.symm
      subst hp2
      have h3dvd2 : 3 ∣ 2 ^ k := by rw [heq]; exact ⟨2 * m, by ring⟩
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd2
      omega
    have h1 := eval_one_cyclotomic_not_prime_pow (R := ℚ) hnotpp
    have hcast : aeval (1 : ℂ) (cyclotomic (2 * (3 * m)) ℚ) =
        ((eval 1 (cyclotomic (2 * (3 * m)) ℚ) : ℚ) : ℂ) := by
      rw [show (1 : ℂ) = algebraMap ℚ ℂ (1 : ℚ) by norm_num, Polynomial.aeval_algebraMap_apply,
        Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
      rfl
    rw [hcast, h1]
    simp
  have h3tot : 3 ∣ Nat.totient (2 * (9 * m)) / 2 := by
    have h18 : 18 ∣ 2 * (9 * m) := ⟨m, by ring⟩
    have h6 : Nat.totient 18 ∣ Nat.totient (2 * (9 * m)) := Nat.totient_dvd_of_dvd h18
    have ht18 : Nat.totient 18 = 6 := by decide
    rw [ht18] at h6
    obtain ⟨t, ht⟩ := h6
    rw [ht]
    exact ⟨t, by omega⟩
  obtain ⟨t, ht⟩ := h3tot
  have hpow1 : ω ^ (Nat.totient (2 * (9 * m)) / 2) = 1 := by
    rw [ht, pow_mul, hω.pow_eq_one, one_pow]
  have hmast := master_cyclotomic_eq hn hω
  rw [hval, hpow1, one_mul] at hmast
  exact_mod_cast hmast.symm

private lemma a_eq_one_of_prime_ge_five_dvd :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → OMA.S_oeis_a192004.a n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 p hp hp5 hdvd
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
    have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hω_ne : ω ≠ 0 := hω.ne_zero (by decide)
    have hcop_p3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
    have hωp : IsPrimitiveRoot (ω ^ p) 3 := hω.pow_of_coprime p hcop_p3
    obtain ⟨m, rfl⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      simp at hn1
    have hpm_ge2 : 2 ≤ p * m := by nlinarith
    have hmast_n := master_cyclotomic_eq hpm_ge2 hω
    by_cases hpm : p ∣ m
    · have hm_lt : m < p * m := lt_mul_of_one_lt_left (by omega) (by omega)
      have ham : OMA.S_oeis_a192004.a m = 1 := ih m hm_lt hm_pos p hp hp5 hpm
      have hm_ge2 : 2 ≤ m := by
        have := Nat.le_of_dvd (by omega) hpm
        omega
      have h2pm : 2 * (p * m) = (2 * m) * p := by ring
      have hp_dvd_2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
      have heval : aeval ω (cyclotomic (2 * (p * m)) ℚ) =
          aeval (ω ^ p) (cyclotomic (2 * m) ℚ) := by
        rw [h2pm, ← cyclotomic_expand_eq_cyclotomic hp hp_dvd_2m ℚ, aeval_expand']
      rw [heval, master_cyclotomic_eq hm_ge2 hωp, ham, Rat.cast_one, mul_one, ← pow_mul] at hmast_n
      have htot : Nat.totient (2 * (p * m)) / 2 = p * (Nat.totient (2 * m) / 2) := by
        rw [h2pm, mul_comm (2 * m) p, Nat.totient_mul_of_prime_of_dvd hp hp_dvd_2m]
        obtain ⟨t, ht⟩ := totient_even_of_ge_two hm_ge2
        rw [ht, show p * (t + t) = 2 * (p * t) by ring, show t + t = 2 * t by ring,
          Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      rw [htot] at hmast_n
      have hpow_ne : ω ^ (p * (Nat.totient (2 * m) / 2)) ≠ 0 := pow_ne_zero _ hω_ne
      have h1 : (OMA.S_oeis_a192004.a (p * m) : ℂ) = 1 := by
        apply mul_left_cancel₀ hpow_ne
        rw [mul_one, ← hmast_n]
      exact_mod_cast h1
    · have hp_ndvd_2m : ¬ p ∣ 2 * m := by
        intro hd
        rcases hp.dvd_mul.mp hd with h2 | hm
        · have := Nat.le_of_dvd (by decide) h2
          omega
        · exact hpm hm
      have h2pm : 2 * (p * m) = (2 * m) * p := by ring
      have hexp : aeval (ω ^ p) (cyclotomic (2 * m) ℚ) =
          aeval ω (cyclotomic (2 * (p * m)) ℚ) * aeval ω (cyclotomic (2 * m) ℚ) := by
        rw [h2pm, ← aeval_expand', cyclotomic_expand_eq_cyclotomic_mul hp hp_ndvd_2m ℚ, map_mul]
      by_cases hm1 : m = 1
      · subst hm1
        have hcyc2 : cyclotomic (2 * 1) ℚ = X + 1 := by simp [cyclotomic_two]
        rw [hcyc2] at hexp
        simp only [map_add, map_one, aeval_X] at hexp
        have hquad : ω ^ 2 + ω + 1 = 0 := prim_three_quad hω
        have hω1_ne : ω + 1 ≠ 0 := by
          intro h0
          have : ω ^ 2 = 0 := by linear_combination hquad - h0
          exact hω_ne (eq_zero_of_pow_eq_zero this)
        have htot_2p : Nat.totient (2 * (p * 1)) / 2 = (p - 1) / 2 := by
          rw [mul_one, Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)),
            Nat.totient_prime Nat.prime_two, Nat.totient_prime hp]
          simp
        have hp_odd : p % 2 = 1 := by
          have h2ndvd : ¬ 2 ∣ p := by
            intro h2
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
            omega
          omega
        have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
          have h3ndvd : ¬ 3 ∣ p := by
            intro h3
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
            omega
          omega
        have hval : aeval ω (cyclotomic (2 * (p * 1)) ℚ) = ω ^ ((p - 1) / 2) := by
          rcases hp_mod3 with hmod1 | hmod2
          · have h6 : p = 6 * (p / 6) + 1 := by omega
            have hωp_eq : ω ^ p = ω := by
              rw [h6, pow_add, pow_one, show 6 * (p / 6) = 3 * (2 * (p / 6)) by ring,
                pow_mul, hω.pow_eq_one, one_pow, one_mul]
            have hhalf : (p - 1) / 2 = 3 * (p / 6) := by omega
            have hpow_half : ω ^ ((p - 1) / 2) = 1 := by
              rw [hhalf, pow_mul, hω.pow_eq_one, one_pow]
            rw [hpow_half]
            apply mul_right_cancel₀ hω1_ne
            rw [one_mul, ← hexp, hωp_eq]
          · have h6 : p = 6 * (p / 6) + 5 := by omega
            have hωp_eq : ω ^ p = ω ^ 2 := by
              rw [h6, pow_add, show 6 * (p / 6) = 3 * (2 * (p / 6)) by ring,
                pow_mul, hω.pow_eq_one, one_pow, one_mul,
                show (5 : ℕ) = 3 + 2 by decide, pow_add, hω.pow_eq_one, one_mul]
            have hhalf : (p - 1) / 2 = 3 * (p / 6) + 2 := by omega
            have hpow_half : ω ^ ((p - 1) / 2) = ω ^ 2 := by
              rw [hhalf, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
            rw [hpow_half]
            apply mul_right_cancel₀ hω1_ne
            rw [← hexp, hωp_eq]
            have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
            linear_combination -hω3
        rw [hval, htot_2p, mul_one] at hmast_n
        have hpow_ne : ω ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ hω_ne
        have h1 : (OMA.S_oeis_a192004.a p : ℂ) = 1 := by
          apply mul_left_cancel₀ hpow_ne
          rw [mul_one, ← hmast_n]
        simpa [mul_one] using (show OMA.S_oeis_a192004.a p = 1 by exact_mod_cast h1)
      · have hm_ge2 : 2 ≤ m := by omega
        have hne0 : aeval ω (cyclotomic (2 * m) ℚ) ≠ 0 := by
          intro h0
          have hroot : (cyclotomic (2 * m) ℂ).IsRoot ω := by
            rw [Polynomial.IsRoot.def]
            have hmap : Polynomial.map (algebraMap ℚ ℂ) (cyclotomic (2 * m) ℚ) =
                cyclotomic (2 * m) ℂ := map_cyclotomic (2 * m) (algebraMap ℚ ℂ)
            rw [← hmap, Polynomial.eval_map]
            exact h0
          have _ : NeZero ((2 * m : ℕ) : ℂ) :=
            ⟨by exact_mod_cast (show 2 * m ≠ 0 by omega)⟩
          have hprim2m : IsPrimitiveRoot ω (2 * m) :=
            (Polynomial.isRoot_cyclotomic_iff (n := 2 * m) (μ := ω)).mp hroot
          have h3eq : 3 = 2 * m := hω.unique hprim2m
          omega
        have hmast_m1 := master_cyclotomic_eq hm_ge2 hω
        have hmast_m2 := master_cyclotomic_eq hm_ge2 hωp
        have hrel : aeval (ω ^ p) (cyclotomic (2 * m) ℚ) =
            ω ^ ((p - 1) * (Nat.totient (2 * m) / 2)) * aeval ω (cyclotomic (2 * m) ℚ) := by
          rw [hmast_m1, hmast_m2, ← pow_mul, ← mul_assoc, ← pow_add]
          congr 2
          have : (p - 1) * (Nat.totient (2 * m) / 2) + Nat.totient (2 * m) / 2 =
              p * (Nat.totient (2 * m) / 2) := by
            cases p with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          rw [this]
        have hval : aeval ω (cyclotomic (2 * (p * m)) ℚ) =
            ω ^ ((p - 1) * (Nat.totient (2 * m) / 2)) := by
          apply mul_right_cancel₀ hne0
          rw [← hexp, hrel]
        have htot : Nat.totient (2 * (p * m)) / 2 = (p - 1) * (Nat.totient (2 * m) / 2) := by
          have hcop : Nat.Coprime (2 * m) p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_2m).symm
          rw [h2pm, Nat.totient_mul hcop, Nat.totient_prime hp]
          obtain ⟨t, ht⟩ := totient_even_of_ge_two hm_ge2
          have : (t + t) * (p - 1) = 2 * ((p - 1) * t) := by ring
          rw [ht, this, Nat.mul_div_cancel_left _ (by decide), show t + t = 2 * t by ring,
            Nat.mul_div_cancel_left _ (by decide)]
        rw [hval, htot] at hmast_n
        have hpow_ne : ω ^ ((p - 1) * (Nat.totient (2 * m) / 2)) ≠ 0 := pow_ne_zero _ hω_ne
        have h1 : (OMA.S_oeis_a192004.a (p * m) : ℂ) = 1 := by
          apply mul_left_cancel₀ hpow_ne
          rw [mul_one, ← hmast_n]
        exact_mod_cast h1

private lemma factor_two_three_or_ge_five :
    ∀ n : ℕ, 1 ≤ n →
      (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k) ∨ (9 ∣ n) ∨
        (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · left; exact ⟨0, by simp [h1]⟩
    · have hp_ex : ∃ p, p.Prime ∧ p ∣ n := Nat.exists_prime_and_dvd h1
      obtain ⟨p, hp, hdvd⟩ := hp_ex
      by_cases hp5 : 5 ≤ p
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hp5, hdvd⟩))
      · have hp23 : p = 2 ∨ p = 3 := by
          have := hp.two_le
          have hne4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
          omega
        obtain ⟨m, rfl⟩ := hdvd
        have hm1 : 1 ≤ m := by
          by_contra h0
          have : m = 0 := by omega
          subst this
          simp at hn
        have hmlt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
        rcases ih m hmlt hm1 with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h9 | ⟨q, hq, hq5, hqdvd⟩
        · rcases hp23 with rfl | rfl
          · exact Or.inl ⟨k + 1, by ring⟩
          · exact Or.inr (Or.inl ⟨k, rfl⟩)
        · rcases hp23 with rfl | rfl
          · exact Or.inr (Or.inl ⟨k + 1, by ring⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨2 ^ k, by ring⟩))
        · exact Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right h9 p)))
        · exact Or.inr (Or.inr (Or.inr ⟨q, hq, hq5, dvd_mul_of_dvd_right hqdvd p⟩))

theorem OMA.solution : type_of% @OMA.S_oeis_a192004.main := by
  intro n hn
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω_ne : ω ≠ 0 := hω.ne_zero (by decide)
  by_cases hpow2 : ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k
  · rw [if_pos hpow2]
    obtain ⟨k, hk, rfl⟩ := hpow2
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hmast := master_cyclotomic_eq h2k_ge2 hω
    rw [cyclotomic_pow_two_eval hk hω] at hmast
    have hpow_ne : ω ^ (Nat.totient (2 * 2 ^ k) / 2) ≠ 0 := pow_ne_zero _ hω_ne
    have h1 : (OMA.S_oeis_a192004.a (2 ^ k) : ℂ) = (-1 : ℂ) := by
      apply mul_left_cancel₀ hpow_ne
      exact hmast.symm
    exact_mod_cast h1
  · rw [if_neg hpow2]
    by_cases h3pow2 : ∃ k : ℕ, n = 3 * 2 ^ k
    · rw [if_pos h3pow2]
      obtain ⟨k, rfl⟩ := h3pow2
      have hge2 : 2 ≤ 3 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      have hmast := master_cyclotomic_eq hge2 hω
      rw [cyclotomic_three_mul_pow_two_eval k hω] at hmast
      have hpow_ne : ω ^ (Nat.totient (2 * (3 * 2 ^ k)) / 2) ≠ 0 := pow_ne_zero _ hω_ne
      have h1 : (OMA.S_oeis_a192004.a (3 * 2 ^ k) : ℂ) = (-2 : ℂ) := by
        apply mul_left_cancel₀ hpow_ne
        exact hmast.symm
      exact_mod_cast h1
    · rw [if_neg h3pow2]
      by_cases hn1 : n = 1
      · subst hn1; exact a_one
      · have hn2 : 2 ≤ n := by omega
        rcases factor_two_three_or_ge_five n hn with ⟨k, rfl⟩ | h3 | h9 | ⟨p, hp, hp5, hdvd⟩
        · cases k with
          | zero => exfalso; exact hn1 (by simp)
          | succ m => exfalso; exact hpow2 ⟨m + 1, by omega, rfl⟩
        · exfalso; exact h3pow2 h3
        · exact a_eq_one_of_nine_dvd hn2 h9
        · exact a_eq_one_of_prime_ge_five_dvd n hn p hp hp5 hdvd
