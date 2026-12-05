import OMAStatements.S_mo_350917

-- Problem: Non-algebraic representations of $\text{SL}_n(\mathbb{R})$
-- Upstream: formal-conjectures statements/mo-350917.lean:0 (declaration OMA.S_mo_350917.main)
-- Credit: @OrjanLax345 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

noncomputable def transvectionSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    SpecialLinearGroup (Fin n) ℝ :=
  ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j hij t⟩

noncomputable def leadingMinor {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin n) (A : Matrix (Fin n) (Fin n) R) : R :=
  (A.submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det

namespace MO350917.Unipotent

lemma transvectionSL_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    transvectionSL i j hij 0 = 1 := by
  ext a b
  simp [transvectionSL, Matrix.transvection, Matrix.single]

lemma transvectionSL_add {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s t : ℝ) :
    transvectionSL i j hij (s + t) = transvectionSL i j hij s * transvectionSL i j hij t := by
  apply Subtype.ext
  change Matrix.transvection i j (s + t) = Matrix.transvection i j s * Matrix.transvection i j t
  rw [Matrix.transvection_mul_transvection_same i j hij s t]

lemma continuous_transvectionSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Continuous (fun t : ℝ => transvectionSL i j hij t) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single]
  by_cases h : i = a ∧ j = b
  · simp [h]
    exact continuous_const.add continuous_id
  · simp [h]
    exact continuous_const

noncomputable def conjDiagVec {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  fun k => if k = i then (2 : ℝ) else if k = j then (2 : ℝ)⁻¹ else 1

lemma det_conjDiagVec {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Matrix.diagonal (conjDiagVec i j)).det = 1 := by
  rw [Matrix.det_diagonal]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase Finset.univ (conjDiagVec i j) hi]
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase i) (conjDiagVec i j) hj]
  have hprod : ∏ x ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, conjDiagVec i j x = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [conjDiagVec, hki, hkj]
  rw [hprod, mul_one]
  simp [conjDiagVec, hij.symm]

noncomputable def conjDiagSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    SpecialLinearGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (conjDiagVec i j), det_conjDiagVec i j hij⟩

lemma conjDiagSL_mul_transvectionSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    conjDiagSL i j hij * transvectionSL i j hij t =
      transvectionSL i j hij (4 * t) * conjDiagSL i j hij := by
  apply Subtype.ext
  ext a b
  change (Matrix.diagonal (conjDiagVec i j) * Matrix.transvection i j t) a b =
    (Matrix.transvection i j (4 * t) * Matrix.diagonal (conjDiagVec i j)) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single]
  by_cases hab : a = b
  · subst hab
    by_cases ha : i = a ∧ j = a
    · exact (hij (ha.1.trans ha.2.symm)).elim
    · simp [ha, mul_comm]
  · by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hab, conjDiagVec, hij.symm]
      ring
    · simp [hab, h]

lemma hasDerivAt_integral_zero_right {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma exists_pos_det_avg_ne_zero {m : ℕ} (φ : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hφ0 : φ 0 = 1) (hφ_cont : Continuous φ) :
    ∃ δ : ℝ, 0 < δ ∧
      (Matrix.of (fun r s => ∫ u in (0 : ℝ)..δ, φ u r s)).det ≠ 0 := by
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun δ => Matrix.of (fun r s => ∫ u in (0 : ℝ)..δ, φ u r s)
  have h_entry : ∀ r s : Fin m, Filter.Tendsto (fun δ : ℝ => (δ⁻¹ • A δ) r s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : Matrix (Fin m) (Fin m) ℝ) r s)) := by
    intro r s
    have hcont_rs : Continuous (fun u => φ u r s) :=
      (continuous_apply s).comp ((continuous_apply r).comp hφ_cont)
    have hderiv := hasDerivAt_integral_zero_right hcont_rs 0
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hslope' : Filter.Tendsto (fun δ : ℝ => δ⁻¹ * ∫ u in (0 : ℝ)..δ, φ u r s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0 r s)) := by
      refine (hslope.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp [smul_eq_mul]
    simpa [A, hφ0] using hslope'
  have hdet_tendsto : Filter.Tendsto (fun δ : ℝ => (δ⁻¹ • A δ).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    rw [← Matrix.det_one (n := Fin m) (R := ℝ)]
    simp_rw [Matrix.det_apply]
    refine tendsto_finsetSum Finset.univ fun σ _ => ?_
    refine Filter.Tendsto.const_smul ?_ _
    exact tendsto_finsetProd Finset.univ fun k _ => h_entry (σ k) k
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), (δ⁻¹ • A δ).det ≠ 0 :=
    hdet_tendsto.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hev2 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧ (δ⁻¹ • A δ).det ≠ 0 :=
    Filter.Eventually.and self_mem_nhdsWithin hev
  obtain ⟨δ, hδpos, hdet_smul⟩ := hev2.exists
  refine ⟨δ, hδpos, ?_⟩
  intro hdet0
  apply hdet_smul
  rw [Matrix.det_smul, hdet0, mul_zero]

lemma exists_generator {m : ℕ} (φ : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ s t, φ (s + t) = φ s * φ t) (hφ_cont : Continuous φ) :
    ∃ X : Matrix (Fin m) (Fin m) ℝ,
      ∀ t r s, HasDerivAt (fun u => φ u r s) ((φ t * X) r s) t := by
  obtain ⟨δ, _hδpos, hdet⟩ := exists_pos_det_avg_ne_zero φ hφ0 hφ_cont
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun r s => ∫ u in (0 : ℝ)..δ, φ u r s)
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  let X : Matrix (Fin m) (Fin m) ℝ := (φ δ - 1) * A⁻¹
  refine ⟨X, ?_⟩
  have hcont_entry : ∀ r s, Continuous (fun u => φ u r s) :=
    fun r s => (continuous_apply s).comp ((continuous_apply r).comp hφ_cont)
  have h_mul_A : ∀ t r s,
      (φ t * A) r s = (∫ u in (0 : ℝ)..(t + δ), φ u r s) - ∫ u in (0 : ℝ)..t, φ u r s := by
    intro t r s
    have h1 : (φ t * A) r s = ∑ k : Fin m, ∫ u in (0 : ℝ)..δ, φ t r k * φ u k s := by
      simp only [Matrix.mul_apply, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    rw [h1, ← intervalIntegral.integral_finsetSum]
    · have h2 : (fun u => ∑ k : Fin m, φ t r k * φ u k s) = fun u => φ (t + u) r s := by
        funext u
        rw [hφ_add t u, Matrix.mul_apply]
      rw [h2, intervalIntegral.integral_comp_add_left (fun u => φ u r s) t]
      rw [add_zero]
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_entry r s).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        ((hcont_entry r s).intervalIntegrable (μ := MeasureTheory.volume) t (t + δ))
      linarith
    · intro k _
      exact (continuous_const.mul (hcont_entry k s)).intervalIntegrable 0 δ
  have hderiv_mul_A : ∀ t r s,
      HasDerivAt (fun u => (φ u * A) r s) ((φ (t + δ) - φ t) r s) t := by
    intro t r s
    have hfn : (fun u => (φ u * A) r s) =
        fun u => (∫ v in (0 : ℝ)..(u + δ), φ v r s) - ∫ v in (0 : ℝ)..u, φ v r s := by
      funext u
      exact h_mul_A u r s
    rw [hfn]
    have hd1 : HasDerivAt (fun u => ∫ v in (0 : ℝ)..(u + δ), φ v r s) (φ (t + δ) r s) t := by
      have hg : HasDerivAt (fun u : ℝ => u + δ) 1 t := (hasDerivAt_id t).add_const δ
      have hf := hasDerivAt_integral_zero_right (hcont_entry r s) (t + δ)
      have hc := hf.comp t hg
      rw [mul_one] at hc
      exact hc
    have hd2 : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, φ v r s) (φ t r s) t :=
      hasDerivAt_integral_zero_right (hcont_entry r s) t
    exact hd1.fun_sub hd2
  intro t r s
  have hdecomp : (fun u => φ u r s) = fun u => ∑ k : Fin m, (φ u * A) r k * A⁻¹ k s := by
    funext u
    have hu : φ u = (φ u * A) * A⁻¹ := by
      rw [Matrix.mul_assoc, hAinv, Matrix.mul_one]
    conv_lhs => rw [hu]
    rw [Matrix.mul_apply]
  rw [hdecomp]
  have hsum : HasDerivAt (fun u => ∑ k : Fin m, (φ u * A) r k * A⁻¹ k s)
      (∑ k : Fin m, (φ (t + δ) - φ t) r k * A⁻¹ k s) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact (hderiv_mul_A t r k).mul_const (A⁻¹ k s)
  have hval : ∑ k : Fin m, (φ (t + δ) - φ t) r k * A⁻¹ k s = (φ t * X) r s := by
    change ((φ (t + δ) - φ t) * A⁻¹) r s = (φ t * ((φ δ - 1) * A⁻¹)) r s
    rw [hφ_add t δ, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  rwa [hval] at hsum

lemma smul_charpoly_eval₂ {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    (c • X).charpoly.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ m) * X.charpoly := by
  let f : Polynomial ℝ →+* Polynomial ℝ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)
  have hf_comp : ∀ p : Polynomial ℝ, f p = p.comp (Polynomial.C c * Polynomial.X) := by
    intro p
    rfl
  rw [← hf_comp]
  unfold Matrix.charpoly
  rw [RingHom.map_det]
  have hmap : f.mapMatrix (c • X).charmatrix = Polynomial.C c • X.charmatrix := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, f,
      Polynomial.coe_eval₂RingHom]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [map_mul]
      ring
    · simp only [hij, ite_false, Polynomial.eval₂_sub, Polynomial.eval₂_zero, Polynomial.eval₂_C]
      rw [map_mul]
      ring
  rw [hmap, Matrix.det_smul, Fintype.card_fin, ← map_pow]

lemma coeff_comp_C_mul_X (p : Polynomial ℝ) (c : ℝ) (k : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · simp [h]

lemma nilpotent_of_conj_four {m : ℕ} (X M Minv : Matrix (Fin m) (Fin m) ℝ)
    (hMinv : Minv * M = 1) (hconj : M * X * Minv = (4 : ℝ) • X) :
    X ^ m = 0 := by
  have hcp_eq : ((4 : ℝ) • X).charpoly = X.charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hMinv, Matrix.one_mul]
  have hscale := smul_charpoly_eval₂ X (4 : ℝ)
  rw [hcp_eq] at hscale
  have hcharpoly : X.charpoly = Polynomial.X ^ m := by
    ext k
    rw [Polynomial.coeff_X_pow]
    by_cases hkm : k = m
    · rw [hkm]
      simp only [ite_true]
      have hdeg : X.charpoly.natDegree = m := by
        simp [Matrix.charpoly_natDegree_eq_dim]
      have hlead : X.charpoly.coeff m = X.charpoly.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg]
      rw [hlead]
      exact Matrix.charpoly_monic X
    · simp only [hkm, ite_false]
      have hcoeff := congr_arg (fun p : Polynomial ℝ => p.coeff k) hscale
      rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hcoeff
      have hpow_ne : (4 : ℝ) ^ k ≠ (4 : ℝ) ^ m := by
        intro heq
        apply hkm
        exact StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)) heq
      have hsub : ((4 : ℝ) ^ k - (4 : ℝ) ^ m) * X.charpoly.coeff k = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact (hpow_ne (sub_eq_zero.mp h0)).elim
      · exact h0
  have hch := Matrix.aeval_self_charpoly X
  rw [hcharpoly, map_pow, Polynomial.aeval_X] at hch
  exact hch

noncomputable def expPoly {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ k ∈ Finset.range m, (t ^ k / (Nat.factorial k : ℝ)) • (X ^ k)

lemma expPoly_zero {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℝ) :
    expPoly X 0 = 1 := by
  unfold expPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hm)).elim

lemma expPoly_mul_comm_X {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expPoly X t * X = X * expPoly X t := by
  unfold expPoly
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, pow_succ']

lemma hasDerivAt_expPoly {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℝ)
    (hXm : X ^ m = 0) (t : ℝ) (r s : Fin m) :
    HasDerivAt (fun u => expPoly X u r s) ((expPoly X t * X) r s) t := by
  have hterm : ∀ k : ℕ,
      HasDerivAt (fun u : ℝ => (u ^ k / (Nat.factorial k : ℝ)) * (X ^ k) r s)
        (if k = 0 then 0
          else (t ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * (X ^ k) r s) t := by
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ite_true]
      exact hasDerivAt_const t ((X ^ 0) r s)
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hd := ((hasDerivAt_pow (k + 1) t).div_const (Nat.factorial (k + 1) : ℝ)).mul_const
        ((X ^ (k + 1)) r s)
      have hval : ((↑(k + 1) * t ^ (k + 1 - 1) / (Nat.factorial (k + 1) : ℝ)) *
          (X ^ (k + 1)) r s) =
          (t ^ k / (Nat.factorial k : ℝ)) * (X ^ (k + 1)) r s := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1]
      rwa [hval] at hd
  have hfn : (fun u => expPoly X u r s) =
      fun u => ∑ k ∈ Finset.range m, (u ^ k / (Nat.factorial k : ℝ)) * (X ^ k) r s := by
    funext u
    simp [expPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfn]
  have hsum := HasDerivAt.fun_sum (u := Finset.range m) fun k _ => hterm k
  have hval : (∑ k ∈ Finset.range m,
      if k = 0 then 0 else (t ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * (X ^ k) r s) =
      (expPoly X t * X) r s := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, add_zero]
    unfold expPoly
    rw [Finset.sum_mul, Matrix.sum_apply, Finset.sum_range_succ]
    have hlast : (((t ^ m' / (Nat.factorial m' : ℝ)) • (X ^ m')) * X) r s = 0 := by
      rw [Matrix.smul_mul, ← pow_succ, hXm, smul_zero, Matrix.zero_apply]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, ← pow_succ, Matrix.smul_apply, smul_eq_mul]
  rwa [hval] at hsum

lemma hasDerivAt_expPoly_neg {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℝ)
    (hXm : X ^ m = 0) (t : ℝ) (r s : Fin m) :
    HasDerivAt (fun u => expPoly X (-u) r s) (-(expPoly X (-t) * X) r s) t := by
  have hc : HasDerivAt (fun u => expPoly X (-u) r s) ((expPoly X (-t) * X) r s * (-1)) t :=
    (hasDerivAt_expPoly hm X hXm (-t) r s).comp t (hasDerivAt_neg t)
  have hval : (expPoly X (-t) * X) r s * (-1) = -(expPoly X (-t) * X) r s := by ring
  rwa [hval] at hc

lemma phi_eq_expPoly {m : ℕ} (hm : 0 < m) (φ : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (hφ0 : φ 0 = 1) (hXm : X ^ m = 0)
    (hderiv : ∀ t r s, HasDerivAt (fun u => φ u r s) ((φ t * X) r s) t) (t : ℝ) :
    φ t = expPoly X t := by
  have h1 : ∀ u, φ u * expPoly X (-u) = 1 := by
    intro u
    ext r s
    have hconst : ∀ x, HasDerivAt (fun v => (φ v * expPoly X (-v)) r s) 0 x := by
      intro x
      have hfn : (fun v => (φ v * expPoly X (-v)) r s) =
          fun v => ∑ k : Fin m, φ v r k * expPoly X (-v) k s := by
        funext v; rw [Matrix.mul_apply]
      rw [hfn]
      have hd : HasDerivAt (fun v => ∑ k : Fin m, φ v r k * expPoly X (-v) k s)
          (∑ k : Fin m, ((φ x * X) r k * expPoly X (-x) k s +
            φ x r k * (-(expPoly X (-x) * X) k s))) x := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        exact (hderiv x r k).mul (hasDerivAt_expPoly_neg hm X hXm x k s)
      have hzero : (∑ k : Fin m, ((φ x * X) r k * expPoly X (-x) k s +
          φ x r k * (-(expPoly X (-x) * X) k s))) = 0 := by
        have hcomm : expPoly X (-x) * X = X * expPoly X (-x) := expPoly_mul_comm_X X (-x)
        simp_rw [hcomm, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hassoc : (∑ k : Fin m, (φ x * X) r k * expPoly X (-x) k s) =
            ∑ k : Fin m, φ x r k * (X * expPoly X (-x)) k s := by
          change ((φ x * X) * expPoly X (-x)) r s = (φ x * (X * expPoly X (-x))) r s
          rw [Matrix.mul_assoc]
        linarith
      rwa [hzero] at hd
    have heq := is_const_of_deriv_eq_zero
      (fun x => (hconst x).differentiableAt)
      (fun x => (hconst x).deriv) u 0
    rw [heq, hφ0, neg_zero, expPoly_zero hm X, Matrix.one_mul]
  have h2 : ∀ u, expPoly X (-u) * expPoly X u = 1 := by
    intro u
    ext r s
    have hconst : ∀ x, HasDerivAt (fun v => (expPoly X (-v) * expPoly X v) r s) 0 x := by
      intro x
      have hfn : (fun v => (expPoly X (-v) * expPoly X v) r s) =
          fun v => ∑ k : Fin m, expPoly X (-v) r k * expPoly X v k s := by
        funext v; rw [Matrix.mul_apply]
      rw [hfn]
      have hd : HasDerivAt (fun v => ∑ k : Fin m, expPoly X (-v) r k * expPoly X v k s)
          (∑ k : Fin m, ((-(expPoly X (-x) * X) r k) * expPoly X x k s +
            expPoly X (-x) r k * (expPoly X x * X) k s)) x := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        exact (hasDerivAt_expPoly_neg hm X hXm x r k).mul (hasDerivAt_expPoly hm X hXm x k s)
      have hzero : (∑ k : Fin m, ((-(expPoly X (-x) * X) r k) * expPoly X x k s +
          expPoly X (-x) r k * (expPoly X x * X) k s)) = 0 := by
        have hcomm : expPoly X x * X = X * expPoly X x := expPoly_mul_comm_X X x
        simp_rw [hcomm, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hassoc : (∑ k : Fin m, (expPoly X (-x) * X) r k * expPoly X x k s) =
            ∑ k : Fin m, expPoly X (-x) r k * (X * expPoly X x) k s := by
          change ((expPoly X (-x) * X) * expPoly X x) r s =
            (expPoly X (-x) * (X * expPoly X x)) r s
          rw [Matrix.mul_assoc]
        linarith
      rwa [hzero] at hd
    have heq := is_const_of_deriv_eq_zero
      (fun x => (hconst x).differentiableAt)
      (fun x => (hconst x).deriv) u 0
    rw [heq, neg_zero, expPoly_zero hm X, Matrix.one_mul]
  calc
    φ t = φ t * 1 := (Matrix.mul_one _).symm
    _ = φ t * (expPoly X (-t) * expPoly X t) := by rw [h2 t]
    _ = (φ t * expPoly X (-t)) * expPoly X t := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * expPoly X t := by rw [h1 t]
    _ = expPoly X t := Matrix.one_mul _

end MO350917.Unipotent

theorem rho_transvection_poly {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous (fun g : SpecialLinearGroup (Fin n) ℝ =>
      ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)))
    (i j : Fin n) (hij : i ≠ j) :
    ∀ r s : Fin m, ∃ p : Polynomial ℝ, ∀ t : ℝ,
      ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
        p.eval t := by
  intro r s
  have hm : 0 < m := Fin.pos r
  let φ : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun t => ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  have hφ0 : φ 0 = 1 := by
    simp only [φ, MO350917.Unipotent.transvectionSL_zero, map_one, Units.val_one]
  have hφ_add : ∀ a b, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [φ, MO350917.Unipotent.transvectionSL_add, map_mul, Units.val_mul]
  have hφ_cont : Continuous φ :=
    hρ.comp (MO350917.Unipotent.continuous_transvectionSL i j hij)
  obtain ⟨X, hderiv⟩ := MO350917.Unipotent.exists_generator φ hφ0 hφ_add hφ_cont
  let D := MO350917.Unipotent.conjDiagSL i j hij
  let M : Matrix (Fin m) (Fin m) ℝ := ((ρ D : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  let Minv : Matrix (Fin m) (Fin m) ℝ := (((ρ D)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  have hMinv : Minv * M = 1 := by
    change ((ρ D)⁻¹ * ρ D : GL (Fin m) ℝ).val = 1
    simp
  have hMMinv : M * Minv = 1 := by
    change (ρ D * (ρ D)⁻¹ : GL (Fin m) ℝ).val = 1
    simp
  have hconj_phi : ∀ t : ℝ, M * φ t = φ (4 * t) * M := by
    intro t
    have hD := congr_arg (fun g => ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
      (MO350917.Unipotent.conjDiagSL_mul_transvectionSL i j hij t)
    simpa only [φ, M, D, map_mul, Units.val_mul] using hD
  have hMX : M * X = ((4 : ℝ) • X) * M := by
    ext a b
    have hd_lhs : HasDerivAt (fun t => (M * φ t) a b) ((M * X) a b) 0 := by
      have hfn : (fun t => (M * φ t) a b) = fun t => ∑ k : Fin m, M a k * φ t k b := by
        funext t; rw [Matrix.mul_apply]
      rw [hfn]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hderiv 0 k b).const_mul (M a k)
      have hval : (∑ k : Fin m, M a k * (φ 0 * X) k b) = (M * X) a b := by
        rw [hφ0, Matrix.one_mul, Matrix.mul_apply]
      rwa [hval] at hd
    have hd_rhs : HasDerivAt (fun t => (φ (4 * t) * M) a b) ((((4 : ℝ) • X) * M) a b) 0 := by
      have hfn : (fun t => (φ (4 * t) * M) a b) = fun t => ∑ k : Fin m, φ (4 * t) a k * M k b := by
        funext t; rw [Matrix.mul_apply]
      rw [hfn]
      have hd4 : HasDerivAt (fun t : ℝ => 4 * t) 4 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
      have hd : HasDerivAt (fun t => ∑ k : Fin m, φ (4 * t) a k * M k b)
          (∑ k : Fin m, ((φ 0 * X) a k * 4) * M k b) 0 := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have h0 : HasDerivAt (fun u => φ u a k) ((φ 0 * X) a k) (4 * 0) := by
          simpa [mul_zero] using hderiv 0 a k
        have hcomp : HasDerivAt (fun t => φ (4 * t) a k) ((φ 0 * X) a k * 4) 0 :=
          h0.comp 0 hd4
        exact hcomp.mul_const (M k b)
      have hval : (∑ k : Fin m, ((φ 0 * X) a k * 4) * M k b) = (((4 : ℝ) • X) * M) a b := by
        rw [hφ0, Matrix.one_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring
      rwa [hval] at hd
    have hfun_eq : (fun t => (M * φ t) a b) = fun t => (φ (4 * t) * M) a b := by
      funext t; rw [hconj_phi t]
    rw [hfun_eq] at hd_lhs
    exact hd_lhs.unique hd_rhs
  have hconj_X : M * X * Minv = (4 : ℝ) • X := by
    rw [hMX, Matrix.mul_assoc, hMMinv, Matrix.mul_one]
  have hXm : X ^ m = 0 := MO350917.Unipotent.nilpotent_of_conj_four X M Minv hMinv hconj_X
  have hphi_eq : ∀ t, φ t = MO350917.Unipotent.expPoly X t :=
    MO350917.Unipotent.phi_eq_expPoly hm φ X hφ0 hXm hderiv
  refine ⟨∑ k ∈ Finset.range m,
    Polynomial.C ((X ^ k) r s / (Nat.factorial k : ℝ)) * Polynomial.X ^ k, ?_⟩
  intro t
  change φ t r s = _
  rw [hphi_eq t]
  simp only [MO350917.Unipotent.expPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

namespace MO350917.Bruhat

def AllMinorsNeZero {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ) : Prop :=
  ∀ k : Fin n, leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0

noncomputable def leadingMinorPoly {n : ℕ} (k : Fin n) : MvPolynomial (Fin n × Fin n) ℝ :=
  leadingMinor k (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))

lemma eval_leadingMinorPoly {n : ℕ} (k : Fin n) (g : SpecialLinearGroup (Fin n) ℝ) :
    MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
      (leadingMinorPoly k) =
    leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) := by
  unfold leadingMinorPoly leadingMinor
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

def IsMinorRat {n : ℕ} (f : SpecialLinearGroup (Fin n) ℝ → ℝ) : Prop :=
  ∃ (e : Fin n → ℕ) (P : MvPolynomial (Fin n × Fin n) ℝ),
    ∀ g : SpecialLinearGroup (Fin n) ℝ, AllMinorsNeZero g →
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) * f g =
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) P

lemma IsMinorRat.congr {n : ℕ} {f₁ f₂ : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h : IsMinorRat f₁) (heq : ∀ g, AllMinorsNeZero g → f₁ g = f₂ g) :
    IsMinorRat f₂ := by
  rcases h with ⟨e, P, hP⟩
  exact ⟨e, P, fun g hg => by rw [← heq g hg]; exact hP g hg⟩

lemma IsMinorRat.const {n : ℕ} (c : ℝ) :
    IsMinorRat (n := n) (fun _ => c) := by
  refine ⟨fun _ => 0, MvPolynomial.C c, fun g _ => ?_⟩
  simp

lemma IsMinorRat.entry {n : ℕ} (i j : Fin n) :
    IsMinorRat (fun g : SpecialLinearGroup (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j) := by
  refine ⟨fun _ => 0, MvPolynomial.X (i, j), fun g _ => ?_⟩
  simp

lemma IsMinorRat.of_leadingMinor {n : ℕ} (k : Fin n) :
    IsMinorRat (fun g : SpecialLinearGroup (Fin n) ℝ =>
      leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨fun _ => 0, leadingMinorPoly k, fun g _ => ?_⟩
  simp [eval_leadingMinorPoly]

lemma IsMinorRat.of_inv_leadingMinor {n : ℕ} (k : Fin n) :
    IsMinorRat (fun g : SpecialLinearGroup (Fin n) ℝ =>
      (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
  refine ⟨fun j => if j = k then 1 else 0, 1, fun g hg => ?_⟩
  have hprod :
      (∏ j : Fin n, (leadingMinor j (g : Matrix (Fin n) (Fin n) ℝ)) ^ (if j = k then 1 else 0)) =
      leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hprod, mul_inv_cancel₀ (hg k), map_one]

lemma IsMinorRat.add {n : ℕ} {f₁ f₂ : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h₁ : IsMinorRat f₁) (h₂ : IsMinorRat f₂) :
    IsMinorRat (fun g => f₁ g + f₂ g) := by
  rcases h₁ with ⟨e₁, P₁, hP₁⟩
  rcases h₂ with ⟨e₂, P₂, hP₂⟩
  refine ⟨fun k => e₁ k + e₂ k,
    (∏ k : Fin n, (leadingMinorPoly k) ^ (e₂ k)) * P₁ +
    (∏ k : Fin n, (leadingMinorPoly k) ^ (e₁ k)) * P₂, fun g hg => ?_⟩
  have hsplit :
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₁ k + e₂ k)) =
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₁ k)) *
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₂ k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_add]
  rw [hsplit, mul_add]
  have hev1 :
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
        (∏ k : Fin n, (leadingMinorPoly k) ^ (e₂ k)) =
      ∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₂ k) := by
    simp [map_prod, map_pow, eval_leadingMinorPoly]
  have hev2 :
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
        (∏ k : Fin n, (leadingMinorPoly k) ^ (e₁ k)) =
      ∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₁ k) := by
    simp [map_prod, map_pow, eval_leadingMinorPoly]
  rw [map_add, map_mul, map_mul, hev1, hev2, ← hP₁ g hg, ← hP₂ g hg]
  ring

lemma IsMinorRat.neg {n : ℕ} {f : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h : IsMinorRat f) : IsMinorRat (fun g => -f g) := by
  rcases h with ⟨e, P, hP⟩
  refine ⟨e, -P, fun g hg => ?_⟩
  rw [mul_neg, map_neg, hP g hg]

lemma IsMinorRat.sub {n : ℕ} {f₁ f₂ : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h₁ : IsMinorRat f₁) (h₂ : IsMinorRat f₂) :
    IsMinorRat (fun g => f₁ g - f₂ g) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

lemma IsMinorRat.mul {n : ℕ} {f₁ f₂ : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h₁ : IsMinorRat f₁) (h₂ : IsMinorRat f₂) :
    IsMinorRat (fun g => f₁ g * f₂ g) := by
  rcases h₁ with ⟨e₁, P₁, hP₁⟩
  rcases h₂ with ⟨e₂, P₂, hP₂⟩
  refine ⟨fun k => e₁ k + e₂ k, P₁ * P₂, fun g hg => ?_⟩
  have hsplit :
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₁ k + e₂ k)) =
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₁ k)) *
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e₂ k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_add]
  rw [hsplit, map_mul, ← hP₁ g hg, ← hP₂ g hg]
  ring

lemma IsMinorRat.pow {n : ℕ} {f : SpecialLinearGroup (Fin n) ℝ → ℝ}
    (h : IsMinorRat f) : ∀ d : ℕ, IsMinorRat (fun g => (f g) ^ d)
  | 0 => by simpa using IsMinorRat.const (n := n) 1
  | d + 1 => by
    simpa [pow_succ] using (h.pow d).mul h

lemma IsMinorRat.finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → SpecialLinearGroup (Fin n) ℝ → ℝ)
    (hF : ∀ i ∈ s, IsMinorRat (F i)) :
    IsMinorRat (fun g => ∑ i ∈ s, F i g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsMinorRat.const (n := n) 0
  | @insert a s ha ih =>
    have h1 : IsMinorRat (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsMinorRat (fun g => ∑ i ∈ s, F i g) :=
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hsum : (fun g => ∑ i ∈ insert a s, F i g) = (fun g => F a g + ∑ i ∈ s, F i g) := by
      ext g
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

lemma IsMinorRat.poly_eval {n : ℕ} (p : Polynomial ℝ)
    {f : SpecialLinearGroup (Fin n) ℝ → ℝ} (hf : IsMinorRat f) :
    IsMinorRat (fun g => p.eval (f g)) := by
  have heq : (fun g => p.eval (f g)) =
      (fun g => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (f g) ^ i) := by
    ext g
    exact Polynomial.eval_eq_sum_range (f g)
  rw [heq]
  refine IsMinorRat.finset_sum _ _ fun i _ => ?_
  exact (IsMinorRat.const (p.coeff i)).mul (hf.pow i)

def IsMinorRatMat {n m : ℕ}
    (F : SpecialLinearGroup (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ r s : Fin m, IsMinorRat (fun g => F g r s)

lemma IsMinorRatMat.congr {n m : ℕ}
    {F₁ F₂ : SpecialLinearGroup (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h : IsMinorRatMat F₁) (heq : ∀ g, AllMinorsNeZero g → F₁ g = F₂ g) :
    IsMinorRatMat F₂ := fun r s =>
  (h r s).congr fun g hg => congrFun (congrFun (heq g hg) r) s

lemma IsMinorRatMat.const {n m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    IsMinorRatMat (n := n) (fun _ => M) := fun r s =>
  IsMinorRat.const (M r s)

lemma IsMinorRatMat.one {n m : ℕ} :
    IsMinorRatMat (n := n) (m := m) (fun _ => 1) :=
  IsMinorRatMat.const 1

lemma IsMinorRatMat.mul {n m : ℕ}
    {F₁ F₂ : SpecialLinearGroup (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h₁ : IsMinorRatMat F₁) (h₂ : IsMinorRatMat F₂) :
    IsMinorRatMat (fun g => F₁ g * F₂ g) := fun r s => by
  have hmul : (fun g => (F₁ g * F₂ g) r s) =
      (fun g => ∑ t : Fin m, F₁ g r t * F₂ g t s) := by
    ext g
    simp [Matrix.mul_apply]
  rw [hmul]
  exact IsMinorRat.finset_sum Finset.univ _ fun t _ => (h₁ r t).mul (h₂ t s)

lemma IsMinorRatMat.uniform {n m : ℕ}
    {F : SpecialLinearGroup (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hF : IsMinorRatMat F) :
    ∃ (e : Fin n → ℕ) (P : Fin m → Fin m → MvPolynomial (Fin n × Fin n) ℝ),
      ∀ g : SpecialLinearGroup (Fin n) ℝ, AllMinorsNeZero g →
        ∀ r s : Fin m,
          (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) * F g r s =
          MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
            (P r s) := by
  classical
  choose eEntry PEntry hEntry using hF
  let e : Fin n → ℕ := fun k => Finset.univ.sup (fun p : Fin m × Fin m => eEntry p.1 p.2 k)
  let P : Fin m → Fin m → MvPolynomial (Fin n × Fin n) ℝ := fun r s =>
    (∏ k : Fin n, (leadingMinorPoly k) ^ (e k - eEntry r s k)) * PEntry r s
  refine ⟨e, P, fun g hg r s => ?_⟩
  have hle : ∀ k : Fin n, eEntry r s k ≤ e k := fun k =>
    Finset.le_sup (f := fun p : Fin m × Fin m => eEntry p.1 p.2 k) (Finset.mem_univ (r, s))
  have hprod :
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) =
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k - eEntry r s k)) *
      (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (eEntry r s k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (hle k)]
  have hev :
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
        (∏ k : Fin n, (leadingMinorPoly k) ^ (e k - eEntry r s k)) =
      ∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k - eEntry r s k) := by
    simp [map_prod, map_pow, eval_leadingMinorPoly]
  simp only [P, map_mul, hev]
  rw [hprod, mul_assoc, hEntry r s g hg]

noncomputable def repMat {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (x : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((ρ x : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)

lemma repMat_one {n m : ℕ} (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ) :
    repMat ρ 1 = 1 := by
  simp [repMat]

lemma repMat_mul {n m : ℕ} (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (x y : SpecialLinearGroup (Fin n) ℝ) :
    repMat ρ (x * y) = repMat ρ x * repMat ρ y := by
  simp [repMat]

lemma isMinorRatMat_rep_transvection {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t)
    (i j : Fin n) (hij : i ≠ j)
    {f : SpecialLinearGroup (Fin n) ℝ → ℝ} (hf : IsMinorRat f) :
    IsMinorRatMat (fun g => repMat ρ (transvectionSL i j hij (f g))) := by
  intro r s
  rcases h_trans i j hij r s with ⟨p, hp⟩
  have heq : (fun g => repMat ρ (transvectionSL i j hij (f g)) r s) =
      (fun g => p.eval (f g)) := by
    ext g
    exact hp (f g)
  rw [heq]
  exact hf.poly_eval p

lemma sl_coe_one {n : ℕ} :
    ((1 : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := rfl

lemma sl_coe_mul {n : ℕ} (x y : SpecialLinearGroup (Fin n) ℝ) :
    ((x * y : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
    (x : Matrix (Fin n) (Fin n) ℝ) * (y : Matrix (Fin n) (Fin n) ℝ) := rfl

lemma transvectionSL_coe {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    (transvectionSL i j hij t : Matrix (Fin n) (Fin n) ℝ) = Matrix.transvection i j t := rfl

lemma transvectionSL_inv {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    (transvectionSL i j hij t)⁻¹ = transvectionSL i j hij (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change Matrix.transvection i j t * Matrix.transvection i j (-t) = 1
  rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]

lemma leadingMinor_transvection_mul {n : ℕ} {i j : Fin n} (hji : j < i) (c : ℝ)
    (r : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    leadingMinor r (Matrix.transvection i j c * M) = leadingMinor r M := by
  unfold leadingMinor
  by_cases hi : i.val < r.val
  · have hj : j.val < r.val := lt_trans hji hi
    let i' : Fin r.val := ⟨i.val, hi⟩
    let j' : Fin r.val := ⟨j.val, hj⟩
    have hij' : i' ≠ j' := by
      intro h
      have hv : i'.val = j'.val := congrArg Fin.val h
      change i.val = j.val at hv
      have : j.val < i.val := hji
      omega
    have hsub :
        (Matrix.transvection i j c * M).submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) =
        Matrix.transvection i' j' c *
          (M.submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le)) := by
      ext a b
      simp only [submatrix_apply]
      by_cases ha : a = i'
      · subst ha
        have hai : Fin.castLE r.isLt.le i' = i := Fin.ext rfl
        have hbj : Fin.castLE r.isLt.le j' = j := Fin.ext rfl
        rw [hai, Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same]
        simp [hai, hbj]
      · have hne : Fin.castLE r.isLt.le a ≠ i := by
          intro h
          apply ha
          apply Fin.ext
          have hv : (Fin.castLE r.isLt.le a).val = i.val := congrArg Fin.val h
          exact hv
        rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hne,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]
        simp
    rw [hsub, Matrix.det_mul, Matrix.det_transvection_of_ne i' j' hij', one_mul]
  · have hsub :
        (Matrix.transvection i j c * M).submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) =
        M.submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) := by
      ext a b
      simp only [submatrix_apply]
      have hne : Fin.castLE r.isLt.le a ≠ i := by
        intro h
        have hv : (Fin.castLE r.isLt.le a).val = i.val := congrArg Fin.val h
        change a.val = i.val at hv
        omega
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hne]
    rw [hsub]

lemma leadingMinor_mul_transvection {n : ℕ} {i j : Fin n} (hij : i < j) (c : ℝ)
    (r : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    leadingMinor r (M * Matrix.transvection i j c) = leadingMinor r M := by
  unfold leadingMinor
  by_cases hj : j.val < r.val
  · have hi : i.val < r.val := lt_trans hij hj
    let i' : Fin r.val := ⟨i.val, hi⟩
    let j' : Fin r.val := ⟨j.val, hj⟩
    have hij' : i' ≠ j' := by
      intro h
      have hv : i'.val = j'.val := congrArg Fin.val h
      change i.val = j.val at hv
      have : i.val < j.val := hij
      omega
    have hsub :
        (M * Matrix.transvection i j c).submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) =
        (M.submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le)) *
          Matrix.transvection i' j' c := by
      ext a b
      simp only [submatrix_apply]
      by_cases hb : b = j'
      · subst hb
        have hbj : Fin.castLE r.isLt.le j' = j := Fin.ext rfl
        have hai : Fin.castLE r.isLt.le i' = i := Fin.ext rfl
        rw [hbj, Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_same]
        simp [hai, hbj]
      · have hne : Fin.castLE r.isLt.le b ≠ j := by
          intro h
          apply hb
          apply Fin.ext
          have hv : (Fin.castLE r.isLt.le b).val = j.val := congrArg Fin.val h
          exact hv
        rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hne,
          Matrix.mul_transvection_apply_of_ne _ _ _ _ hb]
        simp
    rw [hsub, Matrix.det_mul, Matrix.det_transvection_of_ne i' j' hij', mul_one]
  · have hsub :
        (M * Matrix.transvection i j c).submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) =
        M.submatrix (Fin.castLE r.isLt.le) (Fin.castLE r.isLt.le) := by
      ext a b
      simp only [submatrix_apply]
      have hne : Fin.castLE r.isLt.le b ≠ j := by
        intro h
        have hv : (Fin.castLE r.isLt.le b).val = j.val := congrArg Fin.val h
        change b.val = j.val at hv
        omega
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hne]
    rw [hsub]

lemma det_succ_of_last_col_zero {s : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin (s + 1)) (Fin (s + 1)) R)
    (hcol : ∀ i : Fin (s + 1), i ≠ Fin.last s → N i (Fin.last s) = 0) :
    N.det = (N.submatrix Fin.castSucc Fin.castSucc).det * N (Fin.last s) (Fin.last s) := by
  rw [Matrix.det_succ_column N (Fin.last s), Finset.sum_eq_single (Fin.last s)]
  · have hpow : (-1 : R) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ)) = 1 := by
      have hev : Even ((Fin.last s : ℕ) + (Fin.last s : ℕ)) := ⟨s, by simp⟩
      exact hev.neg_one_pow
    rw [hpow, one_mul, Fin.succAbove_last, mul_comm]
  · intro i _ hi
    rw [hcol i hi, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (Fin.last s)) h

lemma leadingMinor_succ_of_col_zero {n stage : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (h1 : stage + 1 < n)
    (hcol : ∀ i : Fin n, i.val < stage → M i ⟨stage, by omega⟩ = 0) :
    leadingMinor ⟨stage + 1, h1⟩ M =
      leadingMinor ⟨stage, by omega⟩ M * M ⟨stage, by omega⟩ ⟨stage, by omega⟩ := by
  let N : Matrix (Fin (stage + 1)) (Fin (stage + 1)) R :=
    M.submatrix (Fin.castLE h1.le) (Fin.castLE h1.le)
  have hNcol : ∀ i : Fin (stage + 1), i ≠ Fin.last stage → N i (Fin.last stage) = 0 := by
    intro i hi
    have hlt : i.val < stage := by
      have hne : i.val ≠ stage := fun hv => hi (Fin.ext hv)
      omega
    have hlast : Fin.castLE h1.le (Fin.last stage) = ⟨stage, by omega⟩ := Fin.ext rfl
    change M (Fin.castLE h1.le i) (Fin.castLE h1.le (Fin.last stage)) = 0
    rw [hlast]
    exact hcol (Fin.castLE h1.le i) hlt
  have hdet := det_succ_of_last_col_zero N hNcol
  have hsub : N.submatrix Fin.castSucc Fin.castSucc =
      M.submatrix (Fin.castLE (by omega : stage ≤ n)) (Fin.castLE (by omega : stage ≤ n)) := by
    ext a b
    rfl
  have hdiag : N (Fin.last stage) (Fin.last stage) = M ⟨stage, by omega⟩ ⟨stage, by omega⟩ := rfl
  change N.det = _
  rw [hdet, hsub, hdiag]
  rfl

lemma det_of_last_col_zero {n stage : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (h1 : stage + 1 = n)
    (hcol : ∀ i : Fin n, i.val < stage → M i ⟨stage, by omega⟩ = 0) :
    M.det = leadingMinor ⟨stage, by omega⟩ M * M ⟨stage, by omega⟩ ⟨stage, by omega⟩ := by
  let e : Fin (stage + 1) ≃ Fin n := finCongr h1
  let N : Matrix (Fin (stage + 1)) (Fin (stage + 1)) R := M.submatrix e e
  have hdet_eq : M.det = N.det := (Matrix.det_submatrix_equiv_self e M).symm
  have hNcol : ∀ i : Fin (stage + 1), i ≠ Fin.last stage → N i (Fin.last stage) = 0 := by
    intro i hi
    have hlt : i.val < stage := by
      have hne : i.val ≠ stage := fun hv => hi (Fin.ext hv)
      omega
    have hlast : e (Fin.last stage) = ⟨stage, by omega⟩ := Fin.ext rfl
    change M (e i) (e (Fin.last stage)) = 0
    rw [hlast]
    exact hcol (e i) hlt
  have hdet := det_succ_of_last_col_zero N hNcol
  have hsub : N.submatrix Fin.castSucc Fin.castSucc =
      M.submatrix (Fin.castLE (by omega : stage ≤ n)) (Fin.castLE (by omega : stage ≤ n)) := by
    ext a b
    rfl
  have hdiag : N (Fin.last stage) (Fin.last stage) = M ⟨stage, by omega⟩ ⟨stage, by omega⟩ := rfl
  rw [hdet_eq, hdet, hsub, hdiag]
  rfl

def gtList {n : ℕ} (k0 : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (k0 < i))

lemma mem_gtList {n : ℕ} (k0 i : Fin n) : i ∈ gtList k0 ↔ k0 < i := by
  simp [gtList]

lemma nodup_gtList {n : ℕ} (k0 : Fin n) : (gtList k0).Nodup :=
  (List.nodup_finRange n).filter _

noncomputable def prodColTransv {n : ℕ} (k0 : Fin n) (c : Fin n → ℝ) :
    (l : List (Fin n)) → (∀ i ∈ l, k0 < i) → SpecialLinearGroup (Fin n) ℝ
  | [], _ => 1
  | i :: rest, h =>
    transvectionSL i k0 (ne_of_gt (h i (List.mem_cons_self ..))) (c i) *
      prodColTransv k0 c rest (fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma leadingMinor_prodColTransv_mul {n : ℕ} (k0 : Fin n) (c : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, k0 < i) (r : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    leadingMinor r ((prodColTransv k0 c l hl : Matrix (Fin n) (Fin n) ℝ) * M) =
    leadingMinor r M := by
  induction l with
  | nil =>
    simp [prodColTransv]
  | cons i rest ih =>
    simp only [prodColTransv, sl_coe_mul, Matrix.mul_assoc]
    rw [transvectionSL_coe,
      leadingMinor_transvection_mul (hl i (List.mem_cons_self ..)),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]

lemma prodColTransv_mul_apply {n : ℕ} (k0 : Fin n) (c : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, k0 < i) (hnodup : l.Nodup)
    (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    ((prodColTransv k0 c l hl : Matrix (Fin n) (Fin n) ℝ) * M) a b =
      M a b + if a ∈ l then c a * M k0 b else 0 := by
  induction l generalizing a b with
  | nil =>
    simp [prodColTransv]
  | cons i rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hi_not_mem, hrest_nodup⟩
    have hrest_lt : ∀ j ∈ rest, k0 < j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hk0_not_mem : k0 ∉ rest := fun hk => (lt_irrefl k0) (hrest_lt k0 hk)
    simp only [prodColTransv, sl_coe_mul, Matrix.mul_assoc, transvectionSL_coe]
    by_cases ha : a = i
    · subst ha
      rw [Matrix.transvection_mul_apply_same, ih hrest_lt hrest_nodup, ih hrest_lt hrest_nodup]
      simp [hi_not_mem, hk0_not_mem]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha, ih hrest_lt hrest_nodup]
      simp [ha]

lemma isMinorRatMat_rep_prodColTransv_inv {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t)
    (k0 : Fin n) (c : SpecialLinearGroup (Fin n) ℝ → Fin n → ℝ)
    (hc : ∀ i : Fin n, IsMinorRat (fun g => c g i))
    (l : List (Fin n)) (hl : ∀ i ∈ l, k0 < i) :
    IsMinorRatMat (fun g => repMat ρ (prodColTransv k0 (c g) l hl)⁻¹) := by
  induction l with
  | nil =>
    simpa [prodColTransv, repMat_one] using IsMinorRatMat.one (n := n) (m := m)
  | cons i rest ih =>
    have hrest : ∀ j ∈ rest, k0 < j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have heq : (fun g => repMat ρ (prodColTransv k0 (c g) (i :: rest) hl)⁻¹) =
        (fun g => repMat ρ (prodColTransv k0 (c g) rest hrest)⁻¹ *
          repMat ρ (transvectionSL i k0 (ne_of_gt (hl i (List.mem_cons_self ..))) (-c g i))) := by
      ext g r s
      simp only [prodColTransv, _root_.mul_inv_rev, transvectionSL_inv, repMat_mul]
    rw [heq]
    exact (ih hrest).mul (isMinorRatMat_rep_transvection ρ h_trans _ _ _ (hc i).neg)

noncomputable def prodRowTransv {n : ℕ} (k0 : Fin n) (d : Fin n → ℝ) :
    (l : List (Fin n)) → (∀ j ∈ l, k0 < j) → SpecialLinearGroup (Fin n) ℝ
  | [], _ => 1
  | j :: rest, h =>
    prodRowTransv k0 d rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) *
      transvectionSL k0 j (ne_of_lt (h j (List.mem_cons_self ..))) (d j)

lemma leadingMinor_mul_prodRowTransv {n : ℕ} (k0 : Fin n) (d : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ j ∈ l, k0 < j) (r : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    leadingMinor r (M * (prodRowTransv k0 d l hl : Matrix (Fin n) (Fin n) ℝ)) =
    leadingMinor r M := by
  induction l with
  | nil =>
    simp [prodRowTransv]
  | cons j rest ih =>
    simp only [prodRowTransv, sl_coe_mul, ← Matrix.mul_assoc]
    rw [transvectionSL_coe,
      leadingMinor_mul_transvection (hl j (List.mem_cons_self ..)),
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]

lemma mul_prodRowTransv_apply {n : ℕ} (k0 : Fin n) (d : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ j ∈ l, k0 < j) (hnodup : l.Nodup)
    (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (M * (prodRowTransv k0 d l hl : Matrix (Fin n) (Fin n) ℝ)) a b =
      M a b + if b ∈ l then d b * M a k0 else 0 := by
  induction l generalizing a b with
  | nil =>
    simp [prodRowTransv]
  | cons j rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hj_not_mem, hrest_nodup⟩
    have hrest_lt : ∀ x ∈ rest, k0 < x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hk0_not_mem : k0 ∉ rest := fun hk => (lt_irrefl k0) (hrest_lt k0 hk)
    simp only [prodRowTransv, sl_coe_mul, ← Matrix.mul_assoc, transvectionSL_coe]
    by_cases hb : b = j
    · subst hb
      rw [Matrix.mul_transvection_apply_same, ih hrest_lt hrest_nodup, ih hrest_lt hrest_nodup]
      simp [hj_not_mem, hk0_not_mem]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb, ih hrest_lt hrest_nodup]
      simp [hb]

lemma isMinorRatMat_rep_prodRowTransv_inv {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t)
    (k0 : Fin n) (d : SpecialLinearGroup (Fin n) ℝ → Fin n → ℝ)
    (hd : ∀ j : Fin n, IsMinorRat (fun g => d g j))
    (l : List (Fin n)) (hl : ∀ j ∈ l, k0 < j) :
    IsMinorRatMat (fun g => repMat ρ (prodRowTransv k0 (d g) l hl)⁻¹) := by
  induction l with
  | nil =>
    simpa [prodRowTransv, repMat_one] using IsMinorRatMat.one (n := n) (m := m)
  | cons j rest ih =>
    have hrest : ∀ x ∈ rest, k0 < x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have heq : (fun g => repMat ρ (prodRowTransv k0 (d g) (j :: rest) hl)⁻¹) =
        (fun g =>
          repMat ρ (transvectionSL k0 j (ne_of_lt (hl j (List.mem_cons_self ..))) (-d g j)) *
          repMat ρ (prodRowTransv k0 (d g) rest hrest)⁻¹) := by
      ext g r s
      simp only [prodRowTransv, _root_.mul_inv_rev, transvectionSL_inv, repMat_mul]
    rw [heq]
    exact (isMinorRatMat_rep_transvection ρ h_trans _ _ _ (hd j).neg).mul (ih hrest)

lemma ldu_stage_induction {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t) :
    ∀ stage : ℕ, stage ≤ n →
      ∃ (A L U : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ),
        (∀ g : SpecialLinearGroup (Fin n) ℝ, AllMinorsNeZero g →
          g = L g * A g * U g ∧
          (∀ i j : Fin n, (i.val < stage ∨ j.val < stage) → i ≠ j →
            (A g : Matrix (Fin n) (Fin n) ℝ) i j = 0) ∧
          (∀ k : Fin n, leadingMinor k (A g : Matrix (Fin n) (Fin n) ℝ) =
            leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ))) ∧
        (∀ i j : Fin n, IsMinorRat (fun g => (A g : Matrix (Fin n) (Fin n) ℝ) i j)) ∧
        IsMinorRatMat (fun g => repMat ρ (L g)) ∧
        IsMinorRatMat (fun g => repMat ρ (U g)) := by
  intro stage
  induction stage with
  | zero =>
    intro _
    refine ⟨id, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_⟩
    · intro g _
      refine ⟨by simp, ?_, fun _ => rfl⟩
      intro i j h _
      omega
    · intro i j
      exact IsMinorRat.entry i j
    · simpa [repMat_one] using IsMinorRatMat.one (n := n) (m := m)
    · simpa [repMat_one] using IsMinorRatMat.one (n := n) (m := m)
  | succ stage ih =>
    intro hstage1
    rcases ih (Nat.le_of_succ_le hstage1) with ⟨A, L, U, hInv, hA_rat, hL_rat, hU_rat⟩
    let k0 : Fin n := ⟨stage, by omega⟩
    have hk0_val : k0.val = stage := rfl
    let pivot : SpecialLinearGroup (Fin n) ℝ → ℝ :=
      fun g => (A g : Matrix (Fin n) (Fin n) ℝ) k0 k0
    have hpivot_ne : ∀ g, AllMinorsNeZero g → pivot g ≠ 0 := by
      intro g hg
      rcases hInv g hg with ⟨_, hzero, hmin⟩
      have hcol : ∀ i : Fin n, i.val < stage → (A g : Matrix (Fin n) (Fin n) ℝ) i k0 = 0 := by
        intro i hi
        exact hzero i k0 (Or.inl hi) (fun h => by have := congrArg Fin.val h; omega)
      by_cases hlt : stage + 1 < n
      · have hmul := leadingMinor_succ_of_col_zero (A g : Matrix (Fin n) (Fin n) ℝ) hlt hcol
        rw [hmin ⟨stage + 1, hlt⟩, hmin k0] at hmul
        intro hp0
        have : leadingMinor ⟨stage + 1, hlt⟩ (g : Matrix (Fin n) (Fin n) ℝ) = 0 := by
          rw [hmul, show (A g : Matrix (Fin n) (Fin n) ℝ) k0 k0 = pivot g from rfl, hp0, mul_zero]
        exact hg ⟨stage + 1, hlt⟩ this
      · have heq : stage + 1 = n := by omega
        have hmul := det_of_last_col_zero (A g : Matrix (Fin n) (Fin n) ℝ) heq hcol
        rw [(A g).prop, hmin k0] at hmul
        intro hp0
        have : (1 : ℝ) = 0 := by
          rw [hmul, show (A g : Matrix (Fin n) (Fin n) ℝ) k0 k0 = pivot g from rfl, hp0, mul_zero]
        exact one_ne_zero this
    have hpivot_inv_rat : IsMinorRat (fun g => (pivot g)⁻¹) := by
      by_cases hlt : stage + 1 < n
      · let k1 : Fin n := ⟨stage + 1, hlt⟩
        have hrat : IsMinorRat (fun g : SpecialLinearGroup (Fin n) ℝ =>
            leadingMinor k0 (g : Matrix (Fin n) (Fin n) ℝ) *
            (leadingMinor k1 (g : Matrix (Fin n) (Fin n) ℝ))⁻¹) :=
          (IsMinorRat.of_leadingMinor k0).mul (IsMinorRat.of_inv_leadingMinor k1)
        refine hrat.congr fun g hg => ?_
        rcases hInv g hg with ⟨_, hzero, hmin⟩
        have hcol : ∀ i : Fin n, i.val < stage → (A g : Matrix (Fin n) (Fin n) ℝ) i k0 = 0 := by
          intro i hi
          exact hzero i k0 (Or.inl hi) (fun h => by have := congrArg Fin.val h; omega)
        have hmul := leadingMinor_succ_of_col_zero (A g : Matrix (Fin n) (Fin n) ℝ) hlt hcol
        rw [hmin k1, hmin k0] at hmul
        have hmk1 : leadingMinor k1 (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := hg k1
        have hp : pivot g ≠ 0 := hpivot_ne g hg
        apply eq_inv_of_mul_eq_one_left
        rw [mul_assoc, show leadingMinor k1 (g : Matrix (Fin n) (Fin n) ℝ) =
            leadingMinor k0 (g : Matrix (Fin n) (Fin n) ℝ) * pivot g from hmul]
        field_simp [hg k0, hp]
      · have heq : stage + 1 = n := by omega
        refine (IsMinorRat.of_leadingMinor k0).congr fun g hg => ?_
        rcases hInv g hg with ⟨_, hzero, hmin⟩
        have hcol : ∀ i : Fin n, i.val < stage → (A g : Matrix (Fin n) (Fin n) ℝ) i k0 = 0 := by
          intro i hi
          exact hzero i k0 (Or.inl hi) (fun h => by have := congrArg Fin.val h; omega)
        have hmul := det_of_last_col_zero (A g : Matrix (Fin n) (Fin n) ℝ) heq hcol
        rw [(A g).prop, hmin k0] at hmul
        exact eq_inv_of_mul_eq_one_left hmul.symm
    let c : SpecialLinearGroup (Fin n) ℝ → Fin n → ℝ :=
      fun g i => -(A g : Matrix (Fin n) (Fin n) ℝ) i k0 * (pivot g)⁻¹
    let d : SpecialLinearGroup (Fin n) ℝ → Fin n → ℝ :=
      fun g j => -(A g : Matrix (Fin n) (Fin n) ℝ) k0 j * (pivot g)⁻¹
    have hc_rat : ∀ i : Fin n, IsMinorRat (fun g => c g i) := fun i =>
      (hA_rat i k0).neg.mul hpivot_inv_rat
    have hd_rat : ∀ j : Fin n, IsMinorRat (fun g => d g j) := fun j =>
      (hA_rat k0 j).neg.mul hpivot_inv_rat
    have hgt : ∀ i ∈ gtList k0, k0 < i := fun i hi => (mem_gtList k0 i).mp hi
    let Lstep : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => prodColTransv k0 (c g) (gtList k0) hgt
    let Ustep : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => prodRowTransv k0 (d g) (gtList k0) hgt
    let A' : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => Lstep g * A g * Ustep g
    let L' : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => L g * (Lstep g)⁻¹
    let U' : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => (Ustep g)⁻¹ * U g
    have hLA_apply : ∀ g (a b : Fin n),
        ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b =
        (A g : Matrix (Fin n) (Fin n) ℝ) a b +
          if k0 < a then c g a * (A g : Matrix (Fin n) (Fin n) ℝ) k0 b else 0 := by
      intro g a b
      rw [sl_coe_mul,
        prodColTransv_mul_apply k0 (c g) (gtList k0) hgt (nodup_gtList k0)]
      simp [mem_gtList]
    have hA'_apply : ∀ g (a b : Fin n),
        (A' g : Matrix (Fin n) (Fin n) ℝ) a b =
        ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b +
          if k0 < b then
            d g b * ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a k0
          else 0 := by
      intro g a b
      change (((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (Ustep g : Matrix (Fin n) (Fin n) ℝ)) a b = _
      rw [mul_prodRowTransv_apply k0 (d g) (gtList k0) hgt (nodup_gtList k0)]
      simp [mem_gtList]
    refine ⟨A', L', U', ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases hInv g hg with ⟨hfact, hzero, hmin⟩
      have hp : pivot g ≠ 0 := hpivot_ne g hg
      refine ⟨?_, ?_, ?_⟩
      · simp only [L', A', U']
        calc g = L g * A g * U g := hfact
          _ = L g * ((Lstep g)⁻¹ * Lstep g) * A g * (Ustep g * (Ustep g)⁻¹) * U g := by
                simp
          _ = (L g * (Lstep g)⁻¹) * (Lstep g * A g * Ustep g) * ((Ustep g)⁻¹ * U g) := by
                simp [mul_assoc]
      · intro i j hij hne
        have hLA_col_k0 : ∀ a : Fin n, a ≠ k0 →
            ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a k0 = 0 := by
          intro a ha
          rw [hLA_apply]
          by_cases hka : k0 < a
          · simp only [hka, ↓reduceIte, c]
            have : -(A g : Matrix (Fin n) (Fin n) ℝ) a k0 * (pivot g)⁻¹ *
                (A g : Matrix (Fin n) (Fin n) ℝ) k0 k0 =
                -(A g : Matrix (Fin n) (Fin n) ℝ) a k0 := by
              change -(A g : Matrix (Fin n) (Fin n) ℝ) a k0 * (pivot g)⁻¹ * pivot g = _
              rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
            rw [this, add_neg_cancel]
          · simp only [hka, ↓reduceIte, add_zero]
            have hlt : a.val < stage := by
              have hne' : a.val ≠ stage := fun hv => ha (Fin.ext (by omega))
              have hle : a.val ≤ stage := by
                change ¬ k0.val < a.val at hka
                omega
              omega
            exact hzero a k0 (Or.inl hlt) ha
        have hLA_lt_k0 : ∀ a b : Fin n, b.val < stage → a ≠ b →
            ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b = 0 := by
          intro a b hb hab
          rw [hLA_apply]
          have h1 : (A g : Matrix (Fin n) (Fin n) ℝ) a b = 0 := hzero a b (Or.inr hb) hab
          have h2 : (A g : Matrix (Fin n) (Fin n) ℝ) k0 b = 0 :=
            hzero k0 b (Or.inr hb) (fun h => by have := congrArg Fin.val h; omega)
          simp [h1, h2]
        rw [hA'_apply]
        by_cases hi : i.val < stage
        · have hnot_ki : ¬ k0 < i := by
            change ¬ k0.val < i.val
            omega
          have hLA_ij :
              ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
            rw [hLA_apply]
            simp only [hnot_ki, ↓reduceIte, add_zero]
            exact hzero i j (Or.inl hi) hne
          have hLA_ik0 :
              ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k0 = 0 :=
            hLA_col_k0 i (fun h => by have := congrArg Fin.val h; omega)
          simp [hLA_ij, hLA_ik0]
        · by_cases hj : j.val < stage
          · have hnot_kj : ¬ k0 < j := by
              change ¬ k0.val < j.val
              omega
            simp only [hnot_kj, ↓reduceIte, add_zero]
            exact hLA_lt_k0 i j hj hne
          · rcases hij with hi' | hj'
            · have hi_eq : i = k0 := Fin.ext (by omega)
              subst hi_eq
              have hkj : k0 < j := by
                have hne' : k0.val ≠ j.val := fun hv => hne (Fin.ext hv)
                change k0.val < j.val
                omega
              have hnot_kk : ¬ k0 < k0 := lt_irrefl k0
              simp only [hkj, ↓reduceIte, hLA_apply, hnot_kk, add_zero, d]
              have : -(A g : Matrix (Fin n) (Fin n) ℝ) k0 j * (pivot g)⁻¹ *
                  (A g : Matrix (Fin n) (Fin n) ℝ) k0 k0 =
                  -(A g : Matrix (Fin n) (Fin n) ℝ) k0 j := by
                change -(A g : Matrix (Fin n) (Fin n) ℝ) k0 j * (pivot g)⁻¹ * pivot g = _
                rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
              rw [this, add_neg_cancel]
            · have hj_eq : j = k0 := Fin.ext (by omega)
              subst hj_eq
              have hnot_kk : ¬ k0 < k0 := lt_irrefl k0
              simp only [hnot_kk, ↓reduceIte, add_zero]
              exact hLA_col_k0 i hne
      · intro k
        change leadingMinor k (((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) * (Ustep g : Matrix (Fin n) (Fin n) ℝ)) = _
        rw [leadingMinor_mul_prodRowTransv, sl_coe_mul,
          leadingMinor_prodColTransv_mul, hmin k]
    · have hLA_rat : ∀ a b : Fin n,
          IsMinorRat (fun g =>
            ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b) := by
        intro a b
        have heq : (fun g =>
            ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b) =
            (fun g => (A g : Matrix (Fin n) (Fin n) ℝ) a b +
              if k0 < a then c g a * (A g : Matrix (Fin n) (Fin n) ℝ) k0 b else 0) := by
          ext g
          exact hLA_apply g a b
        rw [heq]
        by_cases hka : k0 < a
        · simp only [hka, ↓reduceIte]
          exact (hA_rat a b).add ((hc_rat a).mul (hA_rat k0 b))
        · simp only [hka, ↓reduceIte, add_zero]
          exact hA_rat a b
      intro a b
      have heq : (fun g => (A' g : Matrix (Fin n) (Fin n) ℝ) a b) =
          (fun g =>
            ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b +
            if k0 < b then
              d g b *
                ((Lstep g * A g : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a k0
            else 0) := by
        ext g
        exact hA'_apply g a b
      rw [heq]
      by_cases hkb : k0 < b
      · simp only [hkb, ↓reduceIte]
        exact (hLA_rat a b).add ((hd_rat b).mul (hLA_rat a k0))
      · simp only [hkb, ↓reduceIte, add_zero]
        exact hLA_rat a b
    · have heq : (fun g => repMat ρ (L' g)) =
          (fun g => repMat ρ (L g) * repMat ρ (Lstep g)⁻¹) := by
        ext g r s
        simp [L', repMat_mul]
      rw [heq]
      exact hL_rat.mul (isMinorRatMat_rep_prodColTransv_inv ρ h_trans k0 c hc_rat (gtList k0) hgt)
    · have heq : (fun g => repMat ρ (U' g)) =
          (fun g => repMat ρ (Ustep g)⁻¹ * repMat ρ (U g)) := by
        ext g r s
        simp [U', repMat_mul]
      rw [heq]
      exact (isMinorRatMat_rep_prodRowTransv_inv ρ h_trans k0 d hd_rat (gtList k0) hgt).mul hU_rat

noncomputable def weylSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    SpecialLinearGroup (Fin n) ℝ :=
  transvectionSL i j hij a * transvectionSL j i hij.symm (-a⁻¹) * transvectionSL i j hij a

noncomputable def diagPairSL {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    SpecialLinearGroup (Fin n) ℝ :=
  weylSL i j hij a * weylSL i j hij (-1)

lemma weylSL_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) (r s : Fin n) :
    (weylSL i j hij a : Matrix (Fin n) (Fin n) ℝ) r s =
      if r = i then (if s = j then a else 0)
      else if r = j then (if s = i then -a⁻¹ else 0)
      else if r = s then 1 else 0 := by
  have h1 : (weylSL i j hij a : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.transvection i j a *
        (Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a) := by
    simp only [weylSL, sl_coe_mul, transvectionSL_coe, Matrix.mul_assoc]
  rw [h1]
  by_cases hri : r = i
  · subst r
    rw [Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hij,
      Matrix.transvection_mul_apply_same]
    have hTjs : Matrix.transvection i j a j s = if s = j then 1 else 0 := by
      simp [Matrix.transvection, Matrix.one_apply, hij, eq_comm]
    have hcalc : Matrix.transvection i j a i s +
        a * (Matrix.transvection i j a j s + -a⁻¹ * Matrix.transvection i j a i s) =
        a * Matrix.transvection i j a j s := by
      have : a * (-a⁻¹) = -1 := by field_simp [ha]
      calc Matrix.transvection i j a i s +
            a * (Matrix.transvection i j a j s + -a⁻¹ * Matrix.transvection i j a i s)
          = a * Matrix.transvection i j a j s +
            (1 + a * (-a⁻¹)) * Matrix.transvection i j a i s := by ring
        _ = a * Matrix.transvection i j a j s := by rw [this]; ring
    rw [hcalc, hTjs]
    simp only [↓reduceIte]
    split_ifs <;> simp
  · by_cases hrj : r = j
    · subst r
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij.symm,
        Matrix.transvection_mul_apply_same]
      simp only [hri, ↓reduceIte]
      have hTjs : Matrix.transvection i j a j s = if s = j then 1 else 0 := by
        simp [Matrix.transvection, Matrix.one_apply, hij, eq_comm]
      have hTis : Matrix.transvection i j a i s =
          (if s = i then 1 else 0) + (if s = j then a else 0) := by
        simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]
      rw [hTjs, hTis]
      by_cases hsi : s = i
      · subst s
        simp [hij]
      · by_cases hsj : s = j
        · subst s
          simp only [hsi, ↓reduceIte, zero_add]
          field_simp [ha]
          ring
        · simp [hsi, hsj]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hri,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hrj]
      simp only [hri, hrj, ↓reduceIte]
      simp [Matrix.transvection, Matrix.one_apply, Ne.symm hri]

lemma diagPairSL_coe {n : ℕ} (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    (diagPairSL i j hij a : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun r : Fin n => if r = i then a else if r = j then a⁻¹ else 1) := by
  ext r s
  rw [diagPairSL, sl_coe_mul, Matrix.mul_apply, Matrix.diagonal_apply]
  have hneg1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hterm : ∀ t : Fin n,
      (weylSL i j hij a : Matrix (Fin n) (Fin n) ℝ) r t *
      (weylSL i j hij (-1) : Matrix (Fin n) (Fin n) ℝ) t s =
      (if r = i then (if t = j then a else 0)
       else if r = j then (if t = i then -a⁻¹ else 0)
       else if r = t then 1 else 0) *
      (if t = i then (if s = j then (-1 : ℝ) else 0)
       else if t = j then (if s = i then -((-1 : ℝ)⁻¹) else 0)
       else if t = s then 1 else 0) := by
    intro t
    rw [weylSL_apply i j hij ha r t, weylSL_apply i j hij hneg1 t s]
  simp_rw [hterm]
  by_cases hri : r = i
  · subst r
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, hij.symm]
      by_cases hsi : s = i
      · subst s; norm_num
      · simp [hsi, Ne.symm hsi]
    · intro t _ htj
      simp [htj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · by_cases hrj : r = j
    · subst r
      rw [Finset.sum_eq_single i]
      · simp only [hri, ↓reduceIte]
        by_cases hsj : s = j
        · subst s; norm_num
        · simp [hsj, Ne.symm hsj]
      · intro t _ hti
        simp [hri, hti]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single r]
      · simp only [hri, hrj, ↓reduceIte, one_mul]
      · intro t _ htr
        simp [hri, hrj, Ne.symm htr]
      · intro h
        exact absurd (Finset.mem_univ r) h

noncomputable def diagProdSL {n : ℕ} (M : Fin n → ℝ) :
    (s : ℕ) → s < n → SpecialLinearGroup (Fin n) ℝ
  | 0, _ => 1
  | s + 1, hs =>
    diagProdSL M s (by omega) *
      diagPairSL ⟨s, by omega⟩ ⟨s + 1, hs⟩ (by simp [Fin.ext_iff]) (M ⟨s + 1, hs⟩)

lemma diagProdSL_coe {n : ℕ} (M : Fin n → ℝ) (hM : ∀ k : Fin n, M k ≠ 0) :
    ∀ (s : ℕ) (hs : s < n), M ⟨0, by omega⟩ = 1 →
      (diagProdSL M s hs : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun r : Fin n =>
        if hr : r.val < s then M ⟨r.val + 1, by omega⟩ * (M r)⁻¹
        else if r.val = s then (M r)⁻¹
        else 1) := by
  intro s
  induction s with
  | zero =>
    intro hs hM0
    ext a b
    simp only [diagProdSL, sl_coe_one, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Nat.not_lt_zero, dite_false]
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
        simp [ha, hM0]
      · simp [ha0]
    · simp [hab]
  | succ s ih =>
    intro hs hM0
    simp only [diagProdSL, sl_coe_mul]
    rw [ih (by omega) hM0,
      diagPairSL_coe ⟨s, by omega⟩ ⟨s + 1, hs⟩ (by simp [Fin.ext_iff]) (hM ⟨s + 1, hs⟩),
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext r
    by_cases hlt : r.val < s
    · have h1 : r.val < s + 1 := by omega
      have hne1 : r ≠ ⟨s, by omega⟩ := fun h => by
        simp only [Fin.ext_iff] at h; omega
      have hne2 : r ≠ ⟨s + 1, hs⟩ := fun h => by
        simp only [Fin.ext_iff] at h; omega
      rw [dif_pos hlt, dif_pos h1, if_neg hne1, if_neg hne2, mul_one]
    · by_cases heq : r.val = s
      · have h1 : r.val < s + 1 := by omega
        have hr1 : r = ⟨s, by omega⟩ := Fin.ext heq
        have hr2 : (⟨r.val + 1, by omega⟩ : Fin n) = ⟨s + 1, hs⟩ := Fin.ext (by dsimp; omega)
        rw [dif_neg hlt, if_pos heq, if_pos hr1, dif_pos h1, hr2, mul_comm]
      · by_cases heq2 : r.val = s + 1
        · have hnot1 : ¬ r.val < s + 1 := by omega
          have hne1 : r ≠ ⟨s, by omega⟩ := fun h => by
            simp only [Fin.ext_iff] at h; omega
          have hr2 : r = ⟨s + 1, hs⟩ := Fin.ext heq2
          rw [dif_neg hlt, if_neg heq, if_neg hne1, if_pos hr2, dif_neg hnot1, if_pos heq2,
            one_mul, hr2]
        · have hnot1 : ¬ r.val < s + 1 := by omega
          have hne1 : r ≠ ⟨s, by omega⟩ := fun h => by
            simp only [Fin.ext_iff] at h; omega
          have hne2 : r ≠ ⟨s + 1, hs⟩ := fun h => by
            simp only [Fin.ext_iff] at h; omega
          rw [dif_neg hlt, if_neg heq, if_neg hne1, if_neg hne2, dif_neg hnot1, if_neg heq2,
            mul_one]

lemma isMinorRatMat_rep_diagProdSL {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t) :
    ∀ (s : ℕ) (hs : s < n),
      IsMinorRatMat (fun g : SpecialLinearGroup (Fin n) ℝ =>
        repMat ρ (diagProdSL (fun k => leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) s hs)) := by
  intro s
  induction s with
  | zero =>
    intro hs
    simpa [diagProdSL, repMat_one] using IsMinorRatMat.one (n := n) (m := m)
  | succ s ih =>
    intro hs
    let i0 : Fin n := ⟨s, by omega⟩
    let j0 : Fin n := ⟨s + 1, hs⟩
    have hij : i0 ≠ j0 := by simp [i0, j0, Fin.ext_iff]
    have hstep : IsMinorRatMat (fun g : SpecialLinearGroup (Fin n) ℝ =>
        repMat ρ (diagPairSL i0 j0 hij (leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ)))) := by
      have heq : (fun g : SpecialLinearGroup (Fin n) ℝ =>
          repMat ρ (diagPairSL i0 j0 hij (leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ)))) =
          (fun g : SpecialLinearGroup (Fin n) ℝ =>
            repMat ρ (transvectionSL i0 j0 hij (leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ))) *
            repMat ρ (transvectionSL j0 i0 hij.symm
              (-(leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ))⁻¹)) *
            repMat ρ (transvectionSL i0 j0 hij (leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ))) *
            repMat ρ (weylSL i0 j0 hij (-1))) := by
        ext g r s
        simp [diagPairSL, weylSL, repMat_mul]
      rw [heq]
      exact (((isMinorRatMat_rep_transvection ρ h_trans i0 j0 hij
          (IsMinorRat.of_leadingMinor j0)).mul
        (isMinorRatMat_rep_transvection ρ h_trans j0 i0 hij.symm
          (IsMinorRat.of_inv_leadingMinor j0).neg)).mul
        (isMinorRatMat_rep_transvection ρ h_trans i0 j0 hij
          (IsMinorRat.of_leadingMinor j0))).mul
        (IsMinorRatMat.const _)
    have heq : (fun g : SpecialLinearGroup (Fin n) ℝ =>
        repMat ρ (diagProdSL (fun k => leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) (s + 1) hs)) =
        (fun g : SpecialLinearGroup (Fin n) ℝ =>
          repMat ρ (diagProdSL (fun k => leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) s (by omega)) *
          repMat ρ (diagPairSL i0 j0 hij (leadingMinor j0 (g : Matrix (Fin n) (Fin n) ℝ)))) := by
      ext g r s
      simp [diagProdSL, repMat_mul, i0, j0]
    rw [heq]
    exact (ih (by omega)).mul hstep

end MO350917.Bruhat

theorem bruhat_rational_rep {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (h_trans : ∀ (i j : Fin n) (hij : i ≠ j) (r s : Fin m),
      ∃ p : Polynomial ℝ, ∀ t : ℝ,
        ((ρ (transvectionSL i j hij t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          p.eval t) :
    ∃ (e : Fin n → ℕ) (P : Fin m → Fin m → MvPolynomial (Fin n × Fin n) ℝ),
      ∀ (g : SpecialLinearGroup (Fin n) ℝ),
        (∀ k : Fin n, leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0) →
        ∀ r s : Fin m,
          (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) *
            ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
            (P r s) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨Fin.elim0, fun r s => MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) ℝ) r s),
      fun g _ r s => ?_⟩
    have hg1 : g = 1 := by
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    subst hg1
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rcases MO350917.Bruhat.ldu_stage_induction ρ h_trans n le_rfl with
      ⟨A, L, U, hInv, _, hL_rat, hU_rat⟩
    let D : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ :=
      fun g => MO350917.Bruhat.diagProdSL
        (fun k => leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) (n - 1) (by omega)
    have hA_eq_D : ∀ g : SpecialLinearGroup (Fin n) ℝ, MO350917.Bruhat.AllMinorsNeZero g →
        A g = D g := by
      intro g hg
      rcases hInv g hg with ⟨_, hzero, hmin⟩
      have hM0 : leadingMinor ⟨0, hn_pos⟩ (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simp [leadingMinor]
      apply Subtype.ext
      rw [show (D g : Matrix (Fin n) (Fin n) ℝ) = _ from
        MO350917.Bruhat.diagProdSL_coe
          (fun k => leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) hg (n - 1) (by omega) hM0]
      ext i j
      rw [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hcol : ∀ a : Fin n, a.val < i.val → (A g : Matrix (Fin n) (Fin n) ℝ) a i = 0 := by
          intro a ha
          exact hzero a i (Or.inl a.isLt) (fun h => by have := congrArg Fin.val h; omega)
        by_cases hlt : i.val < n - 1
        · have h1 : i.val + 1 < n := by omega
          have hmul := MO350917.Bruhat.leadingMinor_succ_of_col_zero
            (A g : Matrix (Fin n) (Fin n) ℝ) h1 hcol
          rw [hmin ⟨i.val + 1, h1⟩, hmin ⟨i.val, i.isLt⟩] at hmul
          have hmi : leadingMinor i (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := hg i
          simp only [hlt, ↓reduceDIte]
          have hmul' : leadingMinor ⟨i.val + 1, h1⟩ (g : Matrix (Fin n) (Fin n) ℝ) =
              leadingMinor i (g : Matrix (Fin n) (Fin n) ℝ) *
                (A g : Matrix (Fin n) (Fin n) ℝ) i i := hmul
          rw [hmul']
          field_simp [hmi]
        · have heq : i.val = n - 1 := by omega
          have h1 : i.val + 1 = n := by omega
          have hmul := MO350917.Bruhat.det_of_last_col_zero
            (A g : Matrix (Fin n) (Fin n) ℝ) h1 hcol
          rw [(A g).prop, hmin ⟨i.val, i.isLt⟩] at hmul
          have hmi : leadingMinor i (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := hg i
          rw [dif_neg hlt, if_pos heq]
          have hmul' : (1 : ℝ) = leadingMinor i (g : Matrix (Fin n) (Fin n) ℝ) *
              (A g : Matrix (Fin n) (Fin n) ℝ) i i := hmul
          exact eq_inv_of_mul_eq_one_right hmul'.symm
      · simp only [hij, ↓reduceIte]
        exact hzero i j (Or.inl i.isLt) hij
    have hD_rat : MO350917.Bruhat.IsMinorRatMat (fun g => MO350917.Bruhat.repMat ρ (D g)) :=
      MO350917.Bruhat.isMinorRatMat_rep_diagProdSL ρ h_trans (n - 1) (by omega)
    have hprod_rat : MO350917.Bruhat.IsMinorRatMat (fun g => MO350917.Bruhat.repMat ρ g) := by
      refine ((hL_rat.mul hD_rat).mul hU_rat).congr fun g hg => ?_
      rcases hInv g hg with ⟨hfact, _, _⟩
      rw [← MO350917.Bruhat.repMat_mul, ← MO350917.Bruhat.repMat_mul, ← hA_eq_D g hg, ← hfact]
    exact MO350917.Bruhat.IsMinorRatMat.uniform hprod_rat

namespace MO350917.Denom

abbrev MatPoly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℝ

def matToVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n × Fin n → ℝ :=
  fun p => A p.1 p.2

noncomputable def Xmat (n : ℕ) : Matrix (Fin n) (Fin n) (MatPoly n) :=
  Matrix.of (fun i j => MvPolynomial.X (i, j))

noncomputable def mapC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MatPoly n) :=
  M.map MvPolynomial.C

noncomputable def detPoly (n : ℕ) : MatPoly n :=
  (Xmat n).det

noncomputable def minorPoly {n : ℕ} (k : Fin n) : MatPoly n :=
  leadingMinor k (Xmat n)

lemma eval_detPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial.eval (matToVec A) (detPoly n) = A.det := by
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Xmat, matToVec]

lemma eval_minorPoly {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial.eval (matToVec A) (minorPoly k) = leadingMinor k A := by
  unfold minorPoly leadingMinor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Xmat, matToVec]

lemma leadingMinor_one {n : ℕ} (k : Fin n) :
    leadingMinor k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  unfold leadingMinor
  have hsub :
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  rw [hsub, Matrix.det_one]

lemma leadingMinor_zero_val {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin n) (hk : k.val = 0) (A : Matrix (Fin n) (Fin n) R) :
    leadingMinor k A = 1 := by
  unfold leadingMinor
  have : IsEmpty (Fin k.val) := by
    rw [hk]
    infer_instance
  exact Matrix.det_isEmpty

def idx0 {n : ℕ} (hn : 2 ≤ n) : Fin n :=
  ⟨0, by omega⟩

noncomputable def row0Diag {n : ℕ} (hn : 2 ≤ n) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => if i = idx0 hn then c else 1)

lemma det_row0Diag {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    (row0Diag hn c).det = c := by
  unfold row0Diag
  rw [Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

noncomputable def liftSL {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) : SpecialLinearGroup (Fin n) ℝ :=
  ⟨row0Diag hn A.det⁻¹ * A, by
    rw [Matrix.det_mul, det_row0Diag, inv_mul_cancel₀ hA]⟩

lemma liftSL_apply {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (i j : Fin n) :
    ((liftSL hn A hA : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      (if i = idx0 hn then A.det⁻¹ else 1) * A i j := by
  simp [liftSL, row0Diag, Matrix.diagonal_mul]

lemma liftSL_of_SL {n : ℕ} (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin n) ℝ)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0) :
    liftSL hn (g : Matrix (Fin n) (Fin n) ℝ) hg = g := by
  ext i j
  simp [liftSL_apply, g.prop]

lemma liftSL_mul_SL {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (h : SpecialLinearGroup (Fin n) ℝ)
    (hAh : (A * (h : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0) :
    liftSL hn (A * (h : Matrix (Fin n) (Fin n) ℝ)) hAh = liftSL hn A hA * h := by
  apply Subtype.ext
  change row0Diag hn (A * (h : Matrix (Fin n) (Fin n) ℝ)).det⁻¹ *
      (A * (h : Matrix (Fin n) (Fin n) ℝ)) =
    (row0Diag hn A.det⁻¹ * A) * (h : Matrix (Fin n) (Fin n) ℝ)
  rw [Matrix.det_mul, h.prop, mul_one, Matrix.mul_assoc]

lemma leadingMinor_liftSL {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (k : Fin n) :
    leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ) =
      if k.val = 0 then 1 else A.det⁻¹ * leadingMinor k A := by
  split_ifs with hk
  · exact leadingMinor_zero_val k hk _
  · unfold leadingMinor
    have hsub :
        ((liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ).submatrix
          (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)) =
        Matrix.diagonal (fun i : Fin k.val => if i.val = 0 then A.det⁻¹ else 1) *
          A.submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le) := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_mul, liftSL_apply, idx0, Fin.ext_iff]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    have hprod :
        (∏ i : Fin k.val, if i.val = 0 then A.det⁻¹ else 1) = A.det⁻¹ := by
      let z : Fin k.val := ⟨0, by omega⟩
      have heq : (fun i : Fin k.val => if i.val = 0 then A.det⁻¹ else 1) =
          (fun i : Fin k.val => if i = z then A.det⁻¹ else 1) := by
        funext i
        simp [z, Fin.ext_iff]
      rw [heq]
      simp [Finset.prod_ite_eq']
    rw [hprod]

lemma prod_leadingMinor_liftSL {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (e : Fin n → ℕ) :
    A.det ^ (∑ k : Fin n, if k.val = 0 then 0 else e k) *
      (∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) =
      ∏ k : Fin n, (leadingMinor k A) ^ (e k) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [leadingMinor_liftSL hn A hA k]
  split_ifs with hk
  · rw [leadingMinor_zero_val k hk A]
    simp
  · rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hA, one_pow, one_mul]

def row0Deg {n : ℕ} (hn : 2 ≤ n) (m : (Fin n × Fin n) →₀ ℕ) : ℕ :=
  ∑ j : Fin n, m (idx0 hn, j)

lemma row0Deg_le_totalDegree {n : ℕ} (hn : 2 ≤ n) (H : MatPoly n)
    {m : (Fin n × Fin n) →₀ ℕ} (hm : m ∈ H.support) :
    row0Deg hn m ≤ H.totalDegree := by
  calc
    row0Deg hn m = ∑ j : Fin n, m (idx0 hn, j) := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, m (i, j) :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin n, m (i, j))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ (idx0 hn))
    _ = ∑ p : Fin n × Fin n, m p := (Fintype.sum_prod_type _).symm
    _ = m.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype]
      intro
      rfl
    _ ≤ H.totalDegree := Finset.le_sup (f := fun s => s.sum (fun _ e => e)) hm

noncomputable def homogRow0 {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (H : MatPoly n) : MatPoly n :=
  ∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m) * (detPoly n) ^ (d - row0Deg hn m)

lemma eval_homogRow0 {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (H : MatPoly n)
    (hd : H.totalDegree ≤ d) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    MvPolynomial.eval (matToVec A) (homogRow0 hn d H) =
      A.det ^ d * MvPolynomial.eval (matToVec (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) H := by
  conv_rhs => rw [H.as_sum]
  rw [homogRow0, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_pow, eval_detPoly, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod :
      (∏ p : Fin n × Fin n,
        (matToVec (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ) p) ^ (m p)) =
      (A.det⁻¹) ^ (row0Deg hn m) * (∏ p : Fin n × Fin n, (matToVec A p) ^ (m p)) := by
    have hterm :
        (fun p : Fin n × Fin n =>
          (matToVec (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ) p) ^ (m p)) =
        (fun p : Fin n × Fin n =>
          (if p.1 = idx0 hn then A.det⁻¹ else 1) ^ (m p) * (matToVec A p) ^ (m p)) := by
      funext p
      simp [matToVec, liftSL_apply, mul_pow]
    rw [hterm, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    have hrow :
        (∏ i : Fin n, ∏ j : Fin n, (if i = idx0 hn then A.det⁻¹ else 1) ^ (m (i, j))) =
        ∏ i : Fin n, if i = idx0 hn then ∏ j : Fin n, (A.det⁻¹) ^ (m (i, j)) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · simp
    rw [hrow]
    simp [Finset.prod_ite_eq', row0Deg, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hle : row0Deg hn m ≤ d := le_trans (row0Deg_le_totalDegree hn H hm) hd
  have hpow : A.det ^ d * (A.det⁻¹) ^ (row0Deg hn m) = A.det ^ (d - row0Deg hn m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hA, one_pow, mul_one]
  calc
    H.coeff m * (∏ x : Fin n × Fin n, matToVec A x ^ m x) * A.det ^ (d - row0Deg hn m)
        = (A.det ^ d * (A.det⁻¹) ^ (row0Deg hn m)) *
            (H.coeff m * ∏ x : Fin n × Fin n, matToVec A x ^ m x) := by
          rw [hpow]; ring
    _ = A.det ^ d * (H.coeff m * ((A.det⁻¹) ^ (row0Deg hn m) *
            ∏ x : Fin n × Fin n, matToVec A x ^ m x)) := by ring

noncomputable def substRight {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) :
    MatPoly n →ₐ[ℝ] MatPoly n :=
  MvPolynomial.aeval (fun p : Fin n × Fin n =>
    (Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ)) p.1 p.2)

lemma eval_substRight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : SpecialLinearGroup (Fin n) ℝ) (H : MatPoly n) :
    MvPolynomial.eval (matToVec A) (substRight h H) =
      MvPolynomial.eval (matToVec (A * (h : Matrix (Fin n) (Fin n) ℝ))) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp [substRight]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [substRight, Xmat, mapC, Matrix.mul_apply, matToVec]

lemma map_Xmat_substRight {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) :
    (Xmat n).map (substRight h) =
      Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.ext
  intro i j
  simp [Xmat, substRight]

lemma substRight_detPoly {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) :
    substRight h (detPoly n) = detPoly n := by
  unfold detPoly
  have h1 : substRight h (Xmat n).det = ((Xmat n).map (substRight h)).det := by
    exact RingHom.map_det (substRight h : MatPoly n →+* MatPoly n) (Xmat n)
  rw [h1, map_Xmat_substRight, Matrix.det_mul]
  have hdet : (mapC (h : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by
    have hmap :=
      RingHom.map_det (MvPolynomial.C (σ := Fin n × Fin n) (R := ℝ))
        (h : Matrix (Fin n) (Fin n) ℝ)
    change MvPolynomial.C (h : Matrix (Fin n) (Fin n) ℝ).det =
      (mapC (h : Matrix (Fin n) (Fin n) ℝ)).det at hmap
    rw [← hmap, h.prop, map_one]
  rw [hdet, mul_one]

lemma substRight_minorPoly {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) (k : Fin n) :
    substRight h (minorPoly k) =
      leadingMinor k (Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ)) := by
  unfold minorPoly leadingMinor
  have h1 : substRight h ((Xmat n).submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det =
      (((Xmat n).submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).map (substRight h)).det :=
    RingHom.map_det (substRight h : MatPoly n →+* MatPoly n) _
  rw [h1]
  congr 1
  apply Matrix.ext
  intro i j
  simp [Xmat, substRight]

noncomputable def varEquiv {n : ℕ} (v : Fin n × Fin n) :
    MatPoly n ≃ₐ[ℝ] Polynomial (MvPolynomial {w : Fin n × Fin n // w ≠ v} ℝ) :=
  (MvPolynomial.renameEquiv ℝ (Equiv.optionSubtypeNe v).symm).trans
    (MvPolynomial.optionEquivLeft ℝ {w : Fin n × Fin n // w ≠ v})

lemma varEquiv_X_ne {n : ℕ} (v w : Fin n × Fin n) (hw : w ≠ v) :
    varEquiv v (MvPolynomial.X w) = Polynomial.C (MvPolynomial.X ⟨w, hw⟩) := by
  have hsymm : (Equiv.optionSubtypeNe v).symm w = some ⟨w, hw⟩ := by
    apply (Equiv.optionSubtypeNe v).injective
    simp [Equiv.optionSubtypeNe]
  simp [varEquiv, hsymm, MvPolynomial.optionEquivLeft_X_some]

lemma varEquiv_C {n : ℕ} (v : Fin n × Fin n) (c : ℝ) :
    varEquiv v (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [varEquiv]

lemma varEquiv_rename_val {n : ℕ} (v : Fin n × Fin n)
    (q : MvPolynomial {w : Fin n × Fin n // w ≠ v} ℝ) :
    varEquiv v (MvPolynomial.rename Subtype.val q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [varEquiv_C]
  | add p₁ p₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | mul_X p a hp =>
    simp [map_mul, hp, varEquiv_X_ne v a.val a.prop]

lemma exists_varEquiv_natDegree_pos_of_not_isUnit {n : ℕ} (p : MatPoly n)
    (hp0 : p ≠ 0) (hpu : ¬ IsUnit p) :
    ∃ v : Fin n × Fin n, 0 < (varEquiv v p).natDegree := by
  have hvars : p.vars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpC : p = MvPolynomial.C (p.coeff 0) := by
      conv_lhs => rw [p.as_sum]
      have hsupp : p.support ⊆ {0} := by
        intro m hm
        rw [Finset.mem_singleton]
        ext v
        by_contra hmv
        have hv : v ∈ p.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩
        rw [hemp] at hv
        exact Finset.notMem_empty v hv
      have hzero : ∀ m ∈ p.support, m ≠ 0 → MvPolynomial.monomial m (p.coeff m) = 0 := by
        intro m hm hne
        exact False.elim (hne (Finset.mem_singleton.mp (hsupp hm)))
      by_cases h0 : (0 : (Fin n × Fin n) →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0 (fun m hm hne => hzero m hm hne) (fun h => False.elim (h h0))]
        rw [MvPolynomial.C_apply]
      · have hs : p.support = ∅ := by
          ext m
          simp only [Finset.notMem_empty, iff_false]
          intro hm
          have hm0 : m = 0 := Finset.mem_singleton.mp (hsupp hm)
          rw [hm0] at hm
          exact h0 hm
        rw [hs, Finset.sum_empty]
        have hc0 : p.coeff 0 = 0 := by
          by_contra hne
          exact h0 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hc0, map_zero]
    have hc : p.coeff 0 ≠ 0 := by
      intro hc0
      apply hp0
      rw [hpC, hc0, map_zero]
    exact hpu (hpC ▸ (IsUnit.mk0 (p.coeff 0) hc).map MvPolynomial.C)
  obtain ⟨v, hv⟩ := hvars
  refine ⟨v, ?_⟩
  by_contra hdeg
  have hdeg0 : (varEquiv v p).natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
  let q : MvPolynomial {w : Fin n × Fin n // w ≠ v} ℝ := (varEquiv v p).coeff 0
  have heq : varEquiv v p = varEquiv v (MvPolynomial.rename Subtype.val q) := by
    rw [varEquiv_rename_val]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hp_eq : p = MvPolynomial.rename Subtype.val q := (varEquiv v).injective heq
  rw [hp_eq] at hv
  have hsub := MvPolynomial.vars_rename Subtype.val q hv
  rcases Finset.mem_image.mp hsub with ⟨a, _, ha⟩
  exact a.prop ha

noncomputable def colZeroSL {n : ℕ} (hn : 2 ≤ n) (j₀ : Fin n) :
    SpecialLinearGroup (Fin n) ℝ :=
  if hj : j₀ = ⟨n - 1, by omega⟩ then
    (1 : SpecialLinearGroup (Fin n) ℝ)
  else
    (⟨((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.swap j₀ ⟨n - 1, by omega⟩) id) *
        Matrix.diagonal (fun j : Fin n => if j = ⟨n - 1, by omega⟩ then (-1 : ℝ) else 1), by
      rw [Matrix.det_mul, Matrix.det_permute, Matrix.det_one, Matrix.det_diagonal]
      simp [Equiv.Perm.sign_swap hj, Finset.prod_ite_eq']⟩ : SpecialLinearGroup (Fin n) ℝ)

lemma colZeroSL_apply {n : ℕ} (hn : 2 ≤ n) (j₀ c : Fin n) (hc : c.val < n - 1) :
    ((colZeroSL hn j₀ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j₀ c = 0 := by
  have hclast : c ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  by_cases hj : j₀ = ⟨n - 1, by omega⟩
  · have hcol : colZeroSL hn j₀ = 1 := dif_pos hj
    rw [hcol]
    have hjc : j₀ ≠ c := by
      rw [hj]
      exact hclast.symm
    change (1 : Matrix (Fin n) (Fin n) ℝ) j₀ c = 0
    simp [hjc]
  · have hcol : (colZeroSL hn j₀ : Matrix (Fin n) (Fin n) ℝ) =
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.swap j₀ ⟨n - 1, by omega⟩) id) *
          Matrix.diagonal (fun j : Fin n => if j = ⟨n - 1, by omega⟩ then (-1 : ℝ) else 1) :=
      congrArg (fun g : SpecialLinearGroup (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ))
        (dif_neg (c := j₀ = ⟨n - 1, by omega⟩) hj)
    rw [hcol]
    simp [Matrix.mul_diagonal, Matrix.submatrix_apply, hclast.symm]

lemma varEquiv_substRight_minorPoly_natDegree_zero {n : ℕ} (hn : 2 ≤ n)
    (i₀ j₀ k : Fin n) :
    (varEquiv (i₀, j₀) (substRight (colZeroSL hn j₀) (minorPoly k))).natDegree = 0 := by
  let v : Fin n × Fin n := (i₀, j₀)
  let h : SpecialLinearGroup (Fin n) ℝ := colZeroSL hn j₀
  rw [substRight_minorPoly]
  unfold leadingMinor
  have hmap :
      varEquiv v (((Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det) =
      ((((Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).map (varEquiv v)).det) :=
    RingHom.map_det (varEquiv v).toRingHom _
  rw [hmap]
  let B : Matrix (Fin k.val) (Fin k.val) (MvPolynomial {w : Fin n × Fin n // w ≠ v} ℝ) :=
    Matrix.of fun r c =>
      ∑ l : Fin n,
        if hl : l = j₀ then 0
        else
          MvPolynomial.X ⟨(Fin.castLE k.isLt.le r, l), by
            intro heq
            exact hl (congrArg Prod.snd heq)⟩ *
          MvPolynomial.C ((h : Matrix (Fin n) (Fin n) ℝ) l (Fin.castLE k.isLt.le c))
  have hmat :
      (((Xmat n * mapC (h : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).map (varEquiv v)) =
      B.map Polynomial.C := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
      Xmat, mapC, B, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · subst hl
      have hc : (Fin.castLE k.isLt.le c).val < n - 1 := by
        have hk : k.val < n := k.isLt
        have hc' : c.val < k.val := c.isLt
        dsimp [Fin.castLE]
        omega
      have hzero : (h : Matrix (Fin n) (Fin n) ℝ) l (Fin.castLE k.isLt.le c) = 0 :=
        colZeroSL_apply hn l (Fin.castLE k.isLt.le c) hc
      simp [hzero]
    · have hne : (Fin.castLE k.isLt.le r, l) ≠ v := by
        intro heq
        exact hl (congrArg Prod.snd heq)
      rw [varEquiv_X_ne v _ hne, varEquiv_C, map_mul]
  have hdetC : (B.map Polynomial.C).det = Polynomial.C B.det :=
    (RingHom.map_det Polynomial.C B).symm
  rw [hmat, hdetC, Polynomial.natDegree_C]

lemma multiset_prod_dvd_pow {R : Type*} [CommRing R] (s : Multiset R) (a : R)
    (hs : ∀ p ∈ s, p ∣ a) : s.prod ∣ a ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (hs p (Multiset.mem_cons_self p s))
      (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)))

end MO350917.Denom

theorem clear_leading_minor_denoms {n m : ℕ} (hn : 2 ≤ n)
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (e : Fin n → ℕ)
    (P : Fin m → Fin m → MvPolynomial (Fin n × Fin n) ℝ)
    (hP : ∀ (g : SpecialLinearGroup (Fin n) ℝ),
      (∀ k : Fin n, leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0) →
      ∀ r s : Fin m,
        (∏ k : Fin n, (leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) *
          ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
        MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
          (P r s)) :
    ∀ r s : Fin m, ∃ Q : MvPolynomial (Fin n × Fin n) ℝ,
      ∀ (g : SpecialLinearGroup (Fin n) ℝ),
        (∀ k : Fin n, leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0) →
        ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
          MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) Q := by
  open MO350917.Denom in
  let d : ℕ := Finset.univ.sup (fun p : Fin m × Fin m => (P p.1 p.2).totalDegree)
  let eSum : ℕ := ∑ k : Fin n, if k.val = 0 then 0 else e k
  let M : ℕ := d + 1
  let e' : Fin n → ℕ := fun k => e k + 1
  let D : MatPoly n := (detPoly n) ^ M * ∏ k : Fin n, (minorPoly k) ^ (e' k)
  let P' : Fin m → Fin m → MatPoly n := fun r s =>
    (detPoly n) ^ (eSum + 1) * (∏ k : Fin n, minorPoly k) * homogRow0 hn d (P r s)
  have hD_eval : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      MvPolynomial.eval (matToVec A) D =
        A.det ^ M * ∏ k : Fin n, (leadingMinor k A) ^ (e' k) := by
    intro A
    simp [D, eval_detPoly, eval_minorPoly]
  have hD_one : MvPolynomial.eval (matToVec (1 : Matrix (Fin n) (Fin n) ℝ)) D = 1 := by
    rw [hD_eval]
    simp [leadingMinor_one]
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hD_one
    exact zero_ne_one hD_one
  have hD_det_ne : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      MvPolynomial.eval (matToVec A) D ≠ 0 → A.det ≠ 0 := by
    intro A hAD hdet
    apply hAD
    rw [hD_eval, hdet, zero_pow (Nat.succ_ne_zero d), zero_mul]
  have hD_minor_ne : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      MvPolynomial.eval (matToVec A) D ≠ 0 → ∀ k : Fin n, leadingMinor k A ≠ 0 := by
    intro A hAD k hk
    apply hAD
    rw [hD_eval]
    have hprod0 : (∏ j : Fin n, (leadingMinor j A) ^ (e' j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hk, zero_pow (Nat.succ_ne_zero (e k))]
    rw [hprod0, mul_zero]
  have hP'_eq : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hAD : MvPolynomial.eval (matToVec A) D ≠ 0)
      (r s : Fin m),
      MvPolynomial.eval (matToVec A) D *
        ((ρ (liftSL hn A (hD_det_ne A hAD)) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
      MvPolynomial.eval (matToVec A) (P' r s) := by
    intro A hAD r s
    have hA : A.det ≠ 0 := hD_det_ne A hAD
    have hmin_lift : ∀ k : Fin n,
        leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
      intro k
      rw [leadingMinor_liftSL hn A hA k]
      split_ifs
      · exact one_ne_zero
      · exact mul_ne_zero (inv_ne_zero hA) (hD_minor_ne A hAD k)
    have hbase :
        (∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ (e k)) *
          ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
        MvPolynomial.eval (matToVec (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) (P r s) :=
      hP (liftSL hn A hA) hmin_lift r s
    have hdeg : (P r s).totalDegree ≤ d :=
      Finset.le_sup (f := fun p : Fin m × Fin m => (P p.1 p.2).totalDegree)
        (Finset.mem_univ (r, s))
    have hhom := eval_homogRow0 hn d (P r s) hdeg A hA
    have hprod_lift := prod_leadingMinor_liftSL hn A hA e
    have hprod_succ :
        (∏ k : Fin n, (leadingMinor k A) ^ (e' k)) =
        (∏ k : Fin n, leadingMinor k A) * (∏ k : Fin n, (leadingMinor k A) ^ (e k)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [e', pow_succ']
    have hP'_eval :
        MvPolynomial.eval (matToVec A) (P' r s) =
          A.det ^ (eSum + 1) * (∏ k : Fin n, leadingMinor k A) *
            (A.det ^ d *
              MvPolynomial.eval (matToVec (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) (P r s)) := by
      simp [P', eval_detPoly, eval_minorPoly, hhom]
    rw [hD_eval, hP'_eval, ← hbase, hprod_succ, ← hprod_lift]
    change A.det ^ (d + 1) *
        ((∏ k : Fin n, leadingMinor k A) *
          (A.det ^ eSum *
            ∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k)) *
        ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
      A.det ^ (eSum + 1) * (∏ k : Fin n, leadingMinor k A) *
        (A.det ^ d *
          ((∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k) *
            ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s))
    have hpow_eq : A.det ^ (d + 1) * A.det ^ eSum = A.det ^ (eSum + 1) * A.det ^ d := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      A.det ^ (d + 1) *
          ((∏ k : Fin n, leadingMinor k A) *
            (A.det ^ eSum *
              ∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k)) *
          ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s
          = (A.det ^ (d + 1) * A.det ^ eSum) *
            ((∏ k : Fin n, leadingMinor k A) *
              ((∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k) *
                ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s)) := by ring
      _ = (A.det ^ (eSum + 1) * A.det ^ d) *
            ((∏ k : Fin n, leadingMinor k A) *
              ((∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k) *
                ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s)) := by
            rw [hpow_eq]
      _ = A.det ^ (eSum + 1) * (∏ k : Fin n, leadingMinor k A) *
            (A.det ^ d *
              ((∏ k : Fin n, (leadingMinor k (liftSL hn A hA : Matrix (Fin n) (Fin n) ℝ)) ^ e k) *
                ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s)) := by ring
  intro r s
  let _ : GCDMonoid (MatPoly n) :=
    UniqueFactorizationMonoid.toGCDMonoid (MatPoly n)
  let g_gcd : MatPoly n := gcd D (P' r s)
  obtain ⟨Q₀, hDQ₀⟩ : g_gcd ∣ D := gcd_dvd_left D (P' r s)
  obtain ⟨N₀, hPN₀⟩ : g_gcd ∣ P' r s := gcd_dvd_right D (P' r s)
  have hg_ne : g_gcd ≠ 0 := by
    intro h0
    apply hD_ne
    rw [hDQ₀, h0, zero_mul]
  have hQ0_ne : Q₀ ≠ 0 := by
    intro h0
    apply hD_ne
    rw [hDQ₀, h0, mul_zero]
  have hcoprime : ∀ p : MatPoly n, Irreducible p → p ∣ Q₀ → ¬ (p ∣ N₀) := by
    intro p hp hpQ hpN
    obtain ⟨q', hq'⟩ := hpQ
    obtain ⟨n', hn'⟩ := hpN
    have hd1 : g_gcd * p ∣ D := ⟨q', by rw [hDQ₀, hq']; ring⟩
    have hd2 : g_gcd * p ∣ P' r s := ⟨n', by rw [hPN₀, hn']; ring⟩
    have hdg : g_gcd * p ∣ g_gcd := dvd_gcd hd1 hd2
    obtain ⟨u, hu⟩ := hdg
    have hpu : p * u = 1 := by
      apply mul_left_cancel₀ hg_ne
      calc
        g_gcd * (p * u) = (g_gcd * p) * u := by ring
        _ = g_gcd := hu.symm
        _ = g_gcd * 1 := by ring
    exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, hpu⟩)
  have hQ0_eval_eq : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hAD : MvPolynomial.eval (matToVec A) D ≠ 0),
      MvPolynomial.eval (matToVec A) Q₀ *
        ((ρ (liftSL hn A (hD_det_ne A hAD)) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
      MvPolynomial.eval (matToVec A) N₀ := by
    intro A hAD
    have h1 := hP'_eq A hAD r s
    rw [hDQ₀, hPN₀, map_mul, map_mul] at h1
    have hge : MvPolynomial.eval (matToVec A) g_gcd ≠ 0 := by
      intro h0
      apply hAD
      rw [hDQ₀, map_mul, h0, zero_mul]
    apply mul_left_cancel₀ hge
    calc
      MvPolynomial.eval (matToVec A) g_gcd *
          (MvPolynomial.eval (matToVec A) Q₀ *
            ((ρ (liftSL hn A (hD_det_ne A hAD)) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s)
          = MvPolynomial.eval (matToVec A) g_gcd * MvPolynomial.eval (matToVec A) Q₀ *
            ((ρ (liftSL hn A (hD_det_ne A hAD)) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s := by
            ring
      _ = MvPolynomial.eval (matToVec A) g_gcd * MvPolynomial.eval (matToVec A) N₀ := h1
  have hrel : ∀ h : SpecialLinearGroup (Fin n) ℝ,
      ∃ Ph : MatPoly n, Q₀ * Ph = N₀ * substRight h D := by
    intro h
    let Ph : MatPoly n :=
      ∑ t : Fin m,
        MvPolynomial.C (((ρ h⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) t s) *
          substRight h (P' r t)
    refine ⟨Ph, ?_⟩
    have hsubD_ne : substRight h D ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (matToVec ((h⁻¹ : SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ))) h0
      rw [map_zero, eval_substRight] at hev
      have hmul1 : ((h⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (h : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        exact congrArg Subtype.val (inv_mul_cancel h)
      rw [hmul1, hD_one] at hev
      exact one_ne_zero hev
    have hvanish : (N₀ * substRight h D - Q₀ * Ph) * (D * substRight h D) = 0 := by
      apply MvPolynomial.funext
      intro x
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => x (i, j))
      have hxA : x = matToVec A := by
        funext p
        cases p
        rfl
      rw [hxA, map_zero, map_mul]
      by_cases hDprod : MvPolynomial.eval (matToVec A) (D * substRight h D) = 0
      · rw [hDprod, mul_zero]
      · have hAD : MvPolynomial.eval (matToVec A) D ≠ 0 := by
          intro h0
          apply hDprod
          rw [map_mul, h0, zero_mul]
        have hAhD : MvPolynomial.eval (matToVec (A * (h : Matrix (Fin n) (Fin n) ℝ))) D ≠ 0 := by
          intro h0
          apply hDprod
          rw [map_mul, eval_substRight, h0, mul_zero]
        have hA := hD_det_ne A hAD
        have hAh := hD_det_ne (A * (h : Matrix (Fin n) (Fin n) ℝ)) hAhD
        have hlift_eq :
            liftSL hn A hA =
              liftSL hn (A * (h : Matrix (Fin n) (Fin n) ℝ)) hAh * h⁻¹ := by
          rw [liftSL_mul_SL hn A hA h hAh, mul_inv_cancel_right]
        have hrho_entry :
            ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
            ∑ t : Fin m,
              ((ρ (liftSL hn (A * (h : Matrix (Fin n) (Fin n) ℝ)) hAh) : GL (Fin m) ℝ) :
                Matrix (Fin m) (Fin m) ℝ) r t *
              ((ρ h⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) t s := by
          rw [hlift_eq, map_mul]
          rfl
        have hPh_eval :
            MvPolynomial.eval (matToVec A) (substRight h D) *
              ((ρ (liftSL hn A hA) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s =
            MvPolynomial.eval (matToVec A) Ph := by
          rw [hrho_entry, Finset.mul_sum]
          simp only [Ph, map_sum, map_mul, MvPolynomial.eval_C, eval_substRight]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht := hP'_eq (A * (h : Matrix (Fin n) (Fin n) ℝ)) hAhD r t
          rw [← ht]
          ring
        have hQ0A := hQ0_eval_eq A hAD
        have hdiff : MvPolynomial.eval (matToVec A) (N₀ * substRight h D - Q₀ * Ph) = 0 := by
          rw [map_sub, map_mul (MvPolynomial.eval (matToVec A)) N₀,
            map_mul (MvPolynomial.eval (matToVec A)) Q₀, ← hPh_eval, ← hQ0A]
          ring
        rw [hdiff, zero_mul]
    have hDprod_ne : D * substRight h D ≠ 0 := mul_ne_zero hD_ne hsubD_ne
    have hdiff0 : N₀ * substRight h D - Q₀ * Ph = 0 :=
      (mul_eq_zero.mp hvanish).resolve_right hDprod_ne
    exact (sub_eq_zero.mp hdiff0).symm
  have hfac_det : ∀ p : MatPoly n, Irreducible p → p ∣ Q₀ → p ∣ detPoly n := by
    intro p hp hpQ
    by_contra hndet
    have hp0 : p ≠ 0 := hp.ne_zero
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    obtain ⟨⟨i₀, j₀⟩, hdeg_pos⟩ :=
      exists_varEquiv_natDegree_pos_of_not_isUnit p hp0 hp.not_isUnit
    let h : SpecialLinearGroup (Fin n) ℝ := colZeroSL hn j₀
    obtain ⟨Ph, hPh⟩ := hrel h
    have hp_dvd_rhs : p ∣ N₀ * substRight h D := by
      rw [← hPh]
      exact dvd_mul_of_dvd_left hpQ Ph
    have hp_dvd_subD : p ∣ substRight h D :=
      (hp_prime.dvd_or_dvd hp_dvd_rhs).resolve_left (hcoprime p hp hpQ)
    have hsubD_eq :
        substRight h D =
          (detPoly n) ^ M * ∏ k : Fin n, (substRight h (minorPoly k)) ^ (e' k) := by
      simp [D, map_mul, map_pow, map_prod, substRight_detPoly]
    rw [hsubD_eq] at hp_dvd_subD
    have hp_ndetM : ¬ (p ∣ (detPoly n) ^ M) := fun hd => hndet (hp_prime.dvd_of_dvd_pow hd)
    have hp_dvd_prod : p ∣ ∏ k : Fin n, (substRight h (minorPoly k)) ^ (e' k) :=
      (hp_prime.dvd_or_dvd hp_dvd_subD).resolve_left hp_ndetM
    obtain ⟨k, _, hp_dvd_pow⟩ := (hp_prime.dvd_finsetProd_iff _).mp hp_dvd_prod
    have hp_dvd_minor : p ∣ substRight h (minorPoly k) :=
      hp_prime.dvd_of_dvd_pow hp_dvd_pow
    have hminor_ne : substRight h (minorPoly k) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (matToVec ((h⁻¹ : SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ))) h0
      rw [map_zero, eval_substRight] at hev
      have hmul1 : ((h⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (h : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        exact congrArg Subtype.val (inv_mul_cancel h)
      rw [hmul1, eval_minorPoly, leadingMinor_one] at hev
      exact one_ne_zero hev
    obtain ⟨q, hq⟩ := hp_dvd_minor
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hminor_ne
      rw [hq, h0, mul_zero]
    have hvp_ne : varEquiv (i₀, j₀) p ≠ 0 := by
      intro h0
      exact hp0 ((varEquiv (i₀, j₀)).injective (by rw [h0, map_zero]))
    have hvq_ne : varEquiv (i₀, j₀) q ≠ 0 := by
      intro h0
      exact hq_ne ((varEquiv (i₀, j₀)).injective (by rw [h0, map_zero]))
    have hdeg_le :
        (varEquiv (i₀, j₀) p).natDegree ≤
          (varEquiv (i₀, j₀) (substRight h (minorPoly k))).natDegree := by
      rw [hq, map_mul, Polynomial.natDegree_mul hvp_ne hvq_ne]
      exact Nat.le_add_right _ _
    have hdeg0 : (varEquiv (i₀, j₀) (substRight h (minorPoly k))).natDegree = 0 :=
      varEquiv_substRight_minorPoly_natDegree_zero hn i₀ j₀ k
    omega
  let F : Multiset (MatPoly n) := UniqueFactorizationMonoid.factors Q₀
  have hassoc : Associated F.prod Q₀ := UniqueFactorizationMonoid.factors_prod hQ0_ne
  have hF_dvd : F.prod ∣ (detPoly n) ^ F.card := by
    refine multiset_prod_dvd_pow F (detPoly n) fun p hp => ?_
    exact hfac_det p (UniqueFactorizationMonoid.irreducible_of_factor p hp)
      (dvd_trans (Multiset.dvd_prod hp) hassoc.dvd)
  have hQ0_dvd : Q₀ ∣ (detPoly n) ^ F.card := dvd_trans hassoc.symm.dvd hF_dvd
  obtain ⟨K, hK⟩ := hQ0_dvd
  refine ⟨N₀ * K, fun g hg => ?_⟩
  have hgD : MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) D ≠ 0 := by
    rw [hD_eval, g.prop, one_pow, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero (e' k) (hg k)
  have hQ0g := hQ0_eval_eq (g : Matrix (Fin n) (Fin n) ℝ) hgD
  rw [liftSL_of_SL hn g (hD_det_ne (g : Matrix (Fin n) (Fin n) ℝ) hgD)] at hQ0g
  have hQ0K :
      MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) (Q₀ * K) = 1 := by
    rw [← hK, map_pow, eval_detPoly, g.prop, one_pow]
  calc
    ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s
        = 1 * ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s := by rw [one_mul]
    _ = MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) (Q₀ * K) *
          ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s := by rw [hQ0K]
    _ = MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) K *
          (MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) Q₀ *
            ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r s) := by
          rw [map_mul]; ring
    _ = MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) K *
          MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) N₀ := by rw [hQ0g]
    _ = MvPolynomial.eval (matToVec (g : Matrix (Fin n) (Fin n) ℝ)) (N₀ * K) := by
          rw [map_mul]; ring

namespace MO350917.Density

private noncomputable def weylList {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    List (TransvectionStruct (Fin n) ℝ) :=
  [⟨i, j, hij, c⟩, ⟨j, i, hij.symm, -c⁻¹⟩, ⟨i, j, hij, c⟩]

private lemma weylList_prod_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0)
    (r s : Fin n) :
    ((weylList i j hij c).map TransvectionStruct.toMatrix).prod r s =
      if r = i then (if s = j then c else 0)
      else if r = j then (if s = i then -c⁻¹ else 0)
      else if r = s then 1 else 0 := by
  simp only [weylList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    TransvectionStruct.toMatrix_mk, Matrix.mul_one]
  by_cases hri : r = i
  · subst hri
    rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hij,
      Matrix.transvection_mul_apply_same]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      ↓reduceIte]
    by_cases hsi : r = s
    · subst hsi
      simp [hij, hij.symm, hc]
    · by_cases hsj : j = s
      · subst hsj
        simp [hij, hc]
      · simp [hsi, hsj, Ne.symm hsj, hij]
  · by_cases hrj : r = j
    · subst hrj
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij.symm, Matrix.transvection_mul_apply_same]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        hij.symm, ↓reduceIte]
      by_cases hsi : i = s
      · subst hsi
        simp [hij, hij.symm]
      · by_cases hsj : r = s
        · subst hsj
          simp [hij, hij.symm, hc]
        · simp [hsi, hsj, Ne.symm hsi, hij]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hri,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hrj]
      simp [Matrix.transvection, Matrix.one_apply, hri, Ne.symm hri, hrj]

private lemma exists_list_diagPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    ∃ L : List (TransvectionStruct (Fin n) ℝ),
      diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
        (L.map TransvectionStruct.toMatrix).prod := by
  refine ⟨weylList i j hij a ++ weylList i j hij (-1), ?_⟩
  rw [List.map_append, List.prod_append]
  ext r s
  rw [Matrix.mul_apply]
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  simp_rw [weylList_prod_apply i j hij a ha, weylList_prod_apply i j hij (-1) h1]
  by_cases hri : r = i
  · subst hri
    rw [Fintype.sum_eq_single j]
    · simp only [diagonal_apply, ↓reduceIte, hij.symm, inv_neg, inv_one, neg_neg]
      by_cases hrs : r = s
      · subst hrs
        simp
      · simp [hrs, Ne.symm hrs]
    · intro k hk
      simp [hk]
  · by_cases hrj : r = j
    · subst hrj
      rw [Fintype.sum_eq_single i]
      · simp only [diagonal_apply, ↓reduceIte, hij.symm]
        by_cases hrs : r = s
        · subst hrs
          simp
        · simp [hrs, Ne.symm hrs]
      · intro k hk
        simp [hij.symm, hk]
    · rw [Fintype.sum_eq_single r]
      · simp only [diagonal_apply, hri, hrj, ↓reduceIte, one_mul]
      · intro k hk
        simp [hri, hrj, Ne.symm hk]

private lemma exists_list_diagonal_aux {n : ℕ} :
    ∀ (m : ℕ), m ≤ n →
      ∀ (D : Fin n → ℝ),
        (∀ i : Fin n, m ≤ i.val → D i = 1) →
        det (diagonal D) = 1 →
        ∃ L : List (TransvectionStruct (Fin n) ℝ),
          diagonal D = (L.map TransvectionStruct.toMatrix).prod := by
  intro m
  induction m with
  | zero =>
    intro _ D hD _
    refine ⟨[], ?_⟩
    ext i j
    simp only [List.map_nil, List.prod_nil, diagonal_apply, one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hD i (Nat.zero_le _)]
    · simp [hij]
  | succ m ih =>
    intro hmn D hD hdet
    cases m with
    | zero =>
      refine ⟨[], ?_⟩
      have hDall : ∀ i : Fin n, D i = 1 := by
        intro i
        by_cases hi : i.val = 0
        · rw [det_diagonal] at hdet
          rw [Fintype.prod_eq_single i] at hdet
          · exact hdet
          · intro j hji
            apply hD j
            have : j.val ≠ 0 := by
              intro hj0
              exact hji (Fin.ext (hj0.trans hi.symm))
            omega
        · exact hD i (by omega)
      ext i j
      simp only [List.map_nil, List.prod_nil, diagonal_apply, one_apply]
      by_cases hij : i = j
      · subst hij
        simp [hDall i]
      · simp [hij]
    | succ k =>
      let i₁ : Fin n := ⟨k, by omega⟩
      let i₂ : Fin n := ⟨k + 1, by omega⟩
      have hi12 : i₂ ≠ i₁ := by
        intro h
        have := congrArg Fin.val h
        simp [i₁, i₂] at this
      have hDi2 : D i₂ ≠ 0 := by
        intro h0
        rw [det_diagonal] at hdet
        have : ∏ i : Fin n, D i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₂) h0
        linarith
      rcases exists_list_diagPair i₂ i₁ hi12 (D i₂) hDi2 with ⟨Lpair, hLpair⟩
      let D' : Fin n → ℝ := fun idx =>
        if idx = i₁ then D i₁ * D i₂ else if idx = i₂ then 1 else D idx
      have hmul : diagonal D = diagonal D' * (Lpair.map TransvectionStruct.toMatrix).prod := by
        rw [← hLpair, Matrix.diagonal_mul_diagonal]
        congr 1
        funext idx
        by_cases h1 : idx = i₁
        · subst h1
          simp [D', hi12.symm, hDi2]
        · by_cases h2 : idx = i₂
          · subst h2
            simp [D', h1]
          · simp [D', h1, h2]
      have hD' : ∀ i : Fin n, k + 1 ≤ i.val → D' i = 1 := by
        intro i hi
        by_cases h2 : i = i₂
        · subst h2
          simp [D', hi12]
        · have h1 : i ≠ i₁ := by
            intro h
            have := congrArg Fin.val h
            simp [i₁] at this
            omega
          have hi2 : k + 2 ≤ i.val := by
            have : i.val ≠ k + 1 := by
              intro h
              exact h2 (Fin.ext h)
            omega
          simp [D', h1, h2, hD i hi2]
      have hdet' : det (diagonal D') = 1 := by
        have := congrArg Matrix.det hmul
        rw [hdet, det_mul, TransvectionStruct.det_toMatrix_prod, mul_one] at this
        exact this.symm
      rcases ih (by omega) D' hD' hdet' with ⟨L', hL'⟩
      refine ⟨L' ++ Lpair, ?_⟩
      rw [List.map_append, List.prod_append, ← hL', ← hmul]

private lemma exists_list_transvection_of_det_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.det = 1) :
    ∃ L : List (TransvectionStruct (Fin n) ℝ), M = (L.map TransvectionStruct.toMatrix).prod := by
  refine Matrix.diagonal_transvection_induction
    (fun N => ∃ L : List (TransvectionStruct (Fin n) ℝ),
      N = (L.map TransvectionStruct.toMatrix).prod) M ?_ ?_ ?_
  · intro D hD
    rw [hM] at hD
    exact exists_list_diagonal_aux n le_rfl D (fun i hi => by omega) hD
  · intro t
    exact ⟨[t], by simp⟩
  · rintro A B ⟨LA, rfl⟩ ⟨LB, rfl⟩
    exact ⟨LA ++ LB, by simp⟩

private lemma transvectionSL_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    transvectionSL i j hij 0 = 1 := by
  apply Subtype.ext
  simp [transvectionSL]

private noncomputable def curveSL {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) (t : ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  g * (L.map fun s => transvectionSL s.i s.j s.hij (t * s.c)).prod

private lemma curveSL_coe {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) (t : ℝ) :
    (curveSL g L t : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) *
        (L.map fun s => Matrix.transvection s.i s.j (t * s.c)).prod := by
  unfold curveSL
  let φ : SpecialLinearGroup (Fin n) ℝ →* Matrix (Fin n) (Fin n) ℝ :=
    SpecialLinearGroup.coeMonoidHom
  change φ (g * (L.map fun s => transvectionSL s.i s.j s.hij (t * s.c)).prod) = _
  rw [map_mul, map_list_prod, List.map_map]
  rfl

private lemma curveSL_zero {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) :
    curveSL g L 0 = g := by
  unfold curveSL
  have h1 : (L.map fun s => transvectionSL s.i s.j s.hij (0 * s.c)).prod = 1 := by
    induction L with
    | nil => simp
    | cons s L _ =>
      simp [zero_mul, transvectionSL_zero]
  rw [h1, mul_one]

private lemma curveSL_one {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ))
    (hL : ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (L.map TransvectionStruct.toMatrix).prod) :
    curveSL g L 1 = 1 := by
  apply Subtype.ext
  rw [curveSL_coe]
  have hmap : (L.map fun s => Matrix.transvection s.i s.j (1 * s.c)) =
      L.map TransvectionStruct.toMatrix := by
    congr 1
    funext s
    simp [TransvectionStruct.toMatrix]
  rw [hmap, ← hL]
  let φ : SpecialLinearGroup (Fin n) ℝ →* Matrix (Fin n) (Fin n) ℝ :=
    SpecialLinearGroup.coeMonoidHom
  change φ g * φ g⁻¹ = _
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

private lemma continuous_transvection_mul {n : ℕ} (i j : Fin n) (c : ℝ) :
    Continuous (fun t : ℝ => Matrix.transvection i j (t * c)) := by
  refine continuous_matrix fun r s => ?_
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  by_cases h : i = r ∧ j = s
  · simp only [h, and_self, ↓reduceIte]
    exact continuous_const.add (continuous_id.mul continuous_const)
  · simp only [h, ↓reduceIte, add_zero]
    exact continuous_const

private lemma continuous_transvectionSL_mul {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    Continuous (fun t : ℝ => transvectionSL i j hij (t * c)) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_transvection_mul i j c)

private lemma continuous_curveSL {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) :
    Continuous (curveSL g L) := by
  unfold curveSL
  apply Continuous.mul continuous_const
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact continuous_const
  | cons s L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_transvectionSL_mul s.i s.j s.hij s.c).mul ih

private noncomputable def curvePoly {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
  (g : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C *
    (L.map fun s => Matrix.transvection s.i s.j (Polynomial.C s.c * Polynomial.X)).prod

private lemma map_eval_curvePoly {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) (t : ℝ) :
    (curvePoly g L).map (Polynomial.evalRingHom t) =
      (curveSL g L t : Matrix (Fin n) (Fin n) ℝ) := by
  rw [curveSL_coe]
  unfold curvePoly
  change (Polynomial.evalRingHom t).mapMatrix
    ((g : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C *
      (L.map fun s => Matrix.transvection s.i s.j (Polynomial.C s.c * Polynomial.X)).prod) = _
  rw [map_mul]
  congr 1
  · ext r s
    simp
  · rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    ext r c
    simp only [RingHom.mapMatrix_apply, Function.comp_apply, Matrix.map_apply,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      map_add, Polynomial.coe_evalRingHom]
    split_ifs <;> simp <;> ring

private noncomputable def minorPoly {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) : Polynomial ℝ :=
  ∏ k : Fin n, leadingMinor k (curvePoly g L)

private lemma eval_minorPoly {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ)) (t : ℝ) :
    (minorPoly g L).eval t =
      ∏ k : Fin n, leadingMinor k (curveSL g L t : Matrix (Fin n) (Fin n) ℝ) := by
  unfold minorPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro k _
  unfold leadingMinor
  change (Polynomial.evalRingHom t)
    (((curvePoly g L).submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det) = _
  rw [RingHom.map_det]
  rw [← map_eval_curvePoly g L t]
  rfl

private lemma leadingMinor_one {n : ℕ} (k : Fin n) :
    leadingMinor k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  unfold leadingMinor
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
      (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le) = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]
  rw [hsub, Matrix.det_one]

private lemma minorPoly_ne_zero {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ)
    (L : List (TransvectionStruct (Fin n) ℝ))
    (hL : ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (L.map TransvectionStruct.toMatrix).prod) :
    minorPoly g L ≠ 0 := by
  intro h0
  have hev := eval_minorPoly g L 1
  rw [h0, Polynomial.eval_zero, curveSL_one g L hL] at hev
  have h1 : (∏ k : Fin n, leadingMinor k ((1 : SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    simp [leadingMinor_one]
  rw [h1] at hev
  exact zero_ne_one hev

private lemma eventually_eval_ne_zero {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∀ᶠ m : ℕ in Filter.atTop, q.eval (1 / ((m : ℝ) + 1)) ≠ 0 := by
  let u : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hu_inj : Function.Injective u := by
    intro a b hab
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := by
      have := congrArg (fun x => x⁻¹) hab
      simpa [u] using this
    exact_mod_cast add_right_cancel h1
  have hfin : {m : ℕ | q.eval (u m) = 0}.Finite := by
    have hsub : {m : ℕ | q.eval (u m) = 0} ⊆ u ⁻¹' (q.roots.toFinset : Set ℝ) := by
      intro m hm
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hq, Polynomial.IsRoot]
      exact hm
    exact ((q.roots.toFinset.finite_toSet).preimage hu_inj.injOn).subset hsub
  rcases hfin.bddAbove with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun m hm hzero => ?_⟩
  have hle : m ≤ N := hN hzero
  omega

end MO350917.Density

theorem eq_of_eq_on_bruhat {n : ℕ}
    (f₁ f₂ : SpecialLinearGroup (Fin n) ℝ → ℝ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h_eq : ∀ g : SpecialLinearGroup (Fin n) ℝ,
      (∀ k : Fin n, leadingMinor k (g : Matrix (Fin n) (Fin n) ℝ) ≠ 0) →
      f₁ g = f₂ g) :
    ∀ g : SpecialLinearGroup (Fin n) ℝ, f₁ g = f₂ g := by
  intro g
  rcases MO350917.Density.exists_list_transvection_of_det_eq_one
    ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) g⁻¹.prop with ⟨L, hL⟩
  let γ := MO350917.Density.curveSL g L
  have hγ_cont : Continuous γ := MO350917.Density.continuous_curveSL g L
  have hq_ne : MO350917.Density.minorPoly g L ≠ 0 :=
    MO350917.Density.minorPoly_ne_zero g L hL
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (MO350917.Density.minorPoly g L).eval (1 / ((m : ℝ) + 1)) ≠ 0 :=
    MO350917.Density.eventually_eval_ne_zero hq_ne
  have heq_ev : ∀ᶠ m : ℕ in Filter.atTop,
      f₁ (γ (1 / ((m : ℝ) + 1))) = f₂ (γ (1 / ((m : ℝ) + 1))) := by
    filter_upwards [hev] with m hm
    rw [MO350917.Density.eval_minorPoly] at hm
    apply h_eq
    intro k
    exact (Finset.prod_ne_zero_iff.mp hm) k (Finset.mem_univ k)
  have hu_tendsto : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 : Filter.Tendsto (fun m : ℕ => f₁ (γ (1 / ((m : ℝ) + 1))))
      Filter.atTop (nhds (f₁ (γ 0))) :=
    ((hf₁.comp hγ_cont).tendsto 0).comp hu_tendsto
  have ht2 : Filter.Tendsto (fun m : ℕ => f₂ (γ (1 / ((m : ℝ) + 1))))
      Filter.atTop (nhds (f₂ (γ 0))) :=
    ((hf₂.comp hγ_cont).tendsto 0).comp hu_tendsto
  have ht1' : Filter.Tendsto (fun m : ℕ => f₁ (γ (1 / ((m : ℝ) + 1))))
      Filter.atTop (nhds (f₂ (γ 0))) :=
    ht2.congr' (heq_ev.mono fun _ hm => hm.symm)
  have h0 : f₁ (γ 0) = f₂ (γ 0) := tendsto_nhds_unique ht1 ht1'
  simpa [γ, MO350917.Density.curveSL_zero] using h0

namespace MO350917.Assembly

lemma sl_eq_one_of_lt_two {n : ℕ} (hn : n < 2) (g : SpecialLinearGroup (Fin n) ℝ) : g = 1 := by
  ext i j
  match n with
  | 0 => exact Fin.elim0 i
  | 1 =>
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    have hdet : (g : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := g.prop
    rw [Matrix.det_fin_one] at hdet
    simp [hdet]
  | n + 2 => omega

lemma continuous_mvPolynomial_eval_sl {n : ℕ} (Q : MvPolynomial (Fin n × Fin n) ℝ) :
    Continuous (fun g : SpecialLinearGroup (Fin n) ℝ =>
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) Q) := by
  have hcoord : Continuous (fun g : SpecialLinearGroup (Fin n) ℝ =>
      fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) := by
    refine continuous_pi fun p => ?_
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val)
  exact (MvPolynomial.continuous_eval Q).comp hcoord

lemma continuous_rho_entry {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous (fun g : SpecialLinearGroup (Fin n) ℝ =>
      ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)))
    (i j : Fin m) :
    Continuous (fun g : SpecialLinearGroup (Fin n) ℝ =>
      ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hρ)

lemma main_of_lt_two {n m : ℕ} (hn : n < 2)
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ) (i j : Fin m) :
    ∃ P : MvPolynomial (Fin n × Fin n) ℝ,
      ∀ g : SpecialLinearGroup (Fin n) ℝ,
        ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j =
          MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) P := by
  refine ⟨MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) ℝ) i j), fun g => ?_⟩
  rw [sl_eq_one_of_lt_two hn g, map_one]
  simp

end MO350917.Assembly

theorem OMA.solution : type_of% @OMA.S_mo_350917.main := by
  intro n m ρ hρ i j
  by_cases hn : n < 2
  · exact MO350917.Assembly.main_of_lt_two hn ρ i j
  · have hn2 : 2 ≤ n := by omega
    have h_trans := fun a b hab => rho_transvection_poly ρ hρ a b hab
    obtain ⟨e, P, hP⟩ := bruhat_rational_rep ρ h_trans
    obtain ⟨Q, hQ⟩ := clear_leading_minor_denoms hn2 ρ e P hP i j
    refine ⟨Q, fun g => ?_⟩
    exact eq_of_eq_on_bruhat
      (fun x : SpecialLinearGroup (Fin n) ℝ =>
        ((ρ x : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j)
      (fun x : SpecialLinearGroup (Fin n) ℝ =>
        MvPolynomial.eval (fun p : Fin n × Fin n => (x : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) Q)
      (MO350917.Assembly.continuous_rho_entry ρ hρ i j)
      (MO350917.Assembly.continuous_mvPolynomial_eval_sl Q)
      hQ g
