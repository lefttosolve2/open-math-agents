import OMAStatements.S_mo_474279

namespace OMA.P_mo_474279

open OMA.S_mo_474279 MeasureTheory

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def pauliZ : E2 →L[ℂ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, -x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [add_comm, neg_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp }

private noncomputable def pauliX : E2 →L[ℂ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp }

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext x i; fin_cases i <;> simp [pauliZ]

private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext x i; fin_cases i <;> simp [pauliX]

private lemma pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext x i; fin_cases i <;> simp [pauliZ, pauliX]

private lemma pauli_lincomb_sa (a b : ℝ) :
    IsSelfAdjoint ((a : ℂ) • pauliZ + (b : ℂ) • pauliX) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, pauliZ, pauliX]
  simp
  ring

private lemma pauliX_norm_le : ‖pauliX‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hsq : ‖pauliX x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pauliX]
    simp [add_comm]
  nlinarith [norm_nonneg (pauliX x), norm_nonneg x]

private lemma H_sq (a b : ℝ) :
    ((a : ℂ) • pauliZ + (b : ℂ) • pauliX) ^ 2 = (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) • (1 : E2 →L[ℂ] E2) := by
  ext x i
  fin_cases i <;> (simp [sq, pauliZ, pauliX]; push_cast; ring)

private lemma pow_even_of_sq {A : E2 →L[ℂ] E2} {r : ℂ} (hA : A ^ 2 = r ^ 2 • (1 : E2 →L[ℂ] E2)) :
    ∀ k : ℕ, A ^ (2 * k) = r ^ (2 * k) • (1 : E2 →L[ℂ] E2)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_even_of_sq hA k, hA,
      smul_mul_smul_comm, one_mul, ← pow_add]

private lemma pow_odd_of_sq {A : E2 →L[ℂ] E2} {r : ℂ} (hA : A ^ 2 = r ^ 2 • (1 : E2 →L[ℂ] E2))
    (k : ℕ) : A ^ (2 * k + 1) = r ^ (2 * k) • A := by
  rw [pow_succ, pow_even_of_sq hA k, smul_mul_assoc, one_mul]

private lemma neg_tI_even (t : ℝ) (k : ℕ) :
    (-((t : ℂ) * Complex.I)) ^ (2 * k) = (-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) := by
  rw [pow_mul, neg_sq, mul_pow, Complex.I_sq, mul_neg_one, ← neg_one_mul, mul_pow, ← pow_mul]

private lemma U_closed_form {H : E2 →L[ℂ] E2} {r : ℝ} (hr : r ≠ 0)
    (hH : H ^ 2 = ((r : ℂ) ^ 2) • (1 : E2 →L[ℂ] E2)) (t : ℝ) :
    U H t = (Real.cos (t * r) : ℂ) • (1 : E2 →L[ℂ] E2) -
      (Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) • H := by
  unfold U
  let term : ℕ → (E2 →L[ℂ] E2) := fun n =>
    ((Nat.factorial n : ℂ)⁻¹ * (-((t : ℂ) * Complex.I)) ^ n) • H ^ n
  have hcos : HasSum (fun k : ℕ => term (2 * k))
      ((Real.cos (t * r) : ℂ) • (1 : E2 →L[ℂ] E2)) := by
    have h1 := (Complex.hasSum_cos ((t * r : ℝ) : ℂ)).smul_const (1 : E2 →L[ℂ] E2)
    rw [← Complex.ofReal_cos] at h1
    refine h1.congr_fun fun k => ?_
    dsimp only [term]
    rw [pow_even_of_sq hH k, smul_smul, neg_tI_even]
    congr 1
    push_cast
    rw [mul_pow, div_eq_mul_inv]
    ring
  have hsin : HasSum (fun k : ℕ => term (2 * k + 1))
      (-(Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) • H) := by
    have h1 := ((Complex.hasSum_sin ((t * r : ℝ) : ℂ)).mul_left (-Complex.I / (r : ℂ))).smul_const H
    have hval : (-Complex.I / (r : ℂ)) * Complex.sin ((t * r : ℝ) : ℂ) =
        -(Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin]
      push_cast
      ring
    rw [hval] at h1
    refine h1.congr_fun fun k => ?_
    dsimp only [term]
    rw [pow_odd_of_sq hH k, smul_smul, pow_succ, neg_tI_even]
    congr 1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hfac : (Nat.factorial (2 * k + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    rw [pow_succ, mul_pow]
    field_simp [hrC, hfac]
  change ∑' n : ℕ, term n = _
  rw [← tsum_even_add_odd hcos.summable hsin.summable, hcos.tsum_eq, hsin.tsum_eq]
  ext v i
  simp
  ring

private lemma integrand_eq (ω ε t s : ℝ) (hω : ω ≠ 0) :
    U ((ω : ℂ) • pauliZ) (t - s) * ((ε : ℂ) • pauliX) * U ((ω : ℂ) • pauliZ) s =
      (ε * Real.cos ((t - 2 * s) * ω)) • pauliX +
      (ε * Real.sin ((t - 2 * s) * ω)) • (Complex.I • (pauliX * pauliZ)) := by
  have hH0 : ((ω : ℂ) • pauliZ) ^ 2 = ((ω : ℂ) ^ 2) • (1 : E2 →L[ℂ] E2) := by
    rw [sq, smul_mul_smul_comm, pauliZ_sq, sq]
  rw [U_closed_form hω hH0 (t - s), U_closed_form hω hH0 s]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hsimp : ∀ u : ℝ,
      (Complex.I * ((Real.sin (u * ω) / ω : ℝ) : ℂ)) • ((ω : ℂ) • pauliZ) =
      (Complex.I * (Real.sin (u * ω) : ℂ)) • pauliZ := by
    intro u
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [hωC]
  rw [hsimp (t - s), hsimp s]
  have hZX : pauliZ * pauliX = -(pauliX * pauliZ) := pauliZ_mul_pauliX
  have hXZ : pauliX * pauliZ * pauliZ = pauliX := by rw [mul_assoc, pauliZ_sq, mul_one]
  set a := (t - s) * ω
  set b := s * ω
  have hab : a - b = (t - 2 * s) * ω := by dsimp [a, b]; ring
  rw [← hab, Real.cos_sub, Real.sin_sub]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    hZX, neg_mul, smul_neg, hXZ]
  ext x i
  fin_cases i <;> (simp [pauliX, pauliZ, Complex.real_smul]; ring_nf; rw [Complex.I_sq]; ring)

private lemma real_int_cos (ω t : ℝ) (hω : ω ≠ 0) :
    intervalIntegral (fun s : ℝ => Real.cos ((t - 2 * s) * ω)) 0 t volume =
      Real.sin (t * ω) / ω := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => -Real.sin ((t - 2 * u) * ω) / (2 * ω))
        (Real.cos ((t - 2 * s) * ω)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ => (t - 2 * u) * ω) (-2 * ω) s := by
      have h1 : HasDerivAt (fun u : ℝ => t - 2 * u) (0 - 2 * 1) s :=
        (hasDerivAt_const s t).sub ((hasDerivAt_id s).const_mul 2)
      have h2 : HasDerivAt (fun u : ℝ => (t - 2 * u) * ω) ((0 - 2 * 1) * ω) s := h1.mul_const ω
      have hval : (0 - 2 * 1) * ω = -2 * ω := by ring
      rwa [hval] at h2
    have hs := ((Real.hasDerivAt_sin ((t - 2 * s) * ω)).comp s hlin).neg.div_const (2 * ω)
    have hval : -(Real.cos ((t - 2 * s) * ω) * (-2 * ω)) / (2 * ω) = Real.cos ((t - 2 * s) * ω) := by
      field_simp [hω]
    rwa [hval] at hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have h1 : (t - 2 * t) * ω = -(t * ω) := by ring
  have h2 : (t - 2 * 0) * ω = t * ω := by ring
  rw [h1, h2, Real.sin_neg]
  field_simp [hω]
  ring

private lemma real_int_sin (ω t : ℝ) (hω : ω ≠ 0) :
    intervalIntegral (fun s : ℝ => Real.sin ((t - 2 * s) * ω)) 0 t volume = 0 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.cos ((t - 2 * u) * ω) / (2 * ω))
        (Real.sin ((t - 2 * s) * ω)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ => (t - 2 * u) * ω) (-2 * ω) s := by
      have h1 : HasDerivAt (fun u : ℝ => t - 2 * u) (0 - 2 * 1) s :=
        (hasDerivAt_const s t).sub ((hasDerivAt_id s).const_mul 2)
      have h2 : HasDerivAt (fun u : ℝ => (t - 2 * u) * ω) ((0 - 2 * 1) * ω) s := h1.mul_const ω
      have hval : (0 - 2 * 1) * ω = -2 * ω := by ring
      rwa [hval] at h2
    have hc := ((Real.hasDerivAt_cos ((t - 2 * s) * ω)).comp s hlin).div_const (2 * ω)
    have hval : -(Real.sin ((t - 2 * s) * ω)) * (-2 * ω) / (2 * ω) = Real.sin ((t - 2 * s) * ω) := by
      field_simp [hω]
    rwa [hval] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have h1 : (t - 2 * t) * ω = -(t * ω) := by ring
  have h2 : (t - 2 * 0) * ω = t * ω := by ring
  rw [h1, h2, Real.cos_neg, sub_self]

private lemma integral_eq (ω ε t : ℝ) (hω : ω ≠ 0) :
    intervalIntegral
      (fun s => U ((ω : ℂ) • pauliZ) (t - s) * ((ε : ℂ) • pauliX) * U ((ω : ℂ) • pauliZ) s)
      0 t volume =
      (ε * Real.sin (t * ω) / ω) • pauliX := by
  have hfun : (fun s => U ((ω : ℂ) • pauliZ) (t - s) * ((ε : ℂ) • pauliX) * U ((ω : ℂ) • pauliZ) s) =
      (fun s => (ε * Real.cos ((t - 2 * s) * ω)) • pauliX +
        (ε * Real.sin ((t - 2 * s) * ω)) • (Complex.I • (pauliX * pauliZ))) :=
    funext fun s => integrand_eq ω ε t s hω
  rw [hfun,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    real_int_cos ω t hω, real_int_sin ω t hω]
  simp [mul_div_assoc]

end OMA.P_mo_474279

theorem OMA.solution : type_of% @OMA.S_mo_474279.main := by
  rintro ⟨C, hC⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 ^ 2 + 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [le_max_right C 0, sq_nonneg (max C 0)]
  let ω : ℝ := 4 * Real.pi * (k : ℝ)
  have hω_pos : 0 < ω := by positivity
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  let r₁ : ℝ := ω + 2 * Real.pi
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
  let ε : ℝ := Real.sqrt (4 * Real.pi * ω + 4 * Real.pi ^ 2)
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_sq : ε ^ 2 = 4 * Real.pi * ω + 4 * Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hωε_sq : ω ^ 2 + ε ^ 2 = r₁ ^ 2 := by
    rw [hε_sq]; dsimp [r₁]; ring
  let H₀ : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2 := (ω : ℂ) • OMA.P_mo_474279.pauliZ
  let H₁ : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2 :=
    (ω : ℂ) • OMA.P_mo_474279.pauliZ + (ε : ℂ) • OMA.P_mo_474279.pauliX
  have hH₀_sa : IsSelfAdjoint H₀ := by
    have h := OMA.P_mo_474279.pauli_lincomb_sa ω 0
    rw [Complex.ofReal_zero, zero_smul ℂ OMA.P_mo_474279.pauliX, add_zero] at h
    exact h
  have hH₁_sa : IsSelfAdjoint H₁ := OMA.P_mo_474279.pauli_lincomb_sa ω ε
  have hineq := hC OMA.P_mo_474279.E2 H₀ H₁ hH₀_sa hH₁_sa
  have hH₀_sq : H₀ ^ 2 = ((ω : ℂ) ^ 2) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) := by
    dsimp [H₀]; rw [sq, smul_mul_smul_comm, OMA.P_mo_474279.pauliZ_sq, sq]
  have hH₁_sq : H₁ ^ 2 = ((r₁ : ℂ) ^ 2) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) := by
    dsimp [H₁]
    rw [OMA.P_mo_474279.H_sq ω ε, hωε_sq]
    push_cast; rfl
  have hLHS_bdd : BddAbove (Set.range fun t : Set.Ioo (-1 : ℝ) 1 =>
      ‖OMA.S_mo_474279.U H₀ (t : ℝ) - OMA.S_mo_474279.U H₁ (t : ℝ)‖) := by
    refine ⟨(1 + ‖H₀‖ / ω) + (1 + ‖H₁‖ / r₁), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [OMA.P_mo_474279.U_closed_form hω_ne hH₀_sq (t : ℝ),
        OMA.P_mo_474279.U_closed_form hr₁_ne hH₁_sq (t : ℝ)]
    have hnormU : ∀ (A : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) (r : ℝ), 0 < r →
        ‖(Real.cos ((t : ℝ) * r) : ℂ) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) -
          (Complex.I * ((Real.sin ((t : ℝ) * r) / r : ℝ) : ℂ)) • A‖ ≤ 1 + ‖A‖ / r := by
      intro A r hr
      calc ‖(Real.cos ((t : ℝ) * r) : ℂ) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) -
              (Complex.I * ((Real.sin ((t : ℝ) * r) / r : ℝ) : ℂ)) • A‖
          ≤ ‖(Real.cos ((t : ℝ) * r) : ℂ) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2)‖ +
            ‖(Complex.I * ((Real.sin ((t : ℝ) * r) / r : ℝ) : ℂ)) • A‖ := norm_sub_le _ _
        _ = |Real.cos ((t : ℝ) * r)| * ‖(1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2)‖ +
            (|Real.sin ((t : ℝ) * r)| / r) * ‖A‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_of_pos hr]
        _ ≤ 1 * 1 + (1 / r) * ‖A‖ := by
            have h1 : ‖(1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2)‖ = 1 :=
              ContinuousLinearMap.norm_id
            rw [h1]
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = 1 + ‖A‖ / r := by ring
    exact le_trans (norm_sub_le _ _) (add_le_add (hnormU H₀ ω hω_pos) (hnormU H₁ r₁ hr₁_pos))
  have hLHS_ge : (2 : ℝ) ≤ ⨆ t : Set.Ioo (-1 : ℝ) 1,
      ‖OMA.S_mo_474279.U H₀ (t : ℝ) - OMA.S_mo_474279.U H₁ (t : ℝ)‖ := by
    let t0 : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have hval : ‖OMA.S_mo_474279.U H₀ (1 / 2 : ℝ) - OMA.S_mo_474279.U H₁ (1 / 2 : ℝ)‖ = 2 := by
      rw [OMA.P_mo_474279.U_closed_form hω_ne hH₀_sq (1 / 2),
          OMA.P_mo_474279.U_closed_form hr₁_ne hH₁_sq (1 / 2)]
      have h0 : (1 / 2 : ℝ) * ω = (k : ℝ) * (2 * Real.pi) := by dsimp [ω]; ring
      have h1 : (1 / 2 : ℝ) * r₁ = (k : ℝ) * (2 * Real.pi) + Real.pi := by dsimp [r₁, ω]; ring
      have hsin0 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * k)
      rw [h0, h1, Real.cos_nat_mul_two_pi, hsin0,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_nat_mul_two_pi, hsin0]
      rw [neg_zero, zero_div, zero_div, Complex.ofReal_zero, mul_zero,
        zero_smul ℂ H₀, zero_smul ℂ H₁, sub_zero, sub_zero,
        Complex.ofReal_neg, Complex.ofReal_one]
      have h2eq : (1 : ℂ) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) - (-1 : ℂ) • 1 =
          (2 : ℂ) • (1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2) := by
        ext v i
        simp
        ring
      rw [h2eq, norm_smul]
      have hnorm1 : ‖(1 : OMA.P_mo_474279.E2 →L[ℂ] OMA.P_mo_474279.E2)‖ = 1 :=
        ContinuousLinearMap.norm_id
      rw [hnorm1, mul_one]
      norm_num
    rw [← hval]
    exact le_ciSup hLHS_bdd t0
  have hRHS_bound : ∀ t : Set.Ioo (-1 : ℝ) 1,
      ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
        OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖ ≤ ε / ω := by
    intro t
    have hsub : H₁ - H₀ = (ε : ℂ) • OMA.P_mo_474279.pauliX := by
      dsimp [H₁, H₀]; abel
    rw [hsub, OMA.P_mo_474279.integral_eq ω ε (t : ℝ) hω_ne, norm_smul, Real.norm_eq_abs]
    calc |ε * Real.sin ((t : ℝ) * ω) / ω| * ‖OMA.P_mo_474279.pauliX‖
        ≤ (ε / ω) * 1 := by
          gcongr
          · rw [abs_div, abs_mul, abs_of_nonneg hε_nonneg, abs_of_pos hω_pos]
            have := Real.abs_sin_le_one ((t : ℝ) * ω)
            have : ε * |Real.sin ((t : ℝ) * ω)| ≤ ε * 1 := by gcongr
            rw [mul_one] at this
            exact div_le_div_of_nonneg_right this hω_pos.le
          · exact OMA.P_mo_474279.pauliX_norm_le
      _ = ε / ω := mul_one _
  have hRHS_le : (⨆ t : Set.Ioo (-1 : ℝ) 1,
      ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
        OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖) ≤ ε / ω := by
    haveI : Nonempty (Set.Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
    exact ciSup_le hRHS_bound
  have hRHS_nonneg : 0 ≤ ⨆ t : Set.Ioo (-1 : ℝ) 1,
      ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
        OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖ := by
    have hbdd : BddAbove (Set.range fun t : Set.Ioo (-1 : ℝ) 1 =>
        ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
          OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖) :=
      ⟨ε / ω, by rintro _ ⟨t, rfl⟩; exact hRHS_bound t⟩
    exact le_trans (norm_nonneg _) (le_ciSup hbdd ⟨0, by norm_num⟩)
  have h2le : (2 : ℝ) ≤ max C 0 * (ε / ω) := by
    calc (2 : ℝ) ≤ ⨆ t : Set.Ioo (-1 : ℝ) 1,
            ‖OMA.S_mo_474279.U H₀ (t : ℝ) - OMA.S_mo_474279.U H₁ (t : ℝ)‖ := hLHS_ge
      _ ≤ C * ⨆ t : Set.Ioo (-1 : ℝ) 1,
            ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
              OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖ := hineq
      _ ≤ max C 0 * ⨆ t : Set.Ioo (-1 : ℝ) 1,
            ‖intervalIntegral (fun s => OMA.S_mo_474279.U H₀ ((t : ℝ) - s) * (H₁ - H₀) *
              OMA.S_mo_474279.U H₀ s) 0 (t : ℝ) MeasureTheory.volume‖ :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hRHS_nonneg
      _ ≤ max C 0 * (ε / ω) := mul_le_mul_of_nonneg_left hRHS_le (le_max_right C 0)
  have hmul : 2 * ω ≤ max C 0 * ε := by
    rwa [mul_div_assoc', le_div_iff₀ hω_pos] at h2le
  have hsq_le : (2 * ω) ^ 2 ≤ (max C 0 * ε) ^ 2 := by
    nlinarith [le_max_right C 0, hε_nonneg, hω_pos]
  rw [mul_pow (max C 0) ε, hε_sq] at hsq_le
  have hpi_sq : 0 < Real.pi ^ 2 := by positivity
  have hcontra : (max C 0) ^ 2 * (4 * (k : ℝ) + 1) < 16 * (k : ℝ) ^ 2 := by
    have hk1 : (max C 0) ^ 2 + 2 < (k : ℝ) := hk
    nlinarith [sq_nonneg (max C 0)]
  have hsq_eq : (2 * ω) ^ 2 = 64 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by dsimp [ω]; ring
  have hε_eq : 4 * Real.pi * ω + 4 * Real.pi ^ 2 = 4 * Real.pi ^ 2 * (4 * (k : ℝ) + 1) := by
    dsimp [ω]; ring
  rw [hsq_eq, hε_eq] at hsq_le
  nlinarith
