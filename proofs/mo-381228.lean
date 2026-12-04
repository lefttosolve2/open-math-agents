import OMAStatements.S_mo_381228
open OMA.S_mo_381228
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal

noncomputable abbrev gm : Measure ℝ := gaussianReal 0 1

noncomputable abbrev pm : Measure (Fin 101 → ℝ) :=
  Measure.pi fun _ : Fin 101 => gm

noncomputable def wt (i : Fin 101) : ℝ := if i = 0 then 1 else -(1 / 100)

noncomputable def quad (w : Fin 101 → ℝ) : ℝ := ∑ i, wt i * w i ^ 2

lemma gm_mom2 : ∫ x : ℝ, x ^ 2 ∂gm = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal, show (∫ x, id x ∂gm) = 0 from integral_id_gaussianReal] at h
  simpa [gm, Pi.pow_apply] using h.symm

lemma gm_not_int : ¬ Integrable (fun x : ℝ => Real.exp (x ^ 2 / 2)) gm := by
  rw [gm, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  let d : ℝ → NNReal := fun x => Real.toNNReal (gaussianPDFReal 0 1 x)
  have hd : Measurable d := by
    unfold d
    rw [gaussianPDFReal_def]
    fun_prop
  change ¬ Integrable _ (volume.withDensity fun x => (d x : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul hd]
  have he : (fun x : ℝ => d x • Real.exp (x ^ 2 / 2)) =
      fun _ => (Real.sqrt (2 * Real.pi))⁻¹ := by
    funext x
    change (↑(Real.toNNReal (gaussianPDFReal 0 1 x)) : ℝ) * _ = _
    rw [Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, mul_assoc]
    rw [← Real.exp_add, show -(x ^ 2) / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  rw [he, integrable_const_iff]
  simp [Real.sqrt_ne_zero', Real.pi_pos, isFiniteMeasure_iff, Real.volume_univ]

lemma quad_exp_not_int : ¬ Integrable (fun w => Real.exp (quad w / 2)) pm := by
  intro hi
  have hp := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 101 => gm) (fun i (x : ℝ) => Real.exp (wt i * x ^ 2 / 2))
  have he (w : Fin 101 → ℝ) :
      ∏ i, Real.exp (wt i * w i ^ 2 / 2) = Real.exp (quad w / 2) := by
    rw [← Real.exp_sum, quad, Finset.sum_div]
  simp only [he] at hp
  have hz : (∫ x, Real.exp (wt (0 : Fin 101) * x ^ 2 / 2) ∂gm) = 0 := by
    apply integral_undef
    simpa [wt] using gm_not_int
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 101)) hz] at hp
  have hpos : 0 < ∫ w, Real.exp (quad w / 2) ∂pm := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).2
    simp [Function.support, Real.exp_ne_zero]
  linarith

lemma gm_mom4 : ∫ x : ℝ, x ^ 4 ∂gm = 3 := by
  let e : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2)
  have he (x : ℝ) : HasDerivAt e (x * e x) x := by
    have hh := ((((hasDerivAt_id x).pow 2).div_const 2).exp)
    convert hh using 1 <;> simp [e] <;> ring
  have h1 : deriv e = fun x => x * e x := funext fun x => (he x).deriv
  have h2 : deriv (fun x => x * e x) = fun x => (1 + x ^ 2) * e x := by
    funext x
    have hh := ((hasDerivAt_id x).mul (he x)).deriv
    change deriv (fun y => y * e y) x = _ at hh
    rw [hh]
    simp
    ring
  have h3 : deriv (fun x => (1 + x ^ 2) * e x) = fun x => (3 * x + x ^ 3) * e x := by
    funext x
    have hh := ((((hasDerivAt_id x).pow 2).const_add 1).mul (he x)).deriv
    change deriv (fun y => (1 + y ^ 2) * e y) x = _ at hh
    rw [hh]
    simp [Pi.pow_apply]
    ring
  have h4 : deriv (fun x => (3 * x + x ^ 3) * e x) 0 = 3 := by
    have hh := ((((hasDerivAt_id (0 : ℝ)).const_mul 3).add
      ((hasDerivAt_id (0 : ℝ)).pow 3)).mul (he 0)).deriv
    change deriv (fun x => (3 * x + x ^ 3) * e x) 0 = _ at hh
    rw [hh]
    norm_num [e]
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gm)
    (by simp [gm, integrableExpSet_id_gaussianReal]) 4
  have hm : mgf id gm = e := by
    rw [gm, mgf_id_gaussianReal]
    simp [e]
  rw [hm, show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ,
    show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,
    show (1 : ℕ) = 0 + 1 by rfl, iteratedDeriv_succ,
    iteratedDeriv_zero, h1, h2, h3, h4] at h
  simpa [Pi.pow_apply] using h.symm

lemma gm_sq_mem (p : ℕ) : MemLp (fun x : ℝ => x ^ 2) (p : ℝ≥0∞) gm := by
  have h : MemLp (id : ℝ → ℝ) ((p : ℝ≥0∞) * 2) gm := by
    simpa [Nat.cast_mul] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) ((p * 2 : ℕ) : NNReal))
  have hh := h.norm_rpow_div 2
  rw [ENNReal.mul_div_cancel_right (by norm_num) (by simp)] at hh
  simpa [Real.norm_eq_abs, sq_abs] using hh

lemma coord_mp (i : Fin 101) : MeasurePreserving (Function.eval i) pm gm := by
  refine ⟨measurable_pi_apply i, ?_⟩
  rw [pm, Measure.pi_map_eval]
  simp

noncomputable def piece (i : Fin 101) (w : Fin 101 → ℝ) : ℝ := wt i * w i ^ 2

lemma piece_mem (p : ℕ) (i : Fin 101) : MemLp (piece i) (p : ℝ≥0∞) pm :=
  ((gm_sq_mem p).comp_measurePreserving (coord_mp i)).const_mul (wt i)

lemma quad_mem (p : ℕ) : MemLp quad (p : ℝ≥0∞) pm :=
  memLp_finsetSum univ (fun i _ => piece_mem p i)

lemma coord_integral (i : Fin 101) (p : ℕ) :
    ∫ w, w i ^ p ∂pm = ∫ x : ℝ, x ^ p ∂gm := by
  have h := coord_mp i
  have hm : Measurable (fun x : ℝ => x ^ p) := by fun_prop
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]

lemma wt_sums : (∑ i, wt i) = 0 ∧ (∑ i, wt i ^ 2 * 2) = 101 / 50 := by
  constructor
  · rw [Fin.sum_univ_succ]
    have hh (i : Fin 100) : wt i.succ = -(1 / 100) := by simp [wt]
    simp only [hh, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [wt]
  · rw [Fin.sum_univ_succ]
    have hh (i : Fin 100) : wt i.succ = -(1 / 100) := by simp [wt]
    simp only [hh, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [wt]

lemma quad_second : ∫ w, |quad w| ^ 2 ∂pm = 101 / 50 := by
  have hi (i : Fin 101) : Integrable (piece i) pm :=
    (piece_mem 1 i).integrable (by norm_num)
  have he : ∫ w, quad w ∂pm = 0 := by
    change (∫ w, ∑ i, piece i w ∂pm) = 0
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [piece, integral_const_mul, coord_integral, gm_mom2, mul_one]
    exact wt_sums.1
  have hvar (i : Fin 101) : Var[(fun w : Fin 101 → ℝ => w i ^ 2); pm] = 2 := by
    have hh : MemLp (fun w : Fin 101 → ℝ => w i ^ 2) 2 pm :=
      (gm_sq_mem 2).comp_measurePreserving (coord_mp i)
    rw [variance_eq_sub hh, show (fun w : Fin 101 → ℝ => ((fun w => w i ^ 2) ^ 2) w)
        = (fun w : Fin 101 → ℝ => w i ^ 4) by ext w; simp [Pi.pow_apply]; ring,
      coord_integral, gm_mom4, coord_integral, gm_mom2]
    norm_num
  have hind : iIndepFun piece pm := by
    exact iIndepFun_pi (X := fun i (x : ℝ) => wt i * x ^ 2)
      (fun i => (show Measurable (fun x : ℝ => wt i * x ^ 2) by fun_prop).aemeasurable)
  have hv : Var[quad; pm] = 101 / 50 := by
    have hb (i j : Fin 101) : cov[piece i, piece j; pm] =
        if i = j then wt i ^ 2 * 2 else 0 := by
      split_ifs with h
      · subst j
        rw [covariance_self (hi i).aemeasurable]
        change Var[(fun w => wt i * w i ^ 2); pm] = _
        rw [variance_const_mul, hvar]
      · exact (hind.indepFun h).covariance_eq_zero (piece_mem 2 i) (piece_mem 2 j)
    have hh : quad = ∑ i, piece i := by ext w; simp [quad, piece, Finset.sum_apply]
    rw [hh, variance_sum (fun i => piece_mem 2 i)]
    simp only [hb]
    simpa using wt_sums.2
  rw [variance_eq_sub (quad_mem 2), he] at hv
  simpa [sq_abs, Pi.pow_apply] using hv

lemma quad_exp_of_bound (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, (∫ w, |quad w| ^ (2 * k) ∂pm) ≤
      C * (k : ℝ) ^ (2 * k) * (101 / 50) ^ k) :
    Integrable (fun w => Real.exp (quad w / 2)) pm := by
  let r : ℝ := (Real.exp 1 / 4) ^ 2 * (101 / 50)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    have hh : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have hb : (Real.exp 1 / 4) ^ 2 ≤ ((11 / 4 : ℝ) / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    dsimp [r]
    linarith
  let f (k : ℕ) (w : Fin 101 → ℝ) := (quad w / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hqm : Measurable quad := by
    unfold quad
    fun_prop
  have hfm (k : ℕ) : Measurable (f k) := by unfold f; fun_prop
  have hf0 (k : ℕ) (w : Fin 101 → ℝ) : 0 ≤ f k w := by
    exact div_nonneg ((even_two_mul k).pow_nonneg _) (by positivity)
  have hfi (k : ℕ) : Integrable (f k) pm := by
    by_cases hk : k = 0
    · subst k
      have hz : f 0 = fun _ => (1 : ℝ) := by
        funext w
        norm_num only [f, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [hz]
      exact integrable_const 1
    · have ha := (quad_mem (2 * k)).integrable_norm_pow (by omega)
      have he (x : ℝ) : x ^ (2 * k) = |x| ^ (2 * k) := by
        rw [← abs_pow, abs_of_nonneg ((even_two_mul k).pow_nonneg x)]
      have hh : f k = fun w => (‖quad w‖ ^ (2 * k) / (2 : ℝ) ^ (2 * k)) /
          ((2 * k).factorial : ℝ) := by
        funext w
        unfold f
        rw [div_pow, Real.norm_eq_abs, he (quad w)]
      rw [hh]
      exact (ha.div_const ((2 : ℝ) ^ (2 * k))).div_const ((2 * k).factorial : ℝ)
  have hbound (k : ℕ) : (∫ w, f k w ∂pm) ≤ C * r ^ k := by
    let p : ℕ := 2 * k
    let d : ℝ := (p.factorial : ℝ)
    have hd : 0 < d := by dsimp [d]; positivity
    have hf := Real.pow_div_factorial_le_exp (p : ℝ) (by positivity) p
    rw [show Real.exp (p : ℝ) = Real.exp 1 ^ p by
      simpa only [mul_one] using Real.exp_nat_mul 1 p] at hf
    have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hf)
      (show 0 ≤ (1 / 4 : ℝ) ^ p by positivity)
    have hl : (p : ℝ) ^ p * (1 / 4 : ℝ) ^ p = ((k : ℝ) / 2) ^ p := by
      rw [← mul_pow]
      congr 1
      dsimp [p]
      push_cast
      ring
    rw [hl, mul_right_comm, ← mul_pow] at hs
    have hb : (k : ℝ) ^ p / ((2 : ℝ) ^ p * d) ≤ (Real.exp 1 / 4) ^ p := by
      rw [← div_div, ← div_pow]
      apply (div_le_iff₀ hd).2
      simpa only [div_eq_mul_inv, one_mul] using hs
    have he (x : ℝ) : x ^ p = |x| ^ p := by
      rw [← abs_pow, abs_of_nonneg ((even_two_mul k).pow_nonneg x)]
    change (∫ w, (quad w / 2) ^ p / d ∂pm) ≤ _
    rw [integral_div, show (fun w => (quad w / 2) ^ p) =
      (fun w => |quad w| ^ p / (2 : ℝ) ^ p) by
        funext w
        rw [div_pow, he],
      integral_div, div_div]
    calc
      _ ≤ (C * (k : ℝ) ^ p * (101 / 50) ^ k) / ((2 : ℝ) ^ p * d) :=
        div_le_div_of_nonneg_right (h k) (by positivity)
      _ = C * ((101 / 50) ^ k) * ((k : ℝ) ^ p / ((2 : ℝ) ^ p * d)) := by ring
      _ ≤ C * ((101 / 50) ^ k) * (Real.exp 1 / 4) ^ p :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * r ^ k := by simp only [r, mul_pow, ← pow_mul, p]; ring
  have hc : Integrable (fun w => Real.cosh (quad w / 2)) pm := by
    refine ⟨(Real.continuous_cosh.measurable.comp (hqm.div_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hz (w : Fin 101 → ℝ) :
        ‖Real.cosh (quad w / 2)‖ₑ = ∑' k, ENNReal.ofReal (f k w) := by
      rw [Real.enorm_eq_ofReal (Real.cosh_pos _).le, Real.cosh_eq_tsum,
        ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 k w) (Real.hasSum_cosh _).summable]
    simp only [hz]
    rw [lintegral_tsum (fun k => (hfm k).ennreal_ofReal.aemeasurable)]
    calc
      _ ≤ ∑' k, ENNReal.ofReal (C * r ^ k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hf0 k))]
        exact ENNReal.ofReal_le_ofReal (hbound k)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (pow_nonneg hr0 k))
          ((summable_geometric_of_lt_one hr0 hr1).mul_left C)]
        exact ENNReal.ofReal_lt_top
  apply (hc.const_mul 2).mono' (Real.continuous_exp.measurable.comp (hqm.div_const 2)).aestronglyMeasurable
  filter_upwards with w
  change ‖Real.exp (quad w / 2)‖ ≤ 2 * Real.cosh (quad w / 2)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.cosh_eq]
  linarith [Real.exp_pos (-(quad w / 2))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381228.main) := by
  rintro ⟨C, h⟩
  let a (i j : Fin 101) : ℝ := if j = i then wt i else 0
  have ha (w : Fin 101 → ℝ) : (∑ i, ∑ j, a i j * w i * w j) = quad w := by
    unfold quad
    apply Finset.sum_congr rfl
    intro i _
    simp only [a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hb (k : ℕ) : (∫ w, |quad w| ^ (2 * k) ∂pm) ≤
      C * (k : ℝ) ^ (2 * k) * (101 / 50) ^ k := by
    have hh := h 101 k a
    simp only [ha] at hh
    change (∫ w, |quad w| ^ (2 * k) ∂pm) ≤
      C * (k : ℝ) ^ (2 * k) * (∫ w, |quad w| ^ 2 ∂pm) ^ k at hh
    rwa [quad_second] at hh
  have hC : 0 ≤ C := zero_le_one.trans (by simpa using hb 0)
  exact quad_exp_not_int (quad_exp_of_bound C hC hb)
