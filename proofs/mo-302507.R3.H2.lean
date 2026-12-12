import OMAReductions.R_mo_302507_R3

namespace OMA.P_mo_302507_R3_H2

open Matrix MeasureTheory

/-! ### Part 1: Minkowski's theorem for unimodular positive-definite ternary forms -/

private lemma volume_ball_fin3_sqrt2_gt_eight :
    (8 : ENNReal) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hcard]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 * Real.sqrt Real.pi / 4 := by
    have h1 : ((3 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [h1, Real.Gamma_nat_add_half 2]
    norm_num [Nat.doubleFactorial]
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, hgamma]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hval :
      Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / (3 * Real.sqrt Real.pi / 4)) =
        8 * Real.sqrt 2 * Real.pi / 3 := by
    have hsq2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqpi : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, sq, Real.mul_self_sqrt hpi_pos.le]
    rw [hsq2, hsqpi]
    field_simp [hsqrt_pi_pos.ne']
    ring
  have h8_eq : (8 : ENNReal) = ENNReal.ofReal 8 := by norm_num
  rw [h8_eq, ← ENNReal.ofReal_pow hsqrt2_pos.le,
    ← ENNReal.ofReal_mul (pow_nonneg hsqrt2_pos.le 3), hval]
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma minkowski_det_one_vec3 (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hSymm : M.IsSymm) (hDet : M.det = 1)
    (h00 : 0 < M 0 0) (h2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ dotProduct v (M.mulVec v) = 1 := by
  set a : ℝ := (M 0 0 : ℝ)
  set f : ℝ := (M 0 1 : ℝ)
  set e : ℝ := (M 0 2 : ℝ)
  set b : ℝ := (M 1 1 : ℝ)
  set d : ℝ := (M 1 2 : ℝ)
  set c : ℝ := (M 2 2 : ℝ)
  set Δ : ℝ := a * b - f ^ 2
  have ha_pos : 0 < a := Int.cast_pos.mpr h00
  have hΔ_pos : 0 < Δ := by
    have : ((M 0 0 * M 1 1 - M 0 1 ^ 2 : ℤ) : ℝ) = Δ := by push_cast [Δ, a, b, f]; ring
    rw [← this]
    exact Int.cast_pos.mpr h2
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hM10 : (M 1 0 : ℝ) = f := by
    have h : M 1 0 = M 0 1 := congr_fun (congr_fun hSymm 0) 1
    dsimp [f]; exact_mod_cast h
  have hM20 : (M 2 0 : ℝ) = e := by
    have h : M 2 0 = M 0 2 := congr_fun (congr_fun hSymm 0) 2
    dsimp [e]; exact_mod_cast h
  have hM21 : (M 2 1 : ℝ) = d := by
    have h : M 2 1 = M 1 2 := congr_fun (congr_fun hSymm 1) 2
    dsimp [d]; exact_mod_cast h
  have hDetR : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 := by
    have h1 : (M.det : ℝ) = 1 := by exact_mod_cast hDet
    rw [Matrix.det_fin_three] at h1
    push_cast at h1
    rw [hM10, hM20, hM21] at h1
    linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![Real.sqrt a, f / Real.sqrt a, e / Real.sqrt a],
      ![0, Real.sqrt Δ / Real.sqrt a, (a * d - e * f) / (Real.sqrt a * Real.sqrt Δ)],
      ![0, 0, 1 / Real.sqrt Δ]]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hsa_pos.ne', hsΔ_pos.ne']
    ring
  have hquad : ∀ x : Fin 3 → ℝ,
      ∑ i : Fin 3, (A.mulVec x i) ^ 2 =
        a * x 0 ^ 2 + 2 * f * x 0 * x 1 + 2 * e * x 0 * x 2 +
          b * x 1 ^ 2 + 2 * d * x 1 * x 2 + c * x 2 ^ 2 := by
    intro x
    simp only [Fin.sum_univ_three, A, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hnum :
        a * Δ * ((Real.sqrt a * x 0 + f / Real.sqrt a * x 1 + e / Real.sqrt a * x 2) ^ 2 +
          (0 * x 0 + Real.sqrt Δ / Real.sqrt a * x 1 +
            (a * d - e * f) / (Real.sqrt a * Real.sqrt Δ) * x 2) ^ 2 +
          (0 * x 0 + 0 * x 1 + 1 / Real.sqrt Δ * x 2) ^ 2) =
        a * Δ * (a * x 0 ^ 2 + 2 * f * x 0 * x 1 + 2 * e * x 0 * x 2 +
          b * x 1 ^ 2 + 2 * d * x 1 * x 2 + c * x 2 ^ 2) := by
      field_simp [hsa_pos.ne', hsΔ_pos.ne']
      have hmid : Real.sqrt Δ * (Real.sqrt a * x 0 * 0 + x 1 * Real.sqrt Δ) = x 1 * Δ := by
        have h1 : Real.sqrt Δ * (x 1 * Real.sqrt Δ) = x 1 * (Real.sqrt Δ ^ 2) := by ring
        rw [mul_zero, zero_add, h1, hsqΔ]
      rw [hsqa, hsqΔ, hmid]
      linear_combination -a * x 2 ^ 2 * hDetR
    exact mul_left_cancel₀ (mul_ne_zero ha_pos.ne' hΔ_pos.ne') hnum
  have hAunit : IsUnit A.det := by rw [hAdet]; exact isUnit_one
  let eLin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    Matrix.toLin' A |>.equivOfDetNeZero (by rw [LinearMap.det_toLin', hAdet]; norm_num)
  let bas : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map eLin
  have hbas_apply : ∀ i : Fin 3, bas i = fun j => A j i := by
    intro i
    ext j
    simp [bas, eLin, Matrix.mulVec_single]
  have hbas_det : |(Matrix.of bas).det| = 1 := by
    have hof : Matrix.of bas = Aᵀ := by
      ext i j
      simp [hbas_apply]
    rw [hof, Matrix.det_transpose, hAdet, abs_one]
  let L : AddSubgroup (Fin 3 → ℝ) := (Submodule.span ℤ (Set.range bas)).toAddSubgroup
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain bas) volume :=
    ZSpan.isAddFundamentalDomain bas volume
  have hvolF : volume (ZSpan.fundamentalDomain bas) = 1 := by
    rw [ZSpan.volume_fundamentalDomain, hbas_det, ENNReal.ofReal_one]
  let s : Set (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' Metric.ball 0 (Real.sqrt 2)
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    have hx' : ‖WithLp.toLp 2 x‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hx
    change MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (-x) ∈ Metric.ball 0 (Real.sqrt 2)
    rw [Metric.mem_ball, dist_zero_right]
    change ‖-(WithLp.toLp 2 x)‖ < Real.sqrt 2
    rwa [norm_neg]
  have hs_conv : Convex ℝ s := by
    intro x hx y hy u v hu hv huv
    have hx' : ‖WithLp.toLp 2 x‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hx
    have hy' : ‖WithLp.toLp 2 y‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hy
    change MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (u • x + v • y) ∈ Metric.ball 0 (Real.sqrt 2)
    rw [Metric.mem_ball, dist_zero_right]
    change ‖u • WithLp.toLp 2 x + v • WithLp.toLp 2 y‖ < Real.sqrt 2
    calc ‖u • WithLp.toLp 2 x + v • WithLp.toLp 2 y‖
      _ ≤ ‖u • WithLp.toLp 2 x‖ + ‖v • WithLp.toLp 2 y‖ := norm_add_le _ _
      _ = u * ‖WithLp.toLp 2 x‖ + v * ‖WithLp.toLp 2 y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ < u * Real.sqrt 2 + v * Real.sqrt 2 := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · nlinarith
      _ = Real.sqrt 2 := by rw [← add_mul, huv, one_mul]
  have hvols : volume s = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    exact hmp.measure_preimage measurableSet_ball.nullMeasurableSet
  have hlt : volume (ZSpan.fundamentalDomain bas) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hvolF, hvols, one_mul, Module.finrank_fin_fun]
    rw [show (2 : ENNReal) ^ 3 = 8 by norm_num]
    exact volume_ball_fin3_sqrt2_gt_eight
  have : Countable ↥L := by
    refine Function.Surjective.countable (f := fun v : Fin 3 → ℤ =>
      (⟨∑ i : Fin 3, (v i) • bas i,
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩ : ↥L)) ?_
    rintro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span ℤ (Set.range bas) := hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy'
    rcases hy' with ⟨c_vec, hc_vec⟩
    refine ⟨fun i => c_vec i, Subtype.ext ?_⟩
    simpa [Finsupp.sum_fintype] using hc_vec
  obtain ⟨⟨y, hyL⟩, hy_ne, hy_s⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hs_symm hs_conv hlt
  have hy_ne0 : y ≠ 0 := fun h => hy_ne (Subtype.ext h)
  have hy_mem : y ∈ Submodule.span ℤ (Set.range bas) := hyL
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
  rcases hy_mem with ⟨c_vec, hc_vec⟩
  let v : Fin 3 → ℤ := fun i => c_vec i
  have hy_eq : y = A.mulVec (fun i => (v i : ℝ)) := by
    ext j
    rw [← hc_vec]
    simp [Finsupp.sum_fintype, v, hbas_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hy_ne0
    have h0 : (fun i : Fin 3 => ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [hy_eq, hv0, h0, Matrix.mulVec_zero]
  have hnorm_lt : ∑ i : Fin 3, (y i) ^ 2 < 2 := by
    have h1 : ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hy_s
    have h2 : ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hnorm_pos : 0 < ∑ i : Fin 3, (y i) ^ 2 := by
    have hne : ∃ i : Fin 3, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy_ne0 (funext h)
    rcases hne with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg (y j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hdot_eq : ((dotProduct v (M.mulVec v) : ℤ) : ℝ) = ∑ i : Fin 3, (y i) ^ 2 := by
    rw [hy_eq, hquad]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    push_cast
    rw [hM10, hM20, hM21]
    ring
  refine ⟨v, hv_ne, ?_⟩
  have hgt0 : (0 : ℤ) < dotProduct v (M.mulVec v) := by
    exact_mod_cast (hdot_eq.symm ▸ hnorm_pos)
  have hlt2 : dotProduct v (M.mulVec v) < (2 : ℤ) := by
    exact_mod_cast (hdot_eq.symm ▸ hnorm_lt)
  omega

/-! ### Part 2: Unimodular 3x3 reduction to identity -/

private lemma pos_def_of_sylvester (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hSymm : M.IsSymm) (hDet : M.det = 1)
    (h00 : 0 < M 0 0) (h2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (v : Fin 3 → ℤ) (hv : v ≠ 0) : 0 < dotProduct v (M.mulVec v) := by
  have hM10 : M 1 0 = M 0 1 := congr_fun (congr_fun hSymm 0) 1
  have hM20 : M 2 0 = M 0 2 := congr_fun (congr_fun hSymm 0) 2
  have hM21 : M 2 1 = M 1 2 := congr_fun (congr_fun hSymm 1) 2
  set a := M 0 0; set f := M 0 1; set e := M 0 2
  set b := M 1 1; set d := M 1 2; set c := M 2 2
  set Δ := a * b - f ^ 2
  have hDet' : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 := by
    rw [Matrix.det_fin_three] at hDet
    rw [hM10, hM20, hM21] at hDet
    linarith
  have hid : a * Δ * dotProduct v (M.mulVec v) =
      Δ * (a * v 0 + f * v 1 + e * v 2) ^ 2 +
        (Δ * v 1 + (a * d - e * f) * v 2) ^ 2 + a * v 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hM10, hM20, hM21]
    change a * Δ * (v 0 * (a * v 0 + f * v 1 + e * v 2) +
      v 1 * (f * v 0 + b * v 1 + d * v 2) +
      v 2 * (e * v 0 + d * v 1 + c * v 2)) = _
    dsimp [Δ]
    linear_combination a * v 2 ^ 2 * hDet'
  have hpos : 0 < a * Δ * dotProduct v (M.mulVec v) := by
    rw [hid]
    by_cases hv2 : v 2 = 0
    · by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; ext i; fin_cases i <;> assumption
        have hsq : 0 < (a * v 0 + f * v 1 + e * v 2) ^ 2 := by
          rw [hv1, hv2]; simp only [mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hv0)
        nlinarith [sq_nonneg (Δ * v 1 + (a * d - e * f) * v 2), sq_nonneg (v 2)]
      · have hsq : 0 < (Δ * v 1 + (a * d - e * f) * v 2) ^ 2 := by
          rw [hv2]; simp only [mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero h2.ne' hv1)
        nlinarith [sq_nonneg (a * v 0 + f * v 1 + e * v 2), sq_nonneg (v 2)]
    · have hsq : 0 < v 2 ^ 2 := sq_pos_of_ne_zero hv2
      nlinarith [sq_nonneg (a * v 0 + f * v 1 + e * v 2),
        sq_nonneg (Δ * v 1 + (a * d - e * f) * v 2)]
  have haΔ : 0 < a * Δ := mul_pos h00 h2
  nlinarith

private lemma extend_primitive_vec3 (v : Fin 3 → ℤ)
    (hprim : ∀ d : ℤ, d ∣ v 0 → d ∣ v 1 → d ∣ v 2 → IsUnit d) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℤ, Q.det = 1 ∧ ∀ i : Fin 3, Q i 0 = v i := by
  set g : ℕ := Int.gcd (v 0) (v 1)
  by_cases hg : g = 0
  · have hv0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp hg).1
    have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg).2
    have hu : IsUnit (v 2) := hprim (v 2) (by rw [hv0]; exact dvd_zero _)
      (by rw [hv1]; exact dvd_zero _) (dvd_refl _)
    have hv2sq : v 2 * v 2 = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
    refine ⟨Matrix.of ![![0, 1, 0], ![0, 0, v 2], ![v 2, 0, 0]], ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith
    · intro i; fin_cases i <;> simp [hv0, hv1]
  · have hg_pos : (g : ℤ) ≠ 0 := by exact_mod_cast hg
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
    set x : ℤ := Int.gcdA (v 0) (v 1)
    set y : ℤ := Int.gcdB (v 0) (v 1)
    have hxy : a * x + b * y = 1 := by
      have hbez : (g : ℤ) = v 0 * x + v 1 * y := Int.gcd_eq_gcd_ab (v 0) (v 1)
      rw [ha, hb] at hbez
      have hmul : (g : ℤ) * (a * x + b * y) = (g : ℤ) * 1 := by linarith
      exact mul_left_cancel₀ hg_pos hmul
    set h : ℕ := Int.gcd (g : ℤ) (v 2)
    have hh1 : (h : ℤ) = 1 := by
      have hu : IsUnit (h : ℤ) := hprim (h : ℤ)
        (dvd_trans (Int.gcd_dvd_left (g : ℤ) (v 2)) ⟨a, ha⟩)
        (dvd_trans (Int.gcd_dvd_left (g : ℤ) (v 2)) ⟨b, hb⟩)
        (Int.gcd_dvd_right (g : ℤ) (v 2))
      rcases Int.isUnit_iff.mp hu with h1 | h1
      · exact h1
      · omega
    set r : ℤ := Int.gcdA (g : ℤ) (v 2)
    set s : ℤ := Int.gcdB (g : ℤ) (v 2)
    have hrs : (g : ℤ) * r + v 2 * s = 1 := by
      have hbez : (h : ℤ) = (g : ℤ) * r + v 2 * s := Int.gcd_eq_gcd_ab (g : ℤ) (v 2)
      linarith
    refine ⟨Matrix.of ![![v 0, -y, -s * a], ![v 1, x, -s * b], ![v 2, 0, r]], ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]
      nlinarith
    · intro i; fin_cases i <;> simp

private lemma reduce_binary_det_one :
    ∀ n : ℕ, ∀ A B C : ℤ, A.toNat = n → 0 < A → A * C - B ^ 2 = 1 →
      ∃ S : Matrix (Fin 2) (Fin 2) ℤ,
        S.det = 1 ∧ Sᵀ * Matrix.of ![![A, B], ![B, C]] * S = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B C hn hA hdet
    by_cases hA1 : A = 1
    · subst hA1
      refine ⟨Matrix.of ![![1, -B], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; try nlinarith)
    · have hA2 : 2 ≤ A := by omega
      set q : ℤ := (2 * B + A) / (2 * A)
      have hq_lo : 2 * A * q ≤ 2 * B + A := Int.mul_ediv_self_le (by omega)
      have hq_hi : 2 * B + A < 2 * A * (q + 1) := by
        have hrem : (2 * B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ (by omega)
        have hdiv : 2 * A * q + (2 * B + A) % (2 * A) = 2 * B + A :=
          Int.mul_ediv_add_emod (2 * B + A) (2 * A)
        linarith
      set B' : ℤ := B - q * A
      set C' : ℤ := C - 2 * q * B + q ^ 2 * A
      have hB'_bound : (2 * B') ^ 2 ≤ A ^ 2 := by nlinarith
      have hdet' : C' * A - (-B') ^ 2 = 1 := by
        dsimp [B', C']; nlinarith
      have hC'_pos : 0 < C' := by nlinarith
      have hC'_lt : C' < A := by nlinarith
      have hC'_nat : C'.toNat < n := by omega
      obtain ⟨S₂, hS₂det, hS₂eq⟩ := ih C'.toNat hC'_nat C' (-B') A rfl hC'_pos hdet'
      let S₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-q, -1], ![1, 0]]
      have hS₁det : S₁.det = 1 := by rw [Matrix.det_fin_two]; dsimp [S₁]; ring
      have hS₁eq :
          S₁ᵀ * Matrix.of ![![A, B], ![B, C]] * S₁ = Matrix.of ![![C', -B'], ![-B', A]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [S₁, B', C', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      refine ⟨S₁ * S₂, by rw [Matrix.det_mul, hS₁det, hS₂det, mul_one], ?_⟩
      calc (S₁ * S₂)ᵀ * Matrix.of ![![A, B], ![B, C]] * (S₁ * S₂)
        _ = S₂ᵀ * (S₁ᵀ * Matrix.of ![![A, B], ![B, C]] * S₁) * S₂ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = S₂ᵀ * Matrix.of ![![C', -B'], ![-B', A]] * S₂ := by rw [hS₁eq]
        _ = 1 := hS₂eq

private lemma det_one_adjugate_three_squares (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hSymm : M.IsSymm) (hDet : M.det = 1)
    (h00 : 0 < M 0 0) (h2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    ∃ x y z : ℕ, (M 0 0 * M 1 1 - M 0 1 ^ 2) = (x ^ 2 + y ^ 2 + z ^ 2 : ℕ) := by
  obtain ⟨v, _, hv1⟩ := minkowski_det_one_vec3 M hSymm hDet h00 h2
  have hprim : ∀ d : ℤ, d ∣ v 0 → d ∣ v 1 → d ∣ v 2 → IsUnit d := by
    intro d h0 h1 h2'
    have hd : d ∣ dotProduct v (M.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _))
        (dvd_mul_of_dvd_left h2' _)
    rw [hv1] at hd
    exact isUnit_of_dvd_one hd
  obtain ⟨Q, hQdet, hQcol⟩ := extend_primitive_vec3 v hprim
  let M₁ : Matrix (Fin 3) (Fin 3) ℤ := Qᵀ * M * Q
  have hM₁Symm : M₁.IsSymm := by
    dsimp [M₁, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSymm.eq, Matrix.mul_assoc]
  have hM₁Det : M₁.det = 1 := by
    simp [M₁, Matrix.det_mul, Matrix.det_transpose, hQdet, hDet]
  have hM₁00 : M₁ 0 0 = 1 := by
    have h1 : M₁ 0 0 = dotProduct v (M.mulVec v) := by
      simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Matrix.mulVec, Fin.sum_univ_three, hQcol]
      ring
    rw [h1, hv1]
  let R : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![1, -M₁ 0 1, -M₁ 0 2], ![0, 1, 0], ![0, 0, 1]]
  have hRdet : R.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  let M₂ : Matrix (Fin 3) (Fin 3) ℤ := Rᵀ * M₁ * R
  have hM₂Symm : M₂.IsSymm := by
    simp only [M₂, M₁, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSymm.eq, Matrix.mul_assoc]
  have hM₂Det : M₂.det = 1 := by
    simp [M₂, Matrix.det_mul, Matrix.det_transpose, hRdet, hM₁Det]
  have hM₂00 : M₂ 0 0 = 1 := by
    simp only [M₂, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [hM₁00]
  have hM₂01 : M₂ 0 1 = 0 := by
    simp only [M₂, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hM₁00]
    ring
  have hM₂02 : M₂ 0 2 = 0 := by
    simp only [M₂, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hM₁00]
    ring
  have hM₂10 : M₂ 1 0 = 0 := by
    have h : M₂ 1 0 = M₂ 0 1 := congr_fun (congr_fun hM₂Symm 0) 1
    rw [h, hM₂01]
  have hM₂20 : M₂ 2 0 = 0 := by
    have h : M₂ 2 0 = M₂ 0 2 := congr_fun (congr_fun hM₂Symm 0) 2
    rw [h, hM₂02]
  have hM₂21 : M₂ 2 1 = M₂ 1 2 := congr_fun (congr_fun hM₂Symm 1) 2
  have hbin_det : M₂ 1 1 * M₂ 2 2 - M₂ 1 2 ^ 2 = 1 := by
    rw [Matrix.det_fin_three, hM₂00, hM₂01, hM₂02, hM₂10, hM₂20, hM₂21] at hM₂Det
    linarith
  have hM₂11_pos : 0 < M₂ 1 1 := by
    let w : Fin 3 → ℤ := (Q * R).mulVec ![0, 1, 0]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hdetQR : (Q * R).det = 1 := by rw [Matrix.det_mul, hQdet, hRdet, mul_one]
      have hinv : (Q * R).adjugate * (Q * R) = 1 := by
        rw [Matrix.adjugate_mul, hdetQR, one_smul]
      have h1 : (![0, 1, 0] : Fin 3 → ℤ) = 0 := by
        calc (![0, 1, 0] : Fin 3 → ℤ) = ((1 : Matrix (Fin 3) (Fin 3) ℤ)).mulVec ![0, 1, 0] := by simp
          _ = ((Q * R).adjugate * (Q * R)).mulVec ![0, 1, 0] := by rw [hinv]
          _ = (Q * R).adjugate.mulVec w := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hw0, Matrix.mulVec_zero]
      have h2 := congr_fun h1 1
      norm_num at h2
    have hpos := pos_def_of_sylvester M hSymm hDet h00 h2 w hw_ne
    have heq : dotProduct w (M.mulVec w) = M₂ 1 1 := by
      have hM₂_eq : M₂ = (Q * R)ᵀ * M * (Q * R) := by
        simp [M₂, M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      calc dotProduct w (M.mulVec w)
        _ = dotProduct (![0, 1, 0] : Fin 3 → ℤ) (((Q * R)ᵀ * M * (Q * R)).mulVec ![0, 1, 0]) := by
            simp only [w, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
        _ = dotProduct (![0, 1, 0] : Fin 3 → ℤ) (M₂.mulVec ![0, 1, 0]) := by rw [← hM₂_eq]
        _ = M₂ 1 1 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    linarith
  obtain ⟨S, hSdet, hSeq⟩ :=
    reduce_binary_det_one (M₂ 1 1).toNat (M₂ 1 1) (M₂ 1 2) (M₂ 2 2) rfl hM₂11_pos hbin_det
  let T : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![1, 0, 0], ![0, S 0 0, S 0 1], ![0, S 1 0, S 1 1]]
  have hTdet : T.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Matrix.det_fin_two] at hSdet
    linarith
  have hTeq : Tᵀ * M₂ * T = 1 := by
    ext i j
    have hS00 : (Sᵀ * Matrix.of ![![M₂ 1 1, M₂ 1 2], ![M₂ 1 2, M₂ 2 2]] * S) 0 0 = 1 := by
      rw [hSeq]; rfl
    have hS01 : (Sᵀ * Matrix.of ![![M₂ 1 1, M₂ 1 2], ![M₂ 1 2, M₂ 2 2]] * S) 0 1 = 0 := by
      rw [hSeq]; rfl
    have hS10 : (Sᵀ * Matrix.of ![![M₂ 1 1, M₂ 1 2], ![M₂ 1 2, M₂ 2 2]] * S) 1 0 = 0 := by
      rw [hSeq]; rfl
    have hS11 : (Sᵀ * Matrix.of ![![M₂ 1 1, M₂ 1 2], ![M₂ 1 2, M₂ 2 2]] * S) 1 1 = 1 := by
      rw [hSeq]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hS00 hS01 hS10 hS11
    fin_cases i <;> fin_cases j <;>
      (simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, hM₂00, hM₂01, hM₂02,
        hM₂10, hM₂20, hM₂21]
       try norm_num
       try exact hS00
       try exact hS01
       try exact hS10
       try exact hS11)
  let U : Matrix (Fin 3) (Fin 3) ℤ := Q * R * T
  have hUdet : U.det = 1 := by
    simp [U, Matrix.det_mul, hQdet, hRdet, hTdet]
  have hUeq : Uᵀ * M * U = 1 := by
    calc Uᵀ * M * U = Tᵀ * (Rᵀ * (Qᵀ * M * Q) * R) * T := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Tᵀ * M₂ * T := rfl
      _ = 1 := hTeq
  have hMadj : M.adjugate = U * Uᵀ := by
    have h1 : (U * Uᵀ) * M * U = U := by
      calc (U * Uᵀ) * M * U = U * (Uᵀ * M * U) := by simp only [Matrix.mul_assoc]
        _ = U := by rw [hUeq, Matrix.mul_one]
    have h2 : (U * Uᵀ) * M = 1 := by
      calc (U * Uᵀ) * M = ((U * Uᵀ) * M) * (U * U.adjugate) := by
            rw [Matrix.mul_adjugate, hUdet, one_smul, Matrix.mul_one]
        _ = ((U * Uᵀ) * M * U) * U.adjugate := by rw [← Matrix.mul_assoc]
        _ = U * U.adjugate := by rw [h1]
        _ = 1 := by rw [Matrix.mul_adjugate, hUdet, one_smul]
    calc M.adjugate = 1 * M.adjugate := (Matrix.one_mul _).symm
      _ = ((U * Uᵀ) * M) * M.adjugate := by rw [h2]
      _ = (U * Uᵀ) * (M * M.adjugate) := by rw [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [Matrix.mul_adjugate, hDet, one_smul, Matrix.mul_one]
  have h22 : M.adjugate 2 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have hM10 : M 1 0 = M 0 1 := congr_fun (congr_fun hSymm 0) 1
    rw [Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hM10]
    ring
  have hsq : M 0 0 * M 1 1 - M 0 1 ^ 2 = U 2 0 ^ 2 + U 2 1 ^ 2 + U 2 2 ^ 2 := by
    have h := congr_fun (congr_fun hMadj 2) 2
    rw [h22] at h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq] using h
  refine ⟨(U 2 0).natAbs, (U 2 1).natAbs, (U 2 2).natAbs, ?_⟩
  push_cast
  rw [sq_abs, sq_abs, sq_abs]
  exact hsq

/-! ### Part 3: Ankeny-Dirichlet construction of a unimodular ternary form -/

private lemma exists_sq_add_dvd_of_jacobi_eq_one {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hpa : a < p) (hjac : jacobiSym (-(a : ℤ)) p = 1) :
    ∃ d : ℤ, (p : ℤ) ∣ d ^ 2 + (a : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-(a : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hjac
  have hne : ((-(a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg, Int.natCast_dvd_natCast] at h0
    exact Nat.not_le.mpr hpa (Nat.le_of_dvd ha h0)
  have hsq : IsSquare ((-(a : ℤ) : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hne).mp hleg
  rcases hsq with ⟨r, hr⟩
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  simp

private lemma jacobiSym_modEq_neg_one {m k : ℕ} (hm : 0 < m) (hmod : k ≡ m - 1 [MOD m]) :
    jacobiSym (k : ℤ) m = jacobiSym (-1) m := by
  rw [jacobiSym.mod_left (k : ℤ) m, jacobiSym.mod_left (-1 : ℤ) m]
  congr 1
  have h1 : k % m = (m - 1) % m := hmod
  have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : ((k : ℤ) % (m : ℤ)) = ((k % m : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [h3, h1, h2]
  have h4 : ((-1 : ℤ) % (m : ℤ)) = (m : ℤ) - 1 := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hlt : (m : ℤ) - 1 < (m : ℤ) := by omega
    have hnn : 0 ≤ (m : ℤ) - 1 := by omega
    have hmod' : (-1 : ℤ) = (m : ℤ) * (-1) + ((m : ℤ) - 1) := by ring
    rw [hmod', Int.mul_add_emod_self_left, Int.emod_eq_of_lt hnn hlt]
  rw [h4]
  omega

private lemma exists_form_mod4_eq1 {a : ℕ} (ha : 0 < a) (hmod : a % 4 = 1) :
    ∃ b c d t : ℤ, 0 < b ∧ b * c - d ^ 2 = (a : ℤ) ∧ (a : ℤ) * t - b = 1 := by
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hcop_a4 : a.Coprime 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_right.mpr ha_odd).pow_right 2
  obtain ⟨u, hu_a, hu_4⟩ := Nat.chineseRemainder hcop_a4 (a - 1) 1
  have hu_cop : u.Coprime (4 * a) := by
    have h1 : u.Coprime 4 := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hu_4]
      norm_num
    have h2 : u.Coprime a := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hu_a]
      have h3 : (a - 1).Coprime a := by
        have := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (a - 1))
        simpa [Nat.sub_add_cancel ha] using this
      exact h3
    exact h1.mul_right h2
  obtain ⟨p, hpa, hp, hpu⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a (q := 4 * a) (a := u) (by omega) hu_cop
  have hp_mod4 : p % 4 = 1 := by
    have h1 : p ≡ 1 [MOD 4] := (hpu.of_dvd (dvd_mul_right 4 a)).trans hu_4
    simpa [Nat.ModEq] using h1
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_moda : p ≡ a - 1 [MOD a] := (hpu.of_dvd (dvd_mul_left a 4)).trans hu_a
  have hjac : jacobiSym (-(a : ℤ)) p = 1 := by
    rw [show -(a : ℤ) = (-1) * (a : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four p, hp_mod4,
      jacobiSym.quadratic_reciprocity ha_odd hp_odd]
    have heven : Even (a / 2 * (p / 2)) :=
      (Nat.even_iff.mpr (by omega : a / 2 % 2 = 0)).mul_right _
    rw [heven.neg_one_pow, one_mul, jacobiSym_modEq_neg_one ha hp_moda,
      jacobiSym.at_neg_one ha_odd, ZMod.χ₄_nat_mod_four a, hmod]
    decide
  obtain ⟨d, hd⟩ := exists_sq_add_dvd_of_jacobi_eq_one ha hp hpa hjac
  rcases hd with ⟨c, hc⟩
  have ha_dvd : a ∣ p + 1 := by
    have h1 : p % a = a - 1 := by
      have h2 : p % a = (a - 1) % a := hp_moda
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨p / a + 1, ?_⟩
    have hdiv := Nat.div_add_mod p a
    rw [mul_add, mul_one]
    omega
  rcases ha_dvd with ⟨t, ht⟩
  refine ⟨(p : ℤ), c, d, (t : ℤ), by exact_mod_cast hp.pos, by linarith, ?_⟩
  have htZ : (p : ℤ) + 1 = (a : ℤ) * (t : ℤ) := by exact_mod_cast ht
  linarith

private lemma exists_form_mod8_eq3 {a : ℕ} (ha : 0 < a) (hmod : a % 8 = 3) :
    ∃ b c d t : ℤ, 0 < b ∧ b * c - d ^ 2 = (a : ℤ) ∧ (a : ℤ) * t - b = 1 := by
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  set u : ℕ := (a - 1) / 2
  have hu2 : 2 * u + 1 = a := by omega
  have hu_cop : u.Coprime a := by
    refine Nat.coprime_of_dvd' fun q hq hqu hqa => ?_
    have h1 : q ∣ 1 := by
      have h2 : q ∣ 2 * u := dvd_mul_of_dvd_right hqu 2
      have h3 : q ∣ 2 * u + 1 := hu2 ▸ hqa
      exact (Nat.dvd_add_right h2).mp h3
    exact absurd (Nat.le_of_dvd one_pos h1) (by have := hq.two_le; omega)
  obtain ⟨p, hpa, hp, hpu⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a (q := a) (a := u) (by omega) hu_cop
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2p_moda : 2 * p ≡ a - 1 [MOD a] := by
    have h1 : 2 * p ≡ 2 * u [MOD a] := hpu.mul_left 2
    rwa [show 2 * u = a - 1 by omega] at h1
  have hpa_jac : jacobiSym (p : ℤ) a = 1 := by
    have h1 : jacobiSym 2 a * jacobiSym (p : ℤ) a = jacobiSym (-1) a := by
      rw [← jacobiSym.mul_left, show (2 : ℤ) * (p : ℤ) = ((2 * p : ℕ) : ℤ) by push_cast; rfl,
        jacobiSym_modEq_neg_one ha h2p_moda]
    have h2 : jacobiSym 2 a = -1 := by
      rw [jacobiSym.at_two ha_odd, ZMod.χ₈_nat_mod_eight, hmod]; decide
    have h3 : jacobiSym (-1) a = -1 := by
      rw [jacobiSym.at_neg_one ha_odd, ZMod.χ₄_nat_mod_four, show a % 4 = 3 by omega]; decide
    rw [h2, h3] at h1
    linarith
  have hjac : jacobiSym (-(a : ℤ)) p = 1 := by
    rw [show -(a : ℤ) = (-1) * (a : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four,
      jacobiSym.quadratic_reciprocity ha_odd hp_odd, hpa_jac, mul_one]
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp_odd with ⟨k, hk⟩; omega
    rcases hp4 with hp1 | hp3
    · have heven : Even (a / 2 * (p / 2)) :=
        (Nat.even_iff.mpr (by omega : p / 2 % 2 = 0)).mul_left _
      rw [hp1, heven.neg_one_pow]; decide
    · have hodd : Odd (a / 2 * (p / 2)) :=
        (Nat.odd_iff.mpr (by omega : a / 2 % 2 = 1)).mul
          (Nat.odd_iff.mpr (by omega : p / 2 % 2 = 1))
      rw [hp3, hodd.neg_one_pow]; decide
  obtain ⟨d₀, hd₀⟩ := exists_sq_add_dvd_of_jacobi_eq_one ha hp hpa hjac
  let d : ℤ := if d₀ % 2 = 0 then d₀ + (p : ℤ) else d₀
  have hp_dvd : (p : ℤ) ∣ d ^ 2 + (a : ℤ) := by
    by_cases hpar : d₀ % 2 = 0
    · dsimp [d]; rw [if_pos hpar]
      have : (d₀ + (p : ℤ)) ^ 2 + (a : ℤ) = (d₀ ^ 2 + (a : ℤ)) + (p : ℤ) * (2 * d₀ + (p : ℤ)) := by
        ring
      rw [this]
      exact dvd_add hd₀ (dvd_mul_right _ _)
    · dsimp [d]; rw [if_neg hpar]; exact hd₀
  have h2_dvd : (2 : ℤ) ∣ d ^ 2 + (a : ℤ) := by
    have hd_odd : d % 2 = 1 := by
      by_cases hpar : d₀ % 2 = 0
      · dsimp [d]; rw [if_pos hpar]
        have hp_rem : (p : ℤ) % 2 = 1 := by
          rcases hp_odd with ⟨k, hk⟩; omega
        omega
      · dsimp [d]; rw [if_neg hpar]; omega
    have ha_rem : (a : ℤ) % 2 = 1 := by omega
    refine ⟨(d ^ 2 + (a : ℤ)) / 2, ?_⟩
    have hsq : d ^ 2 % 2 = 1 := by
      rw [sq, Int.mul_emod, hd_odd]; norm_num
    omega
  have h2p_dvd : (2 * (p : ℤ)) ∣ d ^ 2 + (a : ℤ) := by
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      rcases hp_odd with ⟨k, hk⟩
      exact ⟨-(k : ℤ), 1, by push_cast [hk]; ring⟩
    exact hcop.mul_dvd h2_dvd hp_dvd
  rcases h2p_dvd with ⟨c, hc⟩
  have ha_dvd : a ∣ 2 * p + 1 := by
    have h1 : (2 * p) % a = a - 1 := by
      have h2 : (2 * p) % a = (a - 1) % a := h2p_moda
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨(2 * p) / a + 1, ?_⟩
    have hdiv := Nat.div_add_mod (2 * p) a
    rw [mul_add, mul_one]
    omega
  rcases ha_dvd with ⟨t, ht⟩
  refine ⟨2 * (p : ℤ), c, d, (t : ℤ), by have := hp.pos; omega, by linarith, ?_⟩
  have htZ : 2 * (p : ℤ) + 1 = (a : ℤ) * (t : ℤ) := by exact_mod_cast ht
  linarith

private lemma exists_form_even_mod4_ne0 {a : ℕ} (ha : 0 < a) (hmod2 : a % 2 = 0)
    (hmod4 : a % 4 ≠ 0) :
    ∃ b c d t : ℤ, 0 < b ∧ b * c - d ^ 2 = (a : ℤ) ∧ (a : ℤ) * t - b = 1 := by
  set a' : ℕ := a / 2
  have ha_eq : a = 2 * a' := by omega
  have ha'_pos : 0 < a' := by omega
  have ha'_odd : Odd a' := Nat.odd_iff.mpr (by omega)
  have hcop_a8 : a'.Coprime 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (Nat.coprime_two_right.mpr ha'_odd).pow_right 3
  set r8 : ℕ := if a' % 4 = 1 then 1 else 3
  obtain ⟨u, hu_a', hu_8⟩ := Nat.chineseRemainder hcop_a8 (a' - 1) r8
  have hu_cop : u.Coprime (8 * a') := by
    have h1 : u.Coprime 8 := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hu_8]
      dsimp [r8]
      split_ifs <;> norm_num
    have h2 : u.Coprime a' := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hu_a']
      have := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (a' - 1))
      simpa [Nat.sub_add_cancel ha'_pos] using this
    exact h1.mul_right h2
  obtain ⟨p, hpa, hp, hpu⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a (q := 8 * a') (a := u) (by omega) hu_cop
  have hp_mod8 : p % 8 = r8 := by
    have h1 : p ≡ r8 [MOD 8] := (hpu.of_dvd (dvd_mul_right 8 a')).trans hu_8
    have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] using h1
  have hp_odd : Odd p := by
    apply Nat.odd_iff.mpr
    dsimp [r8] at hp_mod8
    split_ifs at hp_mod8 <;> omega
  have hp_moda' : p ≡ a' - 1 [MOD a'] := (hpu.of_dvd (dvd_mul_left a' 8)).trans hu_a'
  have hjac : jacobiSym (-(a : ℤ)) p = 1 := by
    have hsplit : -(a : ℤ) = (-1) * 2 * (a' : ℤ) := by
      rw [ha_eq]; push_cast; ring
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd,
      ZMod.χ₄_nat_mod_four p, ZMod.χ₈_nat_mod_eight p,
      jacobiSym.quadratic_reciprocity ha'_odd hp_odd,
      jacobiSym_modEq_neg_one ha'_pos hp_moda',
      jacobiSym.at_neg_one ha'_odd, ZMod.χ₄_nat_mod_four a']
    have ha'4 : a' % 4 = 1 ∨ a' % 4 = 3 := by omega
    rcases ha'4 with h1 | h3
    · have hp8 : p % 8 = 1 := by simpa [r8, h1] using hp_mod8
      have hp4 : p % 4 = 1 := by omega
      have heven : Even (a' / 2 * (p / 2)) :=
        (Nat.even_iff.mpr (by omega : a' / 2 % 2 = 0)).mul_right _
      rw [h1, hp8, hp4, heven.neg_one_pow]
      decide
    · have hp8 : p % 8 = 3 := by
        have hne : a' % 4 ≠ 1 := by omega
        simpa [r8, hne] using hp_mod8
      have hp4 : p % 4 = 3 := by omega
      have hodd : Odd (a' / 2 * (p / 2)) :=
        (Nat.odd_iff.mpr (by omega : a' / 2 % 2 = 1)).mul
          (Nat.odd_iff.mpr (by omega : p / 2 % 2 = 1))
      rw [h3, hp8, hp4, hodd.neg_one_pow]
      decide
  obtain ⟨d, hd⟩ := exists_sq_add_dvd_of_jacobi_eq_one ha hp hpa hjac
  rcases hd with ⟨c, hc⟩
  have ha_dvd : a ∣ p + 1 := by
    have ha'_dvd : a' ∣ p + 1 := by
      have h1 : p % a' = a' - 1 := by
        have h2 : p % a' = (a' - 1) % a' := hp_moda'
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      refine ⟨p / a' + 1, ?_⟩
      have hdiv := Nat.div_add_mod p a'
      rw [mul_add, mul_one]
      omega
    have h2_dvd : 2 ∣ p + 1 := by
      rcases hp_odd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    rw [ha_eq]
    exact (Nat.coprime_two_left.mpr ha'_odd).mul_dvd_of_dvd_of_dvd h2_dvd ha'_dvd
  rcases ha_dvd with ⟨t, ht⟩
  refine ⟨(p : ℤ), c, d, (t : ℤ), by exact_mod_cast hp.pos, by linarith, ?_⟩
  have htZ : (p : ℤ) + 1 = (a : ℤ) * (t : ℤ) := by exact_mod_cast ht
  linarith

private lemma three_squares_of_not_four_dvd_not_seven_mod_eight {a : ℕ}
    (ha : 0 < a) (h4 : a % 4 ≠ 0) (h8 : a % 8 ≠ 7) :
    ∃ x y z : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 := by
  have hform : ∃ b c d t : ℤ, 0 < b ∧ b * c - d ^ 2 = (a : ℤ) ∧ (a : ℤ) * t - b = 1 := by
    by_cases hodd : a % 2 = 1
    · by_cases hm4 : a % 4 = 1
      · exact exists_form_mod4_eq1 ha hm4
      · exact exists_form_mod8_eq3 ha (by omega)
    · exact exists_form_even_mod4_ne0 ha (by omega) h4
  rcases hform with ⟨b, c, d, t, hb, hbc, hat⟩
  let M : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![b, d, 0], ![d, c, 1], ![0, 1, t]]
  have hSymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hDet : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith
  have h00 : 0 < M 0 0 := by simpa [M] using hb
  have h2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have hval : M 0 0 * M 1 1 - M 0 1 ^ 2 = (a : ℤ) := by simpa [M] using hbc
    rw [hval]
    exact_mod_cast ha
  obtain ⟨x, y, z, hxyz⟩ := det_one_adjugate_three_squares M hSymm hDet h00 h2
  have hval : M 0 0 * M 1 1 - M 0 1 ^ 2 = (a : ℤ) := by simpa [M] using hbc
  rw [hval] at hxyz
  refine ⟨x, y, z, ?_⟩
  exact_mod_cast hxyz

end OMA.P_mo_302507_R3_H2

theorem OMA.solution : OMA.R_mo_302507_R3.H2 := by
  intro a hsqf hmod8
  have ha_pos : 0 < a := Nat.pos_of_ne_zero hsqf.ne_zero
  have h4 : a % 4 ≠ 0 := by
    intro h0
    have hdvd : 2 * 2 ∣ a := by omega
    have hu : IsUnit (2 : ℕ) := hsqf 2 hdvd
    exact absurd hu (by decide)
  exact OMA.P_mo_302507_R3_H2.three_squares_of_not_four_dvd_not_seven_mod_eight ha_pos h4 hmod8
