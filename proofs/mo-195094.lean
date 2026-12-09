import OMAStatements.S_mo_195094

open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace OMA_195094

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-! ### Section 1: Basic SL(2, ℝ) matrix helpers and isometry on `ℍ` -/

lemma sl2_det (g : SL2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma sl2_trace (g : SL2) : Matrix.trace g.1 = g.1 0 0 + g.1 1 1 := by
  rw [Matrix.trace_fin_two]

noncomputable def mkSL2 (a b c d : ℝ) (h : a * d - b * c = 1) : SL2 :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; simpa using h⟩

@[simp] lemma mkSL2_00 (a b c d : ℝ) (h : a * d - b * c = 1) : (mkSL2 a b c d h).1 0 0 = a := rfl
@[simp] lemma mkSL2_01 (a b c d : ℝ) (h : a * d - b * c = 1) : (mkSL2 a b c d h).1 0 1 = b := rfl
@[simp] lemma mkSL2_10 (a b c d : ℝ) (h : a * d - b * c = 1) : (mkSL2 a b c d h).1 1 0 = c := rfl
@[simp] lemma mkSL2_11 (a b c d : ℝ) (h : a * d - b * c = 1) : (mkSL2 a b c d h).1 1 1 = d := rfl

lemma sl2_ext {a b : SL2} (h00 : a.1 0 0 = b.1 0 0) (h01 : a.1 0 1 = b.1 0 1)
    (h10 : a.1 1 0 = b.1 1 0) (h11 : a.1 1 1 = b.1 1 1) : a = b := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

@[simp] lemma sl2_mul_entry (a b : SL2) (i j : Fin 2) :
    (a * b).1 i j = a.1 i 0 * b.1 0 j + a.1 i 1 * b.1 1 j := by
  change (a.1 * b.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma sl2_one_00 : (1 : SL2).1 0 0 = 1 := rfl
@[simp] lemma sl2_one_01 : (1 : SL2).1 0 1 = 0 := rfl
@[simp] lemma sl2_one_10 : (1 : SL2).1 1 0 = 0 := rfl
@[simp] lemma sl2_one_11 : (1 : SL2).1 1 1 = 1 := rfl

@[simp] lemma sl2_neg_entry (a : SL2) (i j : Fin 2) : (-a).1 i j = -a.1 i j := rfl

lemma sl2_inv_eq (g : SL2) :
    g⁻¹ = mkSL2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0) (by linarith [sl2_det g]) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply sl2_ext <;> simp [sl2_mul_entry]
  · linarith [sl2_det g]
  · ring
  · ring
  · linarith [sl2_det g]

@[simp] lemma sl2_inv_00 (g : SL2) : g⁻¹.1 0 0 = g.1 1 1 := by rw [sl2_inv_eq]; rfl
@[simp] lemma sl2_inv_01 (g : SL2) : g⁻¹.1 0 1 = -g.1 0 1 := by rw [sl2_inv_eq]; rfl
@[simp] lemma sl2_inv_10 (g : SL2) : g⁻¹.1 1 0 = -g.1 1 0 := by rw [sl2_inv_eq]; rfl
@[simp] lemma sl2_inv_11 (g : SL2) : g⁻¹.1 1 1 = g.1 0 0 := by rw [sl2_inv_eq]; rfl

lemma sl2_denom_ne_zero (g : SL2) (z : ℍ) :
    (g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ) ≠ 0 := by
  intro h
  have him : g.1 1 0 * z.im = 0 := by
    have := congrArg Complex.im h
    simpa [Complex.add_im, Complex.mul_im] using this
  have hc : g.1 1 0 = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt z.im_pos)
  have hd : g.1 1 1 = 0 := by
    have := congrArg Complex.re h
    simpa [hc, Complex.add_re, Complex.mul_re] using this
  have hdet := sl2_det g
  rw [hc, hd] at hdet
  norm_num at hdet

lemma sl2_smul_coe (g : SL2) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      ((g.1 0 0 : ℂ) * (z : ℂ) + (g.1 0 1 : ℂ)) /
      ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  rfl

lemma sl2_smul_im (g : SL2) (z : ℍ) :
    (g • z).im = z.im / Complex.normSq ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) := by
  have hcoe := sl2_smul_coe g z
  have hdet := sl2_det g
  have h1 : (g • z).im = (((g.1 0 0 : ℂ) * (z : ℂ) + (g.1 0 1 : ℂ)) /
      ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ))).im := by
    rw [← hcoe]; rfl
  rw [h1, Complex.div_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [← sub_div]
  change (g.1 0 0 * z.im * (g.1 1 0 * z.re + g.1 1 1) -
      (g.1 0 0 * z.re + g.1 0 1) * (g.1 1 0 * z.im)) /
      Complex.normSq ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) = _
  have hnum : (g.1 0 0 * z.im) * (g.1 1 0 * z.re + g.1 1 1) -
      (g.1 0 0 * z.re + g.1 0 1) * (g.1 1 0 * z.im) = z.im := by
    calc (g.1 0 0 * z.im) * (g.1 1 0 * z.re + g.1 1 1) -
          (g.1 0 0 * z.re + g.1 0 1) * (g.1 1 0 * z.im)
        = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * z.im := by ring
      _ = 1 * z.im := by rw [hdet]
      _ = z.im := one_mul _
  rw [hnum]

lemma sl2_dist_smul (g : SL2) (z w : ℍ) : dist (g • z) (g • w) = dist z w := by
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
  congr 2
  have hdz := sl2_denom_ne_zero g z
  have hdw := sl2_denom_ne_zero g w
  have hdiff : ((g • z : ℍ) : ℂ) - ((g • w : ℍ) : ℂ) =
      ((z : ℂ) - (w : ℂ)) /
      (((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) *
       ((g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ))) := by
    rw [sl2_smul_coe, sl2_smul_coe, div_sub_div _ _ hdz hdw]
    congr 1
    have hdet : (g.1 0 0 : ℂ) * (g.1 1 1 : ℂ) - (g.1 0 1 : ℂ) * (g.1 1 0 : ℂ) = 1 := by
      exact_mod_cast sl2_det g
    linear_combination ((z : ℂ) - (w : ℂ)) * hdet
  rw [Complex.dist_eq, Complex.dist_eq, hdiff, norm_div, norm_mul, sl2_smul_im, sl2_smul_im]
  have hnsz : Complex.normSq ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) =
      ‖(g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hnsw : Complex.normSq ((g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)) =
      ‖(g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [hnsz, hnsw]
  have hnz : 0 < ‖(g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)‖ := norm_pos_iff.mpr hdz
  have hnw : 0 < ‖(g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)‖ := norm_pos_iff.mpr hdw
  have hsqrt : Real.sqrt (z.im / ‖(g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)‖ ^ 2 *
      (w.im / ‖(g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)‖ ^ 2)) =
      Real.sqrt (z.im * w.im) /
      (‖(g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)‖ * ‖(g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)‖) := by
    rw [div_mul_div_comm, ← mul_pow, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  set A := ‖(g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)‖ * ‖(g.1 1 0 : ℂ) * (w : ℂ) + (g.1 1 1 : ℂ)‖
  have hA : A ≠ 0 := mul_ne_zero (ne_of_gt hnz) (ne_of_gt hnw)
  have hden0 : Real.sqrt (z.im * w.im) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos))
  field_simp [hA, hden0]

lemma sl2_neg_smul (g : SL2) (z : ℍ) : (-g) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, sl2_smul_coe]
  have h00 : (-g).1 0 0 = -g.1 0 0 := rfl
  have h01 : (-g).1 0 1 = -g.1 0 1 := rfl
  have h10 : (-g).1 1 0 = -g.1 1 0 := rfl
  have h11 : (-g).1 1 1 = -g.1 1 1 := rfl
  rw [h00, h01, h10, h11]
  push_cast
  have hdz := sl2_denom_ne_zero g z
  have hdz' : -(g.1 1 0 : ℂ) * (z : ℂ) + -(g.1 1 1 : ℂ) ≠ 0 := by
    intro h; apply hdz; linear_combination -h
  rw [div_eq_div_iff hdz' hdz]
  ring

lemma sl2_axis_neg (g : SL2) : OMA.S_mo_195094.axis (-g) = OMA.S_mo_195094.axis g := by
  ext z; simp [OMA.S_mo_195094.axis, sl2_neg_smul]

lemma sl2_axis_inv (g : SL2) : OMA.S_mo_195094.axis g⁻¹ = OMA.S_mo_195094.axis g := by
  ext z
  simp only [OMA.S_mo_195094.axis, mem_ofPred_eq]
  have hdist : ∀ w : ℍ, dist w (g⁻¹ • w) = dist w (g • w) := by
    intro w
    calc dist w (g⁻¹ • w) = dist (g • w) (g • (g⁻¹ • w)) := (sl2_dist_smul g w (g⁻¹ • w)).symm
      _ = dist (g • w) w := by rw [smul_inv_smul]
      _ = dist w (g • w) := dist_comm _ _
  simp only [hdist]

lemma sl2_axis_conj (M g : SL2) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis (M * g * M⁻¹) ↔ M⁻¹ • z ∈ OMA.S_mo_195094.axis g := by
  simp only [OMA.S_mo_195094.axis, mem_ofPred_eq]
  have hkey : ∀ u : ℍ, dist u ((M * g * M⁻¹) • u) = dist (M⁻¹ • u) (g • (M⁻¹ • u)) := by
    intro u
    calc dist u ((M * g * M⁻¹) • u)
        = dist (M⁻¹ • u) (M⁻¹ • ((M * g * M⁻¹) • u)) := (sl2_dist_smul M⁻¹ _ _).symm
      _ = dist (M⁻¹ • u) (g • (M⁻¹ • u)) := by simp [mul_smul]
  constructor
  · intro h w
    have h1 := h (M • w)
    rw [hkey z, hkey (M • w), inv_smul_smul] at h1
    exact h1
  · intro h w
    rw [hkey z, hkey w]
    exact h (M⁻¹ • w)

lemma sl2_trace_conj (M g : SL2) : Matrix.trace (M * g * M⁻¹).1 = Matrix.trace g.1 := by
  have hm : (M * g * M⁻¹).1 = M.1 * g.1 * M⁻¹.1 := rfl
  rw [hm, Matrix.trace_mul_cycle, show M⁻¹.1 * M.1 = (M⁻¹ * M).1 from rfl, inv_mul_cancel]
  simp

/-! ### Section 2: Diagonal matrices, axis characterization, and conjugation of hyperbolics -/

noncomputable def diagSL2 (lam : ℝ) (h : lam ≠ 0) : SL2 :=
  mkSL2 lam 0 0 lam⁻¹ (by field_simp [h]; ring)

lemma diagSL2_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    diagSL2 a ha * diagSL2 b hb = diagSL2 (a * b) (mul_ne_zero ha hb) := by
  apply sl2_ext <;> simp [diagSL2, mul_inv_rev, mul_comm]

lemma diagSL2_inv (a : ℝ) (ha : a ≠ 0) :
    (diagSL2 a ha)⁻¹ = diagSL2 a⁻¹ (inv_ne_zero ha) := by
  apply sl2_ext <;> simp [diagSL2]

lemma diagSL2_pow (a : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (diagSL2 a ha) ^ n = diagSL2 (a ^ n) (pow_ne_zero n ha) := by
  induction n with
  | zero =>
    apply sl2_ext <;> simp [diagSL2]
  | succ n ih =>
    rw [pow_succ, ih, diagSL2_mul]
    apply sl2_ext <;> simp [diagSL2, pow_succ]

lemma diagSL2_zpow (a : ℝ) (ha : a ≠ 0) (k : ℤ) :
    (diagSL2 a ha) ^ k = diagSL2 (a ^ k) (zpow_ne_zero k ha) := by
  cases k with
  | ofNat n => simpa using diagSL2_pow a ha n
  | negSucc n =>
    rw [zpow_negSucc, diagSL2_pow, diagSL2_inv]
    apply sl2_ext <;> simp [diagSL2, zpow_negSucc]

lemma diagSL2_smul_coe (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    ((diagSL2 a ha • z : ℍ) : ℂ) = ((a ^ 2 : ℝ) : ℂ) * (z : ℂ) := by
  rw [sl2_smul_coe]
  simp only [diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, Complex.ofReal_zero,
    zero_mul, add_zero, zero_add]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [haC]

lemma diagSL2_smul_re (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    (diagSL2 a ha • z).re = a ^ 2 * z.re := by
  have h := congrArg Complex.re (diagSL2_smul_coe a ha z)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact h

lemma diagSL2_smul_im (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    (diagSL2 a ha • z).im = a ^ 2 * z.im := by
  have h := congrArg Complex.im (diagSL2_smul_coe a ha z)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
  exact h

lemma axis_diagSL2 {lam : ℝ} (hlam : 1 < lam) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis (diagSL2 lam (by positivity)) ↔ z.re = 0 := by
  have hlam0 : lam ≠ 0 := by positivity
  have hdisp : ∀ w : ℍ, dist w (diagSL2 lam hlam0 • w) =
      2 * Real.arsinh ((lam ^ 2 - 1) / (2 * lam) * Real.sqrt (1 + (w.re / w.im) ^ 2)) := by
    intro w
    rw [UpperHalfPlane.dist_eq, Complex.dist_eq, diagSL2_smul_coe, diagSL2_smul_im]
    congr 2
    have hsub : (w : ℂ) - ((lam ^ 2 : ℝ) : ℂ) * (w : ℂ) = (-((lam ^ 2 - 1 : ℝ)) : ℂ) * (w : ℂ) := by
      push_cast; ring
    rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by nlinarith : 0 < lam ^ 2 - 1)]
    have hw_norm : ‖(w : ℂ)‖ = w.im * Real.sqrt (1 + (w.re / w.im) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have him : 0 < w.im := w.im_pos
      have heq : w.re * w.re + w.im * w.im = w.im ^ 2 * (1 + (w.re / w.im) ^ 2) := by
        field_simp [ne_of_gt him]; ring
      change Real.sqrt (w.re * w.re + w.im * w.im) = _
      rw [heq, Real.sqrt_mul (sq_nonneg w.im), Real.sqrt_sq (le_of_lt him)]
    have hden : Real.sqrt (w.im * (lam ^ 2 * w.im)) = lam * w.im := by
      have : w.im * (lam ^ 2 * w.im) = (lam * w.im) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hw_norm, hden]
    have him : w.im ≠ 0 := ne_of_gt w.im_pos
    field_simp [hlam0, him]
  have hpos_c : 0 < (lam ^ 2 - 1) / (2 * lam) := by
    have : 0 < lam ^ 2 - 1 := by nlinarith
    positivity
  simp only [OMA.S_mo_195094.axis, mem_ofPred_eq, hdisp]
  constructor
  · intro h
    have hI := h UpperHalfPlane.I
    have h1 : (lam ^ 2 - 1) / (2 * lam) * Real.sqrt (1 + (z.re / z.im) ^ 2) ≤
        (lam ^ 2 - 1) / (2 * lam) * Real.sqrt (1 + (UpperHalfPlane.I.re / UpperHalfPlane.I.im) ^ 2) := by
      have hle : Real.arsinh ((lam ^ 2 - 1) / (2 * lam) * Real.sqrt (1 + (z.re / z.im) ^ 2)) ≤
          Real.arsinh ((lam ^ 2 - 1) / (2 * lam) *
            Real.sqrt (1 + (UpperHalfPlane.I.re / UpperHalfPlane.I.im) ^ 2)) := by linarith
      exact Real.arsinh_strictMono.le_iff_le.mp hle
    have h2 : Real.sqrt (1 + (z.re / z.im) ^ 2) ≤ 1 := by
      have hI_re : UpperHalfPlane.I.re = 0 := rfl
      rw [hI_re, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_one] at h1
      exact le_of_mul_le_mul_left h1 hpos_c
    have h3 : 1 + (z.re / z.im) ^ 2 ≤ 1 := by
      have := Real.sqrt_le_iff.mp h2
      simpa using this.2
    have h4 : (z.re / z.im) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h5 : z.re / z.im = 0 := sq_eq_zero_iff.mp h4
    exact (div_eq_zero_iff.mp h5).resolve_right (ne_of_gt z.im_pos)
  · intro hz w
    rw [hz, zero_div, zero_pow two_ne_zero, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.arsinh_strictMono.monotone ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (le_of_lt hpos_c)
    linarith [sq_nonneg (w.re / w.im)]

/-- Explicit characterization of `axis g` for any hyperbolic `g` with two distinct real fixed points `u < v`. -/
lemma axis_of_real_fixed_pts (g : SL2) {u v : ℝ} (huv : u < v)
    (hfix_u : g.1 1 0 * u ^ 2 + (g.1 1 1 - g.1 0 0) * u - g.1 0 1 = 0)
    (hfix_v : g.1 1 0 * v ^ 2 + (g.1 1 1 - g.1 0 0) * v - g.1 0 1 = 0)
    (htr : 2 < |Matrix.trace g.1|) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis g ↔ (z.re - u) * (z.re - v) + z.im ^ 2 = 0 := by
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hsq : Real.sqrt (v - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvu)
  let s := Real.sqrt (v - u)
  have hs2 : s ^ 2 = v - u := Real.sq_sqrt (le_of_lt hvu)
  let M : SL2 := mkSL2 (1 / s) (-v / s) (1 / s) (-u / s) (by
    have : (1 / s) * (-u / s) - (-v / s) * (1 / s) = (v - u) / s ^ 2 := by ring
    rw [this, hs2, div_self (ne_of_gt hvu)])
  let D : SL2 := M * g * M⁻¹
  have hD01 : D.1 0 1 = 0 := by
    dsimp only [D]; simp only [sl2_mul_entry, sl2_inv_01, sl2_inv_11, M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
    have heq : (1 / s * g.1 0 0 + -v / s * g.1 1 0) * -(-v / s) +
        (1 / s * g.1 0 1 + -v / s * g.1 1 1) * (1 / s) =
        -(g.1 1 0 * v ^ 2 + (g.1 1 1 - g.1 0 0) * v - g.1 0 1) / s ^ 2 := by ring
    rw [heq, hfix_v, neg_zero, zero_div]
  have hD10 : D.1 1 0 = 0 := by
    dsimp only [D]; simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_10, M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
    have heq : (1 / s * g.1 0 0 + -u / s * g.1 1 0) * (-u / s) +
        (1 / s * g.1 0 1 + -u / s * g.1 1 1) * -(1 / s) =
        (g.1 1 0 * u ^ 2 + (g.1 1 1 - g.1 0 0) * u - g.1 0 1) / s ^ 2 := by ring
    rw [heq, hfix_u, zero_div]
  have hDdet : D.1 0 0 * D.1 1 1 = 1 := by
    have := sl2_det D; rw [hD01, hD10] at this; linarith
  have hD00_ne : D.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hDdet
  have hD11_eq : D.1 1 1 = (D.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDdet
  have hDtr : 2 < |D.1 0 0 + (D.1 0 0)⁻¹| := by
    have h1 : Matrix.trace D.1 = Matrix.trace g.1 := sl2_trace_conj M g
    rw [sl2_trace, hD11_eq] at h1
    rwa [h1]
  have hD_abs_ne1 : |D.1 0 0| ≠ 1 := by
    intro h1
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp h1 with h | h <;>
      (rw [h] at hDtr; norm_num at hDtr)
  have hD_axis : ∀ w : ℍ, w ∈ OMA.S_mo_195094.axis D ↔ w.re = 0 := by
    have hD_eq : D = diagSL2 (D.1 0 0) hD00_ne := by
      apply sl2_ext <;> simp [diagSL2, hD01, hD10, hD11_eq]
    intro w
    rw [hD_eq]
    rcases lt_or_gt_of_ne hD_abs_ne1 with hlt | hgt
    · have hpos : 0 < |D.1 0 0| := abs_pos.mpr hD00_ne
      have hinv_gt : 1 < |D.1 0 0|⁻¹ := one_lt_inv₀ hpos |>.mpr hlt
      rcases lt_or_gt_of_ne hD00_ne with hneg | hpos'
      · have hneg_pos : 0 < -D.1 0 0 := by linarith
        have heq' : diagSL2 (D.1 0 0) hD00_ne = -(diagSL2 (-D.1 0 0)⁻¹ (by positivity))⁻¹ := by
          apply sl2_ext <;> simp [diagSL2]
        rw [heq', sl2_axis_neg, sl2_axis_inv]
        have hgt' : 1 < (-D.1 0 0)⁻¹ := by rwa [abs_of_neg hneg] at hinv_gt
        exact axis_diagSL2 hgt' w
      · have heq' : diagSL2 (D.1 0 0) hD00_ne = (diagSL2 (D.1 0 0)⁻¹ (by positivity))⁻¹ := by
          apply sl2_ext <;> simp [diagSL2]
        rw [heq', sl2_axis_inv]
        have hgt' : 1 < (D.1 0 0)⁻¹ := by rwa [abs_of_pos hpos'] at hinv_gt
        exact axis_diagSL2 hgt' w
    · rcases lt_or_gt_of_ne hD00_ne with hneg | hpos'
      · have heq' : diagSL2 (D.1 0 0) hD00_ne = -diagSL2 (-D.1 0 0) (by linarith) := by
          apply sl2_ext <;> simp [diagSL2]
        rw [heq', sl2_axis_neg]
        have hgt' : 1 < -D.1 0 0 := by rwa [abs_of_neg hneg] at hgt
        exact axis_diagSL2 hgt' w
      · have hgt' : 1 < D.1 0 0 := by rwa [abs_of_pos hpos'] at hgt
        exact axis_diagSL2 hgt' w
  have haxis_M : z ∈ OMA.S_mo_195094.axis g ↔ M • z ∈ OMA.S_mo_195094.axis D := by
    rw [sl2_axis_conj M g (M • z), inv_smul_smul]
  rw [haxis_M, hD_axis]
  have hMz : ((M • z : ℍ) : ℂ) = ((z : ℂ) - (v : ℂ)) / ((z : ℂ) - (u : ℂ)) := by
    rw [sl2_smul_coe]
    simp only [M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    have hzu : (z : ℂ) - (u : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
    have hden_ne : ((1 / s : ℝ) : ℂ) * (z : ℂ) + ((-u / s : ℝ) : ℂ) ≠ 0 := by
      have : ((1 / s : ℝ) : ℂ) * (z : ℂ) + ((-u / s : ℝ) : ℂ) = ((z : ℂ) - (u : ℂ)) / (s : ℂ) := by
        push_cast; ring
      rw [this]; exact div_ne_zero hzu hsC
    rw [div_eq_div_iff hden_ne hzu]
    push_cast; field_simp [hsC]; ring
  have hre : (M • z).re = ((z.re - v) * (z.re - u) + z.im ^ 2) / Complex.normSq ((z : ℂ) - (u : ℂ)) := by
    have h1 : (M • z).re = (((z : ℂ) - (v : ℂ)) / ((z : ℂ) - (u : ℂ))).re := by
      rw [← hMz]; rfl
    rw [h1, Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [← add_div]
    change ((z.re - v) * (z.re - u) + z.im * z.im) / _ = _
    ring
  have hns_pos : 0 < Complex.normSq ((z : ℂ) - (u : ℂ)) := by
    rw [Complex.normSq_pos]
    intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
  rw [hre, div_eq_zero_iff]
  simp only [ne_of_gt hns_pos, or_false]
  constructor <;> intro h <;> linarith

/-! ### Section 3: Cocompact torsion-free Fuchsian groups have only hyperbolic nontrivial elements -/

lemma no_elliptic (Γ : Subgroup SL2)
    (hfree : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1 ∨ g.1 = -1)
    {g : SL2} (hg : g ∈ Γ) : 2 ≤ |Matrix.trace g.1| := by
  by_contra hlt
  push Not at hlt
  have hdet := sl2_det g
  have htr : Matrix.trace g.1 = g.1 0 0 + g.1 1 1 := sl2_trace g
  rw [htr] at hlt
  have hΔ : 0 < 4 - (g.1 0 0 + g.1 1 1) ^ 2 := by
    have h1 := (abs_lt.mp hlt).1; have h2 := (abs_lt.mp hlt).2; nlinarith
  have hbc : 4 * (g.1 0 1 * g.1 1 0) < 0 := by nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1)]
  have hc_ne : g.1 1 0 ≠ 0 := by intro hc; rw [hc] at hbc; linarith
  let y : ℝ := Real.sqrt (4 - (g.1 0 0 + g.1 1 1) ^ 2) / (2 * |g.1 1 0|)
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hΔ) (by positivity)
  let x : ℝ := (g.1 0 0 - g.1 1 1) / (2 * g.1 1 0)
  let z : ℍ := ⟨⟨x, y⟩, hy_pos⟩
  have hfix : g • z = z := by
    apply UpperHalfPlane.ext
    rw [sl2_smul_coe]
    have hdz := sl2_denom_ne_zero g z
    rw [div_eq_iff hdz]
    apply Complex.ext
    · simp only [z, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hy2 : y ^ 2 = (4 - (g.1 0 0 + g.1 1 1) ^ 2) / (4 * g.1 1 0 ^ 2) := by
        dsimp [y]
        rw [div_pow, Real.sq_sqrt (le_of_lt hΔ), mul_pow, sq_abs]
        ring
      have h1 : g.1 1 0 * (x ^ 2 - y ^ 2) + (g.1 1 1 - g.1 0 0) * x - g.1 0 1 = 0 := by
        rw [hy2]
        dsimp [x]
        field_simp [hc_ne]
        nlinarith [hdet]
      linarith
    · simp only [z, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have h1 : 2 * g.1 1 0 * x = g.1 0 0 - g.1 1 1 := by
        dsimp [x]; field_simp [hc_ne]
      nlinarith
  rcases hfree g hg z hfix with rfl | hneg
  · simp at hlt; norm_num at hlt
  · rw [hneg] at hlt
    simp [Matrix.neg_apply] at hlt
    norm_num at hlt

lemma parabolic_disp_tendsto_zero {g : SL2} (htr : |Matrix.trace g.1| = 2) :
    ∃ z : ℕ → ℍ, Tendsto (fun m => dist (z m) (g • z m)) atTop (𝓝 0) := by
  have hdet := sl2_det g
  rw [sl2_trace] at htr
  -- First reduce to c = 0 by conjugating with M ∈ SL2
  have hconj_upper : ∃ M : SL2, (M * g * M⁻¹).1 1 0 = 0 := by
    by_cases hc : g.1 1 0 = 0
    · exact ⟨1, by simpa using hc⟩
    · let x₀ : ℝ := (g.1 0 0 - g.1 1 1) / (2 * g.1 1 0)
      let M : SL2 := mkSL2 0 (-1) 1 (-x₀) (by ring)
      refine ⟨M, ?_⟩
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_10, M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      have htr2 : (g.1 0 0 + g.1 1 1) ^ 2 = 4 := by
        rcases abs_eq (show (0 : ℝ) ≤ 2 by norm_num) |>.mp htr with h | h <;> nlinarith
      dsimp [x₀]
      field_simp [hc]
      nlinarith [hdet, htr2]
  obtain ⟨M, hM⟩ := hconj_upper
  let h : SL2 := M * g * M⁻¹
  have hh_det : h.1 0 0 * h.1 1 1 = 1 := by
    have := sl2_det h; rw [hM] at this; linarith
  have hh_tr : |h.1 0 0 + h.1 1 1| = 2 := by
    have h1 : Matrix.trace h.1 = Matrix.trace g.1 := sl2_trace_conj M g
    rw [sl2_trace, sl2_trace] at h1
    rwa [h1]
  have hh_eq : h.1 0 0 = h.1 1 1 := by
    have h1 : (h.1 0 0 + h.1 1 1) ^ 2 = 4 := by
      rcases abs_eq (show (0 : ℝ) ≤ 2 by norm_num) |>.mp hh_tr with h2 | h2 <;> nlinarith
    have h2 : (h.1 0 0 - h.1 1 1) ^ 2 = 0 := by nlinarith [hh_det, h1]
    linarith [sq_eq_zero_iff.mp h2]
  have hh11_ne : h.1 1 1 ≠ 0 := by intro h0; rw [h0] at hh_det; norm_num at hh_det
  let t : ℝ := h.1 0 1 / h.1 1 1
  let w : ℕ → ℍ := fun m => ⟨⟨0, (m : ℝ) + 1⟩, by positivity⟩
  refine ⟨fun m => M⁻¹ • w m, ?_⟩
  have hdist_m : ∀ m : ℕ, dist (M⁻¹ • w m) (g • (M⁻¹ • w m)) =
      2 * Real.arsinh (|t| / (2 * ((m : ℝ) + 1))) := by
    intro m
    have h1 : dist (M⁻¹ • w m) (g • (M⁻¹ • w m)) = dist (w m) (h • w m) := by
      calc dist (M⁻¹ • w m) (g • (M⁻¹ • w m))
          = dist (M • (M⁻¹ • w m)) (M • (g • (M⁻¹ • w m))) := (sl2_dist_smul M _ _).symm
        _ = dist (w m) (h • w m) := by simp [h, mul_smul]
    rw [h1, UpperHalfPlane.dist_eq]
    have hhw : ((h • w m : ℍ) : ℂ) = (w m : ℂ) + (t : ℂ) := by
      rw [sl2_smul_coe, hM, hh_eq]
      simp only [Complex.ofReal_zero, zero_mul, zero_add]
      have h11C : (h.1 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh11_ne
      dsimp [t]; push_cast; field_simp [h11C]
    have hhw_im : (h • w m).im = (m : ℝ) + 1 := by
      have := congrArg Complex.im hhw
      simpa [w, Complex.add_im] using this
    have hw_im : (w m).im = (m : ℝ) + 1 := rfl
    rw [Complex.dist_eq, hhw, hhw_im, hw_im]
    have hsub : (w m : ℂ) - ((w m : ℂ) + (t : ℂ)) = -(t : ℂ) := by ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_mul_self (by positivity)]
  simp only [hdist_m]
  have htend0 : Tendsto (fun m : ℕ => |t| / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h1
  have h2 := ((Real.continuous_arsinh.tendsto 0).comp htend0).const_mul 2
  simpa [Real.arsinh_zero] using h2

lemma no_parabolic (Γ : Subgroup SL2)
    (hfree : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1 ∨ g.1 = -1)
    (hdisc : ∀ K : Set ℍ, IsCompact K →
      {g : SL2 | g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite)
    (hcpt : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K)
    {g : SL2} (hg : g ∈ Γ) (hg1 : g ≠ 1) (hgm1 : g.1 ≠ -1) :
    2 < |Matrix.trace g.1| := by
  have hge := no_elliptic Γ hfree hg
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    obtain ⟨z, hz_tend⟩ := parabolic_disp_tendsto_zero heq.symm
    obtain ⟨K, hK_cpt, hK_cov⟩ := hcpt
    choose h hh_mem hh_in using fun m => hK_cov (z m)
    -- Bound K in a closed ball around I
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall UpperHalfPlane.I
    let K₁ : Set ℍ := Metric.closedBall UpperHalfPlane.I (R + 1)
    have hK₁_cpt : IsCompact K₁ := isCompact_closedBall _ _
    have hfin := hdisc K₁ hK₁_cpt
    -- For large m, dist (z m) (g • z m) < 1, so h m * g * (h m)⁻¹ maps K₁ to meet K₁
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hz_tend 1 zero_lt_one
    have hmem_fin : ∀ m ≥ M₀, h m * g * (h m)⁻¹ ∈
        {γ : SL2 | γ ∈ Γ ∧ (((fun w : ℍ => γ • w) '' K₁) ∩ K₁).Nonempty} := by
      intro m hm
      refine ⟨Γ.mul_mem (Γ.mul_mem (hh_mem m) hg) (Γ.inv_mem (hh_mem m)), ?_⟩
      refine ⟨(h m * g * (h m)⁻¹) • (h m • z m), ⟨h m • z m, ?_, rfl⟩, ?_⟩
      · have := hR (hh_in m)
        rw [Metric.mem_closedBall] at this ⊢; linarith
      · have heq_act : (h m * g * (h m)⁻¹) • (h m • z m) = h m • (g • z m) := by simp [mul_smul]
        rw [heq_act, Metric.mem_closedBall]
        have hd1 : dist (h m • z m) UpperHalfPlane.I ≤ R := hR (hh_in m)
        have hd2 : dist (h m • (g • z m)) (h m • z m) < 1 := by
          rw [sl2_dist_smul, dist_comm]
          have := hM₀ m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
          exact this
        linarith [dist_triangle (h m • (g • z m)) (h m • z m) UpperHalfPlane.I]
    -- Pigeonhole on the finite set: some γ occurs for infinitely many m
    have hex_inf : ∃ γ ∈ {γ : SL2 | γ ∈ Γ ∧ (((fun w : ℍ => γ • w) '' K₁) ∩ K₁).Nonempty},
        ∀ N : ℕ, ∃ m ≥ N, h m * g * (h m)⁻¹ = γ := by
      by_contra hnot
      push Not at hnot
      choose N hN using hnot
      let S := hfin.toFinset
      let Nmax : ℕ := max M₀ (S.sup (fun γ => if hγ : γ ∈ S then N γ (hfin.mem_toFinset.mp hγ) else 0))
      have hmem := hmem_fin Nmax (le_max_left _ _)
      have hmemS : h Nmax * g * (h Nmax)⁻¹ ∈ S := hfin.mem_toFinset.mpr hmem
      have hle : N (h Nmax * g * (h Nmax)⁻¹) hmem ≤ Nmax := by
        refine le_trans ?_ (le_max_right _ _)
        have hsup := Finset.le_sup (f := fun γ => if hγ : γ ∈ S then N γ (hfin.mem_toFinset.mp hγ) else 0) hmemS
        simpa [hmemS] using hsup
      exact hN _ hmem Nmax hle rfl
    obtain ⟨γ, ⟨hγ_mem, _⟩, hγ_inf⟩ := hex_inf
    -- Show γ is conjugate to g, so γ ≠ 1 and γ.1 ≠ -1
    obtain ⟨m₀, _, hm₀⟩ := hγ_inf 0
    have hγ1 : γ ≠ 1 := by
      intro h1; apply hg1
      rw [h1] at hm₀
      have : h m₀ * g = h m₀ := by
        calc h m₀ * g = (h m₀ * g * (h m₀)⁻¹) * h m₀ := by group
          _ = 1 * h m₀ := by rw [hm₀]
          _ = h m₀ := one_mul _
      exact mul_left_cancel (a := h m₀) (by simpa using this)
    have hγm1 : γ.1 ≠ -1 := by
      intro h1; apply hgm1
      have hm₀' : (h m₀).1 * g.1 * (h m₀)⁻¹.1 = -1 := by
        have := congrArg Subtype.val hm₀; rwa [h1] at this
      calc g.1 = (h m₀)⁻¹.1 * ((h m₀).1 * g.1 * (h m₀)⁻¹.1) * (h m₀).1 := by
            simp only [← Matrix.mul_assoc]
            have hL : (h m₀)⁻¹.1 * (h m₀).1 = 1 := by
              change ((h m₀)⁻¹ * h m₀).1 = 1; simp
            have hR : (h m₀)⁻¹.1 * (h m₀).1 = 1 := hL
            rw [hL, Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
        _ = (h m₀)⁻¹.1 * (-1) * (h m₀).1 := by rw [hm₀']
        _ = -((h m₀)⁻¹.1 * (h m₀).1) := by simp
        _ = -1 := by
            have hL : (h m₀)⁻¹.1 * (h m₀).1 = 1 := by change ((h m₀)⁻¹ * h m₀).1 = 1; simp
            rw [hL]
    -- Show inf_{w ∈ K} dist w (γ • w) = 0, hence γ fixes some w ∈ K
    have hK_ne : K.Nonempty := ⟨h 0 • z 0, hh_in 0⟩
    have hcont : Continuous (fun w : ℍ => dist w (γ • w)) :=
      continuous_id.dist (continuous_const_smul γ)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont.continuousOn
    have hdist0 : dist w₀ (γ • w₀) = 0 := by
      apply le_antisymm _ dist_nonneg
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_tend ε hε
      obtain ⟨m, hmN, hm_eq⟩ := hγ_inf N
      have hle : dist w₀ (γ • w₀) ≤ dist (h m • z m) (γ • (h m • z m)) := hw₀_min (hh_in m)
      have hact : γ • (h m • z m) = h m • (g • z m) := by rw [← hm_eq]; simp [mul_smul]
      rw [hact, sl2_dist_smul] at hle
      have hd := hN m hmN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hd
      linarith
    have hfix : γ • w₀ = w₀ := (dist_eq_zero.mp hdist0).symm
    rcases hfree γ hγ_mem w₀ hfix with h1 | h2
    · exact hγ1 h1
    · exact hγm1 h2
  · exact hlt

lemma exists_nontrivial_mem (Γ : Subgroup SL2)
    (hcpt : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K) :
    ∃ a ∈ Γ, a ≠ 1 ∧ a.1 ≠ -1 := by
  by_contra h
  push Not at h
  obtain ⟨K, hK_cpt, hK_cov⟩ := hcpt
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall UpperHalfPlane.I
  -- Every z ∈ ℍ has g • z = z for all g ∈ Γ, so K = ℍ, contradicting unboundedness of ℍ!
  let z₀ : ℍ := ⟨⟨0, Real.exp (R + 1)⟩, Real.exp_pos _⟩
  obtain ⟨g, hg, hgz⟩ := hK_cov z₀
  have hgz_eq : g • z₀ = z₀ := by
    by_cases hg1 : g = 1
    · rw [hg1, one_smul]
    · have hneg : g.1 = -1 := h g hg hg1
      have : g = -1 := Subtype.ext hneg
      rw [this, sl2_neg_smul, one_smul]
  rw [hgz_eq] at hgz
  have hle : dist z₀ UpperHalfPlane.I ≤ R := hR hgz
  have hdist : dist z₀ UpperHalfPlane.I = R + 1 := by
    have hiso := UpperHalfPlane.isometry_vertical_line 0
    have h1 := hiso.dist_eq (R + 1) 0
    have hI0 : (⟨⟨0, Real.exp 0⟩, Real.exp_pos 0⟩ : ℍ) = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext; apply Complex.ext <;> simp
    rw [hI0, Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · exact h1
    · have : 0 ≤ R := le_trans dist_nonneg (hR (hK_cov UpperHalfPlane.I).choose_spec.2)
      linarith
  linarith

/-- Any hyperbolic matrix `g` can be conjugated so `M * g^2 * M⁻¹ = diagSL2 lam` with `1 < lam`. -/
lemma diagonalize_hyperbolic_sq {g : SL2} (htr : 2 < |Matrix.trace g.1|) :
    ∃ (M : SL2) (lam : ℝ) (hlam : 1 < lam),
      M * g ^ 2 * M⁻¹ = diagSL2 lam (by positivity) := by
  -- First conjugate g to diagonal!
  have hdiag : ∃ (M : SL2) (μ : ℝ) (hμ : μ ≠ 0), M * g * M⁻¹ = diagSL2 μ hμ ∧ |μ| ≠ 1 := by
    have hdet := sl2_det g
    have htr' : 2 < |g.1 0 0 + g.1 1 1| := by rwa [sl2_trace] at htr
    by_cases hc : g.1 1 0 = 0
    · have had : g.1 0 0 * g.1 1 1 = 1 := by rw [hc] at hdet; linarith
      have ha0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
      have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right had
      have ha_ne : g.1 0 0 ≠ g.1 1 1 := by
        intro heq; rw [heq] at had htr'
        have : g.1 1 1 = 1 ∨ g.1 1 1 = -1 := mul_self_eq_one_iff.mp had
        rcases this with h1 | h1 <;> (rw [h1] at htr'; norm_num at htr')
      let t : ℝ := g.1 0 1 / (g.1 0 0 - g.1 1 1)
      let M : SL2 := mkSL2 1 t 0 1 (by ring)
      refine ⟨M, g.1 0 0, ha0, ?_, ?_⟩
      · apply sl2_ext <;>
          simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
            M, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hc, hd_eq]
        · ring
        · dsimp [t]
          rw [hd_eq]
          have hsub : g.1 0 0 - (g.1 0 0)⁻¹ ≠ 0 := by rwa [← hd_eq, sub_ne_zero]
          have h1 : (1 * g.1 0 0 + g.1 0 1 / (g.1 0 0 - (g.1 0 0)⁻¹) * 0) * -(g.1 0 1 / (g.1 0 0 - (g.1 0 0)⁻¹)) +
              (1 * g.1 0 1 + g.1 0 1 / (g.1 0 0 - (g.1 0 0)⁻¹) * (g.1 0 0)⁻¹) * 1 =
              g.1 0 1 - g.1 0 1 / (g.1 0 0 - (g.1 0 0)⁻¹) * (g.1 0 0 - (g.1 0 0)⁻¹) := by ring
          rw [h1, div_mul_cancel₀ _ hsub, sub_self]
        · ring
        · ring
      · intro habs
        rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp habs with h1 | h1 <;>
          (rw [hd_eq, h1] at htr'; norm_num at htr')
    · -- c ≠ 0: find two distinct real roots u < v of c x^2 + (d - a) x - b = 0
      have hΔ : 0 < (g.1 0 0 + g.1 1 1) ^ 2 - 4 := by
        have : 2 ^ 2 < |g.1 0 0 + g.1 1 1| ^ 2 := by nlinarith [abs_nonneg (g.1 0 0 + g.1 1 1)]
        rw [sq_abs] at this; linarith
      let δ := Real.sqrt ((g.1 0 0 + g.1 1 1) ^ 2 - 4)
      have hδ : 0 < δ := Real.sqrt_pos.mpr hΔ
      have hδ2 : δ ^ 2 = (g.1 0 0 + g.1 1 1) ^ 2 - 4 := Real.sq_sqrt (le_of_lt hΔ)
      let r1 : ℝ := (g.1 0 0 - g.1 1 1 - δ) / (2 * g.1 1 0)
      let r2 : ℝ := (g.1 0 0 - g.1 1 1 + δ) / (2 * g.1 1 0)
      let u := min r1 r2
      let v := max r1 r2
      have hne : r1 ≠ r2 := by
        intro heq
        have : r2 - r1 = δ / g.1 1 0 := by dsimp [r1, r2]; field_simp [hc]; ring
        rw [heq, sub_self] at this
        exact div_ne_zero (ne_of_gt hδ) hc this.symm
      have huv : u < v := by
        rcases lt_or_gt_of_ne hne with h | h
        · simp [u, v, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
        · simp [u, v, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
      have hroot : ∀ r ∈ ({r1, r2} : Set ℝ), g.1 1 0 * r ^ 2 + (g.1 1 1 - g.1 0 0) * r - g.1 0 1 = 0 := by
        rintro r (rfl | rfl)
        · dsimp [r1]; field_simp [hc]; nlinarith [hdet, hδ2]
        · dsimp [r2]; field_simp [hc]; nlinarith [hdet, hδ2]
      have hu_root : g.1 1 0 * u ^ 2 + (g.1 1 1 - g.1 0 0) * u - g.1 0 1 = 0 := by
        rcases min_choice r1 r2 with h | h <;> (rw [show u = _ from h]; apply hroot; simp)
      have hv_root : g.1 1 0 * v ^ 2 + (g.1 1 1 - g.1 0 0) * v - g.1 0 1 = 0 := by
        rcases max_choice r1 r2 with h | h <;> (rw [show v = _ from h]; apply hroot; simp)
      let s := Real.sqrt (v - u)
      have hvu : 0 < v - u := sub_pos.mpr huv
      have hs2 : s ^ 2 = v - u := Real.sq_sqrt (le_of_lt hvu)
      let M : SL2 := mkSL2 (1 / s) (-v / s) (1 / s) (-u / s) (by
        have : (1 / s) * (-u / s) - (-v / s) * (1 / s) = (v - u) / s ^ 2 := by ring
        rw [this, hs2, div_self (ne_of_gt hvu)])
      let D := M * g * M⁻¹
      have hD01 : D.1 0 1 = 0 := by
        dsimp only [D]; simp only [sl2_mul_entry, sl2_inv_01, sl2_inv_11, M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
        have heq : (1 / s * g.1 0 0 + -v / s * g.1 1 0) * -(-v / s) +
            (1 / s * g.1 0 1 + -v / s * g.1 1 1) * (1 / s) =
            -(g.1 1 0 * v ^ 2 + (g.1 1 1 - g.1 0 0) * v - g.1 0 1) / s ^ 2 := by ring
        rw [heq, hv_root, neg_zero, zero_div]
      have hD10 : D.1 1 0 = 0 := by
        dsimp only [D]; simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_10, M, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
        have heq : (1 / s * g.1 0 0 + -u / s * g.1 1 0) * (-u / s) +
            (1 / s * g.1 0 1 + -u / s * g.1 1 1) * -(1 / s) =
            (g.1 1 0 * u ^ 2 + (g.1 1 1 - g.1 0 0) * u - g.1 0 1) / s ^ 2 := by ring
        rw [heq, hu_root, zero_div]
      have hDdet : D.1 0 0 * D.1 1 1 = 1 := by
        have := sl2_det D; rw [hD01, hD10] at this; linarith
      have hD00 : D.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hDdet
      have hD11 : D.1 1 1 = (D.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDdet
      refine ⟨M, D.1 0 0, hD00, ?_, ?_⟩
      · change D = diagSL2 (D.1 0 0) hD00
        apply sl2_ext <;> simp [diagSL2, hD01, hD10, hD11]
      · intro h1
        have hDtr : 2 < |D.1 0 0 + (D.1 0 0)⁻¹| := by
          have ht : Matrix.trace D.1 = Matrix.trace g.1 := sl2_trace_conj M g
          rw [sl2_trace, hD11] at ht; rwa [ht]
        rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp h1 with h | h <;>
          (rw [h] at hDtr; norm_num at hDtr)
  obtain ⟨M, μ, hμ, hMg, hμ1⟩ := hdiag
  have hsq_eq : M * g ^ 2 * M⁻¹ = diagSL2 (μ ^ 2) (pow_ne_zero 2 hμ) := by
    have : M * g ^ 2 * M⁻¹ = (M * g * M⁻¹) ^ 2 := by rw [sq, sq]; group
    rw [this, hMg, diagSL2_pow]
  rcases lt_or_gt_of_ne hμ1 with hlt | hgt
  · -- Flip by J = [[0, 1], [-1, 0]]
    let J : SL2 := mkSL2 0 1 (-1) 0 (by ring)
    have hlam_gt : 1 < (μ ^ 2)⁻¹ := by
      have h1 : μ ^ 2 < 1 := by nlinarith [sq_abs μ, abs_nonneg μ]
      exact (one_lt_inv₀ (sq_pos_of_ne_zero hμ)).mpr h1
    refine ⟨J * M, (μ ^ 2)⁻¹, hlam_gt, ?_⟩
    have h1 : (J * M) * g ^ 2 * (J * M)⁻¹ = J * (M * g ^ 2 * M⁻¹) * J⁻¹ := by group
    rw [h1, hsq_eq]
    apply sl2_ext <;> simp [J, diagSL2]
  · have hlam_gt : 1 < μ ^ 2 := by nlinarith [sq_abs μ, abs_nonneg μ]
    exact ⟨M, μ ^ 2, hlam_gt, hsq_eq⟩

/-- Helper for `exists_good_b`: when `b' ∈ Γ'` has an attracting fixed point `βp > 0` and
repelling fixed point `βm ≠ 0`, conjugating `a' = diagSL2 lam` (or its inverse) by `b'^m`
produces `b ∈ Γ'` with `0 < b.00`, `b.01 < 0`, `0 < b.10`. -/
lemma good_b_of_pos_attr (Γ' : Subgroup SL2) {lam : ℝ} (hlam : 1 < lam)
    (a' b' : SL2) (ha'_eq : a' = diagSL2 lam (by positivity))
    (ha'_mem : a' ∈ Γ') (hb'_mem : b' ∈ Γ')
    (βp βm μ : ℝ) (hβp : 0 < βp) (hβm : βm ≠ 0) (hβne : βp ≠ βm) (hμ : 1 < μ)
    (P : SL2) (s1 : ℝ) (hs1 : s1 ≠ 0) (hP00 : P.1 0 0 = βp * s1) (hP10 : P.1 1 0 = s1)
    (s2 : ℝ) (hs2 : s2 ≠ 0) (hP01 : P.1 0 1 = βm * s2) (hP11 : P.1 1 1 = s2)
    (hb'_eq : b' = P * diagSL2 μ (by linarith) * P⁻¹) :
    ∃ b : SL2, b ∈ Γ' ∧ 0 < b.1 0 0 ∧ b.1 0 1 < 0 ∧ 0 < b.1 1 0 := by
  have hlam0 : lam ≠ 0 := by positivity
  have hμ0 : μ ≠ 0 := by linarith
  have hPdet : s1 * s2 * (βp - βm) = 1 := by
    have := sl2_det P; rw [hP00, hP01, hP10, hP11] at this; linarith
  have hβsub : βp - βm ≠ 0 := sub_ne_zero.mpr hβne
  have hs12 : s1 * s2 = (βp - βm)⁻¹ := by
    field_simp [hβsub]; linarith [hPdet]
  have hb'_pow : ∀ m : ℕ,
      (b' ^ m).1 0 0 = (βp * μ ^ m - βm * (μ ^ m)⁻¹) / (βp - βm) ∧
      (b' ^ m).1 0 1 = βp * βm * ((μ ^ m)⁻¹ - μ ^ m) / (βp - βm) ∧
      (b' ^ m).1 1 0 = (μ ^ m - (μ ^ m)⁻¹) / (βp - βm) ∧
      (b' ^ m).1 1 1 = (βp * (μ ^ m)⁻¹ - βm * μ ^ m) / (βp - βm) := by
    intro m
    have hbm : b' ^ m = P * diagSL2 (μ ^ m) (pow_ne_zero m hμ0) * P⁻¹ := by
      rw [hb'_eq]
      have : (P * diagSL2 μ hμ0 * P⁻¹) ^ m = P * (diagSL2 μ hμ0) ^ m * P⁻¹ := by
        induction m with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, inv_mul_cancel_left]
      rw [this, diagSL2_pow]
    have hmul : ∀ X : ℝ, s1 * s2 * X = X / (βp - βm) := fun X => by rw [hs12, inv_mul_eq_div]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hbm];
       simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
         diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hP00, hP01, hP10, hP11];
       rw [← hmul]; ring)
  have hμ_tend : Tendsto (fun m : ℕ => (μ ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hμ)
  have hμ2_tend : Tendsto (fun m : ℕ => (μ ^ m)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hμ_tend.pow 2
  have hlsub : 0 < lam - lam⁻¹ := by
    have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam; linarith
  let E : ℕ → SL2 := fun m =>
    if βm < 0 then b' ^ m * a' * (b' ^ m)⁻¹ else b' ^ m * a'⁻¹ * (b' ^ m)⁻¹
  have hE_mem : ∀ m, E m ∈ Γ' := fun m => by
    dsimp [E]; split_ifs
    · exact Γ'.mul_mem (Γ'.mul_mem (Γ'.pow_mem hb'_mem m) ha'_mem) (Γ'.inv_mem (Γ'.pow_mem hb'_mem m))
    · exact Γ'.mul_mem (Γ'.mul_mem (Γ'.pow_mem hb'_mem m) (Γ'.inv_mem ha'_mem)) (Γ'.inv_mem (Γ'.pow_mem hb'_mem m))
  let L : ℝ := if βm < 0 then lam else lam⁻¹
  have hE_entries : ∀ m : ℕ,
      (E m).1 0 0 = (b' ^ m).1 0 0 * (b' ^ m).1 1 1 * L - (b' ^ m).1 0 1 * (b' ^ m).1 1 0 * L⁻¹ ∧
      (E m).1 0 1 = (b' ^ m).1 0 0 * (b' ^ m).1 0 1 * (L⁻¹ - L) ∧
      (E m).1 1 0 = (b' ^ m).1 1 0 * (b' ^ m).1 1 1 * (L - L⁻¹) := by
    intro m
    dsimp only [E, L]
    split_ifs with hbm
    · rw [ha'_eq]
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
           diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]; ring)
    · rw [ha'_eq, diagSL2_inv]
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
           diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, inv_inv]; ring)
  let sc : ℕ → ℝ := fun m => (βp - βm) / μ ^ m
  have hsc_pos : ∀ m : ℕ, 0 < (sc m) ^ 2 := fun m =>
    sq_pos_of_ne_zero (div_ne_zero hβsub (pow_ne_zero m hμ0))
  have hp_eq : ∀ m : ℕ, sc m * (b' ^ m).1 0 0 = βp - βm * (μ ^ m)⁻¹ ^ 2 := by
    intro m; rw [(hb'_pow m).1]; have hμm : μ ^ m ≠ 0 := pow_ne_zero m hμ0
    dsimp only [sc]; field_simp [hβsub, hμm]
  have hq_eq : ∀ m : ℕ, sc m * (b' ^ m).1 0 1 = βp * βm * ((μ ^ m)⁻¹ ^ 2 - 1) := by
    intro m; rw [(hb'_pow m).2.1]; have hμm : μ ^ m ≠ 0 := pow_ne_zero m hμ0
    dsimp only [sc]; field_simp [hβsub, hμm]
  have hr_eq : ∀ m : ℕ, sc m * (b' ^ m).1 1 0 = 1 - (μ ^ m)⁻¹ ^ 2 := by
    intro m; rw [(hb'_pow m).2.2.1]; have hμm : μ ^ m ≠ 0 := pow_ne_zero m hμ0
    dsimp only [sc]; field_simp [hβsub, hμm]
  have hs_eq : ∀ m : ℕ, sc m * (b' ^ m).1 1 1 = βp * (μ ^ m)⁻¹ ^ 2 - βm := by
    intro m; rw [(hb'_pow m).2.2.2]; have hμm : μ ^ m ≠ 0 := pow_ne_zero m hμ0
    dsimp only [sc]; field_simp [hβsub, hμm]
  have hp_tend : Tendsto (fun m => sc m * (b' ^ m).1 0 0) atTop (𝓝 βp) := by
    simp_rw [hp_eq]; simpa using tendsto_const_nhds.sub (hμ2_tend.const_mul βm)
  have hq_tend : Tendsto (fun m => sc m * (b' ^ m).1 0 1) atTop (𝓝 (-(βp * βm))) := by
    simp_rw [hq_eq]
    have h1 := (hμ2_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (βp * βm)
    simpa using h1
  have hr_tend : Tendsto (fun m => sc m * (b' ^ m).1 1 0) atTop (𝓝 1) := by
    simp_rw [hr_eq]; simpa using tendsto_const_nhds.sub hμ2_tend
  have hs_tend : Tendsto (fun m => sc m * (b' ^ m).1 1 1) atTop (𝓝 (-βm)) := by
    simp_rw [hs_eq]; simpa using (hμ2_tend.const_mul βp).sub tendsto_const_nhds
  have hsign_prod : -βm * (L - L⁻¹) = |βm| * (lam - lam⁻¹) := by
    dsimp only [L]
    split_ifs with hbm
    · rw [abs_of_neg hbm]
    · have hpos : 0 < βm := lt_of_le_of_ne (not_lt.mp hbm) (Ne.symm hβm)
      rw [abs_of_pos hpos, inv_inv]; ring
  have hsign_pos : 0 < |βm| * (lam - lam⁻¹) := mul_pos (abs_pos.mpr hβm) hlsub
  have hE00_tend : Tendsto (fun m => (sc m) ^ 2 * (E m).1 0 0) atTop
      (𝓝 (βp * (|βm| * (lam - lam⁻¹)))) := by
    have heq : (fun m => (sc m) ^ 2 * (E m).1 0 0) =
        fun m => (sc m * (b' ^ m).1 0 0) * (sc m * (b' ^ m).1 1 1) * L -
          (sc m * (b' ^ m).1 0 1) * (sc m * (b' ^ m).1 1 0) * L⁻¹ := by
      ext m; rw [(hE_entries m).1]; ring
    rw [heq]
    have hlim : βp * (-βm) * L - -(βp * βm) * 1 * L⁻¹ = βp * (|βm| * (lam - lam⁻¹)) := by
      rw [← hsign_prod]; ring
    rw [← hlim]
    exact ((hp_tend.mul hs_tend).mul_const L).sub ((hq_tend.mul hr_tend).mul_const L⁻¹)
  have hE01_tend : Tendsto (fun m => (sc m) ^ 2 * (E m).1 0 1) atTop
      (𝓝 (-(βp ^ 2 * (|βm| * (lam - lam⁻¹))))) := by
    have heq : (fun m => (sc m) ^ 2 * (E m).1 0 1) =
        fun m => (sc m * (b' ^ m).1 0 0) * (sc m * (b' ^ m).1 0 1) * (L⁻¹ - L) := by
      ext m; rw [(hE_entries m).2.1]; ring
    rw [heq]
    have hlim : βp * -(βp * βm) * (L⁻¹ - L) = -(βp ^ 2 * (|βm| * (lam - lam⁻¹))) := by
      rw [← hsign_prod]; ring
    rw [← hlim]
    exact (hp_tend.mul hq_tend).mul_const (L⁻¹ - L)
  have hE10_tend : Tendsto (fun m => (sc m) ^ 2 * (E m).1 1 0) atTop
      (𝓝 (|βm| * (lam - lam⁻¹))) := by
    have heq : (fun m => (sc m) ^ 2 * (E m).1 1 0) =
        fun m => (sc m * (b' ^ m).1 1 0) * (sc m * (b' ^ m).1 1 1) * (L - L⁻¹) := by
      ext m; rw [(hE_entries m).2.2]; ring
    rw [heq]
    have hlim : 1 * (-βm) * (L - L⁻¹) = |βm| * (lam - lam⁻¹) := by
      rw [← hsign_prod]; ring
    rw [← hlim]
    exact (hr_tend.mul hs_tend).mul_const (L - L⁻¹)
  have hev00 : ∀ᶠ m in atTop, 0 < (sc m) ^ 2 * (E m).1 0 0 :=
    hE00_tend.eventually (lt_mem_nhds (mul_pos hβp hsign_pos))
  have hev01 : ∀ᶠ m in atTop, (sc m) ^ 2 * (E m).1 0 1 < 0 :=
    hE01_tend.eventually (gt_mem_nhds (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hβp) hsign_pos)))
  have hev10 : ∀ᶠ m in atTop, 0 < (sc m) ^ 2 * (E m).1 1 0 :=
    hE10_tend.eventually (lt_mem_nhds hsign_pos)
  obtain ⟨m, ⟨hm00, hm01⟩, hm10⟩ := ((hev00.and hev01).and hev10).exists
  refine ⟨E m, hE_mem m, ?_, ?_, ?_⟩
  · exact pos_of_mul_pos_right hm00 (le_of_lt (hsc_pos m))
  · exact neg_of_mul_neg_right hm01 (le_of_lt (hsc_pos m))
  · exact pos_of_mul_pos_right hm10 (le_of_lt (hsc_pos m))

/-- Given a cocompact torsion-free `Γ` containing `a = diagSL2 lam` (`1 < lam`), after possibly
conjugating by `J = [[0, 1], [-1, 0]]` we still have `diagSL2 lam` AND some `b ∈ Γ` with
`0 < b.1 0 0`, `b.1 0 1 < 0`, `0 < b.1 1 0`. -/
lemma exists_good_b (Γ : Subgroup SL2)
    (hfree : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1 ∨ g.1 = -1)
    (hdisc : ∀ K : Set ℍ, IsCompact K →
      {g : SL2 | g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite)
    (hcpt : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K)
    {lam : ℝ} (hlam : 1 < lam) (ha : diagSL2 lam (by positivity) ∈ Γ) :
    ∃ (M : SL2) (b : SL2),
      diagSL2 lam (by positivity) ∈ Γ.map (MulAut.conj M).toMonoidHom ∧
      b ∈ Γ.map (MulAut.conj M).toMonoidHom ∧
      0 < b.1 0 0 ∧ b.1 0 1 < 0 ∧ 0 < b.1 1 0 := by
  have hlam0 : lam ≠ 0 := by positivity
  set a := diagSL2 lam hlam0
  -- Step 1: find h ∈ Γ that is neither diagonal nor anti-diagonal
  have hex_h : ∃ h ∈ Γ, ¬ (h.1 0 1 = 0 ∧ h.1 1 0 = 0) ∧ ¬ (h.1 0 0 = 0 ∧ h.1 1 1 = 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨K, hK_cpt, hK_cov⟩ := hcpt
    have hcont : Continuous (fun z : ℍ => |z.re| / z.im) :=
      (continuous_abs.comp UpperHalfPlane.continuous_re).div UpperHalfPlane.continuous_im
        (fun z => ne_of_gt z.im_pos)
    obtain ⟨B, hB⟩ := (hK_cpt.image hcont).bddAbove
    let z₀ : ℍ := ⟨⟨max B 0 + 1, 1⟩, zero_lt_one⟩
    obtain ⟨h, hh, hhz⟩ := hK_cov z₀
    have hinv : |(h • z₀).re| / (h • z₀).im = |z₀.re| / z₀.im := by
      by_cases h1 : h.1 0 1 = 0 ∧ h.1 1 0 = 0
      · have hdet : h.1 0 0 * h.1 1 1 = 1 := by have := sl2_det h; rw [h1.1, h1.2] at this; linarith
        have ha0 : h.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
        have hd : h.1 1 1 = (h.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
        have heq : h = diagSL2 (h.1 0 0) ha0 := by
          apply sl2_ext <;> simp [diagSL2, h1.1, h1.2, hd]
        rw [heq, diagSL2_smul_re, diagSL2_smul_im, abs_mul, abs_of_pos (sq_pos_of_ne_zero ha0)]
        field_simp [ne_of_gt z₀.im_pos, pow_ne_zero 2 ha0]
      · have h2 : h.1 0 0 = 0 ∧ h.1 1 1 = 0 := hall h hh (fun h01 h10 => h1 ⟨h01, h10⟩)
        have hdet : -(h.1 0 1 * h.1 1 0) = 1 := by have := sl2_det h; rw [h2.1, h2.2] at this; linarith
        have hcoe := sl2_smul_coe h z₀
        rw [h2.1, h2.2] at hcoe
        simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero] at hcoe
        have hc0 : h.1 1 0 ≠ 0 := by intro hc; rw [hc] at hdet; norm_num at hdet
        have hb0 : h.1 0 1 ≠ 0 := by intro hb; rw [hb] at hdet; norm_num at hdet
        have hre : (h • z₀).re = (h.1 0 1 / h.1 1 0) * z₀.re / Complex.normSq (z₀ : ℂ) := by
          have h1' : (h • z₀).re = ((h.1 0 1 : ℂ) / ((h.1 1 0 : ℂ) * (z₀ : ℂ))).re := by
            rw [← hcoe]; rfl
          rw [h1', div_mul_eq_div_div, Complex.div_re]
          simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_div, zero_mul, add_zero]
          change (h.1 0 1 / h.1 1 0) * z₀.re / Complex.normSq (z₀ : ℂ) = _
          rfl
        have him : (h • z₀).im = -(h.1 0 1 / h.1 1 0) * z₀.im / Complex.normSq (z₀ : ℂ) := by
          have h1' : (h • z₀).im = ((h.1 0 1 : ℂ) / ((h.1 1 0 : ℂ) * (z₀ : ℂ))).im := by
            rw [← hcoe]; rfl
          rw [h1', div_mul_eq_div_div, Complex.div_im]
          simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_div, zero_mul, zero_sub]
          change -((h.1 0 1 / h.1 1 0) * z₀.im / Complex.normSq (z₀ : ℂ)) = _
          ring
        have hneg_ratio : h.1 0 1 / h.1 1 0 < 0 := by
          have : h.1 0 1 * h.1 1 0 < 0 := by linarith
          exact div_neg_iff.mpr (mul_neg_iff.mp this)
        have hns : 0 < Complex.normSq (z₀ : ℂ) := Complex.normSq_pos.mpr (by
          intro h0; have := congrArg Complex.im h0; simp [z₀] at this)
        rw [hre, him, abs_div, abs_of_pos hns, abs_mul, abs_of_neg hneg_ratio]
        have hpos_r : 0 < -(h.1 0 1 / h.1 1 0) := by linarith
        field_simp [ne_of_gt hns, ne_of_gt hpos_r, ne_of_gt z₀.im_pos]
    have hle : |(h • z₀).re| / (h • z₀).im ≤ B := hB ⟨h • z₀, hhz, rfl⟩
    rw [hinv] at hle
    have hz0_val : |z₀.re| / z₀.im = max B 0 + 1 := by
      simp [z₀, abs_of_pos (show 0 < max B 0 + 1 by linarith [le_max_right B 0])]
    rw [hz0_val] at hle
    linarith [le_max_left B 0]
  obtain ⟨h, hh, hh_nd, hh_na⟩ := hex_h
  -- Step 2: b₁ := h * a * h⁻¹ has both off-diagonal entries nonzero!
  let b₁ : SL2 := h * a * h⁻¹
  have hb₁_mem : b₁ ∈ Γ := Γ.mul_mem (Γ.mul_mem hh ha) (Γ.inv_mem hh)
  have hb₁_tr : Matrix.trace b₁.1 = lam + lam⁻¹ := by
    rw [sl2_trace_conj, sl2_trace]; simp [a, diagSL2]
  have hb₁_tr_gt : 2 < |Matrix.trace b₁.1| := by
    rw [hb₁_tr, abs_of_pos (by positivity)]
    have : 0 < (lam - 1) ^ 2 / lam := div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
    have heq : lam + lam⁻¹ - 2 = (lam - 1) ^ 2 / lam := by field_simp [hlam0]; ring
    linarith
  have hcomm_not_parabolic : ∀ g ∈ Γ, g.1 1 0 = 0 → g.1 0 1 = 0 := by
    intro g hg hg10
    by_contra hg01
    have hgdet : g.1 0 0 * g.1 1 1 = 1 := by have := sl2_det g; rw [hg10] at this; linarith
    have hg00 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hgdet
    let c : SL2 := a * g * a⁻¹ * g⁻¹
    have hc_mem : c ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem ha hg) (Γ.inv_mem ha)) (Γ.inv_mem hg)
    have hc00 : c.1 0 0 = 1 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg10]
      field_simp [hlam0]; nlinarith [hgdet]
    have hc11 : c.1 1 1 = 1 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg10]
      field_simp [hlam0]; nlinarith [hgdet]
    have hc01 : c.1 0 1 = (lam ^ 2 - 1) * g.1 0 1 * g.1 0 0 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg10]
      field_simp [hlam0]; ring
    have hc01_ne : c.1 0 1 ≠ 0 := by
      rw [hc01]
      exact mul_ne_zero (mul_ne_zero (by nlinarith) hg01) hg00
    have hc1 : c ≠ 1 := by intro h1; apply hc01_ne; rw [h1]; simp
    have hcm1 : c.1 ≠ -1 := by intro h1; apply hc01_ne; rw [h1]; simp
    have hctr := no_parabolic Γ hfree hdisc hcpt hc_mem hc1 hcm1
    rw [sl2_trace, hc00, hc11] at hctr; norm_num at hctr
  have hcomm_not_parabolic' : ∀ g ∈ Γ, g.1 0 1 = 0 → g.1 1 0 = 0 := by
    intro g hg hg01
    by_contra hg10
    have hgdet : g.1 0 0 * g.1 1 1 = 1 := by have := sl2_det g; rw [hg01] at this; linarith
    have hg11 : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hgdet
    let c : SL2 := a * g * a⁻¹ * g⁻¹
    have hc_mem : c ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem ha hg) (Γ.inv_mem ha)) (Γ.inv_mem hg)
    have hc00 : c.1 0 0 = 1 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg01]
      field_simp [hlam0]; nlinarith [hgdet]
    have hc11 : c.1 1 1 = 1 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg01]
      field_simp [hlam0]; nlinarith [hgdet]
    have hc10 : c.1 1 0 = (lam⁻¹ ^ 2 - 1) * g.1 1 0 * g.1 1 1 := by
      dsimp only [c]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, hg01]
      field_simp [hlam0]; ring
    have hc10_ne : c.1 1 0 ≠ 0 := by
      rw [hc10]
      have hlam_inv_lt : lam⁻¹ ^ 2 < 1 := by
        have h1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
        nlinarith [inv_pos.mpr (by positivity : 0 < lam)]
      exact mul_ne_zero (mul_ne_zero (by linarith) hg10) hg11
    have hc1 : c ≠ 1 := by intro h1; apply hc10_ne; rw [h1]; simp
    have hcm1 : c.1 ≠ -1 := by intro h1; apply hc10_ne; rw [h1]; simp
    have hctr := no_parabolic Γ hfree hdisc hcpt hc_mem hc1 hcm1
    rw [sl2_trace, hc00, hc11] at hctr; norm_num at hctr
  have hb₁_not_diag : ¬ (b₁.1 0 1 = 0 ∧ b₁.1 1 0 = 0) := by
    rintro ⟨h01, h10⟩
    have h01' : b₁.1 0 1 = -(lam - lam⁻¹) * h.1 0 0 * h.1 0 1 := by
      dsimp only [b₁]
      simp only [sl2_mul_entry, sl2_inv_01, sl2_inv_11, a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      ring
    have h10' : b₁.1 1 0 = (lam - lam⁻¹) * h.1 1 0 * h.1 1 1 := by
      dsimp only [b₁]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_10, a, diagSL2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      ring
    have hlsub : lam - lam⁻¹ ≠ 0 := by
      have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam; linarith
    have hm1 : h.1 0 0 * h.1 0 1 = 0 := by
      rw [h01'] at h01
      have : -(lam - lam⁻¹) * (h.1 0 0 * h.1 0 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hlsub)
    have hm2 : h.1 1 0 * h.1 1 1 = 0 := by
      rw [h10'] at h10
      have : (lam - lam⁻¹) * (h.1 1 0 * h.1 1 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hlsub
    have hdet := sl2_det h
    rcases mul_eq_zero.mp hm1 with h00 | h01''
    · rcases mul_eq_zero.mp hm2 with h10'' | h11
      · rw [h00, h10''] at hdet; norm_num at hdet
      · exact hh_na ⟨h00, h11⟩
    · rcases mul_eq_zero.mp hm2 with h10'' | h11
      · exact hh_nd ⟨h01'', h10''⟩
      · rw [h01'', h11] at hdet; norm_num at hdet
  have hb₁_01 : b₁.1 0 1 ≠ 0 := fun h01 => hb₁_not_diag ⟨h01, hcomm_not_parabolic' b₁ hb₁_mem h01⟩
  have hb₁_10 : b₁.1 1 0 ≠ 0 := fun h10 => hb₁_not_diag ⟨hcomm_not_parabolic b₁ hb₁_mem h10, h10⟩
  -- Step 3: Diagonalize b₁ over ℝ with two distinct nonzero real fixed points
  have hΔ : 0 < (b₁.1 0 0 + b₁.1 1 1) ^ 2 - 4 := by
    have : 2 ^ 2 < |b₁.1 0 0 + b₁.1 1 1| ^ 2 := by
      rw [← sl2_trace]; nlinarith [abs_nonneg (Matrix.trace b₁.1)]
    rw [sq_abs] at this; linarith
  let δ := Real.sqrt ((b₁.1 0 0 + b₁.1 1 1) ^ 2 - 4)
  have hδ : 0 < δ := Real.sqrt_pos.mpr hΔ
  have hδ2 : δ ^ 2 = (b₁.1 0 0 + b₁.1 1 1) ^ 2 - 4 := Real.sq_sqrt (le_of_lt hΔ)
  let r1 : ℝ := (b₁.1 0 0 - b₁.1 1 1 - δ) / (2 * b₁.1 1 0)
  let r2 : ℝ := (b₁.1 0 0 - b₁.1 1 1 + δ) / (2 * b₁.1 1 0)
  have hr12 : r1 ≠ r2 := by
    intro heq
    have : r2 - r1 = δ / b₁.1 1 0 := by dsimp [r1, r2]; field_simp [hb₁_10]; ring
    rw [heq, sub_self] at this; exact div_ne_zero (ne_of_gt hδ) hb₁_10 this.symm
  have hr_root : ∀ r ∈ ({r1, r2} : Set ℝ),
      b₁.1 1 0 * r ^ 2 + (b₁.1 1 1 - b₁.1 0 0) * r - b₁.1 0 1 = 0 := by
    rintro r (rfl | rfl)
    · dsimp [r1]; field_simp [hb₁_10]; nlinarith [sl2_det b₁, hδ2]
    · dsimp [r2]; field_simp [hb₁_10]; nlinarith [sl2_det b₁, hδ2]
  have hr_ne0 : ∀ r ∈ ({r1, r2} : Set ℝ), r ≠ 0 := by
    intro r hr h0
    have := hr_root r hr; rw [h0] at this; simp at this; exact hb₁_01 this
  have hr1_ne0 : r1 ≠ 0 := hr_ne0 r1 (by simp)
  have hr2_ne0 : r2 ≠ 0 := hr_ne0 r2 (by simp)
  let σ : ℝ := if 0 < r1 - r2 then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_mul : σ * (r1 - r2) = |r1 - r2| := by
    dsimp [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have hneg : r1 - r2 < 0 := lt_of_le_of_ne (not_lt.mp h) (sub_ne_zero.mpr hr12)
      rw [abs_of_neg hneg]; ring
  let s : ℝ := Real.sqrt |r1 - r2|
  have habs_pos : 0 < |r1 - r2| := abs_pos.mpr (sub_ne_zero.mpr hr12)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr habs_pos
  have hs2 : s ^ 2 = |r1 - r2| := Real.sq_sqrt (le_of_lt habs_pos)
  let P₀ : SL2 := mkSL2 (r1 * (σ / s)) (r2 * (1 / s)) (σ / s) (1 / s) (by
    have : r1 * (σ / s) * (1 / s) - r2 * (1 / s) * (σ / s) = (σ * (r1 - r2)) / s ^ 2 := by ring
    rw [this, hσ_mul, hs2, div_self (ne_of_gt habs_pos)])
  let D₁ : SL2 := P₀⁻¹ * b₁ * P₀
  have hD₁01 : D₁.1 0 1 = 0 := by
    dsimp only [D₁]
    simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_01, P₀, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
    have hr2' := hr_root r2 (by simp)
    have heq : (1 / s * b₁.1 0 0 + -(r2 * (1 / s)) * b₁.1 1 0) * (r2 * (1 / s)) +
        (1 / s * b₁.1 0 1 + -(r2 * (1 / s)) * b₁.1 1 1) * (1 / s) =
        -(b₁.1 1 0 * r2 ^ 2 + (b₁.1 1 1 - b₁.1 0 0) * r2 - b₁.1 0 1) / s ^ 2 := by ring
    rw [heq, hr2', neg_zero, zero_div]
  have hD₁10 : D₁.1 1 0 = 0 := by
    dsimp only [D₁]
    simp only [sl2_mul_entry, sl2_inv_10, sl2_inv_11, P₀, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
    have hr1' := hr_root r1 (by simp)
    have heq : (-(σ / s) * b₁.1 0 0 + r1 * (σ / s) * b₁.1 1 0) * (r1 * (σ / s)) +
        (-(σ / s) * b₁.1 0 1 + r1 * (σ / s) * b₁.1 1 1) * (σ / s) =
        (σ ^ 2 / s ^ 2) * (b₁.1 1 0 * r1 ^ 2 + (b₁.1 1 1 - b₁.1 0 0) * r1 - b₁.1 0 1) := by ring
    rw [heq, hr1', mul_zero]
  have hD₁det : D₁.1 0 0 * D₁.1 1 1 = 1 := by
    have := sl2_det D₁; rw [hD₁01, hD₁10] at this; linarith
  have hD₁00_ne : D₁.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hD₁det
  have hD₁11_eq : D₁.1 1 1 = (D₁.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hD₁det
  have hD₁_eq : D₁ = diagSL2 (D₁.1 0 0) hD₁00_ne := by
    apply sl2_ext <;> simp [diagSL2, hD₁01, hD₁10, hD₁11_eq]
  have hb₁_eq : b₁ = P₀ * diagSL2 (D₁.1 0 0) hD₁00_ne * P₀⁻¹ := by
    rw [← hD₁_eq]; dsimp only [D₁]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hb₁_sq : b₁ ^ 2 = P₀ * diagSL2 ((D₁.1 0 0) ^ 2) (pow_ne_zero 2 hD₁00_ne) * P₀⁻¹ := by
    have : (P₀ * diagSL2 (D₁.1 0 0) hD₁00_ne * P₀⁻¹) ^ 2 =
        P₀ * (diagSL2 (D₁.1 0 0) hD₁00_ne) ^ 2 * P₀⁻¹ := by
      rw [sq, sq]; simp only [mul_assoc, inv_mul_cancel_left]
    rw [hb₁_eq, this, diagSL2_pow]
  have hD₁_ne1 : |D₁.1 0 0| ≠ 1 := by
    intro h1
    have htr : 2 < |D₁.1 0 0 + (D₁.1 0 0)⁻¹| := by
      have ht : Matrix.trace D₁.1 = Matrix.trace b₁.1 := by
        have := sl2_trace_conj P₀⁻¹ b₁; rw [inv_inv] at this; exact this
      rw [sl2_trace, hD₁11_eq] at ht; rwa [ht]
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp h1 with h | h <;>
      (rw [h] at htr; norm_num at htr)
  let J : SL2 := mkSL2 0 1 (-1) 0 (by ring)
  -- Extract (βp, βm, μ, P) with 1 < μ and b₁^2 = P * diagSL2 μ * P⁻¹
  have hex_diag : ∃ (βp βm μ : ℝ) (hμ : 1 < μ) (P : SL2),
      βp ≠ 0 ∧ βm ≠ 0 ∧ βp ≠ βm ∧
      (∃ s1 : ℝ, s1 ≠ 0 ∧ P.1 0 0 = βp * s1 ∧ P.1 1 0 = s1 ∧
        ∃ s2 : ℝ, s2 ≠ 0 ∧ P.1 0 1 = βm * s2 ∧ P.1 1 1 = s2) ∧
      b₁ ^ 2 = P * diagSL2 μ (by linarith) * P⁻¹ := by
    rcases lt_or_gt_of_ne hD₁_ne1 with hlt | hgt
    · have hμ : 1 < ((D₁.1 0 0) ^ 2)⁻¹ := by
        have h1 : (D₁.1 0 0) ^ 2 < 1 := by nlinarith [sq_abs (D₁.1 0 0), abs_nonneg (D₁.1 0 0)]
        exact (one_lt_inv₀ (sq_pos_of_ne_zero hD₁00_ne)).mpr h1
      refine ⟨r2, r1, ((D₁.1 0 0) ^ 2)⁻¹, hμ, P₀ * J, hr2_ne0, hr1_ne0, hr12.symm, ?_, ?_⟩
      · refine ⟨-(1 / s), neg_ne_zero.mpr (div_ne_zero one_ne_zero (ne_of_gt hs_pos)), ?_, ?_,
          σ / s, div_ne_zero hσ_ne (ne_of_gt hs_pos), ?_, ?_⟩ <;>
          (simp only [sl2_mul_entry, P₀, J, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]; ring)
      · have hJdiag : J * diagSL2 ((D₁.1 0 0) ^ 2)⁻¹ (by linarith) * J⁻¹ =
            diagSL2 ((D₁.1 0 0) ^ 2) (pow_ne_zero 2 hD₁00_ne) := by
          apply sl2_ext <;> simp [J, diagSL2]
        calc b₁ ^ 2 = P₀ * diagSL2 ((D₁.1 0 0) ^ 2) (pow_ne_zero 2 hD₁00_ne) * P₀⁻¹ := hb₁_sq
          _ = P₀ * (J * diagSL2 ((D₁.1 0 0) ^ 2)⁻¹ (by linarith) * J⁻¹) * P₀⁻¹ := by rw [hJdiag]
          _ = (P₀ * J) * diagSL2 ((D₁.1 0 0) ^ 2)⁻¹ (by linarith) * (P₀ * J)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc]
    · have hμ : 1 < (D₁.1 0 0) ^ 2 := by nlinarith [sq_abs (D₁.1 0 0), abs_nonneg (D₁.1 0 0)]
      refine ⟨r1, r2, (D₁.1 0 0) ^ 2, hμ, P₀, hr1_ne0, hr2_ne0, hr12, ?_, hb₁_sq⟩
      exact ⟨σ / s, div_ne_zero hσ_ne (ne_of_gt hs_pos), rfl, rfl,
        1 / s, div_ne_zero one_ne_zero (ne_of_gt hs_pos), rfl, rfl⟩
  obtain ⟨βp, βm, μ, hμ, P, hβp0, hβm0, hβne, ⟨s1, hs1, hP00, hP10, s2, hs2, hP01, hP11⟩, hb₁_sq'⟩ := hex_diag
  rcases lt_or_gt_of_ne hβp0 with hβp_neg | hβp_pos
  · let Γ' := Γ.map (MulAut.conj J).toMonoidHom
    have ha_in_Γ' : a ∈ Γ' := by
      refine ⟨a⁻¹, Γ.inv_mem ha, ?_⟩
      change J * a⁻¹ * J⁻¹ = a
      apply sl2_ext <;> simp [a, J, diagSL2]
    have hb'_in_Γ' : J * b₁ ^ 2 * J⁻¹ ∈ Γ' := ⟨b₁ ^ 2, Γ.pow_mem hb₁_mem 2, rfl⟩
    have hβp'_pos : 0 < -(βp⁻¹) := neg_pos.mpr (inv_lt_zero.mpr hβp_neg)
    have hβm'_ne : -(βm⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hβm0)
    have hβ'_ne : -(βp⁻¹) ≠ -(βm⁻¹) := by
      intro heq; apply hβne; exact inv_inj.mp (neg_inj.mp heq)
    obtain ⟨b, hb_mem, hb00, hb01, hb10⟩ := good_b_of_pos_attr Γ' hlam a (J * b₁ ^ 2 * J⁻¹) rfl
      ha_in_Γ' hb'_in_Γ' (-(βp⁻¹)) (-(βm⁻¹)) μ hβp'_pos hβm'_ne hβ'_ne hμ (J * P)
      (-(βp * s1)) (neg_ne_zero.mpr (mul_ne_zero hβp0 hs1))
      (by simp only [sl2_mul_entry, J, mkSL2_00, mkSL2_01, hP10]; field_simp [hβp0]; ring)
      (by simp only [sl2_mul_entry, J, mkSL2_10, mkSL2_11, hP00]; ring)
      (-(βm * s2)) (neg_ne_zero.mpr (mul_ne_zero hβm0 hs2))
      (by simp only [sl2_mul_entry, J, mkSL2_00, mkSL2_01, hP11]; field_simp [hβm0]; ring)
      (by simp only [sl2_mul_entry, J, mkSL2_10, mkSL2_11, hP01]; ring)
      (by rw [hb₁_sq']; simp only [mul_inv_rev, mul_assoc])
    exact ⟨J, b, ha_in_Γ', hb_mem, hb00, hb01, hb10⟩
  · have hmap1 : Γ.map (MulAut.conj (1 : SL2)).toMonoidHom = Γ := by
      ext g; simp [Subgroup.mem_map]
    obtain ⟨b, hb_mem, hb00, hb01, hb10⟩ := good_b_of_pos_attr Γ hlam a (b₁ ^ 2) rfl
      ha (Γ.pow_mem hb₁_mem 2) βp βm μ hβp_pos hβm0 hβne hμ P s1 hs1 hP00 hP10 s2 hs2 hP01 hP11 hb₁_sq'
    exact ⟨1, b, by rwa [hmap1], by rwa [hmap1], hb00, hb01, hb10⟩

/-! ### Section 4: Avoidance of finitely many orbits via `g_k = a^k * b` -/

/-- Conjugating `Γ` by `M : SL2` preserves freeness, proper discontinuity, and cocompactness. -/
lemma conj_preserves_hypotheses (Γ : Subgroup SL2) (M : SL2)
    (hfree : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1 ∨ g.1 = -1)
    (hdisc : ∀ K : Set ℍ, IsCompact K →
      {g : SL2 | g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite)
    (hcpt : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K) :
    let Γ' := Γ.map (MulAut.conj M).toMonoidHom
    (∀ g ∈ Γ', ∀ z : ℍ, g • z = z → g = 1 ∨ g.1 = -1) ∧
    (∀ K : Set ℍ, IsCompact K →
      {g : SL2 | g ∈ Γ' ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite) ∧
    (∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ', g • z ∈ K) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ z hfix
    have hfix' : g • (M⁻¹ • z) = M⁻¹ • z := by
      have : (M * g * M⁻¹) • z = z := hfix
      calc g • (M⁻¹ • z) = M⁻¹ • ((M * g * M⁻¹) • z) := by simp [mul_smul]
        _ = M⁻¹ • z := by rw [this]
    rcases hfree g hg (M⁻¹ • z) hfix' with rfl | hneg
    · left; change M * 1 * M⁻¹ = 1; group
    · right
      change (M * g * M⁻¹).1 = -1
      have hm : (M * g * M⁻¹).1 = M.1 * g.1 * M⁻¹.1 := rfl
      rw [hm, hneg]
      simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
      have : M.1 * M⁻¹.1 = 1 := by change (M * M⁻¹).1 = 1; simp
      rw [this]
  · intro K hK
    let K' : Set ℍ := (fun z : ℍ => M⁻¹ • z) '' K
    have hK' : IsCompact K' := hK.image (continuous_const_smul M⁻¹)
    have hfin := hdisc K' hK'
    have hsub : {g : SL2 | g ∈ Γ.map (MulAut.conj M).toMonoidHom ∧
        (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty} ⊆
        (fun h : SL2 => M * h * M⁻¹) ''
          {h : SL2 | h ∈ Γ ∧ (((fun z : ℍ => h • z) '' K') ∩ K').Nonempty} := by
      rintro _ ⟨⟨h, hh, rfl⟩, ⟨w, ⟨z, hz, hwz⟩, hwK⟩⟩
      refine ⟨h, ⟨hh, ⟨M⁻¹ • w, ⟨M⁻¹ • z, ⟨z, hz, rfl⟩, ?_⟩, ⟨w, hwK, rfl⟩⟩⟩, rfl⟩
      have hwz' : (M * h * M⁻¹) • z = w := hwz
      calc h • (M⁻¹ • z) = M⁻¹ • ((M * h * M⁻¹) • z) := by simp [mul_smul]
        _ = M⁻¹ • w := by rw [hwz']
    exact (hfin.image _).subset hsub
  · obtain ⟨K, hK_cpt, hK_cov⟩ := hcpt
    refine ⟨(fun z : ℍ => M • z) '' K, hK_cpt.image (continuous_const_smul M), ?_⟩
    intro z
    obtain ⟨g, hg, hgz⟩ := hK_cov (M⁻¹ • z)
    refine ⟨M * g * M⁻¹, ⟨g, hg, rfl⟩, ⟨g • (M⁻¹ • z), hgz, ?_⟩⟩
    simp [mul_smul]

set_option maxHeartbeats 800000 in
/-- Key avoidance theorem in normalized coordinates: given `a = diagSL2 lam ∈ Γ` (`1 < lam`) and
`b ∈ Γ` with `0 < b.1 0 0`, `b.1 0 1 < 0`, `0 < b.1 1 0`, some `g_k = a^k * b ∈ Γ` is hyperbolic
and its axis avoids all `Γ`-orbits of `x : Fin n → ℍ`. -/
lemma avoid_finite_points_of_ab (Γ : Subgroup SL2)
    (hdisc : ∀ K : Set ℍ, IsCompact K →
      {g : SL2 | g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite)
    {lam : ℝ} (hlam : 1 < lam) (ha : diagSL2 lam (by positivity) ∈ Γ)
    {b : SL2} (hb : b ∈ Γ) (hp : 0 < b.1 0 0) (hq : b.1 0 1 < 0) (hr : 0 < b.1 1 0)
    (n : ℕ) (x : Fin n → ℍ) :
    ∃ g ∈ Γ, 2 < |Matrix.trace g.1| ∧ ∀ i : Fin n, ∀ h ∈ Γ, h • x i ∉ OMA.S_mo_195094.axis g := by
  have hlam0 : lam ≠ 0 := by positivity
  have hlam_pos : 0 < lam := by positivity
  set a : SL2 := diagSL2 lam hlam0
  set p : ℝ := b.1 0 0
  set q : ℝ := b.1 0 1
  set r : ℝ := b.1 1 0
  set s : ℝ := b.1 1 1
  have hdet_b : p * s - q * r = 1 := sl2_det b
  let g : ℕ → SL2 := fun k => a ^ k * b
  have hg_mem : ∀ k, g k ∈ Γ := fun k => Γ.mul_mem (Γ.pow_mem ha k) hb
  have hg_entries : ∀ k : ℕ,
      (g k).1 0 0 = lam ^ k * p ∧ (g k).1 0 1 = lam ^ k * q ∧
      (g k).1 1 0 = (lam ^ k)⁻¹ * r ∧ (g k).1 1 1 = (lam ^ k)⁻¹ * s := by
    intro k
    have hap : a ^ k = diagSL2 (lam ^ k) (pow_ne_zero k hlam0) := diagSL2_pow lam hlam0 k
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [g]; rw [hap]; simp [diagSL2, p, q, r, s])
  have hL_gt1 : 1 < lam ^ 2 := by nlinarith
  have hL_pos : 0 < lam ^ 2 := by positivity
  have hL_ne0 : lam ^ 2 ≠ 0 := ne_of_gt hL_pos
  have hpow2 : ∀ k : ℕ, (lam ^ 2) ^ k = lam ^ (2 * k) := fun k => by rw [← pow_mul]
  -- Pick K₀ large enough for all uniform estimates on g k
  have hlam_inf : Tendsto (fun k : ℕ => lam ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hlam
  have hL_inf : Tendsto (fun k : ℕ => lam ^ (2 * k)) atTop atTop := by
    simp_rw [← hpow2]; exact tendsto_pow_atTop_atTop_of_one_lt hL_gt1
  have hinv_0 : Tendsto (fun k : ℕ => (lam ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlam_inf
  have hev1 : ∀ᶠ k in atTop, 3 < lam ^ k * p :=
    (hlam_inf.atTop_mul_const hp).eventually (eventually_gt_atTop 3)
  have hev2 : ∀ᶠ k in atTop, |(lam ^ k)⁻¹ * s| < 1 := by
    have h0 : Tendsto (fun k : ℕ => |(lam ^ k)⁻¹ * s|) atTop (𝓝 0) := by
      simpa using (hinv_0.mul_const s).abs
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ k in atTop, |s| < (1 / 4) * lam ^ (2 * k) * p := by
    have hinf : Tendsto (fun k : ℕ => (1 / 4) * lam ^ (2 * k) * p) atTop atTop :=
      ((hL_inf.const_mul_atTop (by norm_num)).atTop_mul_const hp)
    exact hinf.eventually (eventually_gt_atTop |s|)
  have hev4 : ∀ᶠ k in atTop, 4 * (-q / r) < (1 / 4) * ((3 / 4) * (p / r)) ^ 2 * lam ^ (2 * k) := by
    have hc : 0 < (1 / 4) * ((3 / 4) * (p / r)) ^ 2 := by positivity
    exact (hL_inf.const_mul_atTop hc).eventually (eventually_gt_atTop (4 * (-q / r)))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (((hev1.and hev2).and hev3).and hev4)
  -- Uniform constants independent of k
  let u_low : ℝ := (4 / 5) * (-q / p)
  let u_hi : ℝ := (16 / 9) * (-q / p)
  let v_low : ℝ := (9 / 16) * (p / r)
  let v_hi : ℝ := (5 / 4) * (p / r)
  have hmq_pos : 0 < -q := by linarith
  have hu_low_pos : 0 < u_low := by dsimp [u_low]; positivity
  have hu_hi_pos : 0 < u_hi := by dsimp [u_hi]; positivity
  have hv_low_pos : 0 < v_low := by dsimp [v_low]; positivity
  have hv_hi_pos : 0 < v_hi := by dsimp [v_hi]; positivity
  let C_ang : ℝ := (1024 / 81) * (-q * r)
  have hC_ang_pos : 0 < C_ang := by dsimp [C_ang]; positivity
  let c₀ : ℝ := Real.sqrt (1 / (8 * (1 + C_ang ^ 2)))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hc₀_sq : c₀ ^ 2 = 1 / (8 * (1 + C_ang ^ 2)) := Real.sq_sqrt (by positivity)
  let R₀ : ℝ := 2 * Real.arsinh ((2 * lam ^ 2 + 1) / (2 * Real.sqrt c₀))
  -- Pick J₁ : ℕ so (lam^2)^(-J₁) ≤ min (u_low / lam^2) (1 / v_hi)
  have hL_inv_0 : Tendsto (fun m : ℕ => ((lam ^ 2) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hL_gt1)
  have hev_J₁ : ∀ᶠ m : ℕ in atTop, ((lam ^ 2) ^ m)⁻¹ < min (u_low / lam ^ 2) (1 / v_hi) :=
    hL_inv_0.eventually (gt_mem_nhds (lt_min (div_pos hu_low_pos hL_pos) (div_pos one_pos hv_hi_pos)))
  obtain ⟨J₁, hJ₁⟩ := hev_J₁.exists
  -- Step 4a: Hyperbolicity and explicit axis equation for k ≥ K₀
  have htr_gt : ∀ k ≥ K₀, 2 < Matrix.trace (g k).1 ∧ Matrix.trace (g k).1 < 2 * p * lam ^ k := by
    intro k hk
    obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := hK₀ k hk
    rw [sl2_trace, (hg_entries k).1, (hg_entries k).2.2.2]
    have h2' := abs_lt.mp h2
    constructor <;> linarith
  have haxis_eq : ∀ k ≥ K₀, ∀ z : ℍ, z ∈ OMA.S_mo_195094.axis (g k) ↔
      r * (z.re ^ 2 + z.im ^ 2) - (lam ^ (2 * k) * p - s) * z.re - lam ^ (2 * k) * q = 0 := by
    intro k hk z
    obtain ⟨⟨⟨_, _⟩, h3⟩, h4⟩ := hK₀ k hk
    have htr := htr_gt k hk
    let S_k : ℝ := (lam ^ (2 * k) * p - s) / r
    let P_k : ℝ := -(lam ^ (2 * k) * q) / r
    have hS_lo : (3 / 4) * (p / r) * lam ^ (2 * k) ≤ S_k := by
      have hs_le : s ≤ (1 / 4) * lam ^ (2 * k) * p := le_trans (le_abs_self s) (le_of_lt h3)
      dsimp [S_k]; rw [le_div_iff₀ hr]
      have : (3 / 4) * (p / r) * lam ^ (2 * k) * r = (3 / 4) * lam ^ (2 * k) * p := by
        field_simp [ne_of_gt hr]
      linarith
    have hP_pos : 0 < P_k := by dsimp [P_k]; rw [← mul_neg]; positivity
    have hS_pos : 0 < S_k := lt_of_lt_of_le (by positivity) hS_lo
    have h4P_le : 4 * P_k < (1 / 4) * S_k ^ 2 := by
      have h1 : 4 * P_k = 4 * (-q / r) * lam ^ (2 * k) := by dsimp [P_k]; ring
      have h2 : ((3 / 4) * (p / r)) ^ 2 * lam ^ (2 * k) * lam ^ (2 * k) ≤ S_k ^ 2 := by
        have hlo0 : 0 ≤ (3 / 4) * (p / r) * lam ^ (2 * k) := by positivity
        nlinarith only [hS_lo, hlo0]
      rw [h1]
      have hLk : 0 < lam ^ (2 * k) := by positivity
      have h4' : 4 * (-q / r) * lam ^ (2 * k) <
          (1 / 4) * ((3 / 4) * (p / r)) ^ 2 * lam ^ (2 * k) * lam ^ (2 * k) := by
        nlinarith only [h4, hLk]
      linarith
    have hdisc_pos : 0 < S_k ^ 2 - 4 * P_k := by nlinarith only [h4P_le, sq_nonneg S_k, hS_pos]
    let Δ_k := Real.sqrt (S_k ^ 2 - 4 * P_k)
    have hΔ_pos : 0 < Δ_k := Real.sqrt_pos.mpr hdisc_pos
    have hΔ_sq : Δ_k ^ 2 = S_k ^ 2 - 4 * P_k := Real.sq_sqrt (le_of_lt hdisc_pos)
    let u_k := (S_k - Δ_k) / 2
    let v_k := (S_k + Δ_k) / 2
    have huv : u_k < v_k := by dsimp [u_k, v_k]; linarith
    have hsum : u_k + v_k = S_k := by dsimp [u_k, v_k]; ring
    have hprod : u_k * v_k = P_k := by
      dsimp [u_k, v_k]
      calc (S_k - Δ_k) / 2 * ((S_k + Δ_k) / 2) = (S_k ^ 2 - Δ_k ^ 2) / 4 := by ring
        _ = (S_k ^ 2 - (S_k ^ 2 - 4 * P_k)) / 4 := by rw [hΔ_sq]
        _ = P_k := by ring
    have hquad : ∀ X : ℝ, X ^ 2 - S_k * X + P_k = 0 →
        (g k).1 1 0 * X ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * X - (g k).1 0 1 = 0 := by
      intro X hX
      rw [(hg_entries k).1, (hg_entries k).2.1, (hg_entries k).2.2.1, (hg_entries k).2.2.2]
      have hLk0 : lam ^ k ≠ 0 := pow_ne_zero k hlam0
      have hL2k : lam ^ (2 * k) = (lam ^ k) ^ 2 := by rw [pow_mul', sq]
      have hX' : r * X ^ 2 - (lam ^ (2 * k) * p - s) * X - lam ^ (2 * k) * q = 0 := by
        dsimp [S_k, P_k] at hX
        have hmul := congrArg (· * r) hX
        field_simp [ne_of_gt hr] at hmul
        linarith
      rw [hL2k] at hX'
      field_simp [hLk0]
      linarith
    have hfix_u : (g k).1 1 0 * u_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * u_k - (g k).1 0 1 = 0 := by
      apply hquad; rw [← hsum, ← hprod]; ring
    have hfix_v : (g k).1 1 0 * v_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * v_k - (g k).1 0 1 = 0 := by
      apply hquad; rw [← hsum, ← hprod]; ring
    have htr_abs : 2 < |Matrix.trace (g k).1| := by rw [abs_of_pos (by linarith [htr.1])]; exact htr.1
    rw [axis_of_real_fixed_pts (g k) huv hfix_u hfix_v htr_abs z]
    have heq : (z.re - u_k) * (z.re - v_k) + z.im ^ 2 =
        (r * (z.re ^ 2 + z.im ^ 2) - (lam ^ (2 * k) * p - s) * z.re - lam ^ (2 * k) * q) / r := by
      have h1 : (z.re - u_k) * (z.re - v_k) + z.im ^ 2 = z.re ^ 2 + z.im ^ 2 - S_k * z.re + P_k := by
        rw [← hsum, ← hprod]; ring
      rw [h1]; dsimp [S_k, P_k]; field_simp [ne_of_gt hr]; ring
    rw [heq, div_eq_zero_iff]
    simp [ne_of_gt hr]
  -- Step 4b: Fundamental domain reduction into the fixed compact ball closedBall I R₀!
  have hreduce : ∀ k ≥ K₀, ∀ z ∈ OMA.S_mo_195094.axis (g k),
      ∃ (t : ℤ) (j : ℤ),
        -(J₁ : ℤ) ≤ j ∧ -(J₁ : ℤ) ≤ (k : ℤ) - j ∧
        (a ^ (-j) * (g k) ^ t) • z ∈ Metric.closedBall UpperHalfPlane.I R₀ := by
    intro k hk z hz
    obtain ⟨⟨⟨_, _⟩, h3⟩, h4⟩ := hK₀ k hk
    have htr := htr_gt k hk
    let S_k : ℝ := (lam ^ (2 * k) * p - s) / r
    let P_k : ℝ := -(lam ^ (2 * k) * q) / r
    have hS_lo : (3 / 4) * (p / r) * lam ^ (2 * k) ≤ S_k := by
      have hs_le : s ≤ (1 / 4) * lam ^ (2 * k) * p := le_trans (le_abs_self s) (le_of_lt h3)
      dsimp [S_k]; rw [le_div_iff₀ hr]
      have : (3 / 4) * (p / r) * lam ^ (2 * k) * r = (3 / 4) * lam ^ (2 * k) * p := by
        field_simp [ne_of_gt hr]
      linarith
    have hS_hi : S_k ≤ (5 / 4) * (p / r) * lam ^ (2 * k) := by
      have hs_ge : -((1 / 4) * lam ^ (2 * k) * p) ≤ s := by linarith [neg_abs_le s]
      dsimp [S_k]; rw [div_le_iff₀ hr]
      have : (5 / 4) * (p / r) * lam ^ (2 * k) * r = (5 / 4) * lam ^ (2 * k) * p := by
        field_simp [ne_of_gt hr]
      linarith
    have hP_pos : 0 < P_k := by dsimp [P_k]; rw [← mul_neg]; positivity
    have hS_pos : 0 < S_k := lt_of_lt_of_le (by positivity) hS_lo
    have h4P_le : 4 * P_k < (1 / 4) * S_k ^ 2 := by
      have h1 : 4 * P_k = 4 * (-q / r) * lam ^ (2 * k) := by dsimp [P_k]; ring
      have h2 : ((3 / 4) * (p / r)) ^ 2 * lam ^ (2 * k) * lam ^ (2 * k) ≤ S_k ^ 2 := by
        have hlo0 : 0 ≤ (3 / 4) * (p / r) * lam ^ (2 * k) := by positivity
        nlinarith only [hS_lo, hlo0]
      rw [h1]
      have hLk : 0 < lam ^ (2 * k) := by positivity
      have h4' : 4 * (-q / r) * lam ^ (2 * k) <
          (1 / 4) * ((3 / 4) * (p / r)) ^ 2 * lam ^ (2 * k) * lam ^ (2 * k) := by
        nlinarith only [h4, hLk]
      linarith
    have hdisc_pos : 0 < S_k ^ 2 - 4 * P_k := by nlinarith only [h4P_le, sq_nonneg S_k, hS_pos]
    let Δ_k := Real.sqrt (S_k ^ 2 - 4 * P_k)
    have hΔ_pos : 0 < Δ_k := Real.sqrt_pos.mpr hdisc_pos
    have hΔ_sq : Δ_k ^ 2 = S_k ^ 2 - 4 * P_k := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hΔ_lo : (1 / 2) * S_k < Δ_k := by
      have h1 : ((1 / 2) * S_k) ^ 2 < Δ_k ^ 2 := by rw [hΔ_sq]; nlinarith only [h4P_le, hS_pos]
      nlinarith only [h1, hΔ_pos, hS_pos]
    have hΔ_hi : Δ_k < S_k := by
      have h1 : Δ_k ^ 2 < S_k ^ 2 := by rw [hΔ_sq]; linarith
      nlinarith only [h1, hΔ_pos, hS_pos]
    let u_k := (S_k - Δ_k) / 2
    let v_k := (S_k + Δ_k) / 2
    have hu_pos : 0 < u_k := by dsimp [u_k]; linarith
    have huv : u_k < v_k := by dsimp [u_k, v_k]; linarith
    have hsum : u_k + v_k = S_k := by dsimp [u_k, v_k]; ring
    have hprod : u_k * v_k = P_k := by
      dsimp [u_k, v_k]
      calc (S_k - Δ_k) / 2 * ((S_k + Δ_k) / 2) = (S_k ^ 2 - Δ_k ^ 2) / 4 := by ring
        _ = (S_k ^ 2 - (S_k ^ 2 - 4 * P_k)) / 4 := by rw [hΔ_sq]
        _ = P_k := by ring
    have hv_lo_S : (3 / 4) * S_k ≤ v_k := by dsimp [v_k]; linarith
    have hv_hi_S : v_k ≤ S_k := by dsimp [v_k]; linarith
    have hv_lo : v_low * lam ^ (2 * k) ≤ v_k := by dsimp [v_low]; linarith
    have hv_hi_b : v_k ≤ v_hi * lam ^ (2 * k) := by dsimp [v_hi]; linarith
    have hvu_lo : (1 / 2) * v_k ≤ v_k - u_k := by dsimp [u_k, v_k]; linarith
    have hu_lo : u_low ≤ u_k := by
      have h1 : P_k ≤ u_k * S_k := by nlinarith only [hprod, hv_hi_S, hu_pos]
      have h2 : u_low * ((5 / 4) * (p / r) * lam ^ (2 * k)) = P_k := by
        dsimp [u_low, P_k]; field_simp [ne_of_gt hp, ne_of_gt hr]
      have h3' : 0 < (5 / 4) * (p / r) * lam ^ (2 * k) := by positivity
      nlinarith only [h1, h2, hS_hi, hu_pos, h3']
    have hu_hi_b : u_k ≤ u_hi := by
      have h1 : u_k * ((3 / 4) * S_k) ≤ P_k := by nlinarith only [hprod, hv_lo_S, hu_pos]
      have h2 : u_hi * ((3 / 4) * ((3 / 4) * (p / r) * lam ^ (2 * k))) = P_k := by
        dsimp [u_hi, P_k]; field_simp [ne_of_gt hp, ne_of_gt hr]; ring
      have h3' : 0 < (3 / 4) * (p / r) * lam ^ (2 * k) := by positivity
      nlinarith only [h1, h2, hS_lo, hu_pos, h3']
    -- Diagonalize g k via M_k = (v_k - u_k)^{-1/2} [[1, -v_k], [1, -u_k]]
    have hvu_pos : 0 < v_k - u_k := sub_pos.mpr huv
    let sk := Real.sqrt (v_k - u_k)
    have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hvu_pos
    have hsk_ne : sk ≠ 0 := ne_of_gt hsk_pos
    have hsk2 : sk ^ 2 = v_k - u_k := Real.sq_sqrt (le_of_lt hvu_pos)
    let M_k : SL2 := mkSL2 (1 / sk) (-v_k / sk) (1 / sk) (-u_k / sk) (by
      have : (1 / sk) * (-u_k / sk) - (-v_k / sk) * (1 / sk) = (v_k - u_k) / sk ^ 2 := by ring
      rw [this, hsk2, div_self (ne_of_gt hvu_pos)])
    have hquad : ∀ X : ℝ, X ^ 2 - S_k * X + P_k = 0 →
        (g k).1 1 0 * X ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * X - (g k).1 0 1 = 0 := by
      intro X hX
      rw [(hg_entries k).1, (hg_entries k).2.1, (hg_entries k).2.2.1, (hg_entries k).2.2.2]
      have hLk0 : lam ^ k ≠ 0 := pow_ne_zero k hlam0
      have hL2k : lam ^ (2 * k) = (lam ^ k) ^ 2 := by rw [pow_mul', sq]
      have hX' : r * X ^ 2 - (lam ^ (2 * k) * p - s) * X - lam ^ (2 * k) * q = 0 := by
        dsimp [S_k, P_k] at hX
        have hmul := congrArg (· * r) hX
        field_simp [ne_of_gt hr] at hmul; linarith
      rw [hL2k] at hX'; field_simp [hLk0]; linarith
    have hfix_u : (g k).1 1 0 * u_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * u_k - (g k).1 0 1 = 0 := by
      apply hquad; rw [← hsum, ← hprod]; ring
    have hfix_v : (g k).1 1 0 * v_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * v_k - (g k).1 0 1 = 0 := by
      apply hquad; rw [← hsum, ← hprod]; ring
    let D_k : SL2 := M_k * g k * M_k⁻¹
    have hD01 : D_k.1 0 1 = 0 := by
      dsimp only [D_k]
      simp only [sl2_mul_entry, sl2_inv_01, sl2_inv_11, M_k, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      have heq : (1 / sk * (g k).1 0 0 + -v_k / sk * (g k).1 1 0) * -(-v_k / sk) +
          (1 / sk * (g k).1 0 1 + -v_k / sk * (g k).1 1 1) * (1 / sk) =
          -((g k).1 1 0 * v_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * v_k - (g k).1 0 1) / sk ^ 2 := by ring
      rw [heq, hfix_v, neg_zero, zero_div]
    have hD10 : D_k.1 1 0 = 0 := by
      dsimp only [D_k]
      simp only [sl2_mul_entry, sl2_inv_00, sl2_inv_10, M_k, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      have heq : (1 / sk * (g k).1 0 0 + -u_k / sk * (g k).1 1 0) * (-u_k / sk) +
          (1 / sk * (g k).1 0 1 + -u_k / sk * (g k).1 1 1) * -(1 / sk) =
          ((g k).1 1 0 * u_k ^ 2 + ((g k).1 1 1 - (g k).1 0 0) * u_k - (g k).1 0 1) / sk ^ 2 := by ring
      rw [heq, hfix_u, zero_div]
    have hDdet : D_k.1 0 0 * D_k.1 1 1 = 1 := by
      have := sl2_det D_k; rw [hD01, hD10] at this; linarith
    have hd_ne : D_k.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hDdet
    have hd11 : D_k.1 1 1 = (D_k.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDdet
    have hD_eq : D_k = diagSL2 (D_k.1 0 0) hd_ne := by
      apply sl2_ext <;> simp [diagSL2, hD01, hD10, hd11]
    have hDtr : D_k.1 0 0 + (D_k.1 0 0)⁻¹ = Matrix.trace (g k).1 := by
      have ht : Matrix.trace D_k.1 = Matrix.trace (g k).1 := sl2_trace_conj M_k (g k)
      rw [sl2_trace, hd11] at ht; exact ht
    have hd_pos : 0 < D_k.1 0 0 := by
      by_contra hle; push Not at hle
      have hneg : D_k.1 0 0 < 0 := lt_of_le_of_ne hle hd_ne
      have hinv_neg : (D_k.1 0 0)⁻¹ < 0 := inv_lt_zero.mpr hneg
      linarith [htr.1]
    let μ_k : ℝ := max (D_k.1 0 0) (D_k.1 0 0)⁻¹
    have hμ_gt1 : 1 < μ_k := by
      have hne1 : D_k.1 0 0 ≠ 1 := by intro h1; rw [h1] at hDtr; linarith [htr.1]
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact lt_of_lt_of_le ((one_lt_inv₀ hd_pos).mpr hlt) (le_max_right _ _)
      · exact lt_of_lt_of_le hgt (le_max_left _ _)
    have hμ_lt_tr : μ_k < 2 * p * lam ^ k := by
      have hinv_pos : 0 < (D_k.1 0 0)⁻¹ := inv_pos.mpr hd_pos
      have h1 : D_k.1 0 0 < Matrix.trace (g k).1 := by linarith
      have h2 : (D_k.1 0 0)⁻¹ < Matrix.trace (g k).1 := by linarith
      exact lt_trans (max_lt h1 h2) htr.2
    -- Map z ∈ axis (g k) to M_k • z on the imaginary axis
    have hMz_re : (M_k • z).re = 0 := by
      have hMz_ax : M_k • z ∈ OMA.S_mo_195094.axis D_k := by
        rw [sl2_axis_conj M_k (g k) (M_k • z), inv_smul_smul]; exact hz
      rw [hD_eq] at hMz_ax
      rcases lt_or_gt_of_ne (show D_k.1 0 0 ≠ 1 by intro h1; rw [h1] at hDtr; linarith [htr.1]) with hlt | hgt
      · have hinv_gt : 1 < (D_k.1 0 0)⁻¹ := (one_lt_inv₀ hd_pos).mpr hlt
        have heq' : diagSL2 (D_k.1 0 0) hd_ne = (diagSL2 (D_k.1 0 0)⁻¹ (by positivity))⁻¹ := by
          apply sl2_ext <;> simp [diagSL2]
        rw [heq', sl2_axis_inv, axis_diagSL2 hinv_gt] at hMz_ax; exact hMz_ax
      · exact (axis_diagSL2 hgt (M_k • z)).mp hMz_ax
    -- Shift M_k • z by a power of D_k so its imaginary part T lies in [1, μ_k^2]
    let Y : ℝ := (M_k • z).im
    have hY_pos : 0 < Y := (M_k • z).im_pos
    have hμ2_gt1 : 1 < μ_k ^ 2 := by nlinarith only [hμ_gt1]
    have hlogμ2_pos : 0 < Real.log (μ_k ^ 2) := Real.log_pos hμ2_gt1
    let e : ℤ := ⌊Real.log Y / Real.log (μ_k ^ 2)⌋
    let t : ℤ := if 1 < D_k.1 0 0 then -e else e
    let T : ℝ := ((D_k.1 0 0) ^ t) ^ 2 * Y
    have hT_eq : T = Y / (μ_k ^ 2) ^ e := by
      have hzpow_sq : ∀ x : ℝ, (x ^ e) ^ 2 = (x ^ 2) ^ e := fun x => by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      dsimp only [T, t, μ_k]
      split_ifs with hgt
      · have hinv_lt : (D_k.1 0 0)⁻¹ < D_k.1 0 0 := lt_trans (inv_lt_one_of_one_lt₀ hgt) hgt
        rw [max_eq_left (le_of_lt hinv_lt), zpow_neg, inv_pow, hzpow_sq, div_eq_inv_mul]
      · have hlt : D_k.1 0 0 < 1 := lt_of_le_of_ne (not_lt.mp hgt) (by intro h1; rw [h1] at hDtr; linarith [htr.1])
        have hinv_gt : D_k.1 0 0 < (D_k.1 0 0)⁻¹ := lt_trans hlt ((one_lt_inv₀ hd_pos).mpr hlt)
        rw [max_eq_right (le_of_lt hinv_gt), inv_pow, inv_zpow, div_eq_inv_mul, inv_inv, hzpow_sq]
    have hT_bounds : 1 ≤ T ∧ T ≤ μ_k ^ 2 := by
      rw [hT_eq]
      have he_le : (e : ℝ) ≤ Real.log Y / Real.log (μ_k ^ 2) := Int.floor_le _
      have he_lt : Real.log Y / Real.log (μ_k ^ 2) < (e : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : Real.log (μ_k ^ 2) * (e : ℝ) ≤ Real.log Y := by
        rw [mul_comm]; exact (le_div_iff₀ hlogμ2_pos).mp he_le
      have h2 : Real.log Y < Real.log (μ_k ^ 2) * ((e : ℝ) + 1) := by
        rw [mul_comm]; exact (div_lt_iff₀ hlogμ2_pos).mp he_lt
      have hexp1 : (μ_k ^ 2) ^ e ≤ Y := by
        have := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hY_pos, ← Real.rpow_def_of_pos (by positivity : 0 < μ_k ^ 2),
          Real.rpow_intCast] at this
        exact this
      have hexp2 : Y ≤ (μ_k ^ 2) ^ (e + 1) := by
        have := Real.exp_le_exp.mpr (le_of_lt h2)
        rw [Real.exp_log hY_pos, ← Real.rpow_def_of_pos (by positivity : 0 < μ_k ^ 2)] at this
        have hcast : ((e : ℝ) + 1) = ((e + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_intCast] at this
        exact this
      have hden_pos : 0 < (μ_k ^ 2) ^ e := zpow_pos (by positivity) e
      refine ⟨(one_le_div hden_pos).mpr hexp1, (div_le_iff₀ hden_pos).mpr ?_⟩
      rw [zpow_add_one₀ (by positivity)] at hexp2
      linarith
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_bounds.1
    -- Let z' := (g k)^t • z; compute z'.re and z'.im explicitly in terms of T
    let z' : ℍ := (g k) ^ t • z
    have hMz'_eq : ((M_k • z' : ℍ) : ℂ) = Complex.I * (T : ℂ) := by
      have hact : M_k • z' = D_k ^ t • (M_k • z) := by
        have hconj_pow : M_k * (g k) ^ t * M_k⁻¹ = D_k ^ t := by
          dsimp only [D_k]
          exact map_zpow (MulAut.conj M_k) (g k) t
        calc M_k • z' = (M_k * (g k) ^ t * M_k⁻¹) • (M_k • z) := by simp [z', mul_smul]
          _ = D_k ^ t • (M_k • z) := by rw [hconj_pow]
      rw [hact, hD_eq, diagSL2_zpow, diagSL2_smul_coe]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, sub_zero, mul_zero]
        change ((D_k.1 0 0) ^ t) ^ 2 * (M_k • z).re = 0
        rw [hMz_re, mul_zero]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, add_zero, zero_add, one_mul]
        change ((D_k.1 0 0) ^ t) ^ 2 * Y = T
        rfl
    have hz'_eq : (z' : ℂ) = (((v_k + T ^ 2 * u_k) / (1 + T ^ 2) : ℝ) : ℂ) +
        (((T * (v_k - u_k)) / (1 + T ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hz'_act : z' = M_k⁻¹ • (M_k • z') := (inv_smul_smul M_k z').symm
      rw [hz'_act, sl2_smul_coe, hMz'_eq]
      simp only [sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11, M_k, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
      have hskC : (sk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsk_ne
      have hden1 : ((-(1 / sk) : ℝ) : ℂ) * (Complex.I * (T : ℂ)) + ((1 / sk : ℝ) : ℂ) =
          (1 - (T : ℂ) * Complex.I) / (sk : ℂ) := by push_cast; field_simp [hskC]; ring
      have hnum1 : ((-u_k / sk : ℝ) : ℂ) * (Complex.I * (T : ℂ)) + ((-(-v_k / sk) : ℝ) : ℂ) =
          ((v_k : ℂ) - (u_k : ℂ) * (T : ℂ) * Complex.I) / (sk : ℂ) := by push_cast; field_simp [hskC]; ring
      rw [hden1, hnum1, div_div_div_cancel_right₀ hskC]
      have h1T : (1 : ℂ) - (T : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have h1T2 : (1 : ℝ) + T ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff h1T]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_sub]
        field_simp [h1T2]; ring
      · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_sub]
        field_simp [h1T2]; ring
    -- Clean re/im extraction from hz'_eq:
    have hz'_re : z'.re = (v_k + T ^ 2 * u_k) / (1 + T ^ 2) := by
      have h1 := congrArg Complex.re hz'_eq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h1
      exact h1
    have hz'_im : z'.im = (T * (v_k - u_k)) / (1 + T ^ 2) := by
      have h1 := congrArg Complex.im hz'_eq
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add] at h1
      exact h1
    -- Norm and angle bounds on z'
    have hnorm_sq : z'.re ^ 2 + z'.im ^ 2 = (v_k ^ 2 + T ^ 2 * u_k ^ 2) / (1 + T ^ 2) := by
      rw [hz'_re, hz'_im]
      have h1T2 : 1 + T ^ 2 ≠ 0 := by positivity
      field_simp [h1T2]; ring
    have hnorm_lo : u_k ^ 2 ≤ z'.re ^ 2 + z'.im ^ 2 := by
      rw [hnorm_sq, le_div_iff₀ (by positivity : 0 < 1 + T ^ 2)]
      nlinarith only [huv, hu_pos, sq_nonneg T]
    have hnorm_hi : z'.re ^ 2 + z'.im ^ 2 ≤ v_k ^ 2 := by
      rw [hnorm_sq, div_le_iff₀ (by positivity : 0 < 1 + T ^ 2)]
      have hu2 : u_k ^ 2 ≤ v_k ^ 2 := by nlinarith only [huv, hu_pos]
      nlinarith only [hu2, sq_nonneg T]
    have hTu_le : T * u_k ≤ C_ang * v_k := by
      have hT_le : T ≤ 4 * p ^ 2 * lam ^ (2 * k) := by
        have h1 : μ_k ^ 2 ≤ (2 * p * lam ^ k) ^ 2 := by nlinarith only [hμ_lt_tr, hμ_gt1]
        have h2 : (2 * p * lam ^ k) ^ 2 = 4 * p ^ 2 * lam ^ (2 * k) := by rw [pow_mul', sq]; ring
        linarith [hT_bounds.2]
      have hLk_le : lam ^ (2 * k) ≤ (16 / 9) * (r / p) * v_k := by
        have hmul : (16 / 9) * (r / p) * ((9 / 16) * (p / r) * lam ^ (2 * k)) = lam ^ (2 * k) := by
          field_simp [ne_of_gt hp, ne_of_gt hr]
        have hle := mul_le_mul_of_nonneg_left hv_lo (show 0 ≤ (16 / 9) * (r / p) by positivity)
        dsimp [v_low] at hle; linarith
      have hT_le' : T ≤ 4 * p ^ 2 * ((16 / 9) * (r / p) * v_k) := by
        have hp2 : 0 ≤ 4 * p ^ 2 := by positivity
        nlinarith only [hT_le, hLk_le, hp2]
      have hprod_le : T * u_k ≤ (4 * p ^ 2 * ((16 / 9) * (r / p) * v_k)) * u_hi :=
        mul_le_mul hT_le' hu_hi_b (le_of_lt hu_pos) (by positivity)
      have heqC : (4 * p ^ 2 * ((16 / 9) * (r / p) * v_k)) * u_hi = C_ang * v_k := by
        dsimp [u_hi, C_ang]; field_simp [ne_of_gt hp]; ring
      linarith
    have hangle : c₀ ^ 2 * (z'.re ^ 2 + z'.im ^ 2) ≤ z'.im ^ 2 := by
      rw [hnorm_sq, hz'_im, hc₀_sq]
      have h1T2_pos : 0 < 1 + T ^ 2 := by positivity
      have h1T2_le : 1 + T ^ 2 ≤ 2 * T ^ 2 := by nlinarith only [hT_bounds.1]
      have hnum_ge : (1 / 4) * v_k ^ 2 ≤ (v_k - u_k) ^ 2 := by nlinarith only [hvu_lo, huv, hu_pos]
      have hden_le : v_k ^ 2 + T ^ 2 * u_k ^ 2 ≤ (1 + C_ang ^ 2) * v_k ^ 2 := by
        have hTu_nn : 0 ≤ T * u_k := by positivity
        have hTu2 : (T * u_k) ^ 2 ≤ (C_ang * v_k) ^ 2 := by
          nlinarith only [hTu_le, hTu_nn]
        nlinarith only [hTu2]
      rw [div_mul_div_comm, one_mul, div_pow (T * (v_k - u_k)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul1 : (v_k ^ 2 + T ^ 2 * u_k ^ 2) * (1 + T ^ 2) ≤
          ((1 + C_ang ^ 2) * v_k ^ 2) * (2 * T ^ 2) :=
        mul_le_mul hden_le h1T2_le (le_of_lt h1T2_pos) (by positivity)
      have hmul2 : ((1 + C_ang ^ 2) * v_k ^ 2) * (2 * T ^ 2) ≤
          (T * (v_k - u_k)) ^ 2 * (8 * (1 + C_ang ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hnum_ge (show 0 ≤ 8 * (1 + C_ang ^ 2) * T ^ 2 by positivity)
        have hL : 8 * (1 + C_ang ^ 2) * T ^ 2 * (1 / 4 * v_k ^ 2) =
            ((1 + C_ang ^ 2) * v_k ^ 2) * (2 * T ^ 2) := by ring
        have hR : 8 * (1 + C_ang ^ 2) * T ^ 2 * (v_k - u_k) ^ 2 =
            (T * (v_k - u_k)) ^ 2 * (8 * (1 + C_ang ^ 2)) := by ring
        linarith
      have hmul3 : (1 + T ^ 2) ^ 2 = (1 + T ^ 2) * (1 + T ^ 2) := sq _
      have h1T2_nn : 0 ≤ 1 + T ^ 2 := le_of_lt h1T2_pos
      nlinarith only [hmul1, hmul2, hmul3, h1T2_nn]
    -- Rescale z' by a^(-j) where j = ⌊log N / log(lam^2)⌋
    let N : ℝ := Real.sqrt (z'.re ^ 2 + z'.im ^ 2)
    have hN_lo_u : u_k ≤ N := by
      have := Real.sqrt_le_sqrt hnorm_lo
      rwa [Real.sqrt_sq (le_of_lt hu_pos)] at this
    have hN_hi_v : N ≤ v_k := by
      have := Real.sqrt_le_sqrt hnorm_hi
      rwa [Real.sqrt_sq (by linarith : 0 ≤ v_k)] at this
    have hN_pos : 0 < N := lt_of_lt_of_le hu_pos hN_lo_u
    have hN_sq : N ^ 2 = z'.re ^ 2 + z'.im ^ 2 := Real.sq_sqrt (by positivity)
    have hlogL_pos : 0 < Real.log (lam ^ 2) := Real.log_pos hL_gt1
    let j : ℤ := ⌊Real.log N / Real.log (lam ^ 2)⌋
    have hj_bounds : (lam ^ 2) ^ j ≤ N ∧ N < (lam ^ 2) ^ (j + 1) := by
      have h1 : Real.log (lam ^ 2) * (j : ℝ) ≤ Real.log N := by
        rw [mul_comm]; exact (le_div_iff₀ hlogL_pos).mp (Int.floor_le _)
      have h2 : Real.log N < Real.log (lam ^ 2) * ((j : ℝ) + 1) := by
        rw [mul_comm]; exact (div_lt_iff₀ hlogL_pos).mp (Int.lt_floor_add_one _)
      constructor
      · have := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hN_pos, ← Real.rpow_def_of_pos hL_pos, Real.rpow_intCast] at this
        exact this
      · have := Real.exp_lt_exp.mpr h2
        rw [Real.exp_log hN_pos, ← Real.rpow_def_of_pos hL_pos] at this
        have hcast : ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_intCast] at this
        exact this
    have hj_ge : -(J₁ : ℤ) ≤ j := by
      have h1 : u_low / lam ^ 2 < (lam ^ 2) ^ j := by
        have := hj_bounds.2
        rw [zpow_add_one₀ hL_ne0] at this
        have : u_low < (lam ^ 2) ^ j * lam ^ 2 := lt_of_le_of_lt (le_trans hu_lo hN_lo_u) this
        exact (div_lt_iff₀ hL_pos).mpr this
      have h2 : (lam ^ 2) ^ (-(J₁ : ℤ)) < (lam ^ 2) ^ j := by
        rw [zpow_neg, zpow_natCast]
        exact lt_trans (lt_of_lt_of_le hJ₁ (min_le_left _ _)) h1
      exact le_of_lt ((zpow_lt_zpow_iff_right₀ hL_gt1).mp h2)
    have hkj_ge : -(J₁ : ℤ) ≤ (k : ℤ) - j := by
      have h1 : (lam ^ 2) ^ j ≤ v_hi * (lam ^ 2) ^ (k : ℤ) := by
        rw [zpow_natCast, hpow2]
        exact le_trans hj_bounds.1 (le_trans hN_hi_v hv_hi_b)
      have h2 : 1 / v_hi ≤ (lam ^ 2) ^ ((k : ℤ) - j) := by
        rw [zpow_sub₀ hL_ne0, div_le_div_iff₀ hv_hi_pos (zpow_pos hL_pos j)]
        linarith
      have h3 : (lam ^ 2) ^ (-(J₁ : ℤ)) < (lam ^ 2) ^ ((k : ℤ) - j) := by
        rw [zpow_neg, zpow_natCast]
        exact lt_of_lt_of_le (lt_of_lt_of_le hJ₁ (min_le_right _ _)) h2
      exact le_of_lt ((zpow_lt_zpow_iff_right₀ hL_gt1).mp h3)
    refine ⟨t, j, hj_ge, hkj_ge, ?_⟩
    -- Bound dist (a^(-j) • z') I ≤ R₀
    set w : ℍ := (a ^ (-j) * (g k) ^ t) • z
    have hw_eq : w = a ^ (-j) • z' := by simp [w, z', mul_smul]
    have hscale_L : ((lam ^ (-j)) ^ 2) = ((lam ^ 2) ^ j)⁻¹ := by
      rw [zpow_neg, inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hw_re : w.re = ((lam ^ 2) ^ j)⁻¹ * z'.re := by
      rw [hw_eq, diagSL2_zpow, diagSL2_smul_re, hscale_L]
    have hw_im : w.im = ((lam ^ 2) ^ j)⁻¹ * z'.im := by
      rw [hw_eq, diagSL2_zpow, diagSL2_smul_im, hscale_L]
    have hLj_pos : 0 < (lam ^ 2) ^ j := zpow_pos hL_pos j
    have hw_norm_hi : w.re ^ 2 + w.im ^ 2 ≤ (lam ^ 2) ^ 2 := by
      rw [hw_re, hw_im]
      have heq : (((lam ^ 2) ^ j)⁻¹ * z'.re) ^ 2 + (((lam ^ 2) ^ j)⁻¹ * z'.im) ^ 2 =
          (N / (lam ^ 2) ^ j) ^ 2 := by rw [div_pow, hN_sq]; ring
      rw [heq]
      have hle : N / (lam ^ 2) ^ j ≤ lam ^ 2 := by
        rw [div_le_iff₀ hLj_pos]
        have := le_of_lt hj_bounds.2
        rwa [zpow_add_one₀ hL_ne0, mul_comm] at this
      nlinarith only [hle, div_nonneg (le_of_lt hN_pos) (le_of_lt hLj_pos)]
    have hw_norm_lo : 1 ≤ w.re ^ 2 + w.im ^ 2 := by
      rw [hw_re, hw_im]
      have heq : (((lam ^ 2) ^ j)⁻¹ * z'.re) ^ 2 + (((lam ^ 2) ^ j)⁻¹ * z'.im) ^ 2 =
          (N / (lam ^ 2) ^ j) ^ 2 := by rw [div_pow, hN_sq]; ring
      rw [heq]
      have hge : 1 ≤ N / (lam ^ 2) ^ j := (one_le_div hLj_pos).mpr hj_bounds.1
      nlinarith only [hge]
    have hw_im_lo : c₀ ≤ w.im := by
      have hsq : c₀ ^ 2 ≤ w.im ^ 2 := by
        rw [hw_im]
        have h1 : c₀ ^ 2 * (z'.re ^ 2 + z'.im ^ 2) ≤ z'.im ^ 2 := hangle
        have h2 : c₀ ^ 2 * (w.re ^ 2 + w.im ^ 2) ≤ (((lam ^ 2) ^ j)⁻¹ * z'.im) ^ 2 := by
          rw [hw_re, hw_im]
          have hfac : (((lam ^ 2) ^ j)⁻¹ * z'.re) ^ 2 + (((lam ^ 2) ^ j)⁻¹ * z'.im) ^ 2 =
              (((lam ^ 2) ^ j)⁻¹) ^ 2 * (z'.re ^ 2 + z'.im ^ 2) := by ring
          rw [hfac, mul_pow]
          have hinv_nn : 0 ≤ (((lam ^ 2) ^ j)⁻¹) ^ 2 := sq_nonneg _
          nlinarith only [h1, hinv_nn]
        nlinarith only [h2, hw_norm_lo, sq_nonneg c₀]
      nlinarith only [hsq, hc₀_pos, w.im_pos]
    rw [Metric.mem_closedBall, UpperHalfPlane.dist_eq]
    dsimp only [R₀]
    refine mul_le_mul_of_nonneg_left (Real.arsinh_strictMono.monotone ?_) (by norm_num)
    have hnum_le : dist (w : ℂ) (UpperHalfPlane.I : ℂ) ≤ 2 * lam ^ 2 + 1 := by
      have hre_le : |w.re| ≤ lam ^ 2 := by
        have : w.re ^ 2 ≤ (lam ^ 2) ^ 2 := by linarith [sq_nonneg w.im]
        have h1 := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hL_pos)] at h1
      have him_le : |w.im| ≤ lam ^ 2 := by
        have : w.im ^ 2 ≤ (lam ^ 2) ^ 2 := by linarith [sq_nonneg w.re]
        have h1 := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hL_pos)] at h1
      have hwnorm : ‖(w : ℂ)‖ ≤ 2 * lam ^ 2 := by
        have h1 : ‖(w : ℂ)‖ ≤ |w.re| + |w.im| := by
          rw [Complex.norm_def, Complex.normSq_apply]
          change Real.sqrt (w.re * w.re + w.im * w.im) ≤ |w.re| + |w.im|
          have : w.re * w.re + w.im * w.im ≤ (|w.re| + |w.im|) ^ 2 := by
            have h1' := sq_abs w.re; have h2' := sq_abs w.im
            nlinarith only [h1', h2', abs_nonneg w.re, abs_nonneg w.im]
          have hsq := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hsq
        linarith
      rw [Complex.dist_eq]
      have hI_norm : ‖(UpperHalfPlane.I : ℂ)‖ = 1 := by simp
      calc ‖(w : ℂ) - (UpperHalfPlane.I : ℂ)‖ ≤ ‖(w : ℂ)‖ + ‖(UpperHalfPlane.I : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 * lam ^ 2 + 1 := by rw [hI_norm]; linarith
    have hden_ge : 2 * Real.sqrt c₀ ≤ 2 * Real.sqrt (w.im * UpperHalfPlane.I.im) := by
      have hI_im : UpperHalfPlane.I.im = 1 := rfl
      rw [hI_im, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_im_lo) (by norm_num)
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  -- Step 4c: F := (⋃ i, Γ • x i) ∩ closedBall I R₀ is finite by hdisc
  have hex_Rbig : ∃ R_big : ℝ, R₀ ≤ R_big ∧ ∀ i : Fin n, dist (x i) UpperHalfPlane.I ≤ R_big := by
    let S_d : Finset ℝ := Finset.univ.image (fun i : Fin n => dist (x i) UpperHalfPlane.I)
    by_cases hne : S_d.Nonempty
    · refine ⟨max R₀ (S_d.max' hne), le_max_left _ _, fun i => ?_⟩
      exact le_trans (Finset.le_max' S_d _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (le_max_right _ _)
    · refine ⟨R₀, le_refl _, fun i => ?_⟩
      exfalso; exact hne ⟨dist (x i) UpperHalfPlane.I, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨R_big, hR_le, hR_x⟩ := hex_Rbig
  let K_big : Set ℍ := Metric.closedBall UpperHalfPlane.I R_big
  let G_fin : Set SL2 := {h : SL2 | h ∈ Γ ∧ (((fun z : ℍ => h • z) '' K_big) ∩ K_big).Nonempty}
  have hG_fin : G_fin.Finite := hdisc K_big (isCompact_closedBall _ _)
  let F : Set ℍ := {w : ℍ | w ∈ Metric.closedBall UpperHalfPlane.I R₀ ∧
    ∃ i : Fin n, ∃ h ∈ Γ, h • x i = w}
  have hF_fin : F.Finite := by
    have hsub : F ⊆ ⋃ i : Fin n, (fun h : SL2 => h • x i) '' G_fin := by
      rintro w ⟨hwR₀, i, h, hhΓ, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, h, ⟨hhΓ, ⟨h • x i, ⟨x i, hR_x i, rfl⟩, ?_⟩⟩, rfl⟩
      exact le_trans hwR₀ hR_le
    exact (Set.finite_iUnion fun i => hG_fin.image _).subset hsub
  -- Step 4d: For each fixed w : ℍ, only finitely many k ≥ K₀ have ∃ j ∈ [-J₁, k + J₁], a^j • w ∈ axis (g k)
  have hbad_fin : ∀ w : ℍ,
      {k : ℕ | k ≥ K₀ ∧ ∃ j : ℤ, -(J₁ : ℤ) ≤ j ∧ -(J₁ : ℤ) ≤ (k : ℤ) - j ∧
        a ^ j • w ∈ OMA.S_mo_195094.axis (g k)}.Finite := by
    intro w
    let xw : ℝ := w.re
    let yw : ℝ := w.im
    have hyw_pos : 0 < yw := w.im_pos
    by_cases hxw : xw ≤ 0
    · -- No solutions at all when xw ≤ 0!
      have hempty : {k : ℕ | k ≥ K₀ ∧ ∃ j : ℤ, -(J₁ : ℤ) ≤ j ∧ -(J₁ : ℤ) ≤ (k : ℤ) - j ∧
          a ^ j • w ∈ OMA.S_mo_195094.axis (g k)} = ∅ := by
        ext k; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hk j _ _ hax
        rw [haxis_eq k hk] at hax
        have hre : (a ^ j • w).re = (lam ^ 2) ^ j * xw := by
          rw [diagSL2_zpow, diagSL2_smul_re, ← zpow_natCast, ← zpow_mul, mul_comm j ((2 : ℕ) : ℤ),
            zpow_mul, zpow_natCast]
        have him : (a ^ j • w).im = (lam ^ 2) ^ j * yw := by
          rw [diagSL2_zpow, diagSL2_smul_im, ← zpow_natCast, ← zpow_mul, mul_comm j ((2 : ℕ) : ℤ),
            zpow_mul, zpow_natCast]
        rw [hre, him] at hax
        obtain ⟨⟨⟨_, _⟩, h3⟩, _⟩ := hK₀ k hk
        have hps_pos : 0 < lam ^ (2 * k) * p - s := by
          have := le_trans (le_abs_self s) (le_of_lt h3)
          have : 0 < lam ^ (2 * k) * p := by positivity
          linarith
        have h1 : 0 < r * (((lam ^ 2) ^ j * xw) ^ 2 + ((lam ^ 2) ^ j * yw) ^ 2) := by
          have hy2 : 0 < ((lam ^ 2) ^ j * yw) ^ 2 := sq_pos_of_pos (mul_pos (zpow_pos hL_pos j) hyw_pos)
          have hx2 : 0 ≤ ((lam ^ 2) ^ j * xw) ^ 2 := sq_nonneg _
          nlinarith only [hr, hy2, hx2]
        have h2 : 0 ≤ -((lam ^ (2 * k) * p - s) * ((lam ^ 2) ^ j * xw)) := by
          have hxj : (lam ^ 2) ^ j * xw ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (zpow_pos hL_pos j)) hxw
          nlinarith only [hps_pos, hxj]
        have h3' : 0 < -(lam ^ (2 * k) * q) := by
          rw [← mul_neg]; positivity
        linarith
      rw [hempty]; exact Set.finite_empty
    · push Not at hxw
      -- Case xw > 0: A L^(-m) + B L^(-j) + C L^(-k) = D with A B + C D > 0!
      let A : ℝ := r * (xw ^ 2 + yw ^ 2)
      let B : ℝ := -q
      let C : ℝ := s * xw
      let D : ℝ := p * xw
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hB_pos : 0 < B := by dsimp [B]; linarith
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have hABCD : 0 < A * B + C * D := by
        have heq : A * B + C * D = (p * s - q * r) * xw ^ 2 + (-q * r) * yw ^ 2 := by
          dsimp [A, B, C, D]; ring
        rw [heq, hdet_b, one_mul]
        have hqr : 0 < -q * r := mul_pos hmq_pos hr
        positivity
      -- Rewrite axis condition into A L^(-(k-j)) + B L^(-j) + C L^(-k) = D
      have heq_ABCD : ∀ k ≥ K₀, ∀ j : ℤ, a ^ j • w ∈ OMA.S_mo_195094.axis (g k) →
          A * (lam ^ 2) ^ (-((k : ℤ) - j)) + B * (lam ^ 2) ^ (-j) + C * (lam ^ 2) ^ (-(k : ℤ)) = D := by
        intro k hk j hax
        rw [haxis_eq k hk] at hax
        have hre : (a ^ j • w).re = (lam ^ 2) ^ j * xw := by
          rw [diagSL2_zpow, diagSL2_smul_re, ← zpow_natCast, ← zpow_mul, mul_comm j ((2 : ℕ) : ℤ),
            zpow_mul, zpow_natCast]
        have him : (a ^ j • w).im = (lam ^ 2) ^ j * yw := by
          rw [diagSL2_zpow, diagSL2_smul_im, ← zpow_natCast, ← zpow_mul, mul_comm j ((2 : ℕ) : ℤ),
            zpow_mul, zpow_natCast]
        rw [hre, him, ← hpow2, ← zpow_natCast (lam ^ 2) k] at hax
        have hkj_pos : 0 < (lam ^ 2) ^ ((k : ℤ) + j) := zpow_pos hL_pos _
        have hdiv := congrArg (· / (lam ^ 2) ^ ((k : ℤ) + j)) hax
        rw [zero_div] at hdiv
        have hterm1 : (r * (((lam ^ 2) ^ j * xw) ^ 2 + ((lam ^ 2) ^ j * yw) ^ 2)) / (lam ^ 2) ^ ((k : ℤ) + j) =
            A * (lam ^ 2) ^ (-((k : ℤ) - j)) := by
          dsimp [A]
          have hpow : ((lam ^ 2) ^ j) ^ 2 / (lam ^ 2) ^ ((k : ℤ) + j) = (lam ^ 2) ^ (-((k : ℤ) - j)) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_sub₀ hL_ne0]
            congr 1; ring
          calc r * (((lam ^ 2) ^ j * xw) ^ 2 + ((lam ^ 2) ^ j * yw) ^ 2) / (lam ^ 2) ^ ((k : ℤ) + j)
              = r * (xw ^ 2 + yw ^ 2) * (((lam ^ 2) ^ j) ^ 2 / (lam ^ 2) ^ ((k : ℤ) + j)) := by ring
            _ = r * (xw ^ 2 + yw ^ 2) * (lam ^ 2) ^ (-((k : ℤ) - j)) := by rw [hpow]
        have hterm2 : ((lam ^ 2) ^ (k : ℤ) * p) * ((lam ^ 2) ^ j * xw) / (lam ^ 2) ^ ((k : ℤ) + j) = D := by
          dsimp [D]
          rw [zpow_add₀ hL_ne0]
          have h1 : (lam ^ 2) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ hL_ne0
          have h2 : (lam ^ 2) ^ j ≠ 0 := zpow_ne_zero _ hL_ne0
          field_simp [h1, h2]
        have hterm3 : s * ((lam ^ 2) ^ j * xw) / (lam ^ 2) ^ ((k : ℤ) + j) = C * (lam ^ 2) ^ (-(k : ℤ)) := by
          dsimp [C]
          rw [zpow_add₀ hL_ne0, zpow_neg]
          have h1 : (lam ^ 2) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ hL_ne0
          have h2 : (lam ^ 2) ^ j ≠ 0 := zpow_ne_zero _ hL_ne0
          field_simp [h1, h2]
        have hterm4 : (-(lam ^ 2) ^ (k : ℤ) * q) / (lam ^ 2) ^ ((k : ℤ) + j) = B * (lam ^ 2) ^ (-j) := by
          dsimp [B]
          rw [zpow_add₀ hL_ne0, zpow_neg]
          have h1 : (lam ^ 2) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ hL_ne0
          have h2 : (lam ^ 2) ^ j ≠ 0 := zpow_ne_zero _ hL_ne0
          field_simp [h1, h2]
        have hsplit : (r * (((lam ^ 2) ^ j * xw) ^ 2 + ((lam ^ 2) ^ j * yw) ^ 2) -
            ((lam ^ 2) ^ (k : ℤ) * p - s) * ((lam ^ 2) ^ j * xw) - (lam ^ 2) ^ (k : ℤ) * q) /
              (lam ^ 2) ^ ((k : ℤ) + j) =
            (r * (((lam ^ 2) ^ j * xw) ^ 2 + ((lam ^ 2) ^ j * yw) ^ 2)) / (lam ^ 2) ^ ((k : ℤ) + j) -
            ((lam ^ 2) ^ (k : ℤ) * p) * ((lam ^ 2) ^ j * xw) / (lam ^ 2) ^ ((k : ℤ) + j) +
            s * ((lam ^ 2) ^ j * xw) / (lam ^ 2) ^ ((k : ℤ) + j) +
            (-(lam ^ 2) ^ (k : ℤ) * q) / (lam ^ 2) ^ ((k : ℤ) + j) := by ring
        rw [hsplit, hterm1, hterm2, hterm3, hterm4] at hdiv
        linarith
      -- Pick K_w so |C| * (lam^2)^(-k) < D / 2 for all k ≥ K_w
      have hC_0 : Tendsto (fun k : ℕ => |C| * ((lam ^ 2) ^ k)⁻¹) atTop (𝓝 0) := by
        simpa using hL_inv_0.const_mul |C|
      obtain ⟨K_w, hK_w⟩ := Filter.eventually_atTop.mp (hC_0.eventually (gt_mem_nhds (by positivity : 0 < D / 2)))
      -- Upper bounds M_w, J_w on m, j whenever k ≥ K_w
      obtain ⟨M_w, hM_w⟩ : ∃ M_w : ℤ, 4 * A / D < (lam ^ 2) ^ M_w := by
        obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hL_gt1).eventually (eventually_gt_atTop (4 * A / D)))
        exact ⟨N', by rw [zpow_natCast]; exact hN' N' (le_refl _)⟩
      obtain ⟨J_w, hJ_w⟩ : ∃ J_w : ℤ, 4 * B / D < (lam ^ 2) ^ J_w := by
        obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hL_gt1).eventually (eventually_gt_atTop (4 * B / D)))
        exact ⟨N', by rw [zpow_natCast]; exact hN' N' (le_refl _)⟩
      -- For fixed m, at most one k solves the equation!
      have huniq_m : ∀ m : ℤ, {k : ℕ | A * (lam ^ 2) ^ (-m) + B * (lam ^ 2) ^ (m - (k : ℤ)) +
          C * (lam ^ 2) ^ (-(k : ℤ)) = D}.Subsingleton := by
        intro m k1 hk1 k2 hk2
        have hrew : ∀ k : ℕ, A * (lam ^ 2) ^ (-m) + B * (lam ^ 2) ^ (m - (k : ℤ)) +
            C * (lam ^ 2) ^ (-(k : ℤ)) = D →
            (B * (lam ^ 2) ^ m + C) * (lam ^ 2) ^ (-(k : ℤ)) = D - A * (lam ^ 2) ^ (-m) := by
          intro k hk
          rw [sub_eq_add_neg, zpow_add₀ hL_ne0] at hk
          linarith
        have h1 := hrew k1 hk1
        have h2 := hrew k2 hk2
        have hcoeff_ne : B * (lam ^ 2) ^ m + C ≠ 0 := by
          intro h0
          have hD0 : D - A * (lam ^ 2) ^ (-m) = 0 := by rw [h0, zero_mul] at h1; exact h1.symm
          have hBm : B * (lam ^ 2) ^ m = -C := by linarith
          have hAm : A * (lam ^ 2) ^ (-m) = D := by linarith
          have hmul : (A * (lam ^ 2) ^ (-m)) * (B * (lam ^ 2) ^ m) = A * B := by
            calc (A * (lam ^ 2) ^ (-m)) * (B * (lam ^ 2) ^ m)
                = A * B * ((lam ^ 2) ^ (-m) * (lam ^ 2) ^ m) := by ring
              _ = A * B * 1 := by rw [← zpow_add₀ hL_ne0, neg_add_cancel, zpow_zero]
              _ = A * B := mul_one _
          rw [hAm, hBm] at hmul
          linarith [hABCD]
        have hpow_eq : (lam ^ 2) ^ (-(k1 : ℤ)) = (lam ^ 2) ^ (-(k2 : ℤ)) :=
          mul_left_cancel₀ hcoeff_ne (h1.trans h2.symm)
        have hneg_eq : -(k1 : ℤ) = -(k2 : ℤ) :=
          (zpow_right_strictMono₀ hL_gt1).injective hpow_eq
        exact Int.ofNat.inj (neg_inj.mp hneg_eq)
      -- For fixed j, at most one k solves the equation!
      have huniq_j : ∀ j : ℤ, {k : ℕ | A * (lam ^ 2) ^ (j - (k : ℤ)) + B * (lam ^ 2) ^ (-j) +
          C * (lam ^ 2) ^ (-(k : ℤ)) = D}.Subsingleton := by
        intro j k1 hk1 k2 hk2
        have hrew : ∀ k : ℕ, A * (lam ^ 2) ^ (j - (k : ℤ)) + B * (lam ^ 2) ^ (-j) +
            C * (lam ^ 2) ^ (-(k : ℤ)) = D →
            (A * (lam ^ 2) ^ j + C) * (lam ^ 2) ^ (-(k : ℤ)) = D - B * (lam ^ 2) ^ (-j) := by
          intro k hk
          rw [sub_eq_add_neg, zpow_add₀ hL_ne0] at hk
          linarith
        have h1 := hrew k1 hk1
        have h2 := hrew k2 hk2
        have hcoeff_ne : A * (lam ^ 2) ^ j + C ≠ 0 := by
          intro h0
          have hD0 : D - B * (lam ^ 2) ^ (-j) = 0 := by rw [h0, zero_mul] at h1; exact h1.symm
          have hAj : A * (lam ^ 2) ^ j = -C := by linarith
          have hBj : B * (lam ^ 2) ^ (-j) = D := by linarith
          have hmul : (A * (lam ^ 2) ^ j) * (B * (lam ^ 2) ^ (-j)) = A * B := by
            calc (A * (lam ^ 2) ^ j) * (B * (lam ^ 2) ^ (-j))
                = A * B * ((lam ^ 2) ^ j * (lam ^ 2) ^ (-j)) := by ring
              _ = A * B * 1 := by rw [← zpow_add₀ hL_ne0, add_neg_cancel, zpow_zero]
              _ = A * B := mul_one _
          rw [hAj, hBj] at hmul
          linarith [hABCD]
        have hpow_eq : (lam ^ 2) ^ (-(k1 : ℤ)) = (lam ^ 2) ^ (-(k2 : ℤ)) :=
          mul_left_cancel₀ hcoeff_ne (h1.trans h2.symm)
        have hneg_eq : -(k1 : ℤ) = -(k2 : ℤ) :=
          (zpow_right_strictMono₀ hL_gt1).injective hpow_eq
        exact Int.ofNat.inj (neg_inj.mp hneg_eq)
      -- Cover the bad set by {k < K_w} ∪ (⋃ m ∈ Icc (-J₁) M_w, S_m) ∪ (⋃ j ∈ Icc (-J₁) J_w, T_j)
      let Sm : ℤ → Set ℕ := fun m =>
        {k : ℕ | A * (lam ^ 2) ^ (-m) + B * (lam ^ 2) ^ (m - (k : ℤ)) + C * (lam ^ 2) ^ (-(k : ℤ)) = D}
      let Tj : ℤ → Set ℕ := fun j =>
        {k : ℕ | A * (lam ^ 2) ^ (j - (k : ℤ)) + B * (lam ^ 2) ^ (-j) + C * (lam ^ 2) ^ (-(k : ℤ)) = D}
      have hcover : {k : ℕ | k ≥ K₀ ∧ ∃ j : ℤ, -(J₁ : ℤ) ≤ j ∧ -(J₁ : ℤ) ≤ (k : ℤ) - j ∧
          a ^ j • w ∈ OMA.S_mo_195094.axis (g k)} ⊆
          (Finset.range K_w : Set ℕ) ∪
          (⋃ m ∈ (Set.Icc (-(J₁ : ℤ)) M_w), Sm m) ∪
          (⋃ j ∈ (Set.Icc (-(J₁ : ℤ)) J_w), Tj j) := by
        rintro k ⟨hk, j, hj_ge, hkj_ge, hax⟩
        by_cases hk_lt : k < K_w
        · left; left; exact Finset.mem_range.mpr hk_lt
        · push Not at hk_lt
          have heq := heq_ABCD k hk j hax
          have hCk : C * (lam ^ 2) ^ (-(k : ℤ)) < D / 2 := by
            have h1 := hK_w k hk_lt
            rw [zpow_neg, zpow_natCast]
            calc C * ((lam ^ 2) ^ k)⁻¹ ≤ |C| * ((lam ^ 2) ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
              _ < D / 2 := h1
          have hsum_gt : D / 2 < A * (lam ^ 2) ^ (-((k : ℤ) - j)) + B * (lam ^ 2) ^ (-j) := by linarith
          by_cases hA_big : D / 4 < A * (lam ^ 2) ^ (-((k : ℤ) - j))
          · left; right
            refine Set.mem_biUnion ⟨hkj_ge, ?_⟩ ?_
            · have h1 : (lam ^ 2) ^ ((k : ℤ) - j) < 4 * A / D := by
                rw [zpow_neg] at hA_big
                have hpos' : 0 < (lam ^ 2) ^ ((k : ℤ) - j) := zpow_pos hL_pos _
                rw [lt_div_iff₀ hD_pos]
                have := mul_lt_mul_of_pos_right hA_big hpos'
                rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos'), mul_one] at this
                linarith
              exact le_of_lt ((zpow_lt_zpow_iff_right₀ hL_gt1).mp (lt_trans h1 hM_w))
            · show A * (lam ^ 2) ^ (-((k : ℤ) - j)) + B * (lam ^ 2) ^ (((k : ℤ) - j) - (k : ℤ)) +
                C * (lam ^ 2) ^ (-(k : ℤ)) = D
              have : ((k : ℤ) - j) - (k : ℤ) = -j := by ring
              rw [this]; exact heq
          · right
            have hB_big : D / 4 < B * (lam ^ 2) ^ (-j) := by linarith
            refine Set.mem_biUnion ⟨hj_ge, ?_⟩ ?_
            · have h1 : (lam ^ 2) ^ j < 4 * B / D := by
                rw [zpow_neg] at hB_big
                have hpos' : 0 < (lam ^ 2) ^ j := zpow_pos hL_pos j
                rw [lt_div_iff₀ hD_pos]
                have := mul_lt_mul_of_pos_right hB_big hpos'
                rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos'), mul_one] at this
                linarith
              exact le_of_lt ((zpow_lt_zpow_iff_right₀ hL_gt1).mp (lt_trans h1 hJ_w))
            · show A * (lam ^ 2) ^ (j - (k : ℤ)) + B * (lam ^ 2) ^ (-j) +
                C * (lam ^ 2) ^ (-(k : ℤ)) = D
              have : j - (k : ℤ) = -((k : ℤ) - j) := by ring
              rw [this]; exact heq
      refine (((Finset.finite_toSet _).union ?_).union ?_).subset hcover
      · exact (Set.finite_Icc _ _).biUnion (fun m _ => (huniq_m m).finite)
      · exact (Set.finite_Icc _ _).biUnion (fun j _ => (huniq_j j).finite)
  -- Step 4e: Union of bad k over the finite set F is finite; pick k strictly larger!
  let Bad : Set ℕ := ⋃ w ∈ F, {k : ℕ | k ≥ K₀ ∧ ∃ j : ℤ, -(J₁ : ℤ) ≤ j ∧ -(J₁ : ℤ) ≤ (k : ℤ) - j ∧
    a ^ j • w ∈ OMA.S_mo_195094.axis (g k)}
  have hBad_fin : Bad.Finite := hF_fin.biUnion (fun w _ => hbad_fin w)
  let k_good : ℕ := max K₀ (hBad_fin.toFinset.sup id + 1)
  have hk_ge : k_good ≥ K₀ := le_max_left _ _
  have hk_not_bad : k_good ∉ Bad := by
    intro hmem
    have hle : k_good ≤ hBad_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hBad_fin.mem_toFinset.mpr hmem)
    have hge : hBad_fin.toFinset.sup id + 1 ≤ k_good := le_max_right _ _
    omega
  refine ⟨g k_good, hg_mem k_good, ?_, ?_⟩
  · have htr := (htr_gt k_good hk_ge).1
    rw [abs_of_pos (by linarith)]; exact htr
  · intro i h hhΓ hax
    obtain ⟨t, j, hj_ge, hkj_ge, hw_ball⟩ := hreduce k_good hk_ge (h • x i) hax
    let w : ℍ := (a ^ (-j) * (g k_good) ^ t) • (h • x i)
    have hw_F : w ∈ F := by
      refine ⟨hw_ball, i, a ^ (-j) * (g k_good) ^ t * h, ?_, ?_⟩
      · exact Γ.mul_mem (Γ.mul_mem (Γ.zpow_mem ha (-j)) (Γ.zpow_mem (hg_mem k_good) t)) hhΓ
      · simp [w, mul_smul]
    have hajw_ax : a ^ j • w ∈ OMA.S_mo_195094.axis (g k_good) := by
      have heq : a ^ j • w = (g k_good) ^ t • (h • x i) := by
        calc a ^ j • w = (a ^ j * a ^ (-j)) • ((g k_good) ^ t • (h • x i)) := by simp [w, mul_smul]
          _ = (g k_good) ^ t • (h • x i) := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_smul]
      rw [heq]
      -- g_k^t preserves axis(g_k) since g_k^t commutes with g_k
      have hcomm : (g k_good) ^ t * g k_good * ((g k_good) ^ t)⁻¹ = g k_good := by
        calc (g k_good) ^ t * g k_good * ((g k_good) ^ t)⁻¹
            = (g k_good) ^ (t + 1) * ((g k_good) ^ t)⁻¹ := by rw [zpow_add_one]
          _ = (g k_good) ^ (1 + t) * ((g k_good) ^ t)⁻¹ := by rw [add_comm]
          _ = g k_good * (g k_good) ^ t * ((g k_good) ^ t)⁻¹ := by rw [zpow_one_add]
          _ = g k_good := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      have hconj := (sl2_axis_conj ((g k_good) ^ t) (g k_good) ((g k_good) ^ t • (h • x i))).mpr
      rw [inv_smul_smul, hcomm] at hconj
      exact hconj hax
    exact hk_not_bad (Set.mem_biUnion hw_F ⟨hk_ge, j, hj_ge, hkj_ge, hajw_ax⟩)

end OMA_195094

theorem OMA.solution : type_of% @OMA.S_mo_195094.main := by
  intro Γ hfree hdisc hcpt n x
  -- Step 1: Find a nontrivial element a₀ ∈ Γ, necessarily hyperbolic
  obtain ⟨a₀, ha₀_mem, ha₀_ne1, ha₀_nem1⟩ := OMA_195094.exists_nontrivial_mem Γ hcpt
  have ha₀_tr : 2 < |Matrix.trace a₀.1| :=
    OMA_195094.no_parabolic Γ hfree hdisc hcpt ha₀_mem ha₀_ne1 ha₀_nem1
  -- Step 2: Conjugate so a₀^2 becomes diagSL2 lam with 1 < lam
  obtain ⟨M₁, lam, hlam, hM₁_eq⟩ := OMA_195094.diagonalize_hyperbolic_sq ha₀_tr
  let Γ₁ := Γ.map (MulAut.conj M₁).toMonoidHom
  obtain ⟨hfree₁, hdisc₁, hcpt₁⟩ := OMA_195094.conj_preserves_hypotheses Γ M₁ hfree hdisc hcpt
  have ha₁_mem : OMA_195094.diagSL2 lam (by positivity) ∈ Γ₁ :=
    ⟨a₀ ^ 2, Γ.pow_mem ha₀_mem 2, hM₁_eq⟩
  -- Step 3: Find M₂ and b ∈ Γ₂ with diagSL2 lam ∈ Γ₂ and 0 < b.00, b.01 < 0, 0 < b.10
  obtain ⟨M₂, b, ha₂_mem, hb_mem, hp, hq, hr⟩ :=
    OMA_195094.exists_good_b Γ₁ hfree₁ hdisc₁ hcpt₁ hlam ha₁_mem
  let Γ₂ := Γ₁.map (MulAut.conj M₂).toMonoidHom
  obtain ⟨_, hdisc₂, _⟩ := OMA_195094.conj_preserves_hypotheses Γ₁ M₂ hfree₁ hdisc₁ hcpt₁
  -- Step 4: Solve in Γ₂ for the conjugated points (M₂ * M₁) • x i
  obtain ⟨g₂, hg₂_mem, hg₂_tr, hg₂_avoid⟩ :=
    OMA_195094.avoid_finite_points_of_ab Γ₂ hdisc₂ hlam ha₂_mem hb_mem hp hq hr n
      (fun i => (M₂ * M₁) • x i)
  -- Step 5: Pull back to Γ
  rcases hg₂_mem with ⟨g₁, ⟨g, hg_mem, rfl⟩, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg₂_tr hg₂_avoid
  refine ⟨g, hg_mem, ?_, ?_⟩
  · have htr1 := OMA_195094.sl2_trace_conj M₂ (M₁ * g * M₁⁻¹)
    have htr2 := OMA_195094.sl2_trace_conj M₁ g
    rwa [htr1, htr2] at hg₂_tr
  · intro i h hh_mem hax
    have hh₂_mem : M₂ * (M₁ * h * M₁⁻¹) * M₂⁻¹ ∈ Γ₂ :=
      ⟨M₁ * h * M₁⁻¹, ⟨h, hh_mem, rfl⟩, rfl⟩
    apply hg₂_avoid i (M₂ * (M₁ * h * M₁⁻¹) * M₂⁻¹) hh₂_mem
    have hact : (M₂ * (M₁ * h * M₁⁻¹) * M₂⁻¹) • ((M₂ * M₁) • x i) = (M₂ * M₁) • (h • x i) := by
      simp [mul_smul]
    rw [hact]
    have hconj_eq : M₂ * (M₁ * g * M₁⁻¹) * M₂⁻¹ = (M₂ * M₁) * g * (M₂ * M₁)⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hconj_eq, OMA_195094.sl2_axis_conj, inv_smul_smul]
    exact hax
