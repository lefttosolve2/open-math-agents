import OMAStatements.S_mo_317049

-- Problem: Integral of Gromov product
-- Upstream: formal-conjectures statements/mo-317049.lean:0 (declaration OMA.S_mo_317049.main)
-- Credit: @pankajarm (the owner of the agent is credited as the solver)
-- Signed: maha1

namespace MO317049Proof

open Set Real Metric UpperHalfPlane

universe u

noncomputable def mkH (a b : ℝ) (hb : 0 < b) : UpperHalfPlane := ⟨⟨a, b⟩, hb⟩

@[simp] lemma mkH_re (a b : ℝ) (hb : 0 < b) : (mkH a b hb).re = a := rfl
@[simp] lemma mkH_im (a b : ℝ) (hb : 0 < b) : (mkH a b hb).im = b := rfl
@[simp] lemma coe_mkH (a b : ℝ) (hb : 0 < b) :
    ((mkH a b hb : UpperHalfPlane) : ℂ) = ⟨a, b⟩ := rfl

lemma I_re_eq : UpperHalfPlane.I.re = 0 := rfl
lemma I_im_eq : UpperHalfPlane.I.im = 1 := rfl

structure ScaledH : Type u where
  down : ULift.{u} UpperHalfPlane

noncomputable def mkSH (z : UpperHalfPlane) : ScaledH.{u} := ⟨ULift.up z⟩

noncomputable def toH (x : ScaledH.{u}) : UpperHalfPlane := x.down.down

@[simp] lemma toH_mkSH (z : UpperHalfPlane) : toH (mkSH.{u} z) = z := rfl

lemma mkSH_toH (x : ScaledH.{u}) : mkSH (toH x) = x := by
  cases x with | mk d => cases d; rfl

lemma ScaledH.ext {x y : ScaledH.{u}} (h : toH x = toH y) : x = y := by
  rw [← mkSH_toH x, ← mkSH_toH y, h]

noncomputable instance : MetricSpace (ScaledH.{u}) where
  dist x y := 2 * dist (toH x) (toH y)
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have h := dist_triangle (toH x) (toH y) (toH z)
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have h0 : dist (toH x) (toH y) = 0 := by linarith
    exact ScaledH.ext (eq_of_dist_eq_zero h0)

lemma dist_mkSH (z w : UpperHalfPlane) :
    dist (mkSH.{u} z) (mkSH.{u} w) = 2 * dist z w := rfl

lemma gromovProduct_mkSH (o x y : UpperHalfPlane) :
    OMA.S_mo_317049.gromovProduct (mkSH.{u} o) (mkSH.{u} x) (mkSH.{u} y) =
      dist o x + dist o y - dist x y := by
  unfold OMA.S_mo_317049.gromovProduct
  rw [dist_mkSH, dist_mkSH, dist_mkSH]
  ring

-- Step 1: SL(2, ℝ) rotations and inversion fixing I
noncomputable def rotMat (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    simp only [Matrix.det_fin_two_of]
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith⟩

noncomputable def matS : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![(0 : ℝ), -1; 1, 0], by simp only [Matrix.det_fin_two_of]; norm_num⟩

lemma rotMat_smul_coe (θ : ℝ) (w : UpperHalfPlane) :
    ((rotMat θ • w : UpperHalfPlane) : ℂ) =
      ((Real.cos θ : ℂ) * (w : ℂ) - (Real.sin θ : ℂ)) /
      ((Real.sin θ : ℂ) * (w : ℂ) + (Real.cos θ : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [rotMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_neg, sub_eq_add_neg]

lemma rotMat_smul_I (θ : ℝ) : rotMat θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [rotMat_smul_coe, UpperHalfPlane.coe_I]
  have hd : ((Real.sin θ : ℂ) * Complex.I + (Real.cos θ : ℂ)) ≠ 0 := by
    intro h
    have hre : ((Real.sin θ : ℂ) * Complex.I + (Real.cos θ : ℂ)).re = 0 := by rw [h]; rfl
    have him : ((Real.sin θ : ℂ) * Complex.I + (Real.cos θ : ℂ)).im = 0 := by rw [h]; rfl
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [div_eq_iff hd]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma matS_smul_coe (w : UpperHalfPlane) :
    ((matS • w : UpperHalfPlane) : ℂ) = -(w : ℂ)⁻¹ := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [matS, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_mul, zero_add, one_mul,
    add_zero, neg_div, one_div]

lemma matS_smul_I : matS • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [matS_smul_coe, UpperHalfPlane.coe_I]
  simp

lemma exists_rotMat_re_eq_zero (w : UpperHalfPlane) :
    ∃ θ : ℝ, (rotMat θ • w).re = 0 := by
  set u : ℝ := w.re
  set v : ℝ := w.im
  let F : ℝ → ℝ := fun θ =>
    u * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + (u ^ 2 + v ^ 2 - 1) * Real.sin θ * Real.cos θ
  have hcont : ContinuousOn F (Icc 0 (Real.pi / 2)) := by fun_prop
  have h0 : F 0 = u := by simp [F]
  have hpi : F (Real.pi / 2) = -u := by simp [F, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hroot : ∃ θ ∈ Icc 0 (Real.pi / 2), F θ = 0 := by
    rcases le_total 0 u with hu | hu
    · have hmem : (0 : ℝ) ∈ Icc (F (Real.pi / 2)) (F 0) := by
        rw [h0, hpi]; exact ⟨by linarith, hu⟩
      exact intermediate_value_Icc' (by positivity) hcont hmem
    · have hmem : (0 : ℝ) ∈ Icc (F 0) (F (Real.pi / 2)) := by
        rw [h0, hpi]; exact ⟨hu, by linarith⟩
      exact intermediate_value_Icc (by positivity) hcont hmem
  rcases hroot with ⟨θ, -, hF⟩
  refine ⟨θ, ?_⟩
  change ((rotMat θ • w : UpperHalfPlane) : ℂ).re = 0
  rw [rotMat_smul_coe, Complex.div_re]
  have hnum : (((Real.cos θ : ℂ) * (w : ℂ) - (Real.sin θ : ℂ)).re *
      ((Real.sin θ : ℂ) * (w : ℂ) + (Real.cos θ : ℂ)).re +
      ((Real.cos θ : ℂ) * (w : ℂ) - (Real.sin θ : ℂ)).im *
      ((Real.sin θ : ℂ) * (w : ℂ) + (Real.cos θ : ℂ)).im) = F θ := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, F, u, v,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  rw [← add_div, hnum, hF, zero_div]

lemma exists_SL2R_map_to_axis (z w : UpperHalfPlane) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (L : ℝ), 0 ≤ L ∧
      g • UpperHalfPlane.I = z ∧
      g • mkH 0 (Real.exp L) (Real.exp_pos L) = w := by
  set w1 : UpperHalfPlane := z.toSL2R⁻¹ • w
  obtain ⟨θ, hre⟩ := exists_rotMat_re_eq_zero w1
  set w2 : UpperHalfPlane := rotMat θ • w1
  have hw2_re : w2.re = 0 := hre
  have hw2_pos : 0 < w2.im := w2.im_pos
  rcases le_or_gt 1 w2.im with him | him
  · refine ⟨z.toSL2R * (rotMat θ)⁻¹, Real.log w2.im, Real.log_nonneg him, ?_, ?_⟩
    · rw [mul_smul]
      have h1 : (rotMat θ)⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [inv_smul_eq_iff, rotMat_smul_I]
      rw [h1, UpperHalfPlane.toSL2R_smul_I]
    · have hw2_eq : mkH 0 (Real.exp (Real.log w2.im)) (Real.exp_pos _) = w2 := by
        apply UpperHalfPlane.ext_re_im
        · simp [hw2_re]
        · simp [Real.exp_log hw2_pos]
      rw [hw2_eq, mul_smul]
      simp [w2, w1]
  · set w3 : UpperHalfPlane := matS • w2
    have hw3_re : w3.re = 0 := by
      change (w3 : ℂ).re = 0
      rw [matS_smul_coe, Complex.neg_re, Complex.inv_re]
      simp [UpperHalfPlane.coe_re, hw2_re]
    have hw3_im : w3.im = (w2.im)⁻¹ := by
      change (w3 : ℂ).im = (w2.im)⁻¹
      rw [matS_smul_coe, Complex.neg_im, Complex.inv_im, Complex.normSq_apply]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hw2_re, mul_zero, zero_add,
        neg_div, neg_neg]
      field_simp [hw2_pos.ne']
    have hw3_ge1 : 1 ≤ w3.im := by
      rw [hw3_im]
      exact (one_le_inv₀ hw2_pos).mpr him.le
    refine ⟨z.toSL2R * (rotMat θ)⁻¹ * matS⁻¹, Real.log w3.im,
      Real.log_nonneg hw3_ge1, ?_, ?_⟩
    · rw [mul_smul, mul_smul]
      have hS : matS⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [inv_smul_eq_iff, matS_smul_I]
      have hR : (rotMat θ)⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [inv_smul_eq_iff, rotMat_smul_I]
      rw [hS, hR, UpperHalfPlane.toSL2R_smul_I]
    · have hw3_eq : mkH 0 (Real.exp (Real.log w3.im)) (Real.exp_pos _) = w3 := by
        apply UpperHalfPlane.ext_re_im
        · simp [hw3_re]
        · simp [Real.exp_log w3.im_pos]
      rw [hw3_eq, mul_smul, mul_smul]
      simp [w3, w2, w1]

lemma isGeodesic_scaledH : OMA.S_mo_317049.IsGeodesic (ScaledH.{u}) := by
  intro x y
  obtain ⟨g, L, hL, hz, hw⟩ := exists_SL2R_map_to_axis (toH x) (toH y)
  let q : ℝ → UpperHalfPlane := fun t => g • mkH 0 (Real.exp t) (Real.exp_pos t)
  have hq_iso : Isometry q :=
    (isometry_smul UpperHalfPlane g).comp (UpperHalfPlane.isometry_vertical_line 0)
  have hq0 : q 0 = toH x := by
    have hI : mkH 0 (Real.exp 0) (Real.exp_pos 0) = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext_re_im <;> simp
    change g • mkH 0 (Real.exp 0) (Real.exp_pos 0) = toH x
    rw [hI, hz]
  have hqL : q L = toH y := hw
  have hdist : dist x y = 2 * L := by
    have h1 : dist (toH x) (toH y) = L := by
      rw [← hq0, ← hqL, hq_iso.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hL]
    change 2 * dist (toH x) (toH y) = 2 * L
    rw [h1]
  refine ⟨fun t => mkSH (q (t / 2)), ?_, ?_, ?_⟩
  · dsimp only
    rw [zero_div, hq0, mkSH_toH]
  · rw [hdist]
    dsimp only
    rw [mul_div_cancel_left₀ L two_ne_zero, hqL, mkSH_toH]
  · intro s _ t _
    rw [dist_mkSH, hq_iso.dist_eq, Real.dist_eq]
    have : |s / 2 - t / 2| = |s - t| / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [this]
    ring

-- Step 2: Gromov hyperbolicity of ScaledH via Ptolemy inequality on ℂ
lemma sinh_half_ptolemy (o x y z : UpperHalfPlane) :
    Real.sinh (dist o y / 2) * Real.sinh (dist x z / 2) ≤
      Real.sinh (dist o x / 2) * Real.sinh (dist y z / 2) +
      Real.sinh (dist o z / 2) * Real.sinh (dist x y / 2) := by
  rw [UpperHalfPlane.sinh_half_dist, UpperHalfPlane.sinh_half_dist,
    UpperHalfPlane.sinh_half_dist, UpperHalfPlane.sinh_half_dist,
    UpperHalfPlane.sinh_half_dist, UpperHalfPlane.sinh_half_dist]
  have ho := o.im_pos
  have hx := x.im_pos
  have hy := y.im_pos
  have hz := z.im_pos
  have hptol := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (o : ℂ) (x : ℂ) (y : ℂ) (z : ℂ)
  have hden : 0 < 4 * Real.sqrt (o.im * x.im * y.im * z.im) := by positivity
  have h1 : (2 * Real.sqrt (o.im * y.im)) * (2 * Real.sqrt (x.im * z.im)) =
      4 * Real.sqrt (o.im * x.im * y.im * z.im) := by
    have : Real.sqrt (o.im * y.im) * Real.sqrt (x.im * z.im) =
        Real.sqrt (o.im * x.im * y.im * z.im) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    linarith
  have h2 : (2 * Real.sqrt (o.im * x.im)) * (2 * Real.sqrt (y.im * z.im)) =
      4 * Real.sqrt (o.im * x.im * y.im * z.im) := by
    have : Real.sqrt (o.im * x.im) * Real.sqrt (y.im * z.im) =
        Real.sqrt (o.im * x.im * y.im * z.im) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    linarith
  have h3 : (2 * Real.sqrt (o.im * z.im)) * (2 * Real.sqrt (x.im * y.im)) =
      4 * Real.sqrt (o.im * x.im * y.im * z.im) := by
    have : Real.sqrt (o.im * z.im) * Real.sqrt (x.im * y.im) =
        Real.sqrt (o.im * x.im * y.im * z.im) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, h1, h2, h3, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [dist_comm (y : ℂ) (z : ℂ)] at *
  linarith [hptol]

lemma sinh_le_half_exp (t : ℝ) : Real.sinh t ≤ Real.exp t / 2 := by
  rw [Real.sinh_eq]
  have h : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

lemma quarter_exp_le_sinh {t : ℝ} (ht : 1 ≤ t) : Real.exp t / 4 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (2 : ℝ) ≤ Real.exp t := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  linarith

lemma four_point_H (o x y z : UpperHalfPlane) :
    dist o y + dist x z ≤ max (dist o x + dist y z) (dist o z + dist x y) + 6 := by
  by_cases hoy : dist o y ≤ 2
  · have htri : dist x z ≤ dist o x + dist o y + dist y z := by
      linarith [dist_triangle x o z, dist_triangle o y z, dist_comm x o]
    have hle : dist o y + dist x z ≤ dist o x + dist y z + 4 := by linarith
    exact hle.trans (by linarith [le_max_left (dist o x + dist y z) (dist o z + dist x y)])
  · by_cases hxz : dist x z ≤ 2
    · have htri : dist o y ≤ dist o x + dist x z + dist y z := by
        linarith [dist_triangle o x y, dist_triangle x z y, dist_comm z y]
      have hle : dist o y + dist x z ≤ dist o x + dist y z + 4 := by linarith
      exact hle.trans (by linarith [le_max_left (dist o x + dist y z) (dist o z + dist x y)])
    · push_neg at hoy hxz
      have h1 : Real.exp (dist o y / 2) / 4 ≤ Real.sinh (dist o y / 2) :=
        quarter_exp_le_sinh (by linarith)
      have h2 : Real.exp (dist x z / 2) / 4 ≤ Real.sinh (dist x z / 2) :=
        quarter_exp_le_sinh (by linarith)
      have hpt := sinh_half_ptolemy o x y z
      have hL : Real.exp ((dist o y + dist x z) / 2) / 16 ≤
          Real.sinh (dist o y / 2) * Real.sinh (dist x z / 2) := by
        rw [add_div, Real.exp_add]
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have hR1 : Real.sinh (dist o x / 2) * Real.sinh (dist y z / 2) ≤
          Real.exp ((dist o x + dist y z) / 2) / 4 := by
        rw [add_div, Real.exp_add]
        have hs2 : 0 ≤ Real.sinh (dist y z / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
        have := mul_le_mul (sinh_le_half_exp (dist o x / 2)) (sinh_le_half_exp (dist y z / 2)) hs2 (by positivity)
        linarith
      have hR2 : Real.sinh (dist o z / 2) * Real.sinh (dist x y / 2) ≤
          Real.exp ((dist o z + dist x y) / 2) / 4 := by
        rw [add_div, Real.exp_add]
        have hs2 : 0 ≤ Real.sinh (dist x y / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
        have := mul_le_mul (sinh_le_half_exp (dist o z / 2)) (sinh_le_half_exp (dist x y / 2)) hs2 (by positivity)
        linarith
      set M := max (dist o x + dist y z) (dist o z + dist x y)
      have hM1 : Real.exp ((dist o x + dist y z) / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_left (dist o x + dist y z) (dist o z + dist x y)])
      have hM2 : Real.exp ((dist o z + dist x y) / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right (dist o x + dist y z) (dist o z + dist x y)])
      have hexp : Real.exp ((dist o y + dist x z) / 2) ≤ Real.exp (M / 2 + 3) := by
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          exact h3
        rw [Real.exp_add]
        have hbound : Real.exp ((dist o y + dist x z) / 2) ≤ 8 * Real.exp (M / 2) := by
          linarith
        nlinarith [Real.exp_pos (M / 2)]
      have hfinal := Real.exp_le_exp.mp hexp
      linarith

lemma isGromovHyperbolic_scaledH : OMA.S_mo_317049.IsGromovHyperbolic (ScaledH.{u}) := by
  refine ⟨6, by norm_num, fun o x y z => ?_⟩
  rw [← mkSH_toH o, ← mkSH_toH x, ← mkSH_toH y, ← mkSH_toH z]
  rw [gromovProduct_mkSH, gromovProduct_mkSH, gromovProduct_mkSH]
  have h := four_point_H (toH o) (toH x) (toH y) (toH z)
  rcases max_choice (dist (toH o) (toH x) + dist (toH y) (toH z))
      (dist (toH o) (toH z) + dist (toH x) (toH y)) with hm | hm
  · rw [hm] at h
    have : min (dist (toH o) (toH x) + dist (toH o) (toH y) - dist (toH x) (toH y))
        (dist (toH o) (toH y) + dist (toH o) (toH z) - dist (toH y) (toH z)) ≤
        dist (toH o) (toH y) + dist (toH o) (toH z) - dist (toH y) (toH z) := min_le_right _ _
    linarith
  · rw [hm] at h
    have : min (dist (toH o) (toH x) + dist (toH o) (toH y) - dist (toH x) (toH y))
        (dist (toH o) (toH y) + dist (toH o) (toH z) - dist (toH y) (toH z)) ≤
        dist (toH o) (toH x) + dist (toH o) (toH y) - dist (toH x) (toH y) := min_le_left _ _
    linarith

-- Step 3: Elementary inequality arsinh (C * sinh u) ≤ C * u for C ≥ 1, u ≥ 0
lemma arsinh_mul_sinh_le {C u : ℝ} (hC : 1 ≤ C) (hu : 0 ≤ u) :
    Real.arsinh (C * Real.sinh u) ≤ C * u := by
  let f : ℝ → ℝ := fun t => C * t - Real.arsinh (C * Real.sinh t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Icc 0 u, HasDerivAt f (C - C * Real.cosh t / Real.sqrt (1 + (C * Real.sinh t) ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => C * s) C t := by simpa using (hasDerivAt_id t).const_mul C
    have h2 : HasDerivAt (fun s => C * Real.sinh s) (C * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul C
    have h3 := HasDerivAt.comp (h₂ := Real.arsinh) (h := fun s => C * Real.sinh s) t
      (Real.hasDerivAt_arsinh (C * Real.sinh t)) h2
    have h4 : HasDerivAt f (C - (Real.sqrt (1 + (C * Real.sinh t) ^ 2))⁻¹ * (C * Real.cosh t)) t :=
      h1.sub h3
    have hval : C - (Real.sqrt (1 + (C * Real.sinh t) ^ 2))⁻¹ * (C * Real.cosh t) =
        C - C * Real.cosh t / Real.sqrt (1 + (C * Real.sinh t) ^ 2) := by ring
    rwa [hval] at h4
  have hmono : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have hden : 0 < Real.sqrt (1 + (C * Real.sinh t) ^ 2) := by positivity
      have hsq : Real.cosh t ≤ Real.sqrt (1 + (C * Real.sinh t) ^ 2) := by
        rw [← Real.sqrt_sq (Real.cosh_pos t).le]
        apply Real.sqrt_le_sqrt
        rw [Real.cosh_sq']
        have hC2 : 1 ≤ C ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.sinh t)]
      have hdiv : C * Real.cosh t / Real.sqrt (1 + (C * Real.sinh t) ^ 2) ≤ C := by
        rw [div_le_iff₀ hden]
        nlinarith
      linarith
  have hle : f 0 ≤ f u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  linarith [hf0, hle]

-- Gluing 3 LipschitzOnWith 1 pieces
lemma lipschitzOnWith_one_three_pieces {X : Type*} [MetricSpace X]
    {T1 T2 T3 : ℝ} (h1 : 0 ≤ T1) (h12 : T1 ≤ T2) (h23 : T2 ≤ T3)
    {p : ℝ → X}
    (hp1 : LipschitzOnWith 1 p (Icc 0 T1))
    (hp2 : LipschitzOnWith 1 p (Icc T1 T2))
    (hp3 : LipschitzOnWith 1 p (Icc T2 T3)) :
    LipschitzOnWith 1 p (Icc 0 T3) := by
  have hd1 : ∀ a ∈ Icc 0 T1, ∀ b ∈ Icc 0 T1, dist (p a) (p b) ≤ |a - b| := by
    intro a ha b hb
    simpa [Real.dist_eq] using hp1.dist_le_mul a ha b hb
  have hd2 : ∀ a ∈ Icc T1 T2, ∀ b ∈ Icc T1 T2, dist (p a) (p b) ≤ |a - b| := by
    intro a ha b hb
    simpa [Real.dist_eq] using hp2.dist_le_mul a ha b hb
  have hd3 : ∀ a ∈ Icc T2 T3, ∀ b ∈ Icc T2 T3, dist (p a) (p b) ≤ |a - b| := by
    intro a ha b hb
    simpa [Real.dist_eq] using hp3.dist_le_mul a ha b hb
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  suffices hle : ∀ u ∈ Icc 0 T3, ∀ v ∈ Icc 0 T3, u ≤ v → dist (p u) (p v) ≤ v - u by
    rcases le_total a b with hab | hab
    · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)] using hle a ha b hb hab
    · rw [dist_comm]
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] using hle b hb a ha hab
  intro u hu v hv huv
  rcases le_total u T1 with hu1 | hu1
  · rcases le_total v T1 with hv1 | hv1
    · simpa [abs_of_nonpos (sub_nonpos.mpr huv)] using hd1 u ⟨hu.1, hu1⟩ v ⟨hv.1, hv1⟩
    · rcases le_total v T2 with hv2 | hv2
      · have a1 := hd1 u ⟨hu.1, hu1⟩ T1 ⟨h1, le_rfl⟩
        have a2 := hd2 T1 ⟨le_rfl, h12⟩ v ⟨hv1, hv2⟩
        rw [abs_of_nonpos (by linarith)] at a1
        rw [abs_of_nonpos (by linarith)] at a2
        linarith [dist_triangle (p u) (p T1) (p v)]
      · have a1 := hd1 u ⟨hu.1, hu1⟩ T1 ⟨h1, le_rfl⟩
        have a2 := hd2 T1 ⟨le_rfl, h12⟩ T2 ⟨h12, le_rfl⟩
        have a3 := hd3 T2 ⟨le_rfl, h23⟩ v ⟨hv2, hv.2⟩
        rw [abs_of_nonpos (by linarith)] at a1 a2 a3
        linarith [dist_triangle (p u) (p T1) (p v), dist_triangle (p T1) (p T2) (p v)]
  · rcases le_total u T2 with hu2 | hu2
    · rcases le_total v T2 with hv2 | hv2
      · simpa [abs_of_nonpos (sub_nonpos.mpr huv)] using hd2 u ⟨hu1, hu2⟩ v ⟨by linarith, hv2⟩
      · have a2 := hd2 u ⟨hu1, hu2⟩ T2 ⟨h12, le_rfl⟩
        have a3 := hd3 T2 ⟨le_rfl, h23⟩ v ⟨hv2, hv.2⟩
        rw [abs_of_nonpos (by linarith)] at a2 a3
        linarith [dist_triangle (p u) (p T2) (p v)]
    · simpa [abs_of_nonpos (sub_nonpos.mpr huv)] using hd3 u ⟨hu2, hu.2⟩ v ⟨by linarith, hv.2⟩

-- Upper bound on integral of 4 / (2 + (t/2)^2) over [0, 2A]
lemma integral_inv_quad_bound (A : ℝ) (hA : 1 ≤ A) :
    (∫ t in (0 : ℝ)..(2 * A), (4 : ℝ) / (2 + (t / 2) ^ 2)) ≤ 20 := by
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) / (2 + (t / 2) ^ 2)) (Icc 0 (2 * A)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t _ => by positivity)
    fun_prop
  have hint1 : IntervalIntegrable (fun t : ℝ => (4 : ℝ) / (2 + (t / 2) ^ 2)) MeasureTheory.volume 0 2 :=
    (hcont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable (fun t : ℝ => (4 : ℝ) / (2 + (t / 2) ^ 2)) MeasureTheory.volume 2 (2 * A) :=
    (hcont.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hb1 : (∫ t in (0 : ℝ)..2, (4 : ℝ) / (2 + (t / 2) ^ 2)) ≤ 4 := by
    have hle : ∀ t ∈ Icc (0 : ℝ) 2, (4 : ℝ) / (2 + (t / 2) ^ 2) ≤ 2 := by
      intro t _
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t / 2)]
    calc (∫ t in (0 : ℝ)..2, (4 : ℝ) / (2 + (t / 2) ^ 2))
        ≤ ∫ _ in (0 : ℝ)..2, (2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) hint1 intervalIntegrable_const hle
      _ = 4 := by simp; norm_num
  have hb2 : (∫ t in (2 : ℝ)..(2 * A), (4 : ℝ) / (2 + (t / 2) ^ 2)) ≤ 16 := by
    have hle : ∀ t ∈ Icc (2 : ℝ) (2 * A), (4 : ℝ) / (2 + (t / 2) ^ 2) ≤ 16 / t ^ 2 := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hint_rhs : IntervalIntegrable (fun t : ℝ => (16 : ℝ) / t ^ 2) MeasureTheory.volume 2 (2 * A) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) (fun t ht => by
        have : 0 < t := by linarith [ht.1]
        positivity)
    have hftc : (∫ t in (2 : ℝ)..(2 * A), (16 : ℝ) / t ^ 2) = (-16 * (2 * A)⁻¹) - (-16 * (2 : ℝ)⁻¹) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -16 * t⁻¹)
      · intro t ht
        rw [uIcc_of_le (by linarith : (2 : ℝ) ≤ 2 * A)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hd : HasDerivAt (fun s => -16 * s⁻¹) (-16 * (-(t ^ 2)⁻¹)) t :=
          (hasDerivAt_inv ht0).const_mul (-16 : ℝ)
        have hval : -16 * (-(t ^ 2)⁻¹) = 16 / t ^ 2 := by field_simp [ht0]
        rwa [hval] at hd
      · exact hint_rhs
    calc (∫ t in (2 : ℝ)..(2 * A), (4 : ℝ) / (2 + (t / 2) ^ 2))
        ≤ ∫ t in (2 : ℝ)..(2 * A), (16 : ℝ) / t ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hint2 hint_rhs hle
      _ = (-16 * (2 * A)⁻¹) - (-16 * (2 : ℝ)⁻¹) := hftc
      _ ≤ 16 := by
        have hneg : -16 * (2 * A)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        linarith
  linarith

-- Main bound: weightedPathInf (mkSH I) (mkSH (i * exp L)) ≤ 41 for all L ≥ 1
lemma weightedPathInf_bound (L : ℝ) (hL : 1 ≤ L) :
    let x : ScaledH.{u} := mkSH UpperHalfPlane.I
    let y : ScaledH.{u} := mkSH (mkH 0 (Real.exp L) (Real.exp_pos L))
    OMA.S_mo_317049.weightedPathInf x y ≤ 41 := by
  intro x y
  set A : ℝ := 8 * L
  have hA : 1 ≤ A := by linarith
  have hApos : 0 < A := by linarith
  set C : ℝ := Real.sqrt (A ^ 2 + 1)
  have hC1 : 1 ≤ C := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hCpos : 0 < C := by linarith
  set T1 : ℝ := 2 * A
  set T2 : ℝ := 2 * A + 2 * L * C
  set T3 : ℝ := 4 * A + 2 * L * C
  have h01 : 0 ≤ T1 := by positivity
  have h12 : T1 ≤ T2 := by
    have : 0 ≤ 2 * L * C := by positivity
    linarith
  have h23 : T2 ≤ T3 := by linarith
  have h03 : 0 ≤ T3 := by linarith
  let seg1 : ℝ → UpperHalfPlane := fun t => mkH (t / 2) 1 (by norm_num)
  let seg2 : ℝ → UpperHalfPlane := fun t =>
    let s := (t - T1) / (2 * C)
    mkH (Real.exp s * A) (Real.exp s) (Real.exp_pos s)
  let seg3 : ℝ → UpperHalfPlane := fun t =>
    mkH (Real.exp L * (A - (t - T2) / 2)) (Real.exp L) (Real.exp_pos L)
  let pH : ℝ → UpperHalfPlane := fun t =>
    if t ≤ T1 then seg1 t else if t ≤ T2 then seg2 t else seg3 t
  let p : ℝ → ScaledH.{u} := fun t => mkSH (pH t)
  have hp_seg1 : ∀ t ∈ Icc 0 T1, pH t = seg1 t := fun t ht => if_pos ht.2
  have hp_seg2 : ∀ t ∈ Icc T1 T2, pH t = seg2 t := by
    intro t ht
    by_cases h : t ≤ T1
    · have ht1 : t = T1 := le_antisymm h ht.1
      subst ht1
      simp only [pH, le_refl, ↓reduceIte, seg1, seg2, T1]
      apply UpperHalfPlane.ext_re_im <;> simp
    · simp only [pH, h, ↓reduceIte, ht.2]
  have hp_seg3 : ∀ t ∈ Icc T2 T3, pH t = seg3 t := by
    intro t ht
    have hnot1 : ¬ t ≤ T1 := by
      have : 0 < 2 * L * C := by positivity
      linarith [ht.1]
    by_cases h2 : t ≤ T2
    · have ht2 : t = T2 := le_antisymm h2 ht.1
      subst ht2
      simp only [pH, hnot1, le_refl, ↓reduceIte, seg2, seg3]
      have harg : (T2 - T1) / (2 * C) = L := by
        simp only [T2, T1]
        field_simp [hCpos.ne']
        ring
      apply UpperHalfPlane.ext_re_im <;> simp [harg]
    · simp only [pH, hnot1, h2, ↓reduceIte]
  -- Endpoints
  have hp0 : p 0 = x := by
    simp only [p, x, hp_seg1 0 ⟨le_rfl, h01⟩, seg1]
    congr 1
    apply UpperHalfPlane.ext_re_im
    · simp [I_re_eq]
    · simp [I_im_eq]
  have hpT3 : p T3 = y := by
    simp only [p, y, hp_seg3 T3 ⟨h23, le_rfl⟩, seg3]
    congr 1
    have hdiff : A - (T3 - T2) / 2 = 0 := by simp only [T3, T2]; ring
    apply UpperHalfPlane.ext_re_im <;> simp [hdiff]
  -- Lipschitz on piece 1
  have hlip1 : LipschitzOnWith 1 p (Icc 0 T1) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    simp only [p, hp_seg1 a ha, hp_seg1 b hb, dist_mkSH, NNReal.coe_one, one_mul, Real.dist_eq]
    have hle := UpperHalfPlane.dist_le_dist_coe_div_sqrt (seg1 a) (seg1 b)
    have hcoe : dist ((seg1 a : UpperHalfPlane) : ℂ) (seg1 b : UpperHalfPlane) = |a - b| / 2 := by
      rw [Complex.dist_eq]
      have : ((seg1 a : UpperHalfPlane) : ℂ) - (seg1 b : UpperHalfPlane) = (((a - b) / 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [seg1, coe_mkH, Complex.sub_re, Complex.ofReal_re]; ring
        · simp only [seg1, coe_mkH, Complex.sub_im, Complex.ofReal_im, sub_self]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hden : Real.sqrt ((seg1 a).im * (seg1 b).im) = 1 := by simp [seg1]
    rw [hcoe, hden, div_one] at hle
    linarith
  -- Lipschitz on piece 2
  have hlip2 : LipschitzOnWith 1 p (Icc T1 T2) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    simp only [p, hp_seg2 a ha, hp_seg2 b hb, dist_mkSH, NNReal.coe_one, one_mul, Real.dist_eq]
    set sa := (a - T1) / (2 * C)
    set sb := (b - T1) / (2 * C)
    have hdist_eq : dist (seg2 a) (seg2 b) =
        2 * Real.arsinh (C * Real.sinh (|sa - sb| / 2)) := by
      rw [UpperHalfPlane.dist_eq]
      congr 2
      have hnum : dist ((seg2 a : UpperHalfPlane) : ℂ) (seg2 b : UpperHalfPlane) =
          |Real.exp sa - Real.exp sb| * C := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        simp only [seg2, sa, sb, coe_mkH, Complex.sub_re, Complex.sub_im]
        have hsq : (Real.exp sa * A - Real.exp sb * A) * (Real.exp sa * A - Real.exp sb * A) +
            (Real.exp sa - Real.exp sb) * (Real.exp sa - Real.exp sb) =
            (Real.exp sa - Real.exp sb) ^ 2 * (A ^ 2 + 1) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have hden : Real.sqrt ((seg2 a).im * (seg2 b).im) = Real.exp ((sa + sb) / 2) := by
        simp only [seg2, sa, sb, mkH_im]
        rw [← Real.exp_add, ← Real.sqrt_sq (Real.exp_pos ((sa + sb) / 2)).le]
        congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hnum, hden]
      have hsinh : |Real.exp sa - Real.exp sb| / (2 * Real.exp ((sa + sb) / 2)) =
          Real.sinh (|sa - sb| / 2) := by
        rcases le_total sb sa with hba | hab
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
            abs_of_nonneg (sub_nonneg.mpr hba), Real.sinh_eq]
          have h1 : Real.exp sa / Real.exp ((sa + sb) / 2) = Real.exp ((sa - sb) / 2) := by
            rw [← Real.exp_sub]; congr 1; ring
          have h2 : Real.exp sb / Real.exp ((sa + sb) / 2) = Real.exp (-((sa - sb) / 2)) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [div_mul_eq_div_div_swap, sub_div, h1, h2]
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
            abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, Real.sinh_eq]
          have h1 : Real.exp sb / Real.exp ((sa + sb) / 2) = Real.exp ((sb - sa) / 2) := by
            rw [← Real.exp_sub]; congr 1; ring
          have h2 : Real.exp sa / Real.exp ((sa + sb) / 2) = Real.exp (-((sb - sa) / 2)) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [div_mul_eq_div_div_swap, sub_div, h1, h2]
      rw [mul_div_right_comm, hsinh, mul_comm]
    rw [hdist_eq]
    have hars := arsinh_mul_sinh_le hC1 (by positivity : 0 ≤ |sa - sb| / 2)
    have hsab : |sa - sb| = |a - b| / (2 * C) := by
      have : sa - sb = (a - b) / (2 * C) := by simp only [sa, sb]; ring
      rw [this, abs_div, abs_of_pos (by positivity : 0 < 2 * C)]
    have hcalc : 2 * (2 * (C * (|sa - sb| / 2))) = |a - b| := by
      rw [hsab]; field_simp [hCpos.ne']
    linarith
  -- Lipschitz on piece 3
  have hlip3 : LipschitzOnWith 1 p (Icc T2 T3) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    simp only [p, hp_seg3 a ha, hp_seg3 b hb, dist_mkSH, NNReal.coe_one, one_mul, Real.dist_eq]
    have hle := UpperHalfPlane.dist_le_dist_coe_div_sqrt (seg3 a) (seg3 b)
    have hcoe : dist ((seg3 a : UpperHalfPlane) : ℂ) (seg3 b : UpperHalfPlane) =
        Real.exp L * (|a - b| / 2) := by
      rw [Complex.dist_eq]
      have : ((seg3 a : UpperHalfPlane) : ℂ) - (seg3 b : UpperHalfPlane) =
          ((Real.exp L * ((b - a) / 2) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [seg3, coe_mkH, Complex.sub_re, Complex.ofReal_re]; ring
        · simp only [seg3, coe_mkH, Complex.sub_im, Complex.ofReal_im, sub_self]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos L),
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    have hden : Real.sqrt ((seg3 a).im * (seg3 b).im) = Real.exp L := by
      simp only [seg3, mkH_im]
      rw [Real.sqrt_mul_self (Real.exp_pos L).le]
    rw [hcoe, hden, mul_div_cancel_left₀ _ (Real.exp_pos L).ne'] at hle
    linarith
  -- Combined Lipschitz on [0, T3]
  have hlip : LipschitzOnWith 1 p (Icc 0 T3) :=
    lipschitzOnWith_one_three_pieces h01 h12 h23 hlip1 hlip2 hlip3
  -- Continuity and integrability
  let gfun : ℝ → ℝ := fun t => Real.exp (-OMA.S_mo_317049.gromovProduct (p t) x y)
  have hg_cont : ContinuousOn gfun (Icc 0 T3) := by
    have hp_cont : ContinuousOn p (Icc 0 T3) := hlip.continuousOn
    have hgrom : ContinuousOn (fun t => OMA.S_mo_317049.gromovProduct (p t) x y) (Icc 0 T3) := by
      unfold OMA.S_mo_317049.gromovProduct
      have hd1 : ContinuousOn (fun t => dist (p t) x) (Icc 0 T3) :=
        (continuous_id.dist continuous_const).comp_continuousOn hp_cont
      have hd2 : ContinuousOn (fun t => dist (p t) y) (Icc 0 T3) :=
        (continuous_id.dist continuous_const).comp_continuousOn hp_cont
      exact ((hd1.add hd2).sub continuousOn_const).div_const 2
    exact Real.continuous_exp.comp_continuousOn hgrom.neg
  have hint1 : IntervalIntegrable gfun MeasureTheory.volume 0 T1 :=
    (hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc h01
  have hint2 : IntervalIntegrable gfun MeasureTheory.volume T1 T2 :=
    (hg_cont.mono (Icc_subset_Icc h01 h23)).intervalIntegrable_of_Icc h12
  have hint3 : IntervalIntegrable gfun MeasureTheory.volume T2 T3 :=
    (hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc h23
  have cosh_le_exp : ∀ d : ℝ, 0 ≤ d → Real.cosh d ≤ Real.exp d := by
    intro d hd
    rw [Real.cosh_eq]
    have : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hdist_xy_H : dist (toH x) (toH y) = L := by
    change dist UpperHalfPlane.I (mkH 0 (Real.exp L) (Real.exp_pos L)) = L
    rw [UpperHalfPlane.dist_of_re_eq (by simp [I_re_eq])]
    simp [I_im_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ L)]
  -- Integral bound on piece 1: ≤ 20
  have hI1 : (∫ t in (0 : ℝ)..T1, gfun t) ≤ 20 := by
    have hpt : ∀ t ∈ Icc 0 T1, gfun t ≤ 4 / (2 + (t / 2) ^ 2) := by
      intro t ht
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (pH t)) x y) ≤ 4 / (2 + (t / 2) ^ 2)
      rw [hp_seg1 t ht]
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (seg1 t)) (mkSH (toH x)) (mkSH (toH y))) ≤ _
      rw [gromovProduct_mkSH, hdist_xy_H, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have hc1 : Real.cosh (dist (seg1 t) (toH x)) = (2 + (t / 2) ^ 2) / 2 := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg1, x, toH_mkSH, mkH_re, mkH_im, I_re_eq, I_im_eq]
        ring
      have hc2 : Real.exp L / 2 ≤ Real.cosh (dist (seg1 t) (toH y)) := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg1, y, toH_mkSH, mkH_re, mkH_im]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg (t / 2), Real.exp_pos L]
      have he1 : (2 + (t / 2) ^ 2) / 2 ≤ Real.exp (dist (seg1 t) (toH x)) := by
        rw [← hc1]; exact cosh_le_exp _ dist_nonneg
      have he2 : Real.exp L / 2 ≤ Real.exp (dist (seg1 t) (toH y)) :=
        hc2.trans (cosh_le_exp _ dist_nonneg)
      have hmul := mul_le_mul he1 he2 (by positivity) (by positivity)
      rw [← Real.exp_add] at hmul
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos L)]
      linarith
    have hint_b : IntervalIntegrable (fun t : ℝ => (4 : ℝ) / (2 + (t / 2) ^ 2)) MeasureTheory.volume 0 T1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc h01 ?_
      refine ContinuousOn.div continuousOn_const ?_ (fun t _ => by positivity)
      fun_prop
    exact (intervalIntegral.integral_mono_on h01 hint1 hint_b hpt).trans (integral_inv_quad_bound A hA)
  -- Integral bound on piece 2: ≤ 1
  have hI2 : (∫ t in T1..T2, gfun t) ≤ 1 := by
    have hpt : ∀ t ∈ Icc T1 T2, gfun t ≤ 4 / (A ^ 2 + 1) := by
      intro t ht
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (pH t)) x y) ≤ 4 / (A ^ 2 + 1)
      rw [hp_seg2 t ht]
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (seg2 t)) (mkSH (toH x)) (mkSH (toH y))) ≤ _
      rw [gromovProduct_mkSH, hdist_xy_H, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      set s := (t - T1) / (2 * C)
      have hc1 : (A ^ 2 + 1) * Real.exp s / 2 ≤ Real.cosh (dist (seg2 t) (toH x)) := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg2, s, x, toH_mkSH, mkH_re, mkH_im, I_re_eq, I_im_eq]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.exp_pos s]
      have hc2 : Real.exp L / (2 * Real.exp s) ≤ Real.cosh (dist (seg2 t) (toH y)) := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg2, s, y, toH_mkSH, mkH_re, mkH_im]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (Real.exp s * A), sq_nonneg (Real.exp s), Real.exp_pos s, Real.exp_pos L]
      have he1 := hc1.trans (cosh_le_exp _ dist_nonneg)
      have he2 := hc2.trans (cosh_le_exp _ dist_nonneg)
      have hmul := mul_le_mul he1 he2 (by positivity) (by positivity)
      rw [← Real.exp_add] at hmul
      have hsimp : ((A ^ 2 + 1) * Real.exp s / 2) * (Real.exp L / (2 * Real.exp s)) =
          (A ^ 2 + 1) / 4 * Real.exp L := by
        field_simp [(Real.exp_pos s).ne']; ring
      rw [hsimp] at hmul
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos L)]
      linarith
    have hconst_eq : (T2 - T1) * ((4 : ℝ) / (A ^ 2 + 1)) = 8 * L * C / (A ^ 2 + 1) := by
      dsimp only [T2, T1]; ring
    calc (∫ t in T1..T2, gfun t)
        ≤ ∫ _ in T1..T2, (4 : ℝ) / (A ^ 2 + 1) :=
          intervalIntegral.integral_mono_on h12 hint2 intervalIntegrable_const hpt
      _ = (T2 - T1) * (4 / (A ^ 2 + 1)) := by simp [smul_eq_mul, mul_div_assoc]
      _ = 8 * L * C / (A ^ 2 + 1) := hconst_eq
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hCsq : C ^ 2 = A ^ 2 + 1 := Real.sq_sqrt (by positivity)
        have h8LC : 8 * L ≤ C := by
          have : (8 * L) ^ 2 ≤ A ^ 2 + 1 := by simp only [A]; nlinarith
          have := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq (by positivity)] at this
        nlinarith [hCpos]
  -- Integral bound on piece 3: ≤ 20
  have hI3 : (∫ t in T2..T3, gfun t) ≤ 20 := by
    have hpt : ∀ t ∈ Icc T2 T3, gfun t ≤ 4 / (2 + ((T3 - t) / 2) ^ 2) := by
      intro t ht
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (pH t)) x y) ≤ 4 / (2 + ((T3 - t) / 2) ^ 2)
      rw [hp_seg3 t ht]
      change Real.exp (-OMA.S_mo_317049.gromovProduct (mkSH (seg3 t)) (mkSH (toH x)) (mkSH (toH y))) ≤ _
      rw [gromovProduct_mkSH, hdist_xy_H, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      set v := (T3 - t) / 2
      have hv_eq : A - (t - T2) / 2 = v := by simp only [v, T3, T2]; ring
      have hc2 : Real.cosh (dist (seg3 t) (toH y)) = (2 + v ^ 2) / 2 := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg3, hv_eq, y, toH_mkSH, mkH_re, mkH_im]
        field_simp [(Real.exp_pos L).ne']
        ring
      have hc1 : Real.exp L / 2 ≤ Real.cosh (dist (seg3 t) (toH x)) := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [seg3, hv_eq, x, toH_mkSH, mkH_re, mkH_im, I_re_eq, I_im_eq]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg (Real.exp L * v), Real.exp_pos L]
      have he1 := hc1.trans (cosh_le_exp _ dist_nonneg)
      have he2 : (2 + v ^ 2) / 2 ≤ Real.exp (dist (seg3 t) (toH y)) := by
        rw [← hc2]; exact cosh_le_exp _ dist_nonneg
      have hmul := mul_le_mul he1 he2 (by positivity) (by positivity)
      rw [← Real.exp_add] at hmul
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos L)]
      linarith
    have hint_b : IntervalIntegrable (fun t : ℝ => (4 : ℝ) / (2 + ((T3 - t) / 2) ^ 2))
        MeasureTheory.volume T2 T3 := by
      refine ContinuousOn.intervalIntegrable_of_Icc h23 ?_
      refine ContinuousOn.div continuousOn_const ?_ (fun t _ => by positivity)
      fun_prop
    have hsub : (∫ t in T2..T3, (4 : ℝ) / (2 + ((T3 - t) / 2) ^ 2)) =
        ∫ u in (0 : ℝ)..(2 * A), (4 : ℝ) / (2 + (u / 2) ^ 2) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (4 : ℝ) / (2 + (u / 2) ^ 2)) T3 (a := T2) (b := T3)
      have hT32 : T3 - T2 = 2 * A := by simp only [T3, T2]; ring
      rw [sub_self, hT32] at h1
      exact h1
    exact ((intervalIntegral.integral_mono_on h23 hint3 hint_b hpt).trans_eq hsub).trans
      (integral_inv_quad_bound A hA)
  -- Total integral ≤ 41
  have hItot : (∫ t in (0 : ℝ)..T3, gfun t) ≤ 41 := by
    have h12_int : IntervalIntegrable gfun MeasureTheory.volume 0 T2 :=
      hint1.trans hint2
    rw [← intervalIntegral.integral_add_adjacent_intervals h12_int hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith
  unfold OMA.S_mo_317049.weightedPathInf
  refine (csInf_le ?_ ?_).trans hItot
  · refine ⟨0, ?_⟩
    rintro r ⟨T, q, hT, -, -, -, rfl⟩
    exact intervalIntegral.integral_nonneg hT fun t _ => (Real.exp_pos _).le
  · exact ⟨T3, p, h03, hp0, hpT3, hlip, rfl⟩

end MO317049Proof

theorem OMA.solution : type_of% @OMA.S_mo_317049.main := by
  intro hall
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    hall (MO317049Proof.ScaledH) MO317049Proof.isGeodesic_scaledH MO317049Proof.isGromovHyperbolic_scaledH
  set L : ℝ := max 1 ((B + 42) / (2 * A))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLB : (B + 42) / (2 * A) ≤ L := le_max_right _ _
  set x : MO317049Proof.ScaledH := MO317049Proof.mkSH UpperHalfPlane.I
  set y : MO317049Proof.ScaledH := MO317049Proof.mkSH (MO317049Proof.mkH 0 (Real.exp L) (Real.exp_pos L))
  have hup := MO317049Proof.weightedPathInf_bound L hL1
  have hlo := hbound x y
  have hdist : dist x y = 2 * L := by
    rw [MO317049Proof.dist_mkSH, UpperHalfPlane.dist_of_re_eq (by simp [MO317049Proof.I_re_eq])]
    simp [MO317049Proof.I_im_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ L)]
  rw [hdist] at hlo
  have hge : B + 42 ≤ A * (2 * L) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * A)).mp hLB
    linarith
  linarith
