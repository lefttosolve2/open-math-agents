import OMAStatements.S_mo_438917


open NormedSpace
open scoped Matrix

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ

private def form (p q x y : ℝ) : M := !![p + x, q + y; y - q, p - x]

private def J : M := form 0 1 0 0

private noncomputable def rotationMatrix2 (t : ℝ) : M :=
  form (Real.cos t) (Real.sin t) 0 0

private theorem form_det (p q x y : ℝ) :
    (form p q x y).det = p ^ 2 + q ^ 2 - x ^ 2 - y ^ 2 := by
  simp [form, Matrix.det_fin_two]
  ring

private theorem form_sq (q x y : ℝ) :
    form 0 q x y * form 0 q x y = (x ^ 2 + y ^ 2 - q ^ 2) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [form, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

private theorem form_rotate_neg (p q x y t : ℝ) :
    form p q x y * rotationMatrix2 (-t) =
      form (p * Real.cos t + q * Real.sin t) (q * Real.cos t - p * Real.sin t)
        (x * Real.cos t + y * Real.sin t) (y * Real.cos t - x * Real.sin t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, rotationMatrix2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg,
      Real.sin_neg] <;> ring

private theorem rotation_inv (t : ℝ) : rotationMatrix2 (-t) * rotationMatrix2 t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotationMatrix2, form, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Real.cos_neg, Real.sin_neg] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

private theorem form_add_smul (c s q x y : ℝ) :
    c • (1 : M) + s • form 0 q x y = form c (s * q) (s * x) (s * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [form, Matrix.one_apply] <;> ring

private theorem skew_form (a φ q x y : ℝ) :
    (1 / 2 : ℝ) • ((a • (1 : M) + φ • form 0 q x y).transpose -
      (a • (1 : M) + φ • form 0 q x y)) = -(φ * q) • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, form, Matrix.one_apply, Matrix.transpose_apply] <;> ring

open scoped Matrix.Norms.Operator in
private theorem exp_of_square (A : M) (hA : A * A = -1) (a b : ℝ) :
    exp (a • (1 : M) + b • A) =
      Real.exp a • (Real.cos b • (1 : M) + Real.sin b • A) := by
  let F : ℂ →ₐ[ℝ] M := Complex.liftAux A hA
  have hF : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have hmap (x y : ℝ) :
      F ((x : ℂ) + (y : ℂ) * Complex.I) = x • (1 : M) + y • A := by
    simp [F, Algebra.algebraMap_eq_smul_one]
  calc
    exp (a • (1 : M) + b • A) = exp (F ((a : ℂ) + (b : ℂ) * Complex.I)) := by
      rw [hmap]
    _ = F (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.map_exp F hF ((a : ℂ) + (b : ℂ) * Complex.I)).symm
    _ = _ := by
      rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.real_smul, map_smul, hmap]

private theorem exp_J (t : ℝ) : exp (t • J) = rotationMatrix2 t := by
  have hJ : J * J = -1 := by
    simpa [J] using form_sq 1 0 0
  simpa [J, rotationMatrix2, form_add_smul] using exp_of_square J hJ 0 t

private theorem large_angle (p q r bound : ℝ) (hr : 0 < r) (hnorm : r ^ 2 = p ^ 2 + q ^ 2) :
    ∃ θ : ℝ, bound < θ ∧ p = r * Real.cos θ ∧ q = r * Real.sin θ := by
  let z : ℂ := ⟨p, q⟩
  have hzNorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (p * p + q * q) = r
    rw [show p * p + q * q = r ^ 2 by nlinarith, Real.sqrt_sq hr.le]
  have hz : z ≠ 0 := by
    intro h
    simp [h] at hzNorm
    linarith
  have hperiod : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((bound - z.arg) / (2 * Real.pi))
  refine ⟨z.arg + k * (2 * Real.pi), ?_, ?_, ?_⟩
  · have := (div_lt_iff₀ hperiod).mp hk
    linarith
  · rw [Real.cos_add_nat_mul_two_pi, Complex.cos_arg hz, hzNorm]
    change p = r * (p / r)
    field_simp
  · rw [Real.sin_add_nat_mul_two_pi, Complex.sin_arg, hzNorm]
    change q = r * (q / r)
    field_simp

private theorem choose_angle (r θ : ℝ) (hr : 1 < r) (hθ : Real.pi / 2 * r < θ) :
    ∃ φ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      (θ + Real.arccos (Real.cos φ / r)) * Real.sin φ =
        φ * Real.sqrt (r ^ 2 - Real.cos φ ^ 2) := by
  let f := fun φ : ℝ =>
    (θ + Real.arccos (Real.cos φ / r)) * Real.sin φ -
      φ * Real.sqrt (r ^ 2 - Real.cos φ ^ 2)
  have hc : Continuous f := by
    unfold f
    fun_prop
  have ha : 0 < f (Real.pi / 2) := by
    dsimp [f]
    rw [Real.cos_pi_div_two, zero_div, Real.arccos_zero, Real.sin_pi_div_two,
      mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.sqrt_sq (by linarith)]
    linarith [Real.pi_pos]
  have hb : f Real.pi < 0 := by
    have hs : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    dsimp [f]
    rw [Real.sin_pi, mul_zero, Real.cos_pi]
    norm_num
    exact mul_pos Real.pi_pos hs
  have hπ : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨φ, hφ, hf⟩ := intermediate_value_Icc' hπ hc.continuousOn
    (show 0 ∈ Set.Icc (f Real.pi) (f (Real.pi / 2)) from ⟨hb.le, ha.le⟩)
  refine ⟨φ, ⟨?_, ?_⟩, sub_eq_zero.mp hf⟩
  · exact lt_of_le_of_ne hφ.1 (by intro h; rw [← h] at hf; linarith)
  · exact lt_of_le_of_ne hφ.2 (by intro h; rw [h] at hf; linarith)

private theorem rotate_coordinates (p q r θ β : ℝ)
    (hp : p = r * Real.cos θ) (hq : q = r * Real.sin θ) :
    p * Real.cos (θ + β) + q * Real.sin (θ + β) = r * Real.cos β ∧
    q * Real.cos (θ + β) - p * Real.sin (θ + β) = -(r * Real.sin β) := by
  constructor
  · calc
      _ = r * Real.cos β * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        rw [hp, hq, Real.cos_add, Real.sin_add]
        ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · calc
      _ = -(r * Real.sin β) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        rw [hp, hq, Real.cos_add, Real.sin_add]
        ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem normalized (p q x y : ℝ)
    (hd : p ^ 2 + q ^ 2 - x ^ 2 - y ^ 2 = 1) :
    ∃ t φ u v w : ℝ, v ^ 2 + w ^ 2 - u ^ 2 = -1 ∧ φ * u = -t ∧
      form p q x y * rotationMatrix2 (-t) =
        Real.cos φ • (1 : M) + Real.sin φ • form 0 u v w := by
  let r := Real.sqrt (p ^ 2 + q ^ 2)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 1 ≤ r := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hrpos : 0 < r := by linarith
  obtain ⟨θ, hθ, hp, hq⟩ := large_angle p q r (max Real.pi (Real.pi / 2 * r)) hrpos hrsq
  have hθπ : Real.pi < θ := (le_max_left _ _).trans_lt hθ
  have hθr : Real.pi / 2 * r < θ := (le_max_right _ _).trans_lt hθ
  rcases eq_or_lt_of_le hr with hOne | hLarge
  · have hxy : x ^ 2 + y ^ 2 = 0 := by nlinarith [hOne]
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    let t := θ + Real.pi
    let u := -t / Real.pi
    have hπ := Real.pi_pos
    have hu : u ≤ -1 := by
      dsimp [u, t]
      apply (div_le_iff₀ hπ).2
      linarith
    have huSquare : 0 ≤ u ^ 2 - 1 := by nlinarith
    refine ⟨t, Real.pi, u, Real.sqrt (u ^ 2 - 1), 0, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt huSquare]
      ring
    · dsimp [u]
      field_simp
    · obtain ⟨hP, hQ⟩ := rotate_coordinates p q r θ Real.pi hp hq
      change p * Real.cos t + q * Real.sin t = r * Real.cos Real.pi at hP
      change q * Real.cos t - p * Real.sin t = -(r * Real.sin Real.pi) at hQ
      rw [form_rotate_neg, form_add_smul, hP, hQ, hx, hy, ← hOne]
      simp
  · obtain ⟨φ, hφ, hroot⟩ := choose_angle r θ hLarge hθr
    let β := Real.arccos (Real.cos φ / r)
    let t := θ + β
    have hcos : r * Real.cos β = Real.cos φ := by
      have hlo : -1 ≤ Real.cos φ / r := (le_div_iff₀ hrpos).2 (by
        nlinarith [Real.neg_one_le_cos φ])
      have hhi : Real.cos φ / r ≤ 1 := (div_le_iff₀ hrpos).2 (by
        nlinarith [Real.cos_le_one φ])
      dsimp [β]
      rw [Real.cos_arccos hlo hhi]
      field_simp
    have hsin : r * Real.sin β = Real.sqrt (r ^ 2 - Real.cos φ ^ 2) := by
      have hs : 0 ≤ r * Real.sin β := mul_nonneg hr₀
        (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
      have hsq : (r * Real.sin β) ^ 2 = r ^ 2 - Real.cos φ ^ 2 := by
        rw [← hcos]
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq β
      rw [← hsq, Real.sqrt_sq hs]
    let skew := -(r * Real.sin β)
    let a := x * Real.cos t + y * Real.sin t
    let b := y * Real.cos t - x * Real.sin t
    have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi
      ((show 0 < Real.pi / 2 by positivity).trans hφ.1) hφ.2
    have hab : a ^ 2 + b ^ 2 = x ^ 2 + y ^ 2 := by
      dsimp [a, b]
      linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq t
    have hskew : skew ^ 2 = r ^ 2 - Real.cos φ ^ 2 := by
      dsimp [skew]
      rw [neg_sq, ← hcos]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq β
    have hsq : a ^ 2 + b ^ 2 - skew ^ 2 = -(Real.sin φ) ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq φ]
    refine ⟨t, φ, skew / Real.sin φ, a / Real.sin φ, b / Real.sin φ, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, div_pow, ← add_div, ← sub_div, hsq]
      field_simp
    · change t * Real.sin φ = φ * Real.sqrt (r ^ 2 - Real.cos φ ^ 2) at hroot
      rw [← mul_div_assoc, div_eq_iff hs.ne']
      dsimp [skew]
      rw [hsin]
      linarith
    · obtain ⟨hP, hQ⟩ := rotate_coordinates p q r θ β hp hq
      change p * Real.cos t + q * Real.sin t = r * Real.cos β at hP
      change q * Real.cos t - p * Real.sin t = skew at hQ
      rw [form_rotate_neg, form_add_smul, hP, hQ, hcos]
      simp [mul_div_cancel₀, hs.ne', a, b]

theorem OMA.solution : type_of% @OMA.S_mo_438917.main := by
  intro G hG
  let scale := Real.sqrt G.det
  have hscale : 0 < scale := Real.sqrt_pos.2 hG
  have hscalesq : scale ^ 2 = G.det := Real.sq_sqrt hG.le
  let H : M := scale⁻¹ • G
  let p := (H 0 0 + H 1 1) / 2
  let q := (H 0 1 - H 1 0) / 2
  let x := (H 0 0 - H 1 1) / 2
  let y := (H 0 1 + H 1 0) / 2
  have hH : form p q x y = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [form, p, q, x, y] <;> ring
  have hdet : (form p q x y).det = 1 := by
    rw [hH]
    dsimp [H]
    rw [Matrix.det_smul, Fintype.card_fin, ← hscalesq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hscale.ne')]
  obtain ⟨t, φ, u, v, w, hA, hφu, hrotation⟩ :=
    normalized p q x y ((form_det p q x y).symm.trans hdet)
  let A := form 0 u v w
  have hAsq : A * A = -1 := by
    simp [A, form_sq, hA]
  refine ⟨Real.log scale • (1 : M) + φ • A, ?_⟩
  rw [skew_form, hφu, neg_neg, exp_J, exp_of_square A hAsq, Real.exp_log hscale]
  change form p q x y * rotationMatrix2 (-t) =
    Real.cos φ • (1 : M) + Real.sin φ • A at hrotation
  rw [← hrotation, smul_mul_assoc, mul_assoc, rotation_inv, mul_one, hH]
  dsimp [H]
  rw [smul_smul, mul_inv_cancel₀ hscale.ne', one_smul]

