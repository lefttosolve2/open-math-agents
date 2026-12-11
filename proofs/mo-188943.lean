import OMAStatements.S_mo_188943

open OMA.S_mo_188943

private def mat2 {R : Type} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-! ### Section 1: Complex square roots and quaternion algebra splitting -/

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hnorm : r ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have habs : |z.re| ≤ r := by
    have hsq : z.re ^ 2 ≤ r ^ 2 := by
      rw [hnorm]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h1 := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hr_nonneg] at h1
  have hle := abs_le.mp habs
  have hplus : 0 ≤ (r + z.re) / 2 := by
    apply div_nonneg _ (by norm_num)
    have : 0 ≤ r + z.re := by
      have h := add_le_add_left hle.1 r
      simpa [add_comm] using h
    exact this
  have hminus : 0 ≤ (r - z.re) / 2 := by
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr hle.2
  let u : ℝ := Real.sqrt ((r + z.re) / 2)
  let v : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hplus
  have hv2 : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hminus
  have huv_nonneg : 0 ≤ 2 * u * v :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have huv2 : (2 * u * v) ^ 2 = z.im ^ 2 := by
    calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu2, hv2]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.re ^ 2 + z.im ^ 2 - z.re ^ 2 := by rw [hnorm]
      _ = z.im ^ 2 := by ring
  have huv_abs : 2 * u * v = |z.im| := by
    have h := sq_eq_sq₀ huv_nonneg (abs_nonneg z.im)
    rw [sq_abs] at h
    exact h.mp huv2
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      calc u * u - v * v = u ^ 2 - v ^ 2 := by ring
        _ = (r + z.re) / 2 - (r - z.re) / 2 := by rw [hu2, hv2]
        _ = z.re := by ring
    · simp only [sq, Complex.mul_im]
      calc u * v + v * u = 2 * u * v := by ring
        _ = |z.im| := huv_abs
        _ = z.im := abs_of_nonneg him
  · refine ⟨⟨u, -v⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      calc u * u - (-v) * (-v) = u ^ 2 - v ^ 2 := by ring
        _ = (r + z.re) / 2 - (r - z.re) / 2 := by rw [hu2, hv2]
        _ = z.re := by ring
    · simp only [sq, Complex.mul_im]
      have him_le : z.im ≤ 0 := le_of_not_ge him
      calc u * (-v) + (-v) * u = -(2 * u * v) := by ring
        _ = -|z.im| := by rw [huv_abs]
        _ = -(-z.im) := by rw [abs_of_nonpos him_le]
        _ = z.im := neg_neg _

private lemma sl1Quat_split_ring {K : Type} [Field K] [CharZero K]
    (a b α β : K) (hα : α ^ 2 = a) (hβ : β ^ 2 = b) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    ∃ Φ : SL1Quat K a b → SL2 K, Function.Bijective Φ ∧
      ∀ p q : SL1Quat K a b, (Φ (sl1Mul p q)).1 = (Φ p).1 * (Φ q).1 := by
  let toMat : Quat K a b → Matrix (Fin 2) (Fin 2) K := fun q =>
    mat2 (q.w + α * q.x) (β * (q.y + α * q.z)) (β * (q.y - α * q.z)) (q.w - α * q.x)
  have hdet : ∀ q : Quat K a b, (toMat q).det = qNrd q := by
    intro q
    rw [Matrix.det_fin_two]
    simp only [toMat, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, qNrd]
    calc (q.w + α * q.x) * (q.w - α * q.x) -
          (β * (q.y + α * q.z)) * (β * (q.y - α * q.z))
        = q.w ^ 2 - α ^ 2 * q.x ^ 2 - β ^ 2 * q.y ^ 2 + α ^ 2 * β ^ 2 * q.z ^ 2 := by ring
      _ = q.w ^ 2 - a * q.x ^ 2 - b * q.y ^ 2 + a * b * q.z ^ 2 := by rw [hα, hβ]
  have hmul : ∀ p q : Quat K a b, toMat (qMul p q) = toMat p * toMat q := by
    intro p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two];
       simp only [toMat, mat2, qMul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
    · calc (p.w * q.w + a * p.x * q.x + b * p.y * q.y - a * b * p.z * q.z) +
            α * (p.w * q.x + p.x * q.w - b * p.y * q.z + b * p.z * q.y)
          = (p.w * q.w + α ^ 2 * p.x * q.x + β ^ 2 * p.y * q.y - α ^ 2 * β ^ 2 * p.z * q.z) +
            α * (p.w * q.x + p.x * q.w - β ^ 2 * p.y * q.z + β ^ 2 * p.z * q.y) := by rw [hα, hβ]
        _ = (p.w + α * p.x) * (q.w + α * q.x) +
            β * (p.y + α * p.z) * (β * (q.y - α * q.z)) := by ring
    · calc β * ((p.w * q.y + p.y * q.w + a * p.x * q.z - a * p.z * q.x) +
            α * (p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x))
          = β * ((p.w * q.y + p.y * q.w + α ^ 2 * p.x * q.z - α ^ 2 * p.z * q.x) +
            α * (p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x)) := by rw [hα]
        _ = (p.w + α * p.x) * (β * (q.y + α * q.z)) +
            β * (p.y + α * p.z) * (q.w - α * q.x) := by ring
    · calc β * ((p.w * q.y + p.y * q.w + a * p.x * q.z - a * p.z * q.x) -
            α * (p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x))
          = β * ((p.w * q.y + p.y * q.w + α ^ 2 * p.x * q.z - α ^ 2 * p.z * q.x) -
            α * (p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x)) := by rw [hα]
        _ = β * (p.y - α * p.z) * (q.w + α * q.x) +
            (p.w - α * p.x) * (β * (q.y - α * q.z)) := by ring
    · calc (p.w * q.w + a * p.x * q.x + b * p.y * q.y - a * b * p.z * q.z) -
            α * (p.w * q.x + p.x * q.w - b * p.y * q.z + b * p.z * q.y)
          = (p.w * q.w + α ^ 2 * p.x * q.x + β ^ 2 * p.y * q.y - α ^ 2 * β ^ 2 * p.z * q.z) -
            α * (p.w * q.x + p.x * q.w - β ^ 2 * p.y * q.z + β ^ 2 * p.z * q.y) := by rw [hα, hβ]
        _ = β * (p.y - α * p.z) * (β * (q.y + α * q.z)) +
            (p.w - α * p.x) * (q.w - α * q.x) := by ring
  let Φ : SL1Quat K a b → SL2 K := fun q => ⟨toMat q.1, by rw [hdet, q.2]⟩
  have h2 : (2 : K) ≠ 0 := by norm_num
  refine ⟨Φ, ⟨?_, ?_⟩, fun p q => hmul p.1 q.1⟩
  · intro p q hpq
    have hM : toMat p.1 = toMat q.1 := congrArg Subtype.val hpq
    have h00 : p.1.w + α * p.1.x = q.1.w + α * q.1.x := by
      simpa [toMat, mat2] using congrFun (congrFun hM 0) 0
    have h11 : p.1.w - α * p.1.x = q.1.w - α * q.1.x := by
      simpa [toMat, mat2] using congrFun (congrFun hM 1) 1
    have h01 : β * (p.1.y + α * p.1.z) = β * (q.1.y + α * q.1.z) := by
      simpa [toMat, mat2] using congrFun (congrFun hM 0) 1
    have h10 : β * (p.1.y - α * p.1.z) = β * (q.1.y - α * q.1.z) := by
      simpa [toMat, mat2] using congrFun (congrFun hM 1) 0
    have hw : p.1.w = q.1.w := by
      have h : 2 * (p.1.w - q.1.w) = 0 := by
        calc 2 * (p.1.w - q.1.w) = (p.1.w + α * p.1.x) - (q.1.w + α * q.1.x) +
              ((p.1.w - α * p.1.x) - (q.1.w - α * q.1.x)) := by ring
          _ = 0 := by rw [h00, h11]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
    have hx : p.1.x = q.1.x := by
      have h : 2 * α * (p.1.x - q.1.x) = 0 := by
        calc 2 * α * (p.1.x - q.1.x) = (p.1.w + α * p.1.x) - (q.1.w + α * q.1.x) -
              ((p.1.w - α * p.1.x) - (q.1.w - α * q.1.x)) := by ring
          _ = 0 := by rw [h00, h11]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 hα0))
    have hy : p.1.y = q.1.y := by
      have h : 2 * β * (p.1.y - q.1.y) = 0 := by
        calc 2 * β * (p.1.y - q.1.y) = (β * (p.1.y + α * p.1.z) - β * (q.1.y + α * q.1.z)) +
              (β * (p.1.y - α * p.1.z) - β * (q.1.y - α * q.1.z)) := by ring
          _ = 0 := by rw [h01, h10]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 hβ0))
    have hz : p.1.z = q.1.z := by
      have h : 2 * α * β * (p.1.z - q.1.z) = 0 := by
        calc 2 * α * β * (p.1.z - q.1.z) = (β * (p.1.y + α * p.1.z) - β * (q.1.y + α * q.1.z)) -
              (β * (p.1.y - α * p.1.z) - β * (q.1.y - α * q.1.z)) := by ring
          _ = 0 := by rw [h01, h10]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero h2 hα0) hβ0))
    apply Subtype.ext
    rcases p with ⟨⟨pw, px, py, pz⟩, _⟩
    rcases q with ⟨⟨qw, qx, qy, qz⟩, _⟩
    simp only at hw hx hy hz
    subst hw; subst hx; subst hy; subst hz; rfl
  · rintro ⟨A, hA⟩
    let q : Quat K a b :=
      ⟨(A 0 0 + A 1 1) / 2, (A 0 0 - A 1 1) / (2 * α),
       (A 0 1 + A 1 0) / (2 * β), (A 0 1 - A 1 0) / (2 * α * β)⟩
    have hto : toMat q = A := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [toMat, mat2, q]; field_simp [h2, hα0]; ring
      · simp [toMat, mat2, q]; field_simp [h2, hα0, hβ0]; ring
      · simp [toMat, mat2, q]; field_simp [h2, hα0, hβ0]; ring
      · simp [toMat, mat2, q]; field_simp [h2, hα0]; ring
    have hq : qNrd q = 1 := by
      rw [← hdet q, hto, hA]
    exact ⟨⟨q, hq⟩, Subtype.ext hto⟩

private lemma sl1Quat_split_complex (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ Φ : SL1Quat ℂ a b → SL2 ℂ, Function.Bijective Φ ∧
      ∀ p q : SL1Quat ℂ a b, (Φ (sl1Mul p q)).1 = (Φ p).1 * (Φ q).1 := by
  rcases exists_sq_eq_complex a with ⟨α, hα⟩
  rcases exists_sq_eq_complex b with ⟨β, hβ⟩
  have hα0 : α ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hα; exact ha hα.symm
  have hβ0 : β ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hβ; exact hb hβ.symm
  exact sl1Quat_split_ring a b α β hα hβ hα0 hβ0

/-! ### Section 2: Part (1) — Automorphisms of `sl₂(ℂ) × sl₂(ℂ)` -/

private def H2 : sl2 ℂ := ⟨mat2 1 0 0 (-1), by simp [mat2]⟩
private def E2 : sl2 ℂ := ⟨mat2 0 1 0 0, by simp [mat2]⟩
private def F2 : sl2 ℂ := ⟨mat2 0 0 1 0, by simp [mat2]⟩
private def Z2 : sl2 ℂ := ⟨0, by simp⟩

private def sl2Add (X Y : sl2 ℂ) : sl2 ℂ :=
  ⟨X.1 + Y.1, by simp [add_add_add_comm, X.2, Y.2]⟩

private def sl2Smul (c : ℂ) (X : sl2 ℂ) : sl2 ℂ :=
  ⟨c • X.1, by simp [smul_eq_mul, ← mul_add, X.2]⟩

private lemma sl2_decomp (X : sl2 ℂ) :
    X = sl2Add (sl2Smul (X.1 0 0) H2) (sl2Add (sl2Smul (X.1 0 1) E2) (sl2Smul (X.1 1 0) F2)) := by
  apply Subtype.ext
  ext i j
  have htr : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right X.2
  fin_cases i <;> fin_cases j <;> simp [sl2Add, sl2Smul, H2, E2, F2, mat2, htr]

private lemma sl2Bracket_HE : sl2Bracket H2 E2 = sl2Smul 2 E2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [sl2Bracket, H2, E2, sl2Smul, mat2]; try ring)

private lemma sl2Bracket_HF : sl2Bracket H2 F2 = sl2Smul (-2) F2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [sl2Bracket, H2, F2, sl2Smul, mat2]; try ring)

private lemma sl2Bracket_EF : sl2Bracket E2 F2 = H2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Bracket, H2, E2, F2, mat2]

private lemma mat2_inv_right (g : GL2C) :
    g.1 * ((g.1.det)⁻¹ • mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)) = 1 := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1.det := (Matrix.det_fin_two g.1).symm
  have hd0 : g.1.det ≠ 0 := g.2
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.smul_apply, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc g.1 0 0 * (g.1.det⁻¹ * g.1 1 1) + g.1 0 1 * (g.1.det⁻¹ * -g.1 1 0)
        = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
      _ = g.1.det⁻¹ * g.1.det := by rw [hd]
      _ = 1 := inv_mul_cancel₀ hd0
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.smul_apply, Matrix.of_apply,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc g.1 1 0 * (g.1.det⁻¹ * -g.1 0 1) + g.1 1 1 * (g.1.det⁻¹ * g.1 0 0)
        = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
      _ = g.1.det⁻¹ * g.1.det := by rw [hd]
      _ = 1 := inv_mul_cancel₀ hd0

private lemma mat2_inv_left (g : GL2C) :
    ((g.1.det)⁻¹ • mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)) * g.1 = 1 := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1.det := (Matrix.det_fin_two g.1).symm
  have hd0 : g.1.det ≠ 0 := g.2
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.smul_apply, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc g.1.det⁻¹ * g.1 1 1 * g.1 0 0 + g.1.det⁻¹ * -g.1 0 1 * g.1 1 0
        = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
      _ = g.1.det⁻¹ * g.1.det := by rw [hd]
      _ = 1 := inv_mul_cancel₀ hd0
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.smul_apply, Matrix.of_apply,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc g.1.det⁻¹ * -g.1 1 0 * g.1 0 1 + g.1.det⁻¹ * g.1 0 0 * g.1 1 1
        = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
      _ = g.1.det⁻¹ * g.1.det := by rw [hd]
      _ = 1 := inv_mul_cancel₀ hd0

private lemma adGL2C_mul_eq (g : GL2C) (X : sl2 ℂ) :
    (adGL2C g X).1 * g.1 = g.1 * X.1 := by
  change ((g.1.det)⁻¹ • (g.1 * X.1 * mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0))) * g.1 =
    g.1 * X.1
  calc ((g.1.det)⁻¹ • (g.1 * X.1 * mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0))) * g.1
      = (g.1 * X.1) * (((g.1.det)⁻¹ • mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)) * g.1) := by
          simp [Matrix.mul_assoc]
    _ = g.1 * X.1 := by rw [mat2_inv_left g, mul_one]

private lemma adGL2C_eq_of_mul_eq (g : GL2C) (X Y : sl2 ℂ) (h : Y.1 * g.1 = g.1 * X.1) :
    adGL2C g X = Y := by
  apply Subtype.ext
  let ginv := (g.1.det)⁻¹ • mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)
  calc (adGL2C g X).1 = (g.1 * X.1) * ginv := by
          change (g.1.det)⁻¹ • (g.1 * X.1 * mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)) = _
          simp only [ginv, Matrix.mul_smul]
    _ = (Y.1 * g.1) * ginv := by rw [← h]
    _ = Y.1 * (g.1 * ginv) := Matrix.mul_assoc _ _ _
    _ = Y.1 := by rw [mat2_inv_right g, mul_one]

private lemma adGL2C_eq_iff (g₁ g₂ : GL2C) :
    (∀ X, adGL2C g₁ X = adGL2C g₂ X) ↔ ∃ c : ℂ, c ≠ 0 ∧ g₁.1 = c • g₂.1 := by
  constructor
  · intro had
    let g₂inv : Matrix (Fin 2) (Fin 2) ℂ :=
      (g₂.1.det)⁻¹ • mat2 (g₂.1 1 1) (-g₂.1 0 1) (-g₂.1 1 0) (g₂.1 0 0)
    let hM : Matrix (Fin 2) (Fin 2) ℂ := g₂inv * g₁.1
    have hcomm : ∀ X : sl2 ℂ, X.1 * hM = hM * X.1 := by
      intro X
      have h1 : (adGL2C g₁ X).1 * g₁.1 = g₁.1 * X.1 := adGL2C_mul_eq g₁ X
      have h2 : (adGL2C g₂ X).1 * g₂.1 = g₂.1 * X.1 := adGL2C_mul_eq g₂ X
      rw [had X] at h1
      have h3 : g₂inv * ((adGL2C g₂ X).1 * g₂.1) = X.1 := by
        rw [h2, ← Matrix.mul_assoc, mat2_inv_left g₂, one_mul]
      have h4 : g₂inv * (adGL2C g₂ X).1 = X.1 * g₂inv := by
        calc g₂inv * (adGL2C g₂ X).1 = g₂inv * (adGL2C g₂ X).1 * (g₂.1 * g₂inv) := by
                rw [mat2_inv_right g₂, mul_one]
          _ = (g₂inv * ((adGL2C g₂ X).1 * g₂.1)) * g₂inv := by simp [Matrix.mul_assoc]
          _ = X.1 * g₂inv := by rw [h3]
      calc X.1 * hM = (X.1 * g₂inv) * g₁.1 := (Matrix.mul_assoc _ _ _).symm
        _ = (g₂inv * (adGL2C g₂ X).1) * g₁.1 := by rw [h4]
        _ = g₂inv * ((adGL2C g₂ X).1 * g₁.1) := Matrix.mul_assoc _ _ _
        _ = g₂inv * (g₁.1 * X.1) := by rw [h1]
        _ = hM * X.1 := (Matrix.mul_assoc _ _ _).symm
    have hH := hcomm H2
    have hE := hcomm E2
    have h01 : hM 0 1 = 0 := by
      have h := congrFun (congrFun hH 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [H2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, mul_zero, mul_neg, mul_one, zero_add] at h
      have h2 : (2 : ℂ) * hM 0 1 = 0 := by
        calc (2 : ℂ) * hM 0 1 = hM 0 1 + hM 0 1 := by ring
          _ = -hM 0 1 + hM 0 1 := congrArg (· + hM 0 1) h
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 : hM 1 0 = 0 := by
      have h := congrFun (congrFun hH 1) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [H2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, neg_mul, one_mul, zero_add, mul_one, mul_zero, add_zero] at h
      have h2 : (2 : ℂ) * hM 1 0 = 0 := by
        calc (2 : ℂ) * hM 1 0 = hM 1 0 + hM 1 0 := by ring
          _ = -hM 1 0 + hM 1 0 := congrArg (· + hM 1 0) h.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h0011 : hM 0 0 = hM 1 1 := by
      have h := congrFun (congrFun hE 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [E2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add, mul_one, mul_zero, add_zero] at h
      exact h.symm
    have hM_eq : hM = hM 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h0011]
    have hg1 : g₁.1 = hM 0 0 • g₂.1 := by
      calc g₁.1 = (g₂.1 * g₂inv) * g₁.1 := by rw [mat2_inv_right g₂, one_mul]
        _ = g₂.1 * hM := Matrix.mul_assoc _ _ _
        _ = g₂.1 * (hM 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := congrArg (g₂.1 * ·) hM_eq
        _ = hM 0 0 • g₂.1 := by rw [Matrix.mul_smul, mul_one]
    have hc0 : hM 0 0 ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hg1
      have : g₁.1.det = 0 := by rw [hg1]; simp
      exact g₁.2 this
    exact ⟨hM 0 0, hc0, hg1⟩
  · rintro ⟨c, hc, hg1⟩ X
    apply adGL2C_eq_of_mul_eq
    rw [hg1, Matrix.mul_smul, Matrix.smul_mul, adGL2C_mul_eq g₂ X]

private lemma sl2_sq_eq_neg_det (X : sl2 ℂ) :
    X.1 * X.1 = (-X.1.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have htr : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right X.2
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [htr]; ring)

private lemma sl2_triple_gl2c {H' E' F' : sl2 ℂ} (hE0 : E'.1 ≠ 0)
    (hHE : sl2Bracket H' E' = sl2Smul 2 E')
    (hHF : sl2Bracket H' F' = sl2Smul (-2) F')
    (hEF : sl2Bracket E' F' = H') :
    ∃ g : GL2C, adGL2C g H2 = H' ∧ adGL2C g E2 = E' ∧ adGL2C g F2 = F' := by
  have hHEm : H'.1 * E'.1 - E'.1 * H'.1 = (2 : ℂ) • E'.1 := congrArg Subtype.val hHE
  have hHFm : H'.1 * F'.1 - F'.1 * H'.1 = (-2 : ℂ) • F'.1 := congrArg Subtype.val hHF
  have hEFm : E'.1 * F'.1 - F'.1 * E'.1 = H'.1 := congrArg Subtype.val hEF
  have hHsq : H'.1 * H'.1 = (-H'.1.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sl2_sq_eq_neg_det H'
  have hanti : H'.1 * E'.1 + E'.1 * H'.1 = 0 := by
    have hcomm : H'.1 * (H'.1 * E'.1 - E'.1 * H'.1) + (H'.1 * E'.1 - E'.1 * H'.1) * H'.1 = 0 := by
      calc H'.1 * (H'.1 * E'.1 - E'.1 * H'.1) + (H'.1 * E'.1 - E'.1 * H'.1) * H'.1
          = (H'.1 * H'.1) * E'.1 - E'.1 * (H'.1 * H'.1) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = ((-H'.1.det) • 1) * E'.1 - E'.1 * ((-H'.1.det) • 1) := by rw [hHsq]
        _ = 0 := by simp
    rw [hHEm, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hcomm
    exact (smul_eq_zero.mp hcomm).resolve_left (by norm_num)
  have hHE_eq : H'.1 * E'.1 = E'.1 := by
    have h2 : (2 : ℂ) • (H'.1 * E'.1) = (2 : ℂ) • E'.1 := by
      calc (2 : ℂ) • (H'.1 * E'.1)
          = (H'.1 * E'.1 - E'.1 * H'.1) + (H'.1 * E'.1 + E'.1 * H'.1) := by
              ext i j; simp; ring
        _ = (2 : ℂ) • E'.1 + 0 := by rw [hHEm, hanti]
        _ = (2 : ℂ) • E'.1 := add_zero _
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hEH_eq : E'.1 * H'.1 = -E'.1 := by
    have h := hanti
    rw [hHE_eq] at h
    exact eq_neg_of_add_eq_zero_right h
  have hHsq1 : H'.1 * H'.1 = 1 := by
    have h1 : (-H'.1.det) • E'.1 = E'.1 := by
      calc (-H'.1.det) • E'.1 = ((-H'.1.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * E'.1 := by
              rw [Matrix.smul_mul, one_mul]
        _ = (H'.1 * H'.1) * E'.1 := by rw [hHsq]
        _ = H'.1 * (H'.1 * E'.1) := Matrix.mul_assoc _ _ _
        _ = E'.1 := by rw [hHE_eq, hHE_eq]
    have hdet : -H'.1.det = 1 := by
      have hsub : (-H'.1.det - 1) • E'.1 = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hE0)
    rw [hHsq, hdet, one_smul]
  have hex_col : ∃ v₁ : Fin 2 → ℂ, v₁ ≠ 0 ∧ Matrix.mulVec H'.1 v₁ = v₁ ∧ Matrix.mulVec E'.1 v₁ = 0 := by
    have hex : ∃ j : Fin 2, (fun i => E'.1 i j) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hE0
      ext i j
      exact congrFun (hall j) i
    rcases hex with ⟨j, hj⟩
    let v₁ : Fin 2 → ℂ := fun i => E'.1 i j
    refine ⟨v₁, hj, ?_, ?_⟩
    · ext i
      have h := congrFun (congrFun hHE_eq i) j
      simpa [v₁, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
    · have h1 : Matrix.mulVec H'.1 (Matrix.mulVec E'.1 v₁) = Matrix.mulVec E'.1 v₁ := by
        rw [Matrix.mulVec_mulVec, hHE_eq]
      have h2 : Matrix.mulVec H'.1 (Matrix.mulVec E'.1 v₁) = -Matrix.mulVec E'.1 v₁ := by
        have hv : Matrix.mulVec H'.1 v₁ = v₁ := by
          ext i; exact congrFun (congrFun hHE_eq i) j
        calc Matrix.mulVec H'.1 (Matrix.mulVec E'.1 v₁)
            = Matrix.mulVec (H'.1 * E'.1) v₁ := by rw [Matrix.mulVec_mulVec]
          _ = Matrix.mulVec (-E'.1 * H'.1) v₁ := by rw [hHE_eq, Matrix.neg_mul, hEH_eq, neg_neg]
          _ = -Matrix.mulVec E'.1 (Matrix.mulVec H'.1 v₁) := by
                rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
          _ = -Matrix.mulVec E'.1 v₁ := by rw [hv]
      ext i
      have hi : Matrix.mulVec E'.1 v₁ i = -Matrix.mulVec E'.1 v₁ i :=
        (congrFun h1 i).symm.trans (congrFun h2 i)
      have htwo : (2 : ℂ) * Matrix.mulVec E'.1 v₁ i = 0 := by
        calc (2 : ℂ) * Matrix.mulVec E'.1 v₁ i =
              Matrix.mulVec E'.1 v₁ i + Matrix.mulVec E'.1 v₁ i := by ring
          _ = -Matrix.mulVec E'.1 v₁ i + Matrix.mulVec E'.1 v₁ i :=
              congrArg (· + Matrix.mulVec E'.1 v₁ i) hi
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  rcases hex_col with ⟨v₁, hv₁0, hHv₁, hEv₁⟩
  let v₂ : Fin 2 → ℂ := Matrix.mulVec F'.1 v₁
  have hHv₂ : Matrix.mulVec H'.1 v₂ = -v₂ := by
    have hHF' : H'.1 * F'.1 = F'.1 * H'.1 + (-2 : ℂ) • F'.1 := eq_add_of_sub_eq' hHFm
    calc Matrix.mulVec H'.1 v₂ = Matrix.mulVec (H'.1 * F'.1) v₁ := by rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (F'.1 * H'.1 + (-2 : ℂ) • F'.1) v₁ := by rw [hHF']
      _ = Matrix.mulVec F'.1 (Matrix.mulVec H'.1 v₁) + (-2 : ℂ) • Matrix.mulVec F'.1 v₁ := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      _ = v₂ + (-2 : ℂ) • v₂ := by rw [hHv₁]
      _ = -v₂ := by ext i; simp; ring
  have hEv₂ : Matrix.mulVec E'.1 v₂ = v₁ := by
    have hEF' : E'.1 * F'.1 = F'.1 * E'.1 + H'.1 := eq_add_of_sub_eq' hEFm
    calc Matrix.mulVec E'.1 v₂ = Matrix.mulVec (E'.1 * F'.1) v₁ := by rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (F'.1 * E'.1 + H'.1) v₁ := by rw [hEF']
      _ = Matrix.mulVec F'.1 (Matrix.mulVec E'.1 v₁) + Matrix.mulVec H'.1 v₁ := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = v₁ := by rw [hEv₁, Matrix.mulVec_zero, zero_add, hHv₁]
  have hFv₂ : Matrix.mulVec F'.1 v₂ = 0 := by
    have hHF' : H'.1 * F'.1 = F'.1 * H'.1 + (-2 : ℂ) • F'.1 := eq_add_of_sub_eq' hHFm
    have h3 : Matrix.mulVec H'.1 (Matrix.mulVec F'.1 v₂) = (-3 : ℂ) • Matrix.mulVec F'.1 v₂ := by
      calc Matrix.mulVec H'.1 (Matrix.mulVec F'.1 v₂)
          = Matrix.mulVec (H'.1 * F'.1) v₂ := by rw [Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (F'.1 * H'.1 + (-2 : ℂ) • F'.1) v₂ := by rw [hHF']
        _ = Matrix.mulVec F'.1 (Matrix.mulVec H'.1 v₂) + (-2 : ℂ) • Matrix.mulVec F'.1 v₂ := by
              rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec v₂]
        _ = -Matrix.mulVec F'.1 v₂ + (-2 : ℂ) • Matrix.mulVec F'.1 v₂ := by
              rw [hHv₂, Matrix.mulVec_neg]
        _ = (-3 : ℂ) • Matrix.mulVec F'.1 v₂ := by ext i; simp; ring
    have h9 : Matrix.mulVec F'.1 v₂ = (9 : ℂ) • Matrix.mulVec F'.1 v₂ := by
      calc Matrix.mulVec F'.1 v₂ = Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.mulVec F'.1 v₂) :=
              (Matrix.one_mulVec _).symm
        _ = Matrix.mulVec (H'.1 * H'.1) (Matrix.mulVec F'.1 v₂) := by rw [hHsq1]
        _ = Matrix.mulVec H'.1 (Matrix.mulVec H'.1 (Matrix.mulVec F'.1 v₂)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = Matrix.mulVec H'.1 ((-3 : ℂ) • Matrix.mulVec F'.1 v₂) := by rw [h3]
        _ = (-3 : ℂ) • ((-3 : ℂ) • Matrix.mulVec F'.1 v₂) := by rw [Matrix.mulVec_smul, h3]
        _ = (9 : ℂ) • Matrix.mulVec F'.1 v₂ := by ext i; simp; ring
    have h8 : (8 : ℂ) • Matrix.mulVec F'.1 v₂ = 0 := by
      ext i
      have hi := congrFun h9 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc 8 * Matrix.mulVec F'.1 v₂ i = 9 * Matrix.mulVec F'.1 v₂ i - Matrix.mulVec F'.1 v₂ i := by ring
        _ = Matrix.mulVec F'.1 v₂ i - Matrix.mulVec F'.1 v₂ i := by rw [← hi]
        _ = 0 := sub_self _
    exact (smul_eq_zero.mp h8).resolve_left (by norm_num)
  have hv₂0 : v₂ ≠ 0 := by
    intro h; rw [h, Matrix.mulVec_zero] at hEv₂; exact hv₁0 hEv₂.symm
  let gM : Matrix (Fin 2) (Fin 2) ℂ := mat2 (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1)
  have hgdet : gM.det ≠ 0 := by
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp only [gM, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have hlin : (v₂ 1) • v₁ - (v₁ 1) • v₂ = 0 ∧ (v₂ 0) • v₁ - (v₁ 0) • v₂ = 0 := by
      constructor
      · ext i; fin_cases i
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          calc v₂ 1 * v₁ 0 - v₁ 1 * v₂ 0 = v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 := by ring
            _ = 0 := hd
        · simp; ring
      · ext i; fin_cases i
        · simp; ring
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          calc v₂ 0 * v₁ 1 - v₁ 0 * v₂ 1 = -(v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) := by ring
            _ = 0 := by rw [hd, neg_zero]
    have hkill : ∀ c₁ c₂ : ℂ, c₁ • v₁ - c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hrel
      have hHrel : c₁ • v₁ + c₂ • v₂ = 0 := by
        have h := congrArg (Matrix.mulVec H'.1) hrel
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hHv₁, hHv₂,
          smul_neg, sub_neg_eq_add, Matrix.mulVec_zero] at h
        exact h
      have hc1 : c₁ = 0 := by
        have h : (2 * c₁) • v₁ = 0 := by
          calc (2 * c₁) • v₁ = (c₁ • v₁ - c₂ • v₂) + (c₁ • v₁ + c₂ • v₂) := by ext i; simp; ring
            _ = 0 := by rw [hrel, hHrel, add_zero]
        exact (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv₁0)).resolve_left (by norm_num)
      have hc2 : c₂ = 0 := by
        rw [hc1, zero_smul, zero_sub, neg_eq_zero] at hrel
        exact (smul_eq_zero.mp hrel).resolve_right hv₂0
      exact ⟨hc1, hc2⟩
    have h1 := hkill _ _ hlin.1
    have h2 := hkill _ _ hlin.2
    apply hv₁0
    ext i; fin_cases i
    · exact h2.2
    · exact h1.2
  let g : GL2C := ⟨gM, hgdet⟩
  refine ⟨g, adGL2C_eq_of_mul_eq g H2 H' ?_, adGL2C_eq_of_mul_eq g E2 E' ?_,
          adGL2C_eq_of_mul_eq g F2 F' ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · have h := congrFun hHv₁ 0; simp [g, gM, H2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hHv₂ 0; simp [g, gM, H2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hHv₁ 1; simp [g, gM, H2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hHv₂ 1; simp [g, gM, H2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
  · ext i j
    fin_cases i <;> fin_cases j
    · have h := congrFun hEv₁ 0; simp [g, gM, E2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hEv₂ 0; simp [g, gM, E2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hEv₁ 1; simp [g, gM, E2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · have h := congrFun hEv₂ 1; simp [g, gM, E2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [g, gM, F2, mat2, v₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h := congrFun hFv₂ 0; simp [g, gM, F2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h
    · simp [g, gM, F2, mat2, v₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h := congrFun hFv₂ 1; simp [g, gM, F2, mat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢; exact h

private lemma commuting_sl2_triples_disjoint {H₁ E₁ F₁ H₂' E₂' F₂' : sl2 ℂ}
    (hE₁ : E₁.1 ≠ 0)
    (hHE₁ : sl2Bracket H₁ E₁ = sl2Smul 2 E₁)
    (hHF₁ : sl2Bracket H₁ F₁ = sl2Smul (-2) F₁)
    (hEF₁ : sl2Bracket E₁ F₁ = H₁)
    (hEF₂ : sl2Bracket E₂' F₂' = H₂')
    (hcommE : sl2Bracket H₁ E₂' = Z2)
    (hcommF : sl2Bracket H₁ F₂' = Z2) :
    H₂' = Z2 := by
  rcases sl2_triple_gl2c hE₁ hHE₁ hHF₁ hEF₁ with ⟨g, hgH, _, _⟩
  let ginv : Matrix (Fin 2) (Fin 2) ℂ :=
    (g.1.det)⁻¹ • mat2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0)
  have hcomm_H2 : ∀ Y : sl2 ℂ, sl2Bracket H₁ Y = Z2 →
      ∃ c : ℂ, Y.1 = c • H₁.1 := by
    intro Y hY
    let Y0 : Matrix (Fin 2) (Fin 2) ℂ := ginv * Y.1 * g.1
    have hY0tr : Y0 0 0 + Y0 1 1 = 0 := by
      have htr : Y.1 0 0 + Y.1 1 1 = 0 := Y.2
      simp only [Y0, ginv, mat2, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
      calc (g.1.det⁻¹ * g.1 1 1 * Y.1 0 0 + g.1.det⁻¹ * -g.1 0 1 * Y.1 1 0) * g.1 0 0 +
            (g.1.det⁻¹ * g.1 1 1 * Y.1 0 1 + g.1.det⁻¹ * -g.1 0 1 * Y.1 1 1) * g.1 1 0 +
            ((g.1.det⁻¹ * -g.1 1 0 * Y.1 0 0 + g.1.det⁻¹ * g.1 0 0 * Y.1 1 0) * g.1 0 1 +
            (g.1.det⁻¹ * -g.1 1 0 * Y.1 0 1 + g.1.det⁻¹ * g.1 0 0 * Y.1 1 1) * g.1 1 1)
          = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (Y.1 0 0 + Y.1 1 1) := by ring
        _ = 0 := by rw [htr, mul_zero]
    have hH1Y : H₁.1 * Y.1 = Y.1 * H₁.1 := sub_eq_zero.mp (congrArg Subtype.val hY)
    have hH1g : H₁.1 * g.1 = g.1 * H2.1 := by rw [← hgH]; exact adGL2C_mul_eq g H2
    have hginvH1 : ginv * H₁.1 = H2.1 * ginv := by
      calc ginv * H₁.1 = ginv * H₁.1 * (g.1 * ginv) := by rw [mat2_inv_right g, mul_one]
        _ = ginv * (H₁.1 * g.1) * ginv := by simp [Matrix.mul_assoc]
        _ = ginv * (g.1 * H2.1) * ginv := by rw [hH1g]
        _ = (ginv * g.1) * H2.1 * ginv := by simp [Matrix.mul_assoc]
        _ = H2.1 * ginv := by rw [mat2_inv_left g, one_mul]
    have hH2Y0 : H2.1 * Y0 = Y0 * H2.1 := by
      calc H2.1 * Y0 = (H2.1 * ginv) * Y.1 * g.1 := by simp [Y0, Matrix.mul_assoc]
        _ = (ginv * H₁.1) * Y.1 * g.1 := by rw [hginvH1]
        _ = ginv * (H₁.1 * Y.1) * g.1 := by simp [Matrix.mul_assoc]
        _ = ginv * (Y.1 * H₁.1) * g.1 := by rw [hH1Y]
        _ = ginv * Y.1 * (H₁.1 * g.1) := by simp [Matrix.mul_assoc]
        _ = ginv * Y.1 * (g.1 * H2.1) := by rw [hH1g]
        _ = Y0 * H2.1 := by simp [Y0, Matrix.mul_assoc]
    have h01 : Y0 0 1 = 0 := by
      have h := congrFun (congrFun hH2Y0 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [H2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, mul_zero, mul_neg, mul_one, zero_add] at h
      have h2 : (2 : ℂ) * Y0 0 1 = 0 := by
        calc (2 : ℂ) * Y0 0 1 = Y0 0 1 + Y0 0 1 := by ring
          _ = -Y0 0 1 + Y0 0 1 := congrArg (· + Y0 0 1) h
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 : Y0 1 0 = 0 := by
      have h := congrFun (congrFun hH2Y0 1) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [H2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, neg_mul, one_mul, zero_add, mul_one, mul_zero, add_zero] at h
      have h2 : (2 : ℂ) * Y0 1 0 = 0 := by
        calc (2 : ℂ) * Y0 1 0 = Y0 1 0 + Y0 1 0 := by ring
          _ = -Y0 1 0 + Y0 1 0 := congrArg (· + Y0 1 0) h.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hY0_eq : Y0 = Y0 0 0 • H2.1 := by
      have h11 : Y0 1 1 = -Y0 0 0 := eq_neg_of_add_eq_zero_right hY0tr
      ext i j; fin_cases i <;> fin_cases j <;> simp [H2, mat2, h01, h10, h11]
    refine ⟨Y0 0 0, ?_⟩
    calc Y.1 = (g.1 * ginv) * Y.1 * (g.1 * ginv) := by rw [mat2_inv_right g, one_mul, mul_one]
      _ = g.1 * Y0 * ginv := by simp only [Y0, Matrix.mul_assoc]
      _ = g.1 * (Y0 0 0 • H2.1) * ginv := congrArg (fun M => g.1 * M * ginv) hY0_eq
      _ = Y0 0 0 • (g.1 * H2.1 * ginv) := by simp
      _ = Y0 0 0 • (H₁.1 * (g.1 * ginv)) := by rw [← hH1g, Matrix.mul_assoc]
      _ = Y0 0 0 • H₁.1 := by rw [mat2_inv_right g, mul_one]
  rcases hcomm_H2 E₂' hcommE with ⟨cE, hcE⟩
  rcases hcomm_H2 F₂' hcommF with ⟨cF, hcF⟩
  apply Subtype.ext
  rw [← hEF₂]
  change E₂'.1 * F₂'.1 - F₂'.1 * E₂'.1 = 0
  rw [hcE, hcF, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm cE cF, sub_self]

private lemma sl2_eq_zero_of_bracket_H {H' E' F' : sl2 ℂ}
    (hHE : sl2Bracket H' E' = sl2Smul 2 E')
    (hHF : sl2Bracket H' F' = sl2Smul (-2) F')
    (hH0 : H' = Z2) :
    E' = Z2 ∧ F' = Z2 := by
  rw [hH0] at hHE hHF
  have hE : sl2Smul 2 E' = Z2 := by
    rw [← hHE]; apply Subtype.ext; simp [sl2Bracket, Z2]
  have hF : sl2Smul (-2) F' = Z2 := by
    rw [← hHF]; apply Subtype.ext; simp [sl2Bracket, Z2]
  constructor
  · apply Subtype.ext
    have h := congrArg Subtype.val hE
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · apply Subtype.ext
    have h := congrArg Subtype.val hF
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private lemma adGL2C_add (g : GL2C) (X Y : sl2 ℂ) :
    adGL2C g (sl2Add X Y) = sl2Add (adGL2C g X) (adGL2C g Y) := by
  apply adGL2C_eq_of_mul_eq
  show ((adGL2C g X).1 + (adGL2C g Y).1) * g.1 = g.1 * (X.1 + Y.1)
  rw [Matrix.add_mul, Matrix.mul_add, adGL2C_mul_eq g X, adGL2C_mul_eq g Y]

private lemma adGL2C_smul (g : GL2C) (c : ℂ) (X : sl2 ℂ) :
    adGL2C g (sl2Smul c X) = sl2Smul c (adGL2C g X) := by
  apply adGL2C_eq_of_mul_eq
  show (c • (adGL2C g X).1) * g.1 = g.1 * (c • X.1)
  rw [Matrix.smul_mul, Matrix.mul_smul, adGL2C_mul_eq g X]

private lemma part1_aut_dichotomy (φ : (sl2 ℂ × sl2 ℂ) → (sl2 ℂ × sl2 ℂ)) (hφ : IsSl2ProdAut φ) :
    (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₁ X, adGL2C g₂ Y)) ∨
    (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₂ Y, adGL2C g₁ X)) := by
  have hadd : ∀ x y, φ (sl2Add x.1 y.1, sl2Add x.2 y.2) =
      (sl2Add (φ x).1 (φ y).1, sl2Add (φ x).2 (φ y).2) := by
    intro x y
    have h := hφ.2.1 x y
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hadd' : ∀ x₁ x₂ y₁ y₂, φ (sl2Add x₁ y₁, sl2Add x₂ y₂) =
      (sl2Add (φ (x₁, x₂)).1 (φ (y₁, y₂)).1, sl2Add (φ (x₁, x₂)).2 (φ (y₁, y₂)).2) :=
    fun x₁ x₂ y₁ y₂ => hadd (x₁, x₂) (y₁, y₂)
  have hsmul : ∀ c x, φ (sl2Smul c x.1, sl2Smul c x.2) =
      (sl2Smul c (φ x).1, sl2Smul c (φ x).2) := by
    intro c x
    have h := hφ.2.2.1 c x
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hsmul' : ∀ c x₁ x₂, φ (sl2Smul c x₁, sl2Smul c x₂) =
      (sl2Smul c (φ (x₁, x₂)).1, sl2Smul c (φ (x₁, x₂)).2) :=
    fun c x₁ x₂ => hsmul c (x₁, x₂)
  have hbr := hφ.2.2.2
  have hzero : φ (Z2, Z2) = (Z2, Z2) := by
    have h := hsmul 0 (Z2, Z2)
    have hz : sl2Smul 0 Z2 = Z2 := by apply Subtype.ext; simp [sl2Smul, Z2]
    rw [hz] at h
    exact Prod.ext (by rw [congrArg Prod.fst h]; apply Subtype.ext; simp [sl2Smul, Z2])
      (by rw [congrArg Prod.snd h]; apply Subtype.ext; simp [sl2Smul, Z2])
  let H1 := (φ (H2, Z2)).1; let H2_ := (φ (H2, Z2)).2
  let E1 := (φ (E2, Z2)).1; let E2_ := (φ (E2, Z2)).2
  let F1 := (φ (F2, Z2)).1; let F2_ := (φ (F2, Z2)).2
  let H1' := (φ (Z2, H2)).1; let H2' := (φ (Z2, H2)).2
  let E1' := (φ (Z2, E2)).1; let E2' := (φ (Z2, E2)).2
  let F1' := (φ (Z2, F2)).1; let F2' := (φ (Z2, F2)).2
  have hZbr : sl2Bracket Z2 Z2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
  have hZsm : ∀ c, sl2Smul c Z2 = Z2 := fun c => by apply Subtype.ext; simp [sl2Smul, Z2]
  have hHE_L : sl2Bracket H1 E1 = sl2Smul 2 E1 ∧ sl2Bracket H2_ E2_ = sl2Smul 2 E2_ := by
    have h := hbr (H2, Z2) (E2, Z2)
    have h1 : (sl2Bracket H2 E2, sl2Bracket Z2 Z2) = (sl2Smul 2 E2, sl2Smul 2 Z2) :=
      Prod.ext sl2Bracket_HE (by rw [hZbr, hZsm])
    rw [h1, hsmul 2 (E2, Z2)] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hHF_L : sl2Bracket H1 F1 = sl2Smul (-2) F1 ∧ sl2Bracket H2_ F2_ = sl2Smul (-2) F2_ := by
    have h := hbr (H2, Z2) (F2, Z2)
    have h1 : (sl2Bracket H2 F2, sl2Bracket Z2 Z2) = (sl2Smul (-2) F2, sl2Smul (-2) Z2) :=
      Prod.ext sl2Bracket_HF (by rw [hZbr, hZsm])
    rw [h1, hsmul (-2) (F2, Z2)] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hEF_L : sl2Bracket E1 F1 = H1 ∧ sl2Bracket E2_ F2_ = H2_ := by
    have h := hbr (E2, Z2) (F2, Z2)
    rw [sl2Bracket_EF, hZbr] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hHE_R : sl2Bracket H1' E1' = sl2Smul 2 E1' ∧ sl2Bracket H2' E2' = sl2Smul 2 E2' := by
    have h := hbr (Z2, H2) (Z2, E2)
    have h1 : (sl2Bracket Z2 Z2, sl2Bracket H2 E2) = (sl2Smul 2 Z2, sl2Smul 2 E2) :=
      Prod.ext (by rw [hZbr, hZsm]) sl2Bracket_HE
    rw [h1, hsmul 2 (Z2, E2)] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hHF_R : sl2Bracket H1' F1' = sl2Smul (-2) F1' ∧ sl2Bracket H2' F2' = sl2Smul (-2) F2' := by
    have h := hbr (Z2, H2) (Z2, F2)
    have h1 : (sl2Bracket Z2 Z2, sl2Bracket H2 F2) = (sl2Smul (-2) Z2, sl2Smul (-2) F2) :=
      Prod.ext (by rw [hZbr, hZsm]) sl2Bracket_HF
    rw [h1, hsmul (-2) (Z2, F2)] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hEF_R : sl2Bracket E1' F1' = H1' ∧ sl2Bracket E2' F2' = H2' := by
    have h := hbr (Z2, E2) (Z2, F2)
    rw [sl2Bracket_EF, hZbr] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hcomm_HE' : sl2Bracket H1 E1' = Z2 ∧ sl2Bracket H2_ E2' = Z2 := by
    have h := hbr (H2, Z2) (Z2, E2)
    have h1 : sl2Bracket H2 Z2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    have h2 : sl2Bracket Z2 E2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    rw [h1, h2, hzero] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hcomm_HF' : sl2Bracket H1 F1' = Z2 ∧ sl2Bracket H2_ F2' = Z2 := by
    have h := hbr (H2, Z2) (Z2, F2)
    have h1 : sl2Bracket H2 Z2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    have h2 : sl2Bracket Z2 F2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    rw [h1, h2, hzero] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hcomm_H'E : sl2Bracket H1' E1 = Z2 ∧ sl2Bracket H2' E2_ = Z2 := by
    have h := hbr (Z2, H2) (E2, Z2)
    have h1 : sl2Bracket Z2 E2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    have h2 : sl2Bracket H2 Z2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    rw [h1, h2, hzero] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hcomm_H'F : sl2Bracket H1' F1 = Z2 ∧ sl2Bracket H2' F2_ = Z2 := by
    have h := hbr (Z2, H2) (F2, Z2)
    have h1 : sl2Bracket Z2 F2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    have h2 : sl2Bracket H2 Z2 = Z2 := by apply Subtype.ext; simp [sl2Bracket, Z2]
    rw [h1, h2, hzero] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hE_ne : E2 ≠ Z2 := by
    intro h; have := congrFun (congrFun (congrArg Subtype.val h) 0) 1; simp [E2, Z2, mat2] at this
  have hL_ne : E1 ≠ Z2 ∨ E2_ ≠ Z2 := by
    by_contra h; push Not at h
    have hEq : φ (E2, Z2) = φ (Z2, Z2) := by
      rw [hzero]; exact Prod.ext h.1 h.2
    exact hE_ne (congrArg Prod.fst (hφ.1.1 hEq))
  have hR_ne : E1' ≠ Z2 ∨ E2' ≠ Z2 := by
    by_contra h; push Not at h
    have hEq : φ (Z2, E2) = φ (Z2, Z2) := by
      rw [hzero]; exact Prod.ext h.1 h.2
    exact hE_ne (congrArg Prod.snd (hφ.1.1 hEq))
  have hdecomp_xy : ∀ X Y : sl2 ℂ, (X, Y) = (sl2Add X Z2, sl2Add Z2 Y) := fun X Y =>
    Prod.ext (by apply Subtype.ext; simp [sl2Add, Z2]) (by apply Subtype.ext; simp [sl2Add, Z2])
  rcases hL_ne with hE1_ne | hE2_ne
  · -- Inner branch: E1 ≠ 0 ⇒ H1' = 0 ⇒ E1' = F1' = 0 ⇒ E2' ≠ 0 ⇒ H2_ = 0 ⇒ E2_ = F2_ = 0
    have hE1_m : E1.1 ≠ 0 := fun h => hE1_ne (Subtype.ext h)
    have hH1'0 : H1' = Z2 :=
      commuting_sl2_triples_disjoint hE1_m hHE_L.1 hHF_L.1 hEF_L.1 hEF_R.1 hcomm_HE'.1 hcomm_HF'.1
    have hEF1'0 : E1' = Z2 ∧ F1' = Z2 := sl2_eq_zero_of_bracket_H hHE_R.1 hHF_R.1 hH1'0
    have hE2'_ne : E2' ≠ Z2 := hR_ne.resolve_left (not_not.mpr hEF1'0.1)
    have hE2'_m : E2'.1 ≠ 0 := fun h => hE2'_ne (Subtype.ext h)
    have hH2_0 : H2_ = Z2 :=
      commuting_sl2_triples_disjoint hE2'_m hHE_R.2 hHF_R.2 hEF_R.2 hEF_L.2 hcomm_H'E.2 hcomm_H'F.2
    have hEF2_0 : E2_ = Z2 ∧ F2_ = Z2 := sl2_eq_zero_of_bracket_H hHE_L.2 hHF_L.2 hH2_0
    rcases sl2_triple_gl2c hE1_m hHE_L.1 hHF_L.1 hEF_L.1 with ⟨g₁, hg1H, hg1E, hg1F⟩
    rcases sl2_triple_gl2c hE2'_m hHE_R.2 hHF_R.2 hEF_R.2 with ⟨g₂, hg2H, hg2E, hg2F⟩
    left
    refine ⟨g₁, g₂, fun X Y => ?_⟩
    have hX : φ (X, Z2) = (adGL2C g₁ X, Z2) := by
      conv_lhs => rw [sl2_decomp X]
      have h1 : (sl2Add (sl2Smul (X.1 0 0) H2)
            (sl2Add (sl2Smul (X.1 0 1) E2) (sl2Smul (X.1 1 0) F2)), Z2) =
          (sl2Add (sl2Smul (X.1 0 0) H2) (sl2Add (sl2Smul (X.1 0 1) E2) (sl2Smul (X.1 1 0) F2)),
           sl2Add (sl2Smul (X.1 0 0) Z2) (sl2Add (sl2Smul (X.1 0 1) Z2) (sl2Smul (X.1 1 0) Z2))) := by
        refine Prod.ext rfl (by apply Subtype.ext; simp [sl2Add, sl2Smul, Z2])
      rw [h1, hadd', hsmul', hadd', hsmul', hsmul']
      have hH : φ (H2, Z2) = (adGL2C g₁ H2, Z2) := Prod.ext hg1H.symm hH2_0
      have hE : φ (E2, Z2) = (adGL2C g₁ E2, Z2) := Prod.ext hg1E.symm hEF2_0.1
      have hF : φ (F2, Z2) = (adGL2C g₁ F2, Z2) := Prod.ext hg1F.symm hEF2_0.2
      rw [hH, hE, hF]
      apply Prod.ext
      · rw [← adGL2C_smul, ← adGL2C_smul, ← adGL2C_smul, ← adGL2C_add, ← adGL2C_add, ← sl2_decomp X]
      · apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]
    have hY : φ (Z2, Y) = (Z2, adGL2C g₂ Y) := by
      conv_lhs => rw [sl2_decomp Y]
      have h1 : (Z2, sl2Add (sl2Smul (Y.1 0 0) H2)
            (sl2Add (sl2Smul (Y.1 0 1) E2) (sl2Smul (Y.1 1 0) F2))) =
          (sl2Add (sl2Smul (Y.1 0 0) Z2) (sl2Add (sl2Smul (Y.1 0 1) Z2) (sl2Smul (Y.1 1 0) Z2)),
           sl2Add (sl2Smul (Y.1 0 0) H2) (sl2Add (sl2Smul (Y.1 0 1) E2) (sl2Smul (Y.1 1 0) F2))) := by
        refine Prod.ext (by apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]) rfl
      rw [h1, hadd', hsmul', hadd', hsmul', hsmul']
      have hH : φ (Z2, H2) = (Z2, adGL2C g₂ H2) := Prod.ext hH1'0 hg2H.symm
      have hE : φ (Z2, E2) = (Z2, adGL2C g₂ E2) := Prod.ext hEF1'0.1 hg2E.symm
      have hF : φ (Z2, F2) = (Z2, adGL2C g₂ F2) := Prod.ext hEF1'0.2 hg2F.symm
      rw [hH, hE, hF]
      apply Prod.ext
      · apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]
      · rw [← adGL2C_smul, ← adGL2C_smul, ← adGL2C_smul, ← adGL2C_add, ← adGL2C_add, ← sl2_decomp Y]
    rw [hdecomp_xy X Y, hadd (X, Z2) (Z2, Y), hX, hY]
    exact Prod.ext (by apply Subtype.ext; simp [sl2Add, Z2])
      (by apply Subtype.ext; simp [sl2Add, Z2])
  · -- Swap branch: E2_ ≠ 0 ⇒ H2' = 0 ⇒ E2' = F2' = 0 ⇒ E1' ≠ 0 ⇒ H1 = 0 ⇒ E1 = F1 = 0
    have hE2_m : E2_.1 ≠ 0 := fun h => hE2_ne (Subtype.ext h)
    have hH2'0 : H2' = Z2 :=
      commuting_sl2_triples_disjoint hE2_m hHE_L.2 hHF_L.2 hEF_L.2 hEF_R.2 hcomm_HE'.2 hcomm_HF'.2
    have hEF2'0 : E2' = Z2 ∧ F2' = Z2 := sl2_eq_zero_of_bracket_H hHE_R.2 hHF_R.2 hH2'0
    have hE1'_ne : E1' ≠ Z2 := hR_ne.resolve_right (not_not.mpr hEF2'0.1)
    have hE1'_m : E1'.1 ≠ 0 := fun h => hE1'_ne (Subtype.ext h)
    have hH1_0 : H1 = Z2 :=
      commuting_sl2_triples_disjoint hE1'_m hHE_R.1 hHF_R.1 hEF_R.1 hEF_L.1 hcomm_H'E.1 hcomm_H'F.1
    have hEF1_0 : E1 = Z2 ∧ F1 = Z2 := sl2_eq_zero_of_bracket_H hHE_L.1 hHF_L.1 hH1_0
    rcases sl2_triple_gl2c hE2_m hHE_L.2 hHF_L.2 hEF_L.2 with ⟨g₁, hg1H, hg1E, hg1F⟩
    rcases sl2_triple_gl2c hE1'_m hHE_R.1 hHF_R.1 hEF_R.1 with ⟨g₂, hg2H, hg2E, hg2F⟩
    right
    refine ⟨g₁, g₂, fun X Y => ?_⟩
    have hX : φ (X, Z2) = (Z2, adGL2C g₁ X) := by
      conv_lhs => rw [sl2_decomp X]
      have h1 : (sl2Add (sl2Smul (X.1 0 0) H2)
            (sl2Add (sl2Smul (X.1 0 1) E2) (sl2Smul (X.1 1 0) F2)), Z2) =
          (sl2Add (sl2Smul (X.1 0 0) H2) (sl2Add (sl2Smul (X.1 0 1) E2) (sl2Smul (X.1 1 0) F2)),
           sl2Add (sl2Smul (X.1 0 0) Z2) (sl2Add (sl2Smul (X.1 0 1) Z2) (sl2Smul (X.1 1 0) Z2))) := by
        refine Prod.ext rfl (by apply Subtype.ext; simp [sl2Add, sl2Smul, Z2])
      rw [h1, hadd', hsmul', hadd', hsmul', hsmul']
      have hH : φ (H2, Z2) = (Z2, adGL2C g₁ H2) := Prod.ext hH1_0 hg1H.symm
      have hE : φ (E2, Z2) = (Z2, adGL2C g₁ E2) := Prod.ext hEF1_0.1 hg1E.symm
      have hF : φ (F2, Z2) = (Z2, adGL2C g₁ F2) := Prod.ext hEF1_0.2 hg1F.symm
      rw [hH, hE, hF]
      apply Prod.ext
      · apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]
      · rw [← adGL2C_smul, ← adGL2C_smul, ← adGL2C_smul, ← adGL2C_add, ← adGL2C_add, ← sl2_decomp X]
    have hY : φ (Z2, Y) = (adGL2C g₂ Y, Z2) := by
      conv_lhs => rw [sl2_decomp Y]
      have h1 : (Z2, sl2Add (sl2Smul (Y.1 0 0) H2)
            (sl2Add (sl2Smul (Y.1 0 1) E2) (sl2Smul (Y.1 1 0) F2))) =
          (sl2Add (sl2Smul (Y.1 0 0) Z2) (sl2Add (sl2Smul (Y.1 0 1) Z2) (sl2Smul (Y.1 1 0) Z2)),
           sl2Add (sl2Smul (Y.1 0 0) H2) (sl2Add (sl2Smul (Y.1 0 1) E2) (sl2Smul (Y.1 1 0) F2))) := by
        refine Prod.ext (by apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]) rfl
      rw [h1, hadd', hsmul', hadd', hsmul', hsmul']
      have hH : φ (Z2, H2) = (adGL2C g₂ H2, Z2) := Prod.ext hg2H.symm hH2'0
      have hE : φ (Z2, E2) = (adGL2C g₂ E2, Z2) := Prod.ext hg2E.symm hEF2'0.1
      have hF : φ (Z2, F2) = (adGL2C g₂ F2, Z2) := Prod.ext hg2F.symm hEF2'0.2
      rw [hH, hE, hF]
      apply Prod.ext
      · rw [← adGL2C_smul, ← adGL2C_smul, ← adGL2C_smul, ← adGL2C_add, ← adGL2C_add, ← sl2_decomp Y]
      · apply Subtype.ext; simp [sl2Add, sl2Smul, Z2]
    rw [hdecomp_xy X Y, hadd (X, Z2) (Z2, Y), hX, hY]
    exact Prod.ext (by apply Subtype.ext; simp [sl2Add, Z2])
      (by apply Subtype.ext; simp [sl2Add, Z2])

/-! ### Section 3: Part (2) — Type I Forms `SL₁(B₁) × SL₁(B₂)` -/

private lemma part2 :
    (∀ a₁ b₁ a₂ b₂ : ℚ, a₁ ≠ 0 → b₁ ≠ 0 → a₂ ≠ 0 → b₂ ≠ 0 →
      ∃ Φ : (SL1Quat ℂ a₁ b₁ × SL1Quat ℂ a₂ b₂) → (SL2 ℂ × SL2 ℂ),
        Function.Bijective Φ ∧
        ∀ p q, (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (Φ p).1.1 * (Φ q).1.1 ∧
               (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (Φ p).2.1 * (Φ q).2.1) ∧
    (∃ Ψ : SL1Quat ℚ 1 1 → SL2 ℚ, Function.Bijective Ψ ∧
      ∀ p q : SL1Quat ℚ 1 1, (Ψ (sl1Mul p q)).1 = (Ψ p).1 * (Ψ q).1) ∧
    (∀ u : PureQuat ℚ (-1) (-1),
      (∀ v, pqBracket u (pqBracket u (pqBracket u v)) = pqZero) → u = pqZero) ∧
    (∃ X : sl2 ℚ, X.1 ≠ 0 ∧
      ∀ Y, sl2Bracket X (sl2Bracket X (sl2Bracket X Y)) = ⟨0, by simp⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
    rcases sl1Quat_split_complex (a₁ : ℂ) (b₁ : ℂ) (Rat.cast_ne_zero.mpr ha₁)
        (Rat.cast_ne_zero.mpr hb₁) with ⟨Φ₁, hbij₁, hmul₁⟩
    rcases sl1Quat_split_complex (a₂ : ℂ) (b₂ : ℂ) (Rat.cast_ne_zero.mpr ha₂)
        (Rat.cast_ne_zero.mpr hb₂) with ⟨Φ₂, hbij₂, hmul₂⟩
    refine ⟨fun p => (Φ₁ p.1, Φ₂ p.2), ⟨?_, ?_⟩, fun p q => ⟨hmul₁ p.1 q.1, hmul₂ p.2 q.2⟩⟩
    · intro p q hpq
      exact Prod.ext (hbij₁.1 (congrArg Prod.fst hpq)) (hbij₂.1 (congrArg Prod.snd hpq))
    · intro y
      rcases hbij₁.2 y.1 with ⟨x₁, hx₁⟩
      rcases hbij₂.2 y.2 with ⟨x₂, hx₂⟩
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
  · exact sl1Quat_split_ring (1 : ℚ) 1 1 1 (by norm_num) (by norm_num) one_ne_zero one_ne_zero
  · intro u hu
    rcases u with ⟨⟨w, x, y, z⟩, hw⟩
    dsimp only at hw
    subst hw
    have hi : pqBracket ⟨⟨0, x, y, z⟩, rfl⟩
        (pqBracket ⟨⟨0, x, y, z⟩, rfl⟩
          (pqBracket ⟨⟨0, x, y, z⟩, rfl⟩ ⟨⟨0, 1, 0, 0⟩, rfl⟩)) = pqZero :=
      hu ⟨⟨0, 1, 0, 0⟩, rfl⟩
    have hj : pqBracket ⟨⟨0, x, y, z⟩, rfl⟩
        (pqBracket ⟨⟨0, x, y, z⟩, rfl⟩
          (pqBracket ⟨⟨0, x, y, z⟩, rfl⟩ ⟨⟨0, 0, 1, 0⟩, rfl⟩)) = pqZero :=
      hu ⟨⟨0, 0, 1, 0⟩, rfl⟩
    have hiy : -8 * (x ^ 2 + y ^ 2 + z ^ 2) * z = 0 := by
      have h := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.y) hi
      simp only [pqBracket, qSub, qMul, pqZero] at h
      calc -8 * (x ^ 2 + y ^ 2 + z ^ 2) * z = _ := by ring
        _ = 0 := h
    have hiz : 8 * (x ^ 2 + y ^ 2 + z ^ 2) * y = 0 := by
      have h := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.z) hi
      simp only [pqBracket, qSub, qMul, pqZero] at h
      calc 8 * (x ^ 2 + y ^ 2 + z ^ 2) * y = _ := by ring
        _ = 0 := h
    have hjz : -8 * (x ^ 2 + y ^ 2 + z ^ 2) * x = 0 := by
      have h := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.z) hj
      simp only [pqBracket, qSub, qMul, pqZero] at h
      calc -8 * (x ^ 2 + y ^ 2 + z ^ 2) * x = _ := by ring
        _ = 0 := h
    have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
      by_contra hne
      have hx : x = 0 := (mul_eq_zero.mp hjz).resolve_left (mul_ne_zero (by norm_num) hne)
      have hy : y = 0 := (mul_eq_zero.mp hiz).resolve_left (mul_ne_zero (by norm_num) hne)
      have hz : z = 0 := (mul_eq_zero.mp hiy).resolve_left (mul_ne_zero (by norm_num) hne)
      apply hne; rw [hx, hy, hz]; ring
    have hx0 : x = 0 := by
      have hle : x ^ 2 ≤ 0 := by
        have h1 : x ^ 2 ≤ x ^ 2 + (y ^ 2 + z ^ 2) :=
          le_add_of_nonneg_right (add_nonneg (sq_nonneg y) (sq_nonneg z))
        rw [← add_assoc, hsum] at h1
        exact h1
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg x))
    have hy0 : y = 0 := by
      have hle : y ^ 2 ≤ 0 := by
        have h1 : y ^ 2 ≤ y ^ 2 + z ^ 2 := le_add_of_nonneg_right (sq_nonneg z)
        rw [hx0] at hsum
        have h2 : y ^ 2 + z ^ 2 = 0 := by simpa using hsum
        rw [h2] at h1
        exact h1
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg y))
    have hz0 : z = 0 := by
      rw [hx0, hy0] at hsum
      have h2 : z ^ 2 = 0 := by simpa using hsum
      exact sq_eq_zero_iff.mp h2
    subst hx0; subst hy0; subst hz0; rfl
  · refine ⟨⟨mat2 0 1 0 0, by simp [mat2]⟩, ?_, ?_⟩
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [mat2] at this
    · intro Y
      let E0 : sl2 ℚ := ⟨mat2 0 1 0 0, by simp [mat2]⟩
      have htr : Y.1 1 1 = -Y.1 0 0 := eq_neg_of_add_eq_zero_right Y.2
      have h1 : sl2Bracket E0 Y = ⟨mat2 (Y.1 1 0) (-2 * Y.1 0 0) 0 (-Y.1 1 0), by simp [mat2]⟩ := by
        apply Subtype.ext; ext i j
        change (E0.1 * Y.1 - Y.1 * E0.1) i j = mat2 (Y.1 1 0) (-2 * Y.1 0 0) 0 (-Y.1 1 0) i j
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          (simp [E0, mat2, htr]; try ring)
      have h2 : sl2Bracket E0 (sl2Bracket E0 Y) = ⟨mat2 0 (-2 * Y.1 1 0) 0 0, by simp [mat2]⟩ := by
        rw [h1]
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [sl2Bracket, E0, mat2]; try ring)
      change sl2Bracket E0 (sl2Bracket E0 (sl2Bracket E0 Y)) = ⟨0, by simp⟩
      rw [h2]
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2Bracket, E0, mat2]

/-! ### Section 4: Parts (3) & (4) — Type II Forms `Res_{E/ℚ}(SL₁(B))`, Simplicity & Centroid -/

private lemma quadQ_ext {d : ℚ} {u v : QuadQ d} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp only at h1 h2; subst h1; subst h2; rfl

private lemma quadQ_inv_exists {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d) {u : QuadQ d} (hu : u ≠ 0) :
    ∃ v : QuadQ d, u * v = 1 := by
  have hnorm : u.re ^ 2 - d * u.im ^ 2 ≠ 0 := by
    intro h0
    by_cases him : u.im = 0
    · rw [him] at h0
      have hre : u.re = 0 := sq_eq_zero_iff.mp (by simpa using h0)
      exact hu (quadQ_ext hre him)
    · apply hd
      refine ⟨u.re / u.im, ?_⟩
      have h1 : u.re ^ 2 = d * u.im ^ 2 := sub_eq_zero.mp h0
      rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
      exact h1
  let n := u.re ^ 2 - d * u.im ^ 2
  have hn : n ≠ 0 := hnorm
  refine ⟨⟨u.re / n, -u.im / n⟩, ?_⟩
  apply quadQ_ext
  · change u.re * (u.re / n) + d * u.im * (-u.im / n) = 1
    field_simp [hn]
    simp only [n]; ring
  · change u.re * (-u.im / n) + u.im * (u.re / n) = 0
    field_simp [hn]
    ring

private lemma quadQ_embed_ne_zero {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {s : ℂ} (hs : s ^ 2 = (d : ℂ)) {u : QuadQ d} (hu : u ≠ 0) :
    (u.re : ℂ) + (u.im : ℂ) * s ≠ 0 ∧ (u.re : ℂ) - (u.im : ℂ) * s ≠ 0 := by
  have hprod : ((u.re : ℂ) + (u.im : ℂ) * s) * ((u.re : ℂ) - (u.im : ℂ) * s) =
      ((u.re ^ 2 - d * u.im ^ 2 : ℚ) : ℂ) := by
    push_cast
    calc ((u.re : ℂ) + (u.im : ℂ) * s) * ((u.re : ℂ) - (u.im : ℂ) * s)
        = (u.re : ℂ) ^ 2 - s ^ 2 * (u.im : ℂ) ^ 2 := by ring
      _ = (u.re : ℂ) ^ 2 - (d : ℂ) * (u.im : ℂ) ^ 2 := by rw [hs]
  have hnorm : u.re ^ 2 - d * u.im ^ 2 ≠ 0 := by
    intro h0
    by_cases him : u.im = 0
    · rw [him] at h0
      exact hu (quadQ_ext (sq_eq_zero_iff.mp (by simpa using h0)) him)
    · apply hd
      refine ⟨u.re / u.im, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
      exact sub_eq_zero.mp h0
  have hp0 : ((u.re : ℂ) + (u.im : ℂ) * s) * ((u.re : ℂ) - (u.im : ℂ) * s) ≠ 0 := by
    rw [hprod]
    exact Rat.cast_ne_zero.mpr hnorm
  exact ⟨left_ne_zero_of_mul hp0, right_ne_zero_of_mul hp0⟩

private lemma quadQ_two_inv (d : ℚ) : (⟨(2 : ℚ)⁻¹, 0⟩ : QuadQ d) * (2 : QuadQ d) = 1 := by
  have h2 : (2 : QuadQ d) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, mul_add, mul_one]
  apply quadQ_ext
  · change (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1; norm_num
  · change (0 : ℚ) + 0 = 0; norm_num

private lemma quadQ_four_inv (d : ℚ) : (⟨(4 : ℚ)⁻¹, 0⟩ : QuadQ d) * (4 : QuadQ d) = 1 := by
  have h4 : (4 : QuadQ d) = (1 + 1) + (1 + 1) := by ring
  rw [h4, mul_add, mul_add, mul_one]
  apply quadQ_ext
  · change ((4 : ℚ)⁻¹ + (4 : ℚ)⁻¹) + ((4 : ℚ)⁻¹ + (4 : ℚ)⁻¹) = 1; norm_num
  · change ((0 : ℚ) + 0) + (0 + 0) = 0; norm_num

private lemma resQLie_simple {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {a b : QuadQ d} (ha : a ≠ 0) (hb : b ≠ 0)
    (I : Set (PureQuat (QuadQ d) a b)) (hI : IsResQLieIdeal I) :
    (∀ u ∈ I, u = pqZero) ∨ (∀ u, u ∈ I) := by
  by_cases hall : ∀ u ∈ I, u = pqZero
  · exact Or.inl hall
  · right
    push Not at hall
    rcases hall with ⟨u, huI, hu0⟩
    rcases quadQ_inv_exists hd ha with ⟨ainv, hainv⟩
    rcases quadQ_inv_exists hd hb with ⟨binv, hbinv⟩
    let q2i : QuadQ d := ⟨(2 : ℚ)⁻¹, 0⟩
    let q4i : QuadQ d := ⟨(4 : ℚ)⁻¹, 0⟩
    have hq2 : q2i * 2 = 1 := quadQ_two_inv d
    have hq4 : q4i * 4 = 1 := quadQ_four_inv d
    have hfrom_i : (∀ t : QuadQ d, (⟨⟨0, t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d) a b) ∈ I) →
        ∀ v : PureQuat (QuadQ d) a b, v ∈ I := by
      intro hi v
      have hk : ∀ t : QuadQ d, (⟨⟨0, 0, 0, t⟩, rfl⟩ : PureQuat (QuadQ d) a b) ∈ I := by
        intro t
        have h := hI.2.2.2 _ (hi (q2i * t)) ⟨⟨0, 0, 1, 0⟩, rfl⟩
        have heq : pqBracket (⟨⟨0, q2i * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d) a b)
            ⟨⟨0, 0, 1, 0⟩, rfl⟩ = ⟨⟨0, 0, 0, t⟩, rfl⟩ := by
          apply Subtype.ext; simp only [pqBracket, qSub, qMul]
          congr 1
          · ring
          · ring
          · ring
          · calc _ = (q2i * 2) * t := by ring
              _ = t := by rw [hq2, one_mul]
        rwa [heq] at h
      have hj : ∀ t : QuadQ d, (⟨⟨0, 0, t, 0⟩, rfl⟩ : PureQuat (QuadQ d) a b) ∈ I := by
        intro t
        have h := hI.2.2.2 _ (hi (q2i * ainv * t)) ⟨⟨0, 0, 0, 1⟩, rfl⟩
        have heq : pqBracket (⟨⟨0, q2i * ainv * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d) a b)
            ⟨⟨0, 0, 0, 1⟩, rfl⟩ = ⟨⟨0, 0, t, 0⟩, rfl⟩ := by
          apply Subtype.ext; simp only [pqBracket, qSub, qMul]
          congr 1
          · ring
          · ring
          · calc _ = (q2i * 2) * (a * ainv) * t := by ring
              _ = t := by rw [hq2, hainv]; ring
          · ring
        rwa [heq] at h
      have h1 := hI.2.1 _ (hi v.1.x) _ (hI.2.1 _ (hj v.1.y) _ (hk v.1.z))
      have hv : pqAdd (⟨⟨0, v.1.x, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d) a b)
          (pqAdd ⟨⟨0, 0, v.1.y, 0⟩, rfl⟩ ⟨⟨0, 0, 0, v.1.z⟩, rfl⟩) = v := by
        apply Subtype.ext
        have hvw := v.2
        change Quat.mk (0 + (0 + 0)) (v.1.x + (0 + 0)) (0 + (v.1.y + 0)) (0 + (0 + v.1.z)) =
          Quat.mk v.1.w v.1.x v.1.y v.1.z
        rw [hvw]
        congr 1 <;> ring
      rwa [hv] at h1
    apply hfrom_i
    have hxyz : u.1.x ≠ 0 ∨ u.1.y ≠ 0 ∨ u.1.z ≠ 0 := by
      by_contra h
      push Not at h
      apply hu0
      apply Subtype.ext
      rcases h with ⟨hx, hy, hz⟩
      change Quat.mk u.1.w u.1.x u.1.y u.1.z = Quat.mk 0 0 0 0
      rw [u.2, hx, hy, hz]
    rcases hxyz with hx | hy | hz
    · rcases quadQ_inv_exists hd hx with ⟨xinv, hxinv⟩
      intro t
      let s := q4i * q2i * ainv * binv * xinv * t
      have h1 := hI.2.2.2 _ huI ⟨⟨0, 0, s, 0⟩, rfl⟩
      have h2 := hI.2.2.2 _ h1 ⟨⟨0, 1, 0, 0⟩, rfl⟩
      have h3 := hI.2.2.2 _ h2 ⟨⟨0, 0, 0, 1⟩, rfl⟩
      have heq : pqBracket (pqBracket (pqBracket u ⟨⟨0, 0, s, 0⟩, rfl⟩) ⟨⟨0, 1, 0, 0⟩, rfl⟩)
          ⟨⟨0, 0, 0, 1⟩, rfl⟩ = ⟨⟨0, t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext; simp only [pqBracket, qSub, qMul, u.2]
        congr 1
        · ring
        · calc _ = (q4i * 4) * (q2i * 2) * (a * ainv) * (b * binv) * (u.1.x * xinv) * t := by
                simp only [s]; ring
            _ = t := by rw [hq4, hq2, hainv, hbinv, hxinv]; ring
        · ring
        · ring
      rwa [heq] at h3
    · rcases quadQ_inv_exists hd hy with ⟨yinv, hyinv⟩
      intro t
      let s := -(q4i * q2i * binv * binv * yinv * t)
      have h1 := hI.2.2.2 _ huI ⟨⟨0, 0, 0, s⟩, rfl⟩
      have h2 := hI.2.2.2 _ h1 ⟨⟨0, 0, 1, 0⟩, rfl⟩
      have h3 := hI.2.2.2 _ h2 ⟨⟨0, 0, 1, 0⟩, rfl⟩
      have heq : pqBracket (pqBracket (pqBracket u ⟨⟨0, 0, 0, s⟩, rfl⟩) ⟨⟨0, 0, 1, 0⟩, rfl⟩)
          ⟨⟨0, 0, 1, 0⟩, rfl⟩ = ⟨⟨0, t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext; simp only [pqBracket, qSub, qMul, u.2]
        congr 1
        · ring
        · calc _ = (q4i * 4) * (q2i * 2) * (b * binv) * (b * binv) * (u.1.y * yinv) * t := by
                simp only [s]; ring
            _ = t := by rw [hq4, hq2, hbinv, hyinv]; ring
        · ring
        · ring
      rwa [heq] at h3
    · rcases quadQ_inv_exists hd hz with ⟨zinv, hzinv⟩
      intro t
      let s := q4i * ainv * binv * zinv * t
      have h1 := hI.2.2.2 _ huI ⟨⟨0, s, 0, 0⟩, rfl⟩
      have h2 := hI.2.2.2 _ h1 ⟨⟨0, 0, 0, 1⟩, rfl⟩
      have heq : pqBracket (pqBracket u ⟨⟨0, s, 0, 0⟩, rfl⟩) ⟨⟨0, 0, 0, 1⟩, rfl⟩ =
          ⟨⟨0, t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext; simp only [pqBracket, qSub, qMul, u.2]
        congr 1
        · ring
        · calc _ = (q4i * 4) * (a * ainv) * (b * binv) * (u.1.z * zinv) * t := by
                simp only [s]; ring
            _ = t := by rw [hq4, hainv, hbinv, hzinv]; ring
        · ring
        · ring
      rwa [heq] at h2

private lemma part3 :
    ∀ d : ℚ, (¬ ∃ r : ℚ, r ^ 2 = d) →
      ∀ a b : QuadQ d, a ≠ 0 → b ≠ 0 →
      (∃ s : ℂ, s ^ 2 = (d : ℂ) ∧
        let ePlus : QuadQ d → ℂ := fun z => (z.re : ℂ) + (z.im : ℂ) * s
        let eMinus : QuadQ d → ℂ := fun z => (z.re : ℂ) - (z.im : ℂ) * s
        ∃ Φ : (SL1Quat ℂ (ePlus a) (ePlus b) × SL1Quat ℂ (eMinus a) (eMinus b)) →
          (SL2 ℂ × SL2 ℂ),
          Function.Bijective Φ ∧
          ∀ p q, (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (Φ p).1.1 * (Φ q).1.1 ∧
                 (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (Φ p).2.1 * (Φ q).2.1) ∧
      (∀ I : Set (PureQuat (QuadQ d) a b), IsResQLieIdeal I →
        (∀ u ∈ I, u = pqZero) ∨ (∀ u, u ∈ I)) ∧
      (∀ a₁ b₁ a₂ b₂ : ℚ, ¬ ∃ φ, IsTypeIItoTypeIIso (d := d) (a := a) (b := b)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) φ) := by
  intro d hd a b ha hb
  refine ⟨?_, fun I hI => resQLie_simple hd ha hb I hI, ?_⟩
  · rcases exists_sq_eq_complex (d : ℂ) with ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    have ha_em := quadQ_embed_ne_zero hd hs ha
    have hb_em := quadQ_embed_ne_zero hd hs hb
    rcases sl1Quat_split_complex _ _ ha_em.1 hb_em.1 with ⟨Φ₁, hbij₁, hmul₁⟩
    rcases sl1Quat_split_complex _ _ ha_em.2 hb_em.2 with ⟨Φ₂, hbij₂, hmul₂⟩
    refine ⟨fun p => (Φ₁ p.1, Φ₂ p.2), ⟨?_, ?_⟩, fun p q => ⟨hmul₁ p.1 q.1, hmul₂ p.2 q.2⟩⟩
    · intro p q hpq
      exact Prod.ext (hbij₁.1 (congrArg Prod.fst hpq)) (hbij₂.1 (congrArg Prod.snd hpq))
    · intro y
      rcases hbij₁.2 y.1 with ⟨x₁, hx₁⟩
      rcases hbij₂.2 y.2 with ⟨x₂, hx₂⟩
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
  · intro a₁ b₁ a₂ b₂
    rintro ⟨φ, hbij, hadd, hsmul, hbr⟩
    let I : Set (PureQuat (QuadQ d) a b) := { u | (φ u).2 = pqZero }
    have hφ0 : φ pqZero = (pqZero, pqZero) := by
      have h := hsmul 0 pqZero
      have hz1 : pqQuadSmul 0 (pqZero : PureQuat (QuadQ d) a b) = pqZero := by
        apply Subtype.ext; simp [pqQuadSmul, pqZero]
      have hz2 : pqQSmul 0 (φ pqZero).1 = pqZero := by
        apply Subtype.ext; simp [pqQSmul, pqZero]
      have hz3 : pqQSmul 0 (φ pqZero).2 = pqZero := by
        apply Subtype.ext; simp [pqQSmul, pqZero]
      rw [hz1, hz2, hz3] at h
      exact h
    have hI : IsResQLieIdeal I := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact congrArg Prod.snd hφ0
      · intro u hu v hv
        show (φ (pqAdd u v)).2 = pqZero
        rw [hadd, hu, hv]
        apply Subtype.ext; simp [pqAdd, qAdd, pqZero]
      · intro c u hu
        show (φ (pqQuadSmul c u)).2 = pqZero
        rw [hsmul, hu]
        apply Subtype.ext; simp [pqQSmul, pqZero]
      · intro u hu v
        show (φ (pqBracket u v)).2 = pqZero
        rw [hbr, hu]
        apply Subtype.ext; simp [pqBracket, qSub, qMul, pqZero]
    rcases resQLie_simple hd ha hb I hI with htriv | hall
    · rcases hbij.2 (⟨⟨0, 1, 0, 0⟩, rfl⟩, pqZero) with ⟨u, hu⟩
      have huI : u ∈ I := congrArg Prod.snd hu
      have hu0 : u = pqZero := htriv u huI
      rw [hu0, hφ0] at hu
      have h1 := congrArg (fun p : PureQuat ℚ a₁ b₁ × PureQuat ℚ a₂ b₂ => p.1.1.x) hu
      simp [pqZero] at h1
    · rcases hbij.2 (pqZero, ⟨⟨0, 1, 0, 0⟩, rfl⟩) with ⟨u, hu⟩
      have huI : (φ u).2 = pqZero := hall u
      rw [hu] at huI
      have h1 := congrArg (fun p : PureQuat ℚ a₂ b₂ => p.1.x) huI
      simp [pqZero] at h1

private lemma part4 :
    ∀ d₁ d₂ : ℚ, (¬ ∃ r : ℚ, r ^ 2 = d₁) → (¬ ∃ r : ℚ, r ^ 2 = d₂) →
      ((∃ φ, IsResQLieIso (d₁ := d₁) (d₂ := d₂) (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 1) φ) ↔
        ∃ c : ℚ, c ≠ 0 ∧ d₂ = c ^ 2 * d₁) := by
  intro d₁ d₂ hd₁ hd₂
  constructor
  · rintro ⟨φ, hbij, hadd, hsmul, hbr⟩
    let δ : QuadQ d₁ := ⟨0, 1⟩
    let δSmul : PureQuat (QuadQ d₁) 1 1 → PureQuat (QuadQ d₁) 1 1 :=
      fun u => ⟨⟨0, δ * u.1.x, δ * u.1.y, δ * u.1.z⟩, rfl⟩
    have hδbr : ∀ u v : PureQuat (QuadQ d₁) 1 1,
        δSmul (pqBracket u v) = pqBracket (δSmul u) v := by
      intro u v
      apply Subtype.ext; simp only [δSmul, pqBracket, qSub, qMul, u.2, v.2]
      congr 1 <;> ring
    have hδsq : ∀ u : PureQuat (QuadQ d₁) 1 1, δSmul (δSmul u) = pqQuadSmul d₁ u := by
      intro u
      apply Subtype.ext
      have hsq : δ * δ = ⟨d₁, 0⟩ := by
        apply quadQ_ext
        · change 0 * 0 + d₁ * 1 * 1 = d₁; ring
        · change 0 * 1 + 1 * 0 = 0; ring
      simp only [δSmul, pqQuadSmul, ← mul_assoc, hsq]
    let φinv := Function.surjInv hbij.2
    have hright : ∀ y, φ (φinv y) = y := fun y => Function.surjInv_eq hbij.2 y
    have hleft : ∀ x, φinv (φ x) = x := fun x => hbij.1 (hright (φ x))
    let T : PureQuat (QuadQ d₂) 1 1 → PureQuat (QuadQ d₂) 1 1 :=
      fun y => φ (δSmul (φinv y))
    have hTbr : ∀ y₁ y₂, T (pqBracket y₁ y₂) = pqBracket (T y₁) y₂ := by
      intro y₁ y₂
      have h1 : φinv (pqBracket y₁ y₂) = pqBracket (φinv y₁) (φinv y₂) := by
        apply hbij.1
        rw [hright, hbr, hright, hright]
      simp only [T, h1, hδbr, hbr, hright]
    have hTsq : ∀ y, T (T y) = pqQuadSmul d₁ y := by
      intro y
      simp only [T, hleft, hδsq, hsmul, hright]
    let ei : PureQuat (QuadQ d₂) 1 1 := ⟨⟨0, 1, 0, 0⟩, rfl⟩
    let ej : PureQuat (QuadQ d₂) 1 1 := ⟨⟨0, 0, 1, 0⟩, rfl⟩
    let ek : PureQuat (QuadQ d₂) 1 1 := ⟨⟨0, 0, 0, 1⟩, rfl⟩
    have hq2 : (⟨(2 : ℚ)⁻¹, 0⟩ : QuadQ d₂) * 2 = 1 := quadQ_two_inv d₂
    have hmul2 : ∀ r : QuadQ d₂, 2 * r = 0 → r = 0 := by
      intro r hr
      calc r = 1 * r := (one_mul r).symm
        _ = (⟨(2 : ℚ)⁻¹, 0⟩ * 2) * r := by rw [hq2]
        _ = ⟨(2 : ℚ)⁻¹, 0⟩ * (2 * r) := mul_assoc _ _ _
        _ = 0 := by rw [hr, mul_zero]
    have hT0 : T pqZero = pqZero := by
      have h := hTbr pqZero pqZero
      have hz : pqBracket (pqZero : PureQuat (QuadQ d₂) 1 1) pqZero = pqZero := by
        apply Subtype.ext; simp [pqBracket, qSub, qMul, pqZero]
      have hz2 : pqBracket (T pqZero) pqZero = pqZero := by
        apply Subtype.ext; simp [pqBracket, qSub, qMul, pqZero]
      rw [hz, hz2] at h
      exact h
    have hTi_comm : pqBracket (T ei) ei = pqZero := by
      rw [← hTbr ei ei]
      have hz : pqBracket ei ei = pqZero := by
        apply Subtype.ext; simp [pqBracket, qSub, qMul, ei, pqZero]
      rw [hz, hT0]
    have hTi_y : (T ei).1.y = 0 := by
      have h := congrArg (fun p : PureQuat (QuadQ d₂) 1 1 => p.1.z) hTi_comm
      simp only [pqBracket, qSub, qMul, pqZero] at h
      apply hmul2
      calc 2 * (T ei).1.y = -((T ei).1.w * ei.1.z + (T ei).1.z * ei.1.w + (T ei).1.x * ei.1.y - (T ei).1.y * ei.1.x -
            (ei.1.w * (T ei).1.z + ei.1.z * (T ei).1.w + ei.1.x * (T ei).1.y - ei.1.y * (T ei).1.x)) := by
              simp only [ei, (T ei).2]; ring
        _ = 0 := by rw [h, neg_zero]
    have hTi_z : (T ei).1.z = 0 := by
      have h := congrArg (fun p : PureQuat (QuadQ d₂) 1 1 => p.1.y) hTi_comm
      simp only [pqBracket, qSub, qMul, pqZero] at h
      apply hmul2
      calc 2 * (T ei).1.z = -((T ei).1.w * ei.1.y + (T ei).1.y * ei.1.w + 1 * (T ei).1.x * ei.1.z - 1 * (T ei).1.z * ei.1.x -
            (ei.1.w * (T ei).1.y + ei.1.y * (T ei).1.w + 1 * ei.1.x * (T ei).1.z - 1 * ei.1.z * (T ei).1.x)) := by
              simp only [ei, (T ei).2]; ring
        _ = 0 := by rw [h, neg_zero]
    let lam : QuadQ d₂ := (T ei).1.x
    have hT_ei : T ei = ⟨⟨0, lam, 0, 0⟩, rfl⟩ := by
      apply Subtype.ext
      have hw := (T ei).2
      change Quat.mk (T ei).1.w (T ei).1.x (T ei).1.y (T ei).1.z = Quat.mk 0 lam 0 0
      rw [hw, hTi_y, hTi_z]
    have hTe_scale : ∀ t : QuadQ d₂, T ⟨⟨0, t, 0, 0⟩, rfl⟩ = ⟨⟨0, lam * t, 0, 0⟩, rfl⟩ := by
      intro t
      have hbr_ej : pqBracket ei ⟨⟨0, 0, t, 0⟩, rfl⟩ = ⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ := by
        apply Subtype.ext; simp only [pqBracket, qSub, qMul, ei]; congr 1 <;> ring
      have hTek : T ⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ = ⟨⟨0, 0, 0, 2 * (lam * t)⟩, rfl⟩ := by
        have hA : T (⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
            T (pqBracket ei ⟨⟨0, 0, t, 0⟩, rfl⟩) := congrArg T hbr_ej.symm
        have hB : T (pqBracket ei (⟨⟨0, 0, t, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1)) =
            pqBracket (T ei) ⟨⟨0, 0, t, 0⟩, rfl⟩ := hTbr _ _
        have hC : pqBracket (T ei) (⟨⟨0, 0, t, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
            pqBracket ⟨⟨0, lam, 0, 0⟩, rfl⟩ ⟨⟨0, 0, t, 0⟩, rfl⟩ := congrArg (pqBracket · _) hT_ei
        have hD : pqBracket (⟨⟨0, lam, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1)
            ⟨⟨0, 0, t, 0⟩, rfl⟩ = ⟨⟨0, 0, 0, 2 * (lam * t)⟩, rfl⟩ := by
          apply Subtype.ext; simp only [pqBracket, qSub, qMul]; congr 1 <;> ring
        exact hA.trans (hB.trans (hC.trans hD))
      have hbr_ek : pqBracket (⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) ej =
          ⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext; simp only [pqBracket, qSub, qMul, ej]; congr 1 <;> ring
      have hT4 : T ⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ = ⟨⟨0, 4 * (lam * t), 0, 0⟩, rfl⟩ := by
        have hA : T (⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
            T (pqBracket ⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ ej) := congrArg T hbr_ek.symm
        have hB : T (pqBracket (⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) ej) =
            pqBracket (T ⟨⟨0, 0, 0, 2 * t⟩, rfl⟩) ej := hTbr _ _
        have hC : pqBracket (T (⟨⟨0, 0, 0, 2 * t⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1)) ej =
            pqBracket ⟨⟨0, 0, 0, 2 * (lam * t)⟩, rfl⟩ ej := congrArg (pqBracket · ej) hTek
        have hD : pqBracket (⟨⟨0, 0, 0, 2 * (lam * t)⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) ej =
            ⟨⟨0, 4 * (lam * t), 0, 0⟩, rfl⟩ := by
          apply Subtype.ext; simp only [pqBracket, qSub, qMul, ej]; congr 1 <;> ring
        exact hA.trans (hB.trans (hC.trans hD))
      have hq4 : (⟨(4 : ℚ)⁻¹, 0⟩ : QuadQ d₂) * 4 = 1 := quadQ_four_inv d₂
      have hTlin : ∀ c : ℚ, ∀ y, T (pqQuadSmul c y) = pqQuadSmul c (T y) := by
        intro c y
        have hinv : φinv (pqQuadSmul c y) = pqQuadSmul c (φinv y) := by
          apply hbij.1; rw [hright, hsmul, hright]
        have hδc : δSmul (pqQuadSmul c (φinv y)) = pqQuadSmul c (δSmul (φinv y)) := by
          apply Subtype.ext; simp only [δSmul, pqQuadSmul]; congr 1 <;> ring
        simp only [T, hinv, hδc, hsmul]
      have hsc_in : pqQuadSmul (4 : ℚ)⁻¹ (⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
          ⟨⟨0, t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext
        simp only [pqQuadSmul, mul_zero]
        congr 1
        calc (⟨(4 : ℚ)⁻¹, 0⟩ : QuadQ d₂) * (4 * t) = (⟨(4 : ℚ)⁻¹, 0⟩ * 4) * t := (mul_assoc _ _ _).symm
          _ = t := by rw [hq4, one_mul]
      have hA : T (⟨⟨0, t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
          T (pqQuadSmul (4 : ℚ)⁻¹ ⟨⟨0, 4 * t, 0, 0⟩, rfl⟩) := congrArg T hsc_in.symm
      have hB : T (pqQuadSmul (4 : ℚ)⁻¹ (⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1)) =
          pqQuadSmul (4 : ℚ)⁻¹ (T ⟨⟨0, 4 * t, 0, 0⟩, rfl⟩) := hTlin _ _
      have hC : pqQuadSmul (4 : ℚ)⁻¹ (T (⟨⟨0, 4 * t, 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1)) =
          pqQuadSmul (4 : ℚ)⁻¹ ⟨⟨0, 4 * (lam * t), 0, 0⟩, rfl⟩ := congrArg (pqQuadSmul _) hT4
      have hD : pqQuadSmul (4 : ℚ)⁻¹ (⟨⟨0, 4 * (lam * t), 0, 0⟩, rfl⟩ : PureQuat (QuadQ d₂) 1 1) =
          ⟨⟨0, lam * t, 0, 0⟩, rfl⟩ := by
        apply Subtype.ext
        simp only [pqQuadSmul, mul_zero]
        congr 1
        calc (⟨(4 : ℚ)⁻¹, 0⟩ : QuadQ d₂) * (4 * (lam * t))
            = (⟨(4 : ℚ)⁻¹, 0⟩ * 4) * (lam * t) := (mul_assoc _ _ _).symm
          _ = lam * t := by rw [hq4, one_mul]
      exact hA.trans (hB.trans (hC.trans hD))
    have hlam2 : lam * lam = ⟨d₁, 0⟩ := by
      have h := congrArg (fun p : PureQuat (QuadQ d₂) 1 1 => p.1.x) (hTsq ei)
      rw [hT_ei, hTe_scale lam] at h
      simpa [pqQuadSmul, ei] using h
    have hre : lam.re ^ 2 + d₂ * lam.im ^ 2 = d₁ := by
      have h := congrArg QuadQ.re hlam2
      change lam.re * lam.re + d₂ * lam.im * lam.im = d₁ at h
      calc lam.re ^ 2 + d₂ * lam.im ^ 2 = lam.re * lam.re + d₂ * lam.im * lam.im := by ring
        _ = d₁ := h
    have him : 2 * lam.re * lam.im = 0 := by
      have h := congrArg QuadQ.im hlam2
      change lam.re * lam.im + lam.im * lam.re = 0 at h
      calc 2 * lam.re * lam.im = lam.re * lam.im + lam.im * lam.re := by ring
        _ = 0 := h
    have him_ne : lam.im ≠ 0 := by
      intro h0
      apply hd₁
      refine ⟨lam.re, ?_⟩
      rw [h0] at hre
      simpa using hre
    have hre0 : lam.re = 0 := by
      have h1 : 2 * lam.re = 0 := (mul_eq_zero.mp him).resolve_right him_ne
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    refine ⟨lam.im⁻¹, inv_ne_zero him_ne, ?_⟩
    rw [hre0] at hre
    have hd1 : d₂ * lam.im ^ 2 = d₁ := by simpa using hre
    field_simp [him_ne]
    exact hd1
  · rintro ⟨c, hc0, hd2⟩
    let f : QuadQ d₁ → QuadQ d₂ := fun u => ⟨u.re, u.im * c⁻¹⟩
    let finv : QuadQ d₂ → QuadQ d₁ := fun v => ⟨v.re, v.im * c⟩
    have hfmul : ∀ u v : QuadQ d₁, f (u * v) = f u * f v := by
      intro u v
      apply quadQ_ext
      · change u.re * v.re + d₁ * u.im * v.im =
            u.re * v.re + d₂ * (u.im * c⁻¹) * (v.im * c⁻¹)
        rw [hd2]; field_simp [hc0]
      · change (u.re * v.im + u.im * v.re) * c⁻¹ =
            u.re * (v.im * c⁻¹) + u.im * c⁻¹ * v.re
        ring
    let φ : PureQuat (QuadQ d₁) 1 1 → PureQuat (QuadQ d₂) 1 1 :=
      fun u => ⟨⟨0, f u.1.x, f u.1.y, f u.1.z⟩, rfl⟩
    refine ⟨φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro u v huv
      have hfx : f u.1.x = f v.1.x := congrArg (fun p => p.1.x) huv
      have hfy : f u.1.y = f v.1.y := congrArg (fun p => p.1.y) huv
      have hfz : f u.1.z = f v.1.z := congrArg (fun p => p.1.z) huv
      have hfinj : ∀ a b : QuadQ d₁, f a = f b → a = b := by
        intro a b hab
        have hre : a.re = b.re := by simpa [f] using congrArg QuadQ.re hab
        refine quadQ_ext hre ?_
        have h := congrArg QuadQ.im hab
        change a.im * c⁻¹ = b.im * c⁻¹ at h
        exact mul_right_cancel₀ (inv_ne_zero hc0) h
      apply Subtype.ext
      rcases u with ⟨⟨uw, ux, uy, uz⟩, huw⟩
      rcases v with ⟨⟨vw, vx, vy, vz⟩, hvw⟩
      simp only at huw hvw hfx hfy hfz
      have hx := hfinj _ _ hfx
      have hy := hfinj _ _ hfy
      have hz := hfinj _ _ hfz
      subst huw; subst hvw; subst hx; subst hy; subst hz; rfl
    · intro v
      refine ⟨⟨⟨0, finv v.1.x, finv v.1.y, finv v.1.z⟩, rfl⟩, ?_⟩
      have hff : ∀ a : QuadQ d₂, f (finv a) = a := by
        intro a; refine quadQ_ext rfl ?_; change a.im * c * c⁻¹ = a.im; field_simp [hc0]
      apply Subtype.ext
      have hvw := v.2
      change Quat.mk 0 (f (finv v.1.x)) (f (finv v.1.y)) (f (finv v.1.z)) =
        Quat.mk v.1.w v.1.x v.1.y v.1.z
      rw [hvw, hff, hff, hff]
    · intro u v
      apply Subtype.ext
      simp only [φ, pqAdd, qAdd]
      have hfadd : ∀ a b : QuadQ d₁, f (a + b) = f a + f b := fun a b => by
        refine quadQ_ext rfl ?_; change (a.im + b.im) * c⁻¹ = a.im * c⁻¹ + b.im * c⁻¹; ring
      simp only [hfadd, add_zero]
    · intro r u
      apply Subtype.ext
      simp only [φ, pqQuadSmul]
      have hfsc : ∀ a : QuadQ d₁, f (⟨r, 0⟩ * a) = ⟨r, 0⟩ * f a := fun a => by
        apply quadQ_ext
        · change r * a.re + d₁ * 0 * a.im = r * a.re + d₂ * 0 * (a.im * c⁻¹); ring
        · change (r * a.im + 0 * a.re) * c⁻¹ = r * (a.im * c⁻¹) + 0 * a.re; ring
      simp only [hfsc]
    · intro u v
      apply Subtype.ext
      have hfsub : ∀ a b : QuadQ d₁, f (a - b) = f a - f b := fun a b => by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        apply quadQ_ext
        · change a.re + -b.re = a.re + -b.re; rfl
        · change (a.im + -b.im) * c⁻¹ = a.im * c⁻¹ + -(b.im * c⁻¹); ring
      have hfadd : ∀ a b : QuadQ d₁, f (a + b) = f a + f b := fun a b => by
        refine quadQ_ext rfl ?_; change (a.im + b.im) * c⁻¹ = a.im * c⁻¹ + b.im * c⁻¹; ring
      have hf1 : f 1 = 1 := by refine quadQ_ext rfl ?_; change 0 * c⁻¹ = 0; ring
      simp only [φ, pqBracket, qSub, qMul, u.2, v.2, hfsub, hfadd, hfmul, hf1]
      congr 1 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_188943.main :=
  ⟨⟨part1_aut_dichotomy, adGL2C_eq_iff⟩, part2, part3, part4⟩
