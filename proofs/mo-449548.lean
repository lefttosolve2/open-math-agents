import OMAStatements.S_mo_449548

/-!
# Spinorial identity, nonnegativity, and Ptolemy characterization (`MO 449548`)

Proves all three parts of `OMA.S_mo_449548.main`:
1. Expressing `⟪ψ a, ψ b⟫_ℂ` via the `2 × 2` rank-one projectors `P a = ψ a ⊗ ψ a*` reduces
   `4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2` to
   `4 * (Tr(P₀ P₁) Tr(P₂ P₃) + Tr(P₀ P₃) Tr(P₂ P₁) + Tr(P₀ P₁ P₂ P₃) + Tr(P₀ P₃ P₂ P₁))`,
   which equals `(f : ℂ)` by polynomial expansion in the coordinates of `v 0 .. v 3`.
2. Setting `X = ‖v 0 + v 1‖ * ‖v 2 + v 3‖`, `Y = ‖v 0 + v 3‖ * ‖v 1 + v 2‖`, and
   `Z = ‖v 0 - v 2‖ * ‖v 1 - v 3‖`, unit norms give `4 * f = (X - Y)^2 + (X + Y - Z)*(X + Y + Z)`.
   Ptolemy's inequality on `{v 0, -v 1, v 2, -v 3}` in `ℝ³` yields `Z ≤ X + Y`, which simultaneously
   proves `0 ≤ f` and characterizes `f = 0` as `X = Y ∧ Z = 2 * X`.
-/

namespace OMA.P_mo_449548

open scoped InnerProductSpace ComplexConjugate

private noncomputable def proj (φ : EuclideanSpace ℂ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => φ i * conj (φ j)

private noncomputable def pauliProj (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    !![(1 + u 2 : ℂ), (u 0 : ℂ) - (u 1 : ℂ) * Complex.I;
       (u 0 : ℂ) + (u 1 : ℂ) * Complex.I, (1 - u 2 : ℂ)]

private lemma inner_cplx2 (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  ring

private lemma trace_proj2 (x y : EuclideanSpace ℂ (Fin 2)) :
    Matrix.trace (proj x * proj y) = ((‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : Matrix.trace (proj x * proj y) = ⟪x, y⟫_ℂ * conj ⟪x, y⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, Matrix.of_apply,
      Fin.sum_univ_two, inner_cplx2, map_add, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_proj4 (x y z w : EuclideanSpace ℂ (Fin 2)) :
    Matrix.trace (proj x * proj y * proj z * proj w) =
      ⟪x, y⟫_ℂ * ⟪y, z⟫_ℂ * ⟪z, w⟫_ℂ * ⟪w, x⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, Matrix.of_apply,
    Fin.sum_univ_two, inner_cplx2]
  ring

private lemma norm_inv_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsq : ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ ^ 2 = (‖x - y‖ / (‖x‖ * ‖y‖)) ^ 2 := by
    rw [norm_sub_sq_real, div_pow, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [hx0, hy0]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mp hsq

private lemma ptolemy_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p₀ p₁ p₂ p₃ : E) :
    ‖p₀ - p₂‖ * ‖p₁ - p₃‖ ≤ ‖p₀ - p₁‖ * ‖p₂ - p₃‖ + ‖p₀ - p₃‖ * ‖p₁ - p₂‖ := by
  let a : E := p₀ - p₃
  let b : E := p₁ - p₃
  let c : E := p₂ - p₃
  have hab : p₀ - p₁ = a - b := by simp [a, b]
  have hac : p₀ - p₂ = a - c := by simp [a, c]
  have hbc : p₁ - p₂ = b - c := by simp [b, c]
  rw [hab, hac, hbc]
  change ‖a - c‖ * ‖b‖ ≤ ‖a - b‖ * ‖c‖ + ‖a‖ * ‖b - c‖
  by_cases ha : a = 0
  · rw [ha]; simp [norm_neg, mul_comm]
  by_cases hb : b = 0
  · rw [hb]; simp only [norm_zero, mul_zero]; positivity
  by_cases hc : c = 0
  · rw [hc]; simp
  have htri : ‖(‖a‖ ^ 2)⁻¹ • a - (‖c‖ ^ 2)⁻¹ • c‖ ≤
      ‖(‖a‖ ^ 2)⁻¹ • a - (‖b‖ ^ 2)⁻¹ • b‖ + ‖(‖b‖ ^ 2)⁻¹ • b - (‖c‖ ^ 2)⁻¹ • c‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_inv_diff ha hc, norm_inv_diff ha hb, norm_inv_diff hb hc] at htri
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmul := mul_le_mul_of_nonneg_right htri (by positivity : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖)
  calc
    ‖a - c‖ * ‖b‖ = (‖a - c‖ / (‖a‖ * ‖c‖)) * (‖a‖ * ‖b‖ * ‖c‖) := by
      field_simp [ha0.ne', hc0.ne']
    _ ≤ (‖a - b‖ / (‖a‖ * ‖b‖) + ‖b - c‖ / (‖b‖ * ‖c‖)) * (‖a‖ * ‖b‖ * ‖c‖) := hmul
    _ = ‖a - b‖ * ‖c‖ + ‖a‖ * ‖b - c‖ := by
      field_simp [ha0.ne', hb0.ne', hc0.ne']

private lemma norm_add_sq_unit {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖u + w‖ ^ 2 = 2 * (1 + ⟪u, w⟫_ℝ) := by
  rw [norm_add_sq_real, hu, hw]
  ring

private lemma norm_sub_sq_unit {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖u - w‖ ^ 2 = 2 * (1 - ⟪u, w⟫_ℝ) := by
  rw [norm_sub_sq_real, hu, hw]
  ring

private lemma real_inner_fin3 (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private lemma main_aux : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀ a, ‖v a‖ = 1) →
    ∀ f : ℝ, f = 2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) →
    (∀ ψ : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) →
      4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = f) ∧
    0 ≤ f ∧
    (f = 0 ↔ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = ‖v 0 + v 3‖ * ‖v 1 + v 2‖ ∧
      ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖)) := by
  intro v hv f hf
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ
    have hP : ∀ a : Fin 4, proj (ψ a) = pauliProj (v a) := hψ
    let z : ℂ := ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ
    let w : ℂ := ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ
    have hzw : ((‖z + w‖ ^ 2 : ℝ) : ℂ) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) + z * conj w + conj z * w := by
      have hsq : ((‖z + w‖ ^ 2 : ℝ) : ℂ) = (z + w) * conj (z + w) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hzsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hwsq : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hzsq, hwsq, map_add]
      ring
    have hz_tr : ((‖z‖ ^ 2 : ℝ) : ℂ) =
        Matrix.trace (pauliProj (v 0) * pauliProj (v 1)) *
          Matrix.trace (pauliProj (v 2) * pauliProj (v 3)) := by
      rw [← hP 0, ← hP 1, ← hP 2, ← hP 3, trace_proj2, trace_proj2]
      dsimp [z]
      rw [norm_mul, mul_pow]
      push_cast; rfl
    have hw_tr : ((‖w‖ ^ 2 : ℝ) : ℂ) =
        Matrix.trace (pauliProj (v 0) * pauliProj (v 3)) *
          Matrix.trace (pauliProj (v 2) * pauliProj (v 1)) := by
      rw [← hP 0, ← hP 3, ← hP 2, ← hP 1, trace_proj2, trace_proj2]
      dsimp [w]
      rw [norm_mul, mul_pow]
      push_cast; rfl
    have hzw_tr : z * conj w =
        Matrix.trace (pauliProj (v 0) * pauliProj (v 1) * pauliProj (v 2) * pauliProj (v 3)) := by
      rw [← hP 0, ← hP 1, ← hP 2, ← hP 3, trace_proj4]
      dsimp [z, w]
      rw [map_mul, inner_conj_symm (ψ 3) (ψ 0), inner_conj_symm (ψ 1) (ψ 2)]
      ring
    have hwz_tr : conj z * w =
        Matrix.trace (pauliProj (v 0) * pauliProj (v 3) * pauliProj (v 2) * pauliProj (v 1)) := by
      rw [← hP 0, ← hP 3, ← hP 2, ← hP 1, trace_proj4]
      dsimp [z, w]
      rw [map_mul, inner_conj_symm (ψ 1) (ψ 0), inner_conj_symm (ψ 3) (ψ 2)]
      ring
    rw [← Complex.ofReal_inj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ = ‖z + w‖ from rfl]
    rw [hzw, hz_tr, hw_tr, hzw_tr, hwz_tr, hf]
    simp only [pauliProj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, real_inner_fin3]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by norm_num
    ring_nf
    simp only [hI2, hI4]
    ring
  all_goals
    let X : ℝ := ‖v 0 + v 1‖ * ‖v 2 + v 3‖
    let Y : ℝ := ‖v 0 + v 3‖ * ‖v 1 + v 2‖
    let Z : ℝ := ‖v 0 - v 2‖ * ‖v 1 - v 3‖
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hZ0 : 0 ≤ Z := by positivity
    have hptol : Z ≤ X + Y := by
      have h := ptolemy_inner (v 0) (-v 1) (v 2) (-v 3)
      have h1 : (-v 1 - (-v 3) : EuclideanSpace ℝ (Fin 3)) = -(v 1 - v 3) := by abel
      have h2 : (-v 1 - v 2 : EuclideanSpace ℝ (Fin 3)) = -(v 1 + v 2) := by abel
      have h3 : (v 0 - (-v 1) : EuclideanSpace ℝ (Fin 3)) = v 0 + v 1 := sub_neg_eq_add _ _
      have h4 : (v 2 - (-v 3) : EuclideanSpace ℝ (Fin 3)) = v 2 + v 3 := sub_neg_eq_add _ _
      have h5 : (v 0 - (-v 3) : EuclideanSpace ℝ (Fin 3)) = v 0 + v 3 := sub_neg_eq_add _ _
      rw [h1, h2, h3, h4, h5, norm_neg, norm_neg] at h
      exact h
    have hf_eq : 4 * f = (X - Y) ^ 2 + (X + Y - Z) * (X + Y + Z) := by
      have hX2 : X ^ 2 = 4 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) := by
        dsimp [X]; rw [mul_pow, norm_add_sq_unit (hv 0) (hv 1), norm_add_sq_unit (hv 2) (hv 3)]; ring
      have hY2 : Y ^ 2 = 4 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ) := by
        dsimp [Y]; rw [mul_pow, norm_add_sq_unit (hv 0) (hv 3), norm_add_sq_unit (hv 1) (hv 2)]; ring
      have hZ2 : Z ^ 2 = 4 * (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) := by
        dsimp [Z]; rw [mul_pow, norm_sub_sq_unit (hv 0) (hv 2), norm_sub_sq_unit (hv 1) (hv 3)]; ring
      linarith
  · have hpos : 0 ≤ (X - Y) ^ 2 + (X + Y - Z) * (X + Y + Z) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hptol) (by linarith))
    linarith
  · constructor
    · intro hf0
      have hzero : (X - Y) ^ 2 + (X + Y - Z) * (X + Y + Z) = 0 := by linarith
      have h1 : (X - Y) ^ 2 = 0 := by
        nlinarith [sq_nonneg (X - Y), mul_nonneg (sub_nonneg.mpr hptol) (show 0 ≤ X + Y + Z by linarith)]
      have h2 : (X + Y - Z) * (X + Y + Z) = 0 := by linarith
      have hXY : X = Y := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      rcases mul_eq_zero.mp h2 with hsum | hplus
      · exact ⟨hXY, by linarith⟩
      · have hXzero : X = 0 := by linarith
        have hYzero : Y = 0 := by linarith
        have hZzero : Z = 0 := by linarith
        exact ⟨hXY, by linarith⟩
    · rintro ⟨hXY, hZ⟩
      change X = Y at hXY
      change Z = 2 * X at hZ
      rw [hZ, hXY] at hf_eq
      linarith

end OMA.P_mo_449548

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := OMA.P_mo_449548.main_aux
