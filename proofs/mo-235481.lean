import OMAStatements.S_mo_235481

open OMA.S_mo_235481

namespace OMA.P_mo_235481

-- ============================================================================
-- Section 1: Part 1 — Bracket Accessibility & SO(3) Flow Invariance
-- ============================================================================

private theorem part1_accessibility_invariance :
    mat3Comm (hat 1 0 0) (hat 0 1 0) = hat 0 0 1 ∧
    (∀ (v₁ v₂ v₃ : ℝ) (i j : Fin 3),
      hat v₁ v₂ v₃ i j =
        v₁ * hat 1 0 0 i j + v₂ * hat 0 1 0 i j + v₃ * mat3Comm (hat 1 0 0) (hat 0 1 0) i j) ∧
    (∀ (y y' : Fin 3 → ℝ → ℝ) (w : ℝ → ℝ),
      (∀ (i : Fin 3) (t : ℝ), HasDerivAt (y i) (y' i t) t) →
      (∀ (i : Fin 3) (t : ℝ),
        y' i t = mat3Vec (fun r c => hat 1 0 0 r c + w t * hat 0 1 0 r c) (fun j => y j t) i) →
      ∀ t : ℝ, ∑ i : Fin 3, (y i t) ^ 2 = ∑ i : Fin 3, (y i 0) ^ 2) := by
  have hcomm : mat3Comm (hat 1 0 0) (hat 0 1 0) = hat 0 0 1 := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Comm, mat3Mul, hat, Fin.sum_univ_three]
  refine ⟨hcomm, ?_, ?_⟩
  · intro v₁ v₂ v₃ i j
    rw [hcomm]
    fin_cases i <;> fin_cases j <;> simp [hat]
  · intro y y' w hy hode t
    let E : ℝ → ℝ := fun τ => ∑ i : Fin 3, (y i τ) ^ 2
    have hE : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt E 0 τ := by
      intro τ _
      have hE_eq : E = fun r => (y 0 r) ^ 2 + (y 1 r) ^ 2 + (y 2 r) ^ 2 := by
        ext r; simp [E, Fin.sum_univ_three]
      rw [hE_eq]
      have h0 : HasDerivAt (fun r => (y 0 r) ^ 2) (2 * y 0 τ * y' 0 τ) τ := by
        have h := (hy 0 τ).fun_pow 2; simp only [Nat.cast_ofNat] at h; exact h.congr_deriv (by ring)
      have h1 : HasDerivAt (fun r => (y 1 r) ^ 2) (2 * y 1 τ * y' 1 τ) τ := by
        have h := (hy 1 τ).fun_pow 2; simp only [Nat.cast_ofNat] at h; exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun r => (y 2 r) ^ 2) (2 * y 2 τ * y' 2 τ) τ := by
        have h := (hy 2 τ).fun_pow 2; simp only [Nat.cast_ofNat] at h; exact h.congr_deriv (by ring)
      refine ((h0.fun_add h1).fun_add h2).congr_deriv ?_
      have he0 := hode 0 τ
      have he1 := hode 1 τ
      have he2 := hode 2 τ
      simp only [mat3Vec, hat, Fin.sum_univ_three] at he0 he1 he2
      rw [he0, he1, he2]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE
      (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm

-- ============================================================================
-- Section 2: Part 2 — Drift Flow R_x(t) & Singular Control Rank Deficiency
-- ============================================================================

private theorem part2_singular_control :
    (∀ t : ℝ, isSO3 (rotX t)) ∧
    (∀ (t : ℝ) (i j : Fin 3),
      HasDerivAt (fun τ => rotX τ i j) (mat3Mul (hat 1 0 0) (rotX t) i j) t) ∧
    (∀ t : ℝ,
      mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) =
        hat 0 (Real.cos t) (Real.sin t)) ∧
    (∀ (T : ℝ) (dw : ℝ → ℝ),
      (∫ t in (0 : ℝ)..T,
        mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) 2 1 * dw t) = 0) := by
  have hconj : ∀ t : ℝ,
      mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) =
        hat 0 (Real.cos t) (Real.sin t) := by
    intro t
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Mul, mat3Transpose, rotX, hat, Fin.sum_univ_three]
  refine ⟨?_, ?_, hconj, ?_⟩
  · intro t
    constructor
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3Mul, mat3Transpose, rotX, mat3One, Fin.sum_univ_three]
      · nlinarith [Real.sin_sq_add_cos_sq t]
      · ring
      · ring
      · nlinarith [Real.sin_sq_add_cos_sq t]
    · simp only [mat3Det, rotX]
      nlinarith [Real.sin_sq_add_cos_sq t]
  · intro t i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotX, mat3Mul, hat, Fin.sum_univ_three]
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using Real.hasDerivAt_cos t
    · simpa using (Real.hasDerivAt_sin t).fun_neg
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using Real.hasDerivAt_sin t
    · simpa using Real.hasDerivAt_cos t
  · intro T dw
    have h0 : ∀ t : ℝ,
        mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) 2 1 * dw t = 0 := by
      intro t
      rw [hconj t]
      simp [hat]
    simp_rw [h0]
    exact intervalIntegral.integral_zero

-- ============================================================================
-- Section 3: Part 3 — Morse Objective J : SO(3) → [0, 1] & Saddle at R_x(π)
-- ============================================================================

private theorem so3_tr_ge_neg_one (Y : Mat3) (hY : isSO3 Y) :
    -1 ≤ Y 0 0 + Y 1 1 + Y 2 2 := by
  obtain ⟨hO, hdet⟩ := hY
  have hent : ∀ i j : Fin 3, mat3Mul (mat3Transpose Y) Y i j = mat3One i j := fun i j =>
    congrFun (congrFun hO i) j
  have hc0 : Y 0 0 ^ 2 + Y 1 0 ^ 2 + Y 2 0 ^ 2 = 1 := by
    have h := hent 0 0; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
    nlinarith
  have hc1 : Y 0 1 ^ 2 + Y 1 1 ^ 2 + Y 2 1 ^ 2 = 1 := by
    have h := hent 1 1; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
    nlinarith
  have hc2 : Y 0 2 ^ 2 + Y 1 2 ^ 2 + Y 2 2 ^ 2 = 1 := by
    have h := hent 2 2; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
    nlinarith
  have h01 : Y 0 0 * Y 0 1 + Y 1 0 * Y 1 1 + Y 2 0 * Y 2 1 = 0 := by
    have h := hent 0 1; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three] at h
    simpa using h
  have h02 : Y 0 0 * Y 0 2 + Y 1 0 * Y 1 2 + Y 2 0 * Y 2 2 = 0 := by
    have h := hent 0 2; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three] at h
    simpa using h
  have h12 : Y 0 1 * Y 0 2 + Y 1 1 * Y 1 2 + Y 2 1 * Y 2 2 = 0 := by
    have h := hent 1 2; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three] at h
    simpa using h
  simp only [mat3Det] at hdet
  -- Cross-product identities: Y_{*,1} × Y_{*,2} = Y_{*,0}, etc.
  have hcf0 : Y 1 1 * Y 2 2 - Y 2 1 * Y 1 2 = Y 0 0 := by
    have hsq : (Y 1 1 * Y 2 2 - Y 2 1 * Y 1 2 - Y 0 0) ^ 2 +
        (Y 2 1 * Y 0 2 - Y 0 1 * Y 2 2 - Y 1 0) ^ 2 +
        (Y 0 1 * Y 1 2 - Y 1 1 * Y 0 2 - Y 2 0) ^ 2 = 0 := by
      linear_combination
        (Y 0 2 ^ 2 + Y 1 2 ^ 2 + Y 2 2 ^ 2) * hc1 + hc2 - (Y 0 1 * Y 0 2 + Y 1 1 * Y 1 2 + Y 2 1 * Y 2 2) * h12 + hc0 - 2 * hdet
    have hle : (Y 1 1 * Y 2 2 - Y 2 1 * Y 1 2 - Y 0 0) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (Y 2 1 * Y 0 2 - Y 0 1 * Y 2 2 - Y 1 0),
                 sq_nonneg (Y 0 1 * Y 1 2 - Y 1 1 * Y 0 2 - Y 2 0)]
    have heq0 : (Y 1 1 * Y 2 2 - Y 2 1 * Y 1 2 - Y 0 0) ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp heq0]
  have hcf1 : Y 2 2 * Y 0 0 - Y 0 2 * Y 2 0 = Y 1 1 := by
    have hsq : (Y 1 2 * Y 2 0 - Y 2 2 * Y 1 0 - Y 0 1) ^ 2 +
        (Y 2 2 * Y 0 0 - Y 0 2 * Y 2 0 - Y 1 1) ^ 2 +
        (Y 0 2 * Y 1 0 - Y 1 2 * Y 0 0 - Y 2 1) ^ 2 = 0 := by
      linear_combination
        (Y 0 0 ^ 2 + Y 1 0 ^ 2 + Y 2 0 ^ 2) * hc2 + hc0 - (Y 0 0 * Y 0 2 + Y 1 0 * Y 1 2 + Y 2 0 * Y 2 2) * h02 + hc1 - 2 * hdet
    have hle : (Y 2 2 * Y 0 0 - Y 0 2 * Y 2 0 - Y 1 1) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (Y 1 2 * Y 2 0 - Y 2 2 * Y 1 0 - Y 0 1),
                 sq_nonneg (Y 0 2 * Y 1 0 - Y 1 2 * Y 0 0 - Y 2 1)]
    have heq0 : (Y 2 2 * Y 0 0 - Y 0 2 * Y 2 0 - Y 1 1) ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp heq0]
  have hcf2 : Y 0 0 * Y 1 1 - Y 1 0 * Y 0 1 = Y 2 2 := by
    have hsq : (Y 1 0 * Y 2 1 - Y 2 0 * Y 1 1 - Y 0 2) ^ 2 +
        (Y 2 0 * Y 0 1 - Y 0 0 * Y 2 1 - Y 1 2) ^ 2 +
        (Y 0 0 * Y 1 1 - Y 1 0 * Y 0 1 - Y 2 2) ^ 2 = 0 := by
      linear_combination
        (Y 0 1 ^ 2 + Y 1 1 ^ 2 + Y 2 1 ^ 2) * hc0 + hc1 - (Y 0 0 * Y 0 1 + Y 1 0 * Y 1 1 + Y 2 0 * Y 2 1) * h01 + hc2 - 2 * hdet
    have hle : (Y 0 0 * Y 1 1 - Y 1 0 * Y 0 1 - Y 2 2) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (Y 1 0 * Y 2 1 - Y 2 0 * Y 1 1 - Y 0 2),
                 sq_nonneg (Y 2 0 * Y 0 1 - Y 0 0 * Y 2 1 - Y 1 2)]
    have heq0 : (Y 0 0 * Y 1 1 - Y 1 0 * Y 0 1 - Y 2 2) ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp heq0]
  have h4 : 4 * (1 + Y 0 0 + Y 1 1 + Y 2 2) =
      (1 + Y 0 0 + Y 1 1 + Y 2 2) ^ 2 + (Y 2 1 - Y 1 2) ^ 2 +
      (Y 0 2 - Y 2 0) ^ 2 + (Y 1 0 - Y 0 1) ^ 2 := by
    linear_combination -hc0 - hc1 - hc2 - 2 * hcf0 - 2 * hcf1 - 2 * hcf2
  nlinarith [sq_nonneg (1 + Y 0 0 + Y 1 1 + Y 2 2), sq_nonneg (Y 2 1 - Y 1 2),
             sq_nonneg (Y 0 2 - Y 2 0), sq_nonneg (Y 1 0 - Y 0 1)]

private theorem part3_morse_saddle :
    (∀ Y : Mat3, isSO3 Y → 0 ≤ objJ Y ∧ objJ Y ≤ 1) ∧
    objJ mat3One = 1 ∧
    objJ (mat3Mul (rotX Real.pi) (rotY Real.pi)) = 0 ∧
    objJ (rotX Real.pi) = 2 / 5 ∧
    (∀ θ : ℝ, Real.cos θ < 1 → objJ (rotX Real.pi) < objJ (rotX (Real.pi + θ))) ∧
    (∀ θ : ℝ, Real.cos θ < 1 → objJ (mat3Mul (rotY θ) (rotX Real.pi)) < objJ (rotX Real.pi)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    have htr := so3_tr_ge_neg_one Y hY
    have hent : ∀ i j : Fin 3, mat3Mul (mat3Transpose Y) Y i j = mat3One i j := fun i j =>
      congrFun (congrFun hY.1 i) j
    have h00 : -1 ≤ Y 0 0 ∧ Y 0 0 ≤ 1 := by
      have h := hent 0 0; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
      have hsq : Y 0 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Y 1 0), sq_nonneg (Y 2 0)]
      exact ⟨by nlinarith, by nlinarith⟩
    have h11 : -1 ≤ Y 1 1 ∧ Y 1 1 ≤ 1 := by
      have h := hent 1 1; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
      have hsq : Y 1 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Y 0 1), sq_nonneg (Y 2 1)]
      exact ⟨by nlinarith, by nlinarith⟩
    have h22 : -1 ≤ Y 2 2 ∧ Y 2 2 ≤ 1 := by
      have h := hent 2 2; simp only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three, ↓reduceIte] at h
      have hsq : Y 2 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Y 0 2), sq_nonneg (Y 1 2)]
      exact ⟨by nlinarith, by nlinarith⟩
    simp only [objJ]
    constructor <;> linarith
  · simp [objJ, mat3One]
    norm_num
  · simp [objJ, mat3Mul, rotX, rotY, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
    norm_num
  · simp [objJ, rotX, Real.cos_pi]
    norm_num
  · intro θ hθ
    simp only [objJ, rotX, Real.cos_add, Real.cos_pi, Real.sin_pi]
    linarith
  · intro θ hθ
    simp only [objJ, mat3Mul, rotX, rotY, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
    linarith

-- ============================================================================
-- Section 4: Part 4 — False Local Maximum / Trap Hessian at w₀ ≡ 0
-- ============================================================================

private theorem part4_trap_hessian (c₂ c₃ : ℝ) :
    let Ω := hat 0 c₂ c₃
    let Ystar := rotX Real.pi
    HasDerivAt (fun ε => objJ (fun i j => Ystar i j + ε * mat3Mul Ω Ystar i j)) 0 0 ∧
    (3 * mat3Mul (mat3Mul Ω Ω) Ystar 0 0 +
     2 * mat3Mul (mat3Mul Ω Ω) Ystar 1 1 +
     mat3Mul (mat3Mul Ω Ω) Ystar 2 2) / 10 = -(2 * c₂ ^ 2 + c₃ ^ 2) / 10 ∧
    ((c₂ ≠ 0 ∨ c₃ ≠ 0) →
      (3 * mat3Mul (mat3Mul Ω Ω) Ystar 0 0 +
       2 * mat3Mul (mat3Mul Ω Ω) Ystar 1 1 +
       mat3Mul (mat3Mul Ω Ω) Ystar 2 2) / 10 < 0) := by
  dsimp only
  have h2nd : (3 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 0 0 +
      2 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 1 1 +
      mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 2 2) / 10 =
      -(2 * c₂ ^ 2 + c₃ ^ 2) / 10 := by
    simp only [mat3Mul, hat, rotX, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
    ring
  refine ⟨?_, h2nd, ?_⟩
  · have hconst : (fun ε : ℝ => objJ (fun i j => rotX Real.pi i j +
        ε * mat3Mul (hat 0 c₂ c₃) (rotX Real.pi) i j)) = fun _ => (2 / 5 : ℝ) := by
      ext ε
      simp only [objJ, mat3Mul, hat, rotX, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
      ring
    rw [hconst]
    exact hasDerivAt_const 0 (2 / 5 : ℝ)
  · intro hne
    rw [h2nd]
    rcases hne with h2 | h3
    · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg c₃]
    · have : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3
      nlinarith [sq_nonneg c₂]

end OMA.P_mo_235481

theorem OMA.solution : type_of% @OMA.S_mo_235481.main :=
  ⟨OMA.P_mo_235481.part1_accessibility_invariance,
   OMA.P_mo_235481.part2_singular_control,
   OMA.P_mo_235481.part3_morse_saddle,
   OMA.P_mo_235481.part4_trap_hessian⟩
