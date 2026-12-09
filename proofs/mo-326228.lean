import OMAStatements.S_mo_326228
import Mathlib

/-! Proof (of the negated claim): it fails for `n = 2` at `A = 1`. Write `Q = q 1`. Since `Qᵀ` is
upper triangular with positive diagonal and `QᵀQ = 1`, `Q = 1`. Move along `γ t = 1 + t H` with
`H = E₁₀` (so `det γ t = 1`). Differentiating the identities `R(γ t)₁₀ = 0` and `(QᵀQ)(γ t)₀₁ = 0`
at `t = 0` gives `L(H)₀₁ + 1 = 0` and `L(H)₀₁ + L(H)₁₀ = 0`, so `L(H)₁₀ = 1`. As `H` lies in the
unit ball, `L(1 · H) = Q K = K` for a skew `K` in the ball; but then `K₁₀ = 1`, `K₀₁ = -1` and the
squared Frobenius norm of `K` is at least `2 > 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  intro h
  obtain ⟨q, hq⟩ := h 2
  obtain ⟨I2, hI2⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M = 1 := ⟨1, rfl⟩
  have hI : ∀ i j, I2 i j = if i = j then 1 else 0 := by
    intro i j
    rw [hI2, Matrix.one_apply]
  have key : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 →
      q A 0 1 * A 0 0 + q A 1 1 * A 1 0 = 0 ∧ q A 0 0 * q A 0 1 + q A 1 0 * q A 1 1 = 0 := by
    intro A hA
    have h' := hq A hA
    simp only at h'
    obtain ⟨Q, hQd⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q = q A := ⟨_, rfl⟩
    rw [← hQd] at h'
    obtain ⟨hQQ, hRR, -⟩ := h'
    have a := hRR 1 0 (by decide)
    have b := congrFun (congrFun hQQ 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at a b
    rw [← hQd]
    constructor <;> linarith
  have h1 := hq I2 (by rw [hI2]; simp)
  simp only at h1
  obtain ⟨Q, hQd⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q = q I2 := ⟨_, rfl⟩
  rw [← hQd] at h1
  obtain ⟨hQ, hR, hpos, -, L, hL, himg⟩ := h1
  have hR10 := hR 1 0 (by decide)
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hQ01 := congrFun (congrFun hQ 0) 1
  have hQ11 := congrFun (congrFun hQ 1) 1
  have hQ00 := congrFun (congrFun hQ 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hI]
    at hR10 hp0 hp1 hQ01 hQ11 hQ00
  have e01 : Q 0 1 = 0 := hR10
  have e11 : Q 1 1 = 1 := by
    rw [e01] at hQ11
    have hm : (Q 1 1 - 1) * (Q 1 1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with h' | h'
    · linarith
    · linarith
  have e10 : Q 1 0 = 0 := by
    rw [e01, e11] at hQ01
    linarith
  have e00 : Q 0 0 = 1 := by
    rw [e10] at hQ00
    have hm : (Q 0 0 - 1) * (Q 0 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with h' | h'
    · linarith
    · linarith
  -- the direction H = E₁₀ and the curve γ t = 1 + t H
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H = !![0, 0; 1, 0] := ⟨_, rfl⟩
  have hHe : ∀ i j, H i j = if i = 1 ∧ j = 0 then 1 else 0 := by
    intro i j
    rw [hH]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → (Fin 2 → Fin 2 → ℝ), γ = fun t i j => I2 i j + t * H i j :=
    ⟨_, rfl⟩
  have hγ0 : γ 0 = I2 := by
    funext i j
    simp [hγ]
  have hγd : HasDerivAt γ H 0 := by
    rw [hγ]
    refine hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (fun j => ?_))
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add (I2 i j)).congr_deriv
      (one_mul _)
  have hqγ : HasDerivAt (fun t => q (γ t)) (L H) 0 := by
    have hL' : HasFDerivAt q L (γ 0) := by
      rw [hγ0]
      exact hL
    exact hL'.comp_hasDerivAt (0 : ℝ) hγd
  have hc : ∀ i j, HasDerivAt (fun t => q (γ t) i j) (L H i j) 0 :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hqγ i) j
  have hg : ∀ i j, HasDerivAt (fun t => γ t i j) (H i j) 0 :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hγd i) j
  have hdet : ∀ t, (Matrix.of (γ t)).det = 1 := by
    intro t
    rw [Matrix.det_fin_two]
    simp [hγ, hI, hHe]
  have hφ1 : ∀ t, q (γ t) 0 1 * γ t 0 0 + q (γ t) 1 1 * γ t 1 0 = 0 :=
    fun t => (key (Matrix.of (γ t)) (by rw [hdet]; norm_num)).1
  have hφ2 : ∀ t, q (γ t) 0 0 * q (γ t) 0 1 + q (γ t) 1 0 * q (γ t) 1 1 = 0 :=
    fun t => (key (Matrix.of (γ t)) (by rw [hdet]; norm_num)).2
  have d1 := ((hc 0 1).mul (hg 0 0)).add ((hc 1 1).mul (hg 1 0))
  have z1 : HasDerivAt (fun t => q (γ t) 0 1 * γ t 0 0 + q (γ t) 1 1 * γ t 1 0) 0 0 := by
    have : (fun t => q (γ t) 0 1 * γ t 0 0 + q (γ t) 1 1 * γ t 1 0) = fun _ => 0 :=
      funext hφ1
    rw [this]
    exact hasDerivAt_const _ _
  have eq1 := d1.unique z1
  have d2 := ((hc 0 0).mul (hc 0 1)).add ((hc 1 0).mul (hc 1 1))
  have z2 : HasDerivAt (fun t => q (γ t) 0 0 * q (γ t) 0 1 + q (γ t) 1 0 * q (γ t) 1 1) 0 0 := by
    have : (fun t => q (γ t) 0 0 * q (γ t) 0 1 + q (γ t) 1 0 * q (γ t) 1 1) = fun _ => 0 :=
      funext hφ2
    rw [this]
    exact hasDerivAt_const _ _
  have eq2 := d2.unique z2
  simp only [hγ0, ← hQd] at eq1 eq2
  simp only [hI, hHe, e00, e01, e10, e11] at eq1 eq2
  norm_num at eq1 eq2
  have hL10 : L H 1 0 = 1 := by linarith
  -- the image condition at `A = 1`
  obtain ⟨K, hK, hKeq⟩ := (Set.ext_iff.mp himg (L (I2 * H))).mp
    ⟨H, by simp [hH, Fin.sum_univ_two], rfl⟩
  have hQI : Q = I2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hI, e00, e01, e10, e11]
  rw [hQI, hI2] at hKeq
  beta_reduce at hKeq
  simp only [Matrix.one_mul] at hKeq
  have hK10 : K 1 0 = 1 := by rw [hKeq]; exact hL10
  have hskew := congrFun (congrFun hK.2 0) 1
  simp [Matrix.transpose_apply] at hskew
  have hball := hK.1
  simp [Fin.sum_univ_two] at hball
  nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 1 1)]
