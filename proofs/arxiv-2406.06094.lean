import OMAStatements.S_arxiv_2406_06094
import Mathlib

open OMA.S_arxiv_2406_06094 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hpos hdvd hUAV hAB
  have part1 : ∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n := by
    intro B' n hB'
    have h1 : Matrix.diagonal d * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val)
        = n • (1 : Matrix ι ι ℤ) := by
      rw [← hUAV]
      calc U.val * A * V.val * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val)
          = U.val * (A * (V.val * (V⁻¹ : (Matrix ι ι ℤ)ˣ).val) * B')
              * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by
            simp only [Matrix.mul_assoc]
        _ = U.val * (n • (1 : Matrix ι ι ℤ)) * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by
            rw [Units.mul_inv, Matrix.mul_one, hB']
        _ = n • (1 : Matrix ι ι ℤ) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
    have h2 := congrFun (congrFun h1 last) last
    rw [Matrix.diagonal_mul] at h2
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    exact ⟨_, h2.symm⟩
  refine ⟨part1, ?_⟩
  intro p hp
  by_contra hcon
  push_neg at hcon
  have hdiv : ∀ i j, (p : ℤ) ∣ B i j := by
    intro i j
    obtain ⟨k, v, hv⟩ := hcon j
    have h := congrFun hv (some i)
    simp [dualColumn, omittedDirection] at h
    exact ⟨v (some i), h⟩
  choose B'' hB'' using hdiv
  have hB : B = (p : ℤ) • (Matrix.of B'') := by
    ext i j
    rw [hB'' i j]
    simp
  have h3 : (p : ℤ) • (A * Matrix.of B'') = d last • (1 : Matrix ι ι ℤ) := by
    rw [← hAB, ← Matrix.mul_smul, ← hB]
  have h4 := congrFun (congrFun h3 last) last
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ d last := ⟨_, h4.symm⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h5 : A * Matrix.of B'' = m • (1 : Matrix ι ι ℤ) := by
    ext i j
    have h := congrFun (congrFun h3 i) j
    rw [hm] at h
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc] at h ⊢
    exact mul_left_cancel₀ hp0 h
  obtain ⟨c, hc⟩ := part1 _ _ h5
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h := hpos last
    rw [hm] at h
    simp at h
  have h6 : (p : ℤ) * c = 1 := by
    have h : m * ((p : ℤ) * c) = m * 1 := by
      calc m * ((p : ℤ) * c) = ((p : ℤ) * m) * c := by ring
        _ = d last * c := by rw [hm]
        _ = m := hc.symm
        _ = m * 1 := (mul_one m).symm
    exact mul_left_cancel₀ hm0 h
  have h7 : (p : ℤ) ∣ 1 := ⟨c, h6.symm⟩
  have h8 : p ∣ 1 := by exact_mod_cast h7
  exact hp.ne_one (Nat.dvd_one.mp h8)
