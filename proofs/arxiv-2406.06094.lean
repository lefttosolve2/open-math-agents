import OMAStatements.S_arxiv_2406_06094

open OMA.S_arxiv_2406_06094
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hd_pos hd_dvd hSNF hAB
  set Uv : Matrix ι ι ℤ := U.val
  set Uinv : Matrix ι ι ℤ := (↑U⁻¹ : Matrix ι ι ℤ)
  set Vv : Matrix ι ι ℤ := V.val
  set Vinv : Matrix ι ι ℤ := (↑V⁻¹ : Matrix ι ι ℤ)
  have hUU : Uv * Uinv = 1 := Units.mul_inv U
  have hVV : Vv * Vinv = 1 := Units.mul_inv V
  have hdiag_mul : ∀ (M : Matrix ι ι ℤ) (n : ℤ), A * M = n • (1 : Matrix ι ι ℤ) →
      diagonal d * (Vinv * M * Uinv) = n • (1 : Matrix ι ι ℤ) := by
    intro M n hAM
    calc
      diagonal d * (Vinv * M * Uinv)
          = (Uv * A * Vv) * (Vinv * M * Uinv) := by rw [← hSNF]
      _ = Uv * A * (Vv * Vinv) * M * Uinv := by simp only [Matrix.mul_assoc]
      _ = Uv * (A * M) * Uinv := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uv * (n • (1 : Matrix ι ι ℤ)) * Uinv := by rw [hAM]
      _ = n • (Uv * Uinv) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = n • (1 : Matrix ι ι ℤ) := by rw [hUU]
  constructor
  · intro B' n hAB'
    have hD := hdiag_mul B' n hAB'
    have hent := congrArg (fun M : Matrix ι ι ℤ => M last last) hD
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
    exact ⟨(Vinv * B' * Uinv) last last, hent.symm⟩
  · intro p hp
    by_contra hall
    push_neg at hall
    have hp_dvd_B : ∀ i j : ι, (p : ℤ) ∣ B i j := by
      intro i j
      obtain ⟨k, v, hv⟩ := hall j
      have hent := congrFun hv (some i)
      simp only [Pi.sub_apply, Pi.smul_apply, dualColumn, omittedDirection, smul_eq_mul,
        mul_zero, sub_zero] at hent
      exact ⟨v (some i), hent⟩
    let C : Matrix ι ι ℤ := Matrix.of fun i j => Classical.choose (hp_dvd_B i j)
    have hBC : B = (p : ℤ) • C := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, C, Matrix.of_apply]
      exact Classical.choose_spec (hp_dvd_B i j)
    have hD := hdiag_mul B (d last) hAB
    have hent := congrArg (fun M : Matrix ι ι ℤ => M last last) hD
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
    have h1 : (Vinv * B * Uinv) last last = 1 := by
      have hd_ne : d last ≠ 0 := (hd_pos last).ne'
      exact mul_left_cancel₀ hd_ne (by simpa using hent)
    rw [hBC, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h1
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨(Vinv * C * Uinv) last last, h1.symm⟩
    have hp_dvd_nat : p ∣ 1 := Int.natCast_dvd_natCast.1 hdvd1
    exact hp.not_dvd_one hp_dvd_nat
