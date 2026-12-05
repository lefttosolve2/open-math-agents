import OMAStatements.S_arxiv_2406_06094

namespace OMA.P_arxiv_2406_06094
open OMA.S_arxiv_2406_06094 Matrix

theorem solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (last : ι),
    (∀ i, 0 < d i) → (∀ i, d i ∣ d last) →
    U.val * A * V.val = diagonal d →
    A * B = d last • (1 : Matrix ι ι ℤ) →
    (∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n) ∧
    (∀ p : ℕ, p.Prime → ∃ j : ι, ∀ k : ℤ, ¬ ∃ v : Option ι → ℤ,
      dualColumn B j - k • omittedDirection = (p : ℤ) • v) := by
  intro ι _ _ A B U V d last hd_pos _ hSNF hAB
  have hdiv : ∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n := by
    intro B' n hB'
    let C : Matrix ι ι ℤ := V⁻¹.val * B' * U⁻¹.val
    have hdiagC : diagonal d * C = n • (1 : Matrix ι ι ℤ) := by
      calc diagonal d * C
          = (U.val * A * V.val) * (V⁻¹.val * B' * U⁻¹.val) := by rw [hSNF]
        _ = U.val * A * (V.val * V⁻¹.val) * B' * U⁻¹.val := by simp only [Matrix.mul_assoc]
        _ = U.val * (A * B') * U⁻¹.val := by
            have hV : V.val * V⁻¹.val = 1 := V.val_inv
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U.val * (n • (1 : Matrix ι ι ℤ)) * U⁻¹.val := by rw [hB']
        _ = n • (U.val * U⁻¹.val) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = n • (1 : Matrix ι ι ℤ) := by
            have hU : U.val * U⁻¹.val = 1 := U.val_inv
            rw [hU]
    have hentry := congrArg (fun M : Matrix ι ι ℤ => M last last) hdiagC
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
    exact ⟨C last last, hentry.symm⟩
  refine ⟨hdiv, fun p hp => ?_⟩
  by_contra hall
  push Not at hall
  have hp_dvd : ∀ i j : ι, (p : ℤ) ∣ B i j := by
    intro i j
    obtain ⟨k, v, hv⟩ := hall j
    have hi := congrFun hv (some i)
    simp only [Pi.sub_apply, Pi.smul_apply, dualColumn, omittedDirection, smul_eq_mul,
      mul_zero, sub_zero] at hi
    exact ⟨v (some i), hi⟩
  choose B'_fun hB' using hp_dvd
  let B' : Matrix ι ι ℤ := Matrix.of B'_fun
  have hB_eq : B = (p : ℤ) • B' := by
    ext i j
    simp [B', hB' i j]
  have hAB' : (p : ℤ) • (A * B') = d last • (1 : Matrix ι ι ℤ) := by
    rw [← Matrix.mul_smul, ← hB_eq, hAB]
  have hp_dvd_d : (p : ℤ) ∣ d last := by
    have hentry := congrArg (fun M : Matrix ι ι ℤ => M last last) hAB'
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
    exact ⟨(A * B') last last, hentry.symm⟩
  obtain ⟨q, hq⟩ := hp_dvd_d
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hAB'q : A * B' = q • (1 : Matrix ι ι ℤ) := by
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℤ => M i j) hAB'
    simp only [Matrix.smul_apply, smul_eq_mul, hq] at hij ⊢
    exact mul_left_cancel₀ hp_ne (by linarith)
  have hd_dvd_q : d last ∣ q := hdiv B' q hAB'q
  obtain ⟨r, hr⟩ := hd_dvd_q
  have h1 : d last * (1 : ℤ) = d last * ((p : ℤ) * r) := by
    calc d last * 1 = d last := mul_one _
      _ = (p : ℤ) * q := hq
      _ = (p : ℤ) * (d last * r) := by rw [hr]
      _ = d last * ((p : ℤ) * r) := by ring
  have hpr : (p : ℤ) * r = 1 := (mul_left_cancel₀ (ne_of_gt (hd_pos last)) h1).symm
  have hp1 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hr_pos : 1 ≤ r := by nlinarith
  nlinarith

end OMA.P_arxiv_2406_06094

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := OMA.P_arxiv_2406_06094.solution
