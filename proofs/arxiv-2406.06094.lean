import OMAStatements.S_arxiv_2406_06094

open OMA.S_arxiv_2406_06094 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hd hdl hUAV hAB
  have part1 : ∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n := by
    intro B' n h
    set M := (V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val
    have hDM : diagonal d * M = n • (1 : Matrix ι ι ℤ) := by
      rw [← hUAV]
      simp only [M]
      calc U.val * A * V.val * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val)
          = U.val * (A * (V.val * (V⁻¹ : (Matrix ι ι ℤ)ˣ).val) * B') *
              (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by noncomm_ring
        _ = U.val * (A * B') * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by
            rw [Units.mul_inv, Matrix.mul_one]
        _ = n • (1 : Matrix ι ι ℤ) := by
            rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
    have := congrFun (congrFun hDM last) last
    rw [diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact ⟨M last last, this.symm⟩
  refine ⟨part1, fun p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  -- every entry of B is divisible by p
  have hdiv : ∀ i j, (p : ℤ) ∣ B i j := by
    intro i j
    obtain ⟨k, v, hv⟩ := hcon j
    have := congrFun hv (some i)
    simp only [Pi.sub_apply, Pi.smul_apply, dualColumn, omittedDirection, smul_eq_mul,
      mul_zero, sub_zero] at this
    exact ⟨v (some i), this⟩
  choose C hC using hdiv
  have hB : B = (p : ℤ) • Matrix.of C := by
    ext i j; simp [hC i j]
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hdpos := hd last
  -- p divides d last
  have hpd : (p : ℤ) ∣ d last := by
    have := congrFun (congrFun hAB last) last
    rw [hB, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one] at this
    exact ⟨_, this.symm⟩
  obtain ⟨e, he⟩ := hpd
  have hAC : A * Matrix.of C = e • (1 : Matrix ι ι ℤ) := by
    have h1 : (p : ℤ) • (A * Matrix.of C) = (p : ℤ) • (e • (1 : Matrix ι ι ℤ)) := by
      rw [← Matrix.mul_smul, ← hB, hAB, he, smul_smul]
    exact smul_right_injective _ (by omega) h1
  have hdiv2 := part1 _ e hAC
  have hepos : 0 < e := by nlinarith
  have hle := Int.le_of_dvd hepos hdiv2
  nlinarith
