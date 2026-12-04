import OMAStatements.S_arxiv_2406_06094
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hd hdl hUAV hAB
  have key : ∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n := by
    intro B' n h
    have hC : diagonal d * ((V⁻¹).val * B' * (U⁻¹).val) = n • (1 : Matrix ι ι ℤ) := by
      rw [← hUAV]
      calc U.val * A * V.val * ((V⁻¹).val * B' * (U⁻¹).val)
          = U.val * (A * B') * (U⁻¹).val := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc V.val, ← Matrix.mul_assoc]
            simp
        _ = n • (1 : Matrix ι ι ℤ) := by
            rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            simp
    have e := congrFun (congrFun hC last) last
    simp [diagonal_mul] at e
    exact ⟨_, e.symm⟩
  refine ⟨key, ?_⟩
  intro p hp
  by_contra hcon
  push Not at hcon
  have hdiv : ∀ i j, (p : ℤ) ∣ B i j := fun i j => by
    obtain ⟨k, v, hv⟩ := hcon j
    have e := congrFun hv (some i)
    simp [OMA.S_arxiv_2406_06094.dualColumn, OMA.S_arxiv_2406_06094.omittedDirection] at e
    exact ⟨v (some i), e⟩
  choose B' hB' using hdiv
  have hBe : B = (p : ℤ) • Matrix.of B' := by
    ext i j; simp [hB' i j]
  have h1 : (p : ℤ) • (A * Matrix.of B') = d last • (1 : Matrix ι ι ℤ) := by
    rw [← Matrix.mul_smul, ← hBe]; exact hAB
  have e := congrFun (congrFun h1 last) last
  simp at e
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ d last := ⟨_, e.symm⟩
  have h2 : A * Matrix.of B' = m • (1 : Matrix ι ι ℤ) := by
    have h3 : (p : ℤ) • (A * Matrix.of B') = (p : ℤ) • (m • (1 : Matrix ι ι ℤ)) := by
      rw [h1, hm, smul_smul]
    exact smul_right_injective _ (by exact_mod_cast hp.ne_zero) h3
  obtain ⟨c, hc⟩ := key _ _ h2
  have hm0 : m ≠ 0 := by
    rintro rfl; have := hd last; rw [hm] at this; simp at this
  rw [hm] at hc
  have hpc : (p : ℤ) * c = 1 := by
    have : m * ((p : ℤ) * c - 1) = 0 := by linear_combination -hc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hm0
    · linarith
  have : (p : ℤ) ∣ 1 := ⟨c, hpc.symm⟩
  have := Int.eq_one_of_dvd_one (by positivity) this
  exact hp.one_lt.ne' (by exact_mod_cast this)
