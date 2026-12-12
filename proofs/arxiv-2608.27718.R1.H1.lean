import OMAReductions.R_arxiv_2608_27718_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2608_27718_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, hC⟩ := h k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hk
  have hinv : ((k : ℝ) + 1)⁻¹ ≤ ε := by
    rw [inv_le_iff_one_le_mul₀ hk1]; nlinarith
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  refine ⟨((C : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (OMA.S_arxiv_2608_27718.zeroFreeCount n : ℝ) with hxdef
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hpow : x ^ (k + 1) ≤ ((C : ℝ) + 1) * n := by
    have : x ^ (k + 1) ≤ (C : ℝ) * n := by rw [hxdef]; exact_mod_cast hC n hn
    nlinarith
  show x ≤ ((C : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ ε
  calc x = (x ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hx0 (by omega)).symm
    _ ≤ (((C : ℝ) + 1) * n) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = ((C : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ ((C : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hn1
        rw [hcast]; exact hinv
