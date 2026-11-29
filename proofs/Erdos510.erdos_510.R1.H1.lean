import OMAReductions.R_Erdos510_erdos_510_R1

/-! Proof of H1. -/

open Real Filter
open scoped Finset

private lemma chebyshev_eval_cos (q : ℚ) (hq1 : -1 ≤ q) (hq2 : q ≤ 1) :
    ∀ n : ℕ, (((Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q : ℚ) : ℝ) =
      Real.cos ((n : ℝ) * Real.arccos (q : ℝ)) := by
  have hcos : Real.cos (Real.arccos (q : ℝ)) = (q : ℝ) :=
    Real.cos_arccos (by exact_mod_cast hq1) (by exact_mod_cast hq2)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one, hcos]
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.T ℚ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℚ (m : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℚ (m : ℤ)
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h ⊢
        exact h
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      set θ := Real.arccos (q : ℝ)
      rw [← hcos]
      have hadd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
      have h1 : (((m + 1 : ℕ) : ℝ) * θ) + θ = (((m + 2 : ℕ) : ℝ) * θ) := by push_cast; ring
      have h2 : (((m + 1 : ℕ) : ℝ) * θ) - θ = ((m : ℝ) * θ) := by push_cast; ring
      rw [h1] at hadd
      rw [h2] at hsub
      linarith

theorem OMA.solution : OMA.R_Erdos510_erdos_510_R1.H1 := by
  rintro ⟨k, N₀, hk1, hmain⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (k : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨N₀, fun N hN A h0 hcard => ?_⟩⟩
  obtain ⟨q, hq1, hq2, hneg, hsq⟩ := hmain N hN A h0 hcard
  refine ⟨Real.arccos (q : ℝ), ?_⟩
  set sQ : ℚ := ∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q
  have hsum_eq : ∑ n ∈ A, Real.cos ((n : ℝ) * Real.arccos (q : ℝ)) = (sQ : ℝ) := by
    simp only [sQ, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact (chebyshev_eval_cos q hq1 hq2 n).symm
  rw [hsum_eq]
  have hs_neg : (sQ : ℝ) < 0 := by exact_mod_cast hneg
  have hsq_r : (N : ℝ) < ((k : ℝ) * (-(sQ : ℝ))) ^ 2 := by
    have hcast : ((N : ℚ) : ℝ) < (((k : ℚ) ^ 2 * sQ ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
    push_cast at hcast
    linarith
  have hsqrt_lt : Real.sqrt (N : ℝ) < (k : ℝ) * (-(sQ : ℝ)) := by
    have hnn : 0 ≤ (k : ℝ) * (-(sQ : ℝ)) := mul_nonneg (le_of_lt hk_pos) (by linarith)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hsq_r
  have hmul : -(1 / (k : ℝ)) * Real.sqrt (N : ℝ) = -(Real.sqrt (N : ℝ) / (k : ℝ)) := by ring
  rw [hmul]
  have hdiv : Real.sqrt (N : ℝ) / (k : ℝ) < -(sQ : ℝ) := by
    rw [div_lt_iff₀ hk_pos]
    linarith
  linarith
