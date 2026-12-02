import FormalConjectures.ErdosProblems.«302»

open Filter Finset

namespace OMA

-- The upper half of [1,N] gives an exact, nonasymptotic lower bound.
theorem finite_half (f : ℕ → ℕ) (hf : ∀ N, Erdos302.IsMaxNoTripleCard N (f N))
    (N : ℕ) : N - N / 2 ≤ f N := by
  apply (hf N).2
  refine ⟨Ioc (N / 2) N, ?_, ?_, by simp⟩
  · intro a ha
    simp only [mem_Ioc, mem_Icc] at *
    omega
  · intro a ha b hb c hc _ _ _ h
    simp only [mem_Ioc] at ha hb hc
    have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    have hb0 : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hc0 : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
    have hbN : (b : ℚ) ≤ N := by exact_mod_cast hb.2
    have hcN : (c : ℚ) ≤ N := by exact_mod_cast hc.2
    have hN : (0 : ℚ) < N := lt_of_lt_of_le hb0 hbN
    have hNa : (N : ℚ) < 2 * a := by
      exact_mod_cast (show N < 2 * a by omega)
    have h1 : (1 : ℚ) / N ≤ (1 : ℚ) / b := one_div_le_one_div_of_le hb0 hbN
    have h2 : (1 : ℚ) / N ≤ (1 : ℚ) / c := one_div_le_one_div_of_le hc0 hcN
    have hsum : (2 : ℚ) / N ≤ (1 : ℚ) / b + (1 : ℚ) / c := by
      rw [show (2 : ℚ) / N = (1 : ℚ) / N + (1 : ℚ) / N by ring]
      exact add_le_add h1 h2
    have : (1 : ℚ) / a < 2 / N := (div_lt_div_iff₀ ha0 hN).2 (by simpa using hNa)
    linarith [h, hsum]

theorem solution : type_of% @_root_.Erdos302.erdos_302.variants.lower_half := by
  intro f hf ε hε
  apply Eventually.of_forall
  intro N
  have : (N : ℝ) ≤ 2 * (f N : ℝ) := by
    exact_mod_cast (show N ≤ 2 * f N by have := finite_half f hf N; omega)
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end OMA
