import OMAReductions.R_oeis_a339599_R1
import Mathlib
-- Credit: @LordMike

/-! With `S = σ(k)` and `t = 2k - S > 0`: `t^2 = S`, `2k = t^2 + t`, and `2S < 3k` forces `t ≤ 2`. -/

lemma a339599_core (S K : ℤ) (hK : 0 < K) (hS : 2 * S < 3 * K) (h : (S - 2 * K) ^ 2 = S) :
    K = 1 ∨ K = 3 := by
  have hS0 : 0 ≤ S := by nlinarith [sq_nonneg (S - 2 * K)]
  set t := 2 * K - S with ht
  have htpos : 0 < t := by omega
  have hsq : t ^ 2 = S := by rw [ht]; nlinarith [h]
  have hK2 : 2 * K = t ^ 2 + t := by rw [hsq]; omega
  have hlt : t < 3 := by nlinarith
  interval_cases t <;> omega

theorem OMA.solution : OMA.R_oeis_a339599_R1.H1 := by
  intro k _ hs hq
  obtain ⟨hk, hq⟩ := hq
  have := a339599_core (ArithmeticFunction.sigma 1 k : ℤ) (k : ℤ) (by exact_mod_cast hk)
    (by exact_mod_cast hs) hq
  omega
