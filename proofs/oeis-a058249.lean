import OMAStatements.S_oeis_a058249
import Mathlib

-- Problem: A058249: (smallest prime >= 2^n) - (largest prime <= 2^n).
-- Statement: lefttosolve PR #120147 by @speech115 (conditional on a Cramér-type gap bound).
-- OEIS A058249 author: Labos Elemer (Dec 05 2000); the Cramér remark is T. D. Noe's comment.
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- AI-assisted: this proof was written with Claude (Anthropic).
-- Idea: for n >= 2 the primes on either side of 2^n are consecutive, so the
-- hypothesis applies to that pair, and log p <= log (2^n) = n * log 2.

namespace OMA.P58249
open OMA.S_oeis_a058249

lemma not_prime_two_pow {n : ℕ} (hn : 2 ≤ n) : ¬ (2 ^ n).Prime := by
  intro hp
  have h2 : (2 : ℕ) ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h3 : (2 : ℕ) = 2 ^ n := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

lemma key (h : CramerBound) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    (gap n : ℝ) ≤ C * ((n : ℝ) * Real.log 2) ^ 2 := by
  obtain ⟨C, hC, P, hP⟩ := h
  obtain ⟨r, hrP, hr⟩ := Nat.exists_infinite_primes P
  refine ⟨C, hC, r + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hrx : r ≤ 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hnp := not_prime_two_pow hn2
  have hp : (lowerPrime (2 ^ n)).Prime := Nat.findGreatest_spec (P := Nat.Prime) hrx hr
  have hrp : r ≤ lowerPrime (2 ^ n) := Nat.le_findGreatest hrx hr
  have hpx : lowerPrime (2 ^ n) ≤ 2 ^ n := Nat.findGreatest_le _
  have hq := Nat.find_spec (Nat.exists_infinite_primes (2 ^ n))
  have hqx : 2 ^ n ≤ upperPrime (2 ^ n) := hq.1
  have hqp : (upperPrime (2 ^ n)).Prime := hq.2
  have hpne : lowerPrime (2 ^ n) ≠ 2 ^ n := fun e => hnp (e ▸ hp)
  have hqne : upperPrime (2 ^ n) ≠ 2 ^ n := fun e => hnp (e ▸ hqp)
  have hlt : lowerPrime (2 ^ n) < upperPrime (2 ^ n) := by omega
  have hcons : ∀ s : ℕ, lowerPrime (2 ^ n) < s → s < upperPrime (2 ^ n) → ¬ s.Prime := by
    intro s hs1 hs2 hs
    rcases le_total s (2 ^ n) with hle | hge
    · have : s ≤ lowerPrime (2 ^ n) := Nat.le_findGreatest hle hs
      omega
    · have : upperPrime (2 ^ n) ≤ s := Nat.find_min' _ ⟨hge, hs⟩
      omega
  have hb := hP _ _ (hrP.trans hrp) hp hqp hlt hcons
  have hp1 : (1 : ℝ) ≤ (lowerPrime (2 ^ n) : ℝ) := by exact_mod_cast hp.one_lt.le
  have hl0 : 0 ≤ Real.log (lowerPrime (2 ^ n) : ℝ) := Real.log_nonneg hp1
  have hl1 : Real.log (lowerPrime (2 ^ n) : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    have h1 : (lowerPrime (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpx
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow] at h2
  have hsq : Real.log (lowerPrime (2 ^ n) : ℝ) ^ 2 ≤ ((n : ℝ) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ hl0 hl1 2
  calc (gap n : ℝ) ≤ C * Real.log (lowerPrime (2 ^ n) : ℝ) ^ 2 := hb
    _ ≤ C * ((n : ℝ) * Real.log 2) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le

end OMA.P58249

theorem OMA.solution : type_of% @OMA.S_oeis_a058249.main := OMA.P58249.key
