import OMAReductions.R_oeis_a307542_R1
import Mathlib

/-!
`63274 = 293 + 62981` with both summands prime, and no prime `q < 293` has `63274 - q` prime
(checked by trial division in the kernel). Finally `62981 < 293 ^ 2 = 85849`.
-/

namespace A307542Member

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

private def none (k : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => !(sieve q && sieve (k - q)) && none k q

private theorem none_spec (k n : ℕ) (h : none k n = true) (q : ℕ) (hq : q < n)
    (h1 : q.Prime) (h2 : (k - q).Prime) : False := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [none, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    by_cases e : q = n
    · subst e
      rcases h.1 with h' | h'
      · rw [← sieve_spec] at h1; rw [h1] at h'; exact Bool.noConfusion h'
      · rw [← sieve_spec] at h2; rw [h2] at h'; exact Bool.noConfusion h'
    · exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
private theorem checked : none 63274 293 = true := by decide +kernel

theorem least (q : ℕ) (h1 : q.Prime) (h2 : (63274 - q).Prime) : 293 ≤ q := by
  by_contra hlt
  exact none_spec 63274 293 checked q (by omega) h1 h2

end A307542Member

theorem OMA.solution : OMA.R_oeis_a307542_R1.H1 := by
  change 63274 ∈ OMA.S_oeis_a307542.S
  refine ⟨by decide, 293, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  intro q hq
  exact A307542Member.least q hq.1 hq.2
