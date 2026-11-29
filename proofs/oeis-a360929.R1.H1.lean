import OMAReductions.R_oeis_a360929_R1
import Mathlib

/-!
`1446377` is odd, and for every prime `q` (necessarily `q ≤ 1202`, since `1203 * 1204 > 1446377`)
the number `1446377 - q (q + 1)` is not prime; this is checked in the kernel by trial division.
-/

namespace A360929Member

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

private def noRep (n : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => !(sieve q && sieve (n - q * (q + 1))) && noRep n q

private theorem noRep_spec (n B : ℕ) (h : noRep n B = true) (q : ℕ) (hq : q < B)
    (h1 : q.Prime) (h2 : (n - q * (q + 1)).Prime) : False := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [noRep, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    by_cases e : q = B
    · subst e
      rcases h.1 with h' | h'
      · rw [← sieve_spec] at h1; rw [h1] at h'; exact Bool.noConfusion h'
      · rw [← sieve_spec] at h2; rw [h2] at h'; exact Bool.noConfusion h'
    · exact ih h.2 (by omega)

set_option maxRecDepth 100000 in
private theorem checked : noRep 1446377 1203 = true := by decide +kernel

theorem none (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : 1446377 = p + q * (q + 1)) : False := by
  have hq' : q < 1203 := by
    by_contra hge
    have h1 : 1203 * (1203 + 1) ≤ q * (q + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpe : 1446377 - q * (q + 1) = p := by omega
  exact noRep_spec 1446377 1203 checked q hq' hq (hpe ▸ hp)

end A360929Member

theorem OMA.solution : OMA.R_oeis_a360929_R1.H1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, q, hp, hq, h⟩
  exact A360929Member.none p q hp hq h
