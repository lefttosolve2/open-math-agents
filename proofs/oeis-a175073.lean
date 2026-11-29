import OMAStatements.S_oeis_a175073
import Mathlib

/-!
Proof of the conjecture in OEIS A175073. For r ≥ 3 let p be the largest prime below r.
Then r mod p < p < r, and r mod p ≠ 0: if p ∣ r then 2p ≤ r, and Bertrand's postulate
gives a prime q with p < q ≤ 2p ≤ r; q < r contradicts maximality of p, while q = r makes
r prime, so p = r, impossible. Hence the iteration strictly decreases while staying
positive, and must reach 1 or 2.
-/

namespace OMA.A175073Proof

open OMA.S_oeis_a175073

theorem step_lt_pos (r : ℕ) (hr : 3 ≤ r) : 0 < step r ∧ step r < r := by
  have hstep : step r = r % prevPrime r := if_pos hr
  have hpP : (prevPrime r).Prime := by
    unfold prevPrime
    exact Nat.findGreatest_spec (P := Nat.Prime) (m := 2) (by omega) Nat.prime_two
  have hple : prevPrime r ≤ r - 1 := Nat.findGreatest_le _
  have hp2 := hpP.two_le
  rw [hstep]
  refine ⟨?_, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
  rcases Nat.eq_zero_or_pos (r % prevPrime r) with h0 | h0
  · exfalso
    have hdvd : prevPrime r ∣ r := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · omega
    have h2p : 2 * prevPrime r ≤ r := by
      have := Nat.mul_le_mul_left (prevPrime r) hm2
      omega
    obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (prevPrime r) (by omega)
    rcases Nat.lt_or_ge q r with hqr | hqr
    · have : q ≤ prevPrime r := Nat.le_findGreatest (by omega) hq
      omega
    · have hqe : q = r := by omega
      subst hqe
      have := (Nat.prime_dvd_prime_iff_eq hpP hq).1 ⟨m, hm⟩
      omega
  · exact h0

theorem reach (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, step^[k] r = 1 ∨ step^[k] r = 2 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 3 with h | h
    · exact ⟨0, by simp; omega⟩
    · obtain ⟨h1, h2⟩ := step_lt_pos r h
      obtain ⟨k, hk⟩ := ih (step r) h2 h1
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end OMA.A175073Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a175073.main :=
  fun q hq => OMA.A175073Proof.reach q hq.one_lt.le
