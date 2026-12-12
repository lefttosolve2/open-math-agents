import OMAReductions.R_oeis_a355476_R1

/-!
After the first three terms, all terms are at least two. A repeated
term gives a product of two integers at least two, so each prime
is produced by applying the divisor count to a newly visited value.
The divisor count is prime exactly for a suitable prime power.
-/

namespace OMA.R_oeis_a355476_R1_H3_R1

open OMA.S_oeis_a355476

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 4 ≤ n →
    (a n = p ↔ ∃ q : ℕ, q.Prime ∧ a (n-1) = q^(p-1) ∧
      ∀ i : ℕ, 1 ≤ i → i < n-1 → a i ≠ a (n-1))

def H2 : Prop :=
  ∀ p n q : ℕ, p.Prime → q.Prime → p ≠ 2 → 4 ≤ n → a n = p →
    (∀ i : ℕ, 1 ≤ i → i < n → a i ≠ p) →
    a (n-1) = q^(p-1) →
    (∀ i : ℕ, 1 ≤ i → i < n-1 → a i ≠ a (n-1)) → q = 2

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1.H3 := by
  intro h1 h2 p n hp h2p hn hcur hfirst
  by_cases hn' : 4 ≤ n
  · obtain ⟨q,hq,hprev,hnew⟩ := (h1 p n hp hn').mp hcur
    rw [h2 p n q hp hq h2p hn' hcur hfirst hprev hnew] at hprev
    exact hprev
  · have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hs with rfl | rfl | rfl
    · exact (hp.ne_one (hcur.symm.trans (by decide : a 1 = 1))).elim
    · exact (hp.ne_one (hcur.symm.trans (by decide : a 2 = 1))).elim
    · exact (h2p (hcur.symm.trans (by decide : a 3 = 2))).elim

end OMA.R_oeis_a355476_R1_H3_R1
