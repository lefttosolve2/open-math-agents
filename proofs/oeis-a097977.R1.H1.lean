import OMAReductions.R_oeis_a097977_R1

namespace OMA.P_oeis_a097977_R1_H1

open Finset OMA.R_oeis_a097977_R1

private lemma prod_primes_ne_zero (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p (hs_p p hp)).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨(Nat.prime_iff.mp ha_p).squarefree, ih hs_p⟩

private lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Nat.primeFactors_mul ha_p.ne_zero (prod_primes_ne_zero s hs_p),
      ha_p.primeFactors, ih hs_p]
    ext x
    simp

private lemma witness_ok (n p : ℕ) (s : Finset ℕ)
    (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime) (heq : p + n = ∏ q ∈ s, q) (hcard : s.card = n) :
    ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n := by
  refine ⟨p, hp, ?_, ?_⟩
  · rw [heq]
    exact squarefree_prod_primes s hs
  · rw [heq, primeFactors_prod_primes s hs, hcard]

private lemma prove_H1 : H1 := by
  intro n h1 h6
  interval_cases n
  · refine witness_ok 1 2 {3} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_singleton] at hq; subst hq; norm_num
  · refine witness_ok 2 13 {3, 5} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  · refine witness_ok 3 67 {2, 5, 7} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · refine witness_ok 4 1151 {3, 5, 7, 11} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · refine witness_ok 5 9277 {2, 3, 7, 13, 17} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · refine witness_ok 6 1616609 {5, 7, 11, 13, 17, 19} (by norm_num) ?_ (by decide) (by decide)
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.P_oeis_a097977_R1_H1

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 :=
  OMA.P_oeis_a097977_R1_H1.prove_H1
