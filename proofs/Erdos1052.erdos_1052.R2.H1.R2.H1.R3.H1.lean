import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1

Using `sum_udiv_of_isUnitaryPerfect`, `sum_udiv_eq_prod`, `prod_primeFactors_pow_self`,
`support_bound`, and `unique_squarefree_completion` from `OMA.R_Erdos1052_erdos_1052_R2`:
1. Every `q ∈ R` is an odd prime (`3 ≤ q`) with `2 ≤ n.factorization q`, so `c` is odd.
2. Splitting `n.primeFactors` into `{2}`, `R`, `S` yields `u * ∏_S (1 + p) = (2 * b) * ∏_S p`.
3. `support_bound` places `S ⊆ Icc 3 u` and `unique_squarefree_completion` proves `T = S`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R3H1

open OMA.R_Erdos1052_erdos_1052_R2

private lemma odd_prod_of_odd {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ x ∈ s, Odd (f x)) :
    Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using odd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  intro hS4
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hRpr : ∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hqpf, hq2, hqne1⟩ := Finset.mem_filter.mp hq
    have hqprime := Nat.prime_of_mem_primeFactors hqpf
    have h2le := hqprime.two_le
    have hpos := hqprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqpf)
    exact ⟨hqprime, by omega, by omega⟩
  have hodd : Odd c := odd_prod_of_odd fun q hq =>
    ((hRpr q hq).1.odd_of_ne_two (Finset.mem_filter.mp hq).2.1).pow
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    have h1 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
        (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum]
    exact h2dvdS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _))
  have ha1 : 1 ≤ n.factorization 2 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ S.card ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr h2pow_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = u * (∏ p ∈ S, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hprod_rhs : 2 * n = (2 * b) * (∏ p ∈ S, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1]
    dsimp only [b, c]
    ring
  have hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) := by
    rw [← hprod_lhs, ← hprod_rhs, hsum]
  have hu0 : 0 < u := Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by omega)
  have hsprops : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hSsub : S ⊆ Finset.Icc 3 u := support_bound hu0 hsprops hbal
  have huniq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S :=
    fun T hT hTbal => unique_squarefree_completion hu0.ne' hT hsprops hTbal hbal
  exact ⟨hodd, hRpr, hbal, hSsub, huniq⟩

end ProofR2H1R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H1 :=
  ProofR2H1R2H1R3H1.h1
