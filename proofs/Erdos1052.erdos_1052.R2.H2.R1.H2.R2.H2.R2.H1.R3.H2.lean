import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R2.H1.R3.H2
-- Credit: @quenzburn

open Finset

namespace T3

lemma mod3 (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  have key : ∀ k, (1 + p ^ k) % 3 = (1 + (p % 3) ^ k % 3) % 3 := by
    intro k; rw [Nat.add_mod, Nat.pow_mod]
  have h4 : ∀ k, 4 ^ k % 3 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, key, hp, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, h4]
  · rintro (hp | ⟨hp, k, rfl⟩) <;> rw [Nat.dvd_iff_mod_eq_zero, key, hp]
    · simp
    · rw [← two_mul, pow_mul]; norm_num [h4]

lemma card_mod3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply', card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).1 ((mod3 p (e p)).1 h)
  · exact Nat.zero_le _

lemma prod_pf_pow (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

lemma pf_prod (t : Finset ℕ) (e : ℕ → ℕ) (ht : ∀ p ∈ t, p.Prime ∧ e p ≠ 0) :
    (∏ p ∈ t, p ^ e p).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ e p ≠ 0 := fun p hp => ht p (mem_insert_of_mem hp)
    have hA := ht a (mem_insert_self a s)
    rw [prod_insert ha, Nat.primeFactors_mul, Nat.primeFactors_prime_pow hA.2 hA.1, ih hs]
    · rfl
    · exact pow_ne_zero _ hA.1.ne_zero
    · exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero

lemma cop_prod (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hd : Disjoint s t) : Nat.Coprime (∏ p ∈ s, p ^ e p) (∏ q ∈ t, q ^ e q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.coprime_pow_primes _ _ (hs p hp) (ht q hq) (fun h => disjoint_left.1 hd hp (h ▸ hq))

lemma odd_mem (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : Odd p :=
  (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (ne_of_mem_erase hp)

open Finset
end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R3.H2
  exact T3.card_mod3
