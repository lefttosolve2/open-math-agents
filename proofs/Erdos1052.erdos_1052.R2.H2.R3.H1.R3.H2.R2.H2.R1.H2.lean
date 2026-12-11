import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H2
-- Credit: @quenzburn

open Finset

namespace T3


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

lemma one_le_v2 (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  have ho : Odd (p ^ n.factorization p) := (odd_mem n p hp).pow
  have he : 2 ∣ 1 + p ^ n.factorization p := by
    rw [← even_iff_two_dvd]; exact (odd_one.add_odd ho)
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 he

lemma v2_eq (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have h2 := congrArg (fun x => x.factorization 2) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne',
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, Finset.sum_apply'] at h2
  by_cases h2P : 2 ∈ n.primeFactors
  · rw [← sum_erase _ (a := 2)] at h2
    · omega
    · have ha : 1 ≤ n.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').1 (Nat.dvd_of_mem_primeFactors h2P)
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact Even.one_add (Nat.even_pow.2 ⟨even_two, by omega⟩)
  · rw [erase_eq_of_notMem h2P]; omega

open Finset

theorem mers_eq (q : ℕ) (h : ordCompl[2] (1 + q) = 1) :
    2 ^ ((1 + q).factorization 2) = 1 + q := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h, mul_one] at this
  exact this

theorem mers1 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) := by
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hk3 : 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hk3, ?_⟩
  have hq' : (2 ^ k - 1).Prime := by
    have : 2 ^ k - 1 = q := by omega
    rw [this]; exact hq
  exact (Nat.prime_of_pow_sub_one_prime (by omega) hq').2

theorem mod12 (j : ℕ) (hj : 1 ≤ j) : 4 ^ j % 12 = 4 := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [pow_succ, Nat.mul_mod, ih hn]

theorem mers2 (q a : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨hk3, hkp⟩ := mers1 q hq h3 h
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hodd : Odd k := hkp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hodd
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  refine ⟨by omega, ?_, ?_⟩
  · have hm := mod12 j (by omega)
    have : 2 ^ k = 2 * 4 ^ j := by
      rw [hj, pow_succ, mul_comm, pow_mul]; norm_num
    omega
  · intro hd
    have hmod : 2 ^ k ≡ 1 [MOD q] := by
      have : 2 ^ k = q + 1 := by omega
      rw [this]; exact (Nat.add_modEq_left)
    have h2a : 2 ^ a ≡ 2 ^ (a % k) [MOD q] := by
      conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul]
      have := (hmod.pow (a / k)).mul_right (2 ^ (a % k))
      simpa using this
    have hd2 : q ∣ 2 ^ (a % k) + 1 := by
      exact (Nat.ModEq.dvd_iff (h2a.add_right 1) (dvd_refl q)).mp hd
    have hlt : a % k < k := Nat.mod_lt _ (by omega)
    have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have := Nat.le_of_dvd (by positivity) hd2
    omega



end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2
  exact T3.mers2
