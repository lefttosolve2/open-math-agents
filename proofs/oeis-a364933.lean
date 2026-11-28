import OMAStatements.S_oeis_a364933
import Mathlib


/-!
Proof of Granvik's formula. Write P(m) = prod_{p | m} (1 - p) (A023900). For m >= 1,
P(m) = 1 only for m = 1: a prime factor q >= 3 gives |P(m)| >= q - 1 >= 2, and m = 2^e gives
P(m) = -1. For k >= 1, P(k) = 1 - k only for prime k: |P(k)| = prod (p - 1) <= phi(k), and
phi(k) < k - 1 for composite k. So the k-th term of a(n) is 1 - k for a prime divisor k of n,
1 for k coprime to n with k not dividing n, and 0 otherwise, i.e. it equals
[k | n prime] (1 - k) + [gcd(n,k) = 1] - [k = 1]. Summing over 1 <= k <= n gives
omega(n) - sum p + phi(n) - 1.
-/

namespace OMA.P_oeis_a364933
open OMA.S_oeis_a364933 Finset

theorem natAbs_P (m : ℕ) : |A023900 m| = ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) := by
  unfold A023900
  rw [Finset.abs_prod, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  rw [abs_of_nonpos (by omega)]
  omega

theorem one_le_term (m : ℕ) : ∀ p ∈ m.primeFactors, 1 ≤ p - 1 := by
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

theorem P_eq_one (m : ℕ) (hm : 1 ≤ m) : A023900 m = 1 ↔ m = 1 := by
  constructor
  · intro h
    by_contra hne
    have hne' : m.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]; omega
    by_cases hodd : ∃ q ∈ m.primeFactors, q ≠ 2
    · obtain ⟨q, hq, hq2⟩ := hodd
      have hq3 : 3 ≤ q := by
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        have := (Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd 2
        omega
      have hle : q - 1 ≤ ∏ p ∈ m.primeFactors, (p - 1) :=
        Finset.single_le_prod' (one_le_term m) hq
      have h1 := natAbs_P m
      rw [h] at h1
      simp at h1
      have : ∏ p ∈ m.primeFactors, (p - 1) = 1 := by exact_mod_cast h1.symm
      omega
    · push_neg at hodd
      have hsub : m.primeFactors = {2} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        obtain ⟨q, hq⟩ := hne'
        exact ⟨hodd q hq ▸ hq, hodd⟩
      unfold A023900 at h
      rw [hsub] at h
      norm_num at h
  · rintro rfl; simp [A023900]

theorem P_eq_one_sub (k : ℕ) (hk : 1 ≤ k) : A023900 k = 1 - (k : ℤ) ↔ k.Prime := by
  constructor
  · intro h
    by_contra hnp
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have : k = 1 := by omega
      subst this
      simp [A023900] at h
    · have hphi : k.totient < k - 1 := by
        have h1 := Nat.totient_lt k (by omega)
        have h2' : k.totient ≠ k - 1 := fun he => hnp ((Nat.totient_eq_iff_prime (by omega)).mp he)
        omega
      have hprod : ∏ p ∈ k.primeFactors, (p - 1) ≤ k.totient := by
        have e := Nat.totient_mul_prod_primeFactors k
        have hd := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
        have hk0 : 0 < k := by omega
        by_contra hc
        push_neg at hc
        have : k.totient * ∏ p ∈ k.primeFactors, p < k * ∏ p ∈ k.primeFactors, (p - 1) := by
          calc k.totient * ∏ p ∈ k.primeFactors, p ≤ k.totient * k := Nat.mul_le_mul_left _ hd
            _ < (∏ p ∈ k.primeFactors, (p - 1)) * k := Nat.mul_lt_mul_of_pos_right hc hk0
            _ = k * ∏ p ∈ k.primeFactors, (p - 1) := by ring
        omega
      have h1 := natAbs_P k
      rw [h, abs_of_nonpos (by omega)] at h1
      have : ∏ p ∈ k.primeFactors, (p - 1) = k - 1 := by omega
      omega
  · intro hp
    simp [A023900, hp.primeFactors]

theorem term_eq (n k : ℕ) (hn : 1 ≤ n) (hk : k ∈ Icc 1 n) :
    (if A191904 n k = A191898 n k then A191898 n k else 0) =
      (if k ∈ n.primeFactors then 1 - (k : ℤ) else 0) + (if n.Coprime k then 1 else 0) -
        (if k = 1 then 1 else 0) := by
  rw [Finset.mem_Icc] at hk
  unfold A191904 A191898
  by_cases hd : k ∣ n
  · have hc : (1 - (k : ℤ) = A023900 k) ↔ k.Prime :=
      ⟨fun h => (P_eq_one_sub k hk.1).mp h.symm, fun h => ((P_eq_one_sub k hk.1).mpr h).symm⟩
    rw [if_pos hd, Nat.gcd_eq_right hd]
    by_cases hp : k.Prime
    · have hm : k ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have hnc : ¬ n.Coprime k := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]; exact not_not.mpr hd
      have hk1 : k ≠ 1 := hp.one_lt.ne'
      rw [if_pos (hc.mpr hp), if_pos hm, if_neg hnc, if_neg hk1, (P_eq_one_sub k hk.1).mpr hp]
      ring
    · have hm : k ∉ n.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
      rw [if_neg (fun h => hp (hc.mp h)), if_neg hm]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have hnc : ¬ n.Coprime k := by
          intro hc
          have := Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.mp hc) hd
          exact hk1 this
        rw [if_neg hnc, if_neg hk1]; ring
  · have hm : k ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
    have hk1 : k ≠ 1 := fun h => hd (h ▸ one_dvd n)
    have hc' : ((1 : ℤ) = A023900 (Nat.gcd n k)) ↔ n.Coprime k :=
      ⟨fun h => (P_eq_one _ (Nat.gcd_pos_of_pos_left _ (by omega))).mp h.symm,
        fun h => ((P_eq_one _ (Nat.gcd_pos_of_pos_left _ (by omega))).mpr h).symm⟩
    rw [if_neg hd, if_neg hm, if_neg hk1]
    by_cases hc : n.Coprime k
    · rw [if_pos (hc'.mpr hc), if_pos hc, ← hc'.mpr hc]; simp
    · rw [if_neg (fun h => hc (hc'.mp h)), if_neg hc]; simp

end OMA.P_oeis_a364933

open OMA.P_oeis_a364933 OMA.S_oeis_a364933 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a364933.main := by
  intro n hn
  unfold a
  rw [Finset.sum_congr rfl (fun k hk => term_eq n k hn hk)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs : n.primeFactors ⊆ Icc 1 n := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  have e1 : ∑ k ∈ Icc 1 n, (if k ∈ n.primeFactors then 1 - (k : ℤ) else 0) =
      ∑ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
  have e2 : ∑ k ∈ Icc 1 n, (if n.Coprime k then (1 : ℤ) else 0) = n.totient := by
    rw [Finset.sum_boole]
    have := Nat.filter_coprime_Ico_eq_totient n 1
    rw [show Finset.Ico 1 (1 + n) = Icc 1 n by ext x; simp; omega] at this
    exact_mod_cast this
  have e3 : ∑ k ∈ Icc 1 n, (if k = 1 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp; omega
  rw [e1, e2, e3, Finset.sum_sub_distrib]
  unfold A057859 A008472
  simp
  ring
