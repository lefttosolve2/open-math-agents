import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R1.H1.R3.H1
-- Credit: @Lexovian

private lemma odd_finset_prod (S : Finset ℕ) (h : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q T)).mul
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

private lemma fact2_pow (k : ℕ) : (2 ^ k).factorization 2 = k := by
  rw [Nat.factorization_def _ Nat.prime_two]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, padicValNat.mul (by positivity) (by norm_num),
      padicValNat.self (by norm_num), ih]

private lemma val2_conservation (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +
      ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  set u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hS1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hmem_odd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hpp, hpnd⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact hpp.eq_two_or_odd'.resolve_left hp2
  have hodd_rhs : Odd (c * ∏ p ∈ S, p) := hc.mul (odd_finset_prod S hmem_odd)
  have hrhs_ne : c * ∏ p ∈ S, p ≠ 0 := hodd_rhs.pos.ne'
  have hnot2 : ¬ 2 ∣ c * ∏ p ∈ S, p := fun h2 =>
    Nat.not_even_iff_odd.mpr hodd_rhs (even_iff_two_dvd.mpr h2)
  have hS_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hlhs : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu0 hS1, Finsupp.add_apply, hS_fac]
  have hrhs_eq : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  have hrhs : ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [hrhs_eq, Nat.factorization_mul (by positivity) hrhs_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero, fact2_pow (a + 1)]
  have hv := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [hlhs, hrhs] at hv
  exact hv

private lemma mod4_sum_bound (S : Finset ℕ) (hodd : ∀ p ∈ S, Odd p) :
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hq_odd : Odd q := hodd q (Finset.mem_insert_self q T)
    have hT_odd : ∀ p ∈ T, Odd p := fun p hp => hodd p (Finset.mem_insert_of_mem hp)
    have ihT := ih hT_odd
    rw [Finset.filter_insert, Finset.card_insert_of_notMem hq, Finset.sum_insert hq]
    obtain ⟨k, rfl⟩ := hq_odd
    split_ifs with hmod
    · have h4 : 2 ^ 2 ∣ 1 + (2 * k + 1) := by omega
      have hge2 : 2 ≤ (1 + (2 * k + 1)).factorization 2 := by
        rw [Nat.factorization_def _ Nat.prime_two]
        exact (padicValNat_dvd_iff_le (by omega)).mp h4
      have hnotf : 2 * k + 1 ∉ T.filter (fun p => p % 4 = 3) := fun hm =>
        hq (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnotf]
      omega
    · have h2 : 2 ^ 1 ∣ 1 + (2 * k + 1) := by omega
      have hge1 : 1 ≤ (1 + (2 * k + 1)).factorization 2 := by
        rw [Nat.factorization_def _ Nat.prime_two]
        exact (padicValNat_dvd_iff_le (by omega)).mp h2
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3.H1 := by
  intro c a S hc ha hS hbal
  have hcons := val2_conservation c a S hc ha hS hbal
  have hmem_odd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hpp, hpnd⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact hpp.eq_two_or_odd'.resolve_left hp2
  have hmb := mod4_sum_bound S hmem_odd
  omega
