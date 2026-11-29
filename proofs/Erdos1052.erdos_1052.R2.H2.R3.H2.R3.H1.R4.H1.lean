import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R4.H1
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

private lemma five_le_fact2 {q : ℕ} (h32 : 32 ∣ 1 + q) : 5 ≤ (1 + q).factorization 2 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have h25 : 2 ^ 5 ∣ 1 + q := by simpa using h32
  exact (padicValNat_dvd_iff_le (by omega)).mp h25

private lemma five_mul_subset_le {S F : Finset ℕ} (hsub : F ⊆ S)
    (h32 : ∀ q ∈ F, 32 ∣ 1 + q) :
    5 * F.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
  calc 5 * F.card = ∑ _q ∈ F, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ F, (1 + q).factorization 2 :=
      Finset.sum_le_sum (fun q hq => five_le_fact2 (h32 q hq))
    _ ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
      Finset.sum_le_sum_of_subset hsub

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

open Classical in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4.H1 := by
  intro c a S hc ha
  dsimp only
  intro _ hS hbal
  have hcons := val2_conservation c a S hc ha hS hbal
  refine ⟨hcons, ?_⟩
  have h5 : 5 * (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
      ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)).card ≤
      ∑ p ∈ S, (1 + p).factorization 2 := by
    refine five_mul_subset_le (Finset.filter_subset _ S) ?_
    intro q hq
    simp only [Finset.mem_filter] at hq
    exact hq.2.2.1
  omega
