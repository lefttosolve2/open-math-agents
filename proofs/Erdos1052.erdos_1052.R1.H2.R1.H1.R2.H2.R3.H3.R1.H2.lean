import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1
import Mathlib

-- Stage 2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1: from the unitary-perfect product
-- formula (prod_eq_two_mul, reductions/Erdos1052.erdos_1052.R1.lean, adammcarter) read off the
-- 2-adic balance, the parity-1 law, the support split and the mod 3 budget.

namespace E1052D4R52

-- Copied from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H3.lean (b-ionut-r).
lemma pow_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) : (p ^ e) % 4 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

lemma sq_pow_mod_four_of_odd {p : ℕ} (hodd : p % 2 = 1) (k : ℕ) : (p ^ (k + k)) % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : k + 1 + (k + 1) = (k + k) + 2 := by omega
    have hsq : (p * p) % 4 = 1 := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hp4 with h | h <;> rw [h]
    rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]

lemma v2_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcond : Even e ∨ p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hmod1 : (p ^ e) % 4 = 1 := by
    rcases hcond with ⟨k, rfl⟩ | hp4
    · exact sq_pow_mod_four_of_odd hodd k
    · exact pow_mod_four_of_one hp4 e
  have hne0 : 1 + p ^ e ≠ 0 := by omega
  have hdvd2 : 2 ∣ 1 + p ^ e := by omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp hdvd2
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
    fun h2 => hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h2)
  omega

-- Adapted from proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H2.lean (mhismail3, porting moose).
lemma mod3_count (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  classical
  have hd (p : ℕ) (h : p % 3 = 2 ∧ Odd (e p)) : 3 ∣ 1 + p ^ e p := by
    obtain ⟨hp, k, hk⟩ := h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod p, hp, hk, pow_succ, Nat.mul_mod,
      pow_mul, Nat.pow_mod (a := 2 ^ 2)]
    norm_num
  rw [Nat.factorization_prod (fun p hp => by positivity), Finsupp.finsetSum_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (hd p h)
  · exact Nat.zero_le _

lemma two_term {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
  have hpos : 1 ≤ n.factorization 2 :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using h2))
  apply Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hk, pow_succ]
  omega

end E1052D4R52

open E1052D4R52 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro n hn S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfact : ∀ q, q.Prime → q ≠ 2 → (2 * n).factorization q = n.factorization q := by
    intro q hq hq2
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) 2-adic balance
    have htot : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
        padicValNat 2 n + 1 := by
      have : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
          (2 * n).factorization 2 := by rw [hprod]
      rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply] at this
      rw [this, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
      ring
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 2) _
        (two_term h2)]
      exact htot
    · rw [Finset.erase_eq_of_notMem h2]
      exact htot
  · -- (b) parity-1 law
    intro p hp hcond
    have hp' := Finset.mem_erase.mp hp
    exact v2_eq_one (Nat.prime_of_mem_primeFactors hp'.2) hp'.1 hcond
  · -- (c) support
    intro p hp
    obtain ⟨hpp, hp2, hsq⟩ := (hS p).mp hp
    refine Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, ?_, hn0⟩⟩
    exact (dvd_pow_self p two_ne_zero).trans hsq
  · -- (d) exponent one off S
    intro p hp
    obtain ⟨hp1, hpS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp1
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    have h2 : ¬ 2 ≤ n.factorization p := by
      intro h
      exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  · -- (e) mod 3 budget
    have := mod3_count n.primeFactors n.factorization
    rw [hprod, hfact 3 Nat.prime_three (by norm_num)] at this
    exact this
