import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3
import Mathlib

/-!
Unitary abundancy. For a unitary perfect n, ∏ (1 + p^e_p) = 2n (`sum_udiv_eq_prod` of reduction R1.H2.R1) and
n = ∏ p^e_p, so ∏ (1 + p^-e_p) = 2 in ℚ; splitting off p = 2 gives the identity. Since n is even
(`even_of_isUnitaryPerfect`, from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R2.H1, PR #52702 by
mijuny), 1 + 2^-v₂(n) ≤ 3/2, hence the odd product is at least 4/3.
-/

namespace E1052W48200H1

lemma even_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hfac_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

end E1052W48200H1

open E1052W48200H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := even_of_isUnitaryPerfect hn
  have hfac_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hself := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne'
  have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hall : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have := hne p hp
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      hbal, hself]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    push_cast
    field_simp
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem,
    hfac_eq] at hall
  refine ⟨ha1, hall, ?_⟩
  set P := ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have h2v : (2 : ℚ) ≤ 2 ^ padicValNat 2 n := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha1
  have hinv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2v
  have hinv0 : 0 ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  nlinarith
