import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2
import Mathlib

-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H2.R2.lean
-- Source: reductions/Erdos1052.erdos_1052.R2.lean
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2

private theorem incoming {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (ha : 2 ≤ n.factorization q) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ q ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have divides : q ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right hd 2
  obtain ⟨r, hr, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp divides
  refine ⟨r, hr, ?_, h⟩
  intro eq
  subst q
  have power : r ∣ r ^ n.factorization r := dvd_pow_self _ (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left power).mpr h)

private theorem parity {r q e : ℕ} (hp : q.Prime) (odd : q ≠ 2)
    (h : q ∣ 1 + r ^ e) (he : Even e) : q % 4 = 1 := by
  letI : Fact q.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := he
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hk, pow_add, ← pow_two] at zero
  have sq : ((r : ZMod q) ^ k) ^ 2 = -1 := by
    rw [add_comm] at zero
    exact eq_neg_of_add_eq_zero_left zero
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two odd)
  omega

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    ∀ q ∈ R_even, ∀ r ∈ n.primeFactors, r ≠ q →
      q ∣ 1 + r ^ n.factorization r → Even (n.factorization r) → q % 4 = 1 → q ≤ P

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    ∀ q ∈ R_even, ∀ r ∈ n.primeFactors, r ≠ q →
      q ∣ 1 + r ^ n.factorization r → ¬ Even (n.factorization r) → q ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H1 := by
  rintro ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨max B C, fun n hn hS h3 ha hsq hv hcop hratio q hq => ?_⟩
  obtain ⟨hmem, hne, hlarge, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨r, hr, hd, hdiv⟩ := incoming hn hmem hlarge
  by_cases h : Even (n.factorization r)
  · have hmod := parity (Nat.prime_of_mem_primeFactors hmem) hne hdiv h
    exact le_max_of_le_left (hb n hn hS h3 ha hsq hv hcop hratio q hq r hr hd hdiv h hmod)
  · exact le_max_of_le_right (hc n hn hS h3 ha hsq hv hcop hratio q hq r hr hd hdiv h)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H1_R1
