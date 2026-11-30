import OMAStatements.S_arxiv_2101_01879
import Mathlib

open OMA.S_arxiv_2101_01879

namespace OMA.P_arxiv_2101_01879
open Finset

lemma den_sum_dvd (S : Finset ℕ) : (∑ q ∈ S, (1 : ℚ) / q).den ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    refine (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul ?_ ih)
    rw [one_div, Rat.inv_natCast_den]
    split_ifs with h
    · exact one_dvd _
    · exact dvd_rfl

lemma zeta_eq (k : ℕ) (hk : 1 ≤ k) (he : Even k) :
    riemannZeta (1 - k) / 2 = ((-bernoulli k / (2 * k) : ℚ) : ℂ) := by
  have h1 : (1 - (k : ℂ)) = -((k - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [h1, riemannZeta_neg_nat_eq_bernoulli, Nat.sub_add_cancel hk]
  have ho : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  rw [ho.neg_one_pow]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast [Nat.cast_sub hk]
  rw [sub_add_cancel]
  field_simp

end OMA.P_arxiv_2101_01879

open OMA.P_arxiv_2101_01879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879.main := by
  intro p hp k hk4 he hpk hpk'
  refine ⟨-bernoulli k / (2 * k), ?_, zeta_eq k (by omega) he⟩
  obtain ⟨j, hj⟩ := he
  have hkj : k = 2 * j := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
  rw [← hkj] at hz
  set S := (Finset.range (k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ k) with hS
  have hT : ¬ p ∣ (∑ q ∈ S, (1 : ℚ) / q).den := by
    intro h
    have h2 := h.trans (den_sum_dvd S)
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
    rw [hS, Finset.mem_filter] at hq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).1 hpq
    subst this
    exact hpk hq.2.2
  have hB : bernoulli k = z - ∑ q ∈ S, (1 : ℚ) / q := by
    rw [hz]; ring
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpk (by simp)
  intro hd
  have hd2 : (-bernoulli k / (2 * k)).den ∣ (∑ q ∈ S, (1 : ℚ) / q).den * (2 * k) := by
    have e : -bernoulli k / (2 * k) = ((∑ q ∈ S, (1 : ℚ) / q) + ((-z : ℤ) : ℚ)) *
        (((2 * k : ℕ) : ℚ))⁻¹ := by
      rw [hB]; push_cast; ring
    rw [e]
    refine (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ?_ ?_)
    · refine (Rat.add_den_dvd _ _).trans ?_
      simp
    · rw [Rat.inv_natCast_den]
      split_ifs <;> simp
  have := hd.trans hd2
  rcases (Nat.Prime.dvd_mul hp).1 this with h | h
  · exact hT h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · exact hpk' h
