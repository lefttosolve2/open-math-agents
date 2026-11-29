import OMAStatements.S_mo_277839
import Mathlib

-- Problem mo-277839 (Question 0): a strictly increasing sequence with a_1 not a power of 2 is not
-- pretty, so non-pretty sequences exist (e.g. a_n = n + 2).
-- Upstream: statements/mo-277839.lean (declaration OMA.S_mo_277839.main)
--
-- Proof (from a comment on the question): index 1 needs x^{a_1} ± 1 irreducible. For the minus
-- sign, 1 is a root, so irreducibility forces degree 1, i.e. a_1 = 1. For the plus sign, write
-- a_1 = 2^k q with q odd; if q ≥ 3 then x^{2^k} + 1 is a proper factor of x^{a_1} + 1 (odd q), and
-- a_1 = 0 gives the unit 2.

open Polynomial OMA.S_mo_277839

namespace MO277839

lemma red_plus (m : ℕ) (hm : ¬ ∃ k, m = 2 ^ k) : ¬ Irreducible (X ^ m + C (1 : ℚ)) := by
  intro hirr
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    apply hirr.not_isUnit
    rw [pow_zero, ← C_1, ← C_add]
    exact isUnit_C.mpr (by norm_num)
  obtain ⟨k, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hq1 : q ≠ 1 := fun h => hm ⟨k, by rw [h, mul_one]⟩
  have hq3 : 3 ≤ q := by obtain ⟨r, rfl⟩ := hq; omega
  have hdvd : (X ^ 2 ^ k + C (1 : ℚ)) ∣ X ^ (2 ^ k * q) + C 1 := by
    have := Odd.add_dvd_pow_add_pow (X ^ 2 ^ k : ℚ[X]) 1 hq
    rwa [one_pow, ← pow_mul, ← C_1] at this
  obtain ⟨g, hg⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_add_C] at this
    exact absurd this (by positivity)
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    have hd := congrArg natDegree hg
    rw [natDegree_mul_C hc.ne_zero, natDegree_X_pow_add_C, natDegree_X_pow_add_C] at hd
    have : 2 ^ k * 1 < 2 ^ k * q := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    omega

lemma red_minus (m : ℕ) (hm : m ≠ 1) : ¬ Irreducible (X ^ m + C (-1 : ℚ)) := by
  intro hirr
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    apply hirr.ne_zero
    rw [pow_zero, ← C_1, ← C_add]; simp
  have hroot : IsRoot (X ^ m + C (-1 : ℚ)) 1 := by simp
  have hdeg := degree_eq_one_of_irreducible_of_root hirr hroot
  rw [degree_X_pow_add_C hpos] at hdeg
  exact hm (by exact_mod_cast hdeg)

end MO277839

open MO277839 in
theorem OMA.solution : type_of% @OMA.S_mo_277839.main := by
  have gen : ∀ a : ℕ → ℕ, StrictMono a → (¬ ∃ k, a 1 = 2 ^ k) → ¬ IsPretty a := by
    intro a _ h1 h
    obtain ⟨s, hs, hirr⟩ := h 1 le_rfl
    have hp : signedPoly a 1 s = X ^ a 1 + C (s 0) := by simp [signedPoly]
    rw [hp] at hirr
    rcases hs 0 with h0 | h0 <;> rw [h0] at hirr
    · exact red_plus _ h1 hirr
    · exact red_minus _ (fun h => h1 ⟨0, by rw [h, pow_zero]⟩) hirr
  refine ⟨gen, fun n => n + 2, fun m n h => by simpa using h, gen _ (fun m n h => by simpa using h) ?_⟩
  rintro ⟨k, hk⟩
  have h3 : (3 : ℕ) = 2 ^ k := hk
  have : k < 2 := by
    by_contra hk2; push_neg at hk2
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk2; omega
  interval_cases k <;> simp at h3
