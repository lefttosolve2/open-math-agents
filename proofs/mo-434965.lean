import OMAStatements.S_mo_434965
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_mo_434965

open OMA.S_mo_434965

private lemma card_N : N = 7 := by
  unfold N
  rw [Nat.card_eq_fintype_card]
  decide

private lemma char7_two_ne_zero (K : Type*) [Field K] [CharP K 7] : (2 : K) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : K) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff K 7] at h1
  omega

private lemma char7_three_ne_zero (K : Type*) [Field K] [CharP K 7] : (3 : K) ≠ 0 := by
  intro h
  have h1 : ((3 : ℕ) : K) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff K 7] at h1
  omega

private lemma char7_seven_eq_zero (K : Type*) [Field K] [CharP K 7] : (7 : K) = 0 := by
  have h : ((7 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 7 7).mpr dvd_rfl
  simpa using h

end OMA.P_mo_434965

theorem OMA.solution : type_of% @OMA.S_mo_434965.main := by
  refine ⟨OMA.P_mo_434965.card_N, ?_⟩
  intro K _ _ i hi
  constructor
  · refine ⟨((1 : K), (3 : K)), ?_, OMA.P_mo_434965.char7_three_ne_zero K⟩
    have h7 := OMA.P_mo_434965.char7_seven_eq_zero K
    linear_combination h7
  · intro q _ hq2 heq
    have h2 := congrArg Prod.snd heq
    simp only [OMA.S_mo_434965.frob, OMA.S_mo_434965.mulI] at h2
    have hi7 : i ^ 7 = -i := by
      calc i ^ 7 = (i ^ 2) ^ 3 * i := by ring
        _ = (-1) ^ 3 * i := by rw [hi]
        _ = -i := by ring
    rw [mul_pow, hi7] at h2
    have hzero : (2 : K) * i * q.2 ^ 7 = 0 := by linear_combination -h2
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      norm_num at hi
    have h20 := OMA.P_mo_434965.char7_two_ne_zero K
    have hy7 : q.2 ^ 7 ≠ 0 := pow_ne_zero 7 hq2
    exact mul_ne_zero (mul_ne_zero h20 hi0) hy7 hzero
