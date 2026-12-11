import OMAStatements.S_mo_434965
import Mathlib

open OMA.S_mo_434965

private lemma ne_of_lt7 {K : Type*} [Field K] [CharP K 7] (n : ℕ) (h0 : 0 < n) (h7 : n < 7) :
    (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K 7]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_434965.main := by
  refine ⟨?_, fun K _ _ i hi => ⟨?_, fun q hq hy => ?_⟩⟩
  · rw [N, Nat.card_eq_fintype_card]
    decide
  · refine ⟨(1, 3), ?_, ?_⟩
    · grind
    · grind
  · intro h
    have h2 := congrArg Prod.snd h
    simp only [frob, mulI] at h2
    have hi7 : i ^ 7 = -i := by grind
    have : (2 : K) * i * q.2 ^ 7 = 0 := by grind
    have h2ne := ne_of_lt7 (K := K) 2 (by norm_num) (by norm_num)
    have hi0 : i ≠ 0 := by grind
    rcases mul_eq_zero.1 this with h | h
    · grind
    · grind
