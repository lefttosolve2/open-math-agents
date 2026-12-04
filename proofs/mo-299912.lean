import OMAStatements.S_mo_299912
import Mathlib
open OMA.S_mo_299912
theorem OMA.solution : type_of% @OMA.S_mo_299912.main := by
  have c (K : Type) [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) : Nat.card (Points K) = Fintype.card K := by
    classical
    refine (Nat.card_congr ⟨fun t => if t = 1 then none else some ⟨(t^2-1, t*(t^2-1)), by ring⟩, fun p => p.elim 1 fun p => if p.1.1 = 0 then -1 else p.1.2 / p.1.1, fun t => ?_, fun p => ?_⟩).symm.trans Nat.card_eq_fintype_card
    · by_cases h : t = 1
      · simp [h]
      by_cases h' : t ^ 2 - 1 = 0
      · simp [h, h']
        have := mul_eq_zero.1 (show (t - 1) * (t + 1) = 0 by linear_combination h')
        have := sub_ne_zero.2 h
        linear_combination -(by tauto : t + 1 = 0)
      · simp [h, h']
    rcases p with _ | ⟨⟨x, y⟩, e⟩
    · simp
    by_cases hx : x = 0
    · subst hx
      obtain rfl : y = 0 := by simpa using e
      simp [show (-1 : K) ≠ 1 from fun h => h2 (by linear_combination -h)]
    have : (y / x) ^ 2 - 1 = x := by field_simp; linear_combination e
    have h1 : y / x ≠ 1 := fun h => hx (by rw [h] at this; linear_combination -this)
    simp [hx, h1, this]
  exact ⟨c, fun k K _ _ _ _ _ h => (c K h).trans Module.card_eq_pow_finrank⟩
