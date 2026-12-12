import OMAStatements.S_mse_279388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_279388.main := by
  refine ⟨ZMod 4, ZMod 2 × ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
  · rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  · rw [GaloisField.card (p := 2) (n := 2) (by norm_num)]
    norm_num
  · constructor
    intro e
    have h1 : e 2 = 2 := map_ofNat e 2
    have h2 : (2 : ZMod 2 × ZMod 2) = 0 := by decide
    have h3 : (2 : ZMod 4) = 0 := by
      apply e.injective
      rw [h1, h2, map_zero]
    exact absurd h3 (by decide)
  · constructor
    intro e
    have h1 : e 2 = 2 := map_ofNat e 2
    have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
    have h3 : (2 : ZMod 4) = 0 := by
      apply e.injective
      rw [h1, h2, map_zero]
    exact absurd h3 (by decide)
  · constructor
    intro e
    have h1 : e ((1, 0) * (0, 1)) = 0 := by
      rw [show ((1, 0) * (0, 1) : ZMod 2 × ZMod 2) = 0 by decide, map_zero]
    rw [map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · have h4 : ((1, 0) : ZMod 2 × ZMod 2) = 0 := e.injective (by rw [h, map_zero])
      exact absurd h4 (by decide)
    · have h4 : ((0, 1) : ZMod 2 × ZMod 2) = 0 := e.injective (by rw [h, map_zero])
      exact absurd h4 (by decide)
