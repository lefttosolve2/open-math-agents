import OMAStatements.S_mo_369505
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨fun p => if p.natDegree = 0 then C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0, ?_, ?_, ?_⟩
  · intro p _
    show _ = 0 ∨ 0 < leadingCoeff _
    dsimp only
    split_ifs with h
    · right
      rw [leadingCoeff_C]
      positivity
    · left
      rfl
  · simp
  · intro p hp
    have hp' : p = 0 ∨ 0 < p.leadingCoeff := hp
    have hdeg : (p + 1).natDegree = p.natDegree := by
      rw [show (p + 1) = p + C 1 by simp, natDegree_add_C]
    simp only [hdeg]
    split_ifs with h
    · have hc : 0 ≤ p.coeff 0 := by
        rcases hp' with h0 | hpos
        · simp [h0]
        · have : p.leadingCoeff = p.coeff 0 := by
            rw [leadingCoeff, h]
          linarith
      have hco : (p + 1).coeff 0 = p.coeff 0 + 1 := by simp
      rw [hco, Int.toNat_add hc (by norm_num)]
      simp [pow_succ, mul_comm]
    · simp
