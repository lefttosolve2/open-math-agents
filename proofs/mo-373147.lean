import OMAStatements.S_mo_373147
import Mathlib

open OMA.S_mo_373147

theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ := hn
    have h2 : (2 : ZMod (2 * m + 1)) * ((m : ZMod (2 * m + 1)) + 1) = 1 := by
      have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      push_cast at this
      linear_combination this
    let cv : Fin (2 * m + 1) → Fin (2 * m + 1) := fun i => i
    let ce : Fin (2 * m + 1) → Fin (2 * m + 1) → Fin (2 * m + 1) := fun i j =>
      (show ZMod (2 * m + 1) from ((show ZMod (2 * m + 1) from i) + (show ZMod (2 * m + 1) from j)) *
        ((m : ZMod (2 * m + 1)) + 1))
    refine ⟨cv, ce, fun i j => ?_, fun i j h => h, fun i j hij h => ?_, fun i j l hij hil hjl h => ?_⟩
    · show ((show ZMod (2 * m + 1) from i) + (show ZMod (2 * m + 1) from j)) * ((m : ZMod (2 * m + 1)) + 1) =
        ((show ZMod (2 * m + 1) from j) + (show ZMod (2 * m + 1) from i)) * ((m : ZMod (2 * m + 1)) + 1)
      ring
    · have h' : ((show ZMod (2 * m + 1) from i) + (show ZMod (2 * m + 1) from j)) *
          ((m : ZMod (2 * m + 1)) + 1) = (show ZMod (2 * m + 1) from i) := h
      apply hij
      have : (show ZMod (2 * m + 1) from i) = (show ZMod (2 * m + 1) from j) := by
        linear_combination (-(2 : ZMod (2 * m + 1))) * h' + ((show ZMod (2 * m + 1) from i) +
          (show ZMod (2 * m + 1) from j)) * h2
      exact this
    · have h' : ((show ZMod (2 * m + 1) from i) + (show ZMod (2 * m + 1) from j)) *
          ((m : ZMod (2 * m + 1)) + 1) =
          ((show ZMod (2 * m + 1) from i) + (show ZMod (2 * m + 1) from l)) *
          ((m : ZMod (2 * m + 1)) + 1) := h
      apply hjl
      have : (show ZMod (2 * m + 1) from j) = (show ZMod (2 * m + 1) from l) := by
        linear_combination (2 : ZMod (2 * m + 1)) * h' + ((show ZMod (2 * m + 1) from l) -
          (show ZMod (2 * m + 1) from j)) * h2
      exact this
  · obtain ⟨cv, ce, -, hcv, -, -⟩ := hk
    have hinj : Function.Injective cv := by
      intro a b hab
      by_contra h
      exact hcv a b h hab
    simpa using Fintype.card_le_of_injective cv hinj
