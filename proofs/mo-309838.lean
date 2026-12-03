import OMAStatements.S_mo_309838
import Mathlib

-- Credit: @Oceanswave

/-!
Proof of Burnside's lemma (`mo-309838`): for a finite group `G` acting on `X`,
`∑ g : G, |Fix(g)| = |X / G| * |G|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309838.main := by
  intro G X _ _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
