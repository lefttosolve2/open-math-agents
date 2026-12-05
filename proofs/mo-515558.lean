import OMAStatements.S_mo_515558
import Mathlib

/-!
Induction on the certificate. For a reflexivity certificate everything holds by definition. For
a single step, reversal flips the Boolean, which exchanges the two endpoints, and flipping twice
gives the Boolean back. For a chain, reversal reverses both parts and swaps them, so the claims
follow from the induction hypotheses; the gluing condition of the reversed chain is the original
one read backwards.
-/

theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  intro S V a A p
  induction p with
  | refl t => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | step l r σ c b => cases b <;> exact ⟨rfl, rfl, rfl, fun h => h⟩
  | chain p q ihp ihq =>
    obtain ⟨hp1, hp2, hp3, hp4⟩ := ihp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := ihq
    exact ⟨hq1, hp2, congrArg₂ OMA.S_mo_515558.Cert.chain hp3 hq3,
      fun h => ⟨hq4 h.2.1, hp4 h.1, (hq2.trans h.2.2.symm).trans hp1.symm⟩⟩
