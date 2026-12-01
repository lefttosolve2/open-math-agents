import OMAStatements.S_arxiv_2212_06563
import Mathlib
open OMA.S_arxiv_2212_06563
private def g : SimpleGraph (Fin 5) where
  Adj u v := u + 1 = v ∨ v + 1 = u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩
private instance : DecidableRel g.Adj := fun u v => inferInstanceAs (Decidable (u + 1 = v ∨ v + 1 = u))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro h
  obtain ⟨f,hf⟩ := h (Fin 5) g (by unfold MadLt; decide +kernel)
  revert hf
  revert f
  unfold IsOddColoring
  decide +kernel
