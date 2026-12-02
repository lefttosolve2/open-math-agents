import OMAStatements.S_mo_422806
import Mathlib

/-!
Proof of mo-422806: `q ↦ thresholdBelief belief s (p ∩ q)` is monotone because every belief
operator is, so the Knaster–Tarski least fixed point on the complete lattice `Set W` works.
-/

open OMA.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro W A _ belief hmono s _ _ p
  let F : Set W →o Set W :=
    ⟨fun q => thresholdBelief belief s (p ∩ q), fun q q' h w hw => by
      obtain ⟨S, hS, hb⟩ := hw
      exact ⟨S, hS, fun a ha => hmono a (Set.inter_subset_inter_right p h) (hb a ha)⟩⟩
  exact ⟨F.lfp, F.map_lfp.symm⟩
