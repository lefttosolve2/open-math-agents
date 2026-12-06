import OMAStatements.S_mo_217754
import Mathlib

/-!
# Proof of mo-217754: Sauer-Shelah lemma

Applies Pajor's lemma (`Finset.card_le_card_shatterer`) and bounds `F.shatterer` by the
disjoint union of `powersetCard k` over `k ≤ F.vcDim`.
-/

namespace OMA.P_mo_217754

theorem main_proof : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    F.card ≤ ∑ k ∈ Finset.Iic F.vcDim, n.choose k := by
  intro n F
  refine F.card_le_card_shatterer.trans ?_
  have hsub : F.shatterer ⊆
      (Finset.Iic F.vcDim).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro s hs
    rw [Finset.mem_biUnion]
    refine ⟨s.card, Finset.mem_Iic.mpr (by dsimp [Finset.vcDim]; exact Finset.le_sup hs), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ s, rfl⟩
  calc F.shatterer.card
      ≤ ((Finset.Iic F.vcDim).biUnion
          fun k => (Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim,
          ((Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.Iic F.vcDim, n.choose k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp

end OMA.P_mo_217754

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := OMA.P_mo_217754.main_proof
