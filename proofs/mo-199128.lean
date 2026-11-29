import OMAStatements.S_mo_199128
import Mathlib

/-!
Yes. Take `π` to be the edge set of `K_4` on `4` points. It is linear, and `G_π` is the line
graph of `K_4`, the octahedron: each pair meets exactly the `4` pairs sharing one of its two
points. So `G_π` is `4`-regular, hence `col(G_π) = 5 > 4 ≥ ℓ(G_π)`.
-/

namespace OMA.P199128

open OMA.S_mo_199128

/-- The edge set of `K_4`. -/
def L4 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2

lemma lin : IsLinear L4 := by
  unfold IsLinear L4
  decide

lemma deg : ∀ v : L4, 4 ≤ (Finset.univ.filter fun w : L4 =>
    v ≠ w ∧ ((v : Finset (Fin 4)) ∩ w).Nonempty).card := by
  unfold L4
  decide

lemma col : ColGT (interGraph L4) 4 := by
  refine ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨{0, 1}, by unfold L4; decide⟩⟩, ?_⟩
  intro v _
  refine ⟨Finset.univ.filter fun w : L4 => v ≠ w ∧ ((v : Finset (Fin 4)) ∩ w).Nonempty,
    Finset.subset_univ _, deg v, ?_⟩
  intro w hw
  rw [Finset.mem_filter] at hw
  rw [interGraph, SimpleGraph.fromRel_adj]
  exact ⟨hw.2.1, Or.inl hw.2.2⟩

end OMA.P199128

open OMA.P199128 in
theorem OMA.solution : type_of% @OMA.S_mo_199128.main :=
  ⟨_, inferInstance, OMA.S_mo_199128.interGraph L4, 4, L4, lin, ⟨SimpleGraph.Iso.refl⟩, col⟩
