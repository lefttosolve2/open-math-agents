import OMAStatements.S_mo_126439

/-!
# Proof of MathOverflow 126439

Given any finite simple graph `G` on `V` of maximum degree at most `d ≥ 3`, we take `H` on
`V ⊕ Fin 4` to be the disjoint union of `G` (on `Sum.inl`) and the 4-vertex diamond graph
`K₄ \ {(2, 3)}` (on `Sum.inr`). Every vertex in the diamond has degree at most `3 ≤ d`, vertices
`Sum.inr 0` and `Sum.inr 1` form two triangles `(0, 1, 2)` and `(0, 1, 3)` sharing an edge,
and embedding any `k`-power clique `C ⊆ V` via `Sum.inl` preserves all walk lengths.
-/

namespace OMA.P_mo_126439

private def diamondAdj (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)

private lemma diamondAdj_symm : Std.Symm diamondAdj :=
  ⟨by
    rintro i j ⟨h1, h2, h3⟩
    exact ⟨h1.symm, fun ⟨hi, hj⟩ => h3 ⟨hj, hi⟩, fun ⟨hi, hj⟩ => h2 ⟨hj, hi⟩⟩⟩

private lemma diamondAdj_loopless : Std.Irrefl diamondAdj :=
  ⟨fun _ h => h.1 rfl⟩

private def augGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 4) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr i, .inr j => diamondAdj i j
    | _, _ => False
  symm := ⟨by
    rintro (u | i) (v | j) h
    · exact G.symm.symm _ _ h
    · exact False.elim h
    · exact False.elim h
    · exact diamondAdj_symm.symm _ _ h⟩
  loopless := by
    refine ⟨fun x h => ?_⟩
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr i => exact diamondAdj_loopless.irrefl i h

end OMA.P_mo_126439

open OMA.P_mo_126439 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd3 hdeg
  let H : SimpleGraph (V ⊕ Fin 4) := augGraph G
  refine ⟨H, ?_, ?_, ?_⟩
  · rintro (u | i)
    · have heq : H.neighborSet (Sum.inl u) = Sum.inl '' G.neighborSet u := by
        ext (v | j)
        · simp [H, augGraph, SimpleGraph.mem_neighborSet]
        · simp [H, augGraph, SimpleGraph.mem_neighborSet]
      rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hdeg u
    · have hsub : H.neighborSet (Sum.inr i) ⊆
          Sum.inr '' ((Finset.univ.erase i : Finset (Fin 4)) : Set (Fin 4)) := by
        rintro (v | j) hv
        · simp [H, augGraph, SimpleGraph.mem_neighborSet] at hv
        · refine ⟨j, ?_, rfl⟩
          simp only [H, augGraph, SimpleGraph.mem_neighborSet, diamondAdj] at hv
          simp [hv.1.symm]
      have hle : (H.neighborSet (Sum.inr i)).ncard ≤
          (Sum.inr '' ((Finset.univ.erase i : Finset (Fin 4)) : Set (Fin 4))).ncard :=
        Set.ncard_le_ncard hsub ((Finset.univ.erase i).finite_toSet.image Sum.inr)
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
        Finset.card_erase_of_mem (Finset.mem_univ i)] at hle
      have h4 : (Finset.univ : Finset (Fin 4)).card - 1 = 3 := by decide
      omega
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [H, augGraph, diamondAdj]
  · intro k C hC
    refine ⟨C.map Function.Embedding.inl, Finset.card_map _, ?_⟩
    intro u' hu' v' hv' hne
    rcases Finset.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hv' with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (congrArg Sum.inl h)
    obtain ⟨w, hw⟩ := hC u hu v hv huv
    let f : G →g H := ⟨Function.Embedding.inl, fun hxy => hxy⟩
    exact ⟨w.map f, (Walk.length_map f w).symm ▸ hw⟩
