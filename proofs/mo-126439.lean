import OMAStatements.S_mo_126439
import Mathlib

def D126 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j : Fin 4 => i ≤ 1 ∧ i < j)

lemma nbr_inl126 {V : Type} (G : SimpleGraph V) (v : V) :
    (G ⊕g D126).neighborSet (Sum.inl v) = Sum.inl '' G.neighborSet v := by
  ext x
  cases x with
  | inl u => simp [SimpleGraph.mem_neighborSet]
  | inr i => simp [SimpleGraph.mem_neighborSet]

lemma nbr_inr126 {V : Type} (G : SimpleGraph V) (i : Fin 4) :
    (G ⊕g D126).neighborSet (Sum.inr i) = Sum.inr '' D126.neighborSet i := by
  ext x
  cases x with
  | inl u => simp [SimpleGraph.mem_neighborSet]
  | inr j => simp [SimpleGraph.mem_neighborSet]

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hG
  refine ⟨G ⊕g D126, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl v =>
      rw [nbr_inl126, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v
    | inr i =>
      rw [nbr_inr126, Set.ncard_image_of_injective _ Sum.inr_injective]
      have h1 : D126.neighborSet i ⊆ {i}ᶜ := by
        intro j hj
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        subst h
        rw [SimpleGraph.mem_neighborSet] at hj
        exact (SimpleGraph.Adj.ne hj) rfl
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      omega
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SimpleGraph.sum_adj_inr, D126, SimpleGraph.fromRel_adj] <;> decide
  · intro k C hC
    refine ⟨C.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.card_map _, ?_⟩
    intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    have hne : u' ≠ v' := by
      intro h; apply huv; rw [h]
    obtain ⟨w, hw⟩ := hC u' hu' v' hv' hne
    let f : G →g (G ⊕g D126) := ⟨Sum.inl, fun h => by simpa using h⟩
    refine ⟨w.map f, ?_⟩
    rw [SimpleGraph.Walk.length_map]
    exact hw
