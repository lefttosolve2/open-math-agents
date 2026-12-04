import OMAStatements.S_mo_445443

namespace OMA.P_mo_445443

open OMA.S_mo_445443

theorem solution : ∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Set.Icc (0 : ℝ) 1 → Y) (g : Set.Icc (0 : ℝ) 1 → Z) (h : Y × Z → X),
    Topology.IsEmbedding f → Topology.IsEmbedding g → Topology.IsEmbedding h →
    Topology.IsEmbedding (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2)) ∧
    IsCompact (Set.range (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2))) := by
  intro X Y Z _ _ _ f g h hf hg hh
  have hemb : Topology.IsEmbedding
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2)) :=
    hh.comp (hf.prodMap hg)
  refine ⟨hemb, ?_⟩
  exact isCompact_range hemb.continuous

end OMA.P_mo_445443

theorem OMA.solution : type_of% @OMA.S_mo_445443.main := OMA.P_mo_445443.solution
