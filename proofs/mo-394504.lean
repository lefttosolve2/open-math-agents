import OMAStatements.S_mo_394504
import Mathlib.Analysis.Normed.Operator.Extend

-- Problem: Effect of dualization of density
-- Upstream: formal-conjectures statements/mo-394504.lean:0 (declaration OMA.S_mo_394504.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  -- every continuous functional on a dense subspace extends to the whole space
  have key : ∀ D : Submodule ℝ X, Dense (D : Set X) → ∀ g : D →L[ℝ] ℝ,
      ∃ f : X →L[ℝ] ℝ, f.comp D.subtypeL = g := by
    intro D hD g
    have : IsUniformAddGroup D := D.toAddSubgroup.isUniformAddGroup
    have hd : DenseRange D.subtypeL := hD.denseRange_val
    have he : IsUniformInducing D.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
    refine ⟨g.extend D.subtypeL, ?_⟩
    ext x
    exact ContinuousLinearMap.extend_eq g hd he x
  refine ⟨fun D hD => ⟨?_, fun g => key D hD g⟩, ?_⟩
  · intro f g h
    have hfg : (f : X → ℝ) = g :=
      Continuous.ext_on hD f.continuous g.continuous
        (fun x hx => DFunLike.congr_fun h ⟨x, hx⟩)
    ext x
    exact congrFun hfg x
  · intro D hD S value
    refine ⟨?_, ?_⟩
    · intro f g h
      have hall : ∀ (x : X) (hx : x ∈ S), f ⟨x, hx⟩ = g ⟨x, hx⟩ := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact congrFun h ⟨x, hx⟩
        | zero => exact (map_zero f).trans (map_zero g).symm
        | add x y hx hy ihx ihy =>
          have e1 := map_add f ⟨x, hx⟩ ⟨y, hy⟩
          have e2 := map_add g ⟨x, hx⟩ ⟨y, hy⟩
          exact e1.trans ((congrArg₂ (· + ·) ihx ihy).trans e2.symm)
        | smul a x hx ihx =>
          have e1 := map_smul f a ⟨x, hx⟩
          have e2 := map_smul g a ⟨x, hx⟩
          exact e1.trans ((congrArg (a • ·) ihx).trans e2.symm)
      ext ⟨x, hx⟩
      exact hall x hx
    · ext φ
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨f, hf⟩ := key S (hD.mono Submodule.subset_span) g
        refine ⟨f, ?_⟩
        funext x
        exact DFunLike.congr_fun hf ⟨x.1, Submodule.subset_span x.2⟩
      · rintro ⟨f, rfl⟩
        exact ⟨f.comp S.subtypeL, rfl⟩
