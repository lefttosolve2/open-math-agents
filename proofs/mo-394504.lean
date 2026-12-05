import OMAStatements.S_mo_394504
import Mathlib

/-!
Part 1: restriction to a dense submodule is injective since continuous maps into ℝ agreeing on a
dense set are equal, and surjective via `ContinuousLinearMap.extend` along the dense uniform
inclusion. Part 2: the span S of a dense set D is dense, so every functional on S is the
restriction of an ambient one (part 1); two ambient functionals agreeing on D are equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  have part1 : ∀ D : Submodule ℝ X, Dense (D : Set X) →
      Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
    intro D hD
    have _ : IsUniformAddGroup D := IsUniformAddGroup.comap D.subtype
    refine ⟨fun f g hfg => ?_, fun h => ?_⟩
    · have hfg' : Set.EqOn (f : X → ℝ) g (D : Set X) := fun x hx =>
        DFunLike.congr_fun hfg ⟨x, hx⟩
      exact DFunLike.coe_injective (Continuous.ext_on hD f.continuous g.continuous hfg')
    · refine ⟨h.extend D.subtypeL, ?_⟩
      ext x
      exact ContinuousLinearMap.extend_eq (e := D.subtypeL) h hD.denseRange_val
        (isUniformInducing_val (D : Set X)) x
  refine ⟨part1, ?_⟩
  intro D hD S value
  have hS : Dense (S : Set X) := hD.mono Submodule.subset_span
  obtain ⟨_, hsurj⟩ := part1 S hS
  refine ⟨fun f g hfg => ?_, ?_⟩
  · obtain ⟨F, rfl⟩ := hsurj f
    obtain ⟨G, rfl⟩ := hsurj g
    have hFG : F = G := DFunLike.coe_injective
      (Continuous.ext_on hD F.continuous G.continuous fun x hx => congrFun hfg ⟨x, hx⟩)
    rw [hFG]
  · ext v
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨F, rfl⟩ := hsurj f
      exact ⟨F, rfl⟩
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp S.subtypeL, rfl⟩
