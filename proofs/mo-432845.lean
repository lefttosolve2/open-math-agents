import OMAStatements.S_mo_432845
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_432845

universe w

/-- The jointly surjective families: a Grothendieck topology (in Vistoli's sense) on `Type w`. -/
def jsTop : VTopology.{w} (Type w) where
  covers U := {𝒰 | ∀ y : U, ∃ (i : 𝒰.I) (x : 𝒰.obj i), 𝒰.hom i x = y}
  iso_mem := by
    intro U V f hf y
    exact ⟨PUnit.unit, inv f y, by simp⟩
  pullback_mem := by
    intro U V 𝒰 h𝒰 g
    refine ⟨fun i => pullback (𝒰.hom i) g, fun i => pullback.fst _ _, fun i => pullback.snd _ _,
      fun i => IsPullback.of_hasPullback _ _, ?_⟩
    intro v
    obtain ⟨i, x, hx⟩ := h𝒰 (g v)
    have : v ∈ Set.range (pullback.snd (𝒰.hom i) g) := by
      rw [Types.range_pullbackSnd]; exact ⟨x, hx⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨i, z, hz⟩
  comp_mem := by
    intro U 𝒰 h𝒰 𝒱 h𝒱 y
    obtain ⟨i, x, rfl⟩ := h𝒰 y
    obtain ⟨j, z, rfl⟩ := h𝒱 i x
    exact ⟨⟨i, j⟩, z, rfl⟩

/-- David Roberts' counterexample: in `Type w` with the jointly surjective topology, the covering of
`Bool` by its two points has no refinement by a singleton covering `∐ U_i ⟶ Bool`, since such a map is
surjective while a refinement would force it to factor through one point. -/
theorem counterexample : ¬ ∀ (C : Type (w+1)) [Category.{w} C] [HasCoproducts.{w} C]
    (T : VTopology C), Equivalent T.covers (singletonCovers T) := by
  intro H
  obtain ⟨H1, -⟩ := H (Type w) jsTop
  let 𝒰 : Fam (ULift.{w} Bool) :=
    ⟨ULift.{w} Bool, fun _ => PUnit.{w+1}, fun i => TypeCat.ofHom (fun _ => i)⟩
  obtain ⟨𝒱, ⟨𝒲, h𝒲, rfl⟩, hr⟩ := H1 (ULift.{w} Bool) 𝒰 (fun y => ⟨y, PUnit.unit, rfl⟩)
  obtain ⟨i, h, hh⟩ := hr PUnit.unit
  obtain ⟨j, x, hx⟩ := h𝒲 ⟨!i.down⟩
  have h1 := congrArg (fun φ => φ (Sigma.ι 𝒲.obj j x)) hh
  have h2 := congrArg (fun φ => φ x) (Sigma.ι_desc 𝒲.hom j)
  simp only [types_comp_apply] at h1 h2
  rw [h2, hx] at h1
  cases i with
  | up b => cases b <;> simp [𝒰] at h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432845.main) := counterexample
