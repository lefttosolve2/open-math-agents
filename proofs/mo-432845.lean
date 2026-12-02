import OMAStatements.S_mo_432845

-- Problem: Grothendieck topology vs its singleton topology (MathOverflow 432845)
-- Upstream: formal-conjectures statements/mo-432845.lean (declaration OMA.S_mo_432845.main)
-- Disproof (David Roberts' comment): in `Type u`, jointly surjective families form a topology.
-- The covering of `ULift Bool` by its two points has no singleton refinement: a map
-- `∐ W_j → U` factoring through a point has one-point image, but the `W_j` cover `U`.

namespace OMA.P432845

open CategoryTheory CategoryTheory.Limits OMA.S_mo_432845

universe u

/-- Jointly surjective families. -/
def JS {U : Type u} (𝒰 : Fam U) : Prop := ∀ x : U, ∃ (i : 𝒰.I) (y : 𝒰.obj i), 𝒰.hom i y = x

noncomputable def T : VTopology (Type u) where
  covers U := {𝒰 | JS 𝒰}
  iso_mem := by
    intro U V f hf x
    refine ⟨PUnit.unit, inv f x, ?_⟩
    show f (inv f x) = x
    rw [← types_comp_apply (inv f) f, IsIso.inv_hom_id, types_id_apply]
  pullback_mem := by
    intro U V 𝒰 h𝒰 g
    refine ⟨fun i => pullback (𝒰.hom i) g, fun i => pullback.fst _ _, fun i => pullback.snd _ _,
      fun i => IsPullback.of_hasPullback _ _, ?_⟩
    intro v
    obtain ⟨i, y, hy⟩ := h𝒰 (g v)
    refine ⟨i, (Types.pullbackIsoPullback (𝒰.hom i) g).inv ⟨(y, v), hy⟩, ?_⟩
    show pullback.snd (𝒰.hom i) g ((Types.pullbackIsoPullback (𝒰.hom i) g).inv ⟨(y, v), hy⟩) = v
    simp
  comp_mem := by
    intro U 𝒰 h𝒰 𝒱 h𝒱 x
    obtain ⟨i, y, hy⟩ := h𝒰 x
    obtain ⟨j, z, hz⟩ := h𝒱 i y
    refine ⟨⟨i, j⟩, z, ?_⟩
    show ((𝒱 i).hom j ≫ 𝒰.hom i) z = x
    rw [types_comp_apply, hz, hy]

/-- The covering of `ULift Bool` by its two points. -/
noncomputable def two : Fam (ULift.{u} Bool) :=
  ⟨ULift.{u} Bool, fun _ => PUnit.{u+1}, fun b => TypeCat.ofHom (fun _ => b)⟩

theorem two_JS : JS two.{u} := fun x => ⟨x, PUnit.unit, rfl⟩

end OMA.P432845

open OMA.P432845 OMA.S_mo_432845 CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432845.main) := by
  intro h
  obtain ⟨𝒱, ⟨𝒲, h𝒲, rfl⟩, href⟩ := (h (Type _) T).1 (ULift Bool) two two_JS
  obtain ⟨b, hh, hfac⟩ := href PUnit.unit
  obtain ⟨j, w, hw⟩ := h𝒲 (ULift.up (!b.down))
  have e : 𝒲.hom j = Sigma.ι 𝒲.obj j ≫ hh ≫ two.hom b := by
    rw [hfac, Sigma.ι_desc]
  rw [e, types_comp_apply, types_comp_apply] at hw
  have : two.hom b (hh (Sigma.ι 𝒲.obj j w)) = b := rfl
  rw [this] at hw
  cases b with
  | up b => cases b <;> simp at hw
