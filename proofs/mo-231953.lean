import OMAStatements.S_mo_231953

open OMA.S_mo_231953
open Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231953.main) := by
  intro h
  let D := EuclideanSpace ℝ (Fin 0)
  let I := 𝓘(ℝ, D)
  have hd : ∀ a b : D, a = b := by
    intro a b
    ext i
    exact Fin.elim0 i
  letI : Subsingleton D := ⟨hd⟩
  letI : Unique D := ⟨⟨0⟩, fun a => hd a 0⟩
  let M : Type _ := PUnit
  let E : M → Type u_2 := fun _ => PUnit.{u_2 + 1}
  letI : ChartedSpace D M := ChartedSpace.ofDiscreteTopology
  letI : IsManifold I ∞ M := IsManifold.of_discreteTopology _
  letI : TopologicalSpace (TotalSpace D E) := ⊥
  letI : Subsingleton (TotalSpace D E) := by
    constructor
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    rfl
  let e : TotalSpace D E ≃ₜ M × D :=
    { toFun := fun z => (z.proj, 0)
      invFun := fun z => ⟨z.1, PUnit.unit⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let tr : Trivialization D (π D E) :=
    { toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := Set.univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  letI : FiberBundle D E :=
    { trivializationAtlas' := {tr}
      trivializationAt' := fun _ => tr
      mem_baseSet_trivializationAt' := fun _ => Set.mem_univ _
      trivialization_mem_atlas' := fun _ => Set.mem_singleton _
      totalSpaceMk_isInducing' := fun _ => IsInducing.of_subsingleton _ }
  letI : VectorBundle ℝ D E := {
    trivialization_linear' := by
      intro e' _
      constructor
      intro b hb
      exact ⟨fun _ _ => hd _ _, fun _ _ => hd _ _⟩
    continuousOn_coordChange' := by
      intros
      exact continuous_of_discreteTopology.continuousOn }
  letI : ContMDiffVectorBundle ∞ D E I := {
    contMDiffOn_coordChangeL := by
      intros
      exact contMDiff_of_discreteTopology.contMDiffOn }
  obtain ⟨iso, _⟩ := h 0 0 0 M E
  let U : Opens M := ⊤
  have h0 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) U :=
    contMDiffOn_const
  have h1 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)) U :=
    contMDiffOn_const
  let s : NeighborhoodSections I 0 U :=
    ⟨fun x => neighborhoodGerm I 0 h0 x.property,
      fun x => ⟨U, x.property, _, h0, fun y hy => rfl⟩⟩
  let t : NeighborhoodSections I 0 U :=
    ⟨fun x => neighborhoodGerm I 0 h1 x.property,
      fun x => ⟨U, x.property, _, h1, fun y hy => rfl⟩⟩
  have hj : iso U s = iso U t := by
    apply Subtype.ext
    funext x i
    apply ContinuousMultilinearMap.ext
    intro v
    exact hd _ _
  have heq := (iso U).injective hj
  let x : U := ⟨PUnit.unit, by simp [U]⟩
  have hx := congrArg (fun z : NeighborhoodSections I 0 U => z.val x) heq
  change Ideal.Quotient.mk _ 0 = Ideal.Quotient.mk _ 1 at hx
  rw [map_zero, map_one] at hx
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hx.symm
  have hb : (RingHom.ker (diagonalRestriction I x.val) ^ (0 + 1)).map
      (diagonalRestriction I x.val) = ⊥ := by
    rw [zero_add, pow_one, Ideal.map_eq_bot_iff_le_ker]
  rw [hb, Ideal.mem_bot] at hm
  exact one_ne_zero (congrArg Subtype.val hm)
