import OMAStatements.S_mo_354622
import Mathlib

/-! The point M = E 0 has two presentations Γ \ G / H with H = G and Γ trivial:
one with G = Circle (dimension 1) and one with G = Unit (dimension 0, with the
single chart onto E 0). A multiplicative diffeomorphism Circle → Unit would be
injective, but Circle has the two distinct elements 1 and -1. -/

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_354622.main := by
  let mk : ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [CompactSpace G] (d : ℕ) [ChartedSpace (OMA.S_mo_354622.E d) G]
      [IsManifold 𝓘(ℝ, OMA.S_mo_354622.E d) ∞ G] [LieGroup 𝓘(ℝ, OMA.S_mo_354622.E d) ∞ G],
      OMA.S_mo_354622.ModelPresentation 0 (OMA.S_mo_354622.E 0) :=
    fun G _ _ _ _ _ d _ _ _ =>
      have hs : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
      { G := G
        dim := d
        H := ⊤
        Γ := ⊥
        compactH := by rw [Subgroup.coe_top]; exact isCompact_univ
        discreteGamma := inferInstance
        simplyConnected := inferInstance
        freeGamma := fun γ _ _ => Subtype.ext (Subgroup.mem_bot.mp γ.2)
        identify :=
          { toFun := fun _ => 0
            invFun := fun _ => OMA.S_mo_354622.doubleQuotientMk (⊤ : Subgroup G) ⊥ 1
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _
            continuous_toFun := continuous_const
            continuous_invFun := continuous_const }
        smoothProjection := by
          convert contMDiff_const (c := (0 : OMA.S_mo_354622.E 0)) using 1
          exact funext fun _ => Subsingleton.elim _ _ }
  let hU : Unit ≃ₜ OMA.S_mo_354622.E 0 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let cs : ChartedSpace (OMA.S_mo_354622.E 0) Unit :=
    hU.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have hg : HasGroupoid Unit (contDiffGroupoid ∞ 𝓘(ℝ, OMA.S_mo_354622.E 0)) :=
    hU.toOpenPartialHomeomorph.singleton_hasGroupoid rfl _
  have hm : IsManifold 𝓘(ℝ, OMA.S_mo_354622.E 0) ∞ Unit := IsManifold.mk' _ _ _
  have hl : LieGroup 𝓘(ℝ, OMA.S_mo_354622.E 0) ∞ Unit :=
    { hm with
      contMDiff_mul := by
        convert contMDiff_const (c := ()) using 1
      contMDiff_inv := by
        convert contMDiff_const (c := ()) using 1 }
  refine ⟨0, OMA.S_mo_354622.E 0, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, mk Circle 1, mk Unit 0, ?_⟩
  intro h
  obtain ⟨f, -⟩ := h
  have h1 : (1 : Circle) = -1 := f.toEquiv.injective
    ((show ∀ a b : Unit, a = b from fun _ _ => rfl) _ _)
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2
