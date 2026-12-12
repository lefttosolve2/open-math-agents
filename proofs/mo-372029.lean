import OMAStatements.S_mo_372029
open Set UniformSpace OMA.S_mo_372029
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro S Z H _ _ _ _ _ _ _ _ _ _ D P B A jet lift W sectionJet off dense sub pair
  let R := ContinuousLinearMap.id ℂ S - lift.comp jet
  have zero (φ : S) : R φ ∈ jet.ker := by
    change jet (φ - lift (jet φ)) = 0
    rw [map_sub, sectionJet, sub_self]
  let J := W.comp (R.codRestrict jet.ker zero)
  have extend (g : H) : ∃ T, Represents D B T g := by
    refine ⟨(innerSL ℂ g).comp J, ?_⟩
    intro φ hφ
    obtain ⟨hz, hB⟩ := off φ hφ
    have eq : R.codRestrict jet.ker zero φ = ⟨φ, hz⟩ := by
      apply Subtype.ext
      change φ - lift (jet φ) = φ
      change jet φ = 0 at hz
      rw [hz, map_zero, sub_zero]
    change ⟪g, W (R.codRestrict jet.ker zero φ)⟫_ℂ = _
    rw [eq, hB]
  refine ⟨extend, ?_, ?_, ?_⟩
  · intro T U g h hg hh
    constructor
    · intro same
      have eq : ⇑(innerSL ℂ g) = ⇑(innerSL ℂ h) := by
        refine Continuous.ext_on dense (innerSL ℂ g).continuous (innerSL ℂ h).continuous ?_
        rintro _ ⟨φ, hφ, rfl⟩
        exact (hg φ hφ).symm.trans ((same hφ).trans (hh φ hφ))
      exact ext_inner_right ℂ (fun v => congrFun eq v)
    · rintro rfl φ hφ
      exact (hg φ hφ).trans (hh φ hφ).symm
  · rw [show {g | ∃ T, Represents D B T g} = univ from eq_univ_of_forall extend]
    exact isComplete_univ
  · let f : range P → H := Subtype.val
    have iso : Isometry f := isometry_subtype_coe
    let F := Completion.extension f
    have hF : Isometry F := iso.completion_extension
    have fix (u : range P) : F u = u.val := Completion.extension_coe iso.uniformContinuous u
    have sur : Function.Surjective F := by
      have incl : B '' D ⊆ range F := by
        intro y hy
        exact ⟨((⟨y, sub hy⟩ : range P) : Completion (range P)), fix ⟨y, sub hy⟩⟩
      intro y
      exact closure_minimal incl hF.isClosedEmbedding.isClosed_range (dense y)
    let e : Completion (range P) ≃ᵢ H := ⟨Equiv.ofBijective F ⟨hF.injective, sur⟩, hF⟩
    refine ⟨e, fix, ?_⟩
    intro a φ hφ
    change A a φ = ⟪F (⟨P a, a, rfl⟩ : range P), B φ⟫_ℂ
    rw [fix]
    exact pair a φ hφ
