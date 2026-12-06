import OMAStatements.S_mo_479885

-- Problem: mo-479885
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  intro X _ R
  classical
  have hmemE : ∀ r ∈ (R : Set (FreeGroup X)),
      FreeGroup.map Sum.inl r ∈ OMA.S_mo_479885.extendedRelators R :=
    fun r hr => Or.inl ⟨r, hr, rfl⟩
  have hψ : ∀ r ∈ (R : Set (FreeGroup X)),
      FreeGroup.lift (fun x : X => (PresentedGroup.of (Sum.inl x) :
        PresentedGroup (OMA.S_mo_479885.extendedRelators R))) r = 1 := by
    intro r hr
    have e : FreeGroup.lift (fun x : X => (PresentedGroup.of (Sum.inl x) :
        PresentedGroup (OMA.S_mo_479885.extendedRelators R))) =
        (PresentedGroup.mk (OMA.S_mo_479885.extendedRelators R)).comp (FreeGroup.map Sum.inl) := by
      apply FreeGroup.ext_hom
      intro x
      rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.map.of]
      rfl
    rw [e, MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem (hmemE r hr)
  let ψ : PresentedGroup (R : Set (FreeGroup X)) →*
      PresentedGroup (OMA.S_mo_479885.extendedRelators R) := PresentedGroup.toGroup hψ
  constructor
  · intro hab
    let f : X ⊕ Unit → Equiv.Perm (Option (PresentedGroup (R : Set (FreeGroup X)))) :=
      Sum.elim (fun x => MulAction.toPermHom (PresentedGroup (R : Set (FreeGroup X)))
        (Option (PresentedGroup (R : Set (FreeGroup X)))) (PresentedGroup.of x))
        (fun _ => Equiv.swap none (some 1))
    have hf : ∀ r ∈ OMA.S_mo_479885.extendedRelators R, FreeGroup.lift f r = 1 := by
      rintro r (⟨r₀, hr₀, rfl⟩ | ⟨r₀, hr₀, rfl⟩)
      · have e : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
            (MulAction.toPermHom (PresentedGroup (R : Set (FreeGroup X)))
              (Option (PresentedGroup (R : Set (FreeGroup X))))).comp
              (PresentedGroup.mk (R : Set (FreeGroup X))) := by
          apply FreeGroup.ext_hom
          intro x
          rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
          rfl
        have e2 := DFunLike.congr_fun e r₀
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr₀, map_one] at e2
        exact e2
      · exact ((Set.mem_empty_iff_false _).1 hr₀).elim
    let Φ : PresentedGroup (OMA.S_mo_479885.extendedRelators R) →*
        Equiv.Perm (Option (PresentedGroup (R : Set (FreeGroup X)))) := PresentedGroup.toGroup hf
    have hΦψ : Φ.comp ψ = MulAction.toPermHom (PresentedGroup (R : Set (FreeGroup X)))
        (Option (PresentedGroup (R : Set (FreeGroup X)))) := by
      apply PresentedGroup.ext
      intro x
      rw [MonoidHom.comp_apply]
      show Φ (PresentedGroup.toGroup hψ (PresentedGroup.of x)) = _
      rw [PresentedGroup.toGroup.of]
      show PresentedGroup.toGroup hf (PresentedGroup.of (Sum.inl x)) = _
      rw [PresentedGroup.toGroup.of]
      rfl
    have key : ∀ g : PresentedGroup (R : Set (FreeGroup X)), g = 1 := by
      intro g
      have hc := hab (ψ g) (PresentedGroup.of (Sum.inr ()))
      have hc2 := congrArg Φ hc
      rw [map_mul, map_mul] at hc2
      have hΦg : Φ (ψ g) = MulAction.toPermHom (PresentedGroup (R : Set (FreeGroup X)))
          (Option (PresentedGroup (R : Set (FreeGroup X)))) g := DFunLike.congr_fun hΦψ g
      have hΦt : Φ (PresentedGroup.of (Sum.inr ())) = Equiv.swap none (some 1) := by
        show PresentedGroup.toGroup hf (PresentedGroup.of (Sum.inr ())) = _
        rw [PresentedGroup.toGroup.of]
        rfl
      rw [hΦg, hΦt] at hc2
      have hc3 := congrArg
        (fun σ : Equiv.Perm (Option (PresentedGroup (R : Set (FreeGroup X)))) => σ none) hc2
      simpa using hc3
    exact ⟨fun g h => by rw [key g, key h]⟩
  · intro hsub
    have hinl : ∀ x : X, (PresentedGroup.of (Sum.inl x) :
        PresentedGroup (OMA.S_mo_479885.extendedRelators R)) = 1 := by
      intro x
      have h1 : (PresentedGroup.of x : PresentedGroup (R : Set (FreeGroup X))) = 1 :=
        Subsingleton.elim _ _
      have h2 : ψ (PresentedGroup.of x) = PresentedGroup.of (Sum.inl x) :=
        PresentedGroup.toGroup.of hψ
      rw [← h2, h1, map_one]
    have hgen : ∀ a : PresentedGroup (OMA.S_mo_479885.extendedRelators R),
        a ∈ Subgroup.zpowers (PresentedGroup.of (Sum.inr ()) :
          PresentedGroup (OMA.S_mo_479885.extendedRelators R)) := by
      apply PresentedGroup.generated_by
      rintro (x | u)
      · rw [hinl x]
        exact one_mem _
      · exact Subgroup.mem_zpowers _
    intro a b
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen b)
    rw [← zpow_add, ← zpow_add, add_comm]
