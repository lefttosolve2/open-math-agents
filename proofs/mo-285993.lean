import OMAStatements.S_mo_285993

open scoped BigOperators Classical MonoidAlgebra

private theorem sum_by_classes {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (rep : (K : ConjClasses G) → K.carrier) :
    (∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * ρ.character (rep K)) =
      ∑ g : G, ρ.character g := by
  classical
  let e : (Σ K : ConjClasses G, K.carrier) ≃ G := {
    toFun p := p.2.val
    invFun g := ⟨ConjClasses.mk g, ⟨g, ConjClasses.mem_carrier_mk⟩⟩
    left_inv := by
      rintro ⟨K, g, hg⟩
      cases ConjClasses.mem_carrier_iff_mk_eq.mp hg
      rfl
    right_inv := fun _ => rfl }
  rw [← e.sum_comp ρ.character, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro K _
  have hc (g : K.carrier) : ρ.character g = ρ.character (rep K) := by
    obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp g.property).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp (rep K).property).symm))
    rw [← ht, ρ.char_conj]
  simp [e, hc, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_285993.main := by
  classical
  intro G V _ _ _ _ _ ρ hρ rep
  change ρ.character ≠ 0 ∧ _ ∧ _
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hχ : ρ.character 1 ≠ 0 := by
    rw [ρ.char_one, Nat.cast_ne_zero]
    exact (Module.finrank_pos : 0 < Module.finrank ℂ V).ne'
  have hconst (g : G) : OMA.S_mo_285993.phi G ρ.character g = ∑ t : G, ρ.character t := by
    change (∑ t : G, ρ.character (t⁻¹ * g)) = _
    exact ((Equiv.inv G).trans (Equiv.mulRight g)).sum_comp ρ.character
  -- Translations on either side merely permute the summands.
  let A : Module.End ℂ V := ∑ t : G, ρ t
  have hleft (g : G) : ρ g * A = A := by
    dsimp [A]
    simp_rw [Finset.mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) ρ
  have hright (g : G) : A * ρ g = A := by
    dsimp [A]
    simp_rw [Finset.sum_mul, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) ρ
  let B : Representation.IntertwiningMap ρ ρ :=
    ⟨A, fun g => (hright g).trans (hleft g).symm⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 B
  have ha : A = c • (1 : Module.End ℂ V) := by
    exact (congrArg Representation.IntertwiningMap.toLinearMap hc).symm
  have htrace : LinearMap.trace ℂ V A = ∑ t : G, ρ.character t := by
    simp [A, Representation.character]
  have hs : ∑ t : G, ρ.character t = c * ρ.character 1 := by
    rw [← htrace, ha, map_smul, smul_eq_mul, Representation.character, ρ.map_one]
  refine ⟨fun he => hχ (by simpa using congrFun he 1), ?_, ?_⟩
  · funext g
    rw [hconst]
    change (∑ t : G, ρ.character t) =
      (∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * ρ.character (rep K) /
        ρ.character 1) * ρ.character g
    have hscalar : (∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) *
        ρ.character (rep K) / ρ.character 1) = c := by
      rw [← Finset.sum_div, sum_by_classes ρ rep, hs, mul_div_cancel_right₀ _ hχ]
    rw [hscalar]
    have hmul : c • ρ g = A := by
      simpa [ha, Algebra.mul_smul_comm] using hleft g
    simpa [Representation.character, smul_eq_mul, htrace] using
      (congrArg (LinearMap.trace ℂ V) hmul).symm
  · intro g h
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
