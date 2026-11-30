import OMAStatements.S_mo_285993

-- Problem: About the eigenvectors of a matrix related to a Cayley graph
-- Upstream: formal-conjectures statements/mo-285993.lean:0 (declaration OMA.S_mo_285993.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_285993.main := by
  classical
  intro G V _ _ _ _ _ ρ hρ rep
  dsimp only
  set χ := ρ.character
  set θ := OMA.S_mo_285993.phi G χ
  have hθ : ∀ x : G, θ x = ∑ g : G, χ g := fun x =>
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ (fun _ => rfl)
  have hsum_conj : ∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * χ (rep K) =
      ∑ g : G, χ g := by
    rw [← Finset.sum_fiberwise Finset.univ ConjClasses.mk χ]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = K),
        χ g = χ (rep K) := by
      intro g hg
      have hmk : ConjClasses.mk g = ConjClasses.mk (rep K : G) := by
        rw [(Finset.mem_filter.mp hg).2, ConjClasses.mem_carrier_iff_mk_eq.mp (rep K).2]
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
      rw [← hc]
      exact (ρ.char_conj g c).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Fintype.card_subtype]
    congr 1
    ext g
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  have hV_nontriv : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hbot : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v
      simp [Subsingleton.elim v 0]
    exact bot_ne_top hbot
  have hχ1 : χ 1 ≠ 0 := by
    change ρ.character 1 ≠ 0
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
  refine ⟨fun h0 => hχ1 (congrFun h0 1), ?_, ?_⟩
  · have hdiv : ∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * χ (rep K) / χ 1 =
        (∑ g : G, χ g) / χ 1 := by
      rw [← Finset.sum_div, hsum_conj]
    rw [hdiv]
    let P : V →ₗ[ℂ] V := ∑ g : G, ρ g
    have hρP : ∀ h : G, ∀ v : V, ρ h (P v) = P v := by
      intro h v
      simp only [P, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      change (ρ h * ρ g) v = ρ (h * g) v
      rw [map_mul]
    let W : Subrepresentation ρ :=
      { toSubmodule := LinearMap.range P
        apply_mem_toSubmodule := fun h _ ⟨v, hv⟩ => ⟨v, by rw [← hv, hρP]⟩ }
    ext x
    rw [hθ x, Pi.smul_apply, smul_eq_mul]
    rcases IsSimpleOrder.eq_bot_or_eq_top W with hW | hW
    · have hP0 : P = 0 := LinearMap.range_eq_bot.mp (congrArg Subrepresentation.toSubmodule hW)
      have hsum0 : ∑ g : G, χ g = 0 := by
        change ∑ g : G, LinearMap.trace ℂ V (ρ g) = 0
        rw [← map_sum, show (∑ g : G, ρ g) = P from rfl, hP0, map_zero]
      simp [hsum0]
    · have hPtop : LinearMap.range P = ⊤ := congrArg Subrepresentation.toSubmodule hW
      have hρx : ρ x = 1 := by
        ext w
        obtain ⟨v, hv⟩ : w ∈ LinearMap.range P := hPtop.symm ▸ Submodule.mem_top
        rw [← hv, hρP]
        rfl
      have hχx : χ x = χ 1 := by
        change LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ V (ρ 1)
        rw [hρx, ρ.map_one]
      rw [hχx, div_mul_cancel₀ _ hχ1]
  · intro g h
    simp only [hθ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hG]
