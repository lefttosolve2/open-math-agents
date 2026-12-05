import OMAStatements.S_arxiv_2502_03310

open OMA.S_arxiv_2502_03310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let K := fixedSubgroup σ
  refine ⟨Quotient.map' σ (fun a b hab => ?_), Quotient.map' (fun x : K => (x : G)) (fun a b hab => ?_),
    fun g => rfl, ?_, fun g => rfl, ?_, ?_⟩
  · rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]; exact hH _ hab
  · rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [Subgroup.mem_subgroupOf] using hab
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g => show (QuotientGroup.mk (σ (σ g)) : G ⧸ H) = _; rw [hσ g]
  · intro p q hpq
    induction p using QuotientGroup.induction_on with
    | H a =>
    induction q using QuotientGroup.induction_on with
    | H b =>
    have := QuotientGroup.eq.mp hpq
    exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using this)
  · constructor
    · intro hR
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, h, rfl⟩
        exact H.mul_mem (H.inv_mem hh) (hH h hh)
      · rintro ⟨hx, g, rfl⟩
        have hfix := (Set.ext_iff.mp hR (QuotientGroup.mk g)).mpr
          (QuotientGroup.eq.mpr (by
            have := H.inv_mem hx
            simpa [coboundary] using this))
        obtain ⟨p, hp⟩ := hfix
        induction p using QuotientGroup.induction_on with
        | H k =>
        have hk : (k : G)⁻¹ * g ∈ H := QuotientGroup.eq.mp hp
        refine ⟨(k : G)⁻¹ * g, hk, ?_⟩
        have hσk : σ (k : G) = k := k.2
        simp only [coboundary, map_mul, map_inv, hσk]
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    · intro hC
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
      constructor
      · rintro ⟨p, hp⟩
        induction p using QuotientGroup.induction_on with
        | H k =>
        have hp' : (QuotientGroup.mk (k : G) : G ⧸ H) = QuotientGroup.mk g := hp
        show (QuotientGroup.mk (σ g) : G ⧸ H) = QuotientGroup.mk g
        have hg := QuotientGroup.eq.mp hp'
        apply QuotientGroup.eq.mpr
        have hσk : σ (k : G) = k := k.2
        have := hH _ hg
        rw [map_mul, map_inv, hσk] at this
        have := H.mul_mem (H.inv_mem hg) this
        simpa [mul_assoc] using H.inv_mem this
      · intro hq
        have hq' : (QuotientGroup.mk (σ g) : G ⧸ H) = QuotientGroup.mk g := hq
        have h1 := QuotientGroup.eq.mp hq'
        have hc : coboundary σ g ∈ H := by
          have := H.inv_mem h1
          simpa [coboundary] using this
        have : coboundary σ g ∈ coboundary σ '' (H : Set G) := by
          rw [hC]; exact ⟨hc, g, rfl⟩
        obtain ⟨h, hh, hhg⟩ := this
        simp only [coboundary] at hhg
        have hσh : σ h = h * g⁻¹ * σ g := by
          calc σ h = h * (h⁻¹ * σ h) := (mul_inv_cancel_left h (σ h)).symm
            _ = _ := by rw [hhg, mul_assoc]
        have hkfix : σ (g * h⁻¹) = g * h⁻¹ := by
          rw [map_mul, map_inv, hσh, mul_inv_rev, mul_inv_cancel_left, mul_inv_rev, inv_inv]
        refine ⟨QuotientGroup.mk (⟨g * h⁻¹, hkfix⟩ : K), ?_⟩
        show (QuotientGroup.mk (g * h⁻¹) : G ⧸ H) = QuotientGroup.mk g
        exact QuotientGroup.eq.mpr (by simpa using hh)
