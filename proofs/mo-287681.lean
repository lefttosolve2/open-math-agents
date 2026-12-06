import OMAStatements.S_mo_287681

namespace OMA.X_mo_287681

open OMA.S_mo_287681 Set

lemma holDomain_univ : holDomain (Set.univ : Set ℂ) := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  intro K _ hK
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : hull (Set.univ : Set ℂ) {g | DifferentiableOn ℂ g Set.univ} K =
        ⋂ g ∈ {g : ℂ → ℂ | DifferentiableOn ℂ g Set.univ},
          ⋂ r ∈ {r : ℝ | ∀ w ∈ K, ‖g w‖ ≤ r}, {z | ‖g z‖ ≤ r} := by
      ext z
      simp [hull]
    rw [e]
    refine isClosed_biInter fun g hg => isClosed_biInter fun r _ => ?_
    have hgc : Continuous g := by
      have hg' : DifferentiableOn ℂ g Set.univ := hg
      exact (differentiableOn_univ.mp hg').continuous
    exact isClosed_le (continuous_norm.comp hgc) continuous_const
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
    intro z hz
    have h1 := hz.2 (fun w => w) (differentiable_id.differentiableOn) R (fun w hw => hR w hw)
    simpa using h1

end OMA.X_mo_287681

open OMA.S_mo_287681 OMA.X_mo_287681 Set in
theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  refine ⟨⟨Set.univ, fun z => z ^ 2, holDomain_univ, ?_, ?_, ?_⟩, ?_⟩
  · exact (differentiable_id.pow 2).differentiableOn
  · have hs : (fun z : ℂ => z ^ 2) '' Set.univ = Set.univ := by
      rw [Set.image_univ, Set.range_eq_univ]
      intro w
      exact IsAlgClosed.exists_pow_nat_eq w (by norm_num)
    rw [hs]
    exact holDomain_univ
  · intro h
    have h1 := h (Set.mem_univ (1 : ℂ)) (Set.mem_univ (-1 : ℂ)) (by norm_num)
    norm_num at h1
  · intro D F G e hF hconv K hKD hK
    have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    have hsub : e.symm '' K ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hKD hw
      simpa using hd
    have hc := (hconv (e.symm '' K) hsub hK').image e.continuous
    have heq : hull (e '' D) G K = e '' hull D F (e.symm '' K) := by
      ext z
      constructor
      · rintro ⟨⟨z', hz', rfl⟩, hz⟩
        refine ⟨z', ⟨hz', ?_⟩, rfl⟩
        intro g' hg' r hr
        rw [hF] at hg'
        obtain ⟨g, hg, rfl⟩ := hg'
        refine hz g hg r ?_
        intro w hw
        have := hr (e.symm w) ⟨w, hw, rfl⟩
        simpa using this
      · rintro ⟨z', ⟨hz'D, hz'⟩, rfl⟩
        refine ⟨⟨z', hz'D, rfl⟩, ?_⟩
        intro g hg r hr
        have hmem : (g ∘ e) ∈ F := by
          rw [hF]
          exact ⟨g, hg, rfl⟩
        refine hz' (g ∘ e) hmem r ?_
        rintro _ ⟨w, hw, rfl⟩
        simpa using hr w hw
    rw [heq]
    exact hc
