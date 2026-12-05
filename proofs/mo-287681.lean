import OMAStatements.S_mo_287681

-- Problem: What do we necessarily need for the image of a domain of holomorphy to be a domain of holomorphy
-- Upstream: formal-conjectures statements/mo-287681.lean:0 (declaration OMA.S_mo_287681.main)
-- Credit: @pankajarm (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set OMA.S_mo_287681

theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · have hhol_univ : holDomain (Set.univ : Set ℂ) := by
      refine ⟨isOpen_univ, isConnected_univ, ?_⟩
      intro K _ hKc
      obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
      have hsub : hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K ⊆
          Metric.closedBall (0 : ℂ) R := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hz.2 id differentiableOn_id R (fun w hw => by
          have h := hKR hw
          rwa [Metric.mem_closedBall, dist_zero_right] at h)
      have hclosed : IsClosed (hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K) := by
        have heq : hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K =
            ⋂ g ∈ {g : ℂ → ℂ | DifferentiableOn ℂ g Set.univ},
              ⋂ r : ℝ, ⋂ (_ : ∀ w ∈ K, ‖g w‖ ≤ r), {z : ℂ | ‖g z‖ ≤ r} := by
          ext z
          simp [hull]
        rw [heq]
        refine isClosed_biInter fun g hg => isClosed_iInter fun r => isClosed_iInter fun _ => ?_
        have hcont : Continuous g := continuousOn_univ.mp hg.continuousOn
        exact isClosed_Iic.preimage hcont.norm
      exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed hsub
    refine ⟨Set.univ, fun z : ℂ => z ^ 2, hhol_univ, (differentiable_id.pow 2).differentiableOn, ?_, ?_⟩
    · have himg : (fun z : ℂ => z ^ 2) '' (Set.univ : Set ℂ) = Set.univ := by
        ext w
        simp only [mem_image, mem_univ, true_and, iff_true]
        exact IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
      rw [himg]
      exact hhol_univ
    · intro hinj
      have h := hinj (mem_univ (1 : ℂ)) (mem_univ (-1 : ℂ)) (by norm_num)
      norm_num at h
  · intro D F G e hFG hconv K hK hKc
    let K' : Set ℂ := e.symm '' K
    have hK'_sub : K' ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hK hy
      simpa using hx
    have hK'_comp : IsCompact K' := hKc.image e.symm.continuous
    have heq : hull (e '' D) G K = e '' hull D F K' := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hxD, rfl⟩ := hz.1
        refine ⟨x, ⟨hxD, ?_⟩, rfl⟩
        intro f hf r hr
        rw [hFG] at hf
        obtain ⟨g, hg, rfl⟩ := hf
        refine hz.2 g hg r fun y hy => ?_
        have h1 := hr (e.symm y) ⟨y, hy, rfl⟩
        simpa using h1
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        intro g hg r hr
        have hf : g ∘ e ∈ F := by
          rw [hFG]
          exact ⟨g, hg, rfl⟩
        refine hx.2 (g ∘ e) hf r ?_
        rintro _ ⟨y, hy, rfl⟩
        simpa using hr y hy
    rw [heq]
    exact (hconv K' hK'_sub hK'_comp).image e.continuous
