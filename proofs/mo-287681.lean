import OMAStatements.S_mo_287681
import Mathlib
open Set OMA.S_mo_287681
private theorem plane : holDomain univ := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  intro K _ hK
  let F : Set (ℂ → ℂ) := {g | DifferentiableOn ℂ g univ}
  have hid : id ∈ F := differentiable_id.differentiableOn
  have hc : IsClosed (hull univ F K) := by
    have eq : hull univ F K = ⋂ g : F, ⋂ r : {r : ℝ // ∀ w ∈ K, ‖g.val w‖ ≤ r}, {z | ‖g.val z‖ ≤ r.val} := by
      ext z
      simp [hull]
    rw [eq]
    exact isClosed_iInter fun g => isClosed_iInter fun r => isClosed_le (differentiableOn_univ.mp g.property).continuous.norm continuous_const
  by_cases hn : K.Nonempty
  · obtain ⟨a, ha, hm⟩ := hK.exists_isMaxOn hn (continuous_norm (E := ℂ)).continuousOn
    apply (isCompact_closedBall (0 : ℂ) ‖a‖).of_isClosed_subset hc
    intro z hz
    simpa [Metric.mem_closedBall] using hz.2 id hid ‖a‖ (fun w hw => hm hw)
  · have eq : hull univ F K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h := hz.2 id hid (-1) (fun w hw => (hn ⟨w, hw⟩).elim)
      simpa using (not_lt_of_ge (norm_nonneg z) (lt_of_le_of_lt h (by norm_num : (-1:ℝ) < 0)))
    change IsCompact (hull univ F K)
    rw [eq]; exact isCompact_empty
theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · let f := fun z : ℂ => z^2
    have hs : Function.Surjective f := fun z => IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    refine ⟨univ, f, plane, (differentiable_id.pow 2).differentiableOn, ?_, ?_⟩
    · simpa [image_univ, hs.range_eq] using plane
    · intro h
      have := h (mem_univ (1:ℂ)) (mem_univ (-1:ℂ)) (by norm_num [f] : f 1 = f (-1))
      norm_num at this
  · intro D F G e he h K hK hc
    subst F
    let L := e.symm '' K
    have hL : L ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x,hx,rfl⟩ := hK hy
      simpa using hx
    have H := (h L hL (hc.image e.symm.continuous)).image e.continuous
    convert H using 1
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · obtain ⟨x,hx,eq⟩ := hy.1
        simpa [← eq] using hx
      · rintro _ ⟨g,hg,rfl⟩ r hr
        simp only [Function.comp_apply, e.apply_symm_apply]
        apply hy.2 g hg r
        intro w hw
        simpa using hr (e.symm w) ⟨w, hw, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hx.1,rfl⟩, ?_⟩
      intro g hg r hr
      apply hx.2 (g ∘ e) ⟨g,hg,rfl⟩ r
      rintro _ ⟨w,hw,rfl⟩
      simpa using hr w hw
