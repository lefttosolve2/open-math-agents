import OMAStatements.S_mo_342421

open Set

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  intro X _ Ω A hΩ hcompact hA hfront f
  have hsub : closure Ω \ A ⊆ Ω := by
    intro x hx
    by_contra h
    apply hx.2
    apply hfront
    rw [frontier, hΩ.interior_eq]
    exact ⟨hx.1, h⟩
  let K : Set Ω := Subtype.val ⁻¹' (closure Ω \ A)
  have hcK : IsCompact K :=
    (Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [Set.image_preimage_eq_of_subset (by simpa using hsub)]
      exact hcompact.diff hA
      ) : IsCompact K)
  have hc : IsCompact ((fun z : Ω => ‖(f z : ℂ)‖) '' K) :=
    hcK.image ((continuous_subtype_val.comp f.continuous).norm)
  have hlt (x : ℝ) (hx : x ∈ (fun z : Ω => ‖(f z : ℂ)‖) '' K) : x < 1 := by
    obtain ⟨z, -, rfl⟩ := hx
    simpa only [dist_zero_right] using Metric.mem_ball.mp (f z).2
  by_cases hempty : K.Nonempty
  · obtain ⟨r, hr, hmax⟩ := hc.exists_isGreatest (hempty.image _)
    let ε := (1 - max r 0) / 2
    have hr1 := hlt r hr
    have hrm : max r 0 < 1 := max_lt hr1 zero_lt_one
    have hr0 : 0 ≤ max r 0 := le_max_right _ _
    refine ⟨ε, by dsimp [ε]; linarith, by dsimp [ε]; linarith, ?_⟩
    intro z hz
    by_contra hzA
    have hk : z ∈ K := ⟨subset_closure z.2, hzA⟩
    have hzr := hmax (mem_image_of_mem _ hk)
    have hrle := le_max_left r (0 : ℝ)
    dsimp [ε] at hz
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro z _
    by_contra hzA
    exact hempty ⟨z, subset_closure z.2, hzA⟩
