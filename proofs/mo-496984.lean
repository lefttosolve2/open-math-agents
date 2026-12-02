import OMAStatements.S_mo_496984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hg, hsq⟩
  set s : Set ℂ := (↑(F.erase 0) : Set ℂ)ᶜ ∩ Metric.ball 0 1 with hs_def
  have hs : s ∈ nhds (0 : ℂ) := by
    refine IsOpen.mem_nhds ((F.erase 0).finite_toSet.isClosed.isOpen_compl.inter Metric.isOpen_ball) ?_
    refine ⟨?_, Metric.mem_ball_self one_pos⟩
    simp
  have hsub : ∀ z ∈ s \ {0}, z ∉ F := by
    rintro z ⟨⟨h1, _⟩, h2⟩ hz
    exact h1 (by simp [hz, Set.mem_singleton_iff.not.mp h2])
  have hd : DifferentiableOn ℂ g (s \ {0}) := hg.mono (fun z hz => hsub z hz)
  have hb : BddAbove (norm ∘ g '' (s \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖g z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hsq z (hsub z hz)]
    have h2 : ‖z‖ < 1 := by simpa using hz.1.2
    simp only [Function.comp]
    nlinarith [norm_nonneg (g z)]
  have hD := Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb
  set h := Function.update g 0 (Filter.limUnder (nhdsWithin 0 {0}ᶜ) g) with hh
  have hda : DifferentiableAt ℂ h 0 := hD.differentiableAt hs
  have heq : ∀ z ∈ s \ {0}, h z ^ 2 = z := by
    intro z hz
    rw [hh, Function.update_of_ne hz.2]
    exact hsq z (hsub z hz)
  have hev : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, h z ^ 2 = z := by
    have : s \ {0} ∈ nhdsWithin (0 : ℂ) {0}ᶜ := by
      rw [Set.sdiff_eq, Set.inter_comm]; exact inter_mem_nhdsWithin _ hs
    filter_upwards [this] with z hz using heq z hz
  have h0 : h 0 ^ 2 = 0 := by
    have t1 : Filter.Tendsto (fun z => h z ^ 2) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (h 0 ^ 2)) :=
      ((hda.continuousAt.pow 2).tendsto).mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun z => h z ^ 2) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
      have : Filter.Tendsto (fun z : ℂ => z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      exact this.congr' (by filter_upwards [hev] with z hz using hz.symm)
    exact tendsto_nhds_unique t1 t2
  have hzero : h 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  have hev2 : (fun z => h z ^ 2) =ᶠ[nhds 0] (fun z => z) := by
    filter_upwards [hs] with z hz
    by_cases hz0 : z = 0
    · subst hz0; simpa using h0
    · exact heq z ⟨hz, hz0⟩
  have d1 : HasDerivAt (fun z => h z ^ 2) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq hev2
  have d2 : HasDerivAt (fun z => h z ^ 2) ((2 : ℕ) * h 0 ^ (2 - 1) * deriv h 0) 0 :=
    hda.hasDerivAt.pow 2
  have := d1.unique d2
  simp [hzero] at this
