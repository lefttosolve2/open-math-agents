import OMAStatements.S_mo_362650

-- Problem: mo-362650 (statement written in this run, statements/mo-362650.lean)
-- Credit: @julianibarz

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_362650 (u)

private lemma mo362650_le_on_closure_of_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (h : ∀ᵐ x ∂(volume.restrict Ω), 1 ≤ f x) :
    ∀ x ∈ closure Ω, 1 ≤ f x := by
  apply closure_minimal _ (isClosed_le continuous_const hf)
  intro x hx
  change 1 ≤ f x
  by_contra! hxlt
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {y | f y < 1}
  have hV : IsOpen V := hΩ.inter (isOpen_lt hf continuous_const)
  have hpos : 0 < volume V := hV.measure_pos volume ⟨x, hx, hxlt⟩
  have hnull : (volume.restrict Ω) V = 0 :=
    measure_mono_null (fun _ hy => not_le_of_gt hy.2) (ae_iff.mp h)
  rw [Measure.restrict_apply hV.measurableSet,
    Set.inter_eq_left.mpr Set.inter_subset_left] at hnull
  exact hpos.ne' hnull

private lemma mo362650_exists_u_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) : ∃ x ∈ closure Ω, u Ω x = 0 := by
  by_cases hfr : (frontier Ω).Nonempty
  · obtain ⟨x, hx⟩ := hfr
    exact ⟨x, frontier_subset_closure hx, Metric.infDist_zero_of_mem hx⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, subset_closure hx, by
      simp [u, Set.not_nonempty_iff_eq_empty.mp hfr]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  rintro ⟨n, Ω, hΩ, _, hne, hClaim⟩
  have hu : Continuous (u Ω) := Metric.continuous_infDist_pt _
  obtain ⟨x, hx, hzero⟩ := mo362650_exists_u_eq_zero hne
  have hone : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) ⊤
      (volume.restrict Ω) :=
    memLp_top_of_bound (measurable_const.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => by simp)
  rcases hClaim with ⟨p, _, _, hp⟩ | hC
  · obtain ⟨_, c, _, hc⟩ := (hp _).mpr hone
    have hb : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ c * (u Ω y) ^ 2 := by
      simpa only [abs_one] using hc
    have h := mo362650_le_on_closure_of_ae hΩ (continuous_const.mul (hu.pow 2)) hb x hx
    norm_num [hzero] at h
  · obtain ⟨f, _, _, ⟨c, _, hc⟩, hf⟩ := (hC _).mp hone
    have hb : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ c * u Ω y := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hf] with y hy hfy
      simpa only [← hfy, abs_one] using hc y hy
    have h := mo362650_le_on_closure_of_ae hΩ (continuous_const.mul hu) hb x hx
    norm_num [hzero] at h
