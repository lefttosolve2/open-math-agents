import OMAStatements.S_mo_140950
import Mathlib

theorem mo140950_dual {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set (V →L[ℝ] ℝ)) (hC : C.Countable) :
    ∃ W : Set V, W.Countable ∧ ∀ φ ∈ closure C, (∀ w ∈ W, φ w = 0) → φ = 0 := by
  have key : ∀ c : V →L[ℝ] ℝ, ∃ x : V, ‖x‖ ≤ 1 ∧ ‖c‖ / 2 ≤ ‖c x‖ := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, by simp, by simp [hc]⟩
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨x, hx, hcx⟩ := c.exists_lt_apply_of_lt_opNorm (r := ‖c‖ / 2) (by linarith)
      exact ⟨x, hx.le, hcx.le⟩
  choose v hv1 hv2 using key
  refine ⟨v '' C, hC.image v, ?_⟩
  intro φ hφ hW
  by_contra hne
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hne
  obtain ⟨c, hcC, hdist⟩ := Metric.mem_closure_iff.mp hφ (‖φ‖ / 4) (by linarith)
  rw [dist_eq_norm] at hdist
  have h0 : φ (v c) = 0 := hW _ ⟨c, hcC, rfl⟩
  have hc1 : ‖φ‖ - ‖φ - c‖ ≤ ‖c‖ := by
    have := norm_sub_norm_le φ (φ - c)
    simp at this
    linarith
  have h2 : ‖(φ - c) (v c)‖ ≤ ‖φ - c‖ := by
    calc ‖(φ - c) (v c)‖ ≤ ‖φ - c‖ * ‖v c‖ := (φ - c).le_opNorm _
      _ ≤ ‖φ - c‖ * 1 := by gcongr; exact hv1 c
      _ = ‖φ - c‖ := mul_one _
  have h3 : (φ - c) (v c) = - c (v c) := by simp [h0]
  rw [h3, norm_neg] at h2
  have := hv2 c
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hsep
  have : MeasureTheory.IsFiniteMeasure μ := by
    simp only [μ]
    infer_instance
  have hW : ∃ W : Set V, W.Countable ∧
      ∀ᵐ t ∂μ, (∀ w ∈ W, R t w = 0) → R t = 0 := by
    rcases hsep with hs | hR
    · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
      refine ⟨D, hDc, Filter.Eventually.of_forall fun t ht => ?_⟩
      ext x
      have hcl : IsClosed {y : V | R t y = 0} := isClosed_eq (R t).continuous continuous_const
      have : closure D ⊆ {y : V | R t y = 0} := hcl.closure_subset_iff.mpr ht
      rw [hDd.closure_eq] at this
      simpa using this (Set.mem_univ x)
    · obtain ⟨C, hCc, hsub⟩ := hR.stronglyMeasurable_mk.isSeparable_range
      obtain ⟨W, hWc, hWp⟩ := mo140950_dual C hCc
      refine ⟨W, hWc, ?_⟩
      filter_upwards [hR.ae_eq_mk] with t ht
      rw [ht]
      exact hWp _ (hsub ⟨t, rfl⟩)
  obtain ⟨W, hWc, hWp⟩ := hW
  constructor
  · intro H
    have h1 : ∀ w ∈ W, ∀ᵐ t ∂μ, R t w = 0 := fun w _ =>
      H (fun _ => w) (MeasureTheory.memLp_const w)
    have h2 := (MeasureTheory.ae_ball_iff hWc).2 h1
    have h3 : ∀ᵐ t ∂μ, R t = 0 := by
      filter_upwards [h2, hWp] with t ht1 ht2 using ht2 ht1
    refine ⟨MeasureTheory.toMeasurable μ {t | ¬ R t = 0},
      MeasureTheory.measurableSet_toMeasurable _ _, ?_, ?_⟩
    · rw [MeasureTheory.measure_toMeasurable]
      exact MeasureTheory.ae_iff.mp h3
    · intro t ht v
      have : t ∉ {t | ¬ R t = 0} := fun h => ht (MeasureTheory.subset_toMeasurable _ _ h)
      simp only [Set.mem_ofPred_eq, not_not] at this
      simp [this]
  · rintro ⟨N, -, hN0, hN⟩ v -
    refine MeasureTheory.ae_iff.mpr (MeasureTheory.measure_mono_null ?_ hN0)
    intro t ht
    by_contra htN
    exact ht (hN t htN (v t))

