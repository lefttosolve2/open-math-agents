import OMAStatements.S_mo_356319

open Filter Set OMA.S_mo_356319
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356319.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ l u x hκ hlx hxu
    refine ⟨?_, ?_, ?_⟩
    · simp only [midTangent, headLoss]
      have hsq : 0 ≤ (x - (l + u) / 2) ^ 2 := sq_nonneg _
      nlinarith
    · simp only [headLoss, chord]
      have hmul : 0 ≤ (x - l) * (u - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · simp only [chord, midTangent]
      ring
  · intro κ l u x y hκ hlx hxu hlo hhi
    have h1 : midTangent κ l u x ≤ headLoss κ x := by
      simp only [midTangent, headLoss]
      have hsq : 0 ≤ (x - (l + u) / 2) ^ 2 := sq_nonneg _
      nlinarith
    have h2 : headLoss κ x ≤ chord κ l u x := by
      simp only [headLoss, chord]
      have hmul : 0 ≤ (x - l) * (u - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hdiff : chord κ l u x - midTangent κ l u x = κ * (u - l) ^ 2 / 4 := by
      simp only [chord, midTangent]
      ring
    rw [abs_le]
    constructor <;> linarith
  · intro X C R hCR f fR hfR L hL xh hxh
    have hL_xh : L ≤ f xh := (hL xh (hCR hxh)).trans (hfR xh hxh)
    refine ⟨hL_xh, fun x hx => ?_⟩
    have hL_x : L ≤ f x := (hL x (hCR hx)).trans (hfR x hx)
    exact ⟨hL_x, by linarith⟩
  · intro X C f app δ hδ y hy hmin x hx
    have h1 := abs_le.mp (hδ y hy)
    have h2 := abs_le.mp (hδ x hx)
    have h3 := hmin x hx
    linarith
  · intro ε hε
    let d : ℝ := min (1 / 2) (ε / 2)
    have hd_pos : 0 < d := lt_min (by norm_num) (by linarith)
    have hd_le1 : d ≤ 1 / 2 := min_le_left _ _
    have hd_le2 : d ≤ ε / 2 := min_le_right _ _
    have hd2_lt : d ^ 2 < ε := by nlinarith
    refine ⟨d, hd_pos, hd2_lt, ⟨d, rfl, by simp [headLoss]⟩, ?_⟩
    rintro ⟨x, rfl, hchord⟩
    simp only [chord] at hchord
    nlinarith
  · intro X _ D hD paths hpaths res f hres hf ε hε hres_le v hf_le
    obtain ⟨z, hzD, φ, hφ_mono, hφ_tendsto⟩ := hD.tendsto_subseq hpaths
    have hres_t : Tendsto (fun n => |res (paths (φ n))|) atTop (𝓝 |res z|) :=
      (continuous_abs.comp hres).continuousAt.tendsto.comp hφ_tendsto
    have hε_t : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
      hε.comp hφ_mono.tendsto_atTop
    have habs_le : |res z| ≤ 0 :=
      le_of_tendsto_of_tendsto hres_t hε_t (Eventually.of_forall fun n => hres_le (φ n))
    have hres_z : res z = 0 := abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))
    have hf_t : Tendsto (fun n => f (paths (φ n))) atTop (𝓝 (f z)) :=
      hf.continuousAt.tendsto.comp hφ_tendsto
    have hfz : f z ≤ v :=
      le_of_tendsto hf_t (Eventually.of_forall fun n => hf_le (φ n))
    exact ⟨z, hzD, hres_z, hfz⟩
