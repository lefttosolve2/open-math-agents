import OMAStatements.S_mo_356319

open Filter Set OMA.S_mo_356319
open scoped Topology

namespace NetworkEnvelopes

theorem envelope (κ l u x : ℝ)
    (hκ : 0 ≤ κ) (hl : l ≤ x) (hu : x ≤ u) :
    midTangent κ l u x ≤ headLoss κ x ∧
      headLoss κ x ≤ chord κ l u x ∧
      chord κ l u x - midTangent κ l u x = κ * (u - l) ^ 2 / 4 := by
  have hTan : headLoss κ x - midTangent κ l u x =
      κ * (x - (l + u) / 2) ^ 2 := by
    unfold headLoss midTangent
    ring
  have hChord : chord κ l u x - headLoss κ x =
      κ * (x - l) * (u - x) := by
    unfold chord headLoss
    ring
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · apply sub_nonneg.mp
    rw [hChord]
    positivity
  · unfold chord midTangent
    ring

theorem band_residual (κ l u x y : ℝ)
    (hκ : 0 ≤ κ) (hl : l ≤ x) (hu : x ≤ u)
    (htan : midTangent κ l u x ≤ y) (hchord : y ≤ chord κ l u x) :
    |y - headLoss κ x| ≤ κ * (u - l) ^ 2 / 4 := by
  obtain ⟨h1, h2, h3⟩ := envelope κ l u x hκ hl hu
  rw [← h3, abs_le]
  constructor <;> linarith

theorem interpolation_can_destroy_feasibility (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ^ 2 < ε ∧
      (∃ x : ℝ, x = d ∧ headLoss 1 x = d ^ 2) ∧
      ¬ ∃ x : ℝ, x = d ∧ chord 1 0 (2 * d) x = d ^ 2 := by
  let d : ℝ := min 1 (ε / 2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  have hdSq : d ^ 2 ≤ d := by nlinarith
  refine ⟨d, hd, by linarith, ⟨d, rfl, by simp [headLoss]⟩, ?_⟩
  rintro ⟨x, rfl, hx⟩
  simp [chord] at hx
  nlinarith [sq_pos_of_pos hd]

theorem compact_limit {X : Type*} [MetricSpace X] (D : Set X) (hD : IsCompact D)
    (paths : ℕ → X) (hPaths : ∀ n, paths n ∈ D)
    (res f : X → ℝ) (hRes : Continuous res) (hF : Continuous f)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hErr : ∀ n, |res (paths n)| ≤ ε n)
    (v : ℝ) (hv : ∀ n, f (paths n) ≤ v) :
    ∃ z ∈ D, res z = 0 ∧ f z ≤ v := by
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hD.isSeqCompact hPaths
  have hr : Tendsto (fun n => |res (paths (φ n))|) atTop (𝓝 |res z|) :=
    hRes.continuousAt.tendsto.comp hconv |>.abs
  have hτ := hε.comp hφ.tendsto_atTop
  have hZero : |res z| ≤ 0 := le_of_tendsto_of_tendsto' hr hτ (fun i => hErr (φ i))
  have hf : Tendsto (fun n => f (paths (φ n))) atTop (𝓝 (f z)) :=
    hF.continuousAt.tendsto.comp hconv
  have hf' : f z ≤ v :=
    le_of_tendsto_of_tendsto' hf tendsto_const_nhds (fun i => hv (φ i))
  exact ⟨z, hz, abs_eq_zero.mp (le_antisymm hZero (abs_nonneg _)), hf'⟩


end NetworkEnvelopes

open NetworkEnvelopes

theorem OMA.solution : type_of% @OMA.S_mo_356319.main := by
  refine ⟨envelope, band_residual, ?_, ?_, interpolation_can_destroy_feasibility, ?_⟩
  · grind
  · grind
  · intro X _ D hD paths hPaths res f hRes hF ε hε hErr v hv
    exact compact_limit D hD paths hPaths res f hRes hF ε hε hErr v hv
