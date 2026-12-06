import OMAStatements.S_arxiv_1912_06327
import Mathlib

open OMA.S_arxiv_1912_06327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hfx
    apply Set.Subset.antisymm (fun P hP => hP.1)
    rintro P ⟨⟨a, L, hPL⟩, hPx⟩
    refine ⟨⟨⟨a, L, hPL⟩, hPx⟩, ?_⟩
    have hPc : Continuous P := by
      have : P = fun y => a + L y := funext hPL
      rw [this]; fun_prop
    have hpos : ∀ᶠ y in nhds x, 0 < P y :=
      hPc.continuousAt.eventually (lt_mem_nhds (hPx ▸ hfx))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
    let φ : ContDiffBump x := ⟨δ / 2, δ, by positivity, by linarith⟩
    have hFc : ContDiff ℝ 1 (fun y => φ y * P y) := by
      have : P = fun y => a + L y := funext hPL
      rw [this]
      exact φ.contDiff.mul (by fun_prop)
    have hcs : HasCompactSupport (fun y => φ y * P y) := φ.hasCompactSupport.mul_right
    refine ⟨fun y => φ y * P y, ⟨hFc, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨C, hC⟩ := hFc.continuous.bounded_above_of_compact_support hcs
      exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩
    · exact (hFc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
    · intro y
      by_cases hy : dist y x < δ
      · exact mul_nonneg φ.nonneg (hball y hy).le
      · have : φ y = 0 := φ.zero_of_le_dist (not_lt.1 hy)
        simp [this]
    · have heq : (fun y => φ y * P y) =ᶠ[nhds x] P := by
        filter_upwards [Metric.ball_mem_nhds x (show 0 < δ / 2 by positivity)] with y hy
        rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
      have hderiv : fderiv ℝ P x = L := by
        have : P = fun y => a + L y := funext hPL
        rw [this, fderiv_const_add]
        exact L.fderiv
      funext y
      simp only [jet1]
      rw [heq.fderiv_eq, hderiv, φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
        one_mul, hPL x, hPL y, map_sub]
      ring
  · intro hfx
    apply Set.Subset.antisymm
    · rintro P ⟨⟨_, hPx⟩, F, ⟨hF, -, -, hF0⟩, hJ⟩
      have hmin : IsLocalMin F x := by
        have : F x = 0 := by
          have := congrFun hJ x
          simp only [jet1, sub_self, map_zero, add_zero] at this
          rw [this, hPx, hfx]
        exact Filter.Eventually.of_forall (fun y => this ▸ hF0 y)
      have hd := hmin.fderiv_eq_zero
      have hFx : F x = 0 := by
        have := congrFun hJ x
        simp only [jet1, sub_self, map_zero, add_zero] at this
        rw [this, hPx, hfx]
      rw [Set.mem_singleton_iff, ← hJ]
      funext y
      simp [jet1, hd, hFx]
    · rintro P rfl
      refine ⟨⟨⟨0, 0, fun y => by simp⟩, by simp [hfx]⟩, fun _ => 0,
        ⟨contDiff_const, ⟨0, fun _ => by simp⟩, ⟨0, fun _ => by simp⟩, fun _ => le_refl _⟩, ?_⟩
      funext y
      simp [jet1]

