import OMAStatements.S_mo_197878

namespace OMA.P_mo_197878
open OMA.S_mo_197878

theorem solution : ∀ L r : ℝ, 0 ≤ r → 2*r ≤ L →
    (∀ x ∈ Set.Icc (0 : ℝ) L, ∃ y ∈ Set.Icc (0 : ℝ) L,
      Metric.closedBall y r ⊆ Set.Icc (0 : ℝ) L ∧ dist x y ≤ r) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) L, Metric.closedBall y r ⊆ Set.Icc (0 : ℝ) L →
      r ≤ dist 0 y) := by
  intro L r hr h2r
  constructor
  · intro x hx
    rcases le_total x r with hxr | hrx
    · refine ⟨r, ⟨hr, by linarith⟩, ?_, ?_⟩
      · intro z hz
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
        exact ⟨by linarith, by linarith⟩
      · rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1]
    · rcases le_total x (L - r) with hxhi | hxhi
      · refine ⟨x, hx, ?_, by simp [hr]⟩
        intro z hz
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
        exact ⟨by linarith, by linarith⟩
      · refine ⟨L - r, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · intro z hz
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
          exact ⟨by linarith, by linarith⟩
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.2]
  · intro y _ hsub
    have hmem : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      have : y - r - y = -r := by ring
      rw [this, abs_neg, abs_of_nonneg hr]
    have h0 : 0 ≤ y - r := (hsub hmem).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    linarith

end OMA.P_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := OMA.P_mo_197878.solution
