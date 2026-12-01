import OMAStatements.S_mo_409105

-- Problem: intersection of balls containing the L¹ unit ball in (ℝ², max norm) (MathOverflow 409105)
-- Upstream: formal-conjectures statements/mo-409105.lean (declaration OMA.S_mo_409105.main)
-- Credit: @yhay81
-- The ball around 0 of radius 1 contains the L¹ ball; conversely a ball containing
-- (±1, 0) and (0, ±1) contains every point with both coordinates in [-1, 1].

namespace OMA.P409105

theorem coord_le {v : Fin 2 → ℝ} {r : ℝ} (h : ‖v‖ ≤ r) (i : Fin 2) : |v i| ≤ r :=
  le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) h

theorem norm_le_of {v : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r) (h0 : |v 0| ≤ r) (h1 : |v 1| ≤ r) :
    ‖v‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs] using h0
  · simpa [Real.norm_eq_abs] using h1

end OMA.P409105

open OMA.P409105 in
theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    apply h 0 1
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    apply norm_le_of zero_le_one
    · have := abs_nonneg (a 1); linarith
    · have := abs_nonneg (a 0); linarith
  · intro hy x r hA
    rw [sub_zero] at hy
    have hy0 := coord_le hy 0
    have hy1 := coord_le hy 1
    have mem : ∀ a : Fin 2 → ℝ, |a 0| + |a 1| ≤ 1 → ‖a - x‖ ≤ r := by
      intro a ha
      have := hA (show a ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} from ha)
      simpa [Metric.mem_closedBall, dist_eq_norm] using this
    have e1 := mem ![1, 0] (by simp)
    have e2 := mem ![-1, 0] (by simp)
    have e3 := mem ![0, 1] (by simp)
    have e4 := mem ![0, -1] (by simp)
    have hr : 0 ≤ r := le_trans (norm_nonneg _) e1
    have a1 := coord_le e1 0
    have a2 := coord_le e2 0
    have a3 := coord_le e3 1
    have a4 := coord_le e4 1
    simp at a1 a2 a3 a4
    apply norm_le_of hr
    · simp only [Pi.sub_apply]
      rw [abs_le] at hy0 a1 a2 ⊢
      constructor <;> linarith [hy0.1, hy0.2, a1.1, a1.2, a2.1, a2.2]
    · simp only [Pi.sub_apply]
      rw [abs_le] at hy1 a3 a4 ⊢
      constructor <;> linarith [hy1.1, hy1.2, a3.1, a3.2, a4.1, a4.2]
