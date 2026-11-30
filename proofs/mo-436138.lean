import OMAStatements.S_mo_436138
import Mathlib

namespace OMA.B436138

open OMA.S_mo_436138

theorem line_x (a b : ℝ) (hz : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) (a, b)) :
    IsLocalMin (fun t : ℝ => p (a + t) b) 0 := by
  have hc : ContinuousAt (fun t : ℝ => ((a + t, b) : ℝ × ℝ)) 0 := by fun_prop
  have hz' : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a + t, b) : ℝ × ℝ)) 0) := by
    simpa using hz
  exact IsLocalMin.comp_continuous (g := fun t : ℝ => ((a + t, b) : ℝ × ℝ)) (b := 0) hz' hc

theorem line_y (a b : ℝ) (hz : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) (a, b)) :
    IsLocalMin (fun t : ℝ => p a (b + t)) 0 := by
  have hc : ContinuousAt (fun t : ℝ => ((a, b + t) : ℝ × ℝ)) 0 := by fun_prop
  have hz' : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a, b + t) : ℝ × ℝ)) 0) := by
    simpa using hz
  exact IsLocalMin.comp_continuous (g := fun t : ℝ => ((a, b + t) : ℝ × ℝ)) (b := 0) hz' hc

theorem dx (a b : ℝ) (h : IsLocalMin (fun t : ℝ => p (a + t) b) 0) :
    a * (a ^ 2 - 1 + 2 * b ^ 2) = 0 := by
  have e : (fun t : ℝ => p (a + t) b) =
      (fun t : ℝ => ((a + t) ^ 2 - 1) ^ 2 + (a + t) ^ 2 * (4 * b ^ 2) + b ^ 4) := by
    funext t
    unfold p
    ring
  rw [e] at h
  have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id 0).const_add a
  have h4 := ((((h1.pow 2).sub_const 1).pow 2).add ((h1.pow 2).mul_const (4 * b ^ 2))).add_const
    (b ^ 4)
  have := h.hasDerivAt_eq_zero h4
  norm_num at this
  linear_combination this / 4

theorem dy (a b : ℝ) (h : IsLocalMin (fun t : ℝ => p a (b + t)) 0) :
    b * (2 * a ^ 2 + b ^ 2) = 0 := by
  have e : (fun t : ℝ => p a (b + t)) =
      (fun t : ℝ => (b + t) ^ 2 * (4 * a ^ 2) + (b + t) ^ 4 + (a ^ 2 - 1) ^ 2) := by
    funext t
    unfold p
    ring
  rw [e] at h
  have h1 : HasDerivAt (fun t : ℝ => b + t) 1 0 := (hasDerivAt_id 0).const_add b
  have h4 := (((h1.pow 2).mul_const (4 * a ^ 2)).add (h1.pow 4)).add_const ((a ^ 2 - 1) ^ 2)
  have := h.hasDerivAt_eq_zero h4
  norm_num at this
  linear_combination this / 4

end OMA.B436138

open OMA.S_mo_436138 OMA.B436138 in
theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨a, b⟩ hz w
  have hnn : 0 ≤ p w.1 w.2 := by
    unfold p
    positivity
  have hX := line_x a b hz
  have hx := dx a b hX
  have hy := dy a b (line_y a b hz)
  have hb : b = 0 := by
    rcases mul_eq_zero.mp hy with h | h
    · exact h
    · nlinarith [sq_nonneg a, sq_nonneg b]
  subst hb
  rcases mul_eq_zero.mp hx with ha | ha
  · exfalso
    subst ha
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hX
    set t := min (ε / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have hte : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hd : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact hte
    have := hball hd
    simp only [p] at this
    ring_nf at this
    have h2 : 0 < t ^ 2 * (2 - t ^ 2) := by
      apply mul_pos (by positivity)
      nlinarith
    nlinarith [this, h2]
  · show p a 0 ≤ p w.1 w.2
    have : p a 0 = 0 := by
      unfold p
      nlinarith [ha]
    linarith
