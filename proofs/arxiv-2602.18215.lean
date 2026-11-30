import OMAStatements.S_arxiv_2602_18215
import Mathlib

-- Peano remainders: g(t) = f''(t) - f''(0) - f'''(0) t is o(t); integrating twice with the mean
-- value inequality, h₁(t) = f'(t) - f'(0) - f''(0) t - f'''(0) t²/2 is at most ε t² and
-- h₀(t) = f(t) - f(0) - f'(0) t - f''(0) t²/2 - f'''(0) t³/6 at most ε |t|³. The expression
-- minus f'''(0)/3 equals (g(δ) - 2 h₁(δ)/δ + 2 h₀(δ)/δ²)/δ, which is at most 5ε.

namespace OMA.Proof_arxiv_2602_18215

open Filter Topology

theorem mvt (h h' : ℝ → ℝ) (hd : ∀ t, HasDerivAt h (h' t) t) (d C : ℝ)
    (hb : ∀ t, |t| ≤ |d| → |h' t| ≤ C) : |h d - h 0| ≤ C * |d| := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℝ) |d|) := convex_closedBall _ _
  have key := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h') (C := C)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
      rw [Real.norm_eq_abs]; exact hb x hx)
    (x := 0) (y := d) (by simp) (by simp)
  simpa [Real.norm_eq_abs] using key

theorem main_proof : ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    Differentiable ℝ (deriv (deriv f)) →
    Tendsto (fun δ : ℝ => (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (deriv f)) 0 / 3)) := by
  intro f hf hf1 hf2
  set f1 := deriv f 0
  set f2 := deriv (deriv f) 0
  set f3 := deriv (deriv (deriv f)) 0
  set g : ℝ → ℝ := fun t => deriv (deriv f) t - f2 - f3 * t with hg
  set h1 : ℝ → ℝ := fun t => deriv f t - f1 - f2 * t - f3 * t ^ 2 / 2 with hh1
  set h0 : ℝ → ℝ := fun t => f t - f 0 - f1 * t - f2 * t ^ 2 / 2 - f3 * t ^ 3 / 6 with hh0
  have dh1 : ∀ t, HasDerivAt h1 (g t) t := by
    intro t
    have := (((hf1 t).hasDerivAt.sub_const f1).sub ((hasDerivAt_id t).const_mul f2)).sub
      (((hasDerivAt_pow 2 t).const_mul f3).div_const 2)
    refine HasDerivAt.congr_deriv (f := h1) this ?_
    show _ = deriv (deriv f) t - f2 - f3 * t
    norm_num <;> ring
  have dh0 : ∀ t, HasDerivAt h0 (h1 t) t := by
    intro t
    have := ((((hf t).hasDerivAt.sub_const (f 0)).sub ((hasDerivAt_id t).const_mul f1)).sub
      (((hasDerivAt_pow 2 t).const_mul f2).div_const 2)).sub
      (((hasDerivAt_pow 3 t).const_mul f3).div_const 6)
    refine HasDerivAt.congr_deriv (f := h0) this ?_
    show _ = deriv f t - f1 - f2 * t - f3 * t ^ 2 / 2
    norm_num <;> ring
  have hlo := (hf2 0).hasDerivAt.isLittleO
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : (0 : ℝ) < ε / 10 := by positivity
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 (hlo.def hε')
  refine ⟨r, hr, fun d hd hdr => ?_⟩
  have hd0 : d ≠ 0 := hd
  rw [Real.dist_eq, sub_zero] at hdr
  have hgb : ∀ t, |t| ≤ |d| → |g t| ≤ ε / 10 * |d| := by
    intro t ht
    have := hrb (y := t) (by rw [Real.dist_eq, sub_zero]; linarith)
    simp only [Real.norm_eq_abs, sub_zero, smul_eq_mul] at this
    calc |g t| = |deriv (deriv f) t - f2 - t * f3| := by simp only [hg]; ring_nf
      _ ≤ ε / 10 * |t| := this
      _ ≤ ε / 10 * |d| := by gcongr
  have h1b : ∀ t, |t| ≤ |d| → |h1 t| ≤ ε / 10 * |d| ^ 2 := by
    intro t ht
    have := mvt h1 g dh1 t (ε / 10 * |d|) (fun s hs => hgb s (hs.trans ht))
    have h10 : h1 0 = 0 := by simp [hh1, f1]
    rw [h10, sub_zero] at this
    calc |h1 t| ≤ ε / 10 * |d| * |t| := this
      _ ≤ ε / 10 * |d| * |d| := by gcongr
      _ = ε / 10 * |d| ^ 2 := by ring
  have h0b : |h0 d| ≤ ε / 10 * |d| ^ 3 := by
    have := mvt h0 h1 dh0 d (ε / 10 * |d| ^ 2) h1b
    have h00 : h0 0 = 0 := by simp [hh0]
    rw [h00, sub_zero] at this
    calc |h0 d| ≤ ε / 10 * |d| ^ 2 * |d| := this
      _ = ε / 10 * |d| ^ 3 := by ring
  have gb := hgb d le_rfl
  have h1d := h1b d le_rfl
  have key : (deriv (deriv f) d - 2 * ((deriv f d - (f d - f 0) / d) / d)) / d - f3 / 3 =
      (g d - 2 * h1 d / d + 2 * h0 d / d ^ 2) / d := by
    simp only [hg, hh1, hh0]
    field_simp
    ring
  rw [Real.dist_eq, key]
  have hdpos : 0 < |d| := abs_pos.2 hd0
  rw [abs_div, div_lt_iff₀ hdpos]
  calc |g d - 2 * h1 d / d + 2 * h0 d / d ^ 2|
      ≤ |g d| + 2 * |h1 d| / |d| + 2 * |h0 d| / |d| ^ 2 := by
        have e1 : |2 * h1 d / d| = 2 * |h1 d| / |d| := by
          rw [abs_div, abs_mul, abs_two]
        have e2 : |2 * h0 d / d ^ 2| = 2 * |h0 d| / |d| ^ 2 := by
          rw [abs_div, abs_mul, abs_two, abs_pow]
        rw [← e1, ← e2]
        exact (abs_add_le _ _).trans (by linarith [abs_sub (g d) (2 * h1 d / d)])
    _ ≤ ε / 10 * |d| + 2 * (ε / 10 * |d| ^ 2) / |d| + 2 * (ε / 10 * |d| ^ 3) / |d| ^ 2 := by
        gcongr
    _ = ε / 2 * |d| := by field_simp; ring
    _ < ε * |d| := by nlinarith

end OMA.Proof_arxiv_2602_18215

open OMA.Proof_arxiv_2602_18215 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := main_proof
