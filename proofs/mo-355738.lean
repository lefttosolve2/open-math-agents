import OMAStatements.S_mo_355738
import Mathlib

/-!
Counterexample: F p = p.1 + |p.2| is convex, has subgradients everywhere, vanishes at the origin,
has partial derivative 1 in x, and the unique zero of F(., y) is -|y|. So any admissible g equals
y -> -|y| near 0, which is neither differentiable at 0 nor bounded below by a line through g 0 = 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => p.1 + |p.2|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    show (a • x + b • y).1 + |(a • x + b • y).2| ≤ a • (x.1 + |x.2|) + b • (y.1 + |y.2|)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 := abs_add_le (a * x.2) (b * y.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    linarith
  have hsub : ∀ p : ℝ × ℝ, ∃ a b : ℝ, ∀ q : ℝ × ℝ,
      (p.1 + |p.2|) + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ q.1 + |q.2| := by
    intro p
    refine ⟨1, if 0 ≤ p.2 then 1 else -1, fun q => ?_⟩
    have hq := abs_le.mp (le_refl |q.2|)
    split_ifs with hp
    · rw [abs_of_nonneg hp]
      linarith
    · rw [abs_of_neg (not_le.mp hp)]
      linarith
  have h00 : (fun p : ℝ × ℝ => p.1 + |p.2|) (0, 0) = 0 := by simp
  have hder : HasDerivAt (fun x : ℝ => x + |(0:ℝ)|) 1 0 := (hasDerivAt_id' (0:ℝ)).add_const _
  have huniq : ∀ y : ℝ, ∃! x : ℝ, x + |y| = 0 := by
    intro y
    refine ⟨-|y|, by simp, fun x hx => ?_⟩
    have hx' : x + |y| = 0 := hx
    linarith
  obtain ⟨g, hg, hg2⟩ := h (fun p => p.1 + |p.2|) hconv hsub h00 hder huniq
  have hg' : ∀ᶠ y in nhds (0:ℝ), g y = -|y| := hg.mono fun y hy => by
    have hy' : g y + |y| = 0 := hy
    linarith
  have g0 : g 0 = 0 := by
    rw [hg'.self_of_nhds, abs_zero, neg_zero]
  rcases hg2 with hd | ⟨s, hs⟩
  · have h3 : DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 :=
      hd.congr_of_eventuallyEq (hg'.mono fun y hy => hy.symm)
    exact not_differentiableAt_abs_zero
      ((h3.neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (neg_neg |y|).symm))
  · rcases Metric.eventually_nhds_iff.mp (hs.and hg') with ⟨ε, hε, hball⟩
    obtain ⟨h1a, h1b⟩ := @hball (ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
      linarith)
    obtain ⟨h2a, h2b⟩ := @hball (-ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith : -ε / 2 < 0)]
      linarith)
    rw [h1b, abs_of_pos (by linarith : (0:ℝ) < ε / 2), g0] at h1a
    rw [h2b, abs_of_neg (by linarith : -ε / 2 < 0), g0] at h2a
    linarith
