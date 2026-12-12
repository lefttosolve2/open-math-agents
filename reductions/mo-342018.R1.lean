import OMAStatements.S_mo_342018

-- Reduction mo-342018.R1 of Mordell's theorem on rational quadrilaterals
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_342018_R1

/-- Near some normalized configuration there is no solution of the rational
square equations in the quadratic coordinate chart. The first three labels
specify the chart: the first two points are 0 and 1, and the third height
is the positive square root of `d`. -/
def H1 : Prop :=
  ∃ z : Fin 5 → ℂ, z 0 = 0 ∧ z 1 = 1 ∧ 0 < (z 2).im ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (a b : Fin 5 → ℚ) (d : ℚ), 0 < d →
        a 0 = 0 → a 1 = 1 → b 0 = 0 → b 1 = 0 → b 2 = 1 →
        (∀ i, dist (Complex.mk (a i : ℝ) (Real.sqrt (d : ℝ) * (b i : ℝ))) (z i) < ε) →
        ¬ ∃ q : Fin 5 → Fin 5 → ℚ,
          ∀ i j, (a i - a j) ^ 2 + d * (b i - b j) ^ 2 = (q i j) ^ 2

/-- The normalized rational-distance configurations have rational horizontal
coordinates and vertical coordinates rationally proportional to the third
point's height. Its square is rational. -/
def H2 : Prop :=
  ∀ w : Fin 5 → ℂ, w 0 = 0 → w 1 = 1 → 0 < (w 2).im →
    (∀ i j, ∃ q : ℚ, dist (w i) (w j) = (q : ℝ)) →
    ∃ (a b : Fin 5 → ℚ) (d : ℚ), 0 < d ∧
      a 0 = 0 ∧ a 1 = 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 1 ∧
      ∀ i, w i = Complex.mk (a i : ℝ) (Real.sqrt (d : ℝ) * (b i : ℝ))

open Filter Set
open scoped Topology

theorem main : H1 → H2 → type_of% @OMA.S_mo_342018.main := by
  intro hObstruction hChart
  obtain ⟨z, hz0, hz1, hz2, δ, hδ, hAvoid⟩ := hObstruction
  let normalized (v : Fin 5 → ℂ) (i : Fin 5) := (v i - v 0) / (v 1 - v 0)
  have hzNe : z 1 - z 0 ≠ 0 := by rw [hz1, hz0, sub_zero]; exact one_ne_zero
  have hzNormalize : normalized z = z := by
    funext i
    simp [normalized, hz0, hz1]
  have hcAnchor : Continuous (fun v : Fin 5 → ℂ => v 1 - v 0) :=
    (continuous_apply 1).sub (continuous_apply 0)
  have hcNorm : ContinuousAt normalized z := by
    apply continuousAt_pi.2
    intro i
    exact ((continuous_apply i).sub (continuous_apply 0)).continuousAt.div
      hcAnchor.continuousAt hzNe
  have hAnchor : ∀ᶠ v in 𝓝 z, v 1 - v 0 ≠ 0 :=
    hcAnchor.continuousAt.eventually (eventually_ne_nhds hzNe)
  have hPositive : ∀ᶠ v in 𝓝 z, 0 < (normalized v 2).im := by
    have h : ContinuousAt (fun v => (normalized v 2).im) z :=
      Complex.continuous_im.continuousAt.comp ((continuousAt_pi.1 hcNorm) 2)
    exact h.eventually (Ioi_mem_nhds (by simpa only [hzNormalize] using hz2))
  have hNear : ∀ᶠ v in 𝓝 z, dist (normalized v) z < δ := by
    have h := hcNorm.eventually (Metric.ball_mem_nhds (normalized z) hδ)
    simpa only [Metric.mem_ball, hzNormalize] using h
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hAnchor.and (hPositive.and hNear))
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨fun i => e (z i), ε, hε, ?_⟩
  intro p hp hRational
  let v : Fin 5 → ℂ := fun i => e.symm (p i)
  have hv : v ∈ Metric.ball z ε := by
    apply (dist_pi_lt_iff hε).2
    intro i
    simpa [v, ← e.isometry.dist_eq] using hp i
  obtain ⟨hvNe, hwIm, hwNear⟩ := hεball hv
  let w := normalized v
  have hw0 : w 0 = 0 := by simp [w, normalized]
  have hw1 : w 1 = 1 := by simp [w, normalized, hvNe]
  obtain ⟨r, hr⟩ := hRational 1 0
  have hAnchorNorm : ‖v 1 - v 0‖ = (r : ℝ) := by
    rw [← dist_eq_norm, ← e.isometry.dist_eq]
    simpa [v] using hr
  have hwRational : ∀ i j, ∃ q : ℚ, dist (w i) (w j) = (q : ℝ) := by
    intro i j
    obtain ⟨s, hs⟩ := hRational i j
    have hNorm : ‖v i - v j‖ = (s : ℝ) := by
      rw [← dist_eq_norm, ← e.isometry.dist_eq]
      simpa [v] using hs
    refine ⟨s / r, ?_⟩
    rw [dist_eq_norm, Rat.cast_div]
    change ‖(v i - v 0) / (v 1 - v 0) - (v j - v 0) / (v 1 - v 0)‖ = _
    rw [← sub_div, show v i - v 0 - (v j - v 0) = v i - v j by ring,
      norm_div, hNorm, hAnchorNorm]
  obtain ⟨a, b, d, hd, ha0, ha1, hb0, hb1, hb2, hw⟩ := hChart w hw0 hw1 hwIm hwRational
  have hClose := (dist_pi_lt_iff hδ).1 hwNear
  refine hAvoid a b d hd ha0 ha1 hb0 hb1 hb2 (fun i => ?_) ?_
  · rw [← hw i]
    exact hClose i
  choose q hq using hwRational
  refine ⟨q, fun i j => ?_⟩
  have hSquare : ((q i j : ℚ) : ℝ) ^ 2 =
      ((a i : ℝ) - (a j : ℝ)) ^ 2 +
        (Real.sqrt (d : ℝ)) ^ 2 * ((b i : ℝ) - (b j : ℝ)) ^ 2 := by
    rw [← hq i j, hw i, hw j, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [Real.sq_sqrt (by exact_mod_cast hd.le : (0 : ℝ) ≤ ↑d)] at hSquare
  exact_mod_cast hSquare.symm

end OMA.R_mo_342018_R1
