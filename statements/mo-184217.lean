import Mathlib

/-!
# MathOverflow 184217: expectations of two functions of order statistics

Source: https://mathoverflow.net/questions/184217
The question asks whether the difference of the two expectations tends to zero, or their ratio
tends to one, as the size of an iid sample increases. The statement asserts both limits.

The samples are initial segments of an iid sequence, with sample size n plus three. Their
common distribution has the given density on the interval from a to b. The cumulative distribution
on that interval is the integral of the density from a to the argument, with the ratio defined
where the density is positive. The value at a is zero, including when the density vanishes there.
We use monotonicity of the ratio on the interval and retain the stated strict inequality for r.
Each order statistic is the minimum, over subsets of its rank's size, of the maximum within
the subset. The encoding uses embeddings to select distinct sample indices, so ties are retained.
The two random variables use the given formulas, and expectation is the probability integral.

Already answered on MathOverflow: no answer was posted.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_184217

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

noncomputable def densityCDF (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioc a x, f y

noncomputable def densityRatio (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  densityCDF a f x / f x

noncomputable def orderStat {Ω : Type} (c : ℕ → Ω → ℝ) (n : ℕ) (j : Fin 3) (ω : Ω) : ℝ := by
  classical
  exact Finset.univ.inf'
    (⟨Fin.castLEEmb (show j.val + 1 ≤ n + 3 by omega), Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (j.val + 1) ↪ Fin (n + 3))).Nonempty)
    (fun e => Finset.univ.sup' Finset.univ_nonempty (fun i => c (e i).val ω))

noncomputable def X {Ω : Type} (r : ℝ) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 - orderStat c n 2 ω / r) ^ 2

noncomputable def Y {Ω : Type} (a θ r : ℝ) (f : ℝ → ℝ) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let S := fun j => 1 - orderStat c n j ω / r - densityRatio a f (orderStat c n j ω) / r
  (1 + θ) * (S 0) ^ 2 / 2 + (max 0 (S 1 - θ * S 0)) ^ 2 / (2 * (1 - θ))

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b θ r : ℝ) (f : ℝ → ℝ) (c : ℕ → Ω → ℝ),
    0 < a → a < b → 0 < θ → θ < 1 →
    Measurable f → IntegrableOn f (Icc a b) →
    (∀ x ∈ Ioc a b, 0 < f x) → MonotoneOn (densityRatio a f) (Icc a b) →
    b + densityRatio a f b < r →
    (∀ i, Measurable (c i)) → iIndepFun c μ →
    (∀ i, Measure.map (c i) μ =
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) →
    Tendsto (fun n : ℕ => ∫ ω, (Y a θ r f c n ω - X r c n ω) ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      (∫ ω, Y a θ r f c n ω ∂μ) / (∫ ω, X r c n ω ∂μ)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_184217
