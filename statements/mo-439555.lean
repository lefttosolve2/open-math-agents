import Mathlib

/-!
# MathOverflow 439555: the Gaussian gap between the two largest observations

Source: https://mathoverflow.net/questions/439555
The post explicitly asks for the distribution or first two moments of the gap
as an alternative to computing the individual extreme-order moments and covariance.
The sample has n + 2 independent standard Gaussian coordinates under a finite
product measure. The gap subtracts the greatest pairwise minimum from the greatest
coordinate, so ties are counted with multiplicity. The survival function is given
for every nonnegative threshold using the ordinary standard normal distribution
function and density. The last two limits give the leading constants of both
raw gap moments. Asymptotics for these moments were posted by Iosif Pinelis.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_439555

open MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped ENNReal Topology

noncomputable def standard : Measure ℝ := gaussianReal 0 1

noncomputable def sample (n : ℕ) : Measure (Fin (n + 2) → ℝ) :=
  Measure.pi fun _ => standard

noncomputable def Φ (s : ℝ) : ℝ≥0∞ := standard (Iio s)

noncomputable def largest {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  univ.sup' univ_nonempty x

noncomputable def second {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  (univ : Finset (Fin (n + 2) × Fin (n + 2))).sup' univ_nonempty
    fun ij => if ij.1 = ij.2 then min (x 0) (x 1) else min (x ij.1) (x ij.2)

noncomputable def gap {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ := largest x - second x

noncomputable def scale (n : ℕ) : ℝ := sqrt (2 * log (n + 2))

theorem main :
    (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      sample n {x | t < gap x} =
        (n + 2 : ℝ≥0∞) * ∫⁻ y : ℝ, Φ y ^ (n + 1) * gaussianPDF 0 1 (y + t)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      Tendsto (fun n => (scale n) ^ k * ∫ x, (gap x) ^ k ∂sample n)
        atTop (𝓝 (k.factorial : ℝ))) := by
  sorry

end OMA.S_mo_439555
