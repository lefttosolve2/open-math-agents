import InfoTheory.Solutions.PoissonCapacityProof.WrappedGaussianBound
import InfoTheory.Solutions.PoissonCapacityProof.WrapStability

open scoped BigOperators Topology
open Filter MeasureTheory

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- Uniformly bounded numbers of atoms per unit length are incompatible with
    flat output and a uniform bound on the atom weight in each unit cell. -/
theorem gaussianMixture_not_tendsto_uniform
    {k L : ℕ → ℕ} (z w : (n : ℕ) → Fin (k n) → ℝ)
    (B C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hK : ∀ᶠ n in atTop, ((k n : ℕ) : ℝ) ≤ B * (L n : ℝ))
    (hw : ∀ n i, 0 ≤ w n i) (hwt : ∀ n, ∑ i, w n i = 1)
    (hz : ∀ᶠ n in atTop, ∀ i, 0 ≤ z n i ∧ z n i ≤ (L n : ℝ))
    (hcell : ∀ᶠ n in atTop, ∀ j : ℤ,
      (∑ i, if ⌊z n i⌋ = j then w n i else 0) ≤ C / (L n : ℝ)) :
    ¬ Tendsto (fun n => ∫ t, |gaussianMixtureDensity (z n) (w n) t -
      uniformPeriodDensity (L n : ℝ) t|) atTop (𝓝 0) := by
  intro hclose
  let M : ℝ := (2 * (∑' j : ℤ, gaussianCellMajorant j) /
    Real.sqrt (2 * Real.pi)) * C
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      gaussianCellMajorant_tsum_nonneg) (Real.sqrt_nonneg _)) hC
  have he : ∀ᶠ n in atTop, Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤
      (M + 1) * ∫ t, |gaussianMixtureDensity (z n) (w n) t -
        uniformPeriodDensity (L n : ℝ) t| := by
    filter_upwards [hL, hK, hz, hcell] with n hLn hKn hzn hcelln
    have hLf : 0 < (L n : ℝ) := by exact_mod_cast hLn
    exact (wrappedGaussianMixture_l2_lower hLf (z n) (w n) (hw n) (hwt n) hKn).trans
      (wrappedGaussianMixture_chiSquared_le hLf (z n) (w n) hM
        (wrappedGaussianMixture_uniform_bound (L n) hLn (z n) (w n) (hw n) hzn C hcelln))
  have hl := (tendsto_const_nhds (x := M + 1)).mul hclose
  have hzero : Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤ 0 := by
    apply ge_of_tendsto _ he
    simpa using hl
  exact (not_le_of_gt (by positivity : 0 <
     Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2)) hzero

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
