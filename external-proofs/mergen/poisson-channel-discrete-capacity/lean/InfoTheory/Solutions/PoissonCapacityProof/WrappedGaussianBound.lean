import InfoTheory.Solutions.PoissonCapacityProof.ThetaSeries
import InfoTheory.Solutions.PoissonCapacityProof.GaussianFourier

open scoped BigOperators

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- A bound of `C / L` on each unit cell gives a period-independent bound on
the wrapped mixture's density relative to uniform measure. -/
theorem wrappedGaussianMixture_uniform_bound {k : ℕ} (L : ℕ) (hL : 0 < L)
    (z w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (L : ℝ)) (C : ℝ)
    (hcell : ∀ j : ℤ, (∑ i, if ⌊z i⌋ = j then w i else 0) ≤ C / (L : ℝ))
    (u : UnitAddCircle) :
    ‖wrappedGaussianMixture (L : ℝ) z w u‖ ≤
      (2 * (∑' j : ℤ, gaussianCellMajorant j) / Real.sqrt (2 * Real.pi)) * C := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hnorm : 0 < Real.sqrt (2 * Real.pi) := by positivity
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [wrappedGaussianMixture_apply hL' z w, Complex.norm_real, Real.norm_of_nonneg]
  · calc
      _ ≤ ((L : ℝ) / Real.sqrt (2 * Real.pi)) *
          (2 * (C / (L : ℝ)) * (∑' j : ℤ, gaussianCellMajorant j)) := by
        exact mul_le_mul_of_nonneg_left
          (gaussian_sum_bound_of_cell_mass L hL.ne' z w hw _
            (modular_cell_mass_le_twice L z w hw hz _ hcell) ((L : ℝ) * r))
          (div_nonneg hL'.le hnorm.le)
      _ = _ := by
        field_simp [hL'.ne', hnorm.ne']
  · refine mul_nonneg (div_nonneg hL'.le hnorm.le) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (hw i) (tsum_nonneg fun _ => (Real.exp_pos _).le)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
