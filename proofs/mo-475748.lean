import OMAStatements.S_mo_475748

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

/- With one observation and one coordinate, the norm is v²z⁴.
As the variance v increases, the events vz⁴ ≤ C decrease to the Gaussian null set z = 0. -/

namespace OMA.P475748

open S_mo_475748

private theorem scalarGram (v : Fin 1 → ℝ≥0) (z : Fin 1 × Fin 1 → ℝ) :
    ‖weightedGram (samples v z)‖ = (v 0 : ℝ)^2 * (z (0, 0))^4 := by
  let a := Real.sqrt (v 0 : ℝ) * z (0, 0)
  have hmat : weightedGram (samples v z) = Matrix.diagonal (fun _ : Fin 1 => a^4) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [weightedGram, samples, vecMulVec, a]
    ring
  rw [hmat, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp [a]
  rw [mul_pow, show Real.sqrt (v 0 : ℝ)^4 = (v 0 : ℝ)^2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg _)]]


private theorem scalarNoUniformBound (C p : ℝ) (hp : 0 < p) :
    ¬ boundAt 0 0 C p := by
  intro h
  let μ := standard 1 1
  let s (m : ℕ) : Set (Fin 1 × Fin 1 → ℝ) :=
    {z | ((m : ℝ) + 1) * (z (0, 0))^4 ≤ C}
  have lower (m : ℕ) : ENNReal.ofReal p ≤ μ (s m) := by
    let v : Fin 1 → ℝ≥0 := fun _ => (m : ℝ≥0) + 1
    refine (h v (fun _ _ _ => le_rfl)).trans (measure_mono ?_)
    intro z hz
    change ‖weightedGram (samples v z)‖ ≤ C * ((0 : ℕ) + 1 : ℝ) * (v 0 : ℝ) at hz
    simp only [scalarGram, Nat.cast_zero, zero_add, mul_one] at hz
    change ((m : ℝ) + 1) * (z (0, 0))^4 ≤ C
    have hv : (v 0 : ℝ) = (m : ℝ) + 1 := by simp [v]
    rw [← hv]
    apply le_of_mul_le_mul_left _ (show 0 < (v 0 : ℝ) by rw [hv]; positivity)
    simpa only [pow_two, mul_assoc, mul_comm (v 0 : ℝ) C] using hz
  have hs : Antitone s := by
    intro m n hmn z hz
    change ((m : ℝ) + 1) * (z (0, 0))^4 ≤ C
    change ((n : ℝ) + 1) * (z (0, 0))^4 ≤ C at hz
    exact (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr hmn) le_rfl) (by positivity)).trans hz
  have hm (m : ℕ) : MeasurableSet (s m) := by
    exact measurableSet_le
      (measurable_const.mul ((measurable_pi_apply (0, 0)).pow_const 4)) measurable_const
  have hzero : μ {z | z (0, 0) = 0} = 0 := by
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact Measure.pi_hyperplane (fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) (0, 0) 0
  have hinter : μ (⋂ m, s m) = 0 := by
    apply measure_mono_null _ hzero
    intro z hz
    change z (0, 0) = 0
    by_contra hne
    have hpos : 0 < (z (0, 0))^4 := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (C / (z (0, 0))^4)
    have hsmall : ((m : ℝ) + 1) * (z (0, 0))^4 ≤ C :=
      Set.mem_iInter.mp hz m
    have hlarge := (div_lt_iff₀ hpos).mp hm
    nlinarith
  have hle : ENNReal.ofReal p ≤ μ (⋂ m, s m) := by
    rw [hs.measure_iInter (fun m => (hm m).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    exact le_iInf lower
  exact (ENNReal.ofReal_pos.mpr hp).not_ge (hinter ▸ hle)

end OMA.P475748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  rintro ⟨⟨C, p, _, hp, h⟩, _⟩
  exact OMA.P475748.scalarNoUniformBound C p hp (h 0 0)
