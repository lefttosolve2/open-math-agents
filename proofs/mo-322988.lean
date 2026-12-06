import OMAStatements.S_mo_322988
import Mathlib

-- Problem: Toeplitz covariance matrices for sliding windows (MathOverflow 322988)
-- Upstream: formal-conjectures statements/mo-322988.lean (declaration OMA.S_mo_322988.main)
-- (1) If the window matrix does not depend on t, entry (k, l) equals entry (i, j) of the window
-- at t = k - i, i.e. entry (i, j) at t = 0 whenever k - l = i - j. (2) On Bool with the uniform
-- measure let Z = ±1, X 2 = -Z and X t = Z otherwise: all X t have the law of Z (Z ∘ not = -Z),
-- variance 1, but cov(X 0, X 1) = 1 ≠ -1 = cov(X 1, X 2).

open MeasureTheory ProbabilityTheory

namespace OMA.P322988

/-- The uniform probability measure on `Bool`. -/
noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

theorem μB_single (a : Bool) : μB {a} = 2⁻¹ := by
  rw [μB, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a),
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

theorem integral_μB (f : Bool → ℝ) : ∫ b, f b ∂μB = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, measureReal_def, measureReal_def,
    μB_single, μB_single]
  simp
  ring

/-- The sign variable. -/
def Z (b : Bool) : ℝ := if b then 1 else -1

/-- The process: `X 2 = -Z`, `X t = Z` otherwise. -/
def X (t : ℤ) (b : Bool) : ℝ := if t = 2 then -Z b else Z b

theorem map_not : μB.map not = μB := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton a)]
  have : not ⁻¹' {a} = {!a} := by
    ext b
    cases a <;> cases b <;> simp
  rw [this, μB_single, μB_single]

end OMA.P322988

open OMA.P322988 OMA.S_mo_322988 in
theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  refine ⟨?_, ⟨Bool, inferInstance, μB, X, 1, inferInstance, one_pos, ?_, ?_⟩⟩
  · intro Ω _ μ Y _ _ hW i j k l hijkl
    have := congrFun (congrFun (hW (((k : ℕ) : ℤ) - ((i : ℕ) : ℤ))) i) j
    simp only [windowCovariance] at this ⊢
    have e1 : ((k : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((i : ℕ) : ℤ) = 0 + ((k : ℕ) : ℤ) := by ring
    have e2 : ((k : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) = 0 + ((l : ℕ) : ℤ) := by omega
    rw [e1, e2] at this
    exact this.symm
  · intro t
    refine ⟨MemLp.of_discrete, ?_, ?_⟩
    · by_cases ht : t = 2
      · simp [covariance, integral_μB, X, Z, ht]
      · simp [covariance, integral_μB, X, Z, ht]
    · by_cases ht : t = 2
      · have e1 : X t = Z ∘ not := by
          funext b
          cases b <;> simp [X, Z, ht]
        have e0 : X 0 = Z := by
          funext b
          simp [X]
        rw [e1, e0, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, map_not]
      · have e1 : X t = X 0 := by
          funext b
          simp [X, ht]
        rw [e1]
  · intro h
    have := h 0 1 1 2 (by norm_num)
    simp [windowCovariance, covariance, integral_μB, X, Z] at this
    norm_num at this
