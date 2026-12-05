import OMAStatements.S_arxiv_2108_03188

-- Problem: Plethysms of Chromatic and Tutte Symmetric Functions
-- Upstream: formal-conjectures statements/arxiv-2108.03188.lean:0 (declaration OMA.S_arxiv_2108_03188.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open PowerSeries Finset.HasAntidiagonal
open OMA.S_arxiv_2108_03188

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma hs_of (a : PowerSeries R) (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero ha

lemma E_const (a : PowerSeries R) (ha : constantCoeff a = 0) :
    constantCoeff ((exp R).subst a) = 1 := by
  have h1 : constantCoeff (subst a (exp R - 1)) = 0 :=
    constantCoeff_subst_eq_zero ha _ (by simp [constantCoeff_exp])
  have h2 : subst a (exp R - 1) = subst a (exp R) - 1 := by
    rw [← coe_substAlgHom (hs_of a ha), map_sub, map_one]
  rw [h2, map_sub, map_one] at h1
  exact sub_eq_zero.mp h1

lemma E_deriv (a : PowerSeries R) (ha : constantCoeff a = 0) :
    d⁄dX R ((exp R).subst a) = (exp R).subst a * d⁄dX R a := by
  rw [derivative_subst (hs_of a ha), derivative_exp]

lemma unit_succ (n : ℕ) : IsUnit ((n : R) + 1) := by
  refine IsUnit.of_mul_eq_one (algebraMap ℚ R (1 / ((n : ℚ) + 1))) ?_
  rw [← map_natCast (algebraMap ℚ R), ← map_one (algebraMap ℚ R), ← map_add, ← map_mul]
  congr 1
  field_simp

lemma ode_unique (Y Z D : PowerSeries R) (h0 : constantCoeff Y = constantCoeff Z)
    (hY : d⁄dX R Y = Y * D) (hZ : d⁄dX R Z = Z * D) : Y = Z := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    · have eY := coeff_derivative Y n
      have eZ := coeff_derivative Z n
      rw [hY, coeff_mul] at eY
      rw [hZ, coeff_mul] at eZ
      have hsum : ∑ p ∈ antidiagonal n, coeff p.1 Y * coeff p.2 D =
          ∑ p ∈ antidiagonal n, coeff p.1 Z * coeff p.2 D := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [ih p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      have : coeff (n + 1) Y * ((n : R) + 1) = coeff (n + 1) Z * ((n : R) + 1) := by
        rw [← eY, ← eZ, hsum]
      exact (unit_succ n).mul_right_cancel this

lemma E_add (a b : PowerSeries R) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp R).subst (a + b) = (exp R).subst a * (exp R).subst b := by
  have hab : constantCoeff (a + b) = 0 := by simp [ha, hb]
  apply ode_unique _ _ (d⁄dX R (a + b))
  · rw [E_const _ hab, map_mul, E_const _ ha, E_const _ hb, mul_one]
  · exact E_deriv _ hab
  · rw [Derivation.leibniz, E_deriv _ ha, E_deriv _ hb, map_add, smul_eq_mul, smul_eq_mul]
    ring

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have hadd : ∀ e : Bool, powerSumLog (p + q) e = powerSumLog p e + powerSumLog q e := by
    intro e
    ext m
    rcases m with _ | m
    · simp [powerSumLog, coeff_mk]
    · simp only [powerSumLog, coeff_mk, map_add, Pi.add_apply]
      ring
  have hc : ∀ (r : ℕ → R) (e : Bool), constantCoeff (powerSumLog r e) = 0 := by
    intro r e
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [powerSumLog, coeff_mk]
  have key : ∀ e : Bool, symmetricSeries (p + q) e = symmetricSeries p e * symmetricSeries q e := by
    intro e
    unfold symmetricSeries
    rw [hadd, E_add _ _ (hc p e) (hc q e)]
  exact ⟨by rw [key, coeff_mul], by rw [key, coeff_mul]⟩
