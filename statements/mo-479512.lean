import Mathlib

/-!
# Incidence coefficients for normal currents

The question asks for an analogue of cellular incidence for currents and
explicitly allows restricting to finite-mass currents with finite boundary
mass. On finite-dimensional real Euclidean spaces, use compactly supported
smooth differential forms as tests, with the pointwise comass norm. The
answer of Daniel Shapero proposes the sign of the difference between the
masses of the sum and difference of the boundary with the tested current.

Source: https://mathoverflow.net/questions/479512/incidence-coefficients-in-homological-integration-theory
Answer: https://mathoverflow.net/a/480246

The assertion records orientation reversal and recovery of an isolated
boundary coefficient. It also tests both endpoint orientations and a
non-face on the current of integration over the unit interval.
-/

open scoped Distributions BoundedContinuousFunction

namespace OMA.S_mo_479512

abbrev FormValue (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

abbrev TestForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  𝓓((⊤ : TopologicalSpace.Opens E), FormValue E k)

abbrev Current (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  TestForm E k →L[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- Exterior derivative on smooth compactly supported test forms. -/
noncomputable def exterior : TestForm E k →L[ℝ] TestForm E (k+1) :=
  (TestFunction.postcompCLM (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)).comp
    (TestFunction.fderivCLM ℝ ⊤ ⊤)

/-- The boundary acts by testing against the exterior derivative. -/
noncomputable def boundary (T : Current E (k+1)) : Current E k := T.comp exterior

/-- The attainable absolute values on test forms bounded by one in comass. -/
def unitValues (T : Current E k) : Set ℝ :=
  Set.range fun ω : {ω : TestForm E k // ∀ x, ‖ω x‖ ≤ 1} => |T ω.val|

def FiniteMass (T : Current E k) : Prop := BddAbove (unitValues T)

noncomputable def mass (T : Current E k) : ℝ := sSup (unitValues T)

def Normal (T : Current E (k+1)) : Prop := FiniteMass T ∧ FiniteMass (boundary T)

/-- The signed difference of masses proposed in the answer. -/
noncomputable def incidence (σ : Current E (k+1)) (τ : Current E k) : ℝ :=
  Real.sign (mass (boundary σ + τ) - mass (boundary σ - τ))

/-- Evaluation of a zero-form gives the current of a positively oriented point. -/
noncomputable def point (x : ℝ) : Current ℝ 0 :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ))

/-- Integration over the oriented unit interval. -/
noncomputable def intervalCurrent : Current ℝ 1 :=
  let integrate : (ℝ →ᵇ FormValue ℝ 1) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in (0 : ℝ)..1, f x (fun _ => 1)
      map_add' := by
        intro f g
        have hf : Continuous (fun x => f x (fun _ => (1 : ℝ))) := by fun_prop
        have hg : Continuous (fun x => g x (fun _ => (1 : ℝ))) := by fun_prop
        simpa only [BoundedContinuousFunction.add_apply, ContinuousAlternatingMap.add_apply]
          using intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
      map_smul' := by
        intro c f
        simpa only [BoundedContinuousFunction.smul_apply, ContinuousAlternatingMap.smul_apply,
          RingHom.id_apply, smul_eq_mul] using
          intervalIntegral.integral_const_mul c (fun x : ℝ => f x (fun _ => (1 : ℝ))) (a := 0) (b := 1) }
  let integrateCLM : (ℝ →ᵇ FormValue ℝ 1) →L[ℝ] ℝ :=
    integrate.mkContinuous 1 (by
      intro f
      rw [one_mul]
      have hnorm : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f x (fun _ => (1 : ℝ))‖ ≤ ‖f‖ := by
        intro x _
        have h := (f x).le_opNorm (fun _ => (1 : ℝ))
        simp only [Finset.prod_const, norm_one, one_pow, mul_one] at h
        exact h.trans (f.norm_coe_le_norm x)
      simpa [integrate] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm)
  integrateCLM.comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

/-- The incidence is signed, respects reversal, and gives the isolated boundary
coefficient. For the unit interval it assigns the usual signs to its two
endpoints and zero to a point outside the boundary. -/
theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {k : ℕ} (σ : Current E (k+1)) (τ : Current E k),
      Normal σ → FiniteMass τ →
      FiniteMass (boundary σ + τ) ∧ FiniteMass (boundary σ - τ) ∧
      incidence σ τ ∈ ({-1, 0, 1} : Set ℝ) ∧ incidence σ (-τ) = -incidence σ τ ∧
      incidence (-σ) τ = -incidence σ τ) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {k : ℕ} (σ : Current E (k+1)) (τ ρ : Current E k) (c : ℝ),
      Normal σ → FiniteMass τ → FiniteMass ρ →
      mass τ > 0 → boundary σ = c • τ + ρ →
      (∀ a : ℝ, mass (ρ + a • τ) = mass ρ + |a| * mass τ) →
      incidence σ τ = Real.sign c) ∧
    (Normal intervalCurrent ∧ (∀ x : ℝ, FiniteMass (point x)) ∧
      incidence intervalCurrent (point 0) = -1 ∧
      incidence intervalCurrent (point 1) = 1 ∧
      incidence intervalCurrent (point 2) = 0) := by
  sorry

end OMA.S_mo_479512
