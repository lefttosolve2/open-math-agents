import Mathlib

/-!
# Extension of invariant distributions on a p-adic space

Source: https://mathoverflow.net/questions/279930
Credit: @romechenko

The quotient parameter on the open torus is t = z/(xy). To regularize the
orbital integral over x and y, subtract the value at (x,y,0). For each fixed
t the difference vanishes when x or y is sufficiently small on the support.
The test functions are locally constant with compact support.
-/

namespace OMA.S_mo_279930

open MeasureTheory

abbrev Punctured (F : Type*) [Field F] := {v : F × F × F // v ≠ 0}
abbrev OpenTorus (F : Type*) [Field F] := Fˣ × Fˣ × Fˣ
abbrev Functional (Y : Type*) := (Y → ℂ) →ₗ[ℂ] ℂ

/-- Every linear functional on the test space has an algebraic extension to
the ambient function space. Only values on test functions enter invariance
and restriction. -/
def IsTest {Y : Type*} [TopologicalSpace Y] (f : Y → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f

def point {F : Type*} [Field F] (x y : Fˣ) (z : F) : Punctured F :=
  ⟨((x : F), (y : F), z), fun h => Units.ne_zero x (congrArg Prod.fst h)⟩

def actOpen {F : Type*} [Field F] (a b : Fˣ) (u : OpenTorus F) : OpenTorus F :=
  (a * u.1, b * u.2.1, a * b * u.2.2)

def actPunctured {F : Type*} [Field F] (a b : Fˣ) (u : Punctured F) : Punctured F := by
  refine ⟨((a : F) * u.val.1, (b : F) * u.val.2.1, (a : F) * (b : F) * u.val.2.2), ?_⟩
  intro h
  have hx : (a : F) * u.val.1 = 0 := congrArg Prod.fst h
  have hy : (b : F) * u.val.2.1 = 0 := congrArg (fun w : F × F × F => w.2.1) h
  have hz : (a : F) * (b : F) * u.val.2.2 = 0 :=
    congrArg (fun w : F × F × F => w.2.2) h
  exact u.property (Prod.ext ((mul_eq_zero.mp hx).resolve_left (Units.ne_zero a))
    (Prod.ext ((mul_eq_zero.mp hy).resolve_left (Units.ne_zero b))
      ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (Units.ne_zero a) (Units.ne_zero b)))))

noncomputable def extendByZero {F : Type*} [Field F]
    (f : OpenTorus F → ℂ) (u : Punctured F) : ℂ := by
  classical
  exact if hx : u.val.1 ≠ 0 then
    if hy : u.val.2.1 ≠ 0 then
      if hz : u.val.2.2 ≠ 0 then f (Units.mk0 _ hx, Units.mk0 _ hy, Units.mk0 _ hz)
      else 0
    else 0
  else 0

def InvariantOnOpen {F : Type*} [NormedField F] (T : Functional (OpenTorus F)) : Prop :=
  ∀ (a b : Fˣ) (f : OpenTorus F → ℂ), IsTest f → T (fun u => f (actOpen a b u)) = T f

def InvariantOnPunctured {F : Type*} [NormedField F] (T : Functional (Punctured F)) : Prop :=
  ∀ (a b : Fˣ) (f : Punctured F → ℂ), IsTest f →
    T (fun u => f (actPunctured a b u)) = T f

def parameter {F : Type*} [Field F] (u : OpenTorus F) : Fˣ :=
  u.2.2 / (u.1 * u.2.1)

def supportOfRestriction {F : Type*} [NormedField F]
    (T : Functional (Punctured F)) : Set (OpenTorus F) :=
  {u | ∀ V : Set (OpenTorus F), IsOpen V → u ∈ V →
    ∃ f : OpenTorus F → ℂ, IsTest f ∧ Function.support f ⊆ V ∧ T (extendByZero f) ≠ 0}

def orbitalDifference {F : Type*} [Field F] (f : Punctured F → ℂ) (t : Fˣ)
    (xy : Fˣ × Fˣ) : ℂ :=
  f (point xy.1 xy.2 ((t : F) * (xy.1 : F) * (xy.2 : F))) - f (point xy.1 xy.2 0)

noncomputable def regularizedOrbitalIntegral {F : Type*} [Field F] [MeasurableSpace Fˣ]
    (ν : Measure Fˣ) (f : Punctured F → ℂ) (t : Fˣ) : ℂ :=
  ∫ xy, orbitalDifference f t xy ∂ ν.prod ν

/-- Every invariant distribution on the open torus extends. The possible
supports on the open torus are the preimages of closed sets in the
orbit parameter. In particular the additive-character densities extend. -/
theorem main :
    ∀ (F : Type*) [NontriviallyNormedField F] [LocallyCompactSpace F]
      [TotallyDisconnectedSpace F] [SecondCountableTopology F]
      [MeasurableSpace Fˣ] [BorelSpace Fˣ] (ν : Measure Fˣ) [Measure.IsHaarMeasure ν],
    (∀ (f : Punctured F → ℂ), IsTest f → ∀ t : Fˣ,
      Integrable (orbitalDifference f t) (ν.prod ν)) ∧
    (∀ T₀ : Functional (OpenTorus F), InvariantOnOpen T₀ →
      ∃ (T : Functional (Punctured F)) (quotientFunctional : Functional Fˣ), InvariantOnPunctured T ∧
        (∀ f : OpenTorus F → ℂ, IsTest f → T (extendByZero f) = T₀ f) ∧
        (∀ f : Punctured F → ℂ, IsTest f → T f = quotientFunctional (regularizedOrbitalIntegral ν f))) ∧
    (∀ T : Functional (Punctured F), InvariantOnPunctured T →
      ∃ C : Set Fˣ, IsClosed C ∧ supportOfRestriction T = parameter ⁻¹' C) ∧
    (∀ C : Set Fˣ, IsClosed C →
      ∃ T : Functional (Punctured F), InvariantOnPunctured T ∧
        supportOfRestriction T = parameter ⁻¹' C) ∧
    (∀ ψ : AddChar F ℂ, Continuous ψ →
      ∃ T : Functional (Punctured F), InvariantOnPunctured T ∧
        ∀ f : OpenTorus F → ℂ, IsTest f →
          T (extendByZero f) = ∫ u, f u * ψ (parameter u : F) ∂ ν.prod (ν.prod ν)) := by
  sorry

end OMA.S_mo_279930
