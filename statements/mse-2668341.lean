import Mathlib

/-!
# Julia and Fatou analogues for the maps in Mathematics Stack Exchange 2668341

This construction treats Julia and Fatou analogues for the given
nonmeromorphic family in both the state space and the phase-angle
parameter space, with initial state zero in the parameter space.
The source specifies a positive integer exponent. The real phase-angle
parameter includes the integer samples.
At parameter or phase points where the original iteration would encounter
its pole, the finite-plane sequence is undefined, so its orbit families are
defined on the corresponding subspaces of points with all iterates available.

The Fatou locus is the largest open set where the corresponding family of
orbits is equicontinuous in the spherical uniformity. Its complement is the
Julia locus. The theorem establishes a continuous Riemann-sphere
extension for every nondegenerate
orientation, including every positive integer depth, and accounts for the
degenerate depth zero on the original finite-plane domain. At depth zero
and exponent one, every admissible starting state converges to the same
point on the imaginary axis. The fine geometry of the plotted locus,
including any fractal dimension, remains a separate question.

Source: https://math.stackexchange.com/questions/2668341/can-i-define-the-julia-and-fatou-sets-of-a-complex-non-rational-function-if-not
-/

open Filter OnePoint Set Uniformity
open scoped Topology Pointwise

namespace OMA.S_mse_2668341

abbrev Sphere := OnePoint ℂ

abbrev Regular := {a : ℝ // Real.sin a ≠ 0 ∧ Real.cos a ≠ 0}

noncomputable def twist (a : ℝ) (z : ℂ) : ℂ :=
  ⟨Real.sin a * z.im, Real.cos a * z.re⟩

noncomputable def sphereInv : Sphere → Sphere :=
  fun p => p.elim (↑(0 : ℂ)) (fun z => if z = 0 then ∞ else ↑(z⁻¹ : ℂ))

noncomputable def rationalPart (t : ℕ) (z : Sphere) : Sphere :=
  sphereInv ((z.map (fun w => w + 1)).map (fun w => w ^ t))

noncomputable def lifted (a : Regular) (t : ℕ) (z : Sphere) : Sphere :=
  (rationalPart t z).map (twist a)

noncomputable def finiteStep (a : ℝ) (t : ℕ) (z : ℂ) : ℂ :=
  twist a (1 / (z + 1) ^ t)

abbrev AvailablePhase (a : ℝ) (t : ℕ) :=
  {z : ℂ // ∀ n : ℕ, (finiteStep a t)^[n] z ≠ -1}

abbrev AvailableParameter (t : ℕ) :=
  {a : ℝ // ∀ n : ℕ, (finiteStep a t)^[n] (0 : ℂ) ≠ -1}

noncomputable def phaseStep (a : ℝ) (t : ℕ) (z : AvailablePhase a t) :
    AvailablePhase a t :=
  ⟨finiteStep a t z.val, fun n => by simpa only [Function.iterate_succ_apply] using z.property (n + 1)⟩

noncomputable def phaseOrbit (a : ℝ) (t n : ℕ) (z : AvailablePhase a t) : Sphere :=
  ↑(((phaseStep a t)^[n] z).val)

noncomputable def parameterOrbit (t n : ℕ) (a : AvailableParameter t) : Sphere :=
  ↑((finiteStep a.val t)^[n] (0 : ℂ))

noncomputable local instance : UniformSpace Sphere := uniformSpaceOfCompactR1

def fatou {X : Type*} [TopologicalSpace X] (orbit : ℕ → X → Sphere) : Set X :=
  interior {z | EquicontinuousAt orbit z}

def julia {X : Type*} [TopologicalSpace X] (orbit : ℕ → X → Sphere) : Set X :=
  (fatou orbit)ᶜ

theorem main :
    (∀ t : ℕ, 0 < t →
      Continuous (fun p : Regular × Sphere => lifted p.1 t p.2) ∧
      ∀ (a : Regular) (z : ℂ), z ≠ -1 → lifted a t (↑z) = ↑(finiteStep a t z)) ∧
    (∀ (a : ℝ) (t : ℕ),
      (∀ n, Continuous (phaseOrbit a t n)) ∧
      IsOpen (fatou (phaseOrbit a t)) ∧ IsClosed (julia (phaseOrbit a t)) ∧
      (phaseStep a t) ⁻¹' fatou (phaseOrbit a t) ⊆ fatou (phaseOrbit a t)) ∧
    (∀ t : ℕ,
      (∀ n, Continuous (parameterOrbit t n)) ∧
      IsOpen (fatou (parameterOrbit t)) ∧ IsClosed (julia (parameterOrbit t))) ∧
    (∀ (t : ℕ) (z : ℂ), z ≠ -1 → ∀ n : ℕ, (finiteStep 0 t)^[n] z ≠ -1) ∧
    (∀ a : ℕ, 0 < a → Real.sin a ≠ 0 ∧ Real.cos a ≠ 0) ∧
    (∃ q : ℝ, q ^ 3 + q = 1 ∧ ∀ z : ℂ, z ≠ -1 →
      Tendsto (fun n : ℕ => (finiteStep 0 1)^[n] z) atTop (𝓝 ⟨0, q⟩)) := by
  sorry

end OMA.S_mse_2668341
