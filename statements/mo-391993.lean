import Mathlib

/-!
# Convergence in Sobolev capacity implies torsion convergence

Source: https://mathoverflow.net/questions/391993
Credit: @treybeathard-jpg

The Euclidean dimension is positive. Capacity is the inhomogeneous
Sobolev capacity, defined using test functions at least one almost
everywhere in an open neighborhood. This is the usual equivalent form
of the quasi-everywhere constraint on the chosen quasi-continuous
representative. The functions are extended by zero outside their
domains, with zero Dirichlet data imposed up to a set of capacity zero.

The limit domain is contained in the specified ball. The approximating
domains have no common boundedness assumption. Convergence in capacity
implies an eventual volume bound for their union with the limit domain.
The conclusion is norm convergence in the actual space L² of the ball.

The Sobolev representatives and weak derivatives are explicit. Classical
Sobolev calculus, cutoff truncation, existence of torsion, its
finite-volume L∞ bound and the finite-volume Poincaré inequality are
exposed as hypotheses. The energy estimate and limiting argument are
proved in the companion proof.
-/

namespace OMA.S_mo_391993

open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal

noncomputable def energy {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (g : α → E) : ℝ := ∫ x, ‖g x‖ ^ 2 ∂μ

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure H1 (d : ℕ) where
  value : Space d → ℝ
  grad : Space d → Space d
  square_value : MemLp value 2 volume
  square_grad : MemLp grad 2 volume
  weak_grad : ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin d,
    (∫ x, (grad x) i * φ x) =
      -(∫ x, value x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))

def Admissible {d : ℕ} (S : Set (Space d)) (v : H1 d) : Prop :=
  ∃ U : Set (Space d), IsOpen U ∧ S ⊆ U ∧ ∀ᵐ x ∂(volume.restrict U), 1 ≤ v.value x

noncomputable def capacity {d : ℕ} (S : Set (Space d)) : ℝ≥0∞ :=
  ⨅ (v : H1 d) (_ : Admissible S v), ENNReal.ofReal (energy volume v.value + energy volume v.grad)

def QuasiContinuous {d : ℕ} (u : Space d → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set (Space d), IsOpen U ∧ capacity U < ε ∧ ContinuousOn u Uᶜ

def QuasiOpen {d : ℕ} (A : Set (Space d)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set (Space d), IsOpen U ∧ A ⊆ U ∧ capacity (U \ A) < ε

def Dirichlet {d : ℕ} (A : Set (Space d)) (u : H1 d) : Prop :=
  QuasiContinuous u.value ∧ capacity {x | x ∉ A ∧ u.value x ≠ 0} = 0

def Torsion {d : ℕ} (A : Set (Space d)) (u : H1 d) : Prop :=
  Dirichlet A u ∧ ∀ v : H1 d, Dirichlet A v →
    (∫ x, ⟪u.grad x, v.grad x⟫_ℝ) = ∫ x, v.value x

def Bounded {d : ℕ} (u : H1 d) : Prop :=
  ∃ M : ℝ, ∀ᵐ x ∂(volume : Measure (Space d)), |u.value x| ≤ M

def Difference {d : ℕ} (A B : Set (Space d)) : Set (Space d) := (A \ B) ∪ (B \ A)

/-- Sobolev calculus and Dirichlet theory used for the inhomogeneous capacity.
The cutoff is the clipped quasi-continuous representative of an admissible test. -/
structure SobolevFacts (d : ℕ) : Prop where
  cap_null_union : ∀ U V : Set (Space d),
    capacity U = 0 → capacity V = 0 → capacity (U ∪ V) = 0
  cutoff : ∀ S : Set (Space d), ∀ v : H1 d, Admissible S v →
    ∃ η : H1 d, QuasiContinuous η.value ∧
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ η.value x ∧ η.value x ≤ 1) ∧
      capacity {x | x ∈ S ∧ η.value x ≠ 1} = 0 ∧
      energy volume η.value + energy volume η.grad ≤ energy volume v.value + energy volume v.grad
  sub : ∀ u v : H1 d, QuasiContinuous u.value → QuasiContinuous v.value →
    ∃ w : H1 d, QuasiContinuous w.value ∧ w.value = (fun x => u.value x - v.value x) ∧
      w.grad =ᵐ[volume] fun x => u.grad x - v.grad x
  mul : ∀ u v : H1 d, QuasiContinuous u.value → QuasiContinuous v.value → Bounded u → Bounded v →
    ∃ w : H1 d, QuasiContinuous w.value ∧ w.value = (fun x => u.value x * v.value x) ∧
      w.grad =ᵐ[volume] fun x => u.value x • v.grad x + v.value x • u.grad x
  torsion_exists : ∀ c : Space d, ∀ R > 0, ∀ A ⊆ Metric.ball c R,
    ∃ u : H1 d, Torsion A u
  torsion_bound : ∀ V : ℝ≥0∞, V < ⊤ → ∃ M > 0, ∀ A : Set (Space d), volume A ≤ V →
    ∀ u : H1 d, Torsion A u → ∀ᵐ x ∂(volume : Measure (Space d)), |u.value x| ≤ M
  poincare : ∀ V : ℝ≥0∞, V < ⊤ → ∃ C > 0, ∀ A : Set (Space d), volume A ≤ V →
    ∀ u : H1 d, Dirichlet A u → energy volume u.value ≤ C * energy volume u.grad

noncomputable def restrictL2 {d : ℕ} (B : Set (Space d)) (u : H1 d) :
    Lp ℝ 2 (volume.restrict B) :=
  (u.square_value.mono_measure Measure.restrict_le_self).toLp u.value

theorem main :
    ∀ {d : ℕ} (_hd : 0 < d) (S : SobolevFacts d)
    (c : Space d) (R : ℝ) (hR : 0 < R)
    (A : Set (Space d)) (As : ℕ → Set (Space d))
    (_hAq : QuasiOpen A) (_hAsq : ∀ n, QuasiOpen (As n))
    (hA : A ⊆ Metric.ball c R)
    (u : H1 d) (us : ℕ → H1 d) (hu : Torsion A u) (hus : ∀ n, Torsion (As n) (us n))
    (hcap : Tendsto (fun n => capacity (Difference A (As n))) atTop (𝓝 0)),
    Tendsto (fun n => restrictL2 (Metric.ball c R) (us n)) atTop
      (𝓝 (restrictL2 (Metric.ball c R) u)) := by
  sorry

end OMA.S_mo_391993
