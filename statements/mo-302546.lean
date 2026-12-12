import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A coefficient criterion for a Bogovskii right inverse

Source: https://mathoverflow.net/questions/302546
Credit: user114232 (question), @siddsg7 (criterion and proof).

We consider constant real matrices Aᵢ with m rows and k columns. The
necessary and sufficient condition is full row rank of the vertical
stack of the Aᵢ. This is expressed by solvability on every standard
basis vector of the stacked target. In the scalar-output case the d
coefficient rows must be linearly independent.

As in the question, assume the usual scalar Bogovskii theorem on Ω.
We work on any nonempty bounded open set supporting that theorem,
in particular every bounded Lipschitz domain of the question. A
normalized field for the necessity argument is recovered from the
same scalar theorem applied to a centered coordinate.

We realize W₀^{1,q} by storing the scalar field and all its weak
derivatives in L^q. Integration by parts against ambient tests imposes
the weak derivative relations on the zero extensions. This is the
usual zero-trace space on Lipschitz domains. In each direction one can
use continuous tests with a continuous directional derivative since
these and their directional derivatives are approximated uniformly on
the compact closure by mollification. In particular affine tests are
allowed. All equations of fields are equalities in L^q, i.e. a.e.

The gradient estimate uses the maximum of the component L^q norms.
This is equivalent to the usual vector norm up to dimension factors.
Its constant is the scalar Bogovskii bound times a row sum of the
matrix right inverse, hence unchanged by scaling or translating Ω.
-/

namespace OMA.S_mo_302546
open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ

structure Domain (d : ℕ) where
  Ω : Set (Point d)
  opened : IsOpen Ω
  bounded : IsCompact (closure Ω)
  q : ℝ≥0∞
  lower : 1 < q
  upper : q < ∞

variable {d : ℕ} (P : Domain d)

instance : Fact (1 ≤ P.q) := ⟨P.lower.le⟩

abbrev Field := Lp ℝ P.q (volume.restrict P.Ω)

def pair (φ : C(Point d, ℝ)) : Field P →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * φ x ∂volume.restrict P.Ω
  map_add' f g := by
    have : IsFiniteMeasure (volume.restrict P.Ω) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt
        (lt_of_le_of_lt (measure_mono subset_closure) P.bounded.measure_lt_top))
    have hi (u : Field P) : Integrable (fun x => u x * φ x) (volume.restrict P.Ω) := by
      have h : IntegrableOn u P.Ω := (Lp.memLp u).integrable P.lower.le
      exact h.mul_continuousOn_of_subset φ.continuous.continuousOn
        P.opened.measurableSet P.bounded subset_closure
    rw [← integral_add (hi f) (hi g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [hx, Pi.add_apply, add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

def W : Submodule ℝ (Field P × (Fin d → Field P)) where
  carrier := {z | ∀ (i : Fin d) (φ ψ : C(Point d, ℝ)),
    (∀ x, HasLineDerivAt ℝ φ (ψ x) x (Pi.single i 1)) →
      pair P φ (z.2 i) = -pair P ψ z.1}
  zero_mem' := by intros i φ ψ _; simp
  add_mem' := by
    intro a b ha hb i φ ψ h
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, map_add, ha i φ ψ h,
      hb i φ ψ h, neg_add]
  smul_mem' := by
    intro c a ha i φ ψ h
    simp only [Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, map_smul,
      ha i φ ψ h, smul_neg]

abbrev Data := LinearMap.ker (pair P 1)

def D (i : Fin d) : W P →ₗ[ℝ] Field P where
  toFun u := u.val.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ScalarLift (C : ℝ) : Prop :=
  ∃ B : Fin d → (Data P →ₗ[ℝ] W P), ∀ f : Data P,
    (∑ i, D P i (B i f)) = f.val ∧
    ∀ i t, ‖D P t (B i f)‖ ≤ C * ‖f‖

variable {m k : ℕ}

abbrev Rows (m d : ℕ) := Fin m × Fin d
abbrev ArrayA (m d k : ℕ) := Rows m d → Fin k → ℝ

def system (A : ArrayA m d k) (u : Fin k → W P) (a : Fin m) : Field P :=
  ∑ i : Fin d, ∑ j : Fin k, A (a,i) j • D P i (u j)

def RightInverse (A R : ArrayA m d k) : Prop :=
  ∀ p t : Rows m d, (∑ j : Fin k, A t j * R p j) = if t = p then 1 else 0

def Solvable (A : ArrayA m d k) : Prop :=
  ∀ f : Fin m → Data P, ∃ u : Fin k → W P, ∀ a, system P A u a = (f a).val

def Lift (A R : ArrayA m d k) (C : ℝ) : Prop :=
  ∃ S : Fin k → ((Fin m → Data P) →ₗ[ℝ] W P), ∀ f : Fin m → Data P,
    (∀ a, system P A (fun j => S j f) a = (f a).val) ∧
    ∀ j t, ‖D P t (S j f)‖ ≤ (∑ p : Rows m d, |R p j|) * C * ‖f‖

def Claim : Prop := ∀ (d m k : ℕ) (_ : 1 < d) (P : Domain d),
    P.Ω.Nonempty →
    ∀ C : ℝ, 0 ≤ C → ScalarLift P C → ∀ A : ArrayA m d k,
      (Solvable P A ↔ ∃ R, RightInverse A R) ∧
      (∀ R, RightInverse A R → Lift P A R C)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_302546
