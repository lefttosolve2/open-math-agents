import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# A Taylor-jet criterion for the dimension of a zero set

Source: MathOverflow question 509270, https://mathoverflow.net/questions/509270.
Credit: @francescog91

We state the conjecture for source dimension at least the target dimension,
so the proposed dimension bound is nonnegative. The Taylor polynomial is
specified by its degree and the Peano remainder at the origin. The countable
cover uses smooth embedded coordinate patches. Each embedded submanifold
of a Euclidean space admits a countable cover by such patches.
-/

namespace OMA.S_mo_509270

open Asymptotics Filter Set Topology
open scoped ContDiff

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The Taylor polynomial at the origin through degree d. -/
def IsTaylorTruncation {n : ℕ} (d : ℕ) (g : Vec n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.totalDegree ≤ d ∧
    (fun x => g x - p.eval x) =o[𝓝 (0 : Vec n)] (fun x => ‖x‖ ^ d)

/-- A smooth embedded parametrization from an open parameter domain. -/
def IsSmoothPatch {n : ℕ} (S : Set (Vec n)) (k : ℕ) : Prop :=
  ∃ (V : Set (Vec k)) (φ : Vec k → Vec n),
    IsOpen V ∧ ContDiffOn ℝ ∞ φ V ∧
    IsEmbedding (fun v : V => φ v) ∧
    (∀ v ∈ V, Function.Injective (fderiv ℝ φ v)) ∧ S = φ '' V

theorem main :
    ∀ (n m d : ℕ), m ≤ n → 0 < d →
      ∀ (f : Vec n → Vec m) (p : Fin m → MvPolynomial (Fin n) ℝ),
        ContDiff ℝ ∞ f →
        (∀ i, IsTaylorTruncation d (fun x => f x i) (p i)) →
        Ring.KrullDimLE (n - m) (MvPolynomial (Fin n) ℝ ⧸ Ideal.span (range p)) →
        ∃ U : Set (Vec n), IsOpen U ∧ 0 ∈ U ∧
          ∃ S : ℕ → Set (Vec n),
            {x ∈ U | f x = 0} = ⋃ j, S j ∧
            ∀ j, ∃ k ≤ n - m, IsSmoothPatch (S j) k := by
  sorry

end OMA.S_mo_509270
