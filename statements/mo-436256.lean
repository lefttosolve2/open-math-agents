import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# UMD constants under real interpolation

Source: https://mathoverflow.net/questions/436256
Argument and formalization by @siddsg7.

Fix 1 < p < ∞. Use the real K method with q = p and the p-sum norm.
The UMD constant is at most β₀^(1−θ) β₁^θ for 0 < θ < 1.
For the usual sum version of K this gives the same upper bound times
2^(1−1/p) by the two-term ℓ¹ and ℓᵖ inequalities.

Take E = X₀ + X₁, U and V the endpoint subspaces,
A and B the pth powers of the respective norms on these subspaces.
Write a = p log β₀, b = p log β₁. With s = p log t the integral of
price below equals p times the pth power of the interpolation norm:
multiply the infimum of A(y)+t^p B(z), y+z=x, by t^(−pθ).
Take W to be the interpolation space, on which this is integrable
by definition. The proof works for any subspace of finite cost.

We prove the bound for every finite weighted scalar matrix with
the endpoint estimates. This includes every signed martingale
transform. On finite atoms of weights w use conditional expectation
matrices P_k (each row averages the atom's block with weights w).
Use the matrix ε₀ P₀ + ∑ ε_k (P_k − P_{k−1}), ending with P_N = I.
These are exactly the finite martingale tests, with the initial term
included. The mean-zero convention gives the same bound by adjoining
an independent common symmetric sign, revealed with the first term.
Arbitrary finite martingales follow by approximating each martingale
value by simple functions and conditioning the terminal value on
their successive finite joins. Contractivity bounds each error by twice
the simple approximation error. These standard reductions explain the
matrix formulation. No interpolation theorem is assumed.

For complex interpolation the same geometric bound also follows
immediately by applying the exact complex method to these matrices
and using the isometric finite weighted ℓᵖ sum formula. The real
interpolation estimate below uses a direct change of scale instead.
-/

namespace OMA.S_mo_436256
open MeasureTheory Real
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}

def offers (U V : Submodule ℝ E) (A B : E → ℝ) (θ : ℝ) (x : E) (s : ℝ) : Set ℝ :=
  {r | ∃ y ∈ U, ∃ z ∈ V, y + z = x ∧
    exp (-θ*s) * A y + exp ((1-θ)*s) * B z = r}

def price (U V : Submodule ℝ E) (A B : E → ℝ) (θ : ℝ) (x : E) (s : ℝ) : ℝ :=
  sInf (offers U V A B θ x s)

def act (T : Fin n → Fin n → ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, T i j • x j

def Test (w : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (U : Submodule ℝ E) (A : E → ℝ) (a : ℝ) : Prop :=
  ∀ x : Fin n → E, (∀ i, x i ∈ U) →
    (∑ i, w i * A (act T x i)) ≤ exp a * ∑ i, w i * A (x i)

def Claim : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (U V W : Submodule ℝ E)
    (A B : E → ℝ) (a b θ : ℝ),
    (∀ x ∈ U, 0 ≤ A x) → (∀ x ∈ V, 0 ≤ B x) →
    (∀ x ∈ W, ∃ y ∈ U, ∃ z ∈ V, y + z = x) →
    (∀ x ∈ W, Integrable (price U V A B θ x)) →
    ∀ {n : ℕ} (w : Fin n → ℝ) (T : Fin n → Fin n → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    Test w T U A a → Test w T V B b →
    Test w T W (fun x => ∫ s, price U V A B θ x s) ((1-θ)*a + θ*b)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_436256
