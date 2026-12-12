import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# When can a global handle improve the Laplacian Shannon bound?
Source: https://mathoverflow.net/questions/225911
Credit: Turbo (question), Lovász, On the Shannon capacity of a graph
(1979) for the orthogonal representation and tensor method.
@siddsg7 (active vertex test and formalization).

Give every edge positive weight, absorbing the scale into w. The
input certificate is a Gram factor u of I − L(w), for example for
ordinary weights divided by any positive upper bound on λmax(L).
Take q to be the maximum diagonal, i.e. 1 minus the minimum weighted
degree. The row sum handle H gives the bound n q. Why does this work?
A single distinguishing coordinate forces orthogonality of whole
tensor words. The estimate therefore holds in every strong power.

The global choice considered here is to change the handle while keeping
the same Gram factor and positive correlations. There is a strict
improvement exactly when a vector v pairs nonpositively with all the
maximum-diagonal rows but positively with their full-family sum H.
This is a linear feasibility test (normalize the latter pairing to 1).
For example, when the rows are independent and the diagonal varies,
use the dual vector of any smaller-diagonal row. For a regular graph
with constant weights every row is active and no improvement of this
kind is possible. This does not assert optimality over all Gram factors.
-/
namespace OMA.S_mo_225911
open Finset
variable {n d : ℕ}

def Bound (w : Fin n → Fin n → ℝ) (b : ℝ) : Prop :=
  ∀ (m : ℕ) (C : Finset (Fin m → Fin n)),
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, x i ≠ y i ∧ w (x i) (y i) = 0) →
    (C.card : ℝ) ≤ b ^ m

def Admissible (u : Fin n → Fin d → ℝ) (q : ℝ) (h : Fin d → ℝ) : Prop :=
  ∀ i, 0 < u i ⬝ᵥ h ∧ u i ⬝ᵥ u i ≤ q * (u i ⬝ᵥ h)^2

def Claim : Prop :=
  ∀ (n d : ℕ) (w : Fin n → Fin n → ℝ) (u : Fin n → Fin d → ℝ) (q : ℝ),
  (∀ i j, 0 ≤ w i j) → (∀ i, w i i = 0) →
  (∀ i j, u i ⬝ᵥ u j = w i j + if i = j then 1 - ∑ k, w i k else 0) →
  0 < q → (∀ i, u i ⬝ᵥ u i ≤ q) → (∃ i, u i ⬝ᵥ u i = q) →
  let H := ∑ i, u i
  Bound w (q*n) ∧
  (∀ h, Admissible u q h → Bound w (q * (h ⬝ᵥ h))) ∧
  ((∃ h, Admissible u q h ∧ q * (h ⬝ᵥ h) < q*n) ↔
    ∃ v : Fin d → ℝ, 0 < H ⬝ᵥ v ∧ ∀ i, u i ⬝ᵥ u i = q → u i ⬝ᵥ v ≤ 0)

theorem main : Claim := by
  sorry
end OMA.S_mo_225911
