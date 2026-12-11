import Mathlib

/-!
# Does this permanent have a closed form?

Source: https://mathoverflow.net/questions/182939 (Ali)
Credit: @JamesSlash

The question asks for a closed form, "similar to the Cauchy determinant".
There are two aspects to this. We give an explicit finite formula using ordinary
univariate polynomial resultants and also settle whether the answer can be a
pure product of pairwise differences. No distinctness is assumed within a list.
Only poles of the entries are excluded.

The formula has a common squared resultant denominator. Its numerator uses
only products, signs and Sylvester determinants, with no coefficient extraction
or sum over permutations. Opposite sign vectors contribute equally.
-/

namespace OMA.S_mo_182939

open Finset Polynomial

variable {n : ℕ}

noncomputable def value (z w : Fin n → ℂ) : ℂ :=
  (Matrix.of fun i j => 1 / (z i - w j) ^ 2).permanent

noncomputable def rootsPoly (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i, (X - C (z i))

def signVal (b : Bool) : ℂ := if b then -1 else 1

/-- A signed sum of the products obtained by omitting one indexed root. -/
noncomputable def signedPoly (z : Fin n → ℂ) (e : Fin n → Bool) : ℂ[X] :=
  ∑ i, C (signVal (e i)) * ∏ k ∈ univ.erase i, (X - C (z k))

noncomputable def closedForm (z w : Fin n → ℂ) : ℂ :=
  (∑ e : Fin n → Bool, (∏ i, signVal (e i)) *
    resultant (rootsPoly w) (wronskian (signedPoly z e) (rootsPoly z))) /
  (2 ^ n * resultant (rootsPoly w) (rootsPoly z) ^ 2)

/-- A product of Cauchy type on the domain of the question. This even allows
arbitrary factors depending on the whole first list, and arbitrary dependence
on the second list in each single-row factor. In particular all products of
pairwise differences and their quotients defined on this domain have this form. -/
def CauchyProduct (n : ℕ) : Prop :=
  ∃ (A : (Fin n → ℂ) → ℂ) (B : (Fin n → ℂ) → Fin n → ℂ → ℂ),
    ∀ z w : Fin n → ℂ, (∀ i j, z i ≠ w j) →
      value z w = A z * ∏ i, B w i (z i)

theorem main :
    (∀ (n : ℕ) (z w : Fin n → ℂ), (∀ i j, z i ≠ w j) →
      value z w = closedForm z w) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ CauchyProduct n) := by
  sorry

end OMA.S_mo_182939
