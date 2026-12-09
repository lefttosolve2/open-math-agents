import Mathlib

/-!
# Equality of strength and sums of differential operators

Source: https://mathoverflow.net/questions/266734
Credit: @MattGaiser

A constant-coefficient operator is represented by its complex polynomial
symbol. The derivative sum includes every multi-index: indices exceeding the
total degree have zero derivative, so the finite box used here is exact.
The squared magnitudes and two-sided domination are equivalent to boundedness
of the two ratios of the square-root magnitudes, with the usual comparison
convention for zero symbols. Renaming into disjoint coordinates represents the
operator sum on the product. The statement quantifies over all dimensions and
all complex polynomial symbols. The source also asks for possible conditions
in the event of a negative answer.
-/

open scoped BigOperators
noncomputable section
namespace OMA.S_mo_266734
open MvPolynomial

def derivative {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  (List.ofFn (fun i : Fin n => i)).foldl (fun q i => (pderiv i)^[a i] q) p

def magnitudeSq {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n → Fin (p.totalDegree+1), ‖eval (fun i => (x i : ℂ)) (derivative p (fun i => (a i).val))‖ ^ 2

def stronger {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, magnitudeSq p x ≤ C * magnitudeSq q x

def equalStrength {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) : Prop := stronger p q ∧ stronger q p

def plus {m n : ℕ} (p : MvPolynomial (Fin m) ℂ) (q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (m+n)) ℂ :=
  rename (Fin.castAdd n) p + rename (Fin.natAdd m) q

def claim : Prop := ∀ m n : ℕ, ∀ p p' : MvPolynomial (Fin m) ℂ, ∀ q q' : MvPolynomial (Fin n) ℂ,
  equalStrength p p' → equalStrength q q' → equalStrength (plus p q) (plus p' q')

theorem main : claim := by
  sorry

end OMA.S_mo_266734
