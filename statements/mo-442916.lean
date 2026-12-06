import Mathlib

/-! Complex semisimple Lie algebra modules with non-semisimple Cartan action

https://mathoverflow.net/questions/442916

A family of lowest-weight modules thickened to first order. The three operators
are the standard generators of sl₂ in its generators-and-relations presentation;
the Cartan is spanned by h. Distinct complex parameters give nonisomorphic modules.
-/
namespace OMA.S_mo_442916
abbrev P := Polynomial ℂ
abbrev V := P × P

def LinearOperator (T : V → V) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧ (∀ (c : ℂ) x, T (c • x) = c • T x)

noncomputable def E (v : V) : V := (Polynomial.X * v.1, Polynomial.X * v.2)
noncomputable def H (a : ℂ) (v : V) : V :=
  (Polynomial.C a * v.1 + 2 * (Polynomial.X * v.1.derivative) + v.2,
   Polynomial.C a * v.2 + 2 * (Polynomial.X * v.2.derivative))
noncomputable def F (a : ℂ) (v : V) : V :=
  (-Polynomial.X * v.1.derivative.derivative - Polynomial.C a * v.1.derivative - v.2.derivative,
   -Polynomial.X * v.2.derivative.derivative - Polynomial.C a * v.2.derivative)

theorem main : ¬ FiniteDimensional ℂ V ∧
    (∀ a, LinearOperator E ∧ LinearOperator (F a) ∧ LinearOperator (H a) ∧
      (∀ v, H a (E v) - E (H a v) = (2 : ℂ) • E v) ∧
      (∀ v, H a (F a v) - F a (H a v) = (-2 : ℂ) • F a v) ∧
      (∀ v, E (F a v) - F a (E v) = H a v) ∧
      (∃ v w, w ≠ 0 ∧ H a v - a • v = w ∧ H a w = a • w)) ∧
    (∀ a b (T : V ≃ₗ[ℂ] V), (∀ v, T (E v) = E (T v)) →
      (∀ v, T (F a v) = F b (T v)) → (∀ v, T (H a v) = H b (T v)) → a = b) := by sorry
end OMA.S_mo_442916
