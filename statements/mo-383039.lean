import Mathlib

/-!
# Rational functions integral over the local ring are locally bounded

https://mathoverflow.net/questions/383039

This is the direction raised in the question and explained by the Cauchy
root bound in the answer. If a rational function satisfies a monic relation
whose coefficients are regular at a point, it is bounded near the point on
its domain of definition. In particular, Kollár's extension property for
locally bounded rational functions implies integral closedness.
-/

open Filter Topology Polynomial

namespace OMA.S_mo_383039

def RegularAt {n : ℕ} {V : Set (Fin n → ℂ)} (v : V) (f : V → ℂ) : Prop :=
  ∃ a b : MvPolynomial (Fin n) ℂ, MvPolynomial.eval v.val b ≠ 0 ∧
    f =ᶠ[𝓝 v] fun w => MvPolynomial.eval w.val a / MvPolynomial.eval w.val b

theorem main : ∀ {n : ℕ} {V : Set (Fin n → ℂ)} (v : V)
    (g h : MvPolynomial (Fin n) ℂ) (q : Polynomial (V → ℂ)),
    q.Monic →
    (∀ i, RegularAt v (q.coeff i)) →
    (∀ᶠ w in 𝓝 v, MvPolynomial.eval w.val h ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : V => ℂ) w)
        (MvPolynomial.eval w.val g / MvPolynomial.eval w.val h) = 0) →
    ∃ C : ℝ, ∀ᶠ w in 𝓝 v, MvPolynomial.eval w.val h ≠ 0 →
      ‖MvPolynomial.eval w.val g / MvPolynomial.eval w.val h‖ ≤ C := by
  sorry

end OMA.S_mo_383039
