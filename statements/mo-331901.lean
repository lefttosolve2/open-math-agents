import Mathlib

/-! # Ramification concept in complex analysis and algebraic number theory
https://mathoverflow.net/questions/331901

Use the extension of rational function fields given by `T ↦ P(X)` and the associated polynomial map of Riemann surfaces. At each affine point compare the analytic order with the exponent of the corresponding prime in the extended base prime ideal.
-/
namespace OMA.S_mo_331901
open Polynomial
noncomputable def pointPrime (a : ℂ) : Ideal ℂ[X] := Ideal.span {X - C a}
noncomputable def pull (P : ℂ[X]) : ℂ[X] →+* ℂ[X] := (aeval P).toRingHom
abbrev F := FractionRing ℂ[X]
theorem main : ∀ P : ℂ[X], 0 < P.natDegree → ∃ i : F →+* F,
    (∀ Q : ℂ[X], i (algebraMap ℂ[X] F Q) = algebraMap ℂ[X] F (pull P Q)) ∧
    ∀ a : ℂ, ∃ e : ℕ, 0 < e ∧ analyticOrderAt (fun z : ℂ => P.eval z - P.eval a) a = e ∧
      (pointPrime a).IsPrime ∧ Ideal.comap (pull P) (pointPrime a) = pointPrime (P.eval a) ∧
      ∀ n : ℕ, Ideal.map (pull P) (pointPrime (P.eval a)) ≤ pointPrime a ^ n ↔ n ≤ e := by sorry
end OMA.S_mo_331901