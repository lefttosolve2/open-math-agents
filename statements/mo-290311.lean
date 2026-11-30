import Mathlib

/-!
# Uniform cancellation for rational pullbacks of Salié sums

MathOverflow question 290311, Salié branch.
https://mathoverflow.net/questions/290311

For each nonconstant rational function over a finite field of odd characteristic, the proposed
bound is linear in the field size, uniformly over finite extensions and
nonzero second arguments. The additive character is defined by the trace.
-/

namespace OMA.S_mo_290311

open scoped BigOperators

noncomputable def traceChar (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Algebra (ZMod p) F] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

noncomputable def salie {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ r : F, (quadraticChar F r : ℂ) * ψ (a * r + b / r)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    ∀ (P Q : Polynomial K), Q ≠ 0 → IsCoprime P Q →
    (∀ c : K, P ≠ Polynomial.C c * Q) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [Algebra K F] [Algebra (ZMod p) F]
        (b : F), b ≠ 0 →
        ‖∑ t : F, if Q.eval₂ (algebraMap K F) t = 0 then 0 else
            salie (traceChar p F)
              (P.eval₂ (algebraMap K F) t / Q.eval₂ (algebraMap K F) t) b‖
          ≤ C * Fintype.card F := by
  sorry

end OMA.S_mo_290311
