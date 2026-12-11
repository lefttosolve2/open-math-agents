import Mathlib

/-!
# The free metabelian group and finite presentability

Source: https://mathoverflow.net/questions/506511
Credit: Sh.M1972 (MathOverflow question); Gilbert Baumslag (non-finite presentability).
See https://doi.org/10.1017/S1446788700014750.

The metabelian variety is defined by the single outer-commutator identity
[[x₁,x₂],[x₃,x₄]] = 1. Its free group on n generators is the quotient of
the free group by its second derived subgroup. This gives a counterexample
to the single-identity claim for every n ≥ 2.
-/

namespace OMA.S_mo_506511

abbrev FreeMetabelian (n : ℕ) :=
  FreeGroup (Fin n) ⧸
    ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆

theorem main :
    ∀ n : ℕ, 2 ≤ n → ¬ Group.IsFinitelyPresented (FreeMetabelian n) := by
  sorry

end OMA.S_mo_506511
