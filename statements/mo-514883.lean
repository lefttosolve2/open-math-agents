import Mathlib

/-!
# MathOverflow 514883: Qualitative data about restrictions of automorphisms to characteristic subgroups of free groups

Source: https://mathoverflow.net/questions/514883
Credit: @YevhenDiachenko0

The post asks: if an automorphism `φ` of a finitely generated free group `F` induces a matrix
`M = φ^ab` on the abelianization with `M^k = I`, and `N` is a finite index characteristic subgroup
of `F`, does the restriction `φ|_N` "do too", i.e. does `(φ|_N)^ab` also have finite order?

Conventions: `F = FreeGroup (Fin n)`; the induced maps on abelianizations are
`Abelianization.map`; `ψ : N →* N` is the restriction of `φ` to `N` (it exists because `N` is
characteristic, and is pinned down by `(ψ x : F) = φ x`). We state the weakest natural reading:
from `(φ^ab)^k = id` for some `k ≥ 1` conclude that `(ψ^ab)^m = id` for some `m ≥ 1`.
The literal reading with the same exponent `k` implies this one, so a refutation of this
statement refutes both readings.
-/

namespace OMA.S_mo_514883

theorem main :
    ∀ (n : ℕ) (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (N : Subgroup (FreeGroup (Fin n))),
      N.Characteristic → N.FiniteIndex →
      ∀ (ψ : N →* N), (∀ x : N, (ψ x : FreeGroup (Fin n)) = φ x) →
      ∀ k : ℕ, 0 < k → (⇑(Abelianization.map φ.toMonoidHom))^[k] = id →
      ∃ m : ℕ, 0 < m ∧ (⇑(Abelianization.map ψ))^[m] = id := by
  sorry

end OMA.S_mo_514883
