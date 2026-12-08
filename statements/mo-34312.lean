import Mathlib

/-!
# Iterated Killing quotients recover the solvable radical
Source: https://mathoverflow.net/questions/34312
For a finite-dimensional Lie algebra `g` over a field of characteristic zero, the asker forms
`g_1 = g / (Killing radical of g)`, `g_2 = g_1 / (Killing radical of g_1)`, and so on, and observes that
the iteration stops at a semisimple quotient (or at zero) and that the kernel of `g -> g_N` is the solvable
radical. We formalise this inside `g`: `kseq 0 = 0`, and `kseq (n+1)` is the preimage in `g` of the Killing
radical of the quotient `g / kseq n` (so `kseq n` is the kernel of `g -> g_n`).
Claim: the chain stabilises, and it stabilises at the solvable radical of `g`.
-/

namespace OMA.S_mo_34312

variable (k L : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

/-- The quotient map `L -> L / I` as a morphism of Lie algebras. -/
noncomputable def qhom (I : LieIdeal k L) : L →ₗ⁅k⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I).toLinearMap with
    map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket I x y }

/-- `kseq k L n` is the kernel of the composite `g -> g_1 -> ... -> g_n` of successive quotients
by Killing radicals. -/
noncomputable def kseq : ℕ → LieIdeal k L
  | 0 => ⊥
  | n + 1 => (LieIdeal.killingCompl k (L ⧸ kseq n) ⊤).comap (qhom k L (kseq n))

theorem main : ∀ (k L : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Module.Finite k L], ∃ N : ℕ, ∀ n : ℕ, N ≤ n → kseq k L n = LieAlgebra.radical k L := by
  sorry

end OMA.S_mo_34312
