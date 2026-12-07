import Mathlib

/-!
# Embedding of the universal enveloping algebra of `sp_{2n}` into `sl_{2n}`

Source: https://mathoverflow.net/questions/299844

The source asks:
1. Is there a subalgebra of `U(sl_4)` isomorphic to `U(sp_2)` (rank-2 symplectic Lie algebra
   `sp(4, ℂ)`, Cartan matrix `C_2`)?
2. More generally, is there a subalgebra of `U(sl_{2n})` isomorphic to `U(sp_n)` (rank-`n`
   symplectic Lie algebra `sp(2n, ℂ)`)?

Conventions: `sl_m` is Mathlib's `LieAlgebra.SpecialLinear.sl (Fin m) ℂ` (traceless `m × m`
complex matrices), `sp_n` (the rank-`n` complex symplectic Lie algebra `sp(2n, ℂ)`) is Mathlib's
`LieAlgebra.Symplectic.sp (Fin n) ℂ` (`2n × 2n` complex matrices skew-adjoint with respect to
the standard symplectic form), and `U(g) = UniversalEnvelopingAlgebra ℂ g` is the complex
universal enveloping algebra (canonically isomorphic to the intended Chevalley-Serre
presentation; the source's displayed Serre formula has a minor binomial typo
`\binom{1 - a_{ij} - \ell}{\ell}` for `\binom{1 - a_{ij}}{\ell}` and omits `i ≠ j`).
Both the `n = 2` case and the general `n ≥ 1` case hold.
-/

namespace OMA.S_mo_299844

noncomputable section

/-- The complex universal enveloping algebra of `sl(m, ℂ)`. -/
abbrev USL (m : ℕ) := UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin m) ℂ)

/-- The complex universal enveloping algebra of `sp(2n, ℂ)` (denoted `sp_n` in the source). -/
abbrev USP (n : ℕ) := UniversalEnvelopingAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ)

/-- Both `U(sp_2)` embeds as a `ℂ`-subalgebra of `U(sl_4)` and, for all `n ≥ 1`, `U(sp_n)` embeds
as a `ℂ`-subalgebra of `U(sl_{2n})`. -/
theorem main :
    (∃ S : Subalgebra ℂ (USL 4), Nonempty (S ≃ₐ[ℂ] USP 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ S : Subalgebra ℂ (USL (2 * n)), Nonempty (S ≃ₐ[ℂ] USP n)) := by
  sorry

end

end OMA.S_mo_299844
