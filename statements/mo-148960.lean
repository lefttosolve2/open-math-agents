import Mathlib

/-!
# MathOverflow 148960: CM Hodge structures

Source: https://mathoverflow.net/questions/148960
Credit: @YevhenDiachenko0

The question: for a Hodge structure `H` such that `End(H)` contains a number field `F` with
`[F : ℚ] = dim H`, must `F` be a CM field? We take pure rational Hodge structures of any weight `n`
(the second paragraph of the post does not assume polarizability): `V = ℚ^d`, subspaces
`H p = V^{p, n-p}` of `V_ℂ = ℂ^d` with `V_ℂ = ⊕_p V^{p, n-p}` (an internal direct sum) and complex
conjugation mapping `V^{p, n-p}` into `V^{n-p, p}`. An endomorphism of `H` is a `ℚ`-linear map
`ℚ^d → ℚ^d` (a rational matrix) whose complexification preserves every `V^{p,q}`; `End(H)` contains
`F` means there is a `ℚ`-algebra map `F → M_d(ℚ)` (injective, as `F` is a field) landing in `End(H)`.
CM field is Mathlib's `NumberField.IsCMField` (a totally complex quadratic extension of a totally
real field). The statement below is the affirmative answer, for all `d`, `n`, `H` and `F`.
-/

namespace OMA.S_mo_148960

open NumberField

/-- A pure rational Hodge structure of weight `n` on `V = ℚ^d`: subspaces `H p = V^{p, n-p}` of
`V_ℂ = ℂ^d` giving a direct sum decomposition `V_ℂ = ⊕_p V^{p, n-p}`, with complex conjugation
mapping `V^{p, n-p}` into `V^{n-p, p}`. -/
def IsHodgeStructure (d : ℕ) (n : ℤ) (H : ℤ → Submodule ℂ (Fin d → ℂ)) : Prop :=
  DirectSum.IsInternal H ∧ ∀ p : ℤ, ∀ v ∈ H p, star v ∈ H (n - p)

/-- The `ℚ`-linear map `M : ℚ^d → ℚ^d` is an endomorphism of the Hodge structure `H`:
its complexification preserves every `V^{p,q}`. -/
def IsHodgeEndo (d : ℕ) (H : ℤ → Submodule ℂ (Fin d → ℂ)) (M : Matrix (Fin d) (Fin d) ℚ) :
    Prop :=
  ∀ p : ℤ, ∀ v ∈ H p, (M.map (fun a : ℚ => (a : ℂ))).mulVec v ∈ H p

theorem main : ∀ (d : ℕ) (n : ℤ) (H : ℤ → Submodule ℂ (Fin d → ℂ)), IsHodgeStructure d n H →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    (∃ φ : F →ₐ[ℚ] Matrix (Fin d) (Fin d) ℚ, ∀ x, IsHodgeEndo d H (φ x)) →
    IsCMField F := by
  sorry

end OMA.S_mo_148960
