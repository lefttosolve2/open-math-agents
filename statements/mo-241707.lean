import Mathlib

/-!
# `U_p` operator is not compact on `p`-adic modular forms

Source: https://mathoverflow.net/questions/241707
Credit: @SirMacke

The source asks for an easy way to see that `U_p` is not compact on (non-overconvergent) `p`-adic
modular forms; the mathematical claim is that `U_p` is not a compact operator on that space.

Conventions (Serre, "Formes modulaires et fonctions zêta p-adiques", level 1): a `p`-adic modular
form is a `q`-expansion `∑ aₙ qⁿ` with `aₙ ∈ ℚ_p` that is a uniform limit (sup norm of the
coefficients) of `q`-expansions of classical level-one modular forms with rational coefficients.
We work in the Banach space `ℓ^∞(ℕ, ℚ_p)` of bounded coefficient sequences with the sup norm, and
take the space of `p`-adic modular forms to be the closed `ℚ_p`-linear span of the `q`-expansions
of classical level-one modular forms (of any weight) with rational coefficients. The operator is
`U_p (∑ aₙ qⁿ) = ∑ a_{pn} qⁿ`. It maps this space into itself; we state its non-compactness as a
map from the space into `ℓ^∞`, which is equivalent.
-/

namespace OMA.S_mo_241707

open UpperHalfPlane MatrixGroups

/-- The Banach space of bounded `ℚ_p`-valued coefficient sequences, with the sup norm. -/
noncomputable abbrev Seq (p : ℕ) [Fact p.Prime] := lp (fun _ : ℕ => ℚ_[p]) ⊤

/-- `U_p : ∑ aₙ qⁿ ↦ ∑ a_{pn} qⁿ` on bounded coefficient sequences. -/
noncomputable def Up (p : ℕ) [Fact p.Prime] (f : Seq p) : Seq p :=
  ⟨fun n => f (p * n), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨n, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (p * n)⟩⟩

/-- `q`-expansions (viewed in `ℚ_p`) of classical level-one modular forms of some weight whose
`q`-expansion coefficients are all rational. -/
def rationalClassical (p : ℕ) [Fact p.Prime] : Set (Seq p) :=
  {g | ∃ (k : ℤ) (f : ModularForm 𝒮ℒ k) (r : ℕ → ℚ),
    (∀ n, (qExpansion 1 f).coeff n = (r n : ℂ)) ∧ ∀ n, g n = (r n : ℚ_[p])}

/-- The space of `p`-adic modular forms (level one): the closure of the `ℚ_p`-span of
`q`-expansions of classical forms with rational coefficients, in the sup norm. -/
noncomputable def padicModularForms (p : ℕ) [Fact p.Prime] : Submodule ℚ_[p] (Seq p) :=
  (Submodule.span ℚ_[p] (rationalClassical p)).topologicalClosure

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ¬ IsCompactOperator (fun f : padicModularForms p => Up p f) := by
  sorry

end OMA.S_mo_241707
