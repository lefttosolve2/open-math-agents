import Mathlib

/-!
# `U(𝔰𝔭₂ₙ)` embeds as a subalgebra of `U(𝔰𝔩₂ₙ)`

Source: https://mathoverflow.net/questions/299844
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 299844, 2018). Over `ℂ`, let `U(𝔤)` be the universal enveloping algebra of
a complex semisimple Lie algebra `𝔤`. Is there a subalgebra of `U(𝔰𝔩₄)` isomorphic to `U(𝔰𝔭₂)`,
where `𝔰𝔭₂` is the symplectic Lie algebra of rank `2` (type `C₂`, written `𝔰𝔭₄` by other authors)?
More generally, is there a subalgebra of `U(𝔰𝔩₂ₙ)` isomorphic to `U(𝔰𝔭ₙ)`, the enveloping algebra
of the symplectic Lie algebra of rank `n`? A comment answers that an embedding of Lie algebras
`𝔥 ⊆ 𝔤` gives an inclusion `U(𝔥) ⊆ U(𝔤)`, and `𝔰𝔭ₙ ⊆ 𝔰𝔩₂ₙ`.

`main` states the general case: for every `n`, there is an injective homomorphism of `ℂ`-algebras
from the enveloping algebra of the symplectic Lie algebra on `ℂ²ⁿ` to the enveloping algebra of
`𝔰𝔩₂ₙ(ℂ)`. Its image is then a subalgebra isomorphic to `U(𝔰𝔭ₙ)`; the case `n = 2` is the first
question. A disproof is some `n` for which no such injective algebra homomorphism exists.

Conventions:
* `LieAlgebra.Symplectic.sp (Fin n) ℂ` is the symplectic Lie algebra of `2n × 2n` complex matrices
  (indexed by `Fin n ⊕ Fin n`) that are skew-adjoint for the standard symplectic form. It has rank
  `n`, so it is the question's `𝔰𝔭ₙ`.
* `LieAlgebra.SpecialLinear.sl (Fin n ⊕ Fin n) ℂ` is the Lie algebra of trace-zero `2n × 2n`
  complex matrices, the question's `𝔰𝔩₂ₙ`.
* `UniversalEnvelopingAlgebra ℂ 𝔤` is the quotient of the tensor algebra of `𝔤` by the relations
  `x ⊗ y - y ⊗ x = [x, y]`. By Serre's theorem it is isomorphic to the algebra given by the
  Chevalley–Serre generators and relations written in the question.
* A subalgebra isomorphic to `U(𝔰𝔭ₙ)` exists exactly when there is an injective `ℂ`-algebra
  homomorphism from `U(𝔰𝔭ₙ)`, which is what `main` asserts.
* For `n = 0` both Lie algebras are zero and the statement holds trivially.
-/

namespace OMA.S_mo_299844

universe u

theorem main :
    ∀ n : ℕ,
      ∃ f : UniversalEnvelopingAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) →ₐ[ℂ]
          UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin n ⊕ Fin n) ℂ),
        Function.Injective f := by
  sorry

end OMA.S_mo_299844
