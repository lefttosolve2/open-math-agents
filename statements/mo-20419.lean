import Mathlib

/-!
# The composition factors of a Jordan block

Qiaochu Yuan, MathOverflow 20419. Jack Schmidt and Mariano Suárez-Álvarez
describe the corresponding scalar representation as the semisimplification.
https://mathoverflow.net/questions/20419

The generator of the integer group acts by a Jordan block with nonzero eigenvalue.
The standard flag gives a one-dimensional quotient at each step. The theorem exhibits
the quotient equivalence and identifies its induced action with the eigenvalue.
-/

namespace OMA.S_mo_20419

noncomputable def jordan (n : ℕ) (a : ℂ) : Module.End ℂ (Fin n → ℂ) :=
  LinearMap.pi fun i =>
    a • LinearMap.proj i +
      if h : i.val + 1 < n then LinearMap.proj ⟨i.val + 1, h⟩ else 0

noncomputable def extend (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.pi (Fin.lastCases 0 fun i => LinearMap.proj i)

theorem main : ∀ (n : ℕ) (a : ℂ), a ≠ 0 →
    Function.Bijective (jordan (n + 1) a) ∧
    Function.Injective (extend n) ∧
    (∀ v, jordan (n + 1) a (extend n v) = extend n (jordan n a v)) ∧
    ∃ e : ((Fin (n + 1) → ℂ) ⧸ LinearMap.range (extend n)) ≃ₗ[ℂ] ℂ,
      ∀ v, e (Submodule.Quotient.mk (jordan (n + 1) a v)) =
        a * e (Submodule.Quotient.mk v) := by
  sorry

end OMA.S_mo_20419
