import Mathlib

namespace OMA.S_mo_401301

/--
https://mathoverflow.net/questions/401301

Determine the Wedderburn decomposition of the group algebra of the regular
wreath product of a cyclic group of prime order p with itself over the field
of q elements, when p and q are relatively prime. Write d for the order of
q modulo p. The factors are the ground field, (p squared minus one)/d
copies of its degree-d extension, and (p to the p minus p)/(p d) full
p-by-p matrix algebras over that extension. K and L denote the finite
fields of orders q and q to the d, with the given inclusion. The regular
wreath product acts on its base by cyclic shifts of the p coordinates.
The question has no posted MathOverflow answer.
Credit: @mjkang-estrella
-/
abbrev C (p : ℕ) := Multiplicative (ZMod p)
abbrev Wreath (p : ℕ) := RegularWreathProduct (C p) (C p)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] (h : (Fintype.card K).Coprime p),
    let d := orderOf (ZMod.unitOfCoprime (Fintype.card K) h)
    Fintype.card L = (Fintype.card K)^d →
    Nonempty (MonoidAlgebra K (Wreath p) ≃ₐ[K]
      K × (Fin ((p^2-1)/d) → L) ×
      (Fin ((p^p-p)/(p*d)) → Matrix (ZMod p) (ZMod p) L)) := by
  sorry

end OMA.S_mo_401301

