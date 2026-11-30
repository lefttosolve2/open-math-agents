import Mathlib

namespace OMA.S_mo_400701

open Module

/-- The greatest dimension is the degree of the minimal polynomial of the (d)-th
power of a multiplicative generator. In particular, squaring attains dimension (k). -/
theorem main :
    ∀ (p k d : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F]
      [Algebra (ZMod p) F], finrank (ZMod p) F = k → 0 < d →
      ∃ g : Fˣ, (∀ x : Fˣ, x ∈ Submonoid.powers g) ∧
        IsGreatest
          (Set.range fun b : Basis (Fin k) (ZMod p) F =>
            finrank (ZMod p) (Submodule.span (ZMod p)
              (Set.range fun i => b i ^ d)))
          (minpoly (ZMod p) ((g : F) ^ d)).natDegree ∧
        (d = 2 → (minpoly (ZMod p) ((g : F) ^ d)).natDegree = k) := by
  sorry

end OMA.S_mo_400701
