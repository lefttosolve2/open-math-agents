import Mathlib

/-!
# Largest subspace of a finite field extension consisting of primitive elements
Source: https://mathoverflow.net/questions/371302

For a finite extension `L / K` of a finite field `K` of degree `n > 1`, call a nonzero element
`x` of `L` primitive when `K(x) = L`. The asker wants the dimension of the largest `K`-subspace
of `L` all of whose nonzero elements are primitive.

Claim: the largest such dimension is exactly `n - n / p`, where `p` is the smallest prime
divisor of `n`.
-/

namespace OMA.S_mo_371302

theorem main : ∀ (K L : Type) [Field K] [Finite K] [Field L] [Algebra K L] [Module.Finite K L],
    1 < Module.finrank K L →
    IsGreatest
      {d : ℕ | ∃ V : Submodule K L, Module.finrank K V = d ∧
        ∀ x ∈ V, x ≠ 0 → IntermediateField.adjoin K {x} = ⊤}
      (Module.finrank K L - Module.finrank K L / (Module.finrank K L).minFac) := by
  sorry

end OMA.S_mo_371302
