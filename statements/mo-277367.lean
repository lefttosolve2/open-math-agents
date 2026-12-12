import Mathlib

/-!
# Nonabelian p-groups with cyclic Hughes subgroup

Source: https://mathoverflow.net/questions/277367
Credit: Mandeep Singh (MathOverflow question); Beike et al., Theorem 1.1,
https://doi.org/10.1017/S000497272300031X.

For a finite nonabelian p-group the Hughes subgroup is cyclic exactly
when the group has exponent p or is a dihedral 2-group. In the
exponent-p case the Hughes subgroup is trivial, and in the dihedral
case it has index two.
-/

namespace OMA.S_mo_277367

def hughes (G : Type) [Group G] (p : ℕ) : Subgroup G :=
  Subgroup.closure {g | orderOf g ≠ p}

theorem main :
    ∀ (p : ℕ) (G : Type) [Group G] [Finite G], Nat.Prime p → IsPGroup p G →
      (∃ x y : G, x * y ≠ y * x) →
      (IsCyclic (hughes G p) ↔
        ((∀ g : G, g ^ p = 1) ∧ hughes G p = ⊥) ∨
        (p = 2 ∧ (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* DihedralGroup (2 ^ m))) ∧
          (hughes G p).index = 2)) := by
  sorry

end OMA.S_mo_277367
