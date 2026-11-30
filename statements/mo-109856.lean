import Mathlib

/-!
# Recovering a group from its number of symmetric embeddings?

Source: https://mathoverflow.net/questions/109856/recovering-a-group-from-its-number-of-symmetric-embeddings
Credit: @gw2dzs2c2b-oss

A copy is a subgroup isomorphic to the given group. The finite family counts
each subgroup once. Its members may share only the identity. The largest
possible family size defines the packing number.
-/

namespace OMA.S_mo_109856

noncomputable def packingNumber (G : Type) [Group G] (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ family : Finset (Subgroup (Equiv.Perm (Fin n))),
    family.card = m ∧
      (∀ H ∈ family, Nonempty (G ≃* ↥H)) ∧
      (∀ H ∈ family, ∀ K ∈ family, H ≠ K → H ⊓ K = ⊥)}

def ProfileDeterminesGroup : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    packingNumber G = packingNumber H → Nonempty (G ≃* H)

def OneValueDeterminesGroup : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ n : ℕ,
    ∀ (H : Type) [Group H] [Finite H],
      ¬ Nonempty (G ≃* H) → packingNumber G n ≠ packingNumber H n

theorem main : ProfileDeterminesGroup ∧ OneValueDeterminesGroup := by
  sorry

end OMA.S_mo_109856
