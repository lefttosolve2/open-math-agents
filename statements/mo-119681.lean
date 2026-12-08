import Mathlib

/-!
# Centralizers in free products of $p$-groups

Source: https://mathoverflow.net/questions/119681
Credit: @SirMacke

Question, as the source states it: "if $G_1,\dots,G_n$ are pro-$p$ groups, and
$G=G_1 \ast G_2 \ast \dots \ast G_n$ is their free product in the category of pro-$p$-groups,
then for $g \in G_i$ seen as an element of $G$, is it true that the centralizer of $g$ in $G$ is
just its centralizer in $G_i$: $Z_G(g)=Z_{G_i}(g)$?"

Conventions (standard readings):
* A pro-`p` group is a compact Hausdorff totally disconnected topological group (a profinite
  group, as in Mathlib's `ProfiniteGrp`) in which every open normal subgroup has index a power
  of `p` (equivalently, an inverse limit of finite `p`-groups). `p` is a prime.
* Mathlib has no free pro-`p` product, so it is given by its universal property in the category
  of pro-`p` groups (with continuous homomorphisms): `G` with continuous homomorphisms
  `ι i : G i →* G` such that every family of continuous homomorphisms `G i →* H` into a pro-`p`
  group `H` factors through a unique continuous homomorphism `G →* H`. This determines `G` up to
  isomorphism, so quantifying over all such `G` is the same as speaking of "the" free product.
  All groups live in one universe `u`; the free pro-`p` product of groups in `Type u` lies in
  `Type u`, so this loses nothing.
* "$g \in G_i$ seen as an element of $G$" is `ι i g`, and $Z_{G_i}(g)$ seen inside `G` is the
  image of the centralizer of `g` in `G i` under `ι i`.
* The source leaves implicit that `g ≠ 1`: for `g = 1` the claim fails already for discrete
  free products (the centralizer of `1` is the whole group), which the source calls "clear".
  So `g ≠ 1` is assumed.
* `main` states the positive answer.
-/

namespace OMA.S_mo_119681

universe u

/-- `G` is a pro-`p` group: a compact Hausdorff totally disconnected topological group in which
every open normal subgroup has `p`-power index. -/
def IsProPGroup (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → ∃ k : ℕ, N.index = p ^ k

/-- `G`, with the continuous homomorphisms `ι i : Gs i →* G`, is a free product of the `Gs i`
in the category of pro-`p` groups (universal property). -/
def IsFreeProPProduct (p : ℕ) {ι : Type} (Gs : ι → Type u) [∀ i, Group (Gs i)]
    [∀ i, TopologicalSpace (Gs i)] (G : Type u) [Group G] [TopologicalSpace G]
    (incl : ∀ i, Gs i →* G) : Prop :=
  (∀ i, Continuous (incl i)) ∧
    ∀ (H : Type u) [Group H] [TopologicalSpace H], IsProPGroup p H →
      ∀ φ : ∀ i, Gs i →* H, (∀ i, Continuous (φ i)) →
        ∃! f : G →* H, Continuous f ∧ ∀ i, f.comp (incl i) = φ i

theorem main :
    ∀ (p : ℕ), p.Prime →
    ∀ (n : ℕ) (Gs : Fin n → Type u) [∀ i, Group (Gs i)] [∀ i, TopologicalSpace (Gs i)],
      (∀ i, IsProPGroup p (Gs i)) →
    ∀ (G : Type u) [Group G] [TopologicalSpace G], IsProPGroup p G →
    ∀ (incl : ∀ i, Gs i →* G), IsFreeProPProduct p Gs G incl →
    ∀ (i : Fin n) (g : Gs i), g ≠ 1 →
      Subgroup.centralizer {incl i g} = (Subgroup.centralizer {g}).map (incl i) := by
  sorry

end OMA.S_mo_119681
