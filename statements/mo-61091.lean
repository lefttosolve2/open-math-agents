import Mathlib

/-!
# Infinite sets with split difference relation and non-amenability

Source: MathOverflow question 61091, https://mathoverflow.net/questions/61091

A discrete group `G` is unitarisable if every uniformly bounded representation of `G` on a
Hilbert space is similar to a unitary one. Dixmier showed that amenable groups are unitarisable,
and whether conversely every unitarisable group is amenable (the Dixmier problem) is open. By a
theorem of Bożejko and Fendler, if `G` is unitarisable then `T_1(G) ⊆ ℓ_2(G)`, where `f` lies in
`T_1(G)` when `f(s⁻¹ t) = f_1(s, t) + f_2(s, t)` with `sup_s ∑_t |f_1(s, t)|` and
`sup_t ∑_s |f_2(s, t)|` finite.

The question lists several problems. Its Question 2 asks whether the following is true: `G` is
not amenable if and only if there is an infinite set `R ⊆ G` such that
`Δ(R) = {(s, t) ∈ G × G : s⁻¹ t ∈ R}` is a disjoint union `R_1 ∪ R_2` with
`|{s : (s, t) ∈ R_1}| + |{t : (s, t) ∈ R_2}| < C` for some constant `C` and all `s, t ∈ G`.
Such a splitting puts the indicator function of the infinite set `R` in `T_1(G)` (take `f_1` and
`f_2` to be the indicator functions of `R_2` and `R_1`). Since an infinite indicator function is
not in `ℓ_2(G)`, the forward direction would show by Bożejko–Fendler that
every non-amenable group is non-unitarisable, which is the open direction of the Dixmier problem.
For groups containing a free subgroup such a set exists (the free generators of a copy of `F_∞`,
as explained in the question), and the backward direction follows from the results of Dixmier
and Bożejko–Fendler quoted above. `main` states Question 2 for all groups.

Formalization. `IsAmenable G` is amenability of the discrete group `G` in von Neumann's form:
there is a finitely additive, left-invariant probability measure `μ` defined on all subsets of
`G`. `HasSplitInfiniteSet G` is the right-hand side of Question 2. Cardinalities are counted in
`ℕ∞` with `Set.encard`, so a bound by a natural number `C` forces both sets to be finite.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_61091

def IsAmenable (G : Type) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, (∀ A, 0 ≤ μ A) ∧ μ Set.univ = 1 ∧
    (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    ∀ (g : G) (A : Set G), μ ((fun x => g * x) '' A) = μ A

def HasSplitInfiniteSet (G : Type) [Group G] : Prop :=
  ∃ R : Set G, R.Infinite ∧ ∃ R₁ R₂ : Set (G × G), Disjoint R₁ R₂ ∧
    R₁ ∪ R₂ = {p | p.1⁻¹ * p.2 ∈ R} ∧
    ∃ C : ℕ, ∀ s t : G, {u | (u, t) ∈ R₁}.encard + {u | (s, u) ∈ R₂}.encard < C

theorem main : ∀ (G : Type) [Group G], ¬ IsAmenable G ↔ HasSplitInfiniteSet G := by
  sorry

end OMA.S_mo_61091
