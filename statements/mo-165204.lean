import Mathlib

/-!
# Question about doubly transitive groups with an n-cycle

Source: https://mathoverflow.net/questions/165204 (Michael Zieve).
Credit: @Shimmy

The question states:

  Let `G` be a doubly transitive subgroup of `S_n` which contains an `n`-cycle, and let `G₁₂`
  be the subgroup of `G` consisting of all elements `g ∈ G` for which `g(1) = 1` and `g(2) = 2`.
  Then `G₁₂` has an orbit on `{3, 4, ..., n}` which is preserved by `N₁₂`, where `N` is the
  normalizer of `G` in `S_n`.

The author proves it with the classification of doubly transitive groups containing an
`n`-cycle (hence with the classification of finite simple groups) and asks for an elementary
proof. The only answer posted (not accepted) gives no proof. The assertion itself is stated here.

Conventions of this translation:
* `S_n` is `Equiv.Perm (Fin n)`. The points `1, 2, ..., n` of the source are the elements
  `0, 1, ..., n - 1` of `Fin n`, so the source points `1` and `2` are `pt₁ = 0` and `pt₂ = 1`,
  and `{3, 4, ..., n}` is the set of points different from `pt₁` and `pt₂`.
* `n ≥ 3` is assumed. The source needs it implicitly: for `n = 2` the set `{3, ..., n}` is
  empty, so it has no orbit, and `G = S_2` would be a counterexample to the literal wording.
* Doubly transitive: every ordered pair of distinct points is sent to every ordered pair of
  distinct points by some element of `G`.
* An `n`-cycle is a cyclic permutation whose support is all of `Fin n`.
* `N₁₂` is the set of elements of the normalizer `N` of `G` in `S_n` fixing `pt₁` and `pt₂`.
* An orbit of `G₁₂` on `{3, ..., n}` is the `G₁₂`-orbit of a point `x ∉ {pt₁, pt₂}` (`G₁₂`
  fixes `pt₁` and `pt₂`, so it preserves `{3, ..., n}`). It is preserved by `N₁₂` when every
  `h ∈ N₁₂` maps it onto itself.
-/

namespace OMA.S_mo_165204

/-- The source point `1`. -/
def pt₁ (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The source point `2`. -/
def pt₂ (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩

/-- `G` is doubly transitive on `Fin n`. -/
def IsDoublyTransitive {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d → ∃ g ∈ G, g a = c ∧ g b = d

/-- `G` contains an `n`-cycle. -/
def ContainsFullCycle {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ σ ∈ G, σ.IsCycle ∧ σ.support = Finset.univ

/-- The orbit of `x` under `G₁₂ = {g ∈ G | g(1) = 1, g(2) = 2}`. -/
def orbit₁₂ {n : ℕ} (hn : 3 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :
    Set (Fin n) :=
  {y | ∃ g ∈ G, g (pt₁ n hn) = pt₁ n hn ∧ g (pt₂ n hn) = pt₂ n hn ∧ g x = y}

theorem main : ∀ (n : ℕ) (hn : 3 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))),
    IsDoublyTransitive G → ContainsFullCycle G →
    ∃ x : Fin n, x ≠ pt₁ n hn ∧ x ≠ pt₂ n hn ∧
      ∀ h ∈ Subgroup.normalizer (G : Set (Equiv.Perm (Fin n))),
        h (pt₁ n hn) = pt₁ n hn → h (pt₂ n hn) = pt₂ n hn →
        h '' orbit₁₂ hn G x = orbit₁₂ hn G x := by
  sorry

end OMA.S_mo_165204
