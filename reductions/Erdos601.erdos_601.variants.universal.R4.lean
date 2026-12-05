import FormalConjectures.ErdosProblems.«601»

-- Reduction Erdos601.erdos_601.variants.universal.R4 of Erdős Problem 601 (universal EHM conjecture)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Base-`ω` & Infinite-Clique / Biclique-Free Ray-Elimination Reduction of Erdős Problem 601

Reduces the universal Erdős–Hajnal–Milner conjecture
(`∀ α : Ordinal.{0}, Order.IsSuccLimit α → Erdos601.HasPathOrIndepSetOfType α`)
by separating the base limit ordinal `α = ω` and extracting explicit structural obstructions
from the absence of an infinite path:

1. `H1`: **Base `α = ω` & Infinite-Clique / `K_{ℵ₀, ℵ₀}` Ray-Obstruction Bridge** — proves:
   (a) `Erdos601.HasPathOrIndepSetOfType Ordinal.omega0`, and
   (b) every graph `G` on `α.ToType` with no infinite path (`∀ f : ℕ → α.ToType, Injective f → ∃ n, ¬ G.Adj (f n) (f (n + 1))`)
   contains neither an infinite clique nor an infinite complete bipartite subgraph `K_{ℵ₀, ℵ₀}`.
2. `H2`: **Higher Limit-Ordinal (`ω < α`) Ray-Free Independent-Set Core** — for every limit
   ordinal `α > ω` and every graph `G` on `α.ToType` having no infinite path, no infinite clique,
   and no infinite biclique `K_{ℵ₀, ℵ₀}`, `G` has an independent set of order type `α`.
-/

namespace OMA.R_Erdos601_erdos_601_variants_universal_R4

open Ordinal SimpleGraph

/-- Base `α = ω` theorem and ray-obstruction bridge: any graph with no infinite path contains
neither an infinite clique nor an infinite complete bipartite subgraph `K_{ℵ₀, ℵ₀}`. -/
def H1 : Prop :=
  Erdos601.HasPathOrIndepSetOfType (Ordinal.omega0 : Ordinal.{0}) ∧
  ∀ (α : Ordinal.{0}) (G : SimpleGraph α.ToType),
    (∀ f : ℕ → α.ToType, Function.Injective f → ∃ n, ¬ G.Adj (f n) (f (n + 1))) →
    (∀ s : Set α.ToType, s.Infinite → ¬ G.IsClique s) ∧
    (∀ A B : Set α.ToType, A.Infinite → B.Infinite → Disjoint A B →
      ¬ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b))

/-- Higher limit-ordinal (`ω < α`) ray-free core: every graph on `α.ToType` (`ω < α`, `α` limit)
with no infinite path, no infinite clique, and no infinite biclique `K_{ℵ₀, ℵ₀}` contains an
independent set of order type `α`. -/
def H2 : Prop :=
  ∀ (α : Ordinal.{0}), Order.IsSuccLimit α → (Ordinal.omega0 : Ordinal.{0}) < α →
    ∀ G : SimpleGraph α.ToType,
      (∀ f : ℕ → α.ToType, Function.Injective f → ∃ n, ¬ G.Adj (f n) (f (n + 1))) →
      (∀ s : Set α.ToType, s.Infinite → ¬ G.IsClique s) →
      (∀ A B : Set α.ToType, A.Infinite → B.Infinite → Disjoint A B →
        ¬ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) →
      ∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α

theorem main : H1 → H2 → type_of% @Erdos601.erdos_601.variants.universal := by
  rintro ⟨hω, hobstr⟩ h2 α hlim
  have hω_le : (Ordinal.omega0 : Ordinal.{0}) ≤ α := by
    by_contra hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (not_le.mp hlt)
    cases n with
    | zero => exact hlim.ne_bot rfl
    | succ m =>
      have hlt' : ((m : ℕ) : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) :=
        Nat.cast_lt.mpr (Nat.lt_succ_self m)
      have hsucc_lt : Order.succ ((m : ℕ) : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) :=
        hlim.succ_lt hlt'
      rw [Order.succ_eq_add_one, ← Nat.cast_succ] at hsucc_lt
      exact lt_irrefl _ hsucc_lt
  rcases eq_or_lt_of_le hω_le with rfl | hgt
  · exact hω
  · intro G
    by_cases hpath : ∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))
    · exact Or.inl hpath
    · push Not at hpath
      obtain ⟨hnc, hnb⟩ := hobstr α G hpath
      exact Or.inr (h2 α hlim hgt G hpath hnc hnb)

end OMA.R_Erdos601_erdos_601_variants_universal_R4
