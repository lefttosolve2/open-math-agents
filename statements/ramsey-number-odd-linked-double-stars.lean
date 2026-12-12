import Mathlib

/-!
# Ramsey numbers of odd-linked double stars

Source: https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars
Credit: @MechaVanguard

Let `n, m, p ≥ 2`.  The tree `T(n, m, p)` is a path on `2 * p + 1` vertices with `n` leaves
attached to one endpoint and `m` leaves attached to the other.  The conjecture (Karamchedu,
Karamchedu, Klawe and Vindas-Meléndez, Conjecture 2 in Section 4 of their November 2026 paper)
is that its bipartite Ramsey number satisfies

`r(T) = max {2n + 2m + 2p - 1, n + m + 3p + 1}`,

where `r(T)` is the least `N` such that every red-blue colouring of the edges of the complete
graph on `N` vertices contains a monochromatic copy of `T`.  Extra edges inside the copy are
allowed, so a copy is an injective graph homomorphism, not an induced subgraph.
-/

namespace OMA.S_ramsey_number_odd_linked_double_stars

/-- The odd-linked double star: a path on `2 * p + 1` vertices, `n` leaves at one end and `m`
leaves at the other.  The path is the `Sum.inl` part, its first vertex is index `0` and its last
vertex is index `2 * p`; the `n` leaves are the `Sum.inr (Sum.inl _)` part and the `m` leaves are
the `Sum.inr (Sum.inr _)` part. -/
def doubleStar (n m p : ℕ) : SimpleGraph (Fin (2 * p + 1) ⊕ Fin n ⊕ Fin m) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val
    | Sum.inl i, Sum.inr (Sum.inl _) => i.val = 0
    | Sum.inl i, Sum.inr (Sum.inr _) => i.val = 2 * p
    | _, _ => False

/-- `T` embeds into `G`: an injective map sending edges to edges.  The image need not be induced,
so extra edges inside the copy are allowed. -/
def ContainsCopy {α β : Type} (T : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  ∃ f : α ↪ β, ∀ a b : α, T.Adj a b → G.Adj (f a) (f b)

/-- `N` is large enough for `T`: every two-colouring of the edges of `K_N` has a monochromatic
copy of `T`.  A colouring is the same data as a graph and its complement. -/
def RamseyGood {α : Type} (T : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), ContainsCopy T G ∨ ContainsCopy T Gᶜ

theorem main :
    ∀ (n m p : ℕ), 2 ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast {N : ℕ | RamseyGood (doubleStar n m p) N}
        (max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1)) := by
  sorry

end OMA.S_ramsey_number_odd_linked_double_stars
