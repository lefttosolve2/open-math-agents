import Mathlib

/-!
# Maintaining a search-optimal tree

Source: https://mathoverflow.net/questions/99190
Credit: @youremailaddress

This is the finite game in the revised question. The winning budgets are
specified by a backward recurrence on ordered full binary tree shapes.
-/

namespace OMA.S_mo_99190

inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq

namespace Tree

def leaves : Tree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

def shortest : Tree → ℕ
  | leaf => 0
  | node l r => min l.shortest r.shortest + 1

def longest : Tree → ℕ
  | leaf => 0
  | node l r => max l.longest r.longest + 1

def Optimal (t : Tree) : Prop := t.longest ≤ t.shortest + 1

instance (t : Tree) : Decidable t.Optimal :=
  inferInstanceAs (Decidable (t.longest ≤ t.shortest + 1))

def splits : Tree → List Tree
  | leaf => [node leaf leaf]
  | node l r => l.splits.map (node · r) ++ r.splits.map (node l)

/-- All full ordered shapes of height at most the given bound. -/
def shapes : ℕ → List Tree
  | 0 => [leaf]
  | h + 1 => leaf :: (shapes h).flatMap (fun l => (shapes h).map (node l))

def rootRebuilds (t : Tree) : List (Tree × ℕ) :=
  ((shapes t.leaves).filter (fun u => u.leaves == t.leaves)).map
    (fun u => (u, t.leaves - 1))

def rebuilds : Tree → List (Tree × ℕ)
  | leaf => rootRebuilds leaf
  | node l r =>
    rootRebuilds (node l r) ++
      l.rebuilds.map (fun (u, c) => (node u r, c)) ++
      r.rebuilds.map (fun (u, c) => (node l u, c))

/-- Replace exactly one subtree with another having the same number of leaves. -/
inductive Rebuild : Tree → Tree → ℕ → Prop where
  | root {t u} : u.leaves = t.leaves → Rebuild t u (t.leaves - 1)
  | left {l r u c} : Rebuild l u c → Rebuild (node l r) (node u r) c
  | right {l r u c} : Rebuild r u c → Rebuild (node l r) (node l u) c

end Tree

/-- B responds after seeing A's split. The integer budget is checked after each
round, so an unaffordable choice loses even though it is a legal rebuild. -/
def Wins : ℕ → Tree → ℤ → Prop
  | 0, _, _ => True
  | n + 1, t, budget =>
    ∀ a ∈ t.splits, ∃ u c, a.Rebuild u c ∧ u.Optimal ∧
      0 ≤ budget - (c : ℤ) ∧ Wins n u (budget - (c : ℤ))

/-- Minimum required budget, with infinity for positions without a winning
continuation. The inner minimum ranges over B's responses to one split. -/
def required : ℕ → Tree → ℕ∞
  | 0, _ => 0
  | n + 1, t =>
    t.splits.foldr (fun a worst =>
      let best := a.rebuilds.foldr (fun (u, c) best =>
        if u.Optimal then
          let cost := (c : ℕ∞) + required n u
          if cost ≤ best then cost else best
        else best) ⊤
      if best ≤ worst then worst else best) 0

theorem main : ∀ N K : ℕ,
    Wins (2 ^ K - 1) .leaf (N : ℤ) ↔
      required (2 ^ K - 1) .leaf ≤ (N : ℕ∞) := by
  sorry

end OMA.S_mo_99190

