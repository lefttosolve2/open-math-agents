import Mathlib

/-!
# Complexity of the frog game with a specified target on a tree

Source: https://mathoverflow.net/questions/432689
Posed by Vepir. Formalization: @rongou.

Each vertex initially holds one frog. A pile of size k can move to an occupied
vertex along a path of k distinct edges. On a tree, the path is unique and k
is the graph distance. The jump leaves the source empty. Intermediate vertices
may be empty. The instance specifies the target for the final pile.

The question proposes membership in NP and exclusion from P, and separately
asks about NP-completeness. We state each proposed claim, using polynomial-time
many-one reductions for hardness. Inputs are binary strings encoding rooted,
labeled finite trees. A graph or string failing the input conditions is rejected.
-/

namespace OMA.S_mo_432689

abbrev Word := List Bool

/-- Move the entire positive pile at u to the occupied vertex v in the tree. -/
def Move {n : ℕ} (G : SimpleGraph (Fin n)) (before after : Fin n → ℕ) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ 0 < before u ∧ 0 < before v ∧ G.dist u v = before u ∧
    ∀ x, after x = if x = u then 0 else if x = v then before v + before u else before x

/-- A game of exactly n-1 moves finishing with all n frogs at the given target. -/
def Solvable {n : ℕ} (G : SimpleGraph (Fin n)) (target : Fin n) : Prop :=
  ∃ pile : ℕ → Fin n → ℕ, (∀ x, pile 0 x = 1) ∧
    (∀ t < n - 1, Move G (pile t) (pile (t + 1))) ∧
    (∀ x, pile (n - 1) x = if x = target then n else 0)

/-- Unary dimension, row-major adjacency bits, and a length-n target indicator. -/
noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n)) (target : Fin n) : Word := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten ++
    List.ofFn fun i : Fin n => decide (i = target)

/-- The binary decision language for the tree restriction. -/
def frogLanguage (w : Word) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n), G.IsTree ∧ w = encode G v ∧ Solvable G v

/-- A uniform polynomial-time function on bitstrings with finite work alphabets. -/
def Polytime (f : Word → Word) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (fun w : Word => w) (fun w : Word => w) f,
    ∀ s : M.tm.K, Finite (M.tm.Γ s)

def InP (L : Word → Prop) : Prop :=
  ∃ decideWord : Word → Word, Polytime decideWord ∧ ∀ w, L w ↔ decideWord w = [true]

/-- Frame the input and its certificate as one binary word. -/
def withWitness (w cert : Word) : Word :=
  List.replicate w.length true ++ [false] ++ w ++ cert

def InNP (L : Word → Prop) : Prop :=
  ∃ (verify : Word → Word) (bound : Polynomial ℕ), Polytime verify ∧
    ∀ w, L w ↔ ∃ cert : Word, cert.length ≤ bound.eval w.length ∧ verify (withWitness w cert) = [true]

def NPHard (L : Word → Prop) : Prop :=
  ∀ K : Word → Prop, InNP K → ∃ reduce : Word → Word,
    Polytime reduce ∧ ∀ w, K w ↔ L (reduce w)

theorem main : InNP frogLanguage ∧ (¬ InP frogLanguage) ∧ NPHard frogLanguage := by
  sorry

end OMA.S_mo_432689
