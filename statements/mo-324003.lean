import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

/-!
# Finite group growth, its computation and its distribution

Alexander Chervov, https://mathoverflow.net/questions/324003 (questions 1 and 2).
A word uses the specified generators. For an undirected metric supply an
inverse-closed set. No commutativity, symmetry or generation test is assumed
by the scan. The empty word has length zero.

The question leaves the sampling law open. We give exact frequencies for
any finite family of generating sets, hence in particular the uniform law
at any fixed size. We also give a quantitative typical shape at the
transition where the radius-one ball occupies half the group. We index
these alphabets by the ball A itself, including the identity. Deleting the
identity preserves every shortest length. The sum of third-layer sizes
bounds the number of exceptional alphabets. No normal approximation is
assumed. The bibliography request is outside the mathematical statement.
-/

namespace OMA.S_mo_324003
open Finset

variable {G : Type*} [Group G] [DecidableEq G]

def Before (S : Finset G) (n : ℕ) (x : G) : Prop :=
  ∃ w : List G, (∀ a ∈ w, a ∈ S) ∧ w.prod = x ∧ w.length < n

def Generates (S : Finset G) : Prop := ∀ x : G, ∃ n, Before S n x

def Shortest (S : Finset G) (n : ℕ) (x : G) : Prop :=
  Before S (n + 1) x ∧ ¬ Before S n x

def expand (S T : Finset G) : Finset G :=
  S.biUnion fun a => T.image (a * ·)

-- The pair holds earlier layers and the current layer.
def scan (S : Finset G) : ℕ → Finset G × Finset G
  | 0 => (∅, {1})
  | n + 1 =>
    let p := scan S n
    let seen := p.1 ∪ p.2
    (seen, expand S p.2 \ seen)

def past (S : Finset G) (n : ℕ) : Finset G := (scan S n).1
def layer (S : Finset G) (n : ℕ) : Finset G := (scan S n).2

variable [Fintype G]

noncomputable def growth (S : Finset G) (n : ℕ) : ℕ := by
  classical
  exact (univ.filter (Shortest S n)).card

-- Only finitely many product layers are required, even to test generation.
def histogram (F : Finset (Finset G)) (v : ℕ → ℕ) : ℕ :=
  (F.filter fun S => past S (Fintype.card G) = univ ∧
    ∀ i : Fin (Fintype.card G), (layer S i.val).card = v i.val).card

noncomputable def frequency (F : Finset (Finset G)) (v : ℕ → ℕ) : ℕ := by
  classical
  exact (F.filter fun S => Generates S ∧
    ∀ i : Fin (Fintype.card G), growth S i.val = v i.val).card

def halves (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (univ : Finset G).powerset.filter fun A =>
    1 ∈ A ∧ A.card + A.card = Fintype.card G ∧ past A (Fintype.card G) = univ

def periods (A : Finset G) : Finset G :=
  univ.filter fun h => ∀ a ∈ A, h * a ∈ A

theorem main :
    ∀ (G : Type*) [Group G] [DecidableEq G] [Fintype G],
    (∀ (S : Finset G) (n : ℕ) (x : G), x ∈ layer S n ↔ Shortest S n x) ∧
    (∀ S : Finset G, Generates S →
      (∀ n ≥ Fintype.card G, growth S n = 0) ∧
      (∑ i ∈ range (Fintype.card G), S.card * (layer S i).card) =
        S.card * Fintype.card G) ∧
    (∀ (F : Finset (Finset G)) (v : ℕ → ℕ), histogram F v = frequency F v) ∧
    (∀ A ∈ halves G, past A 4 = univ ∧
      ∀ y ∈ layer A 3, layer A 3 = (periods A).image (· * y)) ∧
    (∑ A ∈ halves G, growth A 3) ≤
      (Fintype.card G - 1) * 2 ^ (Fintype.card G / 2 - 1) := by
  sorry

end OMA.S_mo_324003
