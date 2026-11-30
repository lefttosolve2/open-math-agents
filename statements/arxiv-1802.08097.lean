import Mathlib

/-!
# Cyclic orbits of the Young diagrams in a three by three rectangle

Alexander Kuznetsov and Maxim Smirnov, *On residual categories for Grassmannians*,
Example 3.3. https://arxiv.org/abs/1802.08097

Each triple lists the row lengths, including zero rows. The four lists give the
cyclic orbits in the order of the action in (3.3). We also determine the upper
triangular, strictly upper triangular, and lexicographically minimal representatives.
-/

namespace OMA.S_arxiv_1802_08097

open Function
abbrev Diagram := Fin 4 × Fin 4 × Fin 4
def valid : Diagram → Bool
  | (a, b, c) => decide (c ≤ b ∧ b ≤ a)

def rotate : Diagram → Diagram
  | (a, b, c) => if a = 3 then (b, c, 0) else (a + 1, b + 1, c + 1)

def upper : Diagram → Bool
  | (a, b, c) => decide (a ≤ 2 ∧ b ≤ 1 ∧ b ≤ a ∧ c = 0)

def strict : Diagram → Bool
  | (a, b, c) => decide (a < 2 ∧ b < 1 ∧ c = 0)

def lexCode : Diagram → ℕ
  | (a, b, c) => 16 * a.val + 4 * b.val + c.val

def cycles : List (List Diagram) :=
  [[(0,0,0), (1,1,1), (2,2,2), (3,3,3), (3,3,0), (3,0,0)],
   [(1,0,0), (2,1,1), (3,2,2), (2,2,0), (3,3,1), (3,1,0)],
   [(1,1,0), (2,2,1), (3,3,2), (3,2,0), (2,0,0), (3,1,1)],
   [(2,1,0), (3,2,1)]]

def isCycle (l : List Diagram) : Bool :=
  decide l.Nodup &&
    (l.zipWith (fun x y => decide (rotate x = y)) (l.drop 1 ++ l.take 1)).all id

theorem main :
    cycles.all isCycle = true ∧
    (∀ d : Diagram, cycles.flatten.count d = if valid d then 1 else 0) ∧
    (∀ d : Diagram, upper d = true ↔
      d ∈ ([(0,0,0), (1,0,0), (1,1,0), (2,0,0), (2,1,0)] : List Diagram)) ∧
    (∀ d : Diagram, strict d = true ↔ d ∈ ([(0,0,0), (1,0,0)] : List Diagram)) ∧
    (∀ d : Diagram,
      (upper d = true ∧ ∀ k : Fin 6, upper (rotate^[k.val] d) = true →
        lexCode d ≤ lexCode (rotate^[k.val] d)) ↔
      d ∈ ([(0,0,0), (1,0,0), (1,1,0), (2,1,0)] : List Diagram)) := by
  sorry

end OMA.S_arxiv_1802_08097
