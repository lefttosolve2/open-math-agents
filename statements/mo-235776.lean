import Mathlib

/-! Manfred Weis, MathOverflow question 235776, on recognizing planar hull edges
using only comparisons of edge-length subset sums and incidence. In a K4 we
measure triangles by perimeter, consistent with the subset-sum comparison model.
When a maximum ties we allow every maximizing choice. The supporting-line test
characterizes hull edges on the distinct general-position configurations used
for the positive example and the impossibility result.

The three clauses give a nontrivial upper bound, an additional length-only
deletion criterion with a witness beyond the original rule, and the answer to
the all-edges recognition question. For the last question the labeled observation
contains comparisons on the whole complete graph, hence includes every K4.
Source: https://mathoverflow.net/questions/235776 -/

noncomputable section
namespace OMA.S_mo_235776

abbrev Plane := ℝ × ℝ

def length (p q : Plane) : ℝ := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

def det (p q r : Plane) := (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def general {ι : Type*} (p : ι → Plane) :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (p i) (p j) (p k) ≠ 0

def supported {ι : Type*} (p : ι → Plane) (i j : ι) :=
  (∀ k, 0 ≤ det (p i) (p j) (p k)) ∨ (∀ k, det (p i) (p j) (p k) ≤ 0)

abbrev Edge (n : ℕ) := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}

def edgeLength {n : ℕ} (p : Option (Fin n) → Plane) : Edge n → ℝ
  | .inl i => length (p none) (p (some i))
  | .inr ij => length (p (some ij.val.1)) (p (some ij.val.2))

def observe {n : ℕ} (p : Option (Fin n) → Plane) (a b : Finset (Edge n)) : Prop :=
  (∑ i ∈ a, edgeLength p i) ≤ ∑ i ∈ b, edgeLength p i

def matching {ι : Type*} (p : ι → Plane) (a b c d : ι) :=
  length (p a) (p b) + length (p c) (p d)

def perimeter {ι : Type*} (p : ι → Plane) (a b c : ι) :=
  length (p a) (p b) + length (p a) (p c) + length (p b) (p c)

def selected {ι : Type*} (p : ι → Plane) (a b c d : ι) :=
  matching p a c b d ≤ matching p a b c d ∧ matching p a d b c ≤ matching p a b c d ∧
  perimeter p a c d ≤ perimeter p b c d ∧ perimeter p a b d ≤ perimeter p b c d ∧
  perimeter p a b c ≤ perimeter p b c d

def removed {ι : Type*} (p : ι → Plane) (a b : ι) :=
  ∃ c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (selected p a b c d ∨ selected p b a c d)

def fourNeighbors {ι : Type*} (p : ι → Plane) (a : ι) :=
  ∃ nb : Fin 4 → ι, ∀ i j, i ≠ j →
    max (length (p a) (p (nb i))) (length (p a) (p (nb j))) < length (p (nb i)) (p (nb j))

theorem main :
    (∀ (n : ℕ) (p : Fin n → Plane) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ i j, removed p i j → ¬ G.Adj i j) → 3 * G.edgeFinset.card ≤ n^2) ∧
    ((∀ (n : ℕ) (p : Fin n → Plane) (a b : Fin n), p a ≠ p b →
        fourNeighbors p a → ¬supported p a b) ∧
      ∃ (p : Fin 5 → Plane) (a b : Fin 5), general p ∧ p a ≠ p b ∧
        fourNeighbors p a ∧ ¬removed p a b) ∧
    (∀ k : ℕ, ¬ ∃ D : (Finset (Edge (k+3)) → Finset (Edge (k+3)) → Prop) → Prop,
      ∀ p : Option (Fin (k+3)) → Plane, Function.Injective p → general p →
        (D (observe p) ↔ supported p (some 0) (some (Fin.last (k+2))))) := by
  sorry

end OMA.S_mo_235776
