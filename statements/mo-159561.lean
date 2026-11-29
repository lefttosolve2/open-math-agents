import Mathlib

/-!
# Integral points in a polytope inside the unit cube

Source: https://mathoverflow.net/questions/159561

A cube-constrained system of linear inequalities has an integer point exactly
when one of its Boolean vertices is feasible. Conversely, each Boolean clause
can be encoded as a single linear inequality with integer coefficients, giving a
reduction from Boolean satisfiability. Cube-constrained systems can also be
nonempty with no integer point, even if there is just one feasible point.
-/

namespace OMA.S_mo_159561

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc 0 1) ∧ ∀ j, (b j : ℝ) ≤ ∑ i, (A j i : ℝ) * x i

def vertex {n : ℕ} (v : Fin n → Bool) : Fin n → ℝ :=
  fun i => if v i then 1 else 0

theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      (∃ z : Fin n → ℤ, feasible A b (fun i => z i)) ↔
      ∃ v : Fin n → Bool, feasible A b (vertex v)) ∧
    (∀ (m n : ℕ) (clauses : Fin m → Finset (Fin n × Bool)),
      ∃ (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
        ∀ v : Fin n → Bool, feasible A b (vertex v) ↔
          ∀ j, ∃ l ∈ clauses j, v l.1 = l.2) ∧
    (∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ),
      (∃ i j, A i j = 2) ∧ (∃ x, feasible A b x) ∧
      ¬ ∃ z : Fin 1 → ℤ, feasible A b (fun i => z i)) := by
  sorry

end OMA.S_mo_159561
