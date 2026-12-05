import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Nakamigawa and Sakuma, Structural Origins of Cubic Complexity in Pebble
Motion, https://arxiv.org/abs/2503.20550, Conjecture 1 (on trees). -/
namespace OMA.S_arxiv_2503_20550

abbrev Configuration (p n : ℕ) := Fin p ↪ Fin n

/-- One labelled pebble slides along an edge into an unoccupied vertex. -/
def Move {p n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Configuration p n) : Prop :=
  ∃ j : Fin p, G.Adj (A j) (B j) ∧ (∀ i : Fin p, A i ≠ B j) ∧
    ∀ i : Fin p, i ≠ j → A i = B i

/-- Reachability in exactly a specified number of legal moves. -/
def Moves {p n : ℕ} (G : SimpleGraph (Fin n)) :
    ℕ → Configuration p n → Configuration p n → Prop
  | 0, A, B => A = B
  | l + 1, A, B => ∃ C : Configuration p n, Move G A C ∧ Moves G l C B

/-- Feasible tree instances of unbounded board order with shortest solution
length of order n² log n. -/
theorem main : ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 2 ≤ n ∧
      ∃ G : SimpleGraph (Fin n), G.IsTree ∧
      ∃ A B : Configuration p n, ∃ l : ℕ,
      Moves G l A B ∧ (∀ m, Moves G m A B → l ≤ m) ∧
      lower * (n : ℝ)^2 * Real.log n ≤ l ∧
      (l : ℝ) ≤ upper * (n : ℝ)^2 * Real.log n := by
  sorry

end OMA.S_arxiv_2503_20550
