import Mathlib

/-!
Source: https://mathoverflow.net/questions/181628

In the binomial random graph with edge probability alpha times log(n) divided by n, how many
neighbors of a vertex can be closer to another vertex? Simultaneously for every pair at
distance at most half the asymptotic diameter scale, with probability tending to one there
are at most five such neighbors. Graph distance is used only inside the same component.
The probability is clipped to the unit interval for the finitely many small sizes where the
displayed edge probability might exceed one. There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_181628

open Filter MeasureTheory

noncomputable def chance (a : ℝ) (n : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 (a * Real.log n / n)), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

noncomputable def radius (n : ℕ) : ℕ := ⌊Real.log n / (2*Real.log (Real.log n))⌋₊

noncomputable def closer {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => G.Adj u w ∧ G.dist v w < G.dist v u)

def bad {n : ℕ} (r : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ u v, G.Reachable v u ∧ G.dist v u ≤ r ∧ 6 ≤ (closer G u v).card}

theorem main : ∀ a : ℝ, 1 < a → Tendsto
    (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (chance a n)).real (bad (radius n)))
    atTop (nhds 0) := by
  sorry

end OMA.S_mo_181628
