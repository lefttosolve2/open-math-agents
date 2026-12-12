import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H2_R1

open SimpleGraph
open Arxiv.«2606.03696»

def H1 : Prop := ∀ (k : ℕ), 1 ≤ k → k = 1 → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 5 * k ^ 2 + 7 * k ≤ Fintype.card V → IsKConnected G k → ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree → ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference → ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath → P.support.length + 1 ≤ k
def H2 : Prop := ∀ (k : ℕ), 1 ≤ k → k ≠ 1 → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 5 * k ^ 2 + 7 * k ≤ Fintype.card V → IsKConnected G k → ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree → ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference → ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath → P.support.length + 1 ≤ k
theorem main : H1 → H2 → OMA.R_Arxiv_2606_03696_bondy_conjecture_R1.H2 := by
  intro hA hB k hk
  by_cases h : k = 1
  · exact hA k hk h
  · exact hB k hk h
end OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H2_R1
