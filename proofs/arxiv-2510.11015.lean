import OMAStatements.S_arxiv_2510_11015
import Mathlib

namespace OMA.PQueue

open OMA.S_arxiv_2510_11015

theorem le_all {n : ℕ} (event : ℕ → Event n) (initial : ℕ) (j : Fin n) :
    ∀ k, queueLength event none initial k ≤ queueLength event (some j) initial k := by
  intro k
  induction k with
  | zero => simp [queueLength]
  | succ k ih =>
    simp only [queueLength]
    cases event k with
    | arrival => simp only; omega
    | completion i =>
      simp only
      simp only [reduceCtorEq, if_false]
      split_ifs <;> omega

end OMA.PQueue

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  exact OMA.PQueue.le_all event initial j _
