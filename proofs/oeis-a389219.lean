import OMAStatements.S_oeis_a389219
import Mathlib
open OMA.S_oeis_a389219 in
theorem aux (n : ℕ) (P : ℕ → Prop) :
    divisorSum n P + divisorSum n (fun d => ¬ P d) = ∑ d ∈ n.divisors, d := by
  classical
  unfold divisorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : P d <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  intro H n hn
  obtain ⟨he, hs⟩ := hn
  have h1 := H n he
  have a1 := aux n (OMA.S_oeis_a389219.unitary n)
  have a2 := aux n Squarefree
  unfold OMA.S_oeis_a389219.a388986 at h1
  refine ⟨he, ?_⟩
  omega
