import OMAStatements.S_oeis_a389219
import Mathlib

theorem OMA.a389219_split (n : ℕ) (P : ℕ → Prop) :
    OMA.S_oeis_a389219.divisorSum n P + OMA.S_oeis_a389219.divisorSum n (fun d => ¬ P d) =
      ∑ d ∈ n.divisors, d := by
  classical
  unfold OMA.S_oeis_a389219.divisorSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : P d <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  intro H n hn
  refine ⟨hn.1, ?_⟩
  have h1 := H n hn.1
  unfold OMA.S_oeis_a389219.a388986 at h1
  have e1 := OMA.a389219_split n (OMA.S_oeis_a389219.unitary n)
  have e2 := OMA.a389219_split n Squarefree
  have h2 := hn.2
  omega

