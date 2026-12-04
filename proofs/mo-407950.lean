import OMAStatements.S_mo_407950
import Mathlib

-- If exactly 15 of the 16 assignments satisfied the formula there would be a unique falsifying
-- assignment. It falsifies some clause, which mentions at most 3 of the 4 variables; flipping an
-- unused variable gives a second falsifying assignment.

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h15
  set p : (Fin 4 → Bool) → Prop := fun σ => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2 with hp
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4 → Bool))) p
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by
    rw [Finset.card_univ]; simp
  rw [h15, hcard] at htot
  have hone : (Finset.univ.filter (fun σ : Fin 4 → Bool => ¬ p σ)).card = 1 := by omega
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.mp hone
  have hmem0 : σ0 ∈ Finset.univ.filter (fun σ : Fin 4 → Bool => ¬ p σ) := by
    rw [hσ0]; exact Finset.mem_singleton_self _
  have hnot : ¬ p σ0 := (Finset.mem_filter.mp hmem0).2
  rw [hp] at hnot
  push_neg at hnot
  obtain ⟨m, hm⟩ := hnot
  have hfree : ∀ a b c : Fin 4, ∃ v : Fin 4, v ≠ a ∧ v ≠ b ∧ v ≠ c := by decide
  obtain ⟨v, hv0, hv1, hv2⟩ := hfree (f m 0).1 (f m 1).1 (f m 2).1
  have hvi : ∀ i : Fin 3, (f m i).1 ≠ v := by
    intro i
    fin_cases i
    · exact fun h => hv0 h.symm
    · exact fun h => hv1 h.symm
    · exact fun h => hv2 h.symm
  set σ1 : Fin 4 → Bool := Function.update σ0 v (!σ0 v) with hσ1
  have hne : σ1 ≠ σ0 := by
    intro h
    have := congrFun h v
    rw [hσ1, Function.update_self] at this
    cases hb : σ0 v <;> rw [hb] at this <;> simp at this
  have hnot1 : ¬ p σ1 := by
    rw [hp]
    push_neg
    refine ⟨m, fun i => ?_⟩
    rw [hσ1, Function.update_of_ne (hvi i)]
    exact hm i
  have hmem1 : σ1 ∈ Finset.univ.filter (fun σ : Fin 4 → Bool => ¬ p σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot1⟩
  rw [hσ0, Finset.mem_singleton] at hmem1
  exact hne hmem1
