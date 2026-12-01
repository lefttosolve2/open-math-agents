import OMAStatements.S_mo_330895
import Mathlib

open OMA.S_mo_330895

lemma rad4 : primalityRadii 4 = {1} := by decide

theorem OMA.solution : type_of% @OMA.S_mo_330895.main := by
  intro ε hε
  refine ⟨4, by decide, by norm_num, {1}, by rw [rad4], ?_, ?_⟩
  · intro a ha b hb c hc d hd _
    simp only [Finset.mem_singleton] at ha hb hc hd
    subst ha hb hc hd
    simp
  · have hg : g 4 = 1 := by unfold g; rw [rad4]; rfl
    rw [hg]
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
