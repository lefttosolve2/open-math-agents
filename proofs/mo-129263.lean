import OMAStatements.S_mo_129263
import Mathlib

open OMA.S_mo_129263

-- Problem: Variant of an Expander graph: Probability that S random points cast a shadow/projection of size at most S/2 on each face of a cube.
-- Upstream: formal-conjectures statements/mo-129263.lean:0 (declaration main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU : U.card = 100 := by simp [U]
  have hT : (U.powersetCard 33).card = Nat.choose 100 33 := by
    rw [Finset.card_powersetCard, hU]
  have h1 : ((U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
    have := Finset.card_filter_powersetCard_subset {i} U 33
      (Finset.singleton_subset_iff.mpr hi) (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, hU] at this
    convert this using 2
  have h2 : ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      Nat.choose 98 31 := by
    have hsub : ({i, j} : Finset ℕ) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_filter_powersetCard_subset {i, j} U 33 hsub
      (by rw [Finset.card_pair hij]; norm_num)
    rw [Finset.card_pair hij, hU] at this
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
    convert this using 2
  have r1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have r2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  have hpos : (0 : ℚ) < Nat.choose 100 33 := by exact_mod_cast Nat.choose_pos (by norm_num)
  have hUU : i ∈ U ∧ j ∈ U := ⟨hi, hj⟩
  constructor
  · unfold prob
    rw [h1, hT, if_pos hi]
    generalize (Nat.choose 99 32 : ℚ) = c1 at *
    generalize (Nat.choose 100 33 : ℚ) = c0 at *
    field_simp
    linarith [r1]
  · unfold prob
    rw [h2, hT, if_pos hUU]
    generalize (Nat.choose 98 31 : ℚ) = c2 at *
    generalize (Nat.choose 99 32 : ℚ) = c1 at *
    generalize (Nat.choose 100 33 : ℚ) = c0 at *
    field_simp
    linarith [r1, r2]
