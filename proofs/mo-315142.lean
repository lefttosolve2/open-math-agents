import OMAStatements.S_mo_315142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho ρ
  have h1 : ∑ i, w (even i)
      = (∑ i, even i) - (2 : ℚ) • ∑ i, (if ne i then even (σ i) else 0) := by
    rw [← Equiv.sum_comp σ even, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i]
    split_ifs
    · module
    · simp
  have h2 : ∑ j, w (odd j)
      = (∑ j, odd j) - (2 : ℚ) • ∑ j, (if no j then odd (τ j) else 0) := by
    rw [← Equiv.sum_comp τ odd, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ho j]
    split_ifs
    · module
    · simp
  have hw : w ρ = (1 / 2 : ℚ) • ((∑ i, w (even i)) - ∑ j, w (odd j)) := by
    simp only [ρ, map_smul, map_sub, map_sum]
  rw [hw, h1, h2]
  simp only [ρ]
  module
