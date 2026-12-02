import OMAReductions.R_OeisA159829_conjecture2_R1
import Mathlib

open Filter Asymptotics OeisA159829

theorem OMA.solution : OMA.R_OeisA159829_conjecture2_R1.H1 := by
  unfold OMA.R_OeisA159829_conjecture2_R1.H1
  intro h k hk
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h k hk ((({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1})).ncard + 1)
  have h2 : (({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1}) ∩ Set.Iio N).ncard ≤ (({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1})).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega
