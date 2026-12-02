import OMAReductions.R_OeisA159829_conjecture2_R1
import Mathlib.Data.Set.Card

theorem OMA.solution : OMA.R_OeisA159829_conjecture2_R1.H1 := by
  intro h k hk
  by_contra hni
  let s : Set ℕ := {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1}
  have hf : s.Finite := (Set.not_infinite (s := s)).mp hni
  let m : ℕ := s.ncard + 1
  obtain ⟨N, hN⟩ := h k hk m
  have hle : (s ∩ Set.Iio N).ncard ≤ s.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hf
  have hm : m ≤ s.ncard := le_trans hN hle
  have hm' : s.ncard + 1 ≤ s.ncard := by
    simpa [m] using hm
  exact Nat.not_succ_le_self s.ncard hm'
