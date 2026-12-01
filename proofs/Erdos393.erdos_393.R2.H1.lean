import OMAReductions.R_Erdos393_erdos_393_R2
import Mathlib

open Filter
open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R2.H1 := by
  intro h2
  have key : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, i = n ! := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  rw [tendsto_atTop]
  intro M
  filter_upwards [h2 M, eventually_ge_atTop 2] with n hn hn2
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !}.Nonempty := by
    refine ⟨n - 1, by omega, 1, Finset.Icc 1 n, ?_, ?_, ?_, key n⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega
  obtain ⟨h1, a, s, hs, ha, has, hp⟩ := Nat.sInf_mem hne
  unfold Erdos393.f
  by_contra hlt
  push_neg at hlt
  exact hn _ h1 hlt.le a s hs ha has hp
