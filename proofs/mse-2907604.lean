import OMAStatements.S_mse_2907604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2907604.main := by
  intro a s ha0 ha1 hs0 hs
  have hb : ∀ n, 0 ≤ s n ∧ s n ≤ 1 := by
    intro n
    induction n with
    | zero =>
      rw [hs0]
      constructor <;> linarith
    | succ k ih =>
      have h := hs k
      obtain ⟨h1, h2⟩ := ih
      constructor <;> nlinarith
  have hm : ∀ n, s n ≤ s (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h := hs 0
      rw [hs0] at h ⊢
      nlinarith
    | succ k ih =>
      have h1 := hs k
      have h2 := hs (k + 1)
      have h3 := (hb k).1
      have h4 := (hb (k + 1)).1
      nlinarith
  exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ hm) ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩⟩
