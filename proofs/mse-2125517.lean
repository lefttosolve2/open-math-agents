import OMAStatements.S_mse_2125517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2125517.main := by
  intro a b f _ hf c hca hcb
  have key : ∀ m : ℕ, a + m ≤ b → c ≤ f (a + m) → ∃ n, a ≤ n ∧ n ≤ a + m ∧ f n = c := by
    intro m
    induction m with
    | zero =>
      intro _ hc
      simp only [Nat.cast_zero, add_zero] at hc ⊢
      exact ⟨a, le_refl a, le_refl a, by omega⟩
    | succ m ih =>
      intro hm hc
      push_cast at hm hc ⊢
      by_cases h : c ≤ f (a + m)
      · obtain ⟨n, h1, h2, h3⟩ := ih (by omega) h
        exact ⟨n, h1, by omega, h3⟩
      · push_neg at h
        have hs := hf (a + m) (by omega) (by omega)
        rw [abs_le] at hs
        rw [← add_assoc] at hc
        exact ⟨a + m + 1, by omega, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  obtain ⟨n, h1, h2, h3⟩ := key m (by omega) (by rw [← hm]; exact hcb)
  exact ⟨n, h1, by omega, h3⟩
