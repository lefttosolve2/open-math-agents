import OMAStatements.S_mse_561718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_561718.main := by
  intro C h1 hrec n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have h : n = 1 := by omega
      subst h
      simp [h1]
    · rw [hrec n hge]
      obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
      have hc := ih (n / 2) (by omega) (by omega)
      rw [hm] at hc ⊢
      simp only [Nat.add_sub_cancel] at hc
      rcases (show n = 2 * m + 2 ∨ n = 2 * m + 3 by omega) with h | h
      · subst h
        have e : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        rw [e]
        nlinarith [hc]
      · subst h
        have e : 2 * m + 3 - 1 = 2 * m + 2 := by omega
        rw [e]
        nlinarith [hc]
