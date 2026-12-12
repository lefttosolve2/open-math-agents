import OMAStatements.S_mo_321862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    obtain ⟨h1, h2⟩ := hn
    interval_cases n <;> norm_num
  · intro x hx y hy h
    simp only [Set.mem_Icc] at hx hy
    simp only at h
    obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    have ea : (a+1)^2 - (a+1) = a^2 + a := by
      have : (a+1)^2 = (a^2 + a) + (a+1) := by ring
      omega
    have eb : (b+1)^2 - (b+1) = b^2 + b := by
      have : (b+1)^2 = (b^2 + b) + (b+1) := by ring
      omega
    rw [ea, eb] at h
    have h' : a^2 + a = b^2 + b := by omega
    rcases lt_trichotomy a b with hab | hab | hab
    · exfalso; nlinarith
    · rw [hab]
    · exfalso; nlinarith
