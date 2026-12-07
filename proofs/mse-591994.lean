import OMAStatements.S_mse_591994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_591994.main := by
  constructor
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hn : n = n' := Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h2
    subst hn
    have hm : m = m' := by omega
    subst hm
    rfl
  · intro h
    obtain ⟨⟨m, n⟩, hp⟩ := h (0, 1)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨h1, h2⟩ := hp
    have hn : n = 0 := by omega
    subst hn
    norm_num at h2
