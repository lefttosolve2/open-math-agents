import OMAStatements.S_mo_141090
import Mathlib

open OMA.S_mo_141090

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  constructor
  · intro n m hn hnon hdesc
    have hlast : n - 1 ≠ 0 := by omega
    have inter (s : ℤ) : branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      constructor
      · intro h
        obtain ⟨h, _⟩ := h
        have h0 := h 0 (by omega)
        simp at h0
        refine ⟨h0.2, h0.1, ?_⟩
        intro i hi hin
        have hprev := h (i - 1) (by omega)
        have hp : i - 1 ≠ 0 := by omega
        have hpi : i - 1 + 1 = i := by omega
        simp [hp, hpi] at hprev
        exact le_antisymm hprev.2 (hnon i hin)
      · rintro ⟨hlo, hhi, hz⟩
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases h : i = 0
          · subst i
            simpa using And.intro hhi hlo
          · have hh := hz (i + 1) (by omega) hi
            simpa [h, hh] using hnon i (by omega)
        · simpa [hlast] using hnon (n - 1) (by omega)
    refine ⟨inter, ?_⟩
    intro s hs
    obtain ⟨hlo, hhi, hz⟩ := (inter s).1 hs
    have hd := hdesc 0 (by omega)
    have h₁ : branches n m (m 1) := (inter _).2 ⟨le_rfl, hd, hz⟩
    have h₀ : branches n m (m 0) := (inter _).2 ⟨hd, le_rfl, hz⟩
    constructor
    · constructor
      · intro h
        exact le_antisymm hlo (h _ h₁)
      · intro h t ht
        rw [← h]
        exact ((inter t).1 ht).1
    · constructor
      · intro h
        exact le_antisymm (h _ h₀) hhi
      · intro h t ht
        rw [← h]
        exact ((inter t).1 ht).2.1
  · intro m s
    simpa [branches, abs_le, neg_le]
