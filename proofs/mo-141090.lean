import OMAStatements.S_mo_141090
import Mathlib

theorem OMA.branches_iff_aux (n : ℕ) (m : ℕ → ℤ) (t : ℤ) :
    OMA.S_mo_141090.branches n m t ↔
      (∀ i : ℕ, i + 1 < n →
        m i ≥ (if i = 0 then t else 0) ∧ (if i = 0 then t else 0) ≥ m (i + 1)) ∧
      m (n - 1) ≥ |if n - 1 = 0 then t else 0| := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  refine ⟨?_, ?_⟩
  · intro n m hn hnn hmono
    have key : ∀ s : ℤ, OMA.S_mo_141090.branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      intro s
      rw [OMA.branches_iff_aux]
      constructor
      · rintro ⟨h1, _⟩
        have h0 : m 0 ≥ s ∧ s ≥ m 1 := by simpa using h1 0 (by omega)
        refine ⟨h0.2, h0.1, ?_⟩
        intro i hi2 hin
        have hi := h1 (i - 1) (by omega)
        have hne : i - 1 ≠ 0 := by omega
        have hii : i - 1 + 1 = i := by omega
        rw [if_neg hne, hii] at hi
        have hpos := hnn i hin
        omega
      · rintro ⟨h1, h2, hz⟩
        refine ⟨?_, ?_⟩
        · intro i hi
          rcases Nat.eq_zero_or_pos i with h | h
          · subst h
            simpa using And.intro h2 h1
          · have hne : i ≠ 0 := by omega
            rw [if_neg hne]
            have hpos := hnn i (by omega)
            have hzero := hz (i + 1) (by omega) hi
            omega
        · have hne : n - 1 ≠ 0 := by omega
          rw [if_neg hne, abs_zero]
          exact hnn (n - 1) (by omega)
    refine ⟨key, ?_⟩
    intro s hs
    obtain ⟨h1, h2, hz⟩ := (key s).mp hs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      have hle := h (m 1) ((key (m 1)).mpr ⟨le_refl _, le_trans h1 h2, hz⟩)
      omega
    · intro h t ht
      have hle := ((key t).mp ht).1
      omega
    · intro h
      have hle := h (m 0) ((key (m 0)).mpr ⟨le_trans h1 h2, le_refl _, hz⟩)
      omega
    · intro h t ht
      have hle := ((key t).mp ht).2.1
      omega
  · intro m s
    rw [OMA.branches_iff_aux]
    constructor
    · rintro ⟨_, h2⟩
      have h2' : |s| ≤ m 0 := by simpa using h2
      exact abs_le.mp h2'
    · intro h
      refine ⟨fun i hi => absurd hi (by omega), ?_⟩
      have h2' : |s| ≤ m 0 := abs_le.mpr h
      simpa using h2'
