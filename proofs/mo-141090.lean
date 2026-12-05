import OMAStatements.S_mo_141090
import Mathlib

/-!
For n at least 2, the interlacing conditions say m 1 ≤ s ≤ m 0 (index 0) and
m (i+1) ≤ 0 for the other indices, which with nonnegativity forces m i = 0 for 2 ≤ i < n.
So the branch values form the interval [m 1, m 0], whose endpoints are its least and
greatest elements. For n = 1 only the condition m 0 ≥ |s| remains.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  refine ⟨fun n m hn hnn hdec => ?_, fun m s => ?_⟩
  · have A1 : ∀ s, OMA.S_mo_141090.branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      intro s
      show ((∀ i : ℕ, i + 1 < n → m i ≥ (if i = 0 then s else 0) ∧
        (if i = 0 then s else 0) ≥ m (i + 1)) ∧ m (n - 1) ≥ |(if n - 1 = 0 then s else 0)|) ↔ _
      constructor
      · rintro ⟨h1, -⟩
        have h0 := h1 0 (by omega)
        rw [if_pos rfl] at h0
        refine ⟨h0.2, h0.1, fun i hi2 hin => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj := (h1 j (by omega)).2
        rw [if_neg (show j ≠ 0 by omega)] at hj
        exact le_antisymm hj (hnn (j + 1) hin)
      · rintro ⟨hs1, hs0, hz⟩
        refine ⟨fun i hi => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with rfl | hpos
          · rw [if_pos rfl]
            exact ⟨hs0, hs1⟩
          · rw [if_neg (show i ≠ 0 by omega)]
            exact ⟨hnn i (by omega), (hz (i + 1) (by omega) hi).le⟩
        · rw [if_neg (show n - 1 ≠ 0 by omega), abs_zero]
          exact hnn (n - 1) (by omega)
    refine ⟨A1, fun s hb => ?_⟩
    obtain ⟨hs1, hs0, hz⟩ := (A1 s).mp hb
    have hd0 : m 1 ≤ m 0 := hdec 0 (by omega)
    constructor
    · constructor
      · intro h
        exact le_antisymm hs1 (h (m 1) ((A1 (m 1)).mpr ⟨le_rfl, hd0, hz⟩))
      · rintro h t ht
        rw [← h]
        exact ((A1 t).mp ht).1
    · constructor
      · intro h
        exact le_antisymm (h (m 0) ((A1 (m 0)).mpr ⟨hd0, le_rfl, hz⟩)) hs0
      · rintro h t ht
        rw [← h]
        exact ((A1 t).mp ht).2.1
  · show ((∀ i : ℕ, i + 1 < 1 → m i ≥ (if i = 0 then s else 0) ∧
      (if i = 0 then s else 0) ≥ m (i + 1)) ∧ m (1 - 1) ≥ |(if 1 - 1 = 0 then s else 0)|) ↔ _
    rw [show (1 : ℕ) - 1 = 0 from rfl, if_pos rfl]
    constructor
    · rintro ⟨-, h⟩
      exact abs_le.mp h
    · intro h
      exact ⟨fun i hi => absurd hi (by omega), abs_le.mpr h⟩
