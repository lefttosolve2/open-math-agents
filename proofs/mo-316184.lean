import OMAStatements.S_mo_316184
import Mathlib

universe u

open OMA.S_mo_316184

theorem OMA.aux_digit_of_le (s : SignExpansion.{u}) (i : Ordinal.{u}) (h : s.length ≤ i) :
    digit s i = 0 := by
  unfold digit
  rw [dif_neg (not_lt.mpr h)]

theorem OMA.aux_digit_cases (s : SignExpansion.{u}) (i : Ordinal.{u}) (h : i < s.length) :
    digit s i = 1 ∨ digit s i = -1 := by
  unfold digit
  rw [dif_pos h]
  by_cases hb : s.signs ⟨i, h⟩ = true
  · left; rw [if_pos hb]
  · right; rw [if_neg hb]

theorem OMA.aux_digit_bounds (s : SignExpansion.{u}) (i : Ordinal.{u}) :
    -1 ≤ digit s i ∧ digit s i ≤ 1 := by
  rcases lt_or_ge i s.length with h | h
  · rcases OMA.aux_digit_cases s i h with h1 | h1 <;> rw [h1] <;> constructor <;> norm_num
  · rw [OMA.aux_digit_of_le s i h]
    constructor <;> norm_num

theorem OMA.aux_eq_zero (s : SignExpansion.{u}) (h : s.length = 0) : s = zeroExpansion := by
  obtain ⟨len, sg⟩ := s
  simp only at h
  subst h
  unfold zeroExpansion
  congr 1
  funext i
  exact absurd i.2 (not_lt_of_ge zero_le)

theorem OMA.aux_exists_hi (h : Ordinal.{u}) (hpos : 0 < h) :
    ∃ hi : SignExpansion.{u}, hi.length = h ∧ digit hi 0 = 1 ∧
      ∀ i, 0 < i → i < h → digit hi i = -1 := by
  classical
  refine ⟨⟨h, fun i => decide (i.val = 0)⟩, rfl, ?_, ?_⟩
  · unfold digit
    simp [hpos]
  · intro i hi0 hih
    unfold digit
    simp [hih, hi0.ne']

theorem OMA.aux_exists_lo (h : Ordinal.{u}) (hpos : 0 < h) :
    ∃ lo : SignExpansion.{u}, lo.length = h ∧ digit lo 0 = -1 ∧
      ∀ i, 0 < i → i < h → digit lo i = 1 := by
  classical
  refine ⟨⟨h, fun i => decide (i.val ≠ 0)⟩, rfl, ?_, ?_⟩
  · unfold digit
    simp [hpos]
  · intro i hi0 hih
    unfold digit
    simp [hih, hi0.ne']

theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hpos hlen hord
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      simp [digit, ordinalExpansion, hj, hj.trans ha]
    · simp [digit, ordinalExpansion, ha]
  · intro hmem
    exact lt_irrefl _ (hlen _ hmem)
  · obtain ⟨hi, hil, hi0, hipos⟩ := OMA.aux_exists_hi height hpos
    obtain ⟨lo, lol, lo0, lopos⟩ := OMA.aux_exists_lo height hpos
    have hlo0 : SignLT lo zeroExpansion := by
      refine ⟨0, ?_, ?_⟩
      · intro j hj
        exact absurd hj (not_lt_of_ge zero_le)
      · rw [lo0, OMA.aux_digit_of_le zeroExpansion 0 (le_refl _)]
        norm_num
    have h0hi : SignLT zeroExpansion hi := by
      refine ⟨0, ?_, ?_⟩
      · intro j hj
        exact absurd hj (not_lt_of_ge zero_le)
      · rw [hi0, OMA.aux_digit_of_le zeroExpansion 0 (le_refl _)]
        norm_num
    refine ⟨lo, hi, ?_, ?_, hlo0, h0hi, ?_⟩
    · intro hmem
      have h1 := hlen _ hmem
      rw [lol] at h1
      exact lt_irrefl _ h1
    · intro hmem
      have h1 := hlen _ hmem
      rw [hil] at h1
      exact lt_irrefl _ h1
    · intro s hs
      constructor
      · rintro ⟨⟨i, _, hi1⟩, ⟨k, _, hk1⟩⟩
        have hsl := hlen s hs
        by_contra hne
        have hspos : 0 < s.length := by
          rcases eq_or_lt_of_le (zero_le : 0 ≤ s.length) with h | h
          · exact absurd (OMA.aux_eq_zero s h.symm) hne
          · exact h
        rcases OMA.aux_digit_cases s 0 hspos with h1 | h1
        · rcases eq_or_lt_of_le (zero_le : 0 ≤ k) with h | h
          · subst h
            rw [h1, hi0] at hk1
            exact lt_irrefl _ hk1
          · rcases lt_or_ge k height with hkh | hkh
            · rw [hipos k h hkh] at hk1
              have hb := (OMA.aux_digit_bounds s k).1
              omega
            · rw [OMA.aux_digit_of_le s k (hsl.le.trans hkh),
                OMA.aux_digit_of_le hi k (by rw [hil]; exact hkh)] at hk1
              exact lt_irrefl _ hk1
        · rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with h | h
          · subst h
            rw [h1, lo0] at hi1
            exact lt_irrefl _ hi1
          · rcases lt_or_ge i height with hih | hih
            · rw [lopos i h hih] at hi1
              have hb := (OMA.aux_digit_bounds s i).2
              omega
            · rw [OMA.aux_digit_of_le s i (hsl.le.trans hih),
                OMA.aux_digit_of_le lo i (by rw [lol]; exact hih)] at hi1
              exact lt_irrefl _ hi1
      · rintro rfl
        exact ⟨hlo0, h0hi⟩
