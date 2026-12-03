import OMAStatements.S_mo_231932

namespace OMA.P_mo_231932
open OMA.S_mo_231932

theorem solution : ∀ (p : ℝ), 0 < p → p < 1 →
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      0 ≤ (enc p x).2 ∧ (enc p x).2 < 1 ∧ dec p (enc p x).1 (enc p x).2 = x) ∧
    (∀ (b : Bool) (u : ℝ), 0 ≤ u → u < 1 →
      0 ≤ dec p b u ∧ dec p b u < 1 ∧ enc p (dec p b u) = (b,u)) := by
  intro p hp0 hp1
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h1p : 0 < 1 - p := by linarith
  have h1pne : 1 - p ≠ 0 := ne_of_gt h1p
  constructor
  · intro x hx0 hx1
    by_cases hlt : x < p
    · have henc : enc p x = (true, x / p) := if_pos hlt
      rw [henc]
      dsimp only [dec]
      rw [if_pos rfl]
      refine ⟨div_nonneg hx0 (le_of_lt hp0), (div_lt_one hp0).mpr hlt, ?_⟩
      field_simp [hpne]
    · have henc : enc p x = (false, (x - p) / (1 - p)) := if_neg hlt
      have hge : p ≤ x := not_lt.mp hlt
      rw [henc]
      dsimp only [dec]
      rw [if_neg Bool.false_ne_true]
      refine ⟨div_nonneg (by linarith) (le_of_lt h1p), (div_lt_one h1p).mpr (by linarith), ?_⟩
      field_simp [h1pne]; ring
  · intro b u hu0 hu1
    cases b
    · have hdec : dec p false u = p + (1 - p) * u := rfl
      have hge : ¬ (p + (1 - p) * u < p) := by nlinarith
      rw [hdec]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only [enc]
      rw [if_neg hge]
      ext
      · rfl
      · field_simp [h1pne]; ring
    · have hdec : dec p true u = p * u := rfl
      have hlt : p * u < p := by nlinarith
      rw [hdec]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only [enc]
      rw [if_pos hlt]
      ext
      · rfl
      · field_simp [hpne]

end OMA.P_mo_231932

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := OMA.P_mo_231932.solution
