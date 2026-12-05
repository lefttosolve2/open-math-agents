import OMAStatements.S_mo_231932
open OMA.S_mo_231932
namespace OMAAux_S_mo_231932

theorem main_aux : ∀ (p : ℝ), 0 < p → p < 1 →
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      0 ≤ (enc p x).2 ∧ (enc p x).2 < 1 ∧ dec p (enc p x).1 (enc p x).2 = x) ∧
    (∀ (b : Bool) (u : ℝ), 0 ≤ u → u < 1 →
      0 ≤ dec p b u ∧ dec p b u < 1 ∧ enc p (dec p b u) = (b,u))  := by
  intro p hp0 hp1
  have q : 0 < 1 - p := by linarith
  constructor
  · intro x hx0 hx1
    unfold enc
    split
    · rename_i h
      refine ⟨div_nonneg hx0 hp0.le, (div_lt_one hp0).mpr h, ?_⟩
      simp only [dec, if_true]
      field_simp
    · rename_i h
      have h' : p ≤ x := not_lt.mp h
      refine ⟨div_nonneg (by linarith) q.le, (div_lt_one q).mpr (by linarith), ?_⟩
      simp only [dec, Bool.false_eq_true, if_false]
      field_simp
      ring
  · intro b u hu0 hu1
    cases b
    · have e : dec p false u = p + (1 - p) * u := by simp [dec]
      rw [e]
      have h1 : 0 ≤ (1 - p) * u := mul_nonneg q.le hu0
      refine ⟨by linarith, by nlinarith, ?_⟩
      rw [enc, if_neg (by linarith)]
      refine Prod.ext rfl ?_
      show (p + (1 - p) * u - p) / (1 - p) = u
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ q.ne']
    · have e : dec p true u = p * u := by simp [dec]
      rw [e]
      have h1 : p * u < p := by nlinarith
      refine ⟨mul_nonneg hp0.le hu0, by linarith, ?_⟩
      rw [enc, if_pos h1]
      refine Prod.ext rfl ?_
      show p * u / p = u
      rw [mul_div_cancel_left₀ _ hp0.ne']
end OMAAux_S_mo_231932

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by exact @OMAAux_S_mo_231932.main_aux
