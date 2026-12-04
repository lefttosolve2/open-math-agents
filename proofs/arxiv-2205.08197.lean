import OMAStatements.S_arxiv_2205_08197

namespace OMA.X_arxiv_2205_08197

open OMA.S_arxiv_2205_08197

theorem ident (u v e₃ e₄ e₅ e₆ : ℤ) (h3 : e₃^2 = 1) (h4 : e₄^2 = 1) (h5 : e₅^2 = 1)
    (h6 : e₆^2 = 1) :
    3 * (10*v - 5*e₅ - 2*e₆)^2 - (-390*u + 300*v + shift e₃ e₄ e₅ e₆)^2 =
      390 * linking u v e₃ e₄ e₅ e₆ - 364 := by
  unfold linking shift
  linear_combination (-130) * h3 + 39 * h4 - 195 * h5 - 78 * h6

end OMA.X_arxiv_2205_08197

open OMA.S_arxiv_2205_08197 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hc, hl, hX, hY⟩, _⟩
    simp only at hc hl hX hY
    have hv : (X + 5*e₅ + 2*e₆) / 10 = v := by
      rw [hX]; omega
    have hnum : 300 * ((X + 5*e₅ + 2*e₆) / 10) + shift e₃ e₄ e₅ e₆ - Y = 390 * u := by
      rw [hv, hY]; ring
    have hid := OMA.X_arxiv_2205_08197.ident u v e₃ e₄ e₅ e₆ h3 h4 h5 h6
    simp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hX, hY, hid, hl]; ring
    · rw [hX]; exact ⟨v, by ring⟩
    · rw [hnum]; exact ⟨u, rfl⟩
    · rw [hnum, hv, Int.mul_ediv_cancel_left u (by norm_num)]; exact hc
  · simp only
    rintro ⟨hP, ⟨a, ha⟩, ⟨b, hb⟩, hc⟩
    set v := (X + 5*e₅ + 2*e₆) / 10 with hvdef
    have hv : v = a := by rw [hvdef, ha, Int.mul_ediv_cancel_left a (by norm_num)]
    rw [hb, Int.mul_ediv_cancel_left b (by norm_num)] at hc
    have hX : X = 10 * v - 5*e₅ - 2*e₆ := by rw [hv]; linarith
    have hY : Y = -390 * b + 300 * v + shift e₃ e₄ e₅ e₆ := by linarith
    have hid := OMA.X_arxiv_2205_08197.ident b v e₃ e₄ e₅ e₆ h3 h4 h5 h6
    refine ⟨(b, v), ⟨hc, ?_, hX, hY⟩, ?_⟩
    · simp only
      rw [← hX, ← hY, hP] at hid
      linarith
    · rintro ⟨p1, p2⟩ ⟨_, _, hX', hY'⟩
      simp only at hX' hY'
      have e2 : p2 = v := by linarith
      have e1 : p1 = b := by subst e2; linarith
      rw [e1, e2]
