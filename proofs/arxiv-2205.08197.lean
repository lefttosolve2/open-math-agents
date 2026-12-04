import OMAStatements.S_arxiv_2205_08197
import Mathlib

namespace OMA.S_arxiv_2205_08197

lemma key (u v e₃ e₄ e₅ e₆ : ℤ) (h3 : e₃^2 = 1) (h4 : e₄^2 = 1) (h5 : e₅^2 = 1) (h6 : e₆^2 = 1) :
    3 * (10*v - 5*e₅ - 2*e₆)^2 - (-390*u + 300*v + shift e₃ e₄ e₅ e₆)^2
      = 390 * linking u v e₃ e₄ e₅ e₆ - 364 := by
  unfold shift linking
  linear_combination (-130) * h3 + 39 * h4 - 195 * h5 - 78 * h6

end OMA.S_arxiv_2205_08197

open OMA.S_arxiv_2205_08197 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  dsimp only
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hc, hl, hX, hY⟩, _⟩
    dsimp only at hc hl hX hY
    have hv : (X + 5*e₅ + 2*e₆) / 10 = v := by
      rw [hX]
      have : 10*v - 5*e₅ - 2*e₆ + 5*e₅ + 2*e₆ = 10*v := by ring
      rw [this]; omega
    have hn : 300*v + shift e₃ e₄ e₅ e₆ - Y = 390 * u := by rw [hY]; ring
    rw [hv, hn]
    have k := key u v e₃ e₄ e₅ e₆ h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hX, hY, k, hl]; ring
    · rw [hX]; exact ⟨v, by ring⟩
    · exact ⟨u, rfl⟩
    · rw [Int.mul_ediv_cancel_left _ (by norm_num)]; exact hc
  · rintro ⟨hP, ⟨a, ha⟩, ⟨b, hb⟩, hc⟩
    have hv : (X + 5*e₅ + 2*e₆) / 10 = a := by rw [ha]; omega
    rw [hv] at hb hc
    rw [hb, Int.mul_ediv_cancel_left _ (by norm_num)] at hc
    refine ⟨⟨b, a⟩, ⟨hc, ?_, ?_, ?_⟩, ?_⟩
    · have hX : X = 10*a - 5*e₅ - 2*e₆ := by linarith
      have hY : Y = -390*b + 300*a + shift e₃ e₄ e₅ e₆ := by linarith
      have k := key b a e₃ e₄ e₅ e₆ h3 h4 h5 h6
      rw [← hX, ← hY, hP] at k
      dsimp only
      linarith
    · dsimp only; linarith
    · dsimp only; linarith
    · rintro ⟨u', v'⟩ ⟨_, _, hX', hY'⟩
      dsimp only at hX' hY'
      have e1 : v' = a := by linarith
      subst e1
      have e2 : u' = b := by linarith
      subst e2
      rfl
