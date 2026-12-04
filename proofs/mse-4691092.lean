import OMAStatements.S_mse_4691092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4691092.main := by
  intro p hp
  constructor
  · rintro ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
    have hp2 := hp.two_le
    have hp3 : 3 ≤ p := by
      by_contra hc
      have hp2' : p = 2 := by omega
      subst hp2'
      generalize a ^ 2 = A at h1
      omega
    have hb : b < p := by nlinarith
    have hab : a < b := by nlinarith
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hd0 : 0 < d := by omega
    have key : p * p = p + 2 * d * (2 * a + d) := by nlinarith [h1, h2]
    have hdv : p ∣ (2 * d) * (2 * a + d) := by
      have : p ∣ p + 2 * d * (2 * a + d) := ⟨p, key.symm⟩
      exact (Nat.dvd_add_right (dvd_refl p)).mp this
    rcases (Nat.Prime.dvd_mul hp).mp hdv with h3 | h3
    · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
      · have := Nat.le_of_dvd (by norm_num) h4
        omega
      · have := Nat.le_of_dvd hd0 h4
        omega
    · obtain ⟨c, hc⟩ := h3
      have hc1 : c < 2 := by
        by_contra hh
        push_neg at hh
        nlinarith
      have hceq : c = 1 := by
        rcases (show c = 0 ∨ c = 1 by omega) with h5 | h5
        · subst h5
          omega
        · exact h5
      subst hceq
      have e : p * p = p * (1 + 2 * d) := by
        rw [key, hc]
        ring
      have hpd : p = 1 + 2 * d := Nat.eq_of_mul_eq_mul_left (by omega) e
      have ha2 : a ^ 2 = 2 * a + 3 := by nlinarith
      have ha3 : a ≤ 3 := by nlinarith
      have ha3' : 3 ≤ a := by nlinarith
      omega
  · rintro rfl
    exact ⟨⟨3, by norm_num⟩, ⟨8, by norm_num⟩⟩
