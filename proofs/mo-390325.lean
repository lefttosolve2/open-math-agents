import OMAStatements.S_mo_390325

open OMA.S_mo_390325

namespace OMA.P_mo_390325
open Polynomial

lemma prod_eq (l m : Line) : onJet l * onJet m =
    C (l.a * m.a) + C (l.a * m.b + l.b * m.a) * X + C (l.a * m.c + l.b * m.b + l.c * m.a) * X ^ 2
      + C (l.b * m.c + l.c * m.b) * X ^ 3 + C (l.c * m.c) * X ^ 4 := by
  simp only [onJet, C_add, C_mul]
  ring

lemma part3 : ¬ ∃ l m : Line, (X^3 : ℚ[X]) ∣ onJet l * onJet m ∧ atP l * atP m ≠ 0 := by
  rintro ⟨l, m, hd, hp⟩
  rw [X_pow_dvd_iff, prod_eq] at hd
  have h0 := hd 0 (by norm_num)
  have h1 := hd 1 (by norm_num)
  have h2 := hd 2 (by norm_num)
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h0 h1 h2
  norm_num at h0 h1 h2
  unfold atP at hp
  have hl : l.a + l.b ≠ 0 := left_ne_zero_of_mul hp
  have hm : m.a + m.b ≠ 0 := right_ne_zero_of_mul hp
  rcases h0 with h | h
  · have hb : l.b ≠ 0 := by intro hb; apply hl; rw [h, hb]; ring
    have ha' : m.a = 0 := by
      rw [h] at h1
      have : l.b * m.a = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hb
      · exact h'
    have hb' : m.b ≠ 0 := by intro hb'; apply hm; rw [ha', hb']; ring
    rw [h, ha'] at h2
    have : l.b * m.b = 0 := by linarith
    exact mul_ne_zero hb hb' this
  · have hb' : m.b ≠ 0 := by intro hb'; apply hm; rw [h, hb']; ring
    have ha : l.a = 0 := by
      rw [h] at h1
      have : l.a * m.b = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' hb'
    have hb : l.b ≠ 0 := by intro hb; apply hl; rw [ha, hb]; ring
    rw [h, ha] at h2
    have : l.b * m.b = 0 := by linarith
    exact mul_ne_zero hb hb' this

end OMA.P_mo_390325

theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, OMA.P_mo_390325.part3⟩
  rintro ⟨a, b, c⟩ h
  simp only [jetLen, atP]
  split_ifs with h1 h2 h3 h4 <;> first | omega | (rcases h with h | h | h <;> simp_all)
