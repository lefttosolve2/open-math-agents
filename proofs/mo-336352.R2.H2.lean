import OMAReductions.R_mo_336352_R2

theorem OMA.solution : OMA.R_mo_336352_R2.H2 := by
  intro n b d hb hd h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨a, ha⟩ := h2
  have hb1 : 1 ≤ 4 * b := by omega
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha; omega
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc; omega
    · exact h
  refine ⟨a, c, by exact_mod_cast ha0, by exact_mod_cast hc0, ?_⟩
  have hc' : ((n:ℤ)^2 + b) = (d:ℤ) * c := by exact_mod_cast hc
  have ha' : ((d:ℤ) + b) = ((4 * b - 1 : ℕ) : ℤ) * a := by exact_mod_cast ha
  rw [Nat.cast_sub hb1] at ha'
  push_cast at ha'
  have : (d:ℤ) = 4*a*b - a - b := by linarith
  rw [this] at hc'
  linarith
