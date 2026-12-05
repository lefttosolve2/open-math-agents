import OMAStatements.S_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  constructor
  · intro p q r hp hpq hqr h
    have recBound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : (1:ℚ)/b ≤ 1/a :=
      one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
    have box (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
        (hp' : a≤p) (hq' : b≤q) (hr' : c≤r) (he : (1:ℚ)/a+1/b+1/c ≤ 41/42) :
        (1:ℚ)/42 ≤ 1 - (1/p+1/q+1/r) := by
      linarith [recBound a p ha hp',recBound b q hb hq',recBound c r hc hr']
    by_cases h4 : 4 ≤ p
    · exact box 4 4 4 (by decide) (by decide) (by decide) h4 (by omega) (by omega) (by norm_num)
    by_cases h5 : 5 ≤ q
    · exact box 2 5 5 (by decide) (by decide) (by decide) hp h5 (by omega) (by norm_num)
    by_cases h2q : q = 2
    · have hp2 : p = 2 := by omega
      subst p; subst q
      norm_num at h
      linarith [show (0:ℚ) ≤ 1/r by positivity]
    by_cases hp3 : 3 ≤ p
    · by_cases hr4 : 4 ≤ r
      · exact box 3 3 4 (by decide) (by decide) (by decide) hp3 (by omega) hr4 (by norm_num)
      · have ep : p=3 := by omega
        have eq : q=3 := by omega
        have er : r=3 := by omega
        norm_num [ep,eq,er] at h
    have ep : p=2 := by omega
    by_cases hq4 : 4 ≤ q
    · by_cases hr5 : 5 ≤ r
      · exact box 2 4 5 (by decide) (by decide) (by decide) hp hq4 hr5 (by norm_num)
      · have eq : q=4 := by omega
        have er : r=4 := by omega
        norm_num [ep,eq,er] at h
    have eq : q=3 := by omega
    by_cases hr7 : 7 ≤ r
    · exact box 2 3 7 (by decide) (by decide) (by decide) hp (by omega) hr7 (by norm_num)
    have hrec := recBound r 6 (by omega) (by omega)
    rw [ep,eq] at h
    norm_num at hrec h
    linarith
  · norm_num
