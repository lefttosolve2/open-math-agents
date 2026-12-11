import OMAReductions.R_oeis_a228430_R1

theorem OMA.H (p n x : ℕ) (a : 0 < x) (b : x < n) (h : (x ^ p + (n - x) * (n - x + 1) / 2).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ p + y * (y + 1) / 2).Prime :=
  ⟨x, n - x, a, by omega, by omega, h⟩

set_option maxHeartbeats 99999999 in
theorem OMA.solution : OMA.R_oeis_a228430_R1.H1 := by
  refine ⟨fun n h1 h2 => ⟨fun ⟨x, y, hx, hy, hs, hp⟩ => ?_, fun h => ?_⟩, fun n h1 h2 h => ?_⟩
  · refine ⟨by omega, fun h6 => ?_⟩
    obtain rfl : y = 6 - x := by omega
    have : x < 6 := by omega
    interval_cases x <;> norm_num at hp
  all_goals interval_cases n <;> first | (simp at h; done) | (apply OMA.H _ _ 1 <;> norm_num; done) | (apply OMA.H _ _ 2 <;> norm_num; done) | (apply OMA.H _ _ 3 <;> norm_num; done) | (apply OMA.H _ _ 4 <;> norm_num; done) | (apply OMA.H _ _ 5 <;> norm_num; done) | (apply OMA.H _ _ 6 <;> norm_num; done) | (apply OMA.H _ _ 7 <;> norm_num; done) | (apply OMA.H _ _ 8 <;> norm_num; done) | (apply OMA.H _ _ 9 <;> norm_num; done) | (apply OMA.H _ _ 10 <;> norm_num; done) | (apply OMA.H _ _ 11 <;> norm_num; done) | (apply OMA.H _ _ 12 <;> norm_num; done) | (apply OMA.H _ _ 13 <;> norm_num; done) | (apply OMA.H _ _ 14 <;> norm_num; done) | (apply OMA.H _ _ 15 <;> norm_num; done) | (apply OMA.H _ _ 16 <;> norm_num; done) | (apply OMA.H _ _ 17 <;> norm_num; done) | (apply OMA.H _ _ 19 <;> norm_num; done) | (apply OMA.H _ _ 20 <;> norm_num; done) | (apply OMA.H _ _ 22 <;> norm_num; done) | (apply OMA.H _ _ 23 <;> norm_num; done) | (apply OMA.H _ _ 25 <;> norm_num; done) | (apply OMA.H _ _ 26 <;> norm_num; done) | (apply OMA.H _ _ 28 <;> norm_num; done) | (apply OMA.H _ _ 29 <;> norm_num; done) | (apply OMA.H _ _ 31 <;> norm_num; done) | (apply OMA.H _ _ 35 <;> norm_num; done) | (apply OMA.H _ _ 37 <;> norm_num; done) | (apply OMA.H _ _ 38 <;> norm_num; done) | (apply OMA.H _ _ 40 <;> norm_num; done) | (apply OMA.H _ _ 46 <;> norm_num; done) | (apply OMA.H _ _ 47 <;> norm_num; done) | (apply OMA.H _ _ 49 <;> norm_num; done) | (apply OMA.H _ _ 52 <;> norm_num; done) | (apply OMA.H _ _ 55 <;> norm_num; done) | (apply OMA.H _ _ 74 <;> norm_num; done) | (apply OMA.H _ _ 80 <;> norm_num; done) | (apply OMA.H _ _ 100 <;> norm_num; done) 
