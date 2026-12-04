import OMAReductions.R_oeis_a358691_R1

-- Step oeis-a358691.R1.H1: hypothesis H1 of reduction oeis-a358691.R1
-- Row 0 starts 2, 5, 11, 17, 23; the rows below start 3, 6, 6, 6 / 3, 0, 0 / 3, 0 / 3.

namespace OMAHelp_a358691

lemma nthp (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p := by
  rw [← hc]; exact Nat.nth_count hp

end OMAHelp_a358691

open OMA.S_oeis_a358691 OMAHelp_a358691 in
theorem OMA.solution : OMA.R_oeis_a358691_R1.H1 := by
  have e0 : s 0 = 2 := by
    simp only [s]; rw [nthp 0 2 (by norm_num) (by decide +kernel)]; norm_num
  have e1 : s 1 = 5 := by
    simp only [s]; rw [nthp 2 5 (by norm_num) (by decide +kernel)]; norm_num
  have e2 : s 2 = 11 := by
    simp only [s]; rw [nthp 4 11 (by norm_num) (by decide +kernel)]; norm_num
  have e3 : s 3 = 17 := by
    simp only [s]; rw [nthp 6 17 (by norm_num) (by decide +kernel)]; norm_num
  have e4 : s 4 = 23 := by
    simp only [s]; rw [nthp 8 23 (by norm_num) (by decide +kernel)]; norm_num
  intro n h1 h2
  interval_cases n <;> simp [g, e0, e1, e2, e3, e4]
