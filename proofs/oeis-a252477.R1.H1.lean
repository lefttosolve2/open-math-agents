import OMAReductions.R_oeis_a252477_R1
import Mathlib

-- READY step oeis-a252477.R1.H1 | PR 126369 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a252477
open OMA.S_oeis_a252477

theorem prv (k p : ℕ) (hp : p.Prime) (h : Nat.count Nat.Prime p + 1 = k) : pr k = p := by
  subst h
  unfold pr
  simp only [Nat.add_sub_cancel]
  exact Nat.nth_count hp

theorem key (p q : ℕ) (r : ℚ) (hr : 0 ≤ r) (h1 : (r:ℝ)^2 ≤ p) (h2 : (q:ℝ) < ((r:ℝ)+1)^2) :
    Real.sqrt q - Real.sqrt p < 1 := by
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have a : (r:ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le h1
  have b : Real.sqrt q < (r:ℝ) + 1 := by
    rw [Real.sqrt_lt' (by linarith)]; exact h2
  linarith

theorem key' (n p q : ℕ) (r : ℚ) (hp : pr n = p) (hq : pr (n+1) = q) (hr : 0 ≤ r)
    (h1 : (r:ℝ)^2 ≤ p) (h2 : (q:ℝ) < ((r:ℝ)+1)^2) :
    Real.sqrt (pr (n+1)) - Real.sqrt (pr n) < 1 := by
  rw [hp, hq]; exact key p q r hr h1 h2

theorem e1 : pr 1 = 2 := prv 1 2 (by norm_num) (by decide +kernel)
theorem e2 : pr 2 = 3 := prv 2 3 (by norm_num) (by decide +kernel)
theorem e3 : pr 3 = 5 := prv 3 5 (by norm_num) (by decide +kernel)
theorem e4 : pr 4 = 7 := prv 4 7 (by norm_num) (by decide +kernel)
theorem e5 : pr 5 = 11 := prv 5 11 (by norm_num) (by decide +kernel)
theorem e6 : pr 6 = 13 := prv 6 13 (by norm_num) (by decide +kernel)
theorem e7 : pr 7 = 17 := prv 7 17 (by norm_num) (by decide +kernel)
theorem e8 : pr 8 = 19 := prv 8 19 (by norm_num) (by decide +kernel)
theorem e9 : pr 9 = 23 := prv 9 23 (by norm_num) (by decide +kernel)
theorem e10 : pr 10 = 29 := prv 10 29 (by norm_num) (by decide +kernel)
theorem e11 : pr 11 = 31 := prv 11 31 (by norm_num) (by decide +kernel)
theorem e12 : pr 12 = 37 := prv 12 37 (by norm_num) (by decide +kernel)
theorem e13 : pr 13 = 41 := prv 13 41 (by norm_num) (by decide +kernel)
theorem e14 : pr 14 = 43 := prv 14 43 (by norm_num) (by decide +kernel)
theorem e15 : pr 15 = 47 := prv 15 47 (by norm_num) (by decide +kernel)
theorem e16 : pr 16 = 53 := prv 16 53 (by norm_num) (by decide +kernel)
theorem e17 : pr 17 = 59 := prv 17 59 (by norm_num) (by decide +kernel)
theorem e18 : pr 18 = 61 := prv 18 61 (by norm_num) (by decide +kernel)
theorem e19 : pr 19 = 67 := prv 19 67 (by norm_num) (by decide +kernel)
theorem e20 : pr 20 = 71 := prv 20 71 (by norm_num) (by decide +kernel)
theorem e21 : pr 21 = 73 := prv 21 73 (by norm_num) (by decide +kernel)
theorem e22 : pr 22 = 79 := prv 22 79 (by norm_num) (by decide +kernel)
theorem e23 : pr 23 = 83 := prv 23 83 (by norm_num) (by decide +kernel)
theorem e24 : pr 24 = 89 := prv 24 89 (by norm_num) (by decide +kernel)
theorem e25 : pr 25 = 97 := prv 25 97 (by norm_num) (by decide +kernel)
theorem e26 : pr 26 = 101 := prv 26 101 (by norm_num) (by decide +kernel)
theorem e27 : pr 27 = 103 := prv 27 103 (by norm_num) (by decide +kernel)
theorem e28 : pr 28 = 107 := prv 28 107 (by norm_num) (by decide +kernel)
theorem e29 : pr 29 = 109 := prv 29 109 (by norm_num) (by decide +kernel)
theorem e30 : pr 30 = 113 := prv 30 113 (by norm_num) (by decide +kernel)
theorem e31 : pr 31 = 127 := prv 31 127 (by norm_num) (by decide +kernel)
theorem e32 : pr 32 = 131 := prv 32 131 (by norm_num) (by decide +kernel)
theorem e33 : pr 33 = 137 := prv 33 137 (by norm_num) (by decide +kernel)
theorem e34 : pr 34 = 139 := prv 34 139 (by norm_num) (by decide +kernel)
theorem e35 : pr 35 = 149 := prv 35 149 (by norm_num) (by decide +kernel)
theorem e36 : pr 36 = 151 := prv 36 151 (by norm_num) (by decide +kernel)
theorem e37 : pr 37 = 157 := prv 37 157 (by norm_num) (by decide +kernel)
theorem e38 : pr 38 = 163 := prv 38 163 (by norm_num) (by decide +kernel)
theorem e39 : pr 39 = 167 := prv 39 167 (by norm_num) (by decide +kernel)
theorem e40 : pr 40 = 173 := prv 40 173 (by norm_num) (by decide +kernel)
theorem e41 : pr 41 = 179 := prv 41 179 (by norm_num) (by decide +kernel)
theorem e42 : pr 42 = 181 := prv 42 181 (by norm_num) (by decide +kernel)
theorem e43 : pr 43 = 191 := prv 43 191 (by norm_num) (by decide +kernel)
theorem e44 : pr 44 = 193 := prv 44 193 (by norm_num) (by decide +kernel)
theorem e45 : pr 45 = 197 := prv 45 197 (by norm_num) (by decide +kernel)
theorem e46 : pr 46 = 199 := prv 46 199 (by norm_num) (by decide +kernel)
theorem e47 : pr 47 = 211 := prv 47 211 (by norm_num) (by decide +kernel)
theorem e48 : pr 48 = 223 := prv 48 223 (by norm_num) (by decide +kernel)
theorem e49 : pr 49 = 227 := prv 49 227 (by norm_num) (by decide +kernel)
theorem e50 : pr 50 = 229 := prv 50 229 (by norm_num) (by decide +kernel)
theorem e51 : pr 51 = 233 := prv 51 233 (by norm_num) (by decide +kernel)

theorem H1 : OMA.R_oeis_a252477_R1.H1 := by
  intro n h1 h50
  interval_cases n
  · exact key' 1 2 3 (141/100) e1 e2 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 2 3 5 (173/100) e2 e3 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 3 5 7 (223/100) e3 e4 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 4 7 11 (66/25) e4 e5 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 5 11 13 (331/100) e5 e6 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 6 13 17 (18/5) e6 e7 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 7 17 19 (103/25) e7 e8 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 8 19 23 (87/20) e8 e9 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 9 23 29 (479/100) e9 e10 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 10 29 31 (269/50) e10 e11 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 11 31 37 (139/25) e11 e12 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 12 37 41 (152/25) e12 e13 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 13 41 43 (32/5) e13 e14 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 14 43 47 (131/20) e14 e15 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 15 47 53 (137/20) e15 e16 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 16 53 59 (182/25) e16 e17 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 17 59 61 (192/25) e17 e18 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 18 61 67 (781/100) e18 e19 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 19 67 71 (409/50) e19 e20 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 20 71 73 (421/50) e20 e21 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 21 73 79 (427/50) e21 e22 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 22 79 83 (222/25) e22 e23 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 23 83 89 (911/100) e23 e24 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 24 89 97 (943/100) e24 e25 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 25 97 101 (246/25) e25 e26 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 26 101 103 (251/25) e26 e27 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 27 103 107 (507/50) e27 e28 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 28 107 109 (517/50) e28 e29 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 29 109 113 (261/25) e29 e30 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 30 113 127 (1063/100) e30 e31 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 31 127 131 (563/50) e31 e32 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 32 131 137 (286/25) e32 e33 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 33 137 139 (117/10) e33 e34 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 34 139 149 (589/50) e34 e35 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 35 149 151 (61/5) e35 e36 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 36 151 157 (307/25) e36 e37 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 37 157 163 (313/25) e37 e38 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 38 163 167 (319/25) e38 e39 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 39 167 173 (323/25) e39 e40 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 40 173 179 (263/20) e40 e41 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 41 179 181 (1337/100) e41 e42 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 42 181 191 (269/20) e42 e43 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 43 191 193 (691/50) e43 e44 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 44 193 197 (1389/100) e44 e45 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 45 197 199 (1403/100) e45 e46 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 46 199 211 (141/10) e46 e47 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 47 211 223 (363/25) e47 e48 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 48 223 227 (1493/100) e48 e49 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 49 227 229 (753/50) e49 e50 (by norm_num) (by norm_num) (by norm_num)
  · exact key' 50 229 233 (1513/100) e50 e51 (by norm_num) (by norm_num) (by norm_num)

end LB5a252477

theorem OMA.solution : OMA.R_oeis_a252477_R1.H1 := LB5a252477.H1
