import OMAReductions.R_oeis_a402181_R1
import Mathlib

private lemma digits_cert (n : ℕ) (ds : List ℕ)
    (hne : ds ≠ [])
    (hbd : ∀ d ∈ ds, d < 10)
    (hlast : ds.getLast hne ≠ 0)
    (hval : Nat.ofDigits 10 ds = n) :
    Nat.digits 10 n = ds := by
  rw [← hval]
  exact Nat.digits_ofDigits 10 (by decide) ds hbd (fun _ => hlast)

private lemma not_pow2 (v a m : ℕ) (hlo : 2 ^ a < v) (hhi : v < 2 ^ (a + 1)) (heq : v = 2 ^ m) : False := by
  rw [heq] at hlo hhi
  have hm1 : a < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have hm2 : m < a + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
  omega

private lemma np2 (v a m : ℕ) (hlo : 2 ^ a < v) (hhi : v < 2 ^ (a + 1)) (heq : v = 2 ^ m) {C : Prop} : C :=
  False.elim (not_pow2 v a m hlo hhi heq)

private def D0 : List ℕ := [1]
set_option maxHeartbeats 6400000 in
private lemma g0 : Nat.digits 10 (2 ^ 0) = D0 := digits_cert (2 ^ 0) D0 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D0])
private lemma s0 : D0.sum = 1 := by simp [D0]
private lemma p0 : D0.prod = 1 := by simp [D0]
private def D1 : List ℕ := [2]
set_option maxHeartbeats 6400000 in
private lemma g1 : Nat.digits 10 (2 ^ 1) = D1 := digits_cert (2 ^ 1) D1 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D1])
private lemma s1 : D1.sum = 2 := by simp [D1]
private lemma p1 : D1.prod = 2 := by simp [D1]
private def D2 : List ℕ := [4]
set_option maxHeartbeats 6400000 in
private lemma g2 : Nat.digits 10 (2 ^ 2) = D2 := digits_cert (2 ^ 2) D2 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D2])
private lemma s2 : D2.sum = 4 := by simp [D2]
private lemma p2 : D2.prod = 4 := by simp [D2]
private def D3 : List ℕ := [8]
set_option maxHeartbeats 6400000 in
private lemma g3 : Nat.digits 10 (2 ^ 3) = D3 := digits_cert (2 ^ 3) D3 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D3])
private lemma s3 : D3.sum = 8 := by simp [D3]
private lemma p3 : D3.prod = 8 := by simp [D3]
private def D4 : List ℕ := [6, 1]
set_option maxHeartbeats 6400000 in
private lemma g4 : Nat.digits 10 (2 ^ 4) = D4 := digits_cert (2 ^ 4) D4 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D4])
private lemma s4 : D4.sum = 7 := by simp [D4]
private lemma p4 : D4.prod = 6 := by simp [D4]
private def D5 : List ℕ := [2, 3]
set_option maxHeartbeats 6400000 in
private lemma g5 : Nat.digits 10 (2 ^ 5) = D5 := digits_cert (2 ^ 5) D5 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D5])
private lemma s5 : D5.sum = 5 := by simp [D5]
private lemma p5 : D5.prod = 6 := by simp [D5]
private def D6 : List ℕ := [4, 6]
set_option maxHeartbeats 6400000 in
private lemma g6 : Nat.digits 10 (2 ^ 6) = D6 := digits_cert (2 ^ 6) D6 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D6])
private lemma s6 : D6.sum = 10 := by simp [D6]
private lemma p6 : D6.prod = 24 := by simp [D6]
private def D7 : List ℕ := [8, 2, 1]
set_option maxHeartbeats 6400000 in
private lemma g7 : Nat.digits 10 (2 ^ 7) = D7 := digits_cert (2 ^ 7) D7 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D7])
private lemma s7 : D7.sum = 11 := by simp [D7]
private lemma p7 : D7.prod = 16 := by simp [D7]
private def D8 : List ℕ := [6, 5, 2]
set_option maxHeartbeats 6400000 in
private lemma g8 : Nat.digits 10 (2 ^ 8) = D8 := digits_cert (2 ^ 8) D8 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D8])
private lemma s8 : D8.sum = 13 := by simp [D8]
private lemma p8 : D8.prod = 60 := by simp [D8]
private def D9 : List ℕ := [2, 1, 5]
set_option maxHeartbeats 6400000 in
private lemma g9 : Nat.digits 10 (2 ^ 9) = D9 := digits_cert (2 ^ 9) D9 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D9])
private lemma s9 : D9.sum = 8 := by simp [D9]
private lemma p9 : D9.prod = 10 := by simp [D9]
private def D10 : List ℕ := [4, 2, 0, 1]
set_option maxHeartbeats 6400000 in
private lemma g10 : Nat.digits 10 (2 ^ 10) = D10 := digits_cert (2 ^ 10) D10 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D10])
private lemma s10 : D10.sum = 7 := by simp [D10]
private lemma p10 : D10.prod = 0 := by simp [D10]
private def D11 : List ℕ := [8, 4, 0, 2]
set_option maxHeartbeats 6400000 in
private lemma g11 : Nat.digits 10 (2 ^ 11) = D11 := digits_cert (2 ^ 11) D11 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D11])
private lemma s11 : D11.sum = 14 := by simp [D11]
private lemma p11 : D11.prod = 0 := by simp [D11]
private def D12 : List ℕ := [6, 9, 0, 4]
set_option maxHeartbeats 6400000 in
private lemma g12 : Nat.digits 10 (2 ^ 12) = D12 := digits_cert (2 ^ 12) D12 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D12])
private lemma s12 : D12.sum = 19 := by simp [D12]
private lemma p12 : D12.prod = 0 := by simp [D12]
private def D13 : List ℕ := [2, 9, 1, 8]
set_option maxHeartbeats 6400000 in
private lemma g13 : Nat.digits 10 (2 ^ 13) = D13 := digits_cert (2 ^ 13) D13 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D13])
private lemma s13 : D13.sum = 20 := by simp [D13]
private lemma p13 : D13.prod = 144 := by simp [D13]
private def D14 : List ℕ := [4, 8, 3, 6, 1]
set_option maxHeartbeats 6400000 in
private lemma g14 : Nat.digits 10 (2 ^ 14) = D14 := digits_cert (2 ^ 14) D14 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D14])
private lemma s14 : D14.sum = 22 := by simp [D14]
private lemma p14 : D14.prod = 576 := by simp [D14]
private def D15 : List ℕ := [8, 6, 7, 2, 3]
set_option maxHeartbeats 6400000 in
private lemma g15 : Nat.digits 10 (2 ^ 15) = D15 := digits_cert (2 ^ 15) D15 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D15])
private lemma s15 : D15.sum = 26 := by simp [D15]
private lemma p15 : D15.prod = 2016 := by simp [D15]
private def D16 : List ℕ := [6, 3, 5, 5, 6]
set_option maxHeartbeats 6400000 in
private lemma g16 : Nat.digits 10 (2 ^ 16) = D16 := digits_cert (2 ^ 16) D16 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D16])
private lemma s16 : D16.sum = 25 := by simp [D16]
private lemma p16 : D16.prod = 2700 := by simp [D16]
private def D17 : List ℕ := [2, 7, 0, 1, 3, 1]
set_option maxHeartbeats 6400000 in
private lemma g17 : Nat.digits 10 (2 ^ 17) = D17 := digits_cert (2 ^ 17) D17 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D17])
private lemma s17 : D17.sum = 14 := by simp [D17]
private lemma p17 : D17.prod = 0 := by simp [D17]
private def D18 : List ℕ := [4, 4, 1, 2, 6, 2]
set_option maxHeartbeats 6400000 in
private lemma g18 : Nat.digits 10 (2 ^ 18) = D18 := digits_cert (2 ^ 18) D18 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D18])
private lemma s18 : D18.sum = 19 := by simp [D18]
private lemma p18 : D18.prod = 384 := by simp [D18]
private def D19 : List ℕ := [8, 8, 2, 4, 2, 5]
set_option maxHeartbeats 6400000 in
private lemma g19 : Nat.digits 10 (2 ^ 19) = D19 := digits_cert (2 ^ 19) D19 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D19])
private lemma s19 : D19.sum = 29 := by simp [D19]
private lemma p19 : D19.prod = 5120 := by simp [D19]
private def D20 : List ℕ := [6, 7, 5, 8, 4, 0, 1]
set_option maxHeartbeats 6400000 in
private lemma g20 : Nat.digits 10 (2 ^ 20) = D20 := digits_cert (2 ^ 20) D20 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D20])
private lemma s20 : D20.sum = 31 := by simp [D20]
private lemma p20 : D20.prod = 0 := by simp [D20]
private def D21 : List ℕ := [2, 5, 1, 7, 9, 0, 2]
set_option maxHeartbeats 6400000 in
private lemma g21 : Nat.digits 10 (2 ^ 21) = D21 := digits_cert (2 ^ 21) D21 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D21])
private lemma s21 : D21.sum = 26 := by simp [D21]
private lemma p21 : D21.prod = 0 := by simp [D21]
private def D22 : List ℕ := [4, 0, 3, 4, 9, 1, 4]
set_option maxHeartbeats 6400000 in
private lemma g22 : Nat.digits 10 (2 ^ 22) = D22 := digits_cert (2 ^ 22) D22 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D22])
private lemma s22 : D22.sum = 25 := by simp [D22]
private lemma p22 : D22.prod = 0 := by simp [D22]
private def D23 : List ℕ := [8, 0, 6, 8, 8, 3, 8]
set_option maxHeartbeats 6400000 in
private lemma g23 : Nat.digits 10 (2 ^ 23) = D23 := digits_cert (2 ^ 23) D23 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D23])
private lemma s23 : D23.sum = 41 := by simp [D23]
private lemma p23 : D23.prod = 0 := by simp [D23]
private def D24 : List ℕ := [6, 1, 2, 7, 7, 7, 6, 1]
set_option maxHeartbeats 6400000 in
private lemma g24 : Nat.digits 10 (2 ^ 24) = D24 := digits_cert (2 ^ 24) D24 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D24])
private lemma s24 : D24.sum = 37 := by simp [D24]
private lemma p24 : D24.prod = 24696 := by simp [D24]
private def D25 : List ℕ := [2, 3, 4, 4, 5, 5, 3, 3]
set_option maxHeartbeats 6400000 in
private lemma g25 : Nat.digits 10 (2 ^ 25) = D25 := digits_cert (2 ^ 25) D25 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D25])
private lemma s25 : D25.sum = 29 := by simp [D25]
private lemma p25 : D25.prod = 21600 := by simp [D25]
private def D26 : List ℕ := [4, 6, 8, 8, 0, 1, 7, 6]
set_option maxHeartbeats 6400000 in
private lemma g26 : Nat.digits 10 (2 ^ 26) = D26 := digits_cert (2 ^ 26) D26 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D26])
private lemma s26 : D26.sum = 40 := by simp [D26]
private lemma p26 : D26.prod = 0 := by simp [D26]
private def D27 : List ℕ := [8, 2, 7, 7, 1, 2, 4, 3, 1]
set_option maxHeartbeats 6400000 in
private lemma g27 : Nat.digits 10 (2 ^ 27) = D27 := digits_cert (2 ^ 27) D27 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D27])
private lemma s27 : D27.sum = 35 := by simp [D27]
private lemma p27 : D27.prod = 18816 := by simp [D27]
private def D28 : List ℕ := [6, 5, 4, 5, 3, 4, 8, 6, 2]
set_option maxHeartbeats 6400000 in
private lemma g28 : Nat.digits 10 (2 ^ 28) = D28 := digits_cert (2 ^ 28) D28 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D28])
private lemma s28 : D28.sum = 43 := by simp [D28]
private lemma p28 : D28.prod = 691200 := by simp [D28]
private def D29 : List ℕ := [2, 1, 9, 0, 7, 8, 6, 3, 5]
set_option maxHeartbeats 6400000 in
private lemma g29 : Nat.digits 10 (2 ^ 29) = D29 := digits_cert (2 ^ 29) D29 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D29])
private lemma s29 : D29.sum = 41 := by simp [D29]
private lemma p29 : D29.prod = 0 := by simp [D29]
private def D30 : List ℕ := [4, 2, 8, 1, 4, 7, 3, 7, 0, 1]
set_option maxHeartbeats 6400000 in
private lemma g30 : Nat.digits 10 (2 ^ 30) = D30 := digits_cert (2 ^ 30) D30 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D30])
private lemma s30 : D30.sum = 37 := by simp [D30]
private lemma p30 : D30.prod = 0 := by simp [D30]
private def D31 : List ℕ := [8, 4, 6, 3, 8, 4, 7, 4, 1, 2]
set_option maxHeartbeats 6400000 in
private lemma g31 : Nat.digits 10 (2 ^ 31) = D31 := digits_cert (2 ^ 31) D31 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D31])
private lemma s31 : D31.sum = 47 := by simp [D31]
private lemma p31 : D31.prod = 1032192 := by simp [D31]
private def D32 : List ℕ := [6, 9, 2, 7, 6, 9, 4, 9, 2, 4]
set_option maxHeartbeats 6400000 in
private lemma g32 : Nat.digits 10 (2 ^ 32) = D32 := digits_cert (2 ^ 32) D32 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D32])
private lemma s32 : D32.sum = 58 := by simp [D32]
private lemma p32 : D32.prod = 11757312 := by simp [D32]
private def D33 : List ℕ := [2, 9, 5, 4, 3, 9, 9, 8, 5, 8]
set_option maxHeartbeats 6400000 in
private lemma g33 : Nat.digits 10 (2 ^ 33) = D33 := digits_cert (2 ^ 33) D33 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D33])
private lemma s33 : D33.sum = 62 := by simp [D33]
private lemma p33 : D33.prod = 27993600 := by simp [D33]
private def D34 : List ℕ := [4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1]
set_option maxHeartbeats 6400000 in
private lemma g34 : Nat.digits 10 (2 ^ 34) = D34 := digits_cert (2 ^ 34) D34 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D34])
private lemma s34 : D34.sum = 61 := by simp [D34]
private lemma p34 : D34.prod = 6096384 := by simp [D34]
private def D35 : List ℕ := [8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3]
set_option maxHeartbeats 6400000 in
private lemma g35 : Nat.digits 10 (2 ^ 35) = D35 := digits_cert (2 ^ 35) D35 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D35])
private lemma s35 : D35.sum = 59 := by simp [D35]
private lemma p35 : D35.prod = 39191040 := by simp [D35]
private def D36 : List ℕ := [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6]
set_option maxHeartbeats 6400000 in
private lemma g36 : Nat.digits 10 (2 ^ 36) = D36 := digits_cert (2 ^ 36) D36 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D36])
private lemma s36 : D36.sum = 64 := by simp [D36]
private lemma p36 : D36.prod = 64012032 := by simp [D36]
private def D37 : List ℕ := [2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1]
set_option maxHeartbeats 6400000 in
private lemma g37 : Nat.digits 10 (2 ^ 37) = D37 := digits_cert (2 ^ 37) D37 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D37])
private lemma s37 : D37.sum = 56 := by simp [D37]
private lemma p37 : D37.prod = 15240960 := by simp [D37]
private def D38 : List ℕ := [4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2]
set_option maxHeartbeats 6400000 in
private lemma g38 : Nat.digits 10 (2 ^ 38) = D38 := digits_cert (2 ^ 38) D38 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D38])
private lemma s38 : D38.sum = 67 := by simp [D38]
private lemma p38 : D38.prod = 0 := by simp [D38]
private def D39 : List ℕ := [8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5]
set_option maxHeartbeats 6400000 in
private lemma g39 : Nat.digits 10 (2 ^ 39) = D39 := digits_cert (2 ^ 39) D39 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D39])
private lemma s39 : D39.sum = 71 := by simp [D39]
private lemma p39 : D39.prod = 387072000 := by simp [D39]
private def D40 : List ℕ := [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1]
set_option maxHeartbeats 6400000 in
private lemma g40 : Nat.digits 10 (2 ^ 40) = D40 := digits_cert (2 ^ 40) D40 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D40])
private lemma s40 : D40.sum = 61 := by simp [D40]
private lemma p40 : D40.prod = 0 := by simp [D40]
private def D41 : List ℕ := [2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2]
set_option maxHeartbeats 6400000 in
private lemma g41 : Nat.digits 10 (2 ^ 41) = D41 := digits_cert (2 ^ 41) D41 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D41])
private lemma s41 : D41.sum = 50 := by simp [D41]
private lemma p41 : D41.prod = 0 := by simp [D41]
private def D42 : List ℕ := [4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4]
set_option maxHeartbeats 6400000 in
private lemma g42 : Nat.digits 10 (2 ^ 42) = D42 := digits_cert (2 ^ 42) D42 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D42])
private lemma s42 : D42.sum = 46 := by simp [D42]
private lemma p42 : D42.prod = 0 := by simp [D42]
private def D43 : List ℕ := [8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8]
set_option maxHeartbeats 6400000 in
private lemma g43 : Nat.digits 10 (2 ^ 43) = D43 := digits_cert (2 ^ 43) D43 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D43])
private lemma s43 : D43.sum = 56 := by simp [D43]
private lemma p43 : D43.prod = 0 := by simp [D43]
private def D44 : List ℕ := [6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1]
set_option maxHeartbeats 6400000 in
private lemma g44 : Nat.digits 10 (2 ^ 44) = D44 := digits_cert (2 ^ 44) D44 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D44])
private lemma s44 : D44.sum = 58 := by simp [D44]
private lemma p44 : D44.prod = 0 := by simp [D44]
private def D45 : List ℕ := [2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3]
set_option maxHeartbeats 6400000 in
private lemma g45 : Nat.digits 10 (2 ^ 45) = D45 := digits_cert (2 ^ 45) D45 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D45])
private lemma s45 : D45.sum = 62 := by simp [D45]
private lemma p45 : D45.prod = 0 := by simp [D45]
private def D46 : List ℕ := [4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7]
set_option maxHeartbeats 6400000 in
private lemma g46 : Nat.digits 10 (2 ^ 46) = D46 := digits_cert (2 ^ 46) D46 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D46])
private lemma s46 : D46.sum = 70 := by simp [D46]
private lemma p46 : D46.prod = 0 := by simp [D46]
private def D47 : List ℕ := [8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1]
set_option maxHeartbeats 6400000 in
private lemma g47 : Nat.digits 10 (2 ^ 47) = D47 := digits_cert (2 ^ 47) D47 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D47])
private lemma s47 : D47.sum = 68 := by simp [D47]
private lemma p47 : D47.prod = 0 := by simp [D47]
private def D48 : List ℕ := [6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2]
set_option maxHeartbeats 6400000 in
private lemma g48 : Nat.digits 10 (2 ^ 48) = D48 := digits_cert (2 ^ 48) D48 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D48])
private lemma s48 : D48.sum = 73 := by simp [D48]
private lemma p48 : D48.prod = 0 := by simp [D48]
private def D49 : List ℕ := [2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5]
set_option maxHeartbeats 6400000 in
private lemma g49 : Nat.digits 10 (2 ^ 49) = D49 := digits_cert (2 ^ 49) D49 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D49])
private lemma s49 : D49.sum = 65 := by simp [D49]
private lemma p49 : D49.prod = 125971200 := by simp [D49]
private def D50 : List ℕ := [4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1]
set_option maxHeartbeats 6400000 in
private lemma g50 : Nat.digits 10 (2 ^ 50) = D50 := digits_cert (2 ^ 50) D50 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D50])
private lemma s50 : D50.sum = 76 := by simp [D50]
private lemma p50 : D50.prod = 0 := by simp [D50]
private def D51 : List ℕ := [8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2]
set_option maxHeartbeats 6400000 in
private lemma g51 : Nat.digits 10 (2 ^ 51) = D51 := digits_cert (2 ^ 51) D51 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D51])
private lemma s51 : D51.sum = 80 := by simp [D51]
private lemma p51 : D51.prod = 4180377600 := by simp [D51]
private def D52 : List ℕ := [6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4]
set_option maxHeartbeats 6400000 in
private lemma g52 : Nat.digits 10 (2 ^ 52) = D52 := digits_cert (2 ^ 52) D52 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D52])
private lemma s52 : D52.sum = 79 := by simp [D52]
private lemma p52 : D52.prod = 0 := by simp [D52]
private def D53 : List ℕ := [2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9]
set_option maxHeartbeats 6400000 in
private lemma g53 : Nat.digits 10 (2 ^ 53) = D53 := digits_cert (2 ^ 53) D53 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D53])
private lemma s53 : D53.sum = 77 := by simp [D53]
private lemma p53 : D53.prod = 0 := by simp [D53]
private def D54 : List ℕ := [4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1]
set_option maxHeartbeats 6400000 in
private lemma g54 : Nat.digits 10 (2 ^ 54) = D54 := digits_cert (2 ^ 54) D54 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D54])
private lemma s54 : D54.sum = 82 := by simp [D54]
private lemma p54 : D54.prod = 0 := by simp [D54]
private def D55 : List ℕ := [8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3]
set_option maxHeartbeats 6400000 in
private lemma g55 : Nat.digits 10 (2 ^ 55) = D55 := digits_cert (2 ^ 55) D55 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D55])
private lemma s55 : D55.sum = 92 := by simp [D55]
private lemma p55 : D55.prod = 0 := by simp [D55]
private def D56 : List ℕ := [6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7]
set_option maxHeartbeats 6400000 in
private lemma g56 : Nat.digits 10 (2 ^ 56) = D56 := digits_cert (2 ^ 56) D56 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D56])
private lemma s56 : D56.sum = 85 := by simp [D56]
private lemma p56 : D56.prod = 0 := by simp [D56]
private def D57 : List ℕ := [2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1]
set_option maxHeartbeats 6400000 in
private lemma g57 : Nat.digits 10 (2 ^ 57) = D57 := digits_cert (2 ^ 57) D57 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D57])
private lemma s57 : D57.sum = 80 := by simp [D57]
private lemma p57 : D57.prod = 0 := by simp [D57]
private def D58 : List ℕ := [4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2]
set_option maxHeartbeats 6400000 in
private lemma g58 : Nat.digits 10 (2 ^ 58) = D58 := digits_cert (2 ^ 58) D58 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D58])
private lemma s58 : D58.sum = 70 := by simp [D58]
private lemma p58 : D58.prod = 0 := by simp [D58]
private def D59 : List ℕ := [8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5]
set_option maxHeartbeats 6400000 in
private lemma g59 : Nat.digits 10 (2 ^ 59) = D59 := digits_cert (2 ^ 59) D59 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D59])
private lemma s59 : D59.sum = 77 := by simp [D59]
private lemma p59 : D59.prod = 0 := by simp [D59]
private def D60 : List ℕ := [6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1]
set_option maxHeartbeats 6400000 in
private lemma g60 : Nat.digits 10 (2 ^ 60) = D60 := digits_cert (2 ^ 60) D60 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D60])
private lemma s60 : D60.sum = 82 := by simp [D60]
private lemma p60 : D60.prod = 0 := by simp [D60]
private def D61 : List ℕ := [2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2]
set_option maxHeartbeats 6400000 in
private lemma g61 : Nat.digits 10 (2 ^ 61) = D61 := digits_cert (2 ^ 61) D61 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D61])
private lemma s61 : D61.sum = 74 := by simp [D61]
private lemma p61 : D61.prod = 0 := by simp [D61]
private def D62 : List ℕ := [4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4]
set_option maxHeartbeats 6400000 in
private lemma g62 : Nat.digits 10 (2 ^ 62) = D62 := digits_cert (2 ^ 62) D62 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D62])
private lemma s62 : D62.sum = 85 := by simp [D62]
private lemma p62 : D62.prod = 0 := by simp [D62]
private def D63 : List ℕ := [8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9]
set_option maxHeartbeats 6400000 in
private lemma g63 : Nat.digits 10 (2 ^ 63) = D63 := digits_cert (2 ^ 63) D63 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D63])
private lemma s63 : D63.sum = 89 := by simp [D63]
private lemma p63 : D63.prod = 0 := by simp [D63]
private def D64 : List ℕ := [6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1]
set_option maxHeartbeats 6400000 in
private lemma g64 : Nat.digits 10 (2 ^ 64) = D64 := digits_cert (2 ^ 64) D64 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D64])
private lemma s64 : D64.sum = 88 := by simp [D64]
private lemma p64 : D64.prod = 0 := by simp [D64]
private def D65 : List ℕ := [2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3]
set_option maxHeartbeats 6400000 in
private lemma g65 : Nat.digits 10 (2 ^ 65) = D65 := digits_cert (2 ^ 65) D65 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D65])
private lemma s65 : D65.sum = 86 := by simp [D65]
private lemma p65 : D65.prod = 0 := by simp [D65]
private def D66 : List ℕ := [4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7]
set_option maxHeartbeats 6400000 in
private lemma g66 : Nat.digits 10 (2 ^ 66) = D66 := digits_cert (2 ^ 66) D66 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D66])
private lemma s66 : D66.sum = 109 := by simp [D66]
private lemma p66 : D66.prod = 0 := by simp [D66]
private def D67 : List ℕ := [8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1]
set_option maxHeartbeats 6400000 in
private lemma g67 : Nat.digits 10 (2 ^ 67) = D67 := digits_cert (2 ^ 67) D67 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D67])
private lemma s67 : D67.sum = 110 := by simp [D67]
private lemma p67 : D67.prod = 27653197824000 := by simp [D67]
private def D68 : List ℕ := [6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2]
set_option maxHeartbeats 6400000 in
private lemma g68 : Nat.digits 10 (2 ^ 68) = D68 := digits_cert (2 ^ 68) D68 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D68])
private lemma s68 : D68.sum = 103 := by simp [D68]
private lemma p68 : D68.prod = 0 := by simp [D68]
private def D69 : List ℕ := [2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5]
set_option maxHeartbeats 6400000 in
private lemma g69 : Nat.digits 10 (2 ^ 69) = D69 := digits_cert (2 ^ 69) D69 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D69])
private lemma s69 : D69.sum = 89 := by simp [D69]
private lemma p69 : D69.prod = 0 := by simp [D69]
private def D70 : List ℕ := [4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1]
set_option maxHeartbeats 6400000 in
private lemma g70 : Nat.digits 10 (2 ^ 70) = D70 := digits_cert (2 ^ 70) D70 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D70])
private lemma s70 : D70.sum = 70 := by simp [D70]
private lemma p70 : D70.prod = 0 := by simp [D70]
private def D71 : List ℕ := [8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2]
set_option maxHeartbeats 6400000 in
private lemma g71 : Nat.digits 10 (2 ^ 71) = D71 := digits_cert (2 ^ 71) D71 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D71])
private lemma s71 : D71.sum = 86 := by simp [D71]
private lemma p71 : D71.prod = 0 := by simp [D71]
private def D72 : List ℕ := [6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4]
set_option maxHeartbeats 6400000 in
private lemma g72 : Nat.digits 10 (2 ^ 72) = D72 := digits_cert (2 ^ 72) D72 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D72])
private lemma s72 : D72.sum = 109 := by simp [D72]
private lemma p72 : D72.prod = 78015878922240 := by simp [D72]
private def D73 : List ℕ := [2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9]
set_option maxHeartbeats 6400000 in
private lemma g73 : Nat.digits 10 (2 ^ 73) = D73 := digits_cert (2 ^ 73) D73 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D73])
private lemma s73 : D73.sum = 110 := by simp [D73]
private lemma p73 : D73.prod = 0 := by simp [D73]
private def D74 : List ℕ := [4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1]
set_option maxHeartbeats 6400000 in
private lemma g74 : Nat.digits 10 (2 ^ 74) = D74 := digits_cert (2 ^ 74) D74 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D74])
private lemma s74 : D74.sum = 130 := by simp [D74]
private lemma p74 : D74.prod = 0 := by simp [D74]
private def D75 : List ℕ := [8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3]
set_option maxHeartbeats 6400000 in
private lemma g75 : Nat.digits 10 (2 ^ 75) = D75 := digits_cert (2 ^ 75) D75 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D75])
private lemma s75 : D75.sum = 125 := by simp [D75]
private lemma p75 : D75.prod = 0 := by simp [D75]
private def D76 : List ℕ := [6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7]
set_option maxHeartbeats 6400000 in
private lemma g76 : Nat.digits 10 (2 ^ 76) = D76 := digits_cert (2 ^ 76) D76 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D76])
private lemma s76 : D76.sum = 106 := by simp [D76]
private lemma p76 : D76.prod = 25924872960000 := by simp [D76]
private def D77 : List ℕ := [2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1]
set_option maxHeartbeats 6400000 in
private lemma g77 : Nat.digits 10 (2 ^ 77) = D77 := digits_cert (2 ^ 77) D77 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D77])
private lemma s77 : D77.sum = 104 := by simp [D77]
private lemma p77 : D77.prod = 4855431168000 := by simp [D77]
private def D78 : List ℕ := [4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3]
set_option maxHeartbeats 6400000 in
private lemma g78 : Nat.digits 10 (2 ^ 78) = D78 := digits_cert (2 ^ 78) D78 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D78])
private lemma s78 : D78.sum = 100 := by simp [D78]
private lemma p78 : D78.prod = 0 := by simp [D78]
private def D79 : List ℕ := [8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6]
set_option maxHeartbeats 6400000 in
private lemma g79 : Nat.digits 10 (2 ^ 79) = D79 := digits_cert (2 ^ 79) D79 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D79])
private lemma s79 : D79.sum = 110 := by simp [D79]
private lemma p79 : D79.prod = 0 := by simp [D79]
private def D80 : List ℕ := [6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1]
set_option maxHeartbeats 6400000 in
private lemma g80 : Nat.digits 10 (2 ^ 80) = D80 := digits_cert (2 ^ 80) D80 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D80])
private lemma s80 : D80.sum = 112 := by simp [D80]
private lemma p80 : D80.prod = 0 := by simp [D80]
private def D81 : List ℕ := [2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2]
set_option maxHeartbeats 6400000 in
private lemma g81 : Nat.digits 10 (2 ^ 81) = D81 := digits_cert (2 ^ 81) D81 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D81])
private lemma s81 : D81.sum = 107 := by simp [D81]
private lemma p81 : D81.prod = 27088846848000 := by simp [D81]
private def D82 : List ℕ := [4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4]
set_option maxHeartbeats 6400000 in
private lemma g82 : Nat.digits 10 (2 ^ 82) = D82 := digits_cert (2 ^ 82) D82 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D82])
private lemma s82 : D82.sum = 124 := by simp [D82]
private lemma p82 : D82.prod = 0 := by simp [D82]
private def D83 : List ℕ := [8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9]
set_option maxHeartbeats 6400000 in
private lemma g83 : Nat.digits 10 (2 ^ 83) = D83 := digits_cert (2 ^ 83) D83 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D83])
private lemma s83 : D83.sum = 122 := by simp [D83]
private lemma p83 : D83.prod = 0 := by simp [D83]
private def D84 : List ℕ := [6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1]
set_option maxHeartbeats 6400000 in
private lemma g84 : Nat.digits 10 (2 ^ 84) = D84 := digits_cert (2 ^ 84) D84 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D84])
private lemma s84 : D84.sum = 118 := by simp [D84]
private lemma p84 : D84.prod = 0 := by simp [D84]
private def D85 : List ℕ := [2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3]
set_option maxHeartbeats 6400000 in
private lemma g85 : Nat.digits 10 (2 ^ 85) = D85 := digits_cert (2 ^ 85) D85 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D85])
private lemma s85 : D85.sum = 128 := by simp [D85]
private lemma p85 : D85.prod = 0 := by simp [D85]
private def D86 : List ℕ := [4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7]
set_option maxHeartbeats 6400000 in
private lemma g86 : Nat.digits 10 (2 ^ 86) = D86 := digits_cert (2 ^ 86) D86 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits, D86])
private lemma s86 : D86.sum = 112 := by simp [D86]
private lemma p86 : D86.prod = 161310320640000 := by simp [D86]
set_option maxHeartbeats 6400000 in
theorem OMA.solution : OMA.R_oeis_a402181_R1.H1 := by
  constructor
  · intro k hk
    interval_cases k
    · simp only [g0, s0, p0]
      have hds : Nat.digits 10 1 = [1] := digits_cert 1 [1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 11 3 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 11 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g1, s1, p1]
      have hds : Nat.digits 10 2 = [2] := digits_cert 2 [2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 22 4 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 22 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g2, s2, p2]
      have hds : Nat.digits 10 4 = [4] := digits_cert 4 [4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 44 5 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 44 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g3, s3, p3]
      have hds : Nat.digits 10 8 = [8] := digits_cert 8 [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 88 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 88 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g4, s4, p4]
      have hds : Nat.digits 10 7 = [7] := digits_cert 7 [7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6 = [6] := digits_cert 6 [6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 76 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 67 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g5, s5, p5]
      have hds : Nat.digits 10 5 = [5] := digits_cert 5 [5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6 = [6] := digits_cert 6 [6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 56 5 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 65 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g6, s6, p6]
      have hds : Nat.digits 10 10 = [0, 1] := digits_cert 10 [0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 24 = [4, 2] := digits_cert 24 [4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      exact ⟨fun _ => by decide, fun _ => ⟨10, Or.inl (by norm_num)⟩⟩
    · simp only [g7, s7, p7]
      have hds : Nat.digits 10 11 = [1, 1] := digits_cert 11 [1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 16 = [6, 1] := digits_cert 16 [6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1116 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 1611 10 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g8, s8, p8]
      have hds : Nat.digits 10 13 = [3, 1] := digits_cert 13 [3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 60 = [0, 6] := digits_cert 60 [0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1360 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 6013 12 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g9, s9, p9]
      have hds : Nat.digits 10 8 = [8] := digits_cert 8 [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 10 = [0, 1] := digits_cert 10 [0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 810 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 108 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g10, s10, p10]
      have hds : Nat.digits 10 7 = [7] := digits_cert 7 [7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 70 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 7 2 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g11, s11, p11]
      have hds : Nat.digits 10 14 = [4, 1] := digits_cert 14 [4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 140 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 14 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g12, s12, p12]
      have hds : Nat.digits 10 19 = [9, 1] := digits_cert 19 [9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 190 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 19 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g13, s13, p13]
      have hds : Nat.digits 10 20 = [0, 2] := digits_cert 20 [0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 144 = [4, 4, 1] := digits_cert 144 [4, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 20144 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 14420 13 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g14, s14, p14]
      have hds : Nat.digits 10 22 = [2, 2] := digits_cert 22 [2, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 576 = [6, 7, 5] := digits_cert 576 [6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 22576 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 57622 15 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g15, s15, p15]
      have hds : Nat.digits 10 26 = [6, 2] := digits_cert 26 [6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 2016 = [6, 1, 0, 2] := digits_cert 2016 [6, 1, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 262016 17 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 201626 17 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g16, s16, p16]
      have hds : Nat.digits 10 25 = [5, 2] := digits_cert 25 [5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 2700 = [0, 0, 7, 2] := digits_cert 2700 [0, 0, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 252700 17 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 270025 18 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g17, s17, p17]
      have hds : Nat.digits 10 14 = [4, 1] := digits_cert 14 [4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 140 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 14 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g18, s18, p18]
      have hds : Nat.digits 10 19 = [9, 1] := digits_cert 19 [9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 384 = [4, 8, 3] := digits_cert 384 [4, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 19384 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 38419 15 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g19, s19, p19]
      have hds : Nat.digits 10 29 = [9, 2] := digits_cert 29 [9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 5120 = [0, 2, 1, 5] := digits_cert 5120 [0, 2, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 295120 18 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 512029 18 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g20, s20, p20]
      have hds : Nat.digits 10 31 = [1, 3] := digits_cert 31 [1, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 310 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 31 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g21, s21, p21]
      have hds : Nat.digits 10 26 = [6, 2] := digits_cert 26 [6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 260 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 26 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g22, s22, p22]
      have hds : Nat.digits 10 25 = [5, 2] := digits_cert 25 [5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 250 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 25 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g23, s23, p23]
      have hds : Nat.digits 10 41 = [1, 4] := digits_cert 41 [1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 410 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 41 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g24, s24, p24]
      have hds : Nat.digits 10 37 = [7, 3] := digits_cert 37 [7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 24696 = [6, 9, 6, 4, 2] := digits_cert 24696 [6, 9, 6, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 3724696 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 2469637 21 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g25, s25, p25]
      have hds : Nat.digits 10 29 = [9, 2] := digits_cert 29 [9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 21600 = [0, 0, 6, 1, 2] := digits_cert 21600 [0, 0, 6, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 2921600 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 2160029 21 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g26, s26, p26]
      have hds : Nat.digits 10 40 = [0, 4] := digits_cert 40 [0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 400 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 40 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g27, s27, p27]
      have hds : Nat.digits 10 35 = [5, 3] := digits_cert 35 [5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 18816 = [6, 1, 8, 8, 1] := digits_cert 18816 [6, 1, 8, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 3518816 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 1881635 20 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g28, s28, p28]
      have hds : Nat.digits 10 43 = [3, 4] := digits_cert 43 [3, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 691200 = [0, 0, 2, 1, 9, 6] := digits_cert 691200 [0, 0, 2, 1, 9, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 43691200 25 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 69120043 26 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g29, s29, p29]
      have hds : Nat.digits 10 41 = [1, 4] := digits_cert 41 [1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 410 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 41 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g30, s30, p30]
      have hds : Nat.digits 10 37 = [7, 3] := digits_cert 37 [7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 370 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 37 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g31, s31, p31]
      have hds : Nat.digits 10 47 = [7, 4] := digits_cert 47 [7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 1032192 = [2, 9, 1, 2, 3, 0, 1] := digits_cert 1032192 [2, 9, 1, 2, 3, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 471032192 28 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 103219247 26 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g32, s32, p32]
      have hds : Nat.digits 10 58 = [8, 5] := digits_cert 58 [8, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 11757312 = [2, 1, 3, 7, 5, 7, 1, 1] := digits_cert 11757312 [2, 1, 3, 7, 5, 7, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 5811757312 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 1175731258 30 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g33, s33, p33]
      have hds : Nat.digits 10 62 = [2, 6] := digits_cert 62 [2, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27993600 = [0, 0, 6, 3, 9, 9, 7, 2] := digits_cert 27993600 [0, 0, 6, 3, 9, 9, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 6227993600 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 2799360062 31 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g34, s34, p34]
      have hds : Nat.digits 10 61 = [1, 6] := digits_cert 61 [1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6096384 = [4, 8, 3, 6, 9, 0, 6] := digits_cert 6096384 [4, 8, 3, 6, 9, 0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 616096384 29 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 609638461 29 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g35, s35, p35]
      have hds : Nat.digits 10 59 = [9, 5] := digits_cert 59 [9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 39191040 = [0, 4, 0, 1, 9, 1, 9, 3] := digits_cert 39191040 [0, 4, 0, 1, 9, 1, 9, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 5939191040 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 3919104059 31 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g36, s36, p36]
      have hds : Nat.digits 10 64 = [4, 6] := digits_cert 64 [4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 64012032 = [2, 3, 0, 2, 1, 0, 4, 6] := digits_cert 64012032 [2, 3, 0, 2, 1, 0, 4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 6464012032 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 6401203264 32 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g37, s37, p37]
      have hds : Nat.digits 10 56 = [6, 5] := digits_cert 56 [6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 15240960 = [0, 6, 9, 0, 4, 2, 5, 1] := digits_cert 15240960 [0, 6, 9, 0, 4, 2, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 5615240960 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 1524096056 30 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g38, s38, p38]
      have hds : Nat.digits 10 67 = [7, 6] := digits_cert 67 [7, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 670 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 67 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g39, s39, p39]
      have hds : Nat.digits 10 71 = [1, 7] := digits_cert 71 [1, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 387072000 = [0, 0, 0, 2, 7, 0, 7, 8, 3] := digits_cert 387072000 [0, 0, 0, 2, 7, 0, 7, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 71387072000 36 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 38707200071 35 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g40, s40, p40]
      have hds : Nat.digits 10 61 = [1, 6] := digits_cert 61 [1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 610 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 61 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g41, s41, p41]
      have hds : Nat.digits 10 50 = [0, 5] := digits_cert 50 [0, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 500 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 50 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g42, s42, p42]
      have hds : Nat.digits 10 46 = [6, 4] := digits_cert 46 [6, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 460 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 46 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g43, s43, p43]
      have hds : Nat.digits 10 56 = [6, 5] := digits_cert 56 [6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 560 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 56 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g44, s44, p44]
      have hds : Nat.digits 10 58 = [8, 5] := digits_cert 58 [8, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 580 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 58 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g45, s45, p45]
      have hds : Nat.digits 10 62 = [2, 6] := digits_cert 62 [2, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 620 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 62 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g46, s46, p46]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g47, s47, p47]
      have hds : Nat.digits 10 68 = [8, 6] := digits_cert 68 [8, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 680 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 68 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g48, s48, p48]
      have hds : Nat.digits 10 73 = [3, 7] := digits_cert 73 [3, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 730 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 73 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g49, s49, p49]
      have hds : Nat.digits 10 65 = [5, 6] := digits_cert 65 [5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 125971200 = [0, 0, 2, 1, 7, 9, 5, 2, 1] := digits_cert 125971200 [0, 0, 2, 1, 7, 9, 5, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 65125971200 35 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 12597120065 33 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g50, s50, p50]
      have hds : Nat.digits 10 76 = [6, 7] := digits_cert 76 [6, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 760 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 76 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g51, s51, p51]
      have hds : Nat.digits 10 80 = [0, 8] := digits_cert 80 [0, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 4180377600 = [0, 0, 6, 7, 7, 3, 0, 8, 1, 4] := digits_cert 4180377600 [0, 0, 6, 7, 7, 3, 0, 8, 1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 804180377600 39 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 418037760080 38 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g52, s52, p52]
      have hds : Nat.digits 10 79 = [9, 7] := digits_cert 79 [9, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 790 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 79 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g53, s53, p53]
      have hds : Nat.digits 10 77 = [7, 7] := digits_cert 77 [7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 770 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 77 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g54, s54, p54]
      have hds : Nat.digits 10 82 = [2, 8] := digits_cert 82 [2, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 820 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 82 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g55, s55, p55]
      have hds : Nat.digits 10 92 = [2, 9] := digits_cert 92 [2, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 920 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 92 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g56, s56, p56]
      have hds : Nat.digits 10 85 = [5, 8] := digits_cert 85 [5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 850 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 85 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g57, s57, p57]
      have hds : Nat.digits 10 80 = [0, 8] := digits_cert 80 [0, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 800 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 80 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g58, s58, p58]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g59, s59, p59]
      have hds : Nat.digits 10 77 = [7, 7] := digits_cert 77 [7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 770 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 77 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g60, s60, p60]
      have hds : Nat.digits 10 82 = [2, 8] := digits_cert 82 [2, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 820 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 82 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g61, s61, p61]
      have hds : Nat.digits 10 74 = [4, 7] := digits_cert 74 [4, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 740 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 74 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g62, s62, p62]
      have hds : Nat.digits 10 85 = [5, 8] := digits_cert 85 [5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 850 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 85 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g63, s63, p63]
      have hds : Nat.digits 10 89 = [9, 8] := digits_cert 89 [9, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 890 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 89 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g64, s64, p64]
      have hds : Nat.digits 10 88 = [8, 8] := digits_cert 88 [8, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 880 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 88 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g65, s65, p65]
      have hds : Nat.digits 10 86 = [6, 8] := digits_cert 86 [6, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 860 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 86 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g66, s66, p66]
      have hds : Nat.digits 10 109 = [9, 0, 1] := digits_cert 109 [9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1090 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 109 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g67, s67, p67]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27653197824000 = [0, 0, 0, 4, 2, 8, 7, 9, 1, 3, 5, 6, 7, 2] := digits_cert 27653197824000 [0, 0, 0, 4, 2, 8, 7, 9, 1, 3, 5, 6, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 11027653197824000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 27653197824000110 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g68, s68, p68]
      have hds : Nat.digits 10 103 = [3, 0, 1] := digits_cert 103 [3, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1030 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 103 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g69, s69, p69]
      have hds : Nat.digits 10 89 = [9, 8] := digits_cert 89 [9, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 890 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 89 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g70, s70, p70]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g71, s71, p71]
      have hds : Nat.digits 10 86 = [6, 8] := digits_cert 86 [6, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 860 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 86 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g72, s72, p72]
      have hds : Nat.digits 10 109 = [9, 0, 1] := digits_cert 109 [9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 78015878922240 = [0, 4, 2, 2, 2, 9, 8, 7, 8, 5, 1, 0, 8, 7] := digits_cert 78015878922240 [0, 4, 2, 2, 2, 9, 8, 7, 8, 5, 1, 0, 8, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 10978015878922240 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 78015878922240109 56 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g73, s73, p73]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1100 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 110 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g74, s74, p74]
      have hds : Nat.digits 10 130 = [0, 3, 1] := digits_cert 130 [0, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1300 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 130 7 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g75, s75, p75]
      have hds : Nat.digits 10 125 = [5, 2, 1] := digits_cert 125 [5, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1250 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 125 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g76, s76, p76]
      have hds : Nat.digits 10 106 = [6, 0, 1] := digits_cert 106 [6, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 25924872960000 = [0, 0, 0, 0, 6, 9, 2, 7, 8, 4, 2, 9, 5, 2] := digits_cert 25924872960000 [0, 0, 0, 0, 6, 9, 2, 7, 8, 4, 2, 9, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 10625924872960000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 25924872960000106 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g77, s77, p77]
      have hds : Nat.digits 10 104 = [4, 0, 1] := digits_cert 104 [4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 4855431168000 = [0, 0, 0, 8, 6, 1, 1, 3, 4, 5, 5, 8, 4] := digits_cert 4855431168000 [0, 0, 0, 8, 6, 1, 1, 3, 4, 5, 5, 8, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1044855431168000 49 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 4855431168000104 52 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g78, s78, p78]
      have hds : Nat.digits 10 100 = [0, 0, 1] := digits_cert 100 [0, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1000 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 100 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g79, s79, p79]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1100 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 110 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g80, s80, p80]
      have hds : Nat.digits 10 112 = [2, 1, 1] := digits_cert 112 [2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1120 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 112 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g81, s81, p81]
      have hds : Nat.digits 10 107 = [7, 0, 1] := digits_cert 107 [7, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27088846848000 = [0, 0, 0, 8, 4, 8, 6, 4, 8, 8, 8, 0, 7, 2] := digits_cert 27088846848000 [0, 0, 0, 8, 4, 8, 6, 4, 8, 8, 8, 0, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 10727088846848000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 27088846848000107 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g82, s82, p82]
      have hds : Nat.digits 10 124 = [4, 2, 1] := digits_cert 124 [4, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1240 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 124 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g83, s83, p83]
      have hds : Nat.digits 10 122 = [2, 2, 1] := digits_cert 122 [2, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1220 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 122 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g84, s84, p84]
      have hds : Nat.digits 10 118 = [8, 1, 1] := digits_cert 118 [8, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 1180 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 118 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
    · simp only [g85, s85, p85]
      have hds : Nat.digits 10 128 = [8, 2, 1] := digits_cert 128 [8, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, Nat.digits_zero]
      exact ⟨fun _ => by decide, fun _ => ⟨7, Or.inr (by norm_num)⟩⟩
    · simp only [g86, s86, p86]
      have hds : Nat.digits 10 112 = [2, 1, 1] := digits_cert 112 [2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 161310320640000 = [0, 0, 0, 0, 4, 6, 0, 2, 3, 0, 1, 3, 1, 6, 1] := digits_cert 161310320640000 [0, 0, 0, 0, 4, 6, 0, 2, 3, 0, 1, 3, 1, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact np2 112161310320640000 56 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft)
      · exact np2 161310320640000112 57 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright)
  · intro k hk
    interval_cases k
    · simp only [g0, s0]
      exact ⟨fun _ => by decide, fun _ => ⟨0, by norm_num⟩⟩
    · simp only [g1, s1]
      exact ⟨fun _ => by decide, fun _ => ⟨1, by norm_num⟩⟩
    · simp only [g2, s2]
      exact ⟨fun _ => by decide, fun _ => ⟨2, by norm_num⟩⟩
    · simp only [g3, s3]
      exact ⟨fun _ => by decide, fun _ => ⟨3, by norm_num⟩⟩
    · simp only [g4, s4]
      exact ⟨fun ⟨m, hm⟩ => np2 7 2 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g5, s5]
      exact ⟨fun ⟨m, hm⟩ => np2 5 2 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g6, s6]
      exact ⟨fun ⟨m, hm⟩ => np2 10 3 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g7, s7]
      exact ⟨fun ⟨m, hm⟩ => np2 11 3 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g8, s8]
      exact ⟨fun ⟨m, hm⟩ => np2 13 3 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g9, s9]
      exact ⟨fun _ => by decide, fun _ => ⟨3, by norm_num⟩⟩
    · simp only [g10, s10]
      exact ⟨fun ⟨m, hm⟩ => np2 7 2 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g11, s11]
      exact ⟨fun ⟨m, hm⟩ => np2 14 3 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g12, s12]
      exact ⟨fun ⟨m, hm⟩ => np2 19 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g13, s13]
      exact ⟨fun ⟨m, hm⟩ => np2 20 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g14, s14]
      exact ⟨fun ⟨m, hm⟩ => np2 22 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g15, s15]
      exact ⟨fun ⟨m, hm⟩ => np2 26 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g16, s16]
      exact ⟨fun ⟨m, hm⟩ => np2 25 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g17, s17]
      exact ⟨fun ⟨m, hm⟩ => np2 14 3 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g18, s18]
      exact ⟨fun ⟨m, hm⟩ => np2 19 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g19, s19]
      exact ⟨fun ⟨m, hm⟩ => np2 29 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g20, s20]
      exact ⟨fun ⟨m, hm⟩ => np2 31 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g21, s21]
      exact ⟨fun ⟨m, hm⟩ => np2 26 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g22, s22]
      exact ⟨fun ⟨m, hm⟩ => np2 25 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g23, s23]
      exact ⟨fun ⟨m, hm⟩ => np2 41 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g24, s24]
      exact ⟨fun ⟨m, hm⟩ => np2 37 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g25, s25]
      exact ⟨fun ⟨m, hm⟩ => np2 29 4 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g26, s26]
      exact ⟨fun ⟨m, hm⟩ => np2 40 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g27, s27]
      exact ⟨fun ⟨m, hm⟩ => np2 35 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g28, s28]
      exact ⟨fun ⟨m, hm⟩ => np2 43 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g29, s29]
      exact ⟨fun ⟨m, hm⟩ => np2 41 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g30, s30]
      exact ⟨fun ⟨m, hm⟩ => np2 37 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g31, s31]
      exact ⟨fun ⟨m, hm⟩ => np2 47 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g32, s32]
      exact ⟨fun ⟨m, hm⟩ => np2 58 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g33, s33]
      exact ⟨fun ⟨m, hm⟩ => np2 62 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g34, s34]
      exact ⟨fun ⟨m, hm⟩ => np2 61 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g35, s35]
      exact ⟨fun ⟨m, hm⟩ => np2 59 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g36, s36]
      exact ⟨fun _ => by decide, fun _ => ⟨6, by norm_num⟩⟩
    · simp only [g37, s37]
      exact ⟨fun ⟨m, hm⟩ => np2 56 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g38, s38]
      exact ⟨fun ⟨m, hm⟩ => np2 67 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g39, s39]
      exact ⟨fun ⟨m, hm⟩ => np2 71 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g40, s40]
      exact ⟨fun ⟨m, hm⟩ => np2 61 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g41, s41]
      exact ⟨fun ⟨m, hm⟩ => np2 50 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g42, s42]
      exact ⟨fun ⟨m, hm⟩ => np2 46 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g43, s43]
      exact ⟨fun ⟨m, hm⟩ => np2 56 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g44, s44]
      exact ⟨fun ⟨m, hm⟩ => np2 58 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g45, s45]
      exact ⟨fun ⟨m, hm⟩ => np2 62 5 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g46, s46]
      exact ⟨fun ⟨m, hm⟩ => np2 70 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g47, s47]
      exact ⟨fun ⟨m, hm⟩ => np2 68 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g48, s48]
      exact ⟨fun ⟨m, hm⟩ => np2 73 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g49, s49]
      exact ⟨fun ⟨m, hm⟩ => np2 65 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g50, s50]
      exact ⟨fun ⟨m, hm⟩ => np2 76 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g51, s51]
      exact ⟨fun ⟨m, hm⟩ => np2 80 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g52, s52]
      exact ⟨fun ⟨m, hm⟩ => np2 79 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g53, s53]
      exact ⟨fun ⟨m, hm⟩ => np2 77 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g54, s54]
      exact ⟨fun ⟨m, hm⟩ => np2 82 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g55, s55]
      exact ⟨fun ⟨m, hm⟩ => np2 92 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g56, s56]
      exact ⟨fun ⟨m, hm⟩ => np2 85 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g57, s57]
      exact ⟨fun ⟨m, hm⟩ => np2 80 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g58, s58]
      exact ⟨fun ⟨m, hm⟩ => np2 70 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g59, s59]
      exact ⟨fun ⟨m, hm⟩ => np2 77 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g60, s60]
      exact ⟨fun ⟨m, hm⟩ => np2 82 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g61, s61]
      exact ⟨fun ⟨m, hm⟩ => np2 74 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g62, s62]
      exact ⟨fun ⟨m, hm⟩ => np2 85 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g63, s63]
      exact ⟨fun ⟨m, hm⟩ => np2 89 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g64, s64]
      exact ⟨fun ⟨m, hm⟩ => np2 88 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g65, s65]
      exact ⟨fun ⟨m, hm⟩ => np2 86 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g66, s66]
      exact ⟨fun ⟨m, hm⟩ => np2 109 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g67, s67]
      exact ⟨fun ⟨m, hm⟩ => np2 110 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g68, s68]
      exact ⟨fun ⟨m, hm⟩ => np2 103 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g69, s69]
      exact ⟨fun ⟨m, hm⟩ => np2 89 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g70, s70]
      exact ⟨fun ⟨m, hm⟩ => np2 70 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g71, s71]
      exact ⟨fun ⟨m, hm⟩ => np2 86 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g72, s72]
      exact ⟨fun ⟨m, hm⟩ => np2 109 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g73, s73]
      exact ⟨fun ⟨m, hm⟩ => np2 110 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g74, s74]
      exact ⟨fun ⟨m, hm⟩ => np2 130 7 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g75, s75]
      exact ⟨fun ⟨m, hm⟩ => np2 125 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g76, s76]
      exact ⟨fun ⟨m, hm⟩ => np2 106 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g77, s77]
      exact ⟨fun ⟨m, hm⟩ => np2 104 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g78, s78]
      exact ⟨fun ⟨m, hm⟩ => np2 100 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g79, s79]
      exact ⟨fun ⟨m, hm⟩ => np2 110 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g80, s80]
      exact ⟨fun ⟨m, hm⟩ => np2 112 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g81, s81]
      exact ⟨fun ⟨m, hm⟩ => np2 107 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g82, s82]
      exact ⟨fun ⟨m, hm⟩ => np2 124 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g83, s83]
      exact ⟨fun ⟨m, hm⟩ => np2 122 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g84, s84]
      exact ⟨fun ⟨m, hm⟩ => np2 118 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩
    · simp only [g85, s85]
      exact ⟨fun _ => by decide, fun _ => ⟨7, by norm_num⟩⟩
    · simp only [g86, s86]
      exact ⟨fun ⟨m, hm⟩ => np2 112 6 m (by norm_num) (by norm_num) hm, fun h => by omega⟩

