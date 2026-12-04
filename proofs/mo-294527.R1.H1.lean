import OMAReductions.R_mo_294527_R1
import Mathlib

open OMA.S_mo_294527

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_294527_R1.H1 := by
  intro n hn hN h
  interval_cases n
  · simp [concatenation] at h
  · have e : concatenation 2 = 31 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 0) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 3 = 73 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 0) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 4 = 157 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 0) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 5 = 3115 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 6 = 6331 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 7 = 12763 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 8 = 255127 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 9 = 511255 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 10 = 1023511 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 11 = 20471023 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 479) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 12 = 40952047 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 13 = 81914095 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 14 = 163838191 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 15 = 3276716383 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 4) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 16 = 6553532767 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 4) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 17 = 13107165535 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 4) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 18 = 262143131071 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 5) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 19 = 524287262143 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 5) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 20 = 1048575524287 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 5) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 21 = 20971511048575 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 6) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 22 = 41943032097151 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 6) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 23 = 83886074194303 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 6) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 24 = 167772158388607 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 6) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 25 = 3355443116777215 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 7) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 26 = 6710886333554431 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 7) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 27 = 13421772767108863 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 7) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 28 = 268435455134217727 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 8) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 233) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 29 = 536870911268435455 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 8) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 30 = 1073741823536870911 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 8) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 31 = 21474836471073741823 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 32 = 42949672952147483647 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 131) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 33 = 85899345914294967295 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 34 = 171798691838589934591 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 35 = 3435973836717179869183 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 10) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 36 = 6871947673534359738367 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 10) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 37 = 13743895347168719476735 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 10) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 38 = 274877906943137438953471 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 11) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 39 = 549755813887274877906943 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 11) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 40 = 1099511627775549755813887 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 11) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 41 = 21990232555511099511627775 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 12) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 42 = 43980465111032199023255551 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 12) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 43 = 87960930222074398046511103 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 12) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 44 = 175921860444158796093022207 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 12) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 45 = 3518437208883117592186044415 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 13) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 46 = 7036874417766335184372088831 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 13) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 47 = 14073748835532770368744177663 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 13) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 48 = 281474976710655140737488355327 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 14) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 49 = 562949953421311281474976710655 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 14) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 50 = 1125899906842623562949953421311 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 14) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 51 = 22517998136852471125899906842623 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 15) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 52 = 45035996273704952251799813685247 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 15) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 53 = 90071992547409914503599627370495 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 15) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 54 = 180143985094819839007199254740991 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 15) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 55 = 3602879701896396718014398509481983 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 16) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 56 = 7205759403792793536028797018963967 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 16) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 57 = 14411518807585587172057594037927935 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 16) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 58 = 288230376151711743144115188075855871 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 17) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 59 = 576460752303423487288230376151711743 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 17) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 60 = 1152921504606846975576460752303423487 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 17) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 61 = 23058430092136939511152921504606846975 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 18) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 62 = 46116860184273879032305843009213693951 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 18) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 63 = 92233720368547758074611686018427387903 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 18) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 64 = 184467440737095516159223372036854775807 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 18) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 65 = 3689348814741910323118446744073709551615 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 19) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 66 = 7378697629483820646336893488147419103231 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 19) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 67 = 14757395258967641292773786976294838206463 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 19) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 68 = 295147905179352825855147573952589676412927 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 20) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 69 = 590295810358705651711295147905179352825855 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 20) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 70 = 1180591620717411303423590295810358705651711 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 20) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 109) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 71 = 23611832414348226068471180591620717411303423 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 21) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 72 = 47223664828696452136952361183241434822606847 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 21) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 73 = 94447329657392904273914722366482869645213695 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 21) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 74 = 188894659314785808547839444732965739290427391 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 21) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 75 = 3777893186295716170956718889465931478580854783 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 22) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 76 = 7555786372591432341913537778931862957161709567 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 22) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 77 = 15111572745182864683827175557863725914323419135 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 22) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 78 = 302231454903657293676543151115727451828646838271 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 23) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 79 = 604462909807314587353087302231454903657293676543 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 23) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 80 = 1208925819614629174706175604462909807314587353087 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 23) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 81 = 24178516392292583494123511208925819614629174706175 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 82 = 48357032784585166988247032417851639229258349412351 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 83 = 96714065569170333976494074835703278458516698824703 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 84 = 193428131138340667952988159671406556917033397649407 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 85 = 3868562622766813359059763119342813113834066795298815 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 25) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 86 = 7737125245533626718119526338685626227668133590597631 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 25) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 87 = 15474250491067253436239052777371252455336267181195263 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 25) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 88 = 309485009821345068724781055154742504910672534362390527 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 26) (by norm_num) (by norm_num)]
      norm_num
    rw [e]; exact Nat.not_prime_of_dvd_of_lt (m := 31) (by norm_num) (by norm_num) (by norm_num)
  · have e : concatenation 89 = 618970019642690137449562111309485009821345068724781055 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 26) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 90 = 1237940039285380274899124223618970019642690137449562111 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 26) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
  · have e : concatenation 91 = 24758800785707605497982484471237940039285380274899124223 := by
      simp only [concatenation]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 27) (by norm_num) (by norm_num)]
      norm_num
    rw [e] at h; norm_num at h
