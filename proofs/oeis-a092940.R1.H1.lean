import OMAReductions.R_oeis_a092940_R1
import Mathlib

namespace A092940H1
open OMA.S_oeis_a092940

theorem nth_prime_succ_of_next {k q r : ℕ}
    (hk : Nat.nth Nat.Prime k = q) (hr : Nat.Prime r) (hgt : q < r)
    (hmin : ∀ x : ℕ, Nat.Prime x → q < x → r ≤ x) :
    Nat.nth Nat.Prime (k + 1) = r := by
  let x := Nat.nth Nat.Prime (k + 1)
  have hxmem : Nat.Prime x := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
  have hprev : q < x := by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k)
    rwa [hk] at this
  have hrx : r ≤ x := hmin x hxmem hprev
  have hxr : x ≤ r := by
    by_contra hnot
    have hlt : r < x := Nat.lt_of_not_ge hnot
    have hle := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hlt hr
    rw [hk] at hle
    omega
  exact le_antisymm hxr hrx

theorem nthp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

theorem nthp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three

theorem nthp2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five

theorem nthp3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven

theorem nthp4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven

theorem nthp5 : Nat.nth Nat.Prime 5 = 13 := by
  apply nth_prime_succ_of_next (k := 4) (q := 11) (r := 13)
  · exact nthp4
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 13 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp6 : Nat.nth Nat.Prime 6 = 17 := by
  apply nth_prime_succ_of_next (k := 5) (q := 13) (r := 17)
  · exact nthp5
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 17 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp7 : Nat.nth Nat.Prime 7 = 19 := by
  apply nth_prime_succ_of_next (k := 6) (q := 17) (r := 19)
  · exact nthp6
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 19 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp8 : Nat.nth Nat.Prime 8 = 23 := by
  apply nth_prime_succ_of_next (k := 7) (q := 19) (r := 23)
  · exact nthp7
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 23 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp9 : Nat.nth Nat.Prime 9 = 29 := by
  apply nth_prime_succ_of_next (k := 8) (q := 23) (r := 29)
  · exact nthp8
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 29 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp10 : Nat.nth Nat.Prime 10 = 31 := by
  apply nth_prime_succ_of_next (k := 9) (q := 29) (r := 31)
  · exact nthp9
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 31 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp11 : Nat.nth Nat.Prime 11 = 37 := by
  apply nth_prime_succ_of_next (k := 10) (q := 31) (r := 37)
  · exact nthp10
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 37 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp12 : Nat.nth Nat.Prime 12 = 41 := by
  apply nth_prime_succ_of_next (k := 11) (q := 37) (r := 41)
  · exact nthp11
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 41 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp13 : Nat.nth Nat.Prime 13 = 43 := by
  apply nth_prime_succ_of_next (k := 12) (q := 41) (r := 43)
  · exact nthp12
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 43 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp14 : Nat.nth Nat.Prime 14 = 47 := by
  apply nth_prime_succ_of_next (k := 13) (q := 43) (r := 47)
  · exact nthp13
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 47 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp15 : Nat.nth Nat.Prime 15 = 53 := by
  apply nth_prime_succ_of_next (k := 14) (q := 47) (r := 53)
  · exact nthp14
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 53 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp16 : Nat.nth Nat.Prime 16 = 59 := by
  apply nth_prime_succ_of_next (k := 15) (q := 53) (r := 59)
  · exact nthp15
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 59 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp17 : Nat.nth Nat.Prime 17 = 61 := by
  apply nth_prime_succ_of_next (k := 16) (q := 59) (r := 61)
  · exact nthp16
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 61 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp18 : Nat.nth Nat.Prime 18 = 67 := by
  apply nth_prime_succ_of_next (k := 17) (q := 61) (r := 67)
  · exact nthp17
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 67 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp19 : Nat.nth Nat.Prime 19 = 71 := by
  apply nth_prime_succ_of_next (k := 18) (q := 67) (r := 71)
  · exact nthp18
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 71 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp20 : Nat.nth Nat.Prime 20 = 73 := by
  apply nth_prime_succ_of_next (k := 19) (q := 71) (r := 73)
  · exact nthp19
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 73 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp21 : Nat.nth Nat.Prime 21 = 79 := by
  apply nth_prime_succ_of_next (k := 20) (q := 73) (r := 79)
  · exact nthp20
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 79 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp22 : Nat.nth Nat.Prime 22 = 83 := by
  apply nth_prime_succ_of_next (k := 21) (q := 79) (r := 83)
  · exact nthp21
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 83 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp23 : Nat.nth Nat.Prime 23 = 89 := by
  apply nth_prime_succ_of_next (k := 22) (q := 83) (r := 89)
  · exact nthp22
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 89 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp24 : Nat.nth Nat.Prime 24 = 97 := by
  apply nth_prime_succ_of_next (k := 23) (q := 89) (r := 97)
  · exact nthp23
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 97 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp25 : Nat.nth Nat.Prime 25 = 101 := by
  apply nth_prime_succ_of_next (k := 24) (q := 97) (r := 101)
  · exact nthp24
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 101 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp26 : Nat.nth Nat.Prime 26 = 103 := by
  apply nth_prime_succ_of_next (k := 25) (q := 101) (r := 103)
  · exact nthp25
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 103 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp27 : Nat.nth Nat.Prime 27 = 107 := by
  apply nth_prime_succ_of_next (k := 26) (q := 103) (r := 107)
  · exact nthp26
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 107 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp28 : Nat.nth Nat.Prime 28 = 109 := by
  apply nth_prime_succ_of_next (k := 27) (q := 107) (r := 109)
  · exact nthp27
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 109 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp29 : Nat.nth Nat.Prime 29 = 113 := by
  apply nth_prime_succ_of_next (k := 28) (q := 109) (r := 113)
  · exact nthp28
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 113 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp30 : Nat.nth Nat.Prime 30 = 127 := by
  apply nth_prime_succ_of_next (k := 29) (q := 113) (r := 127)
  · exact nthp29
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 127 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp31 : Nat.nth Nat.Prime 31 = 131 := by
  apply nth_prime_succ_of_next (k := 30) (q := 127) (r := 131)
  · exact nthp30
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 131 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp32 : Nat.nth Nat.Prime 32 = 137 := by
  apply nth_prime_succ_of_next (k := 31) (q := 131) (r := 137)
  · exact nthp31
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 137 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp33 : Nat.nth Nat.Prime 33 = 139 := by
  apply nth_prime_succ_of_next (k := 32) (q := 137) (r := 139)
  · exact nthp32
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 139 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp34 : Nat.nth Nat.Prime 34 = 149 := by
  apply nth_prime_succ_of_next (k := 33) (q := 139) (r := 149)
  · exact nthp33
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 149 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp35 : Nat.nth Nat.Prime 35 = 151 := by
  apply nth_prime_succ_of_next (k := 34) (q := 149) (r := 151)
  · exact nthp34
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 151 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp36 : Nat.nth Nat.Prime 36 = 157 := by
  apply nth_prime_succ_of_next (k := 35) (q := 151) (r := 157)
  · exact nthp35
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 157 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp37 : Nat.nth Nat.Prime 37 = 163 := by
  apply nth_prime_succ_of_next (k := 36) (q := 157) (r := 163)
  · exact nthp36
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 163 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp38 : Nat.nth Nat.Prime 38 = 167 := by
  apply nth_prime_succ_of_next (k := 37) (q := 163) (r := 167)
  · exact nthp37
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 167 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp39 : Nat.nth Nat.Prime 39 = 173 := by
  apply nth_prime_succ_of_next (k := 38) (q := 167) (r := 173)
  · exact nthp38
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 173 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp40 : Nat.nth Nat.Prime 40 = 179 := by
  apply nth_prime_succ_of_next (k := 39) (q := 173) (r := 179)
  · exact nthp39
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 179 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp41 : Nat.nth Nat.Prime 41 = 181 := by
  apply nth_prime_succ_of_next (k := 40) (q := 179) (r := 181)
  · exact nthp40
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 181 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp42 : Nat.nth Nat.Prime 42 = 191 := by
  apply nth_prime_succ_of_next (k := 41) (q := 181) (r := 191)
  · exact nthp41
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 191 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp43 : Nat.nth Nat.Prime 43 = 193 := by
  apply nth_prime_succ_of_next (k := 42) (q := 191) (r := 193)
  · exact nthp42
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 193 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp44 : Nat.nth Nat.Prime 44 = 197 := by
  apply nth_prime_succ_of_next (k := 43) (q := 193) (r := 197)
  · exact nthp43
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 197 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp45 : Nat.nth Nat.Prime 45 = 199 := by
  apply nth_prime_succ_of_next (k := 44) (q := 197) (r := 199)
  · exact nthp44
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 199 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp46 : Nat.nth Nat.Prime 46 = 211 := by
  apply nth_prime_succ_of_next (k := 45) (q := 199) (r := 211)
  · exact nthp45
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 211 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp47 : Nat.nth Nat.Prime 47 = 223 := by
  apply nth_prime_succ_of_next (k := 46) (q := 211) (r := 223)
  · exact nthp46
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 223 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp48 : Nat.nth Nat.Prime 48 = 227 := by
  apply nth_prime_succ_of_next (k := 47) (q := 223) (r := 227)
  · exact nthp47
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 227 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp49 : Nat.nth Nat.Prime 49 = 229 := by
  apply nth_prime_succ_of_next (k := 48) (q := 227) (r := 229)
  · exact nthp48
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 229 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp50 : Nat.nth Nat.Prime 50 = 233 := by
  apply nth_prime_succ_of_next (k := 49) (q := 229) (r := 233)
  · exact nthp49
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 233 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp51 : Nat.nth Nat.Prime 51 = 239 := by
  apply nth_prime_succ_of_next (k := 50) (q := 233) (r := 239)
  · exact nthp50
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 239 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp52 : Nat.nth Nat.Prime 52 = 241 := by
  apply nth_prime_succ_of_next (k := 51) (q := 239) (r := 241)
  · exact nthp51
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 241 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp53 : Nat.nth Nat.Prime 53 = 251 := by
  apply nth_prime_succ_of_next (k := 52) (q := 241) (r := 251)
  · exact nthp52
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 251 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp54 : Nat.nth Nat.Prime 54 = 257 := by
  apply nth_prime_succ_of_next (k := 53) (q := 251) (r := 257)
  · exact nthp53
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 257 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp55 : Nat.nth Nat.Prime 55 = 263 := by
  apply nth_prime_succ_of_next (k := 54) (q := 257) (r := 263)
  · exact nthp54
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 263 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp56 : Nat.nth Nat.Prime 56 = 269 := by
  apply nth_prime_succ_of_next (k := 55) (q := 263) (r := 269)
  · exact nthp55
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 269 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp57 : Nat.nth Nat.Prime 57 = 271 := by
  apply nth_prime_succ_of_next (k := 56) (q := 269) (r := 271)
  · exact nthp56
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 271 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp58 : Nat.nth Nat.Prime 58 = 277 := by
  apply nth_prime_succ_of_next (k := 57) (q := 271) (r := 277)
  · exact nthp57
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 277 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp59 : Nat.nth Nat.Prime 59 = 281 := by
  apply nth_prime_succ_of_next (k := 58) (q := 277) (r := 281)
  · exact nthp58
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 281 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp60 : Nat.nth Nat.Prime 60 = 283 := by
  apply nth_prime_succ_of_next (k := 59) (q := 281) (r := 283)
  · exact nthp59
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 283 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp61 : Nat.nth Nat.Prime 61 = 293 := by
  apply nth_prime_succ_of_next (k := 60) (q := 283) (r := 293)
  · exact nthp60
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 293 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp62 : Nat.nth Nat.Prime 62 = 307 := by
  apply nth_prime_succ_of_next (k := 61) (q := 293) (r := 307)
  · exact nthp61
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 307 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp63 : Nat.nth Nat.Prime 63 = 311 := by
  apply nth_prime_succ_of_next (k := 62) (q := 307) (r := 311)
  · exact nthp62
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 311 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp64 : Nat.nth Nat.Prime 64 = 313 := by
  apply nth_prime_succ_of_next (k := 63) (q := 311) (r := 313)
  · exact nthp63
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 313 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp65 : Nat.nth Nat.Prime 65 = 317 := by
  apply nth_prime_succ_of_next (k := 64) (q := 313) (r := 317)
  · exact nthp64
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 317 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp66 : Nat.nth Nat.Prime 66 = 331 := by
  apply nth_prime_succ_of_next (k := 65) (q := 317) (r := 331)
  · exact nthp65
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 331 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp67 : Nat.nth Nat.Prime 67 = 337 := by
  apply nth_prime_succ_of_next (k := 66) (q := 331) (r := 337)
  · exact nthp66
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 337 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp68 : Nat.nth Nat.Prime 68 = 347 := by
  apply nth_prime_succ_of_next (k := 67) (q := 337) (r := 347)
  · exact nthp67
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 347 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp69 : Nat.nth Nat.Prime 69 = 349 := by
  apply nth_prime_succ_of_next (k := 68) (q := 347) (r := 349)
  · exact nthp68
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 349 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp70 : Nat.nth Nat.Prime 70 = 353 := by
  apply nth_prime_succ_of_next (k := 69) (q := 349) (r := 353)
  · exact nthp69
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 353 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp71 : Nat.nth Nat.Prime 71 = 359 := by
  apply nth_prime_succ_of_next (k := 70) (q := 353) (r := 359)
  · exact nthp70
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 359 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp72 : Nat.nth Nat.Prime 72 = 367 := by
  apply nth_prime_succ_of_next (k := 71) (q := 359) (r := 367)
  · exact nthp71
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 367 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp73 : Nat.nth Nat.Prime 73 = 373 := by
  apply nth_prime_succ_of_next (k := 72) (q := 367) (r := 373)
  · exact nthp72
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 373 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp74 : Nat.nth Nat.Prime 74 = 379 := by
  apply nth_prime_succ_of_next (k := 73) (q := 373) (r := 379)
  · exact nthp73
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 379 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp75 : Nat.nth Nat.Prime 75 = 383 := by
  apply nth_prime_succ_of_next (k := 74) (q := 379) (r := 383)
  · exact nthp74
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 383 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp76 : Nat.nth Nat.Prime 76 = 389 := by
  apply nth_prime_succ_of_next (k := 75) (q := 383) (r := 389)
  · exact nthp75
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 389 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp77 : Nat.nth Nat.Prime 77 = 397 := by
  apply nth_prime_succ_of_next (k := 76) (q := 389) (r := 397)
  · exact nthp76
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 397 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp78 : Nat.nth Nat.Prime 78 = 401 := by
  apply nth_prime_succ_of_next (k := 77) (q := 397) (r := 401)
  · exact nthp77
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 401 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp79 : Nat.nth Nat.Prime 79 = 409 := by
  apply nth_prime_succ_of_next (k := 78) (q := 401) (r := 409)
  · exact nthp78
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 409 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp80 : Nat.nth Nat.Prime 80 = 419 := by
  apply nth_prime_succ_of_next (k := 79) (q := 409) (r := 419)
  · exact nthp79
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 419 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp81 : Nat.nth Nat.Prime 81 = 421 := by
  apply nth_prime_succ_of_next (k := 80) (q := 419) (r := 421)
  · exact nthp80
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 421 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp82 : Nat.nth Nat.Prime 82 = 431 := by
  apply nth_prime_succ_of_next (k := 81) (q := 421) (r := 431)
  · exact nthp81
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 431 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp83 : Nat.nth Nat.Prime 83 = 433 := by
  apply nth_prime_succ_of_next (k := 82) (q := 431) (r := 433)
  · exact nthp82
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 433 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp84 : Nat.nth Nat.Prime 84 = 439 := by
  apply nth_prime_succ_of_next (k := 83) (q := 433) (r := 439)
  · exact nthp83
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 439 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp85 : Nat.nth Nat.Prime 85 = 443 := by
  apply nth_prime_succ_of_next (k := 84) (q := 439) (r := 443)
  · exact nthp84
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 443 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp86 : Nat.nth Nat.Prime 86 = 449 := by
  apply nth_prime_succ_of_next (k := 85) (q := 443) (r := 449)
  · exact nthp85
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 449 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp87 : Nat.nth Nat.Prime 87 = 457 := by
  apply nth_prime_succ_of_next (k := 86) (q := 449) (r := 457)
  · exact nthp86
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 457 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp88 : Nat.nth Nat.Prime 88 = 461 := by
  apply nth_prime_succ_of_next (k := 87) (q := 457) (r := 461)
  · exact nthp87
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 461 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp89 : Nat.nth Nat.Prime 89 = 463 := by
  apply nth_prime_succ_of_next (k := 88) (q := 461) (r := 463)
  · exact nthp88
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 463 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp90 : Nat.nth Nat.Prime 90 = 467 := by
  apply nth_prime_succ_of_next (k := 89) (q := 463) (r := 467)
  · exact nthp89
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 467 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp91 : Nat.nth Nat.Prime 91 = 479 := by
  apply nth_prime_succ_of_next (k := 90) (q := 467) (r := 479)
  · exact nthp90
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 479 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp92 : Nat.nth Nat.Prime 92 = 487 := by
  apply nth_prime_succ_of_next (k := 91) (q := 479) (r := 487)
  · exact nthp91
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 487 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp93 : Nat.nth Nat.Prime 93 = 491 := by
  apply nth_prime_succ_of_next (k := 92) (q := 487) (r := 491)
  · exact nthp92
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 491 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp94 : Nat.nth Nat.Prime 94 = 499 := by
  apply nth_prime_succ_of_next (k := 93) (q := 491) (r := 499)
  · exact nthp93
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 499 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp95 : Nat.nth Nat.Prime 95 = 503 := by
  apply nth_prime_succ_of_next (k := 94) (q := 499) (r := 503)
  · exact nthp94
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 503 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp96 : Nat.nth Nat.Prime 96 = 509 := by
  apply nth_prime_succ_of_next (k := 95) (q := 503) (r := 509)
  · exact nthp95
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 509 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp97 : Nat.nth Nat.Prime 97 = 521 := by
  apply nth_prime_succ_of_next (k := 96) (q := 509) (r := 521)
  · exact nthp96
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 521 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp98 : Nat.nth Nat.Prime 98 = 523 := by
  apply nth_prime_succ_of_next (k := 97) (q := 521) (r := 523)
  · exact nthp97
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 523 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

theorem nthp99 : Nat.nth Nat.Prime 99 = 541 := by
  apply nth_prime_succ_of_next (k := 98) (q := 523) (r := 541)
  · exact nthp98
  · norm_num
  · norm_num
  · intro x hx hq
    by_contra hle
    have hxlt : x < 541 := Nat.lt_of_not_ge hle
    interval_cases x <;> (norm_num at hx)

@[simp] theorem prime1 : prime 1 = 2 := by
  simpa [prime] using nthp0

@[simp] theorem prime2 : prime 2 = 3 := by
  simpa [prime] using nthp1

@[simp] theorem prime3 : prime 3 = 5 := by
  simpa [prime] using nthp2

@[simp] theorem prime4 : prime 4 = 7 := by
  simpa [prime] using nthp3

@[simp] theorem prime5 : prime 5 = 11 := by
  simpa [prime] using nthp4

@[simp] theorem prime6 : prime 6 = 13 := by
  simpa [prime] using nthp5

@[simp] theorem prime7 : prime 7 = 17 := by
  simpa [prime] using nthp6

@[simp] theorem prime8 : prime 8 = 19 := by
  simpa [prime] using nthp7

@[simp] theorem prime9 : prime 9 = 23 := by
  simpa [prime] using nthp8

@[simp] theorem prime10 : prime 10 = 29 := by
  simpa [prime] using nthp9

@[simp] theorem prime11 : prime 11 = 31 := by
  simpa [prime] using nthp10

@[simp] theorem prime12 : prime 12 = 37 := by
  simpa [prime] using nthp11

@[simp] theorem prime13 : prime 13 = 41 := by
  simpa [prime] using nthp12

@[simp] theorem prime14 : prime 14 = 43 := by
  simpa [prime] using nthp13

@[simp] theorem prime15 : prime 15 = 47 := by
  simpa [prime] using nthp14

@[simp] theorem prime16 : prime 16 = 53 := by
  simpa [prime] using nthp15

@[simp] theorem prime17 : prime 17 = 59 := by
  simpa [prime] using nthp16

@[simp] theorem prime18 : prime 18 = 61 := by
  simpa [prime] using nthp17

@[simp] theorem prime19 : prime 19 = 67 := by
  simpa [prime] using nthp18

@[simp] theorem prime20 : prime 20 = 71 := by
  simpa [prime] using nthp19

@[simp] theorem prime21 : prime 21 = 73 := by
  simpa [prime] using nthp20

@[simp] theorem prime22 : prime 22 = 79 := by
  simpa [prime] using nthp21

@[simp] theorem prime23 : prime 23 = 83 := by
  simpa [prime] using nthp22

@[simp] theorem prime24 : prime 24 = 89 := by
  simpa [prime] using nthp23

@[simp] theorem prime25 : prime 25 = 97 := by
  simpa [prime] using nthp24

@[simp] theorem prime26 : prime 26 = 101 := by
  simpa [prime] using nthp25

@[simp] theorem prime27 : prime 27 = 103 := by
  simpa [prime] using nthp26

@[simp] theorem prime28 : prime 28 = 107 := by
  simpa [prime] using nthp27

@[simp] theorem prime29 : prime 29 = 109 := by
  simpa [prime] using nthp28

@[simp] theorem prime30 : prime 30 = 113 := by
  simpa [prime] using nthp29

@[simp] theorem prime31 : prime 31 = 127 := by
  simpa [prime] using nthp30

@[simp] theorem prime32 : prime 32 = 131 := by
  simpa [prime] using nthp31

@[simp] theorem prime33 : prime 33 = 137 := by
  simpa [prime] using nthp32

@[simp] theorem prime34 : prime 34 = 139 := by
  simpa [prime] using nthp33

@[simp] theorem prime35 : prime 35 = 149 := by
  simpa [prime] using nthp34

@[simp] theorem prime36 : prime 36 = 151 := by
  simpa [prime] using nthp35

@[simp] theorem prime37 : prime 37 = 157 := by
  simpa [prime] using nthp36

@[simp] theorem prime38 : prime 38 = 163 := by
  simpa [prime] using nthp37

@[simp] theorem prime39 : prime 39 = 167 := by
  simpa [prime] using nthp38

@[simp] theorem prime40 : prime 40 = 173 := by
  simpa [prime] using nthp39

@[simp] theorem prime41 : prime 41 = 179 := by
  simpa [prime] using nthp40

@[simp] theorem prime42 : prime 42 = 181 := by
  simpa [prime] using nthp41

@[simp] theorem prime43 : prime 43 = 191 := by
  simpa [prime] using nthp42

@[simp] theorem prime44 : prime 44 = 193 := by
  simpa [prime] using nthp43

@[simp] theorem prime45 : prime 45 = 197 := by
  simpa [prime] using nthp44

@[simp] theorem prime46 : prime 46 = 199 := by
  simpa [prime] using nthp45

@[simp] theorem prime47 : prime 47 = 211 := by
  simpa [prime] using nthp46

@[simp] theorem prime48 : prime 48 = 223 := by
  simpa [prime] using nthp47

@[simp] theorem prime49 : prime 49 = 227 := by
  simpa [prime] using nthp48

@[simp] theorem prime50 : prime 50 = 229 := by
  simpa [prime] using nthp49

@[simp] theorem prime51 : prime 51 = 233 := by
  simpa [prime] using nthp50

@[simp] theorem prime52 : prime 52 = 239 := by
  simpa [prime] using nthp51

@[simp] theorem prime53 : prime 53 = 241 := by
  simpa [prime] using nthp52

@[simp] theorem prime54 : prime 54 = 251 := by
  simpa [prime] using nthp53

@[simp] theorem prime55 : prime 55 = 257 := by
  simpa [prime] using nthp54

@[simp] theorem prime56 : prime 56 = 263 := by
  simpa [prime] using nthp55

@[simp] theorem prime57 : prime 57 = 269 := by
  simpa [prime] using nthp56

@[simp] theorem prime58 : prime 58 = 271 := by
  simpa [prime] using nthp57

@[simp] theorem prime59 : prime 59 = 277 := by
  simpa [prime] using nthp58

@[simp] theorem prime60 : prime 60 = 281 := by
  simpa [prime] using nthp59

@[simp] theorem prime61 : prime 61 = 283 := by
  simpa [prime] using nthp60

@[simp] theorem prime62 : prime 62 = 293 := by
  simpa [prime] using nthp61

@[simp] theorem prime63 : prime 63 = 307 := by
  simpa [prime] using nthp62

@[simp] theorem prime64 : prime 64 = 311 := by
  simpa [prime] using nthp63

@[simp] theorem prime65 : prime 65 = 313 := by
  simpa [prime] using nthp64

@[simp] theorem prime66 : prime 66 = 317 := by
  simpa [prime] using nthp65

@[simp] theorem prime67 : prime 67 = 331 := by
  simpa [prime] using nthp66

@[simp] theorem prime68 : prime 68 = 337 := by
  simpa [prime] using nthp67

@[simp] theorem prime69 : prime 69 = 347 := by
  simpa [prime] using nthp68

@[simp] theorem prime70 : prime 70 = 349 := by
  simpa [prime] using nthp69

@[simp] theorem prime71 : prime 71 = 353 := by
  simpa [prime] using nthp70

@[simp] theorem prime72 : prime 72 = 359 := by
  simpa [prime] using nthp71

@[simp] theorem prime73 : prime 73 = 367 := by
  simpa [prime] using nthp72

@[simp] theorem prime74 : prime 74 = 373 := by
  simpa [prime] using nthp73

@[simp] theorem prime75 : prime 75 = 379 := by
  simpa [prime] using nthp74

@[simp] theorem prime76 : prime 76 = 383 := by
  simpa [prime] using nthp75

@[simp] theorem prime77 : prime 77 = 389 := by
  simpa [prime] using nthp76

@[simp] theorem prime78 : prime 78 = 397 := by
  simpa [prime] using nthp77

@[simp] theorem prime79 : prime 79 = 401 := by
  simpa [prime] using nthp78

@[simp] theorem prime80 : prime 80 = 409 := by
  simpa [prime] using nthp79

@[simp] theorem prime81 : prime 81 = 419 := by
  simpa [prime] using nthp80

@[simp] theorem prime82 : prime 82 = 421 := by
  simpa [prime] using nthp81

@[simp] theorem prime83 : prime 83 = 431 := by
  simpa [prime] using nthp82

@[simp] theorem prime84 : prime 84 = 433 := by
  simpa [prime] using nthp83

@[simp] theorem prime85 : prime 85 = 439 := by
  simpa [prime] using nthp84

@[simp] theorem prime86 : prime 86 = 443 := by
  simpa [prime] using nthp85

@[simp] theorem prime87 : prime 87 = 449 := by
  simpa [prime] using nthp86

@[simp] theorem prime88 : prime 88 = 457 := by
  simpa [prime] using nthp87

@[simp] theorem prime89 : prime 89 = 461 := by
  simpa [prime] using nthp88

@[simp] theorem prime90 : prime 90 = 463 := by
  simpa [prime] using nthp89

@[simp] theorem prime91 : prime 91 = 467 := by
  simpa [prime] using nthp90

@[simp] theorem prime92 : prime 92 = 479 := by
  simpa [prime] using nthp91

@[simp] theorem prime93 : prime 93 = 487 := by
  simpa [prime] using nthp92

@[simp] theorem prime94 : prime 94 = 491 := by
  simpa [prime] using nthp93

@[simp] theorem prime95 : prime 95 = 499 := by
  simpa [prime] using nthp94

@[simp] theorem prime96 : prime 96 = 503 := by
  simpa [prime] using nthp95

@[simp] theorem prime97 : prime 97 = 509 := by
  simpa [prime] using nthp96

@[simp] theorem prime98 : prime 98 = 521 := by
  simpa [prime] using nthp97

@[simp] theorem prime99 : prime 99 = 523 := by
  simpa [prime] using nthp98

@[simp] theorem prime100 : prime 100 = 541 := by
  simpa [prime] using nthp99

set_option maxRecDepth 20000 in
@[simp] theorem aval1 : a 1 = 2 := by
  unfold a
  rw [prime1]
  let s := (Finset.range (2 * 2)).filter (fun p => p.Prime ∧ (2 * 2 - p).Prime)
  have hmem : 2 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 2 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 2 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 2 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 2 := by
      have : x ∈ Finset.range (2 * 2) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval2 : a 2 = 3 := by
  unfold a
  rw [prime2]
  let s := (Finset.range (2 * 3)).filter (fun p => p.Prime ∧ (2 * 3 - p).Prime)
  have hmem : 3 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 3 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 3 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 3 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 3 := by
      have : x ∈ Finset.range (2 * 3) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval3 : a 3 = 7 := by
  unfold a
  rw [prime3]
  let s := (Finset.range (2 * 5)).filter (fun p => p.Prime ∧ (2 * 5 - p).Prime)
  have hmem : 7 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 7 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 7 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 7 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 5 := by
      have : x ∈ Finset.range (2 * 5) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval4 : a 4 = 11 := by
  unfold a
  rw [prime4]
  let s := (Finset.range (2 * 7)).filter (fun p => p.Prime ∧ (2 * 7 - p).Prime)
  have hmem : 11 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 11 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 11 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 11 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 7 := by
      have : x ∈ Finset.range (2 * 7) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval5 : a 5 = 19 := by
  unfold a
  rw [prime5]
  let s := (Finset.range (2 * 11)).filter (fun p => p.Prime ∧ (2 * 11 - p).Prime)
  have hmem : 19 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 19 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 19 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 19 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 11 := by
      have : x ∈ Finset.range (2 * 11) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval6 : a 6 = 23 := by
  unfold a
  rw [prime6]
  let s := (Finset.range (2 * 13)).filter (fun p => p.Prime ∧ (2 * 13 - p).Prime)
  have hmem : 23 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 23 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 23 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 23 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 13 := by
      have : x ∈ Finset.range (2 * 13) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval7 : a 7 = 31 := by
  unfold a
  rw [prime7]
  let s := (Finset.range (2 * 17)).filter (fun p => p.Prime ∧ (2 * 17 - p).Prime)
  have hmem : 31 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 31 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 31 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 31 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 17 := by
      have : x ∈ Finset.range (2 * 17) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval8 : a 8 = 31 := by
  unfold a
  rw [prime8]
  let s := (Finset.range (2 * 19)).filter (fun p => p.Prime ∧ (2 * 19 - p).Prime)
  have hmem : 31 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 31 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 31 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 31 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 19 := by
      have : x ∈ Finset.range (2 * 19) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval9 : a 9 = 43 := by
  unfold a
  rw [prime9]
  let s := (Finset.range (2 * 23)).filter (fun p => p.Prime ∧ (2 * 23 - p).Prime)
  have hmem : 43 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 43 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 43 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 43 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 23 := by
      have : x ∈ Finset.range (2 * 23) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval10 : a 10 = 53 := by
  unfold a
  rw [prime10]
  let s := (Finset.range (2 * 29)).filter (fun p => p.Prime ∧ (2 * 29 - p).Prime)
  have hmem : 53 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 53 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 53 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 53 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 29 := by
      have : x ∈ Finset.range (2 * 29) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval11 : a 11 = 59 := by
  unfold a
  rw [prime11]
  let s := (Finset.range (2 * 31)).filter (fun p => p.Prime ∧ (2 * 31 - p).Prime)
  have hmem : 59 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 59 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 59 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 59 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 31 := by
      have : x ∈ Finset.range (2 * 31) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval12 : a 12 = 71 := by
  unfold a
  rw [prime12]
  let s := (Finset.range (2 * 37)).filter (fun p => p.Prime ∧ (2 * 37 - p).Prime)
  have hmem : 71 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 71 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 71 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 71 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 37 := by
      have : x ∈ Finset.range (2 * 37) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval13 : a 13 = 79 := by
  unfold a
  rw [prime13]
  let s := (Finset.range (2 * 41)).filter (fun p => p.Prime ∧ (2 * 41 - p).Prime)
  have hmem : 79 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 79 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 79 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 79 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 41 := by
      have : x ∈ Finset.range (2 * 41) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval14 : a 14 = 83 := by
  unfold a
  rw [prime14]
  let s := (Finset.range (2 * 43)).filter (fun p => p.Prime ∧ (2 * 43 - p).Prime)
  have hmem : 83 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 83 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 83 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 83 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 43 := by
      have : x ∈ Finset.range (2 * 43) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval15 : a 15 = 89 := by
  unfold a
  rw [prime15]
  let s := (Finset.range (2 * 47)).filter (fun p => p.Prime ∧ (2 * 47 - p).Prime)
  have hmem : 89 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 89 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 89 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 89 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 47 := by
      have : x ∈ Finset.range (2 * 47) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval16 : a 16 = 103 := by
  unfold a
  rw [prime16]
  let s := (Finset.range (2 * 53)).filter (fun p => p.Prime ∧ (2 * 53 - p).Prime)
  have hmem : 103 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 103 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 103 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 103 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 53 := by
      have : x ∈ Finset.range (2 * 53) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval17 : a 17 = 113 := by
  unfold a
  rw [prime17]
  let s := (Finset.range (2 * 59)).filter (fun p => p.Prime ∧ (2 * 59 - p).Prime)
  have hmem : 113 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 113 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 113 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 113 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 59 := by
      have : x ∈ Finset.range (2 * 59) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval18 : a 18 = 109 := by
  unfold a
  rw [prime18]
  let s := (Finset.range (2 * 61)).filter (fun p => p.Prime ∧ (2 * 61 - p).Prime)
  have hmem : 109 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 109 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 109 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 109 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 61 := by
      have : x ∈ Finset.range (2 * 61) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval19 : a 19 = 131 := by
  unfold a
  rw [prime19]
  let s := (Finset.range (2 * 67)).filter (fun p => p.Prime ∧ (2 * 67 - p).Prime)
  have hmem : 131 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 131 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 131 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 131 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 67 := by
      have : x ∈ Finset.range (2 * 67) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval20 : a 20 = 139 := by
  unfold a
  rw [prime20]
  let s := (Finset.range (2 * 71)).filter (fun p => p.Prime ∧ (2 * 71 - p).Prime)
  have hmem : 139 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 139 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 139 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 139 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 71 := by
      have : x ∈ Finset.range (2 * 71) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval21 : a 21 = 139 := by
  unfold a
  rw [prime21]
  let s := (Finset.range (2 * 73)).filter (fun p => p.Prime ∧ (2 * 73 - p).Prime)
  have hmem : 139 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 139 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 139 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 139 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 73 := by
      have : x ∈ Finset.range (2 * 73) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval22 : a 22 = 151 := by
  unfold a
  rw [prime22]
  let s := (Finset.range (2 * 79)).filter (fun p => p.Prime ∧ (2 * 79 - p).Prime)
  have hmem : 151 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 151 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 151 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 151 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 79 := by
      have : x ∈ Finset.range (2 * 79) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval23 : a 23 = 163 := by
  unfold a
  rw [prime23]
  let s := (Finset.range (2 * 83)).filter (fun p => p.Prime ∧ (2 * 83 - p).Prime)
  have hmem : 163 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 163 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 163 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 163 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 83 := by
      have : x ∈ Finset.range (2 * 83) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval24 : a 24 = 173 := by
  unfold a
  rw [prime24]
  let s := (Finset.range (2 * 89)).filter (fun p => p.Prime ∧ (2 * 89 - p).Prime)
  have hmem : 173 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 173 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 173 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 173 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 89 := by
      have : x ∈ Finset.range (2 * 89) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval25 : a 25 = 191 := by
  unfold a
  rw [prime25]
  let s := (Finset.range (2 * 97)).filter (fun p => p.Prime ∧ (2 * 97 - p).Prime)
  have hmem : 191 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 191 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 191 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 191 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 97 := by
      have : x ∈ Finset.range (2 * 97) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval26 : a 26 = 199 := by
  unfold a
  rw [prime26]
  let s := (Finset.range (2 * 101)).filter (fun p => p.Prime ∧ (2 * 101 - p).Prime)
  have hmem : 199 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 199 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 199 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 199 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 101 := by
      have : x ∈ Finset.range (2 * 101) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval27 : a 27 = 199 := by
  unfold a
  rw [prime27]
  let s := (Finset.range (2 * 103)).filter (fun p => p.Prime ∧ (2 * 103 - p).Prime)
  have hmem : 199 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 199 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 199 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 199 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 103 := by
      have : x ∈ Finset.range (2 * 103) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval28 : a 28 = 211 := by
  unfold a
  rw [prime28]
  let s := (Finset.range (2 * 107)).filter (fun p => p.Prime ∧ (2 * 107 - p).Prime)
  have hmem : 211 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 211 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 211 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 211 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 107 := by
      have : x ∈ Finset.range (2 * 107) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval29 : a 29 = 211 := by
  unfold a
  rw [prime29]
  let s := (Finset.range (2 * 109)).filter (fun p => p.Prime ∧ (2 * 109 - p).Prime)
  have hmem : 211 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 211 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 211 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 211 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 109 := by
      have : x ∈ Finset.range (2 * 109) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval30 : a 30 = 223 := by
  unfold a
  rw [prime30]
  let s := (Finset.range (2 * 113)).filter (fun p => p.Prime ∧ (2 * 113 - p).Prime)
  have hmem : 223 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 223 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 223 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 223 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 113 := by
      have : x ∈ Finset.range (2 * 113) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval31 : a 31 = 251 := by
  unfold a
  rw [prime31]
  let s := (Finset.range (2 * 127)).filter (fun p => p.Prime ∧ (2 * 127 - p).Prime)
  have hmem : 251 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 251 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 251 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 251 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 127 := by
      have : x ∈ Finset.range (2 * 127) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval32 : a 32 = 257 := by
  unfold a
  rw [prime32]
  let s := (Finset.range (2 * 131)).filter (fun p => p.Prime ∧ (2 * 131 - p).Prime)
  have hmem : 257 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 257 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 257 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 257 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 131 := by
      have : x ∈ Finset.range (2 * 131) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval33 : a 33 = 271 := by
  unfold a
  rw [prime33]
  let s := (Finset.range (2 * 137)).filter (fun p => p.Prime ∧ (2 * 137 - p).Prime)
  have hmem : 271 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 271 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 271 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 271 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 137 := by
      have : x ∈ Finset.range (2 * 137) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval34 : a 34 = 271 := by
  unfold a
  rw [prime34]
  let s := (Finset.range (2 * 139)).filter (fun p => p.Prime ∧ (2 * 139 - p).Prime)
  have hmem : 271 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 271 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 271 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 271 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 139 := by
      have : x ∈ Finset.range (2 * 139) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval35 : a 35 = 293 := by
  unfold a
  rw [prime35]
  let s := (Finset.range (2 * 149)).filter (fun p => p.Prime ∧ (2 * 149 - p).Prime)
  have hmem : 293 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 293 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 293 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 293 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 149 := by
      have : x ∈ Finset.range (2 * 149) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval36 : a 36 = 283 := by
  unfold a
  rw [prime36]
  let s := (Finset.range (2 * 151)).filter (fun p => p.Prime ∧ (2 * 151 - p).Prime)
  have hmem : 283 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 283 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 283 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 283 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 151 := by
      have : x ∈ Finset.range (2 * 151) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval37 : a 37 = 311 := by
  unfold a
  rw [prime37]
  let s := (Finset.range (2 * 157)).filter (fun p => p.Prime ∧ (2 * 157 - p).Prime)
  have hmem : 311 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 311 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 311 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 311 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 157 := by
      have : x ∈ Finset.range (2 * 157) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval38 : a 38 = 313 := by
  unfold a
  rw [prime38]
  let s := (Finset.range (2 * 163)).filter (fun p => p.Prime ∧ (2 * 163 - p).Prime)
  have hmem : 313 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 313 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 313 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 313 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 163 := by
      have : x ∈ Finset.range (2 * 163) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval39 : a 39 = 331 := by
  unfold a
  rw [prime39]
  let s := (Finset.range (2 * 167)).filter (fun p => p.Prime ∧ (2 * 167 - p).Prime)
  have hmem : 331 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 331 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 331 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 331 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 167 := by
      have : x ∈ Finset.range (2 * 167) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval40 : a 40 = 317 := by
  unfold a
  rw [prime40]
  let s := (Finset.range (2 * 173)).filter (fun p => p.Prime ∧ (2 * 173 - p).Prime)
  have hmem : 317 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 317 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 317 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 317 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 173 := by
      have : x ∈ Finset.range (2 * 173) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval41 : a 41 = 353 := by
  unfold a
  rw [prime41]
  let s := (Finset.range (2 * 179)).filter (fun p => p.Prime ∧ (2 * 179 - p).Prime)
  have hmem : 353 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 353 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 353 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 353 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 179 := by
      have : x ∈ Finset.range (2 * 179) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval42 : a 42 = 359 := by
  unfold a
  rw [prime42]
  let s := (Finset.range (2 * 181)).filter (fun p => p.Prime ∧ (2 * 181 - p).Prime)
  have hmem : 359 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 359 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 359 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 359 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 181 := by
      have : x ∈ Finset.range (2 * 181) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval43 : a 43 = 379 := by
  unfold a
  rw [prime43]
  let s := (Finset.range (2 * 191)).filter (fun p => p.Prime ∧ (2 * 191 - p).Prime)
  have hmem : 379 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 379 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 379 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 379 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 191 := by
      have : x ∈ Finset.range (2 * 191) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval44 : a 44 = 383 := by
  unfold a
  rw [prime44]
  let s := (Finset.range (2 * 193)).filter (fun p => p.Prime ∧ (2 * 193 - p).Prime)
  have hmem : 383 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 383 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 383 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 383 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 193 := by
      have : x ∈ Finset.range (2 * 193) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval45 : a 45 = 389 := by
  unfold a
  rw [prime45]
  let s := (Finset.range (2 * 197)).filter (fun p => p.Prime ∧ (2 * 197 - p).Prime)
  have hmem : 389 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 389 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 389 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 389 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 197 := by
      have : x ∈ Finset.range (2 * 197) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval46 : a 46 = 379 := by
  unfold a
  rw [prime46]
  let s := (Finset.range (2 * 199)).filter (fun p => p.Prime ∧ (2 * 199 - p).Prime)
  have hmem : 379 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 379 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 379 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 379 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 199 := by
      have : x ∈ Finset.range (2 * 199) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval47 : a 47 = 419 := by
  unfold a
  rw [prime47]
  let s := (Finset.range (2 * 211)).filter (fun p => p.Prime ∧ (2 * 211 - p).Prime)
  have hmem : 419 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 419 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 419 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 419 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 211 := by
      have : x ∈ Finset.range (2 * 211) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval48 : a 48 = 443 := by
  unfold a
  rw [prime48]
  let s := (Finset.range (2 * 223)).filter (fun p => p.Prime ∧ (2 * 223 - p).Prime)
  have hmem : 443 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 443 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 443 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 443 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 223 := by
      have : x ∈ Finset.range (2 * 223) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval49 : a 49 = 449 := by
  unfold a
  rw [prime49]
  let s := (Finset.range (2 * 227)).filter (fun p => p.Prime ∧ (2 * 227 - p).Prime)
  have hmem : 449 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 449 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 449 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 449 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 227 := by
      have : x ∈ Finset.range (2 * 227) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval50 : a 50 = 439 := by
  unfold a
  rw [prime50]
  let s := (Finset.range (2 * 229)).filter (fun p => p.Prime ∧ (2 * 229 - p).Prime)
  have hmem : 439 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 439 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 439 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 439 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 229 := by
      have : x ∈ Finset.range (2 * 229) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval51 : a 51 = 463 := by
  unfold a
  rw [prime51]
  let s := (Finset.range (2 * 233)).filter (fun p => p.Prime ∧ (2 * 233 - p).Prime)
  have hmem : 463 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 463 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 463 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 463 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 233 := by
      have : x ∈ Finset.range (2 * 233) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval52 : a 52 = 467 := by
  unfold a
  rw [prime52]
  let s := (Finset.range (2 * 239)).filter (fun p => p.Prime ∧ (2 * 239 - p).Prime)
  have hmem : 467 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 467 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 467 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 467 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 239 := by
      have : x ∈ Finset.range (2 * 239) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval53 : a 53 = 479 := by
  unfold a
  rw [prime53]
  let s := (Finset.range (2 * 241)).filter (fun p => p.Prime ∧ (2 * 241 - p).Prime)
  have hmem : 479 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 479 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 479 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 479 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 241 := by
      have : x ∈ Finset.range (2 * 241) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval54 : a 54 = 499 := by
  unfold a
  rw [prime54]
  let s := (Finset.range (2 * 251)).filter (fun p => p.Prime ∧ (2 * 251 - p).Prime)
  have hmem : 499 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 499 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 499 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 499 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 251 := by
      have : x ∈ Finset.range (2 * 251) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval55 : a 55 = 509 := by
  unfold a
  rw [prime55]
  let s := (Finset.range (2 * 257)).filter (fun p => p.Prime ∧ (2 * 257 - p).Prime)
  have hmem : 509 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 509 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 509 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 509 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 257 := by
      have : x ∈ Finset.range (2 * 257) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval56 : a 56 = 523 := by
  unfold a
  rw [prime56]
  let s := (Finset.range (2 * 263)).filter (fun p => p.Prime ∧ (2 * 263 - p).Prime)
  have hmem : 523 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 523 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 523 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 523 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 263 := by
      have : x ∈ Finset.range (2 * 263) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval57 : a 57 = 521 := by
  unfold a
  rw [prime57]
  let s := (Finset.range (2 * 269)).filter (fun p => p.Prime ∧ (2 * 269 - p).Prime)
  have hmem : 521 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 521 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 521 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 521 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 269 := by
      have : x ∈ Finset.range (2 * 269) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval58 : a 58 = 523 := by
  unfold a
  rw [prime58]
  let s := (Finset.range (2 * 271)).filter (fun p => p.Prime ∧ (2 * 271 - p).Prime)
  have hmem : 523 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 523 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 523 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 523 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 271 := by
      have : x ∈ Finset.range (2 * 271) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval59 : a 59 = 547 := by
  unfold a
  rw [prime59]
  let s := (Finset.range (2 * 277)).filter (fun p => p.Prime ∧ (2 * 277 - p).Prime)
  have hmem : 547 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 547 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 547 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 547 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 277 := by
      have : x ∈ Finset.range (2 * 277) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval60 : a 60 = 557 := by
  unfold a
  rw [prime60]
  let s := (Finset.range (2 * 281)).filter (fun p => p.Prime ∧ (2 * 281 - p).Prime)
  have hmem : 557 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 557 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 557 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 557 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 281 := by
      have : x ∈ Finset.range (2 * 281) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval61 : a 61 = 563 := by
  unfold a
  rw [prime61]
  let s := (Finset.range (2 * 283)).filter (fun p => p.Prime ∧ (2 * 283 - p).Prime)
  have hmem : 563 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 563 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 563 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 563 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 283 := by
      have : x ∈ Finset.range (2 * 283) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval62 : a 62 = 569 := by
  unfold a
  rw [prime62]
  let s := (Finset.range (2 * 293)).filter (fun p => p.Prime ∧ (2 * 293 - p).Prime)
  have hmem : 569 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 569 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 569 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 569 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 293 := by
      have : x ∈ Finset.range (2 * 293) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval63 : a 63 = 607 := by
  unfold a
  rw [prime63]
  let s := (Finset.range (2 * 307)).filter (fun p => p.Prime ∧ (2 * 307 - p).Prime)
  have hmem : 607 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 607 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 607 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 607 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 307 := by
      have : x ∈ Finset.range (2 * 307) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval64 : a 64 = 619 := by
  unfold a
  rw [prime64]
  let s := (Finset.range (2 * 311)).filter (fun p => p.Prime ∧ (2 * 311 - p).Prime)
  have hmem : 619 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 619 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 619 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 619 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 311 := by
      have : x ∈ Finset.range (2 * 311) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval65 : a 65 = 619 := by
  unfold a
  rw [prime65]
  let s := (Finset.range (2 * 313)).filter (fun p => p.Prime ∧ (2 * 313 - p).Prime)
  have hmem : 619 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 619 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 619 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 619 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 313 := by
      have : x ∈ Finset.range (2 * 313) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval66 : a 66 = 631 := by
  unfold a
  rw [prime66]
  let s := (Finset.range (2 * 317)).filter (fun p => p.Prime ∧ (2 * 317 - p).Prime)
  have hmem : 631 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 631 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 631 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 631 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 317 := by
      have : x ∈ Finset.range (2 * 317) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval67 : a 67 = 659 := by
  unfold a
  rw [prime67]
  let s := (Finset.range (2 * 331)).filter (fun p => p.Prime ∧ (2 * 331 - p).Prime)
  have hmem : 659 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 659 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 659 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 659 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 331 := by
      have : x ∈ Finset.range (2 * 331) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval68 : a 68 = 661 := by
  unfold a
  rw [prime68]
  let s := (Finset.range (2 * 337)).filter (fun p => p.Prime ∧ (2 * 337 - p).Prime)
  have hmem : 661 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 661 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 661 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 661 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 337 := by
      have : x ∈ Finset.range (2 * 337) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval69 : a 69 = 691 := by
  unfold a
  rw [prime69]
  let s := (Finset.range (2 * 347)).filter (fun p => p.Prime ∧ (2 * 347 - p).Prime)
  have hmem : 691 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 691 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 691 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 691 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 347 := by
      have : x ∈ Finset.range (2 * 347) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval70 : a 70 = 691 := by
  unfold a
  rw [prime70]
  let s := (Finset.range (2 * 349)).filter (fun p => p.Prime ∧ (2 * 349 - p).Prime)
  have hmem : 691 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 691 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 691 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 691 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 349 := by
      have : x ∈ Finset.range (2 * 349) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval71 : a 71 = 701 := by
  unfold a
  rw [prime71]
  let s := (Finset.range (2 * 353)).filter (fun p => p.Prime ∧ (2 * 353 - p).Prime)
  have hmem : 701 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 701 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 701 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 701 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 353 := by
      have : x ∈ Finset.range (2 * 353) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval72 : a 72 = 701 := by
  unfold a
  rw [prime72]
  let s := (Finset.range (2 * 359)).filter (fun p => p.Prime ∧ (2 * 359 - p).Prime)
  have hmem : 701 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 701 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 701 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 701 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 359 := by
      have : x ∈ Finset.range (2 * 359) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval73 : a 73 = 727 := by
  unfold a
  rw [prime73]
  let s := (Finset.range (2 * 367)).filter (fun p => p.Prime ∧ (2 * 367 - p).Prime)
  have hmem : 727 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 727 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 727 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 727 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 367 := by
      have : x ∈ Finset.range (2 * 367) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval74 : a 74 = 743 := by
  unfold a
  rw [prime74]
  let s := (Finset.range (2 * 373)).filter (fun p => p.Prime ∧ (2 * 373 - p).Prime)
  have hmem : 743 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 743 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 743 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 743 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 373 := by
      have : x ∈ Finset.range (2 * 373) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval75 : a 75 = 751 := by
  unfold a
  rw [prime75]
  let s := (Finset.range (2 * 379)).filter (fun p => p.Prime ∧ (2 * 379 - p).Prime)
  have hmem : 751 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 751 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 751 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 751 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 379 := by
      have : x ∈ Finset.range (2 * 379) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval76 : a 76 = 761 := by
  unfold a
  rw [prime76]
  let s := (Finset.range (2 * 383)).filter (fun p => p.Prime ∧ (2 * 383 - p).Prime)
  have hmem : 761 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 761 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 761 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 761 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 383 := by
      have : x ∈ Finset.range (2 * 383) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval77 : a 77 = 773 := by
  unfold a
  rw [prime77]
  let s := (Finset.range (2 * 389)).filter (fun p => p.Prime ∧ (2 * 389 - p).Prime)
  have hmem : 773 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 773 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 773 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 773 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 389 := by
      have : x ∈ Finset.range (2 * 389) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval78 : a 78 = 787 := by
  unfold a
  rw [prime78]
  let s := (Finset.range (2 * 397)).filter (fun p => p.Prime ∧ (2 * 397 - p).Prime)
  have hmem : 787 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 787 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 787 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 787 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 397 := by
      have : x ∈ Finset.range (2 * 397) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval79 : a 79 = 797 := by
  unfold a
  rw [prime79]
  let s := (Finset.range (2 * 401)).filter (fun p => p.Prime ∧ (2 * 401 - p).Prime)
  have hmem : 797 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 797 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 797 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 797 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 401 := by
      have : x ∈ Finset.range (2 * 401) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval80 : a 80 = 811 := by
  unfold a
  rw [prime80]
  let s := (Finset.range (2 * 409)).filter (fun p => p.Prime ∧ (2 * 409 - p).Prime)
  have hmem : 811 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 811 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 811 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 811 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 409 := by
      have : x ∈ Finset.range (2 * 409) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval81 : a 81 = 827 := by
  unfold a
  rw [prime81]
  let s := (Finset.range (2 * 419)).filter (fun p => p.Prime ∧ (2 * 419 - p).Prime)
  have hmem : 827 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 827 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 827 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 827 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 419 := by
      have : x ∈ Finset.range (2 * 419) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval82 : a 82 = 839 := by
  unfold a
  rw [prime82]
  let s := (Finset.range (2 * 421)).filter (fun p => p.Prime ∧ (2 * 421 - p).Prime)
  have hmem : 839 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 839 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 839 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 839 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 421 := by
      have : x ∈ Finset.range (2 * 421) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval83 : a 83 = 859 := by
  unfold a
  rw [prime83]
  let s := (Finset.range (2 * 431)).filter (fun p => p.Prime ∧ (2 * 431 - p).Prime)
  have hmem : 859 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 859 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 859 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 859 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 431 := by
      have : x ∈ Finset.range (2 * 431) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval84 : a 84 = 863 := by
  unfold a
  rw [prime84]
  let s := (Finset.range (2 * 433)).filter (fun p => p.Prime ∧ (2 * 433 - p).Prime)
  have hmem : 863 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 863 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 863 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 863 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 433 := by
      have : x ∈ Finset.range (2 * 433) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval85 : a 85 = 859 := by
  unfold a
  rw [prime85]
  let s := (Finset.range (2 * 439)).filter (fun p => p.Prime ∧ (2 * 439 - p).Prime)
  have hmem : 859 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 859 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 859 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 859 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 439 := by
      have : x ∈ Finset.range (2 * 439) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval86 : a 86 = 883 := by
  unfold a
  rw [prime86]
  let s := (Finset.range (2 * 443)).filter (fun p => p.Prime ∧ (2 * 443 - p).Prime)
  have hmem : 883 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 883 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 883 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 883 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 443 := by
      have : x ∈ Finset.range (2 * 443) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval87 : a 87 = 887 := by
  unfold a
  rw [prime87]
  let s := (Finset.range (2 * 449)).filter (fun p => p.Prime ∧ (2 * 449 - p).Prime)
  have hmem : 887 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 887 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 887 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 887 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 449 := by
      have : x ∈ Finset.range (2 * 449) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval88 : a 88 = 911 := by
  unfold a
  rw [prime88]
  let s := (Finset.range (2 * 457)).filter (fun p => p.Prime ∧ (2 * 457 - p).Prime)
  have hmem : 911 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 911 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 911 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 911 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 457 := by
      have : x ∈ Finset.range (2 * 457) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval89 : a 89 = 919 := by
  unfold a
  rw [prime89]
  let s := (Finset.range (2 * 461)).filter (fun p => p.Prime ∧ (2 * 461 - p).Prime)
  have hmem : 919 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 919 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 919 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 919 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 461 := by
      have : x ∈ Finset.range (2 * 461) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval90 : a 90 = 919 := by
  unfold a
  rw [prime90]
  let s := (Finset.range (2 * 463)).filter (fun p => p.Prime ∧ (2 * 463 - p).Prime)
  have hmem : 919 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 919 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 919 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 919 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 463 := by
      have : x ∈ Finset.range (2 * 463) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval91 : a 91 = 929 := by
  unfold a
  rw [prime91]
  let s := (Finset.range (2 * 467)).filter (fun p => p.Prime ∧ (2 * 467 - p).Prime)
  have hmem : 929 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 929 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 929 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 929 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 467 := by
      have : x ∈ Finset.range (2 * 467) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval92 : a 92 = 953 := by
  unfold a
  rw [prime92]
  let s := (Finset.range (2 * 479)).filter (fun p => p.Prime ∧ (2 * 479 - p).Prime)
  have hmem : 953 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 953 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 953 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 953 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 479 := by
      have : x ∈ Finset.range (2 * 479) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval93 : a 93 = 971 := by
  unfold a
  rw [prime93]
  let s := (Finset.range (2 * 487)).filter (fun p => p.Prime ∧ (2 * 487 - p).Prime)
  have hmem : 971 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 971 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 971 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 971 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 487 := by
      have : x ∈ Finset.range (2 * 487) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval94 : a 94 = 977 := by
  unfold a
  rw [prime94]
  let s := (Finset.range (2 * 491)).filter (fun p => p.Prime ∧ (2 * 491 - p).Prime)
  have hmem : 977 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 977 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 977 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 977 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 491 := by
      have : x ∈ Finset.range (2 * 491) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval95 : a 95 = 991 := by
  unfold a
  rw [prime95]
  let s := (Finset.range (2 * 499)).filter (fun p => p.Prime ∧ (2 * 499 - p).Prime)
  have hmem : 991 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 991 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 991 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 991 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 499 := by
      have : x ∈ Finset.range (2 * 499) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval96 : a 96 = 983 := by
  unfold a
  rw [prime96]
  let s := (Finset.range (2 * 503)).filter (fun p => p.Prime ∧ (2 * 503 - p).Prime)
  have hmem : 983 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 983 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 983 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 983 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 503 := by
      have : x ∈ Finset.range (2 * 503) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval97 : a 97 = 1013 := by
  unfold a
  rw [prime97]
  let s := (Finset.range (2 * 509)).filter (fun p => p.Prime ∧ (2 * 509 - p).Prime)
  have hmem : 1013 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 1013 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 1013 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 1013 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 509 := by
      have : x ∈ Finset.range (2 * 509) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval98 : a 98 = 1039 := by
  unfold a
  rw [prime98]
  let s := (Finset.range (2 * 521)).filter (fun p => p.Prime ∧ (2 * 521 - p).Prime)
  have hmem : 1039 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 1039 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 1039 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 1039 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 521 := by
      have : x ∈ Finset.range (2 * 521) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval99 : a 99 = 1039 := by
  unfold a
  rw [prime99]
  let s := (Finset.range (2 * 523)).filter (fun p => p.Prime ∧ (2 * 523 - p).Prime)
  have hmem : 1039 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 1039 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 1039 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 1039 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 523 := by
      have : x ∈ Finset.range (2 * 523) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

set_option maxRecDepth 20000 in
@[simp] theorem aval100 : a 100 = 1069 := by
  unfold a
  rw [prime100]
  let s := (Finset.range (2 * 541)).filter (fun p => p.Prime ∧ (2 * 541 - p).Prime)
  have hmem : 1069 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hle : 1069 ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hsle : s.sup id ≤ 1069 := by
    rw [Finset.sup_le_iff]
    intro x hx
    by_contra hnot
    have hgt : 1069 < x := Nat.lt_of_not_ge hnot
    have hlt : x < 2 * 541 := by
      have : x ∈ Finset.range (2 * 541) := (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mp this
    interval_cases x <;>
      (have hparts := (Finset.mem_filter.mp hx).2; norm_num at hparts)
  exact le_antisymm hsle hle

end A092940H1

open A092940H1

theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n hn1 hn100
  interval_cases n <;> simp
