import OMAReductions.R_oeis_a236358_R1

-- Step oeis-a236358.R1.H1: hypothesis H1 of reduction oeis-a236358.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 26 < n → n ≤ 1000 → 0 < a n

-- Finite range of Zhi-Wei Sun's A236358, formalized by @JeremyDevs.
-- @goldjoshua81-dev supplied the reduction and previously computed this range.
namespace OMA.S_oeis_a236358

private theorem from_witness {n k u v : ℕ} (hk : 0 < k ∧ k < n)
    (hu : k.totient = u) (hv : (n-k).totient = v) (hd : 12 ∣ 6*u+v)
    (hp : (2*3^((6*u+v)/12)+1).Prime) : 0 < a n := by
  classical
  have hf : {t : ℕ | P n t}.Finite := by
    apply (Set.finite_Iio n).subset
    intro t ht
    exact ht.2.1
  apply (Set.ncard_pos hf).mpr
  refine ⟨k, hk.1, hk.2, ?_, ?_⟩
  · simpa only [hu,hv] using hd
  · simpa only [hu,hv] using hp

private theorem family (m : ℕ) (g : ZMod (2 * 3^m + 1))
    (full : g^(2*3^m) = 1) (two : g^((2*3^m)/2) ≠ 1) (three : g^((2*3^m)/3) ≠ 1) :
    Nat.Prime (2*3^m+1) := by
  apply lucas_primality _ g (by simpa using full)
  intro q hq hd
  have hd' : q ∣ 2 * 3^m := by simpa using hd
  rcases hq.dvd_mul.mp hd' with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    simpa using two
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    simpa using three

private theorem doublePow {R : Type*} [Monoid R] {a x : R} {e : ℕ} (h : a^e = x) :
    a^(e+e) = x*x := by rw [pow_add,h]

private theorem doublePowOne {R : Type*} [Monoid R] {a x : R} {e : ℕ} (h : a^e = x) :
    a^(e+e+1) = x*x*a := by rw [pow_succ,pow_add,h]

set_option maxRecDepth 2048 in
private theorem prime_2 : Nat.Prime (2*3^2+1) := by
  have h1 : (2 : ZMod 19)^1 = 2 := pow_one _
  have h2 : (2 : ZMod 19)^2 = 4 := (doublePow (a := (2 : ZMod 19)) (e := 1) (x := 2) h1).trans (by decide)
  have h3 : (2 : ZMod 19)^3 = 8 := (doublePowOne (a := (2 : ZMod 19)) (e := 1) (x := 2) h1).trans (by decide)
  have h4 : (2 : ZMod 19)^4 = 16 := (doublePow (a := (2 : ZMod 19)) (e := 2) (x := 4) h2).trans (by decide)
  have h6 : (2 : ZMod 19)^6 = 7 := (doublePow (a := (2 : ZMod 19)) (e := 3) (x := 8) h3).trans (by decide)
  have h9 : (2 : ZMod 19)^9 = 18 := (doublePowOne (a := (2 : ZMod 19)) (e := 4) (x := 16) h4).trans (by decide)
  have h18 : (2 : ZMod 19)^18 = 1 := (doublePow (a := (2 : ZMod 19)) (e := 9) (x := 18) h9).trans (by decide)
  apply family 2 2
  · exact h18
  · change (2 : ZMod 19)^9 ≠ 1
    rw [h9]
    decide
  · change (2 : ZMod 19)^6 ≠ 1
    rw [h6]
    decide

set_option maxRecDepth 2048 in
private theorem prime_4 : Nat.Prime (2*3^4+1) := by
  have h1 : (2 : ZMod 163)^1 = 2 := pow_one _
  have h2 : (2 : ZMod 163)^2 = 4 := (doublePow (a := (2 : ZMod 163)) (e := 1) (x := 2) h1).trans (by decide)
  have h3 : (2 : ZMod 163)^3 = 8 := (doublePowOne (a := (2 : ZMod 163)) (e := 1) (x := 2) h1).trans (by decide)
  have h5 : (2 : ZMod 163)^5 = 32 := (doublePowOne (a := (2 : ZMod 163)) (e := 2) (x := 4) h2).trans (by decide)
  have h6 : (2 : ZMod 163)^6 = 64 := (doublePow (a := (2 : ZMod 163)) (e := 3) (x := 8) h3).trans (by decide)
  have h10 : (2 : ZMod 163)^10 = 46 := (doublePow (a := (2 : ZMod 163)) (e := 5) (x := 32) h5).trans (by decide)
  have h13 : (2 : ZMod 163)^13 = 42 := (doublePowOne (a := (2 : ZMod 163)) (e := 6) (x := 64) h6).trans (by decide)
  have h20 : (2 : ZMod 163)^20 = 160 := (doublePow (a := (2 : ZMod 163)) (e := 10) (x := 46) h10).trans (by decide)
  have h27 : (2 : ZMod 163)^27 = 105 := (doublePowOne (a := (2 : ZMod 163)) (e := 13) (x := 42) h13).trans (by decide)
  have h40 : (2 : ZMod 163)^40 = 9 := (doublePow (a := (2 : ZMod 163)) (e := 20) (x := 160) h20).trans (by decide)
  have h54 : (2 : ZMod 163)^54 = 104 := (doublePow (a := (2 : ZMod 163)) (e := 27) (x := 105) h27).trans (by decide)
  have h81 : (2 : ZMod 163)^81 = 162 := (doublePowOne (a := (2 : ZMod 163)) (e := 40) (x := 9) h40).trans (by decide)
  have h162 : (2 : ZMod 163)^162 = 1 := (doublePow (a := (2 : ZMod 163)) (e := 81) (x := 162) h81).trans (by decide)
  apply family 4 2
  · exact h162
  · change (2 : ZMod 163)^81 ≠ 1
    rw [h81]
    decide
  · change (2 : ZMod 163)^54 ≠ 1
    rw [h54]
    decide

set_option maxRecDepth 2048 in
private theorem prime_5 : Nat.Prime (2*3^5+1) := by
  have h1 : (3 : ZMod 487)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 487)^2 = 9 := (doublePow (a := (3 : ZMod 487)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 487)^3 = 27 := (doublePowOne (a := (3 : ZMod 487)) (e := 1) (x := 3) h1).trans (by decide)
  have h5 : (3 : ZMod 487)^5 = 243 := (doublePowOne (a := (3 : ZMod 487)) (e := 2) (x := 9) h2).trans (by decide)
  have h7 : (3 : ZMod 487)^7 = 239 := (doublePowOne (a := (3 : ZMod 487)) (e := 3) (x := 27) h3).trans (by decide)
  have h10 : (3 : ZMod 487)^10 = 122 := (doublePow (a := (3 : ZMod 487)) (e := 5) (x := 243) h5).trans (by decide)
  have h15 : (3 : ZMod 487)^15 = 426 := (doublePowOne (a := (3 : ZMod 487)) (e := 7) (x := 239) h7).trans (by decide)
  have h20 : (3 : ZMod 487)^20 = 274 := (doublePow (a := (3 : ZMod 487)) (e := 10) (x := 122) h10).trans (by decide)
  have h30 : (3 : ZMod 487)^30 = 312 := (doublePow (a := (3 : ZMod 487)) (e := 15) (x := 426) h15).trans (by decide)
  have h40 : (3 : ZMod 487)^40 = 78 := (doublePow (a := (3 : ZMod 487)) (e := 20) (x := 274) h20).trans (by decide)
  have h60 : (3 : ZMod 487)^60 = 431 := (doublePow (a := (3 : ZMod 487)) (e := 30) (x := 312) h30).trans (by decide)
  have h81 : (3 : ZMod 487)^81 = 233 := (doublePowOne (a := (3 : ZMod 487)) (e := 40) (x := 78) h40).trans (by decide)
  have h121 : (3 : ZMod 487)^121 = 155 := (doublePowOne (a := (3 : ZMod 487)) (e := 60) (x := 431) h60).trans (by decide)
  have h162 : (3 : ZMod 487)^162 = 232 := (doublePow (a := (3 : ZMod 487)) (e := 81) (x := 233) h81).trans (by decide)
  have h243 : (3 : ZMod 487)^243 = 486 := (doublePowOne (a := (3 : ZMod 487)) (e := 121) (x := 155) h121).trans (by decide)
  have h486 : (3 : ZMod 487)^486 = 1 := (doublePow (a := (3 : ZMod 487)) (e := 243) (x := 486) h243).trans (by decide)
  apply family 5 3
  · exact h486
  · change (3 : ZMod 487)^243 ≠ 1
    rw [h243]
    decide
  · change (3 : ZMod 487)^162 ≠ 1
    rw [h162]
    decide

set_option maxRecDepth 2048 in
private theorem prime_6 : Nat.Prime (2*3^6+1) := by
  have h1 : (3 : ZMod 1459)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 1459)^2 = 9 := (doublePow (a := (3 : ZMod 1459)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 1459)^3 = 27 := (doublePowOne (a := (3 : ZMod 1459)) (e := 1) (x := 3) h1).trans (by decide)
  have h5 : (3 : ZMod 1459)^5 = 243 := (doublePowOne (a := (3 : ZMod 1459)) (e := 2) (x := 9) h2).trans (by decide)
  have h7 : (3 : ZMod 1459)^7 = 728 := (doublePowOne (a := (3 : ZMod 1459)) (e := 3) (x := 27) h3).trans (by decide)
  have h11 : (3 : ZMod 1459)^11 = 608 := (doublePowOne (a := (3 : ZMod 1459)) (e := 5) (x := 243) h5).trans (by decide)
  have h15 : (3 : ZMod 1459)^15 = 1101 := (doublePowOne (a := (3 : ZMod 1459)) (e := 7) (x := 728) h7).trans (by decide)
  have h22 : (3 : ZMod 1459)^22 = 537 := (doublePow (a := (3 : ZMod 1459)) (e := 11) (x := 608) h11).trans (by decide)
  have h30 : (3 : ZMod 1459)^30 = 1231 := (doublePow (a := (3 : ZMod 1459)) (e := 15) (x := 1101) h15).trans (by decide)
  have h45 : (3 : ZMod 1459)^45 = 1379 := (doublePowOne (a := (3 : ZMod 1459)) (e := 22) (x := 537) h22).trans (by decide)
  have h60 : (3 : ZMod 1459)^60 = 919 := (doublePow (a := (3 : ZMod 1459)) (e := 30) (x := 1231) h30).trans (by decide)
  have h91 : (3 : ZMod 1459)^91 = 233 := (doublePowOne (a := (3 : ZMod 1459)) (e := 45) (x := 1379) h45).trans (by decide)
  have h121 : (3 : ZMod 1459)^121 = 859 := (doublePowOne (a := (3 : ZMod 1459)) (e := 60) (x := 919) h60).trans (by decide)
  have h182 : (3 : ZMod 1459)^182 = 306 := (doublePow (a := (3 : ZMod 1459)) (e := 91) (x := 233) h91).trans (by decide)
  have h243 : (3 : ZMod 1459)^243 = 340 := (doublePowOne (a := (3 : ZMod 1459)) (e := 121) (x := 859) h121).trans (by decide)
  have h364 : (3 : ZMod 1459)^364 = 260 := (doublePow (a := (3 : ZMod 1459)) (e := 182) (x := 306) h182).trans (by decide)
  have h486 : (3 : ZMod 1459)^486 = 339 := (doublePow (a := (3 : ZMod 1459)) (e := 243) (x := 340) h243).trans (by decide)
  have h729 : (3 : ZMod 1459)^729 = 1458 := (doublePowOne (a := (3 : ZMod 1459)) (e := 364) (x := 260) h364).trans (by decide)
  have h1458 : (3 : ZMod 1459)^1458 = 1 := (doublePow (a := (3 : ZMod 1459)) (e := 729) (x := 1458) h729).trans (by decide)
  apply family 6 3
  · exact h1458
  · change (3 : ZMod 1459)^729 ≠ 1
    rw [h729]
    decide
  · change (3 : ZMod 1459)^486 ≠ 1
    rw [h486]
    decide

set_option maxRecDepth 2048 in
private theorem prime_9 : Nat.Prime (2*3^9+1) := by
  have h1 : (3 : ZMod 39367)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 39367)^2 = 9 := (doublePow (a := (3 : ZMod 39367)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 39367)^3 = 27 := (doublePowOne (a := (3 : ZMod 39367)) (e := 1) (x := 3) h1).trans (by decide)
  have h4 : (3 : ZMod 39367)^4 = 81 := (doublePow (a := (3 : ZMod 39367)) (e := 2) (x := 9) h2).trans (by decide)
  have h6 : (3 : ZMod 39367)^6 = 729 := (doublePow (a := (3 : ZMod 39367)) (e := 3) (x := 27) h3).trans (by decide)
  have h9 : (3 : ZMod 39367)^9 = 19683 := (doublePowOne (a := (3 : ZMod 39367)) (e := 4) (x := 81) h4).trans (by decide)
  have h12 : (3 : ZMod 39367)^12 = 19670 := (doublePow (a := (3 : ZMod 39367)) (e := 6) (x := 729) h6).trans (by decide)
  have h19 : (3 : ZMod 39367)^19 = 29526 := (doublePowOne (a := (3 : ZMod 39367)) (e := 9) (x := 19683) h9).trans (by decide)
  have h25 : (3 : ZMod 39367)^25 = 30072 := (doublePowOne (a := (3 : ZMod 39367)) (e := 12) (x := 19670) h12).trans (by decide)
  have h38 : (3 : ZMod 39367)^38 = 2461 := (doublePow (a := (3 : ZMod 39367)) (e := 19) (x := 29526) h19).trans (by decide)
  have h51 : (3 : ZMod 39367)^51 = 38114 := (doublePowOne (a := (3 : ZMod 39367)) (e := 25) (x := 30072) h25).trans (by decide)
  have h76 : (3 : ZMod 39367)^76 = 33370 := (doublePow (a := (3 : ZMod 39367)) (e := 38) (x := 2461) h38).trans (by decide)
  have h102 : (3 : ZMod 39367)^102 = 34696 := (doublePow (a := (3 : ZMod 39367)) (e := 51) (x := 38114) h51).trans (by decide)
  have h153 : (3 : ZMod 39367)^153 = 26447 := (doublePowOne (a := (3 : ZMod 39367)) (e := 76) (x := 33370) h76).trans (by decide)
  have h205 : (3 : ZMod 39367)^205 = 26769 := (doublePowOne (a := (3 : ZMod 39367)) (e := 102) (x := 34696) h102).trans (by decide)
  have h307 : (3 : ZMod 39367)^307 = 30960 := (doublePowOne (a := (3 : ZMod 39367)) (e := 153) (x := 26447) h153).trans (by decide)
  have h410 : (3 : ZMod 39367)^410 = 21227 := (doublePow (a := (3 : ZMod 39367)) (e := 205) (x := 26769) h205).trans (by decide)
  have h615 : (3 : ZMod 39367)^615 = 2285 := (doublePowOne (a := (3 : ZMod 39367)) (e := 307) (x := 30960) h307).trans (by decide)
  have h820 : (3 : ZMod 39367)^820 = 30214 := (doublePow (a := (3 : ZMod 39367)) (e := 410) (x := 21227) h410).trans (by decide)
  have h1230 : (3 : ZMod 39367)^1230 = 24781 := (doublePow (a := (3 : ZMod 39367)) (e := 615) (x := 2285) h615).trans (by decide)
  have h1640 : (3 : ZMod 39367)^1640 = 4433 := (doublePow (a := (3 : ZMod 39367)) (e := 820) (x := 30214) h820).trans (by decide)
  have h2460 : (3 : ZMod 39367)^2460 = 12128 := (doublePow (a := (3 : ZMod 39367)) (e := 1230) (x := 24781) h1230).trans (by decide)
  have h3280 : (3 : ZMod 39367)^3280 = 7356 := (doublePow (a := (3 : ZMod 39367)) (e := 1640) (x := 4433) h1640).trans (by decide)
  have h4920 : (3 : ZMod 39367)^4920 = 13272 := (doublePow (a := (3 : ZMod 39367)) (e := 2460) (x := 12128) h2460).trans (by decide)
  have h6561 : (3 : ZMod 39367)^6561 = 22067 := (doublePowOne (a := (3 : ZMod 39367)) (e := 3280) (x := 7356) h3280).trans (by decide)
  have h9841 : (3 : ZMod 39367)^9841 = 14711 := (doublePowOne (a := (3 : ZMod 39367)) (e := 4920) (x := 13272) h4920).trans (by decide)
  have h13122 : (3 : ZMod 39367)^13122 = 22066 := (doublePow (a := (3 : ZMod 39367)) (e := 6561) (x := 22067) h6561).trans (by decide)
  have h19683 : (3 : ZMod 39367)^19683 = 39366 := (doublePowOne (a := (3 : ZMod 39367)) (e := 9841) (x := 14711) h9841).trans (by decide)
  have h39366 : (3 : ZMod 39367)^39366 = 1 := (doublePow (a := (3 : ZMod 39367)) (e := 19683) (x := 39366) h19683).trans (by decide)
  apply family 9 3
  · exact h39366
  · change (3 : ZMod 39367)^19683 ≠ 1
    rw [h19683]
    decide
  · change (3 : ZMod 39367)^13122 ≠ 1
    rw [h13122]
    decide

set_option maxRecDepth 2048 in
private theorem prime_16 : Nat.Prime (2*3^16+1) := by
  have h1 : (2 : ZMod 86093443)^1 = 2 := pow_one _
  have h2 : (2 : ZMod 86093443)^2 = 4 := (doublePow (a := (2 : ZMod 86093443)) (e := 1) (x := 2) h1).trans (by decide)
  have h3 : (2 : ZMod 86093443)^3 = 8 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 1) (x := 2) h1).trans (by decide)
  have h5 : (2 : ZMod 86093443)^5 = 32 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 2) (x := 4) h2).trans (by decide)
  have h6 : (2 : ZMod 86093443)^6 = 64 := (doublePow (a := (2 : ZMod 86093443)) (e := 3) (x := 8) h3).trans (by decide)
  have h10 : (2 : ZMod 86093443)^10 = 1024 := (doublePow (a := (2 : ZMod 86093443)) (e := 5) (x := 32) h5).trans (by decide)
  have h13 : (2 : ZMod 86093443)^13 = 8192 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 6) (x := 64) h6).trans (by decide)
  have h20 : (2 : ZMod 86093443)^20 = 1048576 := (doublePow (a := (2 : ZMod 86093443)) (e := 10) (x := 1024) h10).trans (by decide)
  have h27 : (2 : ZMod 86093443)^27 = 48124285 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 13) (x := 8192) h13).trans (by decide)
  have h41 : (2 : ZMod 86093443)^41 = 24534446 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 20) (x := 1048576) h20).trans (by decide)
  have h54 : (2 : ZMod 86093443)^54 = 44085670 := (doublePow (a := (2 : ZMod 86093443)) (e := 27) (x := 48124285) h27).trans (by decide)
  have h82 : (2 : ZMod 86093443)^82 = 31664474 := (doublePow (a := (2 : ZMod 86093443)) (e := 41) (x := 24534446) h41).trans (by decide)
  have h109 : (2 : ZMod 86093443)^109 = 77934801 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 54) (x := 44085670) h54).trans (by decide)
  have h164 : (2 : ZMod 86093443)^164 = 14312142 := (doublePow (a := (2 : ZMod 86093443)) (e := 82) (x := 31664474) h82).trans (by decide)
  have h218 : (2 : ZMod 86093443)^218 = 35548385 := (doublePow (a := (2 : ZMod 86093443)) (e := 109) (x := 77934801) h109).trans (by decide)
  have h328 : (2 : ZMod 86093443)^328 = 14837629 := (doublePow (a := (2 : ZMod 86093443)) (e := 164) (x := 14312142) h164).trans (by decide)
  have h437 : (2 : ZMod 86093443)^437 = 53941166 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 218) (x := 35548385) h218).trans (by decide)
  have h656 : (2 : ZMod 86093443)^656 = 9079103 := (doublePow (a := (2 : ZMod 86093443)) (e := 328) (x := 14837629) h328).trans (by decide)
  have h875 : (2 : ZMod 86093443)^875 = 10812966 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 437) (x := 53941166) h437).trans (by decide)
  have h1313 : (2 : ZMod 86093443)^1313 = 60755404 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 656) (x := 9079103) h656).trans (by decide)
  have h1751 : (2 : ZMod 86093443)^1751 = 659380 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 875) (x := 10812966) h875).trans (by decide)
  have h2627 : (2 : ZMod 86093443)^2627 = 50078070 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 1313) (x := 60755404) h1313).trans (by decide)
  have h3503 : (2 : ZMod 86093443)^3503 = 20194500 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 1751) (x := 659380) h1751).trans (by decide)
  have h5254 : (2 : ZMod 86093443)^5254 = 34861519 := (doublePow (a := (2 : ZMod 86093443)) (e := 2627) (x := 50078070) h2627).trans (by decide)
  have h7006 : (2 : ZMod 86093443)^7006 = 78234440 := (doublePow (a := (2 : ZMod 86093443)) (e := 3503) (x := 20194500) h3503).trans (by decide)
  have h10509 : (2 : ZMod 86093443)^10509 = 63134521 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 5254) (x := 34861519) h5254).trans (by decide)
  have h14012 : (2 : ZMod 86093443)^14012 = 61678594 := (doublePow (a := (2 : ZMod 86093443)) (e := 7006) (x := 78234440) h7006).trans (by decide)
  have h21018 : (2 : ZMod 86093443)^21018 = 1214890 := (doublePow (a := (2 : ZMod 86093443)) (e := 10509) (x := 63134521) h10509).trans (by decide)
  have h28025 : (2 : ZMod 86093443)^28025 = 49534946 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 14012) (x := 61678594) h14012).trans (by decide)
  have h42037 : (2 : ZMod 86093443)^42037 = 29544059 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 21018) (x := 1214890) h21018).trans (by decide)
  have h56050 : (2 : ZMod 86093443)^56050 = 53955494 := (doublePow (a := (2 : ZMod 86093443)) (e := 28025) (x := 49534946) h28025).trans (by decide)
  have h84075 : (2 : ZMod 86093443)^84075 = 47817728 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 42037) (x := 29544059) h42037).trans (by decide)
  have h112100 : (2 : ZMod 86093443)^112100 = 54888455 := (doublePow (a := (2 : ZMod 86093443)) (e := 56050) (x := 53955494) h56050).trans (by decide)
  have h168151 : (2 : ZMod 86093443)^168151 = 41742608 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 84075) (x := 47817728) h84075).trans (by decide)
  have h224201 : (2 : ZMod 86093443)^224201 = 82839331 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 112100) (x := 54888455) h112100).trans (by decide)
  have h336302 : (2 : ZMod 86093443)^336302 = 43671221 := (doublePow (a := (2 : ZMod 86093443)) (e := 168151) (x := 41742608) h168151).trans (by decide)
  have h448403 : (2 : ZMod 86093443)^448403 = 19399746 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 224201) (x := 82839331) h224201).trans (by decide)
  have h672605 : (2 : ZMod 86093443)^672605 = 35704142 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 336302) (x := 43671221) h336302).trans (by decide)
  have h896806 : (2 : ZMod 86093443)^896806 = 62826114 := (doublePow (a := (2 : ZMod 86093443)) (e := 448403) (x := 19399746) h448403).trans (by decide)
  have h1345210 : (2 : ZMod 86093443)^1345210 = 59361721 := (doublePow (a := (2 : ZMod 86093443)) (e := 672605) (x := 35704142) h672605).trans (by decide)
  have h1793613 : (2 : ZMod 86093443)^1793613 = 58200696 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 896806) (x := 62826114) h896806).trans (by decide)
  have h2690420 : (2 : ZMod 86093443)^2690420 = 86093440 := (doublePow (a := (2 : ZMod 86093443)) (e := 1345210) (x := 59361721) h1345210).trans (by decide)
  have h3587226 : (2 : ZMod 86093443)^3587226 = 69801987 := (doublePow (a := (2 : ZMod 86093443)) (e := 1793613) (x := 58200696) h1793613).trans (by decide)
  have h5380840 : (2 : ZMod 86093443)^5380840 = 9 := (doublePow (a := (2 : ZMod 86093443)) (e := 2690420) (x := 86093440) h2690420).trans (by decide)
  have h7174453 : (2 : ZMod 86093443)^7174453 = 7245606 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 3587226) (x := 69801987) h3587226).trans (by decide)
  have h10761680 : (2 : ZMod 86093443)^10761680 = 81 := (doublePow (a := (2 : ZMod 86093443)) (e := 5380840) (x := 9) h5380840).trans (by decide)
  have h14348907 : (2 : ZMod 86093443)^14348907 = 29680861 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 7174453) (x := 7245606) h7174453).trans (by decide)
  have h21523360 : (2 : ZMod 86093443)^21523360 = 6561 := (doublePow (a := (2 : ZMod 86093443)) (e := 10761680) (x := 81) h10761680).trans (by decide)
  have h28697814 : (2 : ZMod 86093443)^28697814 = 29680860 := (doublePow (a := (2 : ZMod 86093443)) (e := 14348907) (x := 29680861) h14348907).trans (by decide)
  have h43046721 : (2 : ZMod 86093443)^43046721 = 86093442 := (doublePowOne (a := (2 : ZMod 86093443)) (e := 21523360) (x := 6561) h21523360).trans (by decide)
  have h86093442 : (2 : ZMod 86093443)^86093442 = 1 := (doublePow (a := (2 : ZMod 86093443)) (e := 43046721) (x := 86093442) h43046721).trans (by decide)
  apply family 16 2
  · exact h86093442
  · change (2 : ZMod 86093443)^43046721 ≠ 1
    rw [h43046721]
    decide
  · change (2 : ZMod 86093443)^28697814 ≠ 1
    rw [h28697814]
    decide

set_option maxRecDepth 2048 in
private theorem prime_17 : Nat.Prime (2*3^17+1) := by
  have h1 : (5 : ZMod 258280327)^1 = 5 := pow_one _
  have h2 : (5 : ZMod 258280327)^2 = 25 := (doublePow (a := (5 : ZMod 258280327)) (e := 1) (x := 5) h1).trans (by decide)
  have h3 : (5 : ZMod 258280327)^3 = 125 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 1) (x := 5) h1).trans (by decide)
  have h5 : (5 : ZMod 258280327)^5 = 3125 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 2) (x := 25) h2).trans (by decide)
  have h7 : (5 : ZMod 258280327)^7 = 78125 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 3) (x := 125) h3).trans (by decide)
  have h10 : (5 : ZMod 258280327)^10 = 9765625 := (doublePow (a := (5 : ZMod 258280327)) (e := 5) (x := 3125) h5).trans (by decide)
  have h15 : (5 : ZMod 258280327)^15 = 40499539 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 7) (x := 78125) h7).trans (by decide)
  have h20 : (5 : ZMod 258280327)^20 = 3699145 := (doublePow (a := (5 : ZMod 258280327)) (e := 10) (x := 9765625) h10).trans (by decide)
  have h30 : (5 : ZMod 258280327)^30 = 84954770 := (doublePow (a := (5 : ZMod 258280327)) (e := 15) (x := 40499539) h15).trans (by decide)
  have h41 : (5 : ZMod 258280327)^41 = 168313152 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 20) (x := 3699145) h20).trans (by decide)
  have h61 : (5 : ZMod 258280327)^61 = 65903608 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 30) (x := 84954770) h30).trans (by decide)
  have h82 : (5 : ZMod 258280327)^82 = 119543498 := (doublePow (a := (5 : ZMod 258280327)) (e := 41) (x := 168313152) h41).trans (by decide)
  have h123 : (5 : ZMod 258280327)^123 = 112612659 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 61) (x := 65903608) h61).trans (by decide)
  have h164 : (5 : ZMod 258280327)^164 = 3969274 := (doublePow (a := (5 : ZMod 258280327)) (e := 82) (x := 119543498) h82).trans (by decide)
  have h246 : (5 : ZMod 258280327)^246 = 162611094 := (doublePow (a := (5 : ZMod 258280327)) (e := 123) (x := 112612659) h123).trans (by decide)
  have h328 : (5 : ZMod 258280327)^328 = 36140076 := (doublePow (a := (5 : ZMod 258280327)) (e := 164) (x := 3969274) h164).trans (by decide)
  have h492 : (5 : ZMod 258280327)^492 = 195568043 := (doublePow (a := (5 : ZMod 258280327)) (e := 246) (x := 162611094) h246).trans (by decide)
  have h656 : (5 : ZMod 258280327)^656 = 75830320 := (doublePow (a := (5 : ZMod 258280327)) (e := 328) (x := 36140076) h328).trans (by decide)
  have h985 : (5 : ZMod 258280327)^985 = 13923459 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 492) (x := 195568043) h492).trans (by decide)
  have h1313 : (5 : ZMod 258280327)^1313 = 219365134 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 656) (x := 75830320) h656).trans (by decide)
  have h1970 : (5 : ZMod 258280327)^1970 = 79881751 := (doublePow (a := (5 : ZMod 258280327)) (e := 985) (x := 13923459) h985).trans (by decide)
  have h2627 : (5 : ZMod 258280327)^2627 = 17291854 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 1313) (x := 219365134) h1313).trans (by decide)
  have h3941 : (5 : ZMod 258280327)^3941 = 157371167 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 1970) (x := 79881751) h1970).trans (by decide)
  have h5254 : (5 : ZMod 258280327)^5254 = 179553340 := (doublePow (a := (5 : ZMod 258280327)) (e := 2627) (x := 17291854) h2627).trans (by decide)
  have h7882 : (5 : ZMod 258280327)^7882 = 71025536 := (doublePow (a := (5 : ZMod 258280327)) (e := 3941) (x := 157371167) h3941).trans (by decide)
  have h10509 : (5 : ZMod 258280327)^10509 = 210448059 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 5254) (x := 179553340) h5254).trans (by decide)
  have h15764 : (5 : ZMod 258280327)^15764 = 20655731 := (doublePow (a := (5 : ZMod 258280327)) (e := 7882) (x := 71025536) h7882).trans (by decide)
  have h21018 : (5 : ZMod 258280327)^21018 = 208238416 := (doublePow (a := (5 : ZMod 258280327)) (e := 10509) (x := 210448059) h10509).trans (by decide)
  have h31528 : (5 : ZMod 258280327)^31528 = 10525540 := (doublePow (a := (5 : ZMod 258280327)) (e := 15764) (x := 20655731) h15764).trans (by decide)
  have h42037 : (5 : ZMod 258280327)^42037 = 225689840 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 21018) (x := 208238416) h21018).trans (by decide)
  have h63056 : (5 : ZMod 258280327)^63056 = 228828220 := (doublePow (a := (5 : ZMod 258280327)) (e := 31528) (x := 10525540) h31528).trans (by decide)
  have h84075 : (5 : ZMod 258280327)^84075 = 84869017 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 42037) (x := 225689840) h42037).trans (by decide)
  have h126113 : (5 : ZMod 258280327)^126113 = 159439776 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 63056) (x := 228828220) h63056).trans (by decide)
  have h168151 : (5 : ZMod 258280327)^168151 = 217938720 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 84075) (x := 84869017) h84075).trans (by decide)
  have h252226 : (5 : ZMod 258280327)^252226 = 120087293 := (doublePow (a := (5 : ZMod 258280327)) (e := 126113) (x := 159439776) h126113).trans (by decide)
  have h336302 : (5 : ZMod 258280327)^336302 = 252489289 := (doublePow (a := (5 : ZMod 258280327)) (e := 168151) (x := 217938720) h168151).trans (by decide)
  have h504453 : (5 : ZMod 258280327)^504453 = 57740026 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 252226) (x := 120087293) h252226).trans (by decide)
  have h672605 : (5 : ZMod 258280327)^672605 = 109972607 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 336302) (x := 252489289) h336302).trans (by decide)
  have h1008907 : (5 : ZMod 258280327)^1008907 = 203325492 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 504453) (x := 57740026) h504453).trans (by decide)
  have h1345210 : (5 : ZMod 258280327)^1345210 = 44844065 := (doublePow (a := (5 : ZMod 258280327)) (e := 672605) (x := 109972607) h672605).trans (by decide)
  have h2017815 : (5 : ZMod 258280327)^2017815 = 225651797 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 1008907) (x := 203325492) h1008907).trans (by decide)
  have h2690420 : (5 : ZMod 258280327)^2690420 = 168677700 := (doublePow (a := (5 : ZMod 258280327)) (e := 1345210) (x := 44844065) h1345210).trans (by decide)
  have h4035630 : (5 : ZMod 258280327)^4035630 = 51560307 := (doublePow (a := (5 : ZMod 258280327)) (e := 2017815) (x := 225651797) h2017815).trans (by decide)
  have h5380840 : (5 : ZMod 258280327)^5380840 = 231083133 := (doublePow (a := (5 : ZMod 258280327)) (e := 2690420) (x := 168677700) h2690420).trans (by decide)
  have h8071260 : (5 : ZMod 258280327)^8071260 = 57541234 := (doublePow (a := (5 : ZMod 258280327)) (e := 4035630) (x := 51560307) h4035630).trans (by decide)
  have h10761680 : (5 : ZMod 258280327)^10761680 = 140940625 := (doublePow (a := (5 : ZMod 258280327)) (e := 5380840) (x := 231083133) h5380840).trans (by decide)
  have h16142520 : (5 : ZMod 258280327)^16142520 = 210185823 := (doublePow (a := (5 : ZMod 258280327)) (e := 8071260) (x := 57541234) h8071260).trans (by decide)
  have h21523360 : (5 : ZMod 258280327)^21523360 = 151002322 := (doublePow (a := (5 : ZMod 258280327)) (e := 10761680) (x := 140940625) h10761680).trans (by decide)
  have h32285040 : (5 : ZMod 258280327)^32285040 = 190492116 := (doublePow (a := (5 : ZMod 258280327)) (e := 16142520) (x := 210185823) h16142520).trans (by decide)
  have h43046721 : (5 : ZMod 258280327)^43046721 = 216758953 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 21523360) (x := 151002322) h21523360).trans (by decide)
  have h64570081 : (5 : ZMod 258280327)^64570081 = 12141881 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 32285040) (x := 190492116) h32285040).trans (by decide)
  have h86093442 : (5 : ZMod 258280327)^86093442 = 216758952 := (doublePow (a := (5 : ZMod 258280327)) (e := 43046721) (x := 216758953) h43046721).trans (by decide)
  have h129140163 : (5 : ZMod 258280327)^129140163 = 258280326 := (doublePowOne (a := (5 : ZMod 258280327)) (e := 64570081) (x := 12141881) h64570081).trans (by decide)
  have h258280326 : (5 : ZMod 258280327)^258280326 = 1 := (doublePow (a := (5 : ZMod 258280327)) (e := 129140163) (x := 258280326) h129140163).trans (by decide)
  apply family 17 5
  · exact h258280326
  · change (5 : ZMod 258280327)^129140163 ≠ 1
    rw [h129140163]
    decide
  · change (5 : ZMod 258280327)^86093442 ≠ 1
    rw [h86093442]
    decide

set_option maxRecDepth 2048 in
private theorem prime_30 : Nat.Prime (2*3^30+1) := by
  have h1 : (3 : ZMod 411782264189299)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 411782264189299)^2 = 9 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 411782264189299)^3 = 27 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 1) (x := 3) h1).trans (by decide)
  have h5 : (3 : ZMod 411782264189299)^5 = 243 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 2) (x := 9) h2).trans (by decide)
  have h7 : (3 : ZMod 411782264189299)^7 = 2187 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 3) (x := 27) h3).trans (by decide)
  have h11 : (3 : ZMod 411782264189299)^11 = 177147 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 5) (x := 243) h5).trans (by decide)
  have h15 : (3 : ZMod 411782264189299)^15 = 14348907 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 7) (x := 2187) h7).trans (by decide)
  have h23 : (3 : ZMod 411782264189299)^23 = 94143178827 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 11) (x := 177147) h11).trans (by decide)
  have h31 : (3 : ZMod 411782264189299)^31 = 205891132094648 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 15) (x := 14348907) h15).trans (by decide)
  have h46 : (3 : ZMod 411782264189299)^46 = 205891110571289 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 23) (x := 94143178827) h23).trans (by decide)
  have h62 : (3 : ZMod 411782264189299)^62 = 102945566047327 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 31) (x := 205891132094648) h31).trans (by decide)
  have h93 : (3 : ZMod 411782264189299)^93 = 51472783023659 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 46) (x := 205891110571289) h46).trans (by decide)
  have h124 : (3 : ZMod 411782264189299)^124 = 128681957559161 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 62) (x := 102945566047327) h62).trans (by decide)
  have h187 : (3 : ZMod 411782264189299)^187 = 353875383287713 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 93) (x := 51472783023659) h93).trans (by decide)
  have h249 : (3 : ZMod 411782264189299)^249 = 75600650066081 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 124) (x := 128681957559161) h124).trans (by decide)
  have h374 : (3 : ZMod 411782264189299)^374 = 298883952988176 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 187) (x := 353875383287713) h187).trans (by decide)
  have h499 : (3 : ZMod 411782264189299)^499 = 9695129925634 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 249) (x := 75600650066081) h249).trans (by decide)
  have h749 : (3 : ZMod 411782264189299)^749 = 219190498771020 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 374) (x := 298883952988176) h374).trans (by decide)
  have h998 : (3 : ZMod 411782264189299)^998 = 362245370473802 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 499) (x := 9695129925634) h499).trans (by decide)
  have h1498 : (3 : ZMod 411782264189299)^1498 = 159775399013882 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 749) (x := 219190498771020) h749).trans (by decide)
  have h1997 : (3 : ZMod 411782264189299)^1997 = 246355499407733 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 998) (x := 362245370473802) h998).trans (by decide)
  have h2996 : (3 : ZMod 411782264189299)^2996 = 128533471930051 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1498) (x := 159775399013882) h1498).trans (by decide)
  have h3994 : (3 : ZMod 411782264189299)^3994 = 322945171246677 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1997) (x := 246355499407733) h1997).trans (by decide)
  have h5992 : (3 : ZMod 411782264189299)^5992 = 312544574337162 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 2996) (x := 128533471930051) h2996).trans (by decide)
  have h7989 : (3 : ZMod 411782264189299)^7989 = 56930702283362 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 3994) (x := 322945171246677) h3994).trans (by decide)
  have h11984 : (3 : ZMod 411782264189299)^11984 = 347524304021804 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 5992) (x := 312544574337162) h5992).trans (by decide)
  have h15979 : (3 : ZMod 411782264189299)^15979 = 237101676149372 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 7989) (x := 56930702283362) h7989).trans (by decide)
  have h23968 : (3 : ZMod 411782264189299)^23968 = 69613728726677 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 11984) (x := 347524304021804) h11984).trans (by decide)
  have h31958 : (3 : ZMod 411782264189299)^31958 = 61939781608421 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 15979) (x := 237101676149372) h15979).trans (by decide)
  have h47937 : (3 : ZMod 411782264189299)^47937 = 12423750736396 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 23968) (x := 69613728726677) h23968).trans (by decide)
  have h63917 : (3 : ZMod 411782264189299)^63917 = 87212121955209 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 31958) (x := 61939781608421) h31958).trans (by decide)
  have h95875 : (3 : ZMod 411782264189299)^95875 = 108726037491703 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 47937) (x := 12423750736396) h47937).trans (by decide)
  have h127834 : (3 : ZMod 411782264189299)^127834 = 375763774334238 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 63917) (x := 87212121955209) h63917).trans (by decide)
  have h191751 : (3 : ZMod 411782264189299)^191751 = 406656960634952 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 95875) (x := 108726037491703) h95875).trans (by decide)
  have h255668 : (3 : ZMod 411782264189299)^255668 = 278204701142875 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 127834) (x := 375763774334238) h127834).trans (by decide)
  have h383502 : (3 : ZMod 411782264189299)^383502 = 353112958911169 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 191751) (x := 406656960634952) h191751).trans (by decide)
  have h511336 : (3 : ZMod 411782264189299)^511336 = 221833841685083 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 255668) (x := 278204701142875) h255668).trans (by decide)
  have h767004 : (3 : ZMod 411782264189299)^767004 = 369506731168332 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 383502) (x := 353112958911169) h383502).trans (by decide)
  have h1022672 : (3 : ZMod 411782264189299)^1022672 = 243977055411580 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 511336) (x := 221833841685083) h511336).trans (by decide)
  have h1534008 : (3 : ZMod 411782264189299)^1534008 = 20340397394608 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 767004) (x := 369506731168332) h767004).trans (by decide)
  have h2045344 : (3 : ZMod 411782264189299)^2045344 = 26982102613342 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1022672) (x := 243977055411580) h1022672).trans (by decide)
  have h3068016 : (3 : ZMod 411782264189299)^3068016 = 168135344559697 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1534008) (x := 20340397394608) h1534008).trans (by decide)
  have h4090689 : (3 : ZMod 411782264189299)^4090689 = 11652811123011 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 2045344) (x := 26982102613342) h2045344).trans (by decide)
  have h6136033 : (3 : ZMod 411782264189299)^6136033 = 109480783339482 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 3068016) (x := 168135344559697) h3068016).trans (by decide)
  have h8181378 : (3 : ZMod 411782264189299)^8181378 = 170729239084071 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 4090689) (x := 11652811123011) h4090689).trans (by decide)
  have h12272067 : (3 : ZMod 411782264189299)^12272067 = 106395255513454 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 6136033) (x := 109480783339482) h6136033).trans (by decide)
  have h16362757 : (3 : ZMod 411782264189299)^16362757 = 317592188028979 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 8181378) (x := 170729239084071) h8181378).trans (by decide)
  have h24544135 : (3 : ZMod 411782264189299)^24544135 = 33898860211862 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 12272067) (x := 106395255513454) h12272067).trans (by decide)
  have h32725514 : (3 : ZMod 411782264189299)^32725514 = 57521789969634 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 16362757) (x := 317592188028979) h16362757).trans (by decide)
  have h49088271 : (3 : ZMod 411782264189299)^49088271 = 74760119239258 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 24544135) (x := 33898860211862) h24544135).trans (by decide)
  have h65451028 : (3 : ZMod 411782264189299)^65451028 = 252464696588331 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 32725514) (x := 57521789969634) h32725514).trans (by decide)
  have h98176542 : (3 : ZMod 411782264189299)^98176542 = 54458783073871 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 49088271) (x := 74760119239258) h49088271).trans (by decide)
  have h130902056 : (3 : ZMod 411782264189299)^130902056 = 271012790391393 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 65451028) (x := 252464696588331) h65451028).trans (by decide)
  have h196353084 : (3 : ZMod 411782264189299)^196353084 = 256779318353730 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 98176542) (x := 54458783073871) h98176542).trans (by decide)
  have h261804112 : (3 : ZMod 411782264189299)^261804112 = 183801779263106 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 130902056) (x := 271012790391393) h130902056).trans (by decide)
  have h392706169 : (3 : ZMod 411782264189299)^392706169 = 145565001641145 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 196353084) (x := 256779318353730) h196353084).trans (by decide)
  have h523608225 : (3 : ZMod 411782264189299)^523608225 = 7618181756599 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 261804112) (x := 183801779263106) h261804112).trans (by decide)
  have h785412338 : (3 : ZMod 411782264189299)^785412338 = 120769939419527 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 392706169) (x := 145565001641145) h392706169).trans (by decide)
  have h1047216451 : (3 : ZMod 411782264189299)^1047216451 = 4995013828850 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 523608225) (x := 7618181756599) h523608225).trans (by decide)
  have h1570824677 : (3 : ZMod 411782264189299)^1570824677 = 334449739915632 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 785412338) (x := 120769939419527) h785412338).trans (by decide)
  have h2094432902 : (3 : ZMod 411782264189299)^2094432902 = 2863864189582 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1047216451) (x := 4995013828850) h1047216451).trans (by decide)
  have h3141649354 : (3 : ZMod 411782264189299)^3141649354 = 111362282693031 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1570824677) (x := 334449739915632) h1570824677).trans (by decide)
  have h4188865805 : (3 : ZMod 411782264189299)^4188865805 = 343495882002417 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 2094432902) (x := 2863864189582) h2094432902).trans (by decide)
  have h6283298708 : (3 : ZMod 411782264189299)^6283298708 = 372223639206880 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 3141649354) (x := 111362282693031) h3141649354).trans (by decide)
  have h8377731611 : (3 : ZMod 411782264189299)^8377731611 = 124958581447366 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 4188865805) (x := 343495882002417) h4188865805).trans (by decide)
  have h12566597417 : (3 : ZMod 411782264189299)^12566597417 = 3883952773810 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 6283298708) (x := 372223639206880) h6283298708).trans (by decide)
  have h16755463223 : (3 : ZMod 411782264189299)^16755463223 = 262628428269474 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 8377731611) (x := 124958581447366) h8377731611).trans (by decide)
  have h25133194835 : (3 : ZMod 411782264189299)^25133194835 = 126077872144862 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 12566597417) (x := 3883952773810) h12566597417).trans (by decide)
  have h33510926447 : (3 : ZMod 411782264189299)^33510926447 = 316400290288677 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 16755463223) (x := 262628428269474) h16755463223).trans (by decide)
  have h50266389671 : (3 : ZMod 411782264189299)^50266389671 = 192120209300877 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 25133194835) (x := 126077872144862) h25133194835).trans (by decide)
  have h67021852895 : (3 : ZMod 411782264189299)^67021852895 = 265988088568795 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 33510926447) (x := 316400290288677) h33510926447).trans (by decide)
  have h100532779343 : (3 : ZMod 411782264189299)^100532779343 = 36768461873703 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 50266389671) (x := 192120209300877) h50266389671).trans (by decide)
  have h134043705790 : (3 : ZMod 411782264189299)^134043705790 = 20206251327788 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 67021852895) (x := 265988088568795) h67021852895).trans (by decide)
  have h201065558686 : (3 : ZMod 411782264189299)^201065558686 = 55313203710441 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 100532779343) (x := 36768461873703) h100532779343).trans (by decide)
  have h268087411581 : (3 : ZMod 411782264189299)^268087411581 = 57771165663074 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 134043705790) (x := 20206251327788) h134043705790).trans (by decide)
  have h402131117372 : (3 : ZMod 411782264189299)^402131117372 = 354169117272232 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 201065558686) (x := 55313203710441) h201065558686).trans (by decide)
  have h536174823163 : (3 : ZMod 411782264189299)^536174823163 = 42358983023800 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 268087411581) (x := 57771165663074) h268087411581).trans (by decide)
  have h804262234744 : (3 : ZMod 411782264189299)^804262234744 = 400352953364190 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 402131117372) (x := 354169117272232) h402131117372).trans (by decide)
  have h1072349646326 : (3 : ZMod 411782264189299)^1072349646326 = 386583585826067 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 536174823163) (x := 42358983023800) h536174823163).trans (by decide)
  have h1608524469489 : (3 : ZMod 411782264189299)^1608524469489 = 21800997574408 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 804262234744) (x := 400352953364190) h804262234744).trans (by decide)
  have h2144699292652 : (3 : ZMod 411782264189299)^2144699292652 = 83796943960442 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1072349646326) (x := 386583585826067) h1072349646326).trans (by decide)
  have h3217048938978 : (3 : ZMod 411782264189299)^3217048938978 = 363939910130579 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 1608524469489) (x := 21800997574408) h1608524469489).trans (by decide)
  have h4289398585305 : (3 : ZMod 411782264189299)^4289398585305 = 393788575364734 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 2144699292652) (x := 83796943960442) h2144699292652).trans (by decide)
  have h6434097877957 : (3 : ZMod 411782264189299)^6434097877957 = 274905017616952 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 3217048938978) (x := 363939910130579) h3217048938978).trans (by decide)
  have h8578797170610 : (3 : ZMod 411782264189299)^8578797170610 = 303873167832566 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 4289398585305) (x := 393788575364734) h4289398585305).trans (by decide)
  have h12868195755915 : (3 : ZMod 411782264189299)^12868195755915 = 96825357396241 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 6434097877957) (x := 274905017616952) h6434097877957).trans (by decide)
  have h17157594341220 : (3 : ZMod 411782264189299)^17157594341220 = 348472835819929 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 8578797170610) (x := 303873167832566) h8578797170610).trans (by decide)
  have h25736391511831 : (3 : ZMod 411782264189299)^25736391511831 = 1747070244053 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 12868195755915) (x := 96825357396241) h12868195755915).trans (by decide)
  have h34315188682441 : (3 : ZMod 411782264189299)^34315188682441 = 391960834511524 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 17157594341220) (x := 348472835819929) h17157594341220).trans (by decide)
  have h51472783023662 : (3 : ZMod 411782264189299)^51472783023662 = 243226046531556 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 25736391511831) (x := 1747070244053) h25736391511831).trans (by decide)
  have h68630377364883 : (3 : ZMod 411782264189299)^68630377364883 = 59464289033324 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 34315188682441) (x := 391960834511524) h34315188682441).trans (by decide)
  have h102945566047324 : (3 : ZMod 411782264189299)^102945566047324 = 372139404833750 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 51472783023662) (x := 243226046531556) h51472783023662).trans (by decide)
  have h137260754729766 : (3 : ZMod 411782264189299)^137260754729766 = 59464289033323 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 68630377364883) (x := 59464289033324) h68630377364883).trans (by decide)
  have h205891132094649 : (3 : ZMod 411782264189299)^205891132094649 = 411782264189298 := (doublePowOne (a := (3 : ZMod 411782264189299)) (e := 102945566047324) (x := 372139404833750) h102945566047324).trans (by decide)
  have h411782264189298 : (3 : ZMod 411782264189299)^411782264189298 = 1 := (doublePow (a := (3 : ZMod 411782264189299)) (e := 205891132094649) (x := 411782264189298) h205891132094649).trans (by decide)
  apply family 30 3
  · exact h411782264189298
  · change (3 : ZMod 411782264189299)^205891132094649 ≠ 1
    rw [h205891132094649]
    decide
  · change (3 : ZMod 411782264189299)^137260754729766 ≠ 1
    rw [h137260754729766]
    decide

set_option maxRecDepth 2048 in
private theorem prime_54 : Nat.Prime (2*3^54+1) := by
  have h1 : (3 : ZMod 116299474006080119380780339)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 116299474006080119380780339)^2 = 9 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 116299474006080119380780339)^3 = 27 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1) (x := 3) h1).trans (by decide)
  have h4 : (3 : ZMod 116299474006080119380780339)^4 = 81 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2) (x := 9) h2).trans (by decide)
  have h6 : (3 : ZMod 116299474006080119380780339)^6 = 729 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 3) (x := 27) h3).trans (by decide)
  have h8 : (3 : ZMod 116299474006080119380780339)^8 = 6561 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 4) (x := 81) h4).trans (by decide)
  have h12 : (3 : ZMod 116299474006080119380780339)^12 = 531441 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 6) (x := 729) h6).trans (by decide)
  have h16 : (3 : ZMod 116299474006080119380780339)^16 = 43046721 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 8) (x := 6561) h8).trans (by decide)
  have h24 : (3 : ZMod 116299474006080119380780339)^24 = 282429536481 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 12) (x := 531441) h12).trans (by decide)
  have h32 : (3 : ZMod 116299474006080119380780339)^32 = 1853020188851841 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 16) (x := 43046721) h16).trans (by decide)
  have h48 : (3 : ZMod 116299474006080119380780339)^48 = 79766443076872509863361 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 24) (x := 282429536481) h24).trans (by decide)
  have h64 : (3 : ZMod 116299474006080119380780339)^64 = 58149737003040059690360645 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 32) (x := 1853020188851841) h32).trans (by decide)
  have h96 : (3 : ZMod 116299474006080119380780339)^96 = 58149682293545493934210565 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 48) (x := 79766443076872509863361) h48).trans (by decide)
  have h128 : (3 : ZMod 116299474006080119380780339)^128 = 29074868501520030716891185 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 64) (x := 58149737003040059690360645) h64).trans (by decide)
  have h192 : (3 : ZMod 116299474006080119380780339)^192 = 43612302752254308376280796 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 96) (x := 58149682293545493934210565) h96).trans (by decide)
  have h256 : (3 : ZMod 116299474006080119380780339)^256 = 36343586386754128497551906 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 128) (x := 29074868501520030716891185) h128).trans (by decide)
  have h384 : (3 : ZMod 116299474006080119380780339)^384 = 60875505925057562488377203 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 192) (x := 43612302752254308376280796) h192).trans (by decide)
  have h513 : (3 : ZMod 116299474006080119380780339)^513 = 78365856508003190548382289 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 256) (x := 36343586386754128497551906) h256).trans (by decide)
  have h769 : (3 : ZMod 116299474006080119380780339)^769 = 74724399588745447797941664 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 384) (x := 60875505925057562488377203) h384).trans (by decide)
  have h1026 : (3 : ZMod 116299474006080119380780339)^1026 = 92561460525297320965986473 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 513) (x := 78365856508003190548382289) h513).trans (by decide)
  have h1539 : (3 : ZMod 116299474006080119380780339)^1539 = 86453175227735808647452164 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 769) (x := 74724399588745447797941664) h769).trans (by decide)
  have h2052 : (3 : ZMod 116299474006080119380780339)^2052 = 91920657298082346215290940 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1026) (x := 92561460525297320965986473) h1026).trans (by decide)
  have h3078 : (3 : ZMod 116299474006080119380780339)^3078 = 100786727697084885862403138 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1539) (x := 86453175227735808647452164) h1539).trans (by decide)
  have h4104 : (3 : ZMod 116299474006080119380780339)^4104 = 54441984402817815045812714 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2052) (x := 91920657298082346215290940) h2052).trans (by decide)
  have h6156 : (3 : ZMod 116299474006080119380780339)^6156 = 51535123814226602452111243 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 3078) (x := 100786727697084885862403138) h3078).trans (by decide)
  have h8209 : (3 : ZMod 116299474006080119380780339)^8209 = 50185354413717373917292288 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 4104) (x := 54441984402817815045812714) h4104).trans (by decide)
  have h12313 : (3 : ZMod 116299474006080119380780339)^12313 = 40762237542185114580733550 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 6156) (x := 51535123814226602452111243) h6156).trans (by decide)
  have h16418 : (3 : ZMod 116299474006080119380780339)^16418 = 15893352604017842381914509 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 8209) (x := 50185354413717373917292288) h8209).trans (by decide)
  have h24627 : (3 : ZMod 116299474006080119380780339)^24627 = 106681564062454327413364489 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 12313) (x := 40762237542185114580733550) h12313).trans (by decide)
  have h32836 : (3 : ZMod 116299474006080119380780339)^32836 = 21892689880714895529171639 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 16418) (x := 15893352604017842381914509) h16418).trans (by decide)
  have h49254 : (3 : ZMod 116299474006080119380780339)^49254 = 99962646381004265513445914 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 24627) (x := 106681564062454327413364489) h24627).trans (by decide)
  have h65672 : (3 : ZMod 116299474006080119380780339)^65672 = 43065288438368288504437145 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 32836) (x := 21892689880714895529171639) h32836).trans (by decide)
  have h98509 : (3 : ZMod 116299474006080119380780339)^98509 = 16148114941833220768262132 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 49254) (x := 99962646381004265513445914) h49254).trans (by decide)
  have h131345 : (3 : ZMod 116299474006080119380780339)^131345 = 25742716251974335507876258 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 65672) (x := 43065288438368288504437145) h65672).trans (by decide)
  have h197018 : (3 : ZMod 116299474006080119380780339)^197018 = 19865602404431920740545794 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 98509) (x := 16148114941833220768262132) h98509).trans (by decide)
  have h262691 : (3 : ZMod 116299474006080119380780339)^262691 = 48009389686308091737500611 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 131345) (x := 25742716251974335507876258) h131345).trans (by decide)
  have h394037 : (3 : ZMod 116299474006080119380780339)^394037 = 39630534215050684698188606 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 197018) (x := 19865602404431920740545794) h197018).trans (by decide)
  have h525383 : (3 : ZMod 116299474006080119380780339)^525383 = 112555212979168715666417729 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 262691) (x := 48009389686308091737500611) h262691).trans (by decide)
  have h788075 : (3 : ZMod 116299474006080119380780339)^788075 = 90962476579687760734993896 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 394037) (x := 39630534215050684698188606) h394037).trans (by decide)
  have h1050767 : (3 : ZMod 116299474006080119380780339)^1050767 = 59379659431503737487222538 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 525383) (x := 112555212979168715666417729) h525383).trans (by decide)
  have h1576151 : (3 : ZMod 116299474006080119380780339)^1576151 = 81001009086645338042859669 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 788075) (x := 90962476579687760734993896) h788075).trans (by decide)
  have h2101535 : (3 : ZMod 116299474006080119380780339)^2101535 = 107838976703785984881066236 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1050767) (x := 59379659431503737487222538) h1050767).trans (by decide)
  have h3152303 : (3 : ZMod 116299474006080119380780339)^3152303 = 57875896674324735176390384 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1576151) (x := 81001009086645338042859669) h1576151).trans (by decide)
  have h4203071 : (3 : ZMod 116299474006080119380780339)^4203071 = 36319679312297192264754333 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 2101535) (x := 107838976703785984881066236) h2101535).trans (by decide)
  have h6304607 : (3 : ZMod 116299474006080119380780339)^6304607 = 32755649492595239041351301 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 3152303) (x := 57875896674324735176390384) h3152303).trans (by decide)
  have h8406142 : (3 : ZMod 116299474006080119380780339)^8406142 = 48075080682087625059032821 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 4203071) (x := 36319679312297192264754333) h4203071).trans (by decide)
  have h12609214 : (3 : ZMod 116299474006080119380780339)^12609214 = 29845395999052568230816658 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 6304607) (x := 32755649492595239041351301) h6304607).trans (by decide)
  have h16812285 : (3 : ZMod 116299474006080119380780339)^16812285 = 26396648243701707335314508 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 8406142) (x := 48075080682087625059032821) h8406142).trans (by decide)
  have h25218428 : (3 : ZMod 116299474006080119380780339)^25218428 = 23341739227146557605347096 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 12609214) (x := 29845395999052568230816658) h12609214).trans (by decide)
  have h33624571 : (3 : ZMod 116299474006080119380780339)^33624571 = 49936164987412211686894257 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 16812285) (x := 26396648243701707335314508) h16812285).trans (by decide)
  have h50436856 : (3 : ZMod 116299474006080119380780339)^50436856 = 74067699302034490003583512 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 25218428) (x := 23341739227146557605347096) h25218428).trans (by decide)
  have h67249142 : (3 : ZMod 116299474006080119380780339)^67249142 = 59933853432040584882139609 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 33624571) (x := 49936164987412211686894257) h33624571).trans (by decide)
  have h100873713 : (3 : ZMod 116299474006080119380780339)^100873713 = 61040134521284675193766801 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 50436856) (x := 74067699302034490003583512) h50436856).trans (by decide)
  have h134498285 : (3 : ZMod 116299474006080119380780339)^134498285 = 34094701379033587886728704 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 67249142) (x := 59933853432040584882139609) h67249142).trans (by decide)
  have h201747427 : (3 : ZMod 116299474006080119380780339)^201747427 = 107925089402974157770586694 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 100873713) (x := 61040134521284675193766801) h100873713).trans (by decide)
  have h268996570 : (3 : ZMod 116299474006080119380780339)^268996570 = 47192899137175254370393953 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 134498285) (x := 34094701379033587886728704) h134498285).trans (by decide)
  have h403494855 : (3 : ZMod 116299474006080119380780339)^403494855 = 79194756808773874927506495 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 201747427) (x := 107925089402974157770586694) h201747427).trans (by decide)
  have h537993140 : (3 : ZMod 116299474006080119380780339)^537993140 = 75997584810406696200169885 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 268996570) (x := 47192899137175254370393953) h268996570).trans (by decide)
  have h806989711 : (3 : ZMod 116299474006080119380780339)^806989711 = 50671216586946219854824726 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 403494855) (x := 79194756808773874927506495) h403494855).trans (by decide)
  have h1075986281 : (3 : ZMod 116299474006080119380780339)^1075986281 = 101929657046976259861589847 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 537993140) (x := 75997584810406696200169885) h537993140).trans (by decide)
  have h1613979422 : (3 : ZMod 116299474006080119380780339)^1613979422 = 2608917203802301774289418 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 806989711) (x := 50671216586946219854824726) h806989711).trans (by decide)
  have h2151972563 : (3 : ZMod 116299474006080119380780339)^2151972563 = 66335194971527211644637806 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1075986281) (x := 101929657046976259861589847) h1075986281).trans (by decide)
  have h3227958844 : (3 : ZMod 116299474006080119380780339)^3227958844 = 63577215497017289610464710 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1613979422) (x := 2608917203802301774289418) h1613979422).trans (by decide)
  have h4303945126 : (3 : ZMod 116299474006080119380780339)^4303945126 = 2183074361225304825561324 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2151972563) (x := 66335194971527211644637806) h2151972563).trans (by decide)
  have h6455917689 : (3 : ZMod 116299474006080119380780339)^6455917689 = 78762907613768310853543828 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 3227958844) (x := 63577215497017289610464710) h3227958844).trans (by decide)
  have h8607890252 : (3 : ZMod 116299474006080119380780339)^8607890252 = 61363203366321012679493547 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 4303945126) (x := 2183074361225304825561324) h4303945126).trans (by decide)
  have h12911835379 : (3 : ZMod 116299474006080119380780339)^12911835379 = 110526374894856512558788432 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 6455917689) (x := 78762907613768310853543828) h6455917689).trans (by decide)
  have h17215780505 : (3 : ZMod 116299474006080119380780339)^17215780505 = 19583023724306382091956968 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 8607890252) (x := 61363203366321012679493547) h8607890252).trans (by decide)
  have h25823670758 : (3 : ZMod 116299474006080119380780339)^25823670758 = 92087195282004593114497424 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 12911835379) (x := 110526374894856512558788432) h12911835379).trans (by decide)
  have h34431561011 : (3 : ZMod 116299474006080119380780339)^34431561011 = 55930003409651963140949764 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 17215780505) (x := 19583023724306382091956968) h17215780505).trans (by decide)
  have h51647341517 : (3 : ZMod 116299474006080119380780339)^51647341517 = 63638001114563710482943423 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 25823670758) (x := 92087195282004593114497424) h25823670758).trans (by decide)
  have h68863122023 : (3 : ZMod 116299474006080119380780339)^68863122023 = 71294170879469781936516920 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 34431561011) (x := 55930003409651963140949764) h34431561011).trans (by decide)
  have h103294683034 : (3 : ZMod 116299474006080119380780339)^103294683034 = 106293424613415664189007483 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 51647341517) (x := 63638001114563710482943423) h51647341517).trans (by decide)
  have h137726244046 : (3 : ZMod 116299474006080119380780339)^137726244046 = 15255483056462515384336030 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 68863122023) (x := 71294170879469781936516920) h68863122023).trans (by decide)
  have h206589366069 : (3 : ZMod 116299474006080119380780339)^206589366069 = 89952866139436926867516486 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 103294683034) (x := 106293424613415664189007483) h103294683034).trans (by decide)
  have h275452488092 : (3 : ZMod 116299474006080119380780339)^275452488092 = 6851335535557952109681084 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 137726244046) (x := 15255483056462515384336030) h137726244046).trans (by decide)
  have h413178732138 : (3 : ZMod 116299474006080119380780339)^413178732138 = 57163023595503114652338492 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 206589366069) (x := 89952866139436926867516486) h206589366069).trans (by decide)
  have h550904976184 : (3 : ZMod 116299474006080119380780339)^550904976184 = 26039811584572320408797184 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 275452488092) (x := 6851335535557952109681084) h275452488092).trans (by decide)
  have h826357464277 : (3 : ZMod 116299474006080119380780339)^826357464277 = 64072945383800819887537923 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 413178732138) (x := 57163023595503114652338492) h413178732138).trans (by decide)
  have h1101809952369 : (3 : ZMod 116299474006080119380780339)^1101809952369 = 38653936662484415822924724 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 550904976184) (x := 26039811584572320408797184) h550904976184).trans (by decide)
  have h1652714928554 : (3 : ZMod 116299474006080119380780339)^1652714928554 = 40493971003504499224980948 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 826357464277) (x := 64072945383800819887537923) h826357464277).trans (by decide)
  have h2203619904739 : (3 : ZMod 116299474006080119380780339)^2203619904739 = 9489015189473671244429636 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1101809952369) (x := 38653936662484415822924724) h1101809952369).trans (by decide)
  have h3305429857109 : (3 : ZMod 116299474006080119380780339)^3305429857109 = 92246786350313761235053634 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1652714928554) (x := 40493971003504499224980948) h1652714928554).trans (by decide)
  have h4407239809479 : (3 : ZMod 116299474006080119380780339)^4407239809479 = 5499728959234896333811246 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 2203619904739) (x := 9489015189473671244429636) h2203619904739).trans (by decide)
  have h6610859714219 : (3 : ZMod 116299474006080119380780339)^6610859714219 = 66840009932557102843509906 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 3305429857109) (x := 92246786350313761235053634) h3305429857109).trans (by decide)
  have h8814479618959 : (3 : ZMod 116299474006080119380780339)^8814479618959 = 88843622814795079936562437 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 4407239809479) (x := 5499728959234896333811246) h4407239809479).trans (by decide)
  have h13221719428438 : (3 : ZMod 116299474006080119380780339)^13221719428438 = 17043560308468131685836970 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 6610859714219) (x := 66840009932557102843509906) h6610859714219).trans (by decide)
  have h17628959237918 : (3 : ZMod 116299474006080119380780339)^17628959237918 = 68970496174229146887939704 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 8814479618959) (x := 88843622814795079936562437) h8814479618959).trans (by decide)
  have h26443438856877 : (3 : ZMod 116299474006080119380780339)^26443438856877 = 5034440280551005973617448 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 13221719428438) (x := 17043560308468131685836970) h13221719428438).trans (by decide)
  have h35257918475836 : (3 : ZMod 116299474006080119380780339)^35257918475836 = 102770750497678361246808929 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 17628959237918) (x := 68970496174229146887939704) h17628959237918).trans (by decide)
  have h52886877713754 : (3 : ZMod 116299474006080119380780339)^52886877713754 = 18198903126863181467283936 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 26443438856877) (x := 5034440280551005973617448) h26443438856877).trans (by decide)
  have h70515836951672 : (3 : ZMod 116299474006080119380780339)^70515836951672 = 59472925099640348627067504 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 35257918475836) (x := 102770750497678361246808929) h35257918475836).trans (by decide)
  have h105773755427508 : (3 : ZMod 116299474006080119380780339)^105773755427508 = 12028379784614583770234256 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 52886877713754) (x := 18198903126863181467283936) h52886877713754).trans (by decide)
  have h141031673903344 : (3 : ZMod 116299474006080119380780339)^141031673903344 = 17957192116294616735038553 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 70515836951672) (x := 59472925099640348627067504) h70515836951672).trans (by decide)
  have h211547510855016 : (3 : ZMod 116299474006080119380780339)^211547510855016 = 46387324700852985687143441 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 105773755427508) (x := 12028379784614583770234256) h105773755427508).trans (by decide)
  have h282063347806688 : (3 : ZMod 116299474006080119380780339)^282063347806688 = 100278565471015598528509340 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 141031673903344) (x := 17957192116294616735038553) h141031673903344).trans (by decide)
  have h423095021710033 : (3 : ZMod 116299474006080119380780339)^423095021710033 = 66153418936014637760348650 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 211547510855016) (x := 46387324700852985687143441) h211547510855016).trans (by decide)
  have h564126695613377 : (3 : ZMod 116299474006080119380780339)^564126695613377 = 9798676618078060561333160 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 282063347806688) (x := 100278565471015598528509340) h282063347806688).trans (by decide)
  have h846190043420066 : (3 : ZMod 116299474006080119380780339)^846190043420066 = 51341883865891135121358668 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 423095021710033) (x := 66153418936014637760348650) h423095021710033).trans (by decide)
  have h1128253391226754 : (3 : ZMod 116299474006080119380780339)^1128253391226754 = 89030918801053084631811774 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 564126695613377) (x := 9798676618078060561333160) h564126695613377).trans (by decide)
  have h1692380086840132 : (3 : ZMod 116299474006080119380780339)^1692380086840132 = 49452532107972323673401046 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 846190043420066) (x := 51341883865891135121358668) h846190043420066).trans (by decide)
  have h2256506782453509 : (3 : ZMod 116299474006080119380780339)^2256506782453509 = 86122468364457279764914956 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1128253391226754) (x := 89030918801053084631811774) h1128253391226754).trans (by decide)
  have h3384760173680264 : (3 : ZMod 116299474006080119380780339)^3384760173680264 = 29245534895086365925486029 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1692380086840132) (x := 49452532107972323673401046) h1692380086840132).trans (by decide)
  have h4513013564907019 : (3 : ZMod 116299474006080119380780339)^4513013564907019 = 14746071925829338527955412 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 2256506782453509) (x := 86122468364457279764914956) h2256506782453509).trans (by decide)
  have h6769520347360528 : (3 : ZMod 116299474006080119380780339)^6769520347360528 = 56923339777776952195457562 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 3384760173680264) (x := 29245534895086365925486029) h3384760173680264).trans (by decide)
  have h9026027129814038 : (3 : ZMod 116299474006080119380780339)^9026027129814038 = 92033547698429143118732324 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 4513013564907019) (x := 14746071925829338527955412) h4513013564907019).trans (by decide)
  have h13539040694721057 : (3 : ZMod 116299474006080119380780339)^13539040694721057 = 56061021849068468713446837 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 6769520347360528) (x := 56923339777776952195457562) h6769520347360528).trans (by decide)
  have h18052054259628076 : (3 : ZMod 116299474006080119380780339)^18052054259628076 = 94936127925765080987034504 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 9026027129814038) (x := 92033547698429143118732324) h9026027129814038).trans (by decide)
  have h27078081389442114 : (3 : ZMod 116299474006080119380780339)^27078081389442114 = 22147874625486701110764925 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 13539040694721057) (x := 56061021849068468713446837) h13539040694721057).trans (by decide)
  have h36104108519256152 : (3 : ZMod 116299474006080119380780339)^36104108519256152 = 115110008563806807429723915 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 18052054259628076) (x := 94936127925765080987034504) h18052054259628076).trans (by decide)
  have h54156162778884228 : (3 : ZMod 116299474006080119380780339)^54156162778884228 = 46435749682374035293264380 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 27078081389442114) (x := 22147874625486701110764925) h27078081389442114).trans (by decide)
  have h72208217038512304 : (3 : ZMod 116299474006080119380780339)^72208217038512304 = 70536922498603220974940728 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 36104108519256152) (x := 115110008563806807429723915) h36104108519256152).trans (by decide)
  have h108312325557768456 : (3 : ZMod 116299474006080119380780339)^108312325557768456 = 48078882336592655395510937 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 54156162778884228) (x := 46435749682374035293264380) h54156162778884228).trans (by decide)
  have h144416434077024608 : (3 : ZMod 116299474006080119380780339)^144416434077024608 = 33423550725979364906685673 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 72208217038512304) (x := 70536922498603220974940728) h72208217038512304).trans (by decide)
  have h216624651115536912 : (3 : ZMod 116299474006080119380780339)^216624651115536912 = 51570715748144837822147778 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 108312325557768456) (x := 48078882336592655395510937) h108312325557768456).trans (by decide)
  have h288832868154049216 : (3 : ZMod 116299474006080119380780339)^288832868154049216 = 87005734577039712140742692 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 144416434077024608) (x := 33423550725979364906685673) h144416434077024608).trans (by decide)
  have h433249302231073824 : (3 : ZMod 116299474006080119380780339)^433249302231073824 = 53997186683827160285857514 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 216624651115536912) (x := 51570715748144837822147778) h216624651115536912).trans (by decide)
  have h577665736308098432 : (3 : ZMod 116299474006080119380780339)^577665736308098432 = 104059383161820600068036929 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 288832868154049216) (x := 87005734577039712140742692) h288832868154049216).trans (by decide)
  have h866498604462147648 : (3 : ZMod 116299474006080119380780339)^866498604462147648 = 67967270157788591249353894 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 433249302231073824) (x := 53997186683827160285857514) h433249302231073824).trans (by decide)
  have h1155331472616196864 : (3 : ZMod 116299474006080119380780339)^1155331472616196864 = 48964943231587017181577407 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 577665736308098432) (x := 104059383161820600068036929) h577665736308098432).trans (by decide)
  have h1732997208924295296 : (3 : ZMod 116299474006080119380780339)^1732997208924295296 = 111865627722691062644737472 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 866498604462147648) (x := 67967270157788591249353894) h866498604462147648).trans (by decide)
  have h2310662945232393729 : (3 : ZMod 116299474006080119380780339)^2310662945232393729 = 75359833417877042260793975 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1155331472616196864) (x := 48964943231587017181577407) h1155331472616196864).trans (by decide)
  have h3465994417848590593 : (3 : ZMod 116299474006080119380780339)^3465994417848590593 = 53652064323921660676101981 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1732997208924295296) (x := 111865627722691062644737472) h1732997208924295296).trans (by decide)
  have h4621325890464787458 : (3 : ZMod 116299474006080119380780339)^4621325890464787458 = 8884484814253728238684402 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2310662945232393729) (x := 75359833417877042260793975) h2310662945232393729).trans (by decide)
  have h6931988835697181187 : (3 : ZMod 116299474006080119380780339)^6931988835697181187 = 86622948715456253419572051 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 3465994417848590593) (x := 53652064323921660676101981) h3465994417848590593).trans (by decide)
  have h9242651780929574917 : (3 : ZMod 116299474006080119380780339)^9242651780929574917 = 7646525549102767016472990 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 4621325890464787458) (x := 8884484814253728238684402) h4621325890464787458).trans (by decide)
  have h13863977671394362375 : (3 : ZMod 116299474006080119380780339)^13863977671394362375 = 29206907384932638896098126 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 6931988835697181187) (x := 86622948715456253419572051) h6931988835697181187).trans (by decide)
  have h18485303561859149834 : (3 : ZMod 116299474006080119380780339)^18485303561859149834 = 61166027231856398506767555 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 9242651780929574917) (x := 7646525549102767016472990) h9242651780929574917).trans (by decide)
  have h27727955342788724751 : (3 : ZMod 116299474006080119380780339)^27727955342788724751 = 30118295902672782676888548 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 13863977671394362375) (x := 29206907384932638896098126) h13863977671394362375).trans (by decide)
  have h36970607123718299668 : (3 : ZMod 116299474006080119380780339)^36970607123718299668 = 950003869499954246157499 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 18485303561859149834) (x := 61166027231856398506767555) h18485303561859149834).trans (by decide)
  have h55455910685577449503 : (3 : ZMod 116299474006080119380780339)^55455910685577449503 = 27387587886335823065081862 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 27727955342788724751) (x := 30118295902672782676888548) h27727955342788724751).trans (by decide)
  have h73941214247436599337 : (3 : ZMod 116299474006080119380780339)^73941214247436599337 = 81056684351407664284220601 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 36970607123718299668) (x := 950003869499954246157499) h36970607123718299668).trans (by decide)
  have h110911821371154899006 : (3 : ZMod 116299474006080119380780339)^110911821371154899006 = 9307620605533722230726199 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 55455910685577449503) (x := 27387587886335823065081862) h55455910685577449503).trans (by decide)
  have h147882428494873198675 : (3 : ZMod 116299474006080119380780339)^147882428494873198675 = 79564646800160476340145933 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 73941214247436599337) (x := 81056684351407664284220601) h73941214247436599337).trans (by decide)
  have h221823642742309798013 : (3 : ZMod 116299474006080119380780339)^221823642742309798013 = 48458915344253990317006473 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 110911821371154899006) (x := 9307620605533722230726199) h110911821371154899006).trans (by decide)
  have h295764856989746397351 : (3 : ZMod 116299474006080119380780339)^295764856989746397351 = 50758453714085621687184071 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 147882428494873198675) (x := 79564646800160476340145933) h147882428494873198675).trans (by decide)
  have h443647285484619596026 : (3 : ZMod 116299474006080119380780339)^443647285484619596026 = 16163724577263486762914647 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 221823642742309798013) (x := 48458915344253990317006473) h221823642742309798013).trans (by decide)
  have h591529713979492794702 : (3 : ZMod 116299474006080119380780339)^591529713979492794702 = 57287486658592234037629310 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 295764856989746397351) (x := 50758453714085621687184071) h295764856989746397351).trans (by decide)
  have h887294570969239192053 : (3 : ZMod 116299474006080119380780339)^887294570969239192053 = 98110476231062696004874535 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 443647285484619596026) (x := 16163724577263486762914647) h443647285484619596026).trans (by decide)
  have h1183059427958985589404 : (3 : ZMod 116299474006080119380780339)^1183059427958985589404 = 50244876227907906616681059 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 591529713979492794702) (x := 57287486658592234037629310) h591529713979492794702).trans (by decide)
  have h1774589141938478384106 : (3 : ZMod 116299474006080119380780339)^1774589141938478384106 = 6657146737038215629916318 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 887294570969239192053) (x := 98110476231062696004874535) h887294570969239192053).trans (by decide)
  have h2366118855917971178808 : (3 : ZMod 116299474006080119380780339)^2366118855917971178808 = 13712803044208984536498560 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1183059427958985589404) (x := 50244876227907906616681059) h1183059427958985589404).trans (by decide)
  have h3549178283876956768212 : (3 : ZMod 116299474006080119380780339)^3549178283876956768212 = 97318578882570498387952936 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1774589141938478384106) (x := 6657146737038215629916318) h1774589141938478384106).trans (by decide)
  have h4732237711835942357616 : (3 : ZMod 116299474006080119380780339)^4732237711835942357616 = 58549838735421811676790476 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2366118855917971178808) (x := 13712803044208984536498560) h2366118855917971178808).trans (by decide)
  have h7098356567753913536424 : (3 : ZMod 116299474006080119380780339)^7098356567753913536424 = 32629718726486253866092133 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 3549178283876956768212) (x := 97318578882570498387952936) h3549178283876956768212).trans (by decide)
  have h9464475423671884715232 : (3 : ZMod 116299474006080119380780339)^9464475423671884715232 = 23470717961684191441244783 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 4732237711835942357616) (x := 58549838735421811676790476) h4732237711835942357616).trans (by decide)
  have h14196713135507827072849 : (3 : ZMod 116299474006080119380780339)^14196713135507827072849 = 28199491741762980804306535 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 7098356567753913536424) (x := 32629718726486253866092133) h7098356567753913536424).trans (by decide)
  have h18928950847343769430465 : (3 : ZMod 116299474006080119380780339)^18928950847343769430465 = 64330445029583481237332078 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 9464475423671884715232) (x := 23470717961684191441244783) h9464475423671884715232).trans (by decide)
  have h28393426271015654145698 : (3 : ZMod 116299474006080119380780339)^28393426271015654145698 = 111550675675824926263759239 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 14196713135507827072849) (x := 28199491741762980804306535) h14196713135507827072849).trans (by decide)
  have h37857901694687538860931 : (3 : ZMod 116299474006080119380780339)^37857901694687538860931 = 105736281033357950017761627 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 18928950847343769430465) (x := 64330445029583481237332078) h18928950847343769430465).trans (by decide)
  have h56786852542031308291396 : (3 : ZMod 116299474006080119380780339)^56786852542031308291396 = 22863355699640104942089248 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 28393426271015654145698) (x := 111550675675824926263759239) h28393426271015654145698).trans (by decide)
  have h75715803389375077721862 : (3 : ZMod 116299474006080119380780339)^75715803389375077721862 = 67937200503197999800845369 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 37857901694687538860931) (x := 105736281033357950017761627) h37857901694687538860931).trans (by decide)
  have h113573705084062616582793 : (3 : ZMod 116299474006080119380780339)^113573705084062616582793 = 101496271026812208637597675 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 56786852542031308291396) (x := 22863355699640104942089248) h56786852542031308291396).trans (by decide)
  have h151431606778750155443724 : (3 : ZMod 116299474006080119380780339)^151431606778750155443724 = 34090637907148732322542849 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 75715803389375077721862) (x := 67937200503197999800845369) h75715803389375077721862).trans (by decide)
  have h227147410168125233165586 : (3 : ZMod 116299474006080119380780339)^227147410168125233165586 = 42534347179135449715084307 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 113573705084062616582793) (x := 101496271026812208637597675) h113573705084062616582793).trans (by decide)
  have h302863213557500310887448 : (3 : ZMod 116299474006080119380780339)^302863213557500310887448 = 48179321648412584283229983 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 151431606778750155443724) (x := 34090637907148732322542849) h151431606778750155443724).trans (by decide)
  have h454294820336250466331173 : (3 : ZMod 116299474006080119380780339)^454294820336250466331173 = 19578276758688586784519528 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 227147410168125233165586) (x := 42534347179135449715084307) h227147410168125233165586).trans (by decide)
  have h605726427115000621774897 : (3 : ZMod 116299474006080119380780339)^605726427115000621774897 = 115498003212860056778300246 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 302863213557500310887448) (x := 48179321648412584283229983) h302863213557500310887448).trans (by decide)
  have h908589640672500932662346 : (3 : ZMod 116299474006080119380780339)^908589640672500932662346 = 59752611401097467037939774 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 454294820336250466331173) (x := 19578276758688586784519528) h454294820336250466331173).trans (by decide)
  have h1211452854230001243549795 : (3 : ZMod 116299474006080119380780339)^1211452854230001243549795 = 87525783801194752819443800 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 605726427115000621774897) (x := 115498003212860056778300246) h605726427115000621774897).trans (by decide)
  have h1817179281345001865324692 : (3 : ZMod 116299474006080119380780339)^1817179281345001865324692 = 96868298475412276927834900 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 908589640672500932662346) (x := 59752611401097467037939774) h908589640672500932662346).trans (by decide)
  have h2422905708460002487099590 : (3 : ZMod 116299474006080119380780339)^2422905708460002487099590 = 48671053535186928495353967 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 1211452854230001243549795) (x := 87525783801194752819443800) h1211452854230001243549795).trans (by decide)
  have h3634358562690003730649385 : (3 : ZMod 116299474006080119380780339)^3634358562690003730649385 = 70826396994607401556396142 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 1817179281345001865324692) (x := 96868298475412276927834900) h1817179281345001865324692).trans (by decide)
  have h4845811416920004974199180 : (3 : ZMod 116299474006080119380780339)^4845811416920004974199180 = 52605456936625655762259201 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 2422905708460002487099590) (x := 48671053535186928495353967) h2422905708460002487099590).trans (by decide)
  have h7268717125380007461298771 : (3 : ZMod 116299474006080119380780339)^7268717125380007461298771 = 27581178889152179118225180 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 3634358562690003730649385) (x := 70826396994607401556396142) h3634358562690003730649385).trans (by decide)
  have h9691622833840009948398361 : (3 : ZMod 116299474006080119380780339)^9691622833840009948398361 = 108961111259756608339189381 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 4845811416920004974199180) (x := 52605456936625655762259201) h4845811416920004974199180).trans (by decide)
  have h14537434250760014922597542 : (3 : ZMod 116299474006080119380780339)^14537434250760014922597542 = 18869174356057545280710809 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 7268717125380007461298771) (x := 27581178889152179118225180) h7268717125380007461298771).trans (by decide)
  have h19383245667680019896796723 : (3 : ZMod 116299474006080119380780339)^19383245667680019896796723 = 22015088238970533124772873 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 9691622833840009948398361) (x := 108961111259756608339189381) h9691622833840009948398361).trans (by decide)
  have h29074868501520029845195084 : (3 : ZMod 116299474006080119380780339)^29074868501520029845195084 = 101622748513433097297598424 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 14537434250760014922597542) (x := 18869174356057545280710809) h14537434250760014922597542).trans (by decide)
  have h38766491335360039793593446 : (3 : ZMod 116299474006080119380780339)^38766491335360039793593446 = 22015088238970533124772872 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 19383245667680019896796723) (x := 22015088238970533124772873) h19383245667680019896796723).trans (by decide)
  have h58149737003040059690390169 : (3 : ZMod 116299474006080119380780339)^58149737003040059690390169 = 116299474006080119380780338 := (doublePowOne (a := (3 : ZMod 116299474006080119380780339)) (e := 29074868501520029845195084) (x := 101622748513433097297598424) h29074868501520029845195084).trans (by decide)
  have h116299474006080119380780338 : (3 : ZMod 116299474006080119380780339)^116299474006080119380780338 = 1 := (doublePow (a := (3 : ZMod 116299474006080119380780339)) (e := 58149737003040059690390169) (x := 116299474006080119380780338) h58149737003040059690390169).trans (by decide)
  apply family 54 3
  · exact h116299474006080119380780338
  · change (3 : ZMod 116299474006080119380780339)^58149737003040059690390169 ≠ 1
    rw [h58149737003040059690390169]
    decide
  · change (3 : ZMod 116299474006080119380780339)^38766491335360039793593446 ≠ 1
    rw [h38766491335360039793593446]
    decide

set_option maxRecDepth 2048 in
private theorem prime_57 : Nat.Prime (2*3^57+1) := by
  have h1 : (3 : ZMod 3140085798164163223281069127)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 3140085798164163223281069127)^2 = 9 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1) (x := 3) h1).trans (by decide)
  have h3 : (3 : ZMod 3140085798164163223281069127)^3 = 27 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1) (x := 3) h1).trans (by decide)
  have h5 : (3 : ZMod 3140085798164163223281069127)^5 = 243 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 2) (x := 9) h2).trans (by decide)
  have h6 : (3 : ZMod 3140085798164163223281069127)^6 = 729 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3) (x := 27) h3).trans (by decide)
  have h10 : (3 : ZMod 3140085798164163223281069127)^10 = 59049 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 5) (x := 243) h5).trans (by decide)
  have h13 : (3 : ZMod 3140085798164163223281069127)^13 = 1594323 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 6) (x := 729) h6).trans (by decide)
  have h20 : (3 : ZMod 3140085798164163223281069127)^20 = 3486784401 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 10) (x := 59049) h10).trans (by decide)
  have h27 : (3 : ZMod 3140085798164163223281069127)^27 = 7625597484987 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 13) (x := 1594323) h13).trans (by decide)
  have h40 : (3 : ZMod 3140085798164163223281069127)^40 = 12157665459056928801 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 20) (x := 3486784401) h20).trans (by decide)
  have h54 : (3 : ZMod 3140085798164163223281069127)^54 = 58149737003040059690390169 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 27) (x := 7625597484987) h27).trans (by decide)
  have h81 : (3 : ZMod 3140085798164163223281069127)^81 = 1570042899082081470425766323 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 40) (x := 12157665459056928801) h40).trans (by decide)
  have h108 : (3 : ZMod 3140085798164163223281069127)^108 = 1568966052100543832757379190 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 54) (x := 58149737003040059690390169) h54).trans (by decide)
  have h162 : (3 : ZMod 3140085798164163223281069127)^162 = 785041391151810023947733122 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 81) (x := 1570042899082081470425766323) h81).trans (by decide)
  have h216 : (3 : ZMod 3140085798164163223281069127)^216 = 1962553254563513695696455874 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 108) (x := 1568966052100543832757379190) h108).trans (by decide)
  have h324 : (3 : ZMod 3140085798164163223281069127)^324 = 2845702754459630572566625888 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 162) (x := 785041391151810023947733122) h162).trans (by decide)
  have h432 : (3 : ZMod 3140085798164163223281069127)^432 = 2477723950113866613209542393 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 216) (x := 1962553254563513695696455874) h216).trans (by decide)
  have h649 : (3 : ZMod 3140085798164163223281069127)^649 = 243785957962940406479643033 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 324) (x := 2845702754459630572566625888) h324).trans (by decide)
  have h865 : (3 : ZMod 3140085798164163223281069127)^865 = 1510150515541657966176952158 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 432) (x := 2477723950113866613209542393) h432).trans (by decide)
  have h1298 : (3 : ZMod 3140085798164163223281069127)^1298 = 496861973268029563376140738 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 649) (x := 243785957962940406479643033) h649).trans (by decide)
  have h1731 : (3 : ZMod 3140085798164163223281069127)^1731 = 1318141368154475928018592718 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 865) (x := 1510150515541657966176952158) h865).trans (by decide)
  have h2597 : (3 : ZMod 3140085798164163223281069127)^2597 = 778452398770392468714984857 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1298) (x := 496861973268029563376140738) h1298).trans (by decide)
  have h3463 : (3 : ZMod 3140085798164163223281069127)^3463 = 2473971431836025372119304534 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1731) (x := 1318141368154475928018592718) h1731).trans (by decide)
  have h5194 : (3 : ZMod 3140085798164163223281069127)^5194 = 37825290939784361977442118 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2597) (x := 778452398770392468714984857) h2597).trans (by decide)
  have h6926 : (3 : ZMod 3140085798164163223281069127)^6926 = 2979141749109275163634054711 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3463) (x := 2473971431836025372119304534) h3463).trans (by decide)
  have h10389 : (3 : ZMod 3140085798164163223281069127)^10389 = 2864098979457320046908401993 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 5194) (x := 37825290939784361977442118) h5194).trans (by decide)
  have h13852 : (3 : ZMod 3140085798164163223281069127)^13852 = 1285951456774557959978848815 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 6926) (x := 2979141749109275163634054711) h6926).trans (by decide)
  have h20779 : (3 : ZMod 3140085798164163223281069127)^20779 = 1753445281368272926801550953 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 10389) (x := 2864098979457320046908401993) h10389).trans (by decide)
  have h27705 : (3 : ZMod 3140085798164163223281069127)^27705 = 2541803483919981288857231134 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 13852) (x := 1285951456774557959978848815) h13852).trans (by decide)
  have h41558 : (3 : ZMod 3140085798164163223281069127)^41558 = 1554823616718626038803219585 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 20779) (x := 1753445281368272926801550953) h20779).trans (by decide)
  have h55411 : (3 : ZMod 3140085798164163223281069127)^55411 = 1023591095218159220900770570 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 27705) (x := 2541803483919981288857231134) h27705).trans (by decide)
  have h83117 : (3 : ZMod 3140085798164163223281069127)^83117 = 2196522119535626598079312175 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 41558) (x := 1554823616718626038803219585) h41558).trans (by decide)
  have h110823 : (3 : ZMod 3140085798164163223281069127)^110823 = 1906420581488087377054682574 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 55411) (x := 1023591095218159220900770570) h55411).trans (by decide)
  have h166234 : (3 : ZMod 3140085798164163223281069127)^166234 = 2964577479017402740814482225 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 83117) (x := 2196522119535626598079312175) h83117).trans (by decide)
  have h221646 : (3 : ZMod 3140085798164163223281069127)^221646 = 41892597185612000550302059 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 110823) (x := 1906420581488087377054682574) h110823).trans (by decide)
  have h332469 : (3 : ZMod 3140085798164163223281069127)^332469 = 2409862379514250282798472273 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 166234) (x := 2964577479017402740814482225) h166234).trans (by decide)
  have h443292 : (3 : ZMod 3140085798164163223281069127)^443292 = 1333869952996819137325958687 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 221646) (x := 41892597185612000550302059) h221646).trans (by decide)
  have h664939 : (3 : ZMod 3140085798164163223281069127)^664939 = 413472925625979480280121668 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 332469) (x := 2409862379514250282798472273) h332469).trans (by decide)
  have h886585 : (3 : ZMod 3140085798164163223281069127)^886585 = 231958507293230234580401512 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 443292) (x := 1333869952996819137325958687) h443292).trans (by decide)
  have h1329878 : (3 : ZMod 3140085798164163223281069127)^1329878 = 2870839940994233245400928699 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 664939) (x := 413472925625979480280121668) h664939).trans (by decide)
  have h1773170 : (3 : ZMod 3140085798164163223281069127)^1773170 = 2301899629407029261515175621 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 886585) (x := 231958507293230234580401512) h886585).trans (by decide)
  have h2659756 : (3 : ZMod 3140085798164163223281069127)^2659756 = 1354290523480635486721453109 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1329878) (x := 2870839940994233245400928699) h1329878).trans (by decide)
  have h3546341 : (3 : ZMod 3140085798164163223281069127)^3546341 = 1030015263799999481099809219 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1773170) (x := 2301899629407029261515175621) h1773170).trans (by decide)
  have h5319512 : (3 : ZMod 3140085798164163223281069127)^5319512 = 1252044172223559086218814460 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2659756) (x := 1354290523480635486721453109) h2659756).trans (by decide)
  have h7092683 : (3 : ZMod 3140085798164163223281069127)^7092683 = 1463433459627758603801870030 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 3546341) (x := 1030015263799999481099809219) h3546341).trans (by decide)
  have h10639024 : (3 : ZMod 3140085798164163223281069127)^10639024 = 802774386858693579361122409 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 5319512) (x := 1252044172223559086218814460) h5319512).trans (by decide)
  have h14185366 : (3 : ZMod 3140085798164163223281069127)^14185366 = 835443916013900449843424283 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 7092683) (x := 1463433459627758603801870030) h7092683).trans (by decide)
  have h21278049 : (3 : ZMod 3140085798164163223281069127)^21278049 = 1495759220911028977322786956 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 10639024) (x := 802774386858693579361122409) h10639024).trans (by decide)
  have h28370732 : (3 : ZMod 3140085798164163223281069127)^28370732 = 1062559083332403958983661260 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 14185366) (x := 835443916013900449843424283) h14185366).trans (by decide)
  have h42556098 : (3 : ZMod 3140085798164163223281069127)^42556098 = 1830834868429175599944813256 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 21278049) (x := 1495759220911028977322786956) h21278049).trans (by decide)
  have h56741464 : (3 : ZMod 3140085798164163223281069127)^56741464 = 2594974925665390938104570142 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 28370732) (x := 1062559083332403958983661260) h28370732).trans (by decide)
  have h85112196 : (3 : ZMod 3140085798164163223281069127)^85112196 = 3033465576147934775732361158 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 42556098) (x := 1830834868429175599944813256) h42556098).trans (by decide)
  have h113482928 : (3 : ZMod 3140085798164163223281069127)^113482928 = 2031777674272246756697734862 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 56741464) (x := 2594974925665390938104570142) h56741464).trans (by decide)
  have h170224392 : (3 : ZMod 3140085798164163223281069127)^170224392 = 2774839883516072625081533748 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 85112196) (x := 3033465576147934775732361158) h85112196).trans (by decide)
  have h226965856 : (3 : ZMod 3140085798164163223281069127)^226965856 = 1719082763382519783691527176 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 113482928) (x := 2031777674272246756697734862) h113482928).trans (by decide)
  have h340448784 : (3 : ZMod 3140085798164163223281069127)^340448784 = 1535100903795347226400759463 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 170224392) (x := 2774839883516072625081533748) h170224392).trans (by decide)
  have h453931712 : (3 : ZMod 3140085798164163223281069127)^453931712 = 2963877332257609651424941001 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 226965856) (x := 1719082763382519783691527176) h226965856).trans (by decide)
  have h680897568 : (3 : ZMod 3140085798164163223281069127)^680897568 = 711169753620114705566496893 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 340448784) (x := 1535100903795347226400759463) h340448784).trans (by decide)
  have h907863425 : (3 : ZMod 3140085798164163223281069127)^907863425 = 1310796321719563101784547085 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 453931712) (x := 2963877332257609651424941001) h453931712).trans (by decide)
  have h1361795137 : (3 : ZMod 3140085798164163223281069127)^1361795137 = 3095746417821328337417782183 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 680897568) (x := 711169753620114705566496893) h680897568).trans (by decide)
  have h1815726850 : (3 : ZMod 3140085798164163223281069127)^1815726850 = 2757924019107798351896861785 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 907863425) (x := 1310796321719563101784547085) h907863425).trans (by decide)
  have h2723590275 : (3 : ZMod 3140085798164163223281069127)^2723590275 = 268340388007692747555161137 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1361795137) (x := 3095746417821328337417782183) h1361795137).trans (by decide)
  have h3631453700 : (3 : ZMod 3140085798164163223281069127)^3631453700 = 2489206641941177075193064549 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1815726850) (x := 2757924019107798351896861785) h1815726850).trans (by decide)
  have h5447180550 : (3 : ZMod 3140085798164163223281069127)^5447180550 = 2989056996606863352575083083 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2723590275) (x := 268340388007692747555161137) h2723590275).trans (by decide)
  have h7262907400 : (3 : ZMod 3140085798164163223281069127)^7262907400 = 2532402601892960712512156562 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3631453700) (x := 2489206641941177075193064549) h3631453700).trans (by decide)
  have h10894361101 : (3 : ZMod 3140085798164163223281069127)^10894361101 = 2789425647580442672732096678 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 5447180550) (x := 2989056996606863352575083083) h5447180550).trans (by decide)
  have h14525814801 : (3 : ZMod 3140085798164163223281069127)^14525814801 = 2652918268727855548169064168 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 7262907400) (x := 2532402601892960712512156562) h7262907400).trans (by decide)
  have h21788722202 : (3 : ZMod 3140085798164163223281069127)^21788722202 = 1868926526362761430208373516 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 10894361101) (x := 2789425647580442672732096678) h10894361101).trans (by decide)
  have h29051629603 : (3 : ZMod 3140085798164163223281069127)^29051629603 = 886701258344120949983210785 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 14525814801) (x := 2652918268727855548169064168) h14525814801).trans (by decide)
  have h43577444405 : (3 : ZMod 3140085798164163223281069127)^43577444405 = 2993919772656658724549825345 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 21788722202) (x := 1868926526362761430208373516) h21788722202).trans (by decide)
  have h58103259207 : (3 : ZMod 3140085798164163223281069127)^58103259207 = 2632926378196939925315044179 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 29051629603) (x := 886701258344120949983210785) h29051629603).trans (by decide)
  have h87154888810 : (3 : ZMod 3140085798164163223281069127)^87154888810 = 2044145010439950175213445909 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 43577444405) (x := 2993919772656658724549825345) h43577444405).trans (by decide)
  have h116206518414 : (3 : ZMod 3140085798164163223281069127)^116206518414 = 2339718810801570386709697711 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 58103259207) (x := 2632926378196939925315044179) h58103259207).trans (by decide)
  have h174309777621 : (3 : ZMod 3140085798164163223281069127)^174309777621 = 2981321168204521977370744967 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 87154888810) (x := 2044145010439950175213445909) h87154888810).trans (by decide)
  have h232413036828 : (3 : ZMod 3140085798164163223281069127)^232413036828 = 2609099089504641208226850432 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 116206518414) (x := 2339718810801570386709697711) h116206518414).trans (by decide)
  have h348619555242 : (3 : ZMod 3140085798164163223281069127)^348619555242 = 1158846523190726528998099139 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 174309777621) (x := 2981321168204521977370744967) h174309777621).trans (by decide)
  have h464826073656 : (3 : ZMod 3140085798164163223281069127)^464826073656 = 620773283616277733602931856 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 232413036828) (x := 2609099089504641208226850432) h232413036828).trans (by decide)
  have h697239110484 : (3 : ZMod 3140085798164163223281069127)^697239110484 = 2175445139883179987952532787 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 348619555242) (x := 1158846523190726528998099139) h348619555242).trans (by decide)
  have h929652147312 : (3 : ZMod 3140085798164163223281069127)^929652147312 = 2960630070633180341998958985 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 464826073656) (x := 620773283616277733602931856) h464826073656).trans (by decide)
  have h1394478220968 : (3 : ZMod 3140085798164163223281069127)^1394478220968 = 1264487255945640359168199407 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 697239110484) (x := 2175445139883179987952532787) h697239110484).trans (by decide)
  have h1859304294624 : (3 : ZMod 3140085798164163223281069127)^1859304294624 = 1812733448391896097481258 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 929652147312) (x := 2960630070633180341998958985) h929652147312).trans (by decide)
  have h2788956441936 : (3 : ZMod 3140085798164163223281069127)^2788956441936 = 1714537919952139051671048266 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1394478220968) (x := 1264487255945640359168199407) h1394478220968).trans (by decide)
  have h3718608589248 : (3 : ZMod 3140085798164163223281069127)^3718608589248 = 976425123594325251437201284 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1859304294624) (x := 1812733448391896097481258) h1859304294624).trans (by decide)
  have h5577912883872 : (3 : ZMod 3140085798164163223281069127)^5577912883872 = 3133041579976099711525698130 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2788956441936) (x := 1714537919952139051671048266) h2788956441936).trans (by decide)
  have h7437217178496 : (3 : ZMod 3140085798164163223281069127)^7437217178496 = 3069768739245462349062859963 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3718608589248) (x := 976425123594325251437201284) h3718608589248).trans (by decide)
  have h11155825767745 : (3 : ZMod 3140085798164163223281069127)^11155825767745 = 481784329234717740172943375 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 5577912883872) (x := 3133041579976099711525698130) h5577912883872).trans (by decide)
  have h14874434356993 : (3 : ZMod 3140085798164163223281069127)^14874434356993 = 2488466546253224034869882450 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 7437217178496) (x := 3069768739245462349062859963) h7437217178496).trans (by decide)
  have h22311651535490 : (3 : ZMod 3140085798164163223281069127)^22311651535490 = 804524700512040416381916316 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 11155825767745) (x := 481784329234717740172943375) h11155825767745).trans (by decide)
  have h29748868713986 : (3 : ZMod 3140085798164163223281069127)^29748868713986 = 3005653670061367033263936418 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 14874434356993) (x := 2488466546253224034869882450) h14874434356993).trans (by decide)
  have h44623303070980 : (3 : ZMod 3140085798164163223281069127)^44623303070980 = 238598678852325175140054890 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 22311651535490) (x := 804524700512040416381916316) h22311651535490).trans (by decide)
  have h59497737427973 : (3 : ZMod 3140085798164163223281069127)^59497737427973 = 2255846340871930984421596204 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 29748868713986) (x := 3005653670061367033263936418) h29748868713986).trans (by decide)
  have h89246606141960 : (3 : ZMod 3140085798164163223281069127)^89246606141960 = 462881128271456904882375629 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 44623303070980) (x := 238598678852325175140054890) h44623303070980).trans (by decide)
  have h118995474855946 : (3 : ZMod 3140085798164163223281069127)^118995474855946 = 582590378332965789603648440 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 59497737427973) (x := 2255846340871930984421596204) h59497737427973).trans (by decide)
  have h178493212283920 : (3 : ZMod 3140085798164163223281069127)^178493212283920 = 2746930622354858017282449275 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 89246606141960) (x := 462881128271456904882375629) h89246606141960).trans (by decide)
  have h237990949711893 : (3 : ZMod 3140085798164163223281069127)^237990949711893 = 2082241236105637282580465125 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 118995474855946) (x := 582590378332965789603648440) h118995474855946).trans (by decide)
  have h356986424567840 : (3 : ZMod 3140085798164163223281069127)^356986424567840 = 2982650819775875058306868715 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 178493212283920) (x := 2746930622354858017282449275) h178493212283920).trans (by decide)
  have h475981899423787 : (3 : ZMod 3140085798164163223281069127)^475981899423787 = 1659778363160732110141085029 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 237990949711893) (x := 2082241236105637282580465125) h237990949711893).trans (by decide)
  have h713972849135680 : (3 : ZMod 3140085798164163223281069127)^713972849135680 = 203930696619733772495189815 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 356986424567840) (x := 2982650819775875058306868715) h356986424567840).trans (by decide)
  have h951963798847574 : (3 : ZMod 3140085798164163223281069127)^951963798847574 = 223792502831554285755516073 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 475981899423787) (x := 1659778363160732110141085029) h475981899423787).trans (by decide)
  have h1427945698271361 : (3 : ZMod 3140085798164163223281069127)^1427945698271361 = 1177560399212055941345643705 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 713972849135680) (x := 203930696619733772495189815) h713972849135680).trans (by decide)
  have h1903927597695148 : (3 : ZMod 3140085798164163223281069127)^1903927597695148 = 669011175286161970007063702 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 951963798847574) (x := 223792502831554285755516073) h951963798847574).trans (by decide)
  have h2855891396542722 : (3 : ZMod 3140085798164163223281069127)^2855891396542722 = 47783081638571176226285233 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1427945698271361) (x := 1177560399212055941345643705) h1427945698271361).trans (by decide)
  have h3807855195390297 : (3 : ZMod 3140085798164163223281069127)^3807855195390297 = 1762426558237412895866380523 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1903927597695148) (x := 669011175286161970007063702) h1903927597695148).trans (by decide)
  have h5711782793085445 : (3 : ZMod 3140085798164163223281069127)^5711782793085445 = 2746158210570324079656809251 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 2855891396542722) (x := 47783081638571176226285233) h2855891396542722).trans (by decide)
  have h7615710390780594 : (3 : ZMod 3140085798164163223281069127)^7615710390780594 = 2428152204496059435413932582 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3807855195390297) (x := 1762426558237412895866380523) h3807855195390297).trans (by decide)
  have h11423565586170891 : (3 : ZMod 3140085798164163223281069127)^11423565586170891 = 2081944014658879189825124169 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 5711782793085445) (x := 2746158210570324079656809251) h5711782793085445).trans (by decide)
  have h15231420781561189 : (3 : ZMod 3140085798164163223281069127)^15231420781561189 = 1668434934456634483897135276 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 7615710390780594) (x := 2428152204496059435413932582) h7615710390780594).trans (by decide)
  have h22847131172341783 : (3 : ZMod 3140085798164163223281069127)^22847131172341783 = 2564469855940627030591229846 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 11423565586170891) (x := 2081944014658879189825124169) h11423565586170891).trans (by decide)
  have h30462841563122378 : (3 : ZMod 3140085798164163223281069127)^30462841563122378 = 542479663870233115581232381 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 15231420781561189) (x := 1668434934456634483897135276) h15231420781561189).trans (by decide)
  have h45694262344683567 : (3 : ZMod 3140085798164163223281069127)^45694262344683567 = 798846652370384199720654994 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 22847131172341783) (x := 2564469855940627030591229846) h22847131172341783).trans (by decide)
  have h60925683126244756 : (3 : ZMod 3140085798164163223281069127)^60925683126244756 = 3106643588516237190698390613 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 30462841563122378) (x := 542479663870233115581232381) h30462841563122378).trans (by decide)
  have h91388524689367134 : (3 : ZMod 3140085798164163223281069127)^91388524689367134 = 2273968845595314200449212065 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 45694262344683567) (x := 798846652370384199720654994) h45694262344683567).trans (by decide)
  have h121851366252489513 : (3 : ZMod 3140085798164163223281069127)^121851366252489513 = 220751073531631210550099120 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 60925683126244756) (x := 3106643588516237190698390613) h60925683126244756).trans (by decide)
  have h182777049378734269 : (3 : ZMod 3140085798164163223281069127)^182777049378734269 = 917282476904021782465770796 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 91388524689367134) (x := 2273968845595314200449212065) h91388524689367134).trans (by decide)
  have h243702732504979026 : (3 : ZMod 3140085798164163223281069127)^243702732504979026 = 529779679373136100390452541 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 121851366252489513) (x := 220751073531631210550099120) h121851366252489513).trans (by decide)
  have h365554098757468539 : (3 : ZMod 3140085798164163223281069127)^365554098757468539 = 623108167437357080972611357 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 182777049378734269) (x := 917282476904021782465770796) h182777049378734269).trans (by decide)
  have h487405465009958052 : (3 : ZMod 3140085798164163223281069127)^487405465009958052 = 939451727590620011143341722 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 243702732504979026) (x := 529779679373136100390452541) h243702732504979026).trans (by decide)
  have h731108197514937078 : (3 : ZMod 3140085798164163223281069127)^731108197514937078 = 1065369470857000087119339578 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 365554098757468539) (x := 623108167437357080972611357) h365554098757468539).trans (by decide)
  have h974810930019916104 : (3 : ZMod 3140085798164163223281069127)^974810930019916104 = 3096058656382081483981493710 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 487405465009958052) (x := 939451727590620011143341722) h487405465009958052).trans (by decide)
  have h1462216395029874156 : (3 : ZMod 3140085798164163223281069127)^1462216395029874156 = 687982446485733831599406162 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 731108197514937078) (x := 1065369470857000087119339578) h731108197514937078).trans (by decide)
  have h1949621860039832209 : (3 : ZMod 3140085798164163223281069127)^1949621860039832209 = 1102208473349165981158129791 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 974810930019916104) (x := 3096058656382081483981493710) h974810930019916104).trans (by decide)
  have h2924432790059748313 : (3 : ZMod 3140085798164163223281069127)^2924432790059748313 = 684906284129781910269439555 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1462216395029874156) (x := 687982446485733831599406162) h1462216395029874156).trans (by decide)
  have h3899243720079664418 : (3 : ZMod 3140085798164163223281069127)^3899243720079664418 = 2386334819342290037769509441 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1949621860039832209) (x := 1102208473349165981158129791) h1949621860039832209).trans (by decide)
  have h5848865580119496627 : (3 : ZMod 3140085798164163223281069127)^5848865580119496627 = 350970838553393817953811067 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 2924432790059748313) (x := 684906284129781910269439555) h2924432790059748313).trans (by decide)
  have h7798487440159328836 : (3 : ZMod 3140085798164163223281069127)^7798487440159328836 = 2625065030019140386423021611 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3899243720079664418) (x := 2386334819342290037769509441) h3899243720079664418).trans (by decide)
  have h11697731160238993254 : (3 : ZMod 3140085798164163223281069127)^11697731160238993254 = 829285621015841322900312085 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 5848865580119496627) (x := 350970838553393817953811067) h5848865580119496627).trans (by decide)
  have h15596974880318657672 : (3 : ZMod 3140085798164163223281069127)^15596974880318657672 = 1543898909701921614294169729 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 7798487440159328836) (x := 2625065030019140386423021611) h7798487440159328836).trans (by decide)
  have h23395462320477986509 : (3 : ZMod 3140085798164163223281069127)^23395462320477986509 = 2120341777757556630516219703 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 11697731160238993254) (x := 829285621015841322900312085) h11697731160238993254).trans (by decide)
  have h31193949760637315345 : (3 : ZMod 3140085798164163223281069127)^31193949760637315345 = 794670838932220244742928278 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 15596974880318657672) (x := 1543898909701921614294169729) h15596974880318657672).trans (by decide)
  have h46790924640955973018 : (3 : ZMod 3140085798164163223281069127)^46790924640955973018 = 3127441473278172717204198185 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 23395462320477986509) (x := 2120341777757556630516219703) h23395462320477986509).trans (by decide)
  have h62387899521274630691 : (3 : ZMod 3140085798164163223281069127)^62387899521274630691 = 2112203911427792168924263207 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 31193949760637315345) (x := 794670838932220244742928278) h31193949760637315345).trans (by decide)
  have h93581849281911946036 : (3 : ZMod 3140085798164163223281069127)^93581849281911946036 = 140353194699183963565189679 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 46790924640955973018) (x := 3127441473278172717204198185) h46790924640955973018).trans (by decide)
  have h124775799042549261382 : (3 : ZMod 3140085798164163223281069127)^124775799042549261382 = 302359344947779363179244328 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 62387899521274630691) (x := 2112203911427792168924263207) h62387899521274630691).trans (by decide)
  have h187163698563823892073 : (3 : ZMod 3140085798164163223281069127)^187163698563823892073 = 1448894241952814632005748928 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 93581849281911946036) (x := 140353194699183963565189679) h93581849281911946036).trans (by decide)
  have h249551598085098522764 : (3 : ZMod 3140085798164163223281069127)^249551598085098522764 = 568391725261656027860532911 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 124775799042549261382) (x := 302359344947779363179244328) h124775799042549261382).trans (by decide)
  have h374327397127647784147 : (3 : ZMod 3140085798164163223281069127)^374327397127647784147 = 715108423604691198771841941 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 187163698563823892073) (x := 1448894241952814632005748928) h187163698563823892073).trans (by decide)
  have h499103196170197045529 : (3 : ZMod 3140085798164163223281069127)^499103196170197045529 = 2496004558303346301659499745 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 249551598085098522764) (x := 568391725261656027860532911) h249551598085098522764).trans (by decide)
  have h748654794255295568294 : (3 : ZMod 3140085798164163223281069127)^748654794255295568294 = 1936322058855772603932157884 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 374327397127647784147) (x := 715108423604691198771841941) h374327397127647784147).trans (by decide)
  have h998206392340394091059 : (3 : ZMod 3140085798164163223281069127)^998206392340394091059 = 1274166528472491834238905298 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 499103196170197045529) (x := 2496004558303346301659499745) h499103196170197045529).trans (by decide)
  have h1497309588510591136589 : (3 : ZMod 3140085798164163223281069127)^1497309588510591136589 = 3068010592644054154734065471 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 748654794255295568294) (x := 1936322058855772603932157884) h748654794255295568294).trans (by decide)
  have h1996412784680788182119 : (3 : ZMod 3140085798164163223281069127)^1996412784680788182119 = 2143229957326333206211094518 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 998206392340394091059) (x := 1274166528472491834238905298) h998206392340394091059).trans (by decide)
  have h2994619177021182273179 : (3 : ZMod 3140085798164163223281069127)^2994619177021182273179 = 956594229397743095334187737 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1497309588510591136589) (x := 3068010592644054154734065471) h1497309588510591136589).trans (by decide)
  have h3992825569361576364238 : (3 : ZMod 3140085798164163223281069127)^3992825569361576364238 = 1632010840398810785614732362 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1996412784680788182119) (x := 2143229957326333206211094518) h1996412784680788182119).trans (by decide)
  have h5989238354042364546358 : (3 : ZMod 3140085798164163223281069127)^5989238354042364546358 = 2517431942717122193974916038 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2994619177021182273179) (x := 956594229397743095334187737) h2994619177021182273179).trans (by decide)
  have h7985651138723152728477 : (3 : ZMod 3140085798164163223281069127)^7985651138723152728477 = 3074754407883945705407271039 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 3992825569361576364238) (x := 1632010840398810785614732362) h3992825569361576364238).trans (by decide)
  have h11978476708084729092716 : (3 : ZMod 3140085798164163223281069127)^11978476708084729092716 = 116009035883614171921085438 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 5989238354042364546358) (x := 2517431942717122193974916038) h5989238354042364546358).trans (by decide)
  have h15971302277446305456955 : (3 : ZMod 3140085798164163223281069127)^15971302277446305456955 = 795908158229259848564655341 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 7985651138723152728477) (x := 3074754407883945705407271039) h7985651138723152728477).trans (by decide)
  have h23956953416169458185432 : (3 : ZMod 3140085798164163223281069127)^23956953416169458185432 = 1053607147669692357338321297 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 11978476708084729092716) (x := 116009035883614171921085438) h11978476708084729092716).trans (by decide)
  have h31942604554892610913910 : (3 : ZMod 3140085798164163223281069127)^31942604554892610913910 = 1641421811374968519131796314 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 15971302277446305456955) (x := 795908158229259848564655341) h15971302277446305456955).trans (by decide)
  have h47913906832338916370865 : (3 : ZMod 3140085798164163223281069127)^47913906832338916370865 = 2774342251437764574268645712 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 23956953416169458185432) (x := 1053607147669692357338321297) h23956953416169458185432).trans (by decide)
  have h63885209109785221827821 : (3 : ZMod 3140085798164163223281069127)^63885209109785221827821 = 2822978974959081393904614540 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 31942604554892610913910) (x := 1641421811374968519131796314) h31942604554892610913910).trans (by decide)
  have h95827813664677832741731 : (3 : ZMod 3140085798164163223281069127)^95827813664677832741731 = 2350618581026727585412154654 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 47913906832338916370865) (x := 2774342251437764574268645712) h47913906832338916370865).trans (by decide)
  have h127770418219570443655642 : (3 : ZMod 3140085798164163223281069127)^127770418219570443655642 = 1759153275390808371989460888 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 63885209109785221827821) (x := 2822978974959081393904614540) h63885209109785221827821).trans (by decide)
  have h191655627329355665483463 : (3 : ZMod 3140085798164163223281069127)^191655627329355665483463 = 318571568320861392550831779 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 95827813664677832741731) (x := 2350618581026727585412154654) h95827813664677832741731).trans (by decide)
  have h255540836439140887311284 : (3 : ZMod 3140085798164163223281069127)^255540836439140887311284 = 1082291128467411259560292525 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 127770418219570443655642) (x := 1759153275390808371989460888) h127770418219570443655642).trans (by decide)
  have h383311254658711330966927 : (3 : ZMod 3140085798164163223281069127)^383311254658711330966927 = 2347900088795246953202411037 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 191655627329355665483463) (x := 318571568320861392550831779) h191655627329355665483463).trans (by decide)
  have h511081672878281774622569 : (3 : ZMod 3140085798164163223281069127)^511081672878281774622569 = 1242757572613184835177085365 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 255540836439140887311284) (x := 1082291128467411259560292525) h255540836439140887311284).trans (by decide)
  have h766622509317422661933854 : (3 : ZMod 3140085798164163223281069127)^766622509317422661933854 = 192952537949135243559500422 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 383311254658711330966927) (x := 2347900088795246953202411037) h383311254658711330966927).trans (by decide)
  have h1022163345756563549245139 : (3 : ZMod 3140085798164163223281069127)^1022163345756563549245139 = 1748381577722777791992013780 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 511081672878281774622569) (x := 1242757572613184835177085365) h511081672878281774622569).trans (by decide)
  have h1533245018634845323867709 : (3 : ZMod 3140085798164163223281069127)^1533245018634845323867709 = 847153807779145465394676077 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 766622509317422661933854) (x := 192952537949135243559500422) h766622509317422661933854).trans (by decide)
  have h2044326691513127098490279 : (3 : ZMod 3140085798164163223281069127)^2044326691513127098490279 = 426039954560138094852532714 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1022163345756563549245139) (x := 1748381577722777791992013780) h1022163345756563549245139).trans (by decide)
  have h3066490037269690647735419 : (3 : ZMod 3140085798164163223281069127)^3066490037269690647735419 = 336748815969162869395967480 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 1533245018634845323867709) (x := 847153807779145465394676077) h1533245018634845323867709).trans (by decide)
  have h4088653383026254196980558 : (3 : ZMod 3140085798164163223281069127)^4088653383026254196980558 = 2981857648961226777210577364 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 2044326691513127098490279) (x := 426039954560138094852532714) h2044326691513127098490279).trans (by decide)
  have h6132980074539381295470838 : (3 : ZMod 3140085798164163223281069127)^6132980074539381295470838 = 2604428921559023363460107732 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 3066490037269690647735419) (x := 336748815969162869395967480) h3066490037269690647735419).trans (by decide)
  have h8177306766052508393961117 : (3 : ZMod 3140085798164163223281069127)^8177306766052508393961117 = 2136014579524744637703828033 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 4088653383026254196980558) (x := 2981857648961226777210577364) h4088653383026254196980558).trans (by decide)
  have h12265960149078762590941676 : (3 : ZMod 3140085798164163223281069127)^12265960149078762590941676 = 153874528226449153866841188 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 6132980074539381295470838) (x := 2604428921559023363460107732) h6132980074539381295470838).trans (by decide)
  have h16354613532105016787922235 : (3 : ZMod 3140085798164163223281069127)^16354613532105016787922235 = 298001649906607243937308749 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 8177306766052508393961117) (x := 2136014579524744637703828033) h8177306766052508393961117).trans (by decide)
  have h24531920298157525181883352 : (3 : ZMod 3140085798164163223281069127)^24531920298157525181883352 = 1556763791365528950103775528 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 12265960149078762590941676) (x := 153874528226449153866841188) h12265960149078762590941676).trans (by decide)
  have h32709227064210033575844470 : (3 : ZMod 3140085798164163223281069127)^32709227064210033575844470 = 1690703392648515499559924989 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 16354613532105016787922235) (x := 298001649906607243937308749) h16354613532105016787922235).trans (by decide)
  have h49063840596315050363766705 : (3 : ZMod 3140085798164163223281069127)^49063840596315050363766705 = 1237844522119325371568840632 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 24531920298157525181883352) (x := 1556763791365528950103775528) h24531920298157525181883352).trans (by decide)
  have h65418454128420067151688940 : (3 : ZMod 3140085798164163223281069127)^65418454128420067151688940 = 1790827940467898932923266622 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 32709227064210033575844470) (x := 1690703392648515499559924989) h32709227064210033575844470).trans (by decide)
  have h98127681192630100727533410 : (3 : ZMod 3140085798164163223281069127)^98127681192630100727533410 = 2800692743139447735079794092 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 49063840596315050363766705) (x := 1237844522119325371568840632) h49063840596315050363766705).trans (by decide)
  have h130836908256840134303377880 : (3 : ZMod 3140085798164163223281069127)^130836908256840134303377880 = 3121217769787605839925709068 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 65418454128420067151688940) (x := 1790827940467898932923266622) h65418454128420067151688940).trans (by decide)
  have h196255362385260201455066820 : (3 : ZMod 3140085798164163223281069127)^196255362385260201455066820 = 1801219485621696716064226795 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 98127681192630100727533410) (x := 2800692743139447735079794092) h98127681192630100727533410).trans (by decide)
  have h261673816513680268606755760 : (3 : ZMod 3140085798164163223281069127)^261673816513680268606755760 = 2289714142210107520655256066 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 130836908256840134303377880) (x := 3121217769787605839925709068) h130836908256840134303377880).trans (by decide)
  have h392510724770520402910133640 : (3 : ZMod 3140085798164163223281069127)^392510724770520402910133640 = 3052300909202560934465667867 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 196255362385260201455066820) (x := 1801219485621696716064226795) h196255362385260201455066820).trans (by decide)
  have h523347633027360537213511521 : (3 : ZMod 3140085798164163223281069127)^523347633027360537213511521 = 2551114967862167107877439182 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 261673816513680268606755760) (x := 2289714142210107520655256066) h261673816513680268606755760).trans (by decide)
  have h785021449541040805820267281 : (3 : ZMod 3140085798164163223281069127)^785021449541040805820267281 = 1439342486256051818029443006 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 392510724770520402910133640) (x := 3052300909202560934465667867) h392510724770520402910133640).trans (by decide)
  have h1046695266054721074427023042 : (3 : ZMod 3140085798164163223281069127)^1046695266054721074427023042 = 2551114967862167107877439181 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 523347633027360537213511521) (x := 2551114967862167107877439182) h523347633027360537213511521).trans (by decide)
  have h1570042899082081611640534563 : (3 : ZMod 3140085798164163223281069127)^1570042899082081611640534563 = 3140085798164163223281069126 := (doublePowOne (a := (3 : ZMod 3140085798164163223281069127)) (e := 785021449541040805820267281) (x := 1439342486256051818029443006) h785021449541040805820267281).trans (by decide)
  have h3140085798164163223281069126 : (3 : ZMod 3140085798164163223281069127)^3140085798164163223281069126 = 1 := (doublePow (a := (3 : ZMod 3140085798164163223281069127)) (e := 1570042899082081611640534563) (x := 3140085798164163223281069126) h1570042899082081611640534563).trans (by decide)
  apply family 57 3
  · exact h3140085798164163223281069126
  · change (3 : ZMod 3140085798164163223281069127)^1570042899082081611640534563 ≠ 1
    rw [h1570042899082081611640534563]
    decide
  · change (3 : ZMod 3140085798164163223281069127)^1046695266054721074427023042 ≠ 1
    rw [h1046695266054721074427023042]
    decide

set_option maxRecDepth 2048 in
private theorem prime_60 : Nat.Prime (2*3^60+1) := by
  have h1 : (3 : ZMod 84782316550432407028588866403)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 84782316550432407028588866403)^2 = 9 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1) (x := 3) h1).trans (by decide)
  have h4 : (3 : ZMod 84782316550432407028588866403)^4 = 81 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 2) (x := 9) h2).trans (by decide)
  have h5 : (3 : ZMod 84782316550432407028588866403)^5 = 243 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2) (x := 9) h2).trans (by decide)
  have h8 : (3 : ZMod 84782316550432407028588866403)^8 = 6561 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 4) (x := 81) h4).trans (by decide)
  have h11 : (3 : ZMod 84782316550432407028588866403)^11 = 177147 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 5) (x := 243) h5).trans (by decide)
  have h17 : (3 : ZMod 84782316550432407028588866403)^17 = 129140163 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 8) (x := 6561) h8).trans (by decide)
  have h22 : (3 : ZMod 84782316550432407028588866403)^22 = 31381059609 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 11) (x := 177147) h11).trans (by decide)
  have h34 : (3 : ZMod 84782316550432407028588866403)^34 = 16677181699666569 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 17) (x := 129140163) h17).trans (by decide)
  have h45 : (3 : ZMod 84782316550432407028588866403)^45 = 2954312706550833698643 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 22) (x := 31381059609) h22).trans (by decide)
  have h68 : (3 : ZMod 84782316550432407028588866403)^68 = 42391158275216203514294429921 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 34) (x := 16677181699666569) h34).trans (by decide)
  have h91 : (3 : ZMod 84782316550432407028588866403)^91 = 42391158275215894677596291228 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 45) (x := 2954312706550833698643) h45).trans (by decide)
  have h136 : (3 : ZMod 84782316550432407028588866403)^136 = 21195579137608101757157978281 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 68) (x := 42391158275216203514294429921) h68).trans (by decide)
  have h182 : (3 : ZMod 84782316550432407028588866403)^182 = 31793368706412152635720824900 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 91) (x := 42391158275215894677596291228) h91).trans (by decide)
  have h273 : (3 : ZMod 84782316550432407028588866403)^273 = 79483421766030729030587471973 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 136) (x := 21195579137608101757157978281) h136).trans (by decide)
  have h365 : (3 : ZMod 84782316550432407028588866403)^365 = 19870855441507595397325515567 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 182) (x := 31793368706412152635720824900) h182).trans (by decide)
  have h547 : (3 : ZMod 84782316550432407028588866403)^547 = 30634235472324209570876836489 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 273) (x := 79483421766030729030587471973) h273).trans (by decide)
  have h730 : (3 : ZMod 84782316550432407028588866403)^730 = 76771877950574657634042017956 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 365) (x := 19870855441507595397325515567) h365).trans (by decide)
  have h1095 : (3 : ZMod 84782316550432407028588866403)^1095 = 74238537933105110193494316769 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 547) (x := 30634235472324209570876836489) h547).trans (by decide)
  have h1461 : (3 : ZMod 84782316550432407028588866403)^1461 = 15021588689257908189564651405 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 730) (x := 76771877950574657634042017956) h730).trans (by decide)
  have h2191 : (3 : ZMod 84782316550432407028588866403)^2191 = 77976606739952454987597812560 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1095) (x := 74238537933105110193494316769) h1095).trans (by decide)
  have h2922 : (3 : ZMod 84782316550432407028588866403)^2922 = 35082883814218675208630271894 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1461) (x := 15021588689257908189564651405) h1461).trans (by decide)
  have h4383 : (3 : ZMod 84782316550432407028588866403)^4383 = 31560945628543746569754619 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2191) (x := 77976606739952454987597812560) h2191).trans (by decide)
  have h5844 : (3 : ZMod 84782316550432407028588866403)^5844 = 55898390331593112514177075855 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 2922) (x := 35082883814218675208630271894) h2922).trans (by decide)
  have h8766 : (3 : ZMod 84782316550432407028588866403)^8766 = 66874414657911502640912594054 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 4383) (x := 31560945628543746569754619) h4383).trans (by decide)
  have h11688 : (3 : ZMod 84782316550432407028588866403)^11688 = 67340618716735160850078081382 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 5844) (x := 55898390331593112514177075855) h5844).trans (by decide)
  have h17532 : (3 : ZMod 84782316550432407028588866403)^17532 = 18358895217491252971247043181 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 8766) (x := 66874414657911502640912594054) h8766).trans (by decide)
  have h23376 : (3 : ZMod 84782316550432407028588866403)^23376 = 28189205054889405026939176046 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 11688) (x := 67340618716735160850078081382) h11688).trans (by decide)
  have h35065 : (3 : ZMod 84782316550432407028588866403)^35065 = 44662376456268007558867708885 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 17532) (x := 18358895217491252971247043181) h17532).trans (by decide)
  have h46753 : (3 : ZMod 84782316550432407028588866403)^46753 = 28896738625738247417605152284 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 23376) (x := 28189205054889405026939176046) h23376).trans (by decide)
  have h70130 : (3 : ZMod 84782316550432407028588866403)^70130 = 61004648385857572873989950806 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 35065) (x := 44662376456268007558867708885) h35065).trans (by decide)
  have h93507 : (3 : ZMod 84782316550432407028588866403)^93507 = 50244213914748662089417254974 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 46753) (x := 28896738625738247417605152284) h46753).trans (by decide)
  have h140260 : (3 : ZMod 84782316550432407028588866403)^140260 = 52162149049291910101811097164 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 70130) (x := 61004648385857572873989950806) h70130).trans (by decide)
  have h187014 : (3 : ZMod 84782316550432407028588866403)^187014 = 12594169806733008821831754485 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 93507) (x := 50244213914748662089417254974) h93507).trans (by decide)
  have h280521 : (3 : ZMod 84782316550432407028588866403)^280521 = 46934224758676482235587922020 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 140260) (x := 52162149049291910101811097164) h140260).trans (by decide)
  have h374028 : (3 : ZMod 84782316550432407028588866403)^374028 = 58307448555379685190472025875 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 187014) (x := 12594169806733008821831754485) h187014).trans (by decide)
  have h561042 : (3 : ZMod 84782316550432407028588866403)^561042 = 82106689568226666459403005829 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 280521) (x := 46934224758676482235587922020) h280521).trans (by decide)
  have h748056 : (3 : ZMod 84782316550432407028588866403)^748056 = 59511918520668382407061260944 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 374028) (x := 58307448555379685190472025875) h374028).trans (by decide)
  have h1122084 : (3 : ZMod 84782316550432407028588866403)^1122084 = 26129135356385227715768395389 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 561042) (x := 82106689568226666459403005829) h561042).trans (by decide)
  have h1496112 : (3 : ZMod 84782316550432407028588866403)^1496112 = 4839193400103224752760391863 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 748056) (x := 59511918520668382407061260944) h748056).trans (by decide)
  have h2244169 : (3 : ZMod 84782316550432407028588866403)^2244169 = 39116718868971361322213083571 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1122084) (x := 26129135356385227715768395389) h1122084).trans (by decide)
  have h2992225 : (3 : ZMod 84782316550432407028588866403)^2992225 = 20419374595769406019818263943 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1496112) (x := 4839193400103224752760391863) h1496112).trans (by decide)
  have h4488338 : (3 : ZMod 84782316550432407028588866403)^4488338 = 5208247688273680057659962743 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 2244169) (x := 39116718868971361322213083571) h2244169).trans (by decide)
  have h5984451 : (3 : ZMod 84782316550432407028588866403)^5984451 = 38064900798726267265961288628 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2992225) (x := 20419374595769406019818263943) h2992225).trans (by decide)
  have h8976676 : (3 : ZMod 84782316550432407028588866403)^8976676 = 10848417703556431973674315248 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 4488338) (x := 5208247688273680057659962743) h4488338).trans (by decide)
  have h11968902 : (3 : ZMod 84782316550432407028588866403)^11968902 = 66924237066267928944184217977 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 5984451) (x := 38064900798726267265961288628) h5984451).trans (by decide)
  have h17953353 : (3 : ZMod 84782316550432407028588866403)^17953353 = 29123835352491799514929409210 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 8976676) (x := 10848417703556431973674315248) h8976676).trans (by decide)
  have h23937805 : (3 : ZMod 84782316550432407028588866403)^23937805 = 48273426776133326943605453000 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 11968902) (x := 66924237066267928944184217977) h11968902).trans (by decide)
  have h35906707 : (3 : ZMod 84782316550432407028588866403)^35906707 = 59796742375091142864664562098 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 17953353) (x := 29123835352491799514929409210) h17953353).trans (by decide)
  have h47875610 : (3 : ZMod 84782316550432407028588866403)^47875610 = 28009765660325033993967760064 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 23937805) (x := 48273426776133326943605453000) h23937805).trans (by decide)
  have h71813415 : (3 : ZMod 84782316550432407028588866403)^71813415 = 57630968723879414240345789890 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 35906707) (x := 59796742375091142864664562098) h35906707).trans (by decide)
  have h95751220 : (3 : ZMod 84782316550432407028588866403)^95751220 = 68144608001021427280756760116 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 47875610) (x := 28009765660325033993967760064) h47875610).trans (by decide)
  have h143626830 : (3 : ZMod 84782316550432407028588866403)^143626830 = 21921006493317452794164771785 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 71813415) (x := 57630968723879414240345789890) h71813415).trans (by decide)
  have h191502441 : (3 : ZMod 84782316550432407028588866403)^191502441 = 16863991371182991750420595212 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 95751220) (x := 68144608001021427280756760116) h95751220).trans (by decide)
  have h287253661 : (3 : ZMod 84782316550432407028588866403)^287253661 = 11779478685431540365793688718 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 143626830) (x := 21921006493317452794164771785) h143626830).trans (by decide)
  have h383004882 : (3 : ZMod 84782316550432407028588866403)^383004882 = 26940344001793079299858739377 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 191502441) (x := 16863991371182991750420595212) h191502441).trans (by decide)
  have h574507323 : (3 : ZMod 84782316550432407028588866403)^574507323 = 55426484374218304445201985386 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 287253661) (x := 11779478685431540365793688718) h287253661).trans (by decide)
  have h766009764 : (3 : ZMod 84782316550432407028588866403)^766009764 = 52222243051854330415873745105 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 383004882) (x := 26940344001793079299858739377) h383004882).trans (by decide)
  have h1149014647 : (3 : ZMod 84782316550432407028588866403)^1149014647 = 23030513768312498977537541306 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 574507323) (x := 55426484374218304445201985386) h574507323).trans (by decide)
  have h1532019529 : (3 : ZMod 84782316550432407028588866403)^1532019529 = 80566190346411316560877185890 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 766009764) (x := 52222243051854330415873745105) h766009764).trans (by decide)
  have h2298029294 : (3 : ZMod 84782316550432407028588866403)^2298029294 = 32848441711019196824077254712 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1149014647) (x := 23030513768312498977537541306) h1149014647).trans (by decide)
  have h3064039059 : (3 : ZMod 84782316550432407028588866403)^3064039059 = 3711129321865335610753463179 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1532019529) (x := 80566190346411316560877185890) h1532019529).trans (by decide)
  have h4596058589 : (3 : ZMod 84782316550432407028588866403)^4596058589 = 69313468362851733917674527297 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2298029294) (x := 32848441711019196824077254712) h2298029294).trans (by decide)
  have h6128078119 : (3 : ZMod 84782316550432407028588866403)^6128078119 = 73921727575920104264006030652 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 3064039059) (x := 3711129321865335610753463179) h3064039059).trans (by decide)
  have h9192117179 : (3 : ZMod 84782316550432407028588866403)^9192117179 = 21545158689496013274743810440 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 4596058589) (x := 69313468362851733917674527297) h4596058589).trans (by decide)
  have h12256156238 : (3 : ZMod 84782316550432407028588866403)^12256156238 = 80005575040010974749628496416 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 6128078119) (x := 73921727575920104264006030652) h6128078119).trans (by decide)
  have h18384234358 : (3 : ZMod 84782316550432407028588866403)^18384234358 = 39402227237173080819042521376 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 9192117179) (x := 21545158689496013274743810440) h9192117179).trans (by decide)
  have h24512312477 : (3 : ZMod 84782316550432407028588866403)^24512312477 = 7060396954359697569254279270 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 12256156238) (x := 80005575040010974749628496416) h12256156238).trans (by decide)
  have h36768468716 : (3 : ZMod 84782316550432407028588866403)^36768468716 = 3620222802277364373244245716 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 18384234358) (x := 39402227237173080819042521376) h18384234358).trans (by decide)
  have h49024624955 : (3 : ZMod 84782316550432407028588866403)^49024624955 = 56428315580713082764508129764 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 24512312477) (x := 7060396954359697569254279270) h24512312477).trans (by decide)
  have h73536937433 : (3 : ZMod 84782316550432407028588866403)^73536937433 = 38040177086503387804700423707 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 36768468716) (x := 3620222802277364373244245716) h36768468716).trans (by decide)
  have h98049249911 : (3 : ZMod 84782316550432407028588866403)^98049249911 = 62048022633098007856180877229 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 49024624955) (x := 56428315580713082764508129764) h49024624955).trans (by decide)
  have h147073874867 : (3 : ZMod 84782316550432407028588866403)^147073874867 = 13783416311015011126755300906 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 73536937433) (x := 38040177086503387804700423707) h73536937433).trans (by decide)
  have h196098499823 : (3 : ZMod 84782316550432407028588866403)^196098499823 = 6449733840450744727691330744 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 98049249911) (x := 62048022633098007856180877229) h98049249911).trans (by decide)
  have h294147749735 : (3 : ZMod 84782316550432407028588866403)^294147749735 = 77984760169298271899813017601 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 147073874867) (x := 13783416311015011126755300906) h147073874867).trans (by decide)
  have h392196999647 : (3 : ZMod 84782316550432407028588866403)^392196999647 = 32127115409326449291703233841 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 196098499823) (x := 6449733840450744727691330744) h196098499823).trans (by decide)
  have h588295499470 : (3 : ZMod 84782316550432407028588866403)^588295499470 = 63747390395670031433397451012 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 294147749735) (x := 77984760169298271899813017601) h294147749735).trans (by decide)
  have h784393999294 : (3 : ZMod 84782316550432407028588866403)^784393999294 = 376414050834927837631105984 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 392196999647) (x := 32127115409326449291703233841) h392196999647).trans (by decide)
  have h1176590998941 : (3 : ZMod 84782316550432407028588866403)^1176590998941 = 46437406082917622225624122579 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 588295499470) (x := 63747390395670031433397451012) h588295499470).trans (by decide)
  have h1568787998589 : (3 : ZMod 84782316550432407028588866403)^1568787998589 = 21424762215798679344595542575 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 784393999294) (x := 376414050834927837631105984) h784393999294).trans (by decide)
  have h2353181997883 : (3 : ZMod 84782316550432407028588866403)^2353181997883 = 27703407729252376613148302277 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1176590998941) (x := 46437406082917622225624122579) h1176590998941).trans (by decide)
  have h3137575997178 : (3 : ZMod 84782316550432407028588866403)^3137575997178 = 21015573924727426960424675892 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1568787998589) (x := 21424762215798679344595542575) h1568787998589).trans (by decide)
  have h4706363995767 : (3 : ZMod 84782316550432407028588866403)^4706363995767 = 83246709273591497260175996735 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2353181997883) (x := 27703407729252376613148302277) h2353181997883).trans (by decide)
  have h6275151994356 : (3 : ZMod 84782316550432407028588866403)^6275151994356 = 44346750411403997161704789477 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 3137575997178) (x := 21015573924727426960424675892) h3137575997178).trans (by decide)
  have h9412727991534 : (3 : ZMod 84782316550432407028588866403)^9412727991534 = 31180514686358466510399371911 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 4706363995767) (x := 83246709273591497260175996735) h4706363995767).trans (by decide)
  have h12550303988713 : (3 : ZMod 84782316550432407028588866403)^12550303988713 = 3388385082214894935863340753 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 6275151994356) (x := 44346750411403997161704789477) h6275151994356).trans (by decide)
  have h18825455983069 : (3 : ZMod 84782316550432407028588866403)^18825455983069 = 66818378533053121126346605250 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 9412727991534) (x := 31180514686358466510399371911) h9412727991534).trans (by decide)
  have h25100607977426 : (3 : ZMod 84782316550432407028588866403)^25100607977426 = 24628445102906813454979246924 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 12550303988713) (x := 3388385082214894935863340753) h12550303988713).trans (by decide)
  have h37650911966139 : (3 : ZMod 84782316550432407028588866403)^37650911966139 = 82787827547532744572594782887 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 18825455983069) (x := 66818378533053121126346605250) h18825455983069).trans (by decide)
  have h50201215954852 : (3 : ZMod 84782316550432407028588866403)^50201215954852 = 9729026395532292214626914939 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 25100607977426) (x := 24628445102906813454979246924) h25100607977426).trans (by decide)
  have h75301823932278 : (3 : ZMod 84782316550432407028588866403)^75301823932278 = 69163698023621368678577426108 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 37650911966139) (x := 82787827547532744572594782887) h37650911966139).trans (by decide)
  have h100402431909705 : (3 : ZMod 84782316550432407028588866403)^100402431909705 = 65154655225466719588090810732 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 50201215954852) (x := 9729026395532292214626914939) h50201215954852).trans (by decide)
  have h150603647864557 : (3 : ZMod 84782316550432407028588866403)^150603647864557 = 50474742259732571678289982764 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 75301823932278) (x := 69163698023621368678577426108) h75301823932278).trans (by decide)
  have h200804863819410 : (3 : ZMod 84782316550432407028588866403)^200804863819410 = 45305176616490759015466701062 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 100402431909705) (x := 65154655225466719588090810732) h100402431909705).trans (by decide)
  have h301207295729115 : (3 : ZMod 84782316550432407028588866403)^301207295729115 = 5566994997811640672809011510 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 150603647864557) (x := 50474742259732571678289982764) h150603647864557).trans (by decide)
  have h401609727638820 : (3 : ZMod 84782316550432407028588866403)^401609727638820 = 72931973129569073377987967494 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 200804863819410) (x := 45305176616490759015466701062) h200804863819410).trans (by decide)
  have h602414591458230 : (3 : ZMod 84782316550432407028588866403)^602414591458230 = 40563902155260660077662819349 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 301207295729115) (x := 5566994997811640672809011510) h301207295729115).trans (by decide)
  have h803219455277640 : (3 : ZMod 84782316550432407028588866403)^803219455277640 = 27258932411342495668310680004 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 401609727638820) (x := 72931973129569073377987967494) h401609727638820).trans (by decide)
  have h1204829182916461 : (3 : ZMod 84782316550432407028588866403)^1204829182916461 = 55918117701378927329375771582 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 602414591458230) (x := 40563902155260660077662819349) h602414591458230).trans (by decide)
  have h1606438910555281 : (3 : ZMod 84782316550432407028588866403)^1606438910555281 = 8254911199022346442858100479 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 803219455277640) (x := 27258932411342495668310680004) h803219455277640).trans (by decide)
  have h2409658365832922 : (3 : ZMod 84782316550432407028588866403)^2409658365832922 = 49971631591647407651157867729 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1204829182916461) (x := 55918117701378927329375771582) h1204829182916461).trans (by decide)
  have h3212877821110563 : (3 : ZMod 84782316550432407028588866403)^3212877821110563 = 17364149743770640757640211016 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1606438910555281) (x := 8254911199022346442858100479) h1606438910555281).trans (by decide)
  have h4819316731665844 : (3 : ZMod 84782316550432407028588866403)^4819316731665844 = 15344915136991017199368739157 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 2409658365832922) (x := 49971631591647407651157867729) h2409658365832922).trans (by decide)
  have h6425755642221126 : (3 : ZMod 84782316550432407028588866403)^6425755642221126 = 30833485429683432331033107968 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 3212877821110563) (x := 17364149743770640757640211016) h3212877821110563).trans (by decide)
  have h9638633463331689 : (3 : ZMod 84782316550432407028588866403)^9638633463331689 = 51621034779628286983544756654 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 4819316731665844) (x := 15344915136991017199368739157) h4819316731665844).trans (by decide)
  have h12851511284442253 : (3 : ZMod 84782316550432407028588866403)^12851511284442253 = 27139550330995092280011423623 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 6425755642221126) (x := 30833485429683432331033107968) h6425755642221126).trans (by decide)
  have h19277266926663379 : (3 : ZMod 84782316550432407028588866403)^19277266926663379 = 39740379765680927566388194917 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 9638633463331689) (x := 51621034779628286983544756654) h9638633463331689).trans (by decide)
  have h25703022568884506 : (3 : ZMod 84782316550432407028588866403)^25703022568884506 = 36145991424059161267093253617 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 12851511284442253) (x := 27139550330995092280011423623) h12851511284442253).trans (by decide)
  have h38554533853326759 : (3 : ZMod 84782316550432407028588866403)^38554533853326759 = 61973778481584293184350563602 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 19277266926663379) (x := 39740379765680927566388194917) h19277266926663379).trans (by decide)
  have h51406045137769013 : (3 : ZMod 84782316550432407028588866403)^51406045137769013 = 47100187038857416554081943601 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 25703022568884506) (x := 36145991424059161267093253617) h25703022568884506).trans (by decide)
  have h77109067706653519 : (3 : ZMod 84782316550432407028588866403)^77109067706653519 = 72342887728139383227438439420 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 38554533853326759) (x := 61973778481584293184350563602) h38554533853326759).trans (by decide)
  have h102812090275538026 : (3 : ZMod 84782316550432407028588866403)^102812090275538026 = 4185482429025122251149441375 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 51406045137769013) (x := 47100187038857416554081943601) h51406045137769013).trans (by decide)
  have h154218135413307039 : (3 : ZMod 84782316550432407028588866403)^154218135413307039 = 61471787008644401554773936560 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 77109067706653519) (x := 72342887728139383227438439420) h77109067706653519).trans (by decide)
  have h205624180551076053 : (3 : ZMod 84782316550432407028588866403)^205624180551076053 = 62982369591299180811797411114 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 102812090275538026) (x := 4185482429025122251149441375) h102812090275538026).trans (by decide)
  have h308436270826614079 : (3 : ZMod 84782316550432407028588866403)^308436270826614079 = 76415428954512453552718985140 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 154218135413307039) (x := 61471787008644401554773936560) h154218135413307039).trans (by decide)
  have h411248361102152106 : (3 : ZMod 84782316550432407028588866403)^411248361102152106 = 54965280308579358428035303425 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 205624180551076053) (x := 62982369591299180811797411114) h205624180551076053).trans (by decide)
  have h616872541653228159 : (3 : ZMod 84782316550432407028588866403)^616872541653228159 = 1779513369804723381301924830 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 308436270826614079) (x := 76415428954512453552718985140) h308436270826614079).trans (by decide)
  have h822496722204304213 : (3 : ZMod 84782316550432407028588866403)^822496722204304213 = 56172940640462772895753225745 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 411248361102152106) (x := 54965280308579358428035303425) h411248361102152106).trans (by decide)
  have h1233745083306456319 : (3 : ZMod 84782316550432407028588866403)^1233745083306456319 = 16506539748227037651618302039 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 616872541653228159) (x := 1779513369804723381301924830) h616872541653228159).trans (by decide)
  have h1644993444408608426 : (3 : ZMod 84782316550432407028588866403)^1644993444408608426 = 27947750826166637125514425964 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 822496722204304213) (x := 56172940640462772895753225745) h822496722204304213).trans (by decide)
  have h2467490166612912639 : (3 : ZMod 84782316550432407028588866403)^2467490166612912639 = 18883661105176141013600961519 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1233745083306456319) (x := 16506539748227037651618302039) h1233745083306456319).trans (by decide)
  have h3289986888817216852 : (3 : ZMod 84782316550432407028588866403)^3289986888817216852 = 19615126452069853440946575252 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1644993444408608426) (x := 27947750826166637125514425964) h1644993444408608426).trans (by decide)
  have h4934980333225825279 : (3 : ZMod 84782316550432407028588866403)^4934980333225825279 = 28360083913387640147672831131 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2467490166612912639) (x := 18883661105176141013600961519) h2467490166612912639).trans (by decide)
  have h6579973777634433705 : (3 : ZMod 84782316550432407028588866403)^6579973777634433705 = 5815086314733349861836277495 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 3289986888817216852) (x := 19615126452069853440946575252) h3289986888817216852).trans (by decide)
  have h9869960666451650558 : (3 : ZMod 84782316550432407028588866403)^9869960666451650558 = 41733703294252901240302569938 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 4934980333225825279) (x := 28360083913387640147672831131) h4934980333225825279).trans (by decide)
  have h13159947555268867411 : (3 : ZMod 84782316550432407028588866403)^13159947555268867411 = 58227177475706715353205911588 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 6579973777634433705) (x := 5815086314733349861836277495) h6579973777634433705).trans (by decide)
  have h19739921332903301117 : (3 : ZMod 84782316550432407028588866403)^19739921332903301117 = 16929437350578895326863875174 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 9869960666451650558) (x := 41733703294252901240302569938) h9869960666451650558).trans (by decide)
  have h26319895110537734822 : (3 : ZMod 84782316550432407028588866403)^26319895110537734822 = 41489868322085085540700102462 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 13159947555268867411) (x := 58227177475706715353205911588) h13159947555268867411).trans (by decide)
  have h39479842665806602234 : (3 : ZMod 84782316550432407028588866403)^39479842665806602234 = 65104634635188993551346107374 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 19739921332903301117) (x := 16929437350578895326863875174) h19739921332903301117).trans (by decide)
  have h52639790221075469645 : (3 : ZMod 84782316550432407028588866403)^52639790221075469645 = 31237475045448436232210466462 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 26319895110537734822) (x := 41489868322085085540700102462) h26319895110537734822).trans (by decide)
  have h78959685331613204468 : (3 : ZMod 84782316550432407028588866403)^78959685331613204468 = 37185997534685001037016848198 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 39479842665806602234) (x := 65104634635188993551346107374) h39479842665806602234).trans (by decide)
  have h105279580442150939291 : (3 : ZMod 84782316550432407028588866403)^105279580442150939291 = 67108629022644042883585629961 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 52639790221075469645) (x := 31237475045448436232210466462) h52639790221075469645).trans (by decide)
  have h157919370663226408937 : (3 : ZMod 84782316550432407028588866403)^157919370663226408937 = 50806107033851239123445610644 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 78959685331613204468) (x := 37185997534685001037016848198) h78959685331613204468).trans (by decide)
  have h210559160884301878582 : (3 : ZMod 84782316550432407028588866403)^210559160884301878582 = 82783002745046634072247409051 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 105279580442150939291) (x := 67108629022644042883585629961) h105279580442150939291).trans (by decide)
  have h315838741326452817874 : (3 : ZMod 84782316550432407028588866403)^315838741326452817874 = 79510382692493092235054006240 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 157919370663226408937) (x := 50806107033851239123445610644) h157919370663226408937).trans (by decide)
  have h421118321768603757165 : (3 : ZMod 84782316550432407028588866403)^421118321768603757165 = 71766004145415971219742815417 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 210559160884301878582) (x := 82783002745046634072247409051) h210559160884301878582).trans (by decide)
  have h631677482652905635748 : (3 : ZMod 84782316550432407028588866403)^631677482652905635748 = 59161579694009238720717258166 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 315838741326452817874) (x := 79510382692493092235054006240) h315838741326452817874).trans (by decide)
  have h842236643537207514331 : (3 : ZMod 84782316550432407028588866403)^842236643537207514331 = 70653235236776575378980956664 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 421118321768603757165) (x := 71766004145415971219742815417) h421118321768603757165).trans (by decide)
  have h1263354965305811271497 : (3 : ZMod 84782316550432407028588866403)^1263354965305811271497 = 52023824417809597361761749063 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 631677482652905635748) (x := 59161579694009238720717258166) h631677482652905635748).trans (by decide)
  have h1684473287074415028663 : (3 : ZMod 84782316550432407028588866403)^1684473287074415028663 = 45304323236726133754541095720 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 842236643537207514331) (x := 70653235236776575378980956664) h842236643537207514331).trans (by decide)
  have h2526709930611622542994 : (3 : ZMod 84782316550432407028588866403)^2526709930611622542994 = 28826114401986818120702152494 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1263354965305811271497) (x := 52023824417809597361761749063) h1263354965305811271497).trans (by decide)
  have h3368946574148830057326 : (3 : ZMod 84782316550432407028588866403)^3368946574148830057326 = 611877181278092263620275718 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1684473287074415028663) (x := 45304323236726133754541095720) h1684473287074415028663).trans (by decide)
  have h5053419861223245085989 : (3 : ZMod 84782316550432407028588866403)^5053419861223245085989 = 80057262234162458017081110074 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2526709930611622542994) (x := 28826114401986818120702152494) h2526709930611622542994).trans (by decide)
  have h6737893148297660114653 : (3 : ZMod 84782316550432407028588866403)^6737893148297660114653 = 43986560309061575901165014992 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 3368946574148830057326) (x := 611877181278092263620275718) h3368946574148830057326).trans (by decide)
  have h10106839722446490171979 : (3 : ZMod 84782316550432407028588866403)^10106839722446490171979 = 71074428170113900344100914462 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 5053419861223245085989) (x := 80057262234162458017081110074) h5053419861223245085989).trans (by decide)
  have h13475786296595320229306 : (3 : ZMod 84782316550432407028588866403)^13475786296595320229306 = 44819324296092442743310356313 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 6737893148297660114653) (x := 43986560309061575901165014992) h6737893148297660114653).trans (by decide)
  have h20213679444892980343959 : (3 : ZMod 84782316550432407028588866403)^20213679444892980343959 = 58495574627918592595040250900 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 10106839722446490171979) (x := 71074428170113900344100914462) h10106839722446490171979).trans (by decide)
  have h26951572593190640458612 : (3 : ZMod 84782316550432407028588866403)^26951572593190640458612 = 78079883937474872838770136745 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 13475786296595320229306) (x := 44819324296092442743310356313) h13475786296595320229306).trans (by decide)
  have h40427358889785960687918 : (3 : ZMod 84782316550432407028588866403)^40427358889785960687918 = 58482026342757800791724527878 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 20213679444892980343959) (x := 58495574627918592595040250900) h20213679444892980343959).trans (by decide)
  have h53903145186381280917224 : (3 : ZMod 84782316550432407028588866403)^53903145186381280917224 = 4486610061107959406451440366 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 26951572593190640458612) (x := 78079883937474872838770136745) h26951572593190640458612).trans (by decide)
  have h80854717779571921375836 : (3 : ZMod 84782316550432407028588866403)^80854717779571921375836 = 78874996965089240350606848230 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 40427358889785960687918) (x := 58482026342757800791724527878) h40427358889785960687918).trans (by decide)
  have h107806290372762561834448 : (3 : ZMod 84782316550432407028588866403)^107806290372762561834448 = 35873100129892759434852353589 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 53903145186381280917224) (x := 4486610061107959406451440366) h53903145186381280917224).trans (by decide)
  have h161709435559143842751672 : (3 : ZMod 84782316550432407028588866403)^161709435559143842751672 = 23451048832853201435617862223 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 80854717779571921375836) (x := 78874996965089240350606848230) h80854717779571921375836).trans (by decide)
  have h215612580745525123668896 : (3 : ZMod 84782316550432407028588866403)^215612580745525123668896 = 5144470874375444044984930259 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 107806290372762561834448) (x := 35873100129892759434852353589) h107806290372762561834448).trans (by decide)
  have h323418871118287685503344 : (3 : ZMod 84782316550432407028588866403)^323418871118287685503344 = 60526690968263827787097967657 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 161709435559143842751672) (x := 23451048832853201435617862223) h161709435559143842751672).trans (by decide)
  have h431225161491050247337793 : (3 : ZMod 84782316550432407028588866403)^431225161491050247337793 = 43862758122008830575514440255 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 215612580745525123668896) (x := 5144470874375444044984930259) h215612580745525123668896).trans (by decide)
  have h646837742236575371006689 : (3 : ZMod 84782316550432407028588866403)^646837742236575371006689 = 34470467438355403916004389983 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 323418871118287685503344) (x := 60526690968263827787097967657) h323418871118287685503344).trans (by decide)
  have h862450322982100494675586 : (3 : ZMod 84782316550432407028588866403)^862450322982100494675586 = 60184578575834886623023014080 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 431225161491050247337793) (x := 43862758122008830575514440255) h431225161491050247337793).trans (by decide)
  have h1293675484473150742013379 : (3 : ZMod 84782316550432407028588866403)^1293675484473150742013379 = 68497721671207260793202263370 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 646837742236575371006689) (x := 34470467438355403916004389983) h646837742236575371006689).trans (by decide)
  have h1724900645964200989351173 : (3 : ZMod 84782316550432407028588866403)^1724900645964200989351173 = 28699148623082031673794512338 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 862450322982100494675586) (x := 60184578575834886623023014080) h862450322982100494675586).trans (by decide)
  have h2587350968946301484026759 : (3 : ZMod 84782316550432407028588866403)^2587350968946301484026759 = 28325368371315335693064503921 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1293675484473150742013379) (x := 68497721671207260793202263370) h1293675484473150742013379).trans (by decide)
  have h3449801291928401978702346 : (3 : ZMod 84782316550432407028588866403)^3449801291928401978702346 = 28918448207153823892334980771 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1724900645964200989351173) (x := 28699148623082031673794512338) h1724900645964200989351173).trans (by decide)
  have h5174701937892602968053519 : (3 : ZMod 84782316550432407028588866403)^5174701937892602968053519 = 63634893222072994210193246328 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 2587350968946301484026759) (x := 28325368371315335693064503921) h2587350968946301484026759).trans (by decide)
  have h6899602583856803957404692 : (3 : ZMod 84782316550432407028588866403)^6899602583856803957404692 = 51621386395176193160833158601 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 3449801291928401978702346) (x := 28918448207153823892334980771) h3449801291928401978702346).trans (by decide)
  have h10349403875785205936107039 : (3 : ZMod 84782316550432407028588866403)^10349403875785205936107039 = 73427171833975061763683357876 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 5174701937892602968053519) (x := 63634893222072994210193246328) h5174701937892602968053519).trans (by decide)
  have h13799205167713607914809385 : (3 : ZMod 84782316550432407028588866403)^13799205167713607914809385 = 48156709234988095195720748507 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 6899602583856803957404692) (x := 51621386395176193160833158601) h6899602583856803957404692).trans (by decide)
  have h20698807751570411872214078 : (3 : ZMod 84782316550432407028588866403)^20698807751570411872214078 = 26201415749879761090654279417 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 10349403875785205936107039) (x := 73427171833975061763683357876) h10349403875785205936107039).trans (by decide)
  have h27598410335427215829618771 : (3 : ZMod 84782316550432407028588866403)^27598410335427215829618771 = 61054442806177272861350076060 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 13799205167713607914809385) (x := 48156709234988095195720748507) h13799205167713607914809385).trans (by decide)
  have h41397615503140823744428157 : (3 : ZMod 84782316550432407028588866403)^41397615503140823744428157 = 32090382266165880191341379219 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 20698807751570411872214078) (x := 26201415749879761090654279417) h20698807751570411872214078).trans (by decide)
  have h55196820670854431659237543 : (3 : ZMod 84782316550432407028588866403)^55196820670854431659237543 = 64095084794363372751241793178 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 27598410335427215829618771) (x := 61054442806177272861350076060) h27598410335427215829618771).trans (by decide)
  have h82795231006281647488856314 : (3 : ZMod 84782316550432407028588866403)^82795231006281647488856314 = 41563537393089315228335575831 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 41397615503140823744428157) (x := 32090382266165880191341379219) h41397615503140823744428157).trans (by decide)
  have h110393641341708863318475086 : (3 : ZMod 84782316550432407028588866403)^110393641341708863318475086 = 81160998869902524082554381830 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 55196820670854431659237543) (x := 64095084794363372751241793178) h55196820670854431659237543).trans (by decide)
  have h165590462012563294977712629 : (3 : ZMod 84782316550432407028588866403)^165590462012563294977712629 = 29619355910036792875258471064 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 82795231006281647488856314) (x := 41563537393089315228335575831) h82795231006281647488856314).trans (by decide)
  have h220787282683417726636950172 : (3 : ZMod 84782316550432407028588866403)^220787282683417726636950172 = 34812748054328124684910966455 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 110393641341708863318475086) (x := 81160998869902524082554381830) h110393641341708863318475086).trans (by decide)
  have h331180924025126589955425259 : (3 : ZMod 84782316550432407028588866403)^331180924025126589955425259 = 12879762793462981881189743889 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 165590462012563294977712629) (x := 29619355910036792875258471064) h165590462012563294977712629).trans (by decide)
  have h441574565366835453273900345 : (3 : ZMod 84782316550432407028588866403)^441574565366835453273900345 = 62611552700989819765568524934 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 220787282683417726636950172) (x := 34812748054328124684910966455) h220787282683417726636950172).trans (by decide)
  have h662361848050253179910850518 : (3 : ZMod 84782316550432407028588866403)^662361848050253179910850518 = 67947651921132354865599044154 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 331180924025126589955425259) (x := 12879762793462981881189743889) h331180924025126589955425259).trans (by decide)
  have h883149130733670906547800691 : (3 : ZMod 84782316550432407028588866403)^883149130733670906547800691 = 29426601000244325901683078358 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 441574565366835453273900345) (x := 62611552700989819765568524934) h441574565366835453273900345).trans (by decide)
  have h1324723696100506359821701037 : (3 : ZMod 84782316550432407028588866403)^1324723696100506359821701037 = 1667060025383339899011919386 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 662361848050253179910850518) (x := 67947651921132354865599044154) h662361848050253179910850518).trans (by decide)
  have h1766298261467341813095601383 : (3 : ZMod 84782316550432407028588866403)^1766298261467341813095601383 = 28533682496691031618333891948 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 883149130733670906547800691) (x := 29426601000244325901683078358) h883149130733670906547800691).trans (by decide)
  have h2649447392201012719643402075 : (3 : ZMod 84782316550432407028588866403)^2649447392201012719643402075 = 80275637654575283976271710790 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 1324723696100506359821701037) (x := 1667060025383339899011919386) h1324723696100506359821701037).trans (by decide)
  have h3532596522934683626191202766 : (3 : ZMod 84782316550432407028588866403)^3532596522934683626191202766 = 66455756011488158583856693221 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 1766298261467341813095601383) (x := 28533682496691031618333891948) h1766298261467341813095601383).trans (by decide)
  have h5298894784402025439286804150 : (3 : ZMod 84782316550432407028588866403)^5298894784402025439286804150 = 11604999280170480545330931780 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 2649447392201012719643402075) (x := 80275637654575283976271710790) h2649447392201012719643402075).trans (by decide)
  have h7065193045869367252382405533 : (3 : ZMod 84782316550432407028588866403)^7065193045869367252382405533 = 56805359740543298609580257776 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 3532596522934683626191202766) (x := 66455756011488158583856693221) h3532596522934683626191202766).trans (by decide)
  have h10597789568804050878573608300 : (3 : ZMod 84782316550432407028588866403)^10597789568804050878573608300 = 23139524298980515894258720906 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 5298894784402025439286804150) (x := 11604999280170480545330931780) h5298894784402025439286804150).trans (by decide)
  have h14130386091738734504764811067 : (3 : ZMod 84782316550432407028588866403)^14130386091738734504764811067 = 851446120765081771563040521 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 7065193045869367252382405533) (x := 56805359740543298609580257776) h7065193045869367252382405533).trans (by decide)
  have h21195579137608101757147216600 : (3 : ZMod 84782316550432407028588866403)^21195579137608101757147216600 = 28828402930654190190571649148 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 10597789568804050878573608300) (x := 23139524298980515894258720906) h10597789568804050878573608300).trans (by decide)
  have h28260772183477469009529622134 : (3 : ZMod 84782316550432407028588866403)^28260772183477469009529622134 = 851446120765081771563040520 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 14130386091738734504764811067) (x := 851446120765081771563040521) h14130386091738734504764811067).trans (by decide)
  have h42391158275216203514294433201 : (3 : ZMod 84782316550432407028588866403)^42391158275216203514294433201 = 84782316550432407028588866402 := (doublePowOne (a := (3 : ZMod 84782316550432407028588866403)) (e := 21195579137608101757147216600) (x := 28828402930654190190571649148) h21195579137608101757147216600).trans (by decide)
  have h84782316550432407028588866402 : (3 : ZMod 84782316550432407028588866403)^84782316550432407028588866402 = 1 := (doublePow (a := (3 : ZMod 84782316550432407028588866403)) (e := 42391158275216203514294433201) (x := 84782316550432407028588866402) h42391158275216203514294433201).trans (by decide)
  apply family 60 3
  · exact h84782316550432407028588866402
  · change (3 : ZMod 84782316550432407028588866403)^42391158275216203514294433201 ≠ 1
    rw [h42391158275216203514294433201]
    decide
  · change (3 : ZMod 84782316550432407028588866403)^28260772183477469009529622134 ≠ 1
    rw [h28260772183477469009529622134]
    decide

private theorem phi_1 : Nat.totient 1 = 1 := Nat.totient_one
private theorem phi_2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num : Nat.Prime 2)
private theorem phi_3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num : Nat.Prime 3)
private theorem phi_4 : Nat.totient 4 = 2 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 1
private theorem phi_5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)
private theorem phi_6 : Nat.totient 6 = 2 := by
  change Nat.totient (2 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 3), phi_2, phi_3]
private theorem phi_7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num : Nat.Prime 7)
private theorem phi_8 : Nat.totient 8 = 4 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 2
private theorem phi_9 : Nat.totient 9 = 6 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 1
private theorem phi_10 : Nat.totient 10 = 4 := by
  change Nat.totient (2 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 5), phi_2, phi_5]
private theorem phi_11 : Nat.totient 11 = 10 := Nat.totient_prime (by norm_num : Nat.Prime 11)
private theorem phi_12 : Nat.totient 12 = 4 := by
  change Nat.totient (4 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 3), phi_4, phi_3]
private theorem phi_13 : Nat.totient 13 = 12 := Nat.totient_prime (by norm_num : Nat.Prime 13)
private theorem phi_14 : Nat.totient 14 = 6 := by
  change Nat.totient (2 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 7), phi_2, phi_7]
private theorem phi_15 : Nat.totient 15 = 8 := by
  change Nat.totient (3 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 5), phi_3, phi_5]
private theorem phi_16 : Nat.totient 16 = 8 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 3
private theorem phi_17 : Nat.totient 17 = 16 := Nat.totient_prime (by norm_num : Nat.Prime 17)
private theorem phi_18 : Nat.totient 18 = 6 := by
  change Nat.totient (2 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 9), phi_2, phi_9]
private theorem phi_19 : Nat.totient 19 = 18 := Nat.totient_prime (by norm_num : Nat.Prime 19)
private theorem phi_20 : Nat.totient 20 = 8 := by
  change Nat.totient (4 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 5), phi_4, phi_5]
private theorem phi_21 : Nat.totient 21 = 12 := by
  change Nat.totient (3 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 7), phi_3, phi_7]
private theorem phi_22 : Nat.totient 22 = 10 := by
  change Nat.totient (2 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 11), phi_2, phi_11]
private theorem phi_23 : Nat.totient 23 = 22 := Nat.totient_prime (by norm_num : Nat.Prime 23)
private theorem phi_24 : Nat.totient 24 = 8 := by
  change Nat.totient (8 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 3), phi_8, phi_3]
private theorem phi_25 : Nat.totient 25 = 20 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 1
private theorem phi_26 : Nat.totient 26 = 12 := by
  change Nat.totient (2 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 13), phi_2, phi_13]
private theorem phi_27 : Nat.totient 27 = 18 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 2
private theorem phi_28 : Nat.totient 28 = 12 := by
  change Nat.totient (4 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 7), phi_4, phi_7]
private theorem phi_29 : Nat.totient 29 = 28 := Nat.totient_prime (by norm_num : Nat.Prime 29)
private theorem phi_30 : Nat.totient 30 = 8 := by
  change Nat.totient (2 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 15), phi_2, phi_15]
private theorem phi_31 : Nat.totient 31 = 30 := Nat.totient_prime (by norm_num : Nat.Prime 31)
private theorem phi_32 : Nat.totient 32 = 16 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 4
private theorem phi_33 : Nat.totient 33 = 20 := by
  change Nat.totient (3 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 11), phi_3, phi_11]
private theorem phi_34 : Nat.totient 34 = 16 := by
  change Nat.totient (2 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 17), phi_2, phi_17]
private theorem phi_35 : Nat.totient 35 = 24 := by
  change Nat.totient (5 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 7), phi_5, phi_7]
private theorem phi_36 : Nat.totient 36 = 12 := by
  change Nat.totient (4 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 9), phi_4, phi_9]
private theorem phi_37 : Nat.totient 37 = 36 := Nat.totient_prime (by norm_num : Nat.Prime 37)
private theorem phi_38 : Nat.totient 38 = 18 := by
  change Nat.totient (2 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 19), phi_2, phi_19]
private theorem phi_39 : Nat.totient 39 = 24 := by
  change Nat.totient (3 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 13), phi_3, phi_13]
private theorem phi_40 : Nat.totient 40 = 16 := by
  change Nat.totient (8 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 5), phi_8, phi_5]
private theorem phi_41 : Nat.totient 41 = 40 := Nat.totient_prime (by norm_num : Nat.Prime 41)
private theorem phi_42 : Nat.totient 42 = 12 := by
  change Nat.totient (2 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 21), phi_2, phi_21]
private theorem phi_43 : Nat.totient 43 = 42 := Nat.totient_prime (by norm_num : Nat.Prime 43)
private theorem phi_44 : Nat.totient 44 = 20 := by
  change Nat.totient (4 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 11), phi_4, phi_11]
private theorem phi_45 : Nat.totient 45 = 24 := by
  change Nat.totient (9 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 5), phi_9, phi_5]
private theorem phi_47 : Nat.totient 47 = 46 := Nat.totient_prime (by norm_num : Nat.Prime 47)
private theorem phi_48 : Nat.totient 48 = 16 := by
  change Nat.totient (16 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 3), phi_16, phi_3]
private theorem phi_49 : Nat.totient 49 = 42 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1
private theorem phi_50 : Nat.totient 50 = 20 := by
  change Nat.totient (2 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 25), phi_2, phi_25]
private theorem phi_51 : Nat.totient 51 = 32 := by
  change Nat.totient (3 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 17), phi_3, phi_17]
private theorem phi_52 : Nat.totient 52 = 24 := by
  change Nat.totient (4 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 13), phi_4, phi_13]
private theorem phi_53 : Nat.totient 53 = 52 := Nat.totient_prime (by norm_num : Nat.Prime 53)
private theorem phi_54 : Nat.totient 54 = 18 := by
  change Nat.totient (2 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 27), phi_2, phi_27]
private theorem phi_55 : Nat.totient 55 = 40 := by
  change Nat.totient (5 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 11), phi_5, phi_11]
private theorem phi_56 : Nat.totient 56 = 24 := by
  change Nat.totient (8 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 7), phi_8, phi_7]
private theorem phi_57 : Nat.totient 57 = 36 := by
  change Nat.totient (3 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 19), phi_3, phi_19]
private theorem phi_58 : Nat.totient 58 = 28 := by
  change Nat.totient (2 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 29), phi_2, phi_29]
private theorem phi_59 : Nat.totient 59 = 58 := Nat.totient_prime (by norm_num : Nat.Prime 59)
private theorem phi_60 : Nat.totient 60 = 16 := by
  change Nat.totient (4 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 15), phi_4, phi_15]
private theorem phi_61 : Nat.totient 61 = 60 := Nat.totient_prime (by norm_num : Nat.Prime 61)
private theorem phi_63 : Nat.totient 63 = 36 := by
  change Nat.totient (9 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 7), phi_9, phi_7]
private theorem phi_64 : Nat.totient 64 = 32 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 5
private theorem phi_65 : Nat.totient 65 = 48 := by
  change Nat.totient (5 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 13), phi_5, phi_13]
private theorem phi_66 : Nat.totient 66 = 20 := by
  change Nat.totient (2 * 33) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 33), phi_2, phi_33]
private theorem phi_67 : Nat.totient 67 = 66 := Nat.totient_prime (by norm_num : Nat.Prime 67)
private theorem phi_69 : Nat.totient 69 = 44 := by
  change Nat.totient (3 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 23), phi_3, phi_23]
private theorem phi_70 : Nat.totient 70 = 24 := by
  change Nat.totient (2 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 35), phi_2, phi_35]
private theorem phi_72 : Nat.totient 72 = 24 := by
  change Nat.totient (8 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 9), phi_8, phi_9]
private theorem phi_73 : Nat.totient 73 = 72 := Nat.totient_prime (by norm_num : Nat.Prime 73)
private theorem phi_74 : Nat.totient 74 = 36 := by
  change Nat.totient (2 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 37), phi_2, phi_37]
private theorem phi_75 : Nat.totient 75 = 40 := by
  change Nat.totient (3 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 25), phi_3, phi_25]
private theorem phi_76 : Nat.totient 76 = 36 := by
  change Nat.totient (4 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 19), phi_4, phi_19]
private theorem phi_77 : Nat.totient 77 = 60 := by
  change Nat.totient (7 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 11), phi_7, phi_11]
private theorem phi_78 : Nat.totient 78 = 24 := by
  change Nat.totient (2 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 39), phi_2, phi_39]
private theorem phi_79 : Nat.totient 79 = 78 := Nat.totient_prime (by norm_num : Nat.Prime 79)
private theorem phi_80 : Nat.totient 80 = 32 := by
  change Nat.totient (16 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 5), phi_16, phi_5]
private theorem phi_81 : Nat.totient 81 = 54 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 3
private theorem phi_83 : Nat.totient 83 = 82 := Nat.totient_prime (by norm_num : Nat.Prime 83)
private theorem phi_84 : Nat.totient 84 = 24 := by
  change Nat.totient (4 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 21), phi_4, phi_21]
private theorem phi_85 : Nat.totient 85 = 64 := by
  change Nat.totient (5 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 17), phi_5, phi_17]
private theorem phi_86 : Nat.totient 86 = 42 := by
  change Nat.totient (2 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 43), phi_2, phi_43]
private theorem phi_89 : Nat.totient 89 = 88 := Nat.totient_prime (by norm_num : Nat.Prime 89)
private theorem phi_90 : Nat.totient 90 = 24 := by
  change Nat.totient (2 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 45), phi_2, phi_45]
private theorem phi_91 : Nat.totient 91 = 72 := by
  change Nat.totient (7 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 13), phi_7, phi_13]
private theorem phi_92 : Nat.totient 92 = 44 := by
  change Nat.totient (4 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 23), phi_4, phi_23]
private theorem phi_93 : Nat.totient 93 = 60 := by
  change Nat.totient (3 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 31), phi_3, phi_31]
private theorem phi_95 : Nat.totient 95 = 72 := by
  change Nat.totient (5 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 19), phi_5, phi_19]
private theorem phi_97 : Nat.totient 97 = 96 := Nat.totient_prime (by norm_num : Nat.Prime 97)
private theorem phi_98 : Nat.totient 98 = 42 := by
  change Nat.totient (2 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 49), phi_2, phi_49]
private theorem phi_99 : Nat.totient 99 = 60 := by
  change Nat.totient (9 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 11), phi_9, phi_11]
private theorem phi_101 : Nat.totient 101 = 100 := Nat.totient_prime (by norm_num : Nat.Prime 101)
private theorem phi_102 : Nat.totient 102 = 32 := by
  change Nat.totient (2 * 51) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 51), phi_2, phi_51]
private theorem phi_103 : Nat.totient 103 = 102 := Nat.totient_prime (by norm_num : Nat.Prime 103)
private theorem phi_104 : Nat.totient 104 = 48 := by
  change Nat.totient (8 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 13), phi_8, phi_13]
private theorem phi_105 : Nat.totient 105 = 48 := by
  change Nat.totient (3 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 35), phi_3, phi_35]
private theorem phi_107 : Nat.totient 107 = 106 := Nat.totient_prime (by norm_num : Nat.Prime 107)
private theorem phi_108 : Nat.totient 108 = 36 := by
  change Nat.totient (4 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 27), phi_4, phi_27]
private theorem phi_109 : Nat.totient 109 = 108 := Nat.totient_prime (by norm_num : Nat.Prime 109)
private theorem phi_111 : Nat.totient 111 = 72 := by
  change Nat.totient (3 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 37), phi_3, phi_37]
private theorem phi_112 : Nat.totient 112 = 48 := by
  change Nat.totient (16 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 7), phi_16, phi_7]
private theorem phi_114 : Nat.totient 114 = 36 := by
  change Nat.totient (2 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 57), phi_2, phi_57]
private theorem phi_115 : Nat.totient 115 = 88 := by
  change Nat.totient (5 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 23), phi_5, phi_23]
private theorem phi_116 : Nat.totient 116 = 56 := by
  change Nat.totient (4 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 29), phi_4, phi_29]
private theorem phi_117 : Nat.totient 117 = 72 := by
  change Nat.totient (9 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 13), phi_9, phi_13]
private theorem phi_119 : Nat.totient 119 = 96 := by
  change Nat.totient (7 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 17), phi_7, phi_17]
private theorem phi_120 : Nat.totient 120 = 32 := by
  change Nat.totient (8 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 15), phi_8, phi_15]
private theorem phi_122 : Nat.totient 122 = 60 := by
  change Nat.totient (2 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 61), phi_2, phi_61]
private theorem phi_124 : Nat.totient 124 = 60 := by
  change Nat.totient (4 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 31), phi_4, phi_31]
private theorem phi_125 : Nat.totient 125 = 100 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 2
private theorem phi_126 : Nat.totient 126 = 36 := by
  change Nat.totient (2 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 63), phi_2, phi_63]
private theorem phi_127 : Nat.totient 127 = 126 := Nat.totient_prime (by norm_num : Nat.Prime 127)
private theorem phi_128 : Nat.totient 128 = 64 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 6
private theorem phi_129 : Nat.totient 129 = 84 := by
  change Nat.totient (3 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 43), phi_3, phi_43]
private theorem phi_130 : Nat.totient 130 = 48 := by
  change Nat.totient (2 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 65), phi_2, phi_65]
private theorem phi_133 : Nat.totient 133 = 108 := by
  change Nat.totient (7 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 19), phi_7, phi_19]
private theorem phi_134 : Nat.totient 134 = 66 := by
  change Nat.totient (2 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 67), phi_2, phi_67]
private theorem phi_135 : Nat.totient 135 = 72 := by
  change Nat.totient (27 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 5), phi_27, phi_5]
private theorem phi_136 : Nat.totient 136 = 64 := by
  change Nat.totient (8 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 17), phi_8, phi_17]
private theorem phi_139 : Nat.totient 139 = 138 := Nat.totient_prime (by norm_num : Nat.Prime 139)
private theorem phi_140 : Nat.totient 140 = 48 := by
  change Nat.totient (4 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 35), phi_4, phi_35]
private theorem phi_143 : Nat.totient 143 = 120 := by
  change Nat.totient (11 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 13), phi_11, phi_13]
private theorem phi_144 : Nat.totient 144 = 48 := by
  change Nat.totient (16 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 9), phi_16, phi_9]
private theorem phi_146 : Nat.totient 146 = 72 := by
  change Nat.totient (2 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 73), phi_2, phi_73]
private theorem phi_147 : Nat.totient 147 = 84 := by
  change Nat.totient (3 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 49), phi_3, phi_49]
private theorem phi_148 : Nat.totient 148 = 72 := by
  change Nat.totient (4 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 37), phi_4, phi_37]
private theorem phi_150 : Nat.totient 150 = 40 := by
  change Nat.totient (2 * 75) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 75), phi_2, phi_75]
private theorem phi_151 : Nat.totient 151 = 150 := Nat.totient_prime (by norm_num : Nat.Prime 151)
private theorem phi_153 : Nat.totient 153 = 96 := by
  change Nat.totient (9 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 17), phi_9, phi_17]
private theorem phi_154 : Nat.totient 154 = 60 := by
  change Nat.totient (2 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 77), phi_2, phi_77]
private theorem phi_155 : Nat.totient 155 = 120 := by
  change Nat.totient (5 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 31), phi_5, phi_31]
private theorem phi_156 : Nat.totient 156 = 48 := by
  change Nat.totient (4 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 39), phi_4, phi_39]
private theorem phi_157 : Nat.totient 157 = 156 := Nat.totient_prime (by norm_num : Nat.Prime 157)
private theorem phi_161 : Nat.totient 161 = 132 := by
  change Nat.totient (7 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 23), phi_7, phi_23]
private theorem phi_162 : Nat.totient 162 = 54 := by
  change Nat.totient (2 * 81) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 81), phi_2, phi_81]
private theorem phi_163 : Nat.totient 163 = 162 := Nat.totient_prime (by norm_num : Nat.Prime 163)
private theorem phi_165 : Nat.totient 165 = 80 := by
  change Nat.totient (3 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 55), phi_3, phi_55]
private theorem phi_168 : Nat.totient 168 = 48 := by
  change Nat.totient (8 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 21), phi_8, phi_21]
private theorem phi_169 : Nat.totient 169 = 156 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 13) 1
private theorem phi_171 : Nat.totient 171 = 108 := by
  change Nat.totient (9 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 19), phi_9, phi_19]
private theorem phi_172 : Nat.totient 172 = 84 := by
  change Nat.totient (4 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 43), phi_4, phi_43]
private theorem phi_175 : Nat.totient 175 = 120 := by
  change Nat.totient (25 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 7), phi_25, phi_7]
private theorem phi_180 : Nat.totient 180 = 48 := by
  change Nat.totient (4 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 45), phi_4, phi_45]
private theorem phi_181 : Nat.totient 181 = 180 := Nat.totient_prime (by norm_num : Nat.Prime 181)
private theorem phi_182 : Nat.totient 182 = 72 := by
  change Nat.totient (2 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 91), phi_2, phi_91]
private theorem phi_183 : Nat.totient 183 = 120 := by
  change Nat.totient (3 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 61), phi_3, phi_61]
private theorem phi_185 : Nat.totient 185 = 144 := by
  change Nat.totient (5 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 37), phi_5, phi_37]
private theorem phi_186 : Nat.totient 186 = 60 := by
  change Nat.totient (2 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 93), phi_2, phi_93]
private theorem phi_189 : Nat.totient 189 = 108 := by
  change Nat.totient (27 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 7), phi_27, phi_7]
private theorem phi_190 : Nat.totient 190 = 72 := by
  change Nat.totient (2 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 95), phi_2, phi_95]
private theorem phi_193 : Nat.totient 193 = 192 := Nat.totient_prime (by norm_num : Nat.Prime 193)
private theorem phi_194 : Nat.totient 194 = 96 := by
  change Nat.totient (2 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 97), phi_2, phi_97]
private theorem phi_195 : Nat.totient 195 = 96 := by
  change Nat.totient (3 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 65), phi_3, phi_65]
private theorem phi_196 : Nat.totient 196 = 84 := by
  change Nat.totient (4 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 49), phi_4, phi_49]
private theorem phi_198 : Nat.totient 198 = 60 := by
  change Nat.totient (2 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 99), phi_2, phi_99]
private theorem phi_199 : Nat.totient 199 = 198 := Nat.totient_prime (by norm_num : Nat.Prime 199)
private theorem phi_201 : Nat.totient 201 = 132 := by
  change Nat.totient (3 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 67), phi_3, phi_67]
private theorem phi_203 : Nat.totient 203 = 168 := by
  change Nat.totient (7 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 29), phi_7, phi_29]
private theorem phi_206 : Nat.totient 206 = 102 := by
  change Nat.totient (2 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 103), phi_2, phi_103]
private theorem phi_207 : Nat.totient 207 = 132 := by
  change Nat.totient (9 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 23), phi_9, phi_23]
private theorem phi_208 : Nat.totient 208 = 96 := by
  change Nat.totient (16 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 13), phi_16, phi_13]
private theorem phi_209 : Nat.totient 209 = 180 := by
  change Nat.totient (11 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 19), phi_11, phi_19]
private theorem phi_210 : Nat.totient 210 = 48 := by
  change Nat.totient (2 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 105), phi_2, phi_105]
private theorem phi_215 : Nat.totient 215 = 168 := by
  change Nat.totient (5 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 43), phi_5, phi_43]
private theorem phi_216 : Nat.totient 216 = 72 := by
  change Nat.totient (8 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 27), phi_8, phi_27]
private theorem phi_217 : Nat.totient 217 = 180 := by
  change Nat.totient (7 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 31), phi_7, phi_31]
private theorem phi_219 : Nat.totient 219 = 144 := by
  change Nat.totient (3 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 73), phi_3, phi_73]
private theorem phi_221 : Nat.totient 221 = 192 := by
  change Nat.totient (13 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 17), phi_13, phi_17]
private theorem phi_222 : Nat.totient 222 = 72 := by
  change Nat.totient (2 * 111) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 111), phi_2, phi_111]
private theorem phi_224 : Nat.totient 224 = 96 := by
  change Nat.totient (32 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 7), phi_32, phi_7]
private theorem phi_225 : Nat.totient 225 = 120 := by
  change Nat.totient (9 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 25), phi_9, phi_25]
private theorem phi_228 : Nat.totient 228 = 72 := by
  change Nat.totient (4 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 57), phi_4, phi_57]
private theorem phi_229 : Nat.totient 229 = 228 := Nat.totient_prime (by norm_num : Nat.Prime 229)
private theorem phi_231 : Nat.totient 231 = 120 := by
  change Nat.totient (3 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 77), phi_3, phi_77]
private theorem phi_234 : Nat.totient 234 = 72 := by
  change Nat.totient (2 * 117) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 117), phi_2, phi_117]
private theorem phi_237 : Nat.totient 237 = 156 := by
  change Nat.totient (3 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 79), phi_3, phi_79]
private theorem phi_238 : Nat.totient 238 = 96 := by
  change Nat.totient (2 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 119), phi_2, phi_119]
private theorem phi_241 : Nat.totient 241 = 240 := Nat.totient_prime (by norm_num : Nat.Prime 241)
private theorem phi_243 : Nat.totient 243 = 162 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 4
private theorem phi_244 : Nat.totient 244 = 120 := by
  change Nat.totient (4 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 61), phi_4, phi_61]
private theorem phi_245 : Nat.totient 245 = 168 := by
  change Nat.totient (5 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 49), phi_5, phi_49]
private theorem phi_247 : Nat.totient 247 = 216 := by
  change Nat.totient (13 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 19), phi_13, phi_19]
private theorem phi_248 : Nat.totient 248 = 120 := by
  change Nat.totient (8 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 31), phi_8, phi_31]
private theorem phi_252 : Nat.totient 252 = 72 := by
  change Nat.totient (4 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 63), phi_4, phi_63]
private theorem phi_258 : Nat.totient 258 = 84 := by
  change Nat.totient (2 * 129) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 129), phi_2, phi_129]
private theorem phi_259 : Nat.totient 259 = 216 := by
  change Nat.totient (7 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 37), phi_7, phi_37]
private theorem phi_260 : Nat.totient 260 = 96 := by
  change Nat.totient (4 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 65), phi_4, phi_65]
private theorem phi_261 : Nat.totient 261 = 168 := by
  change Nat.totient (9 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 29), phi_9, phi_29]
private theorem phi_268 : Nat.totient 268 = 132 := by
  change Nat.totient (4 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 67), phi_4, phi_67]
private theorem phi_270 : Nat.totient 270 = 72 := by
  change Nat.totient (2 * 135) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 135), phi_2, phi_135]
private theorem phi_271 : Nat.totient 271 = 270 := Nat.totient_prime (by norm_num : Nat.Prime 271)
private theorem phi_273 : Nat.totient 273 = 144 := by
  change Nat.totient (3 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 91), phi_3, phi_91]
private theorem phi_276 : Nat.totient 276 = 88 := by
  change Nat.totient (4 * 69) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 69), phi_4, phi_69]
private theorem phi_277 : Nat.totient 277 = 276 := Nat.totient_prime (by norm_num : Nat.Prime 277)
private theorem phi_279 : Nat.totient 279 = 180 := by
  change Nat.totient (9 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 31), phi_9, phi_31]
private theorem phi_280 : Nat.totient 280 = 96 := by
  change Nat.totient (8 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 35), phi_8, phi_35]
private theorem phi_285 : Nat.totient 285 = 144 := by
  change Nat.totient (3 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 95), phi_3, phi_95]
private theorem phi_286 : Nat.totient 286 = 120 := by
  change Nat.totient (2 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 143), phi_2, phi_143]
private theorem phi_287 : Nat.totient 287 = 240 := by
  change Nat.totient (7 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 41), phi_7, phi_41]
private theorem phi_288 : Nat.totient 288 = 96 := by
  change Nat.totient (32 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 9), phi_32, phi_9]
private theorem phi_291 : Nat.totient 291 = 192 := by
  change Nat.totient (3 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 97), phi_3, phi_97]
private theorem phi_292 : Nat.totient 292 = 144 := by
  change Nat.totient (4 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 73), phi_4, phi_73]
private theorem phi_294 : Nat.totient 294 = 84 := by
  change Nat.totient (2 * 147) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 147), phi_2, phi_147]
private theorem phi_296 : Nat.totient 296 = 144 := by
  change Nat.totient (8 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 37), phi_8, phi_37]
private theorem phi_297 : Nat.totient 297 = 180 := by
  change Nat.totient (27 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 11), phi_27, phi_11]
private theorem phi_299 : Nat.totient 299 = 264 := by
  change Nat.totient (13 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 23), phi_13, phi_23]
private theorem phi_301 : Nat.totient 301 = 252 := by
  change Nat.totient (7 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 43), phi_7, phi_43]
private theorem phi_304 : Nat.totient 304 = 144 := by
  change Nat.totient (16 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 19), phi_16, phi_19]
private theorem phi_305 : Nat.totient 305 = 240 := by
  change Nat.totient (5 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 61), phi_5, phi_61]
private theorem phi_306 : Nat.totient 306 = 96 := by
  change Nat.totient (2 * 153) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 153), phi_2, phi_153]
private theorem phi_307 : Nat.totient 307 = 306 := Nat.totient_prime (by norm_num : Nat.Prime 307)
private theorem phi_308 : Nat.totient 308 = 120 := by
  change Nat.totient (4 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 77), phi_4, phi_77]
private theorem phi_310 : Nat.totient 310 = 120 := by
  change Nat.totient (2 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 155), phi_2, phi_155]
private theorem phi_312 : Nat.totient 312 = 96 := by
  change Nat.totient (8 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 39), phi_8, phi_39]
private theorem phi_313 : Nat.totient 313 = 312 := Nat.totient_prime (by norm_num : Nat.Prime 313)
private theorem phi_314 : Nat.totient 314 = 156 := by
  change Nat.totient (2 * 157) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 157), phi_2, phi_157]
private theorem phi_315 : Nat.totient 315 = 144 := by
  change Nat.totient (9 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 35), phi_9, phi_35]
private theorem phi_316 : Nat.totient 316 = 156 := by
  change Nat.totient (4 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 79), phi_4, phi_79]
private theorem phi_322 : Nat.totient 322 = 132 := by
  change Nat.totient (2 * 161) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 161), phi_2, phi_161]
private theorem phi_323 : Nat.totient 323 = 288 := by
  change Nat.totient (17 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 17 19), phi_17, phi_19]
private theorem phi_324 : Nat.totient 324 = 108 := by
  change Nat.totient (4 * 81) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 81), phi_4, phi_81]
private theorem phi_325 : Nat.totient 325 = 240 := by
  change Nat.totient (25 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 13), phi_25, phi_13]
private theorem phi_327 : Nat.totient 327 = 216 := by
  change Nat.totient (3 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 109), phi_3, phi_109]
private theorem phi_333 : Nat.totient 333 = 216 := by
  change Nat.totient (9 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 37), phi_9, phi_37]
private theorem phi_335 : Nat.totient 335 = 264 := by
  change Nat.totient (5 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 67), phi_5, phi_67]
private theorem phi_336 : Nat.totient 336 = 96 := by
  change Nat.totient (16 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 21), phi_16, phi_21]
private theorem phi_337 : Nat.totient 337 = 336 := Nat.totient_prime (by norm_num : Nat.Prime 337)
private theorem phi_338 : Nat.totient 338 = 156 := by
  change Nat.totient (2 * 169) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 169), phi_2, phi_169]
private theorem phi_342 : Nat.totient 342 = 108 := by
  change Nat.totient (2 * 171) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 171), phi_2, phi_171]
private theorem phi_344 : Nat.totient 344 = 168 := by
  change Nat.totient (8 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 43), phi_8, phi_43]
private theorem phi_349 : Nat.totient 349 = 348 := Nat.totient_prime (by norm_num : Nat.Prime 349)
private theorem phi_350 : Nat.totient 350 = 120 := by
  change Nat.totient (2 * 175) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 175), phi_2, phi_175]
private theorem phi_351 : Nat.totient 351 = 216 := by
  change Nat.totient (27 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 13), phi_27, phi_13]
private theorem phi_357 : Nat.totient 357 = 192 := by
  change Nat.totient (3 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 119), phi_3, phi_119]
private theorem phi_360 : Nat.totient 360 = 96 := by
  change Nat.totient (8 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 45), phi_8, phi_45]
private theorem phi_362 : Nat.totient 362 = 180 := by
  change Nat.totient (2 * 181) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 181), phi_2, phi_181]
private theorem phi_364 : Nat.totient 364 = 144 := by
  change Nat.totient (4 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 91), phi_4, phi_91]
private theorem phi_365 : Nat.totient 365 = 288 := by
  change Nat.totient (5 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 73), phi_5, phi_73]
private theorem phi_366 : Nat.totient 366 = 120 := by
  change Nat.totient (2 * 183) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 183), phi_2, phi_183]
private theorem phi_369 : Nat.totient 369 = 240 := by
  change Nat.totient (9 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 41), phi_9, phi_41]
private theorem phi_370 : Nat.totient 370 = 144 := by
  change Nat.totient (2 * 185) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 185), phi_2, phi_185]
private theorem phi_371 : Nat.totient 371 = 312 := by
  change Nat.totient (7 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 53), phi_7, phi_53]
private theorem phi_372 : Nat.totient 372 = 120 := by
  change Nat.totient (4 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 93), phi_4, phi_93]
private theorem phi_377 : Nat.totient 377 = 336 := by
  change Nat.totient (13 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 29), phi_13, phi_29]
private theorem phi_378 : Nat.totient 378 = 108 := by
  change Nat.totient (2 * 189) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 189), phi_2, phi_189]
private theorem phi_380 : Nat.totient 380 = 144 := by
  change Nat.totient (4 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 95), phi_4, phi_95]
private theorem phi_381 : Nat.totient 381 = 252 := by
  change Nat.totient (3 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 127), phi_3, phi_127]
private theorem phi_385 : Nat.totient 385 = 240 := by
  change Nat.totient (5 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 77), phi_5, phi_77]
private theorem phi_386 : Nat.totient 386 = 192 := by
  change Nat.totient (2 * 193) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 193), phi_2, phi_193]
private theorem phi_387 : Nat.totient 387 = 252 := by
  change Nat.totient (9 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 43), phi_9, phi_43]
private theorem phi_388 : Nat.totient 388 = 192 := by
  change Nat.totient (4 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 97), phi_4, phi_97]
private theorem phi_390 : Nat.totient 390 = 96 := by
  change Nat.totient (2 * 195) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 195), phi_2, phi_195]
private theorem phi_392 : Nat.totient 392 = 168 := by
  change Nat.totient (8 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 49), phi_8, phi_49]
private theorem phi_395 : Nat.totient 395 = 312 := by
  change Nat.totient (5 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 79), phi_5, phi_79]
private theorem phi_396 : Nat.totient 396 = 120 := by
  change Nat.totient (4 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 99), phi_4, phi_99]
private theorem phi_398 : Nat.totient 398 = 198 := by
  change Nat.totient (2 * 199) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 199), phi_2, phi_199]
private theorem phi_399 : Nat.totient 399 = 216 := by
  change Nat.totient (3 * 133) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 133), phi_3, phi_133]
private theorem phi_402 : Nat.totient 402 = 132 := by
  change Nat.totient (2 * 201) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 201), phi_2, phi_201]
private theorem phi_403 : Nat.totient 403 = 360 := by
  change Nat.totient (13 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 31), phi_13, phi_31]
private theorem phi_405 : Nat.totient 405 = 216 := by
  change Nat.totient (81 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 81 5), phi_81, phi_5]
private theorem phi_406 : Nat.totient 406 = 168 := by
  change Nat.totient (2 * 203) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 203), phi_2, phi_203]
private theorem phi_407 : Nat.totient 407 = 360 := by
  change Nat.totient (11 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 37), phi_11, phi_37]
private theorem phi_409 : Nat.totient 409 = 408 := Nat.totient_prime (by norm_num : Nat.Prime 409)
private theorem phi_413 : Nat.totient 413 = 348 := by
  change Nat.totient (7 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 59), phi_7, phi_59]
private theorem phi_414 : Nat.totient 414 = 132 := by
  change Nat.totient (2 * 207) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 207), phi_2, phi_207]
private theorem phi_416 : Nat.totient 416 = 192 := by
  change Nat.totient (32 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 13), phi_32, phi_13]
private theorem phi_418 : Nat.totient 418 = 180 := by
  change Nat.totient (2 * 209) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 209), phi_2, phi_209]
private theorem phi_420 : Nat.totient 420 = 96 := by
  change Nat.totient (4 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 105), phi_4, phi_105]
private theorem phi_429 : Nat.totient 429 = 240 := by
  change Nat.totient (3 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 143), phi_3, phi_143]
private theorem phi_430 : Nat.totient 430 = 168 := by
  change Nat.totient (2 * 215) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 215), phi_2, phi_215]
private theorem phi_432 : Nat.totient 432 = 144 := by
  change Nat.totient (16 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 27), phi_16, phi_27]
private theorem phi_433 : Nat.totient 433 = 432 := Nat.totient_prime (by norm_num : Nat.Prime 433)
private theorem phi_434 : Nat.totient 434 = 180 := by
  change Nat.totient (2 * 217) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 217), phi_2, phi_217]
private theorem phi_436 : Nat.totient 436 = 216 := by
  change Nat.totient (4 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 109), phi_4, phi_109]
private theorem phi_438 : Nat.totient 438 = 144 := by
  change Nat.totient (2 * 219) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 219), phi_2, phi_219]
private theorem phi_441 : Nat.totient 441 = 252 := by
  change Nat.totient (9 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 49), phi_9, phi_49]
private theorem phi_442 : Nat.totient 442 = 192 := by
  change Nat.totient (2 * 221) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 221), phi_2, phi_221]
private theorem phi_444 : Nat.totient 444 = 144 := by
  change Nat.totient (4 * 111) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 111), phi_4, phi_111]
private theorem phi_448 : Nat.totient 448 = 192 := by
  change Nat.totient (64 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 7), phi_64, phi_7]
private theorem phi_450 : Nat.totient 450 = 120 := by
  change Nat.totient (2 * 225) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 225), phi_2, phi_225]
private theorem phi_453 : Nat.totient 453 = 300 := by
  change Nat.totient (3 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 151), phi_3, phi_151]
private theorem phi_455 : Nat.totient 455 = 288 := by
  change Nat.totient (5 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 91), phi_5, phi_91]
private theorem phi_456 : Nat.totient 456 = 144 := by
  change Nat.totient (8 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 57), phi_8, phi_57]
private theorem phi_457 : Nat.totient 457 = 456 := Nat.totient_prime (by norm_num : Nat.Prime 457)
private theorem phi_459 : Nat.totient 459 = 288 := by
  change Nat.totient (27 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 17), phi_27, phi_17]
private theorem phi_462 : Nat.totient 462 = 120 := by
  change Nat.totient (2 * 231) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 231), phi_2, phi_231]
private theorem phi_465 : Nat.totient 465 = 240 := by
  change Nat.totient (3 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 155), phi_3, phi_155]
private theorem phi_468 : Nat.totient 468 = 144 := by
  change Nat.totient (4 * 117) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 117), phi_4, phi_117]
private theorem phi_471 : Nat.totient 471 = 312 := by
  change Nat.totient (3 * 157) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 157), phi_3, phi_157]
private theorem phi_474 : Nat.totient 474 = 156 := by
  change Nat.totient (2 * 237) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 237), phi_2, phi_237]
private theorem phi_476 : Nat.totient 476 = 192 := by
  change Nat.totient (4 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 119), phi_4, phi_119]
private theorem phi_477 : Nat.totient 477 = 312 := by
  change Nat.totient (9 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 53), phi_9, phi_53]
private theorem phi_481 : Nat.totient 481 = 432 := by
  change Nat.totient (13 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 37), phi_13, phi_37]
private theorem phi_482 : Nat.totient 482 = 240 := by
  change Nat.totient (2 * 241) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 241), phi_2, phi_241]
private theorem phi_483 : Nat.totient 483 = 264 := by
  change Nat.totient (3 * 161) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 161), phi_3, phi_161]
private theorem phi_488 : Nat.totient 488 = 240 := by
  change Nat.totient (8 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 61), phi_8, phi_61]
private theorem phi_489 : Nat.totient 489 = 324 := by
  change Nat.totient (3 * 163) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 163), phi_3, phi_163]
private theorem phi_490 : Nat.totient 490 = 168 := by
  change Nat.totient (2 * 245) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 245), phi_2, phi_245]
private theorem phi_494 : Nat.totient 494 = 216 := by
  change Nat.totient (2 * 247) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 247), phi_2, phi_247]
private theorem phi_495 : Nat.totient 495 = 240 := by
  change Nat.totient (9 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 55), phi_9, phi_55]
private theorem phi_504 : Nat.totient 504 = 144 := by
  change Nat.totient (8 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 63), phi_8, phi_63]
private theorem phi_508 : Nat.totient 508 = 252 := by
  change Nat.totient (4 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 127), phi_4, phi_127]
private theorem phi_511 : Nat.totient 511 = 432 := by
  change Nat.totient (7 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 73), phi_7, phi_73]
private theorem phi_513 : Nat.totient 513 = 324 := by
  change Nat.totient (27 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 19), phi_27, phi_19]
private theorem phi_516 : Nat.totient 516 = 168 := by
  change Nat.totient (4 * 129) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 129), phi_4, phi_129]
private theorem phi_518 : Nat.totient 518 = 216 := by
  change Nat.totient (2 * 259) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 259), phi_2, phi_259]
private theorem phi_520 : Nat.totient 520 = 192 := by
  change Nat.totient (8 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 65), phi_8, phi_65]
private theorem phi_522 : Nat.totient 522 = 168 := by
  change Nat.totient (2 * 261) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 261), phi_2, phi_261]
private theorem phi_525 : Nat.totient 525 = 240 := by
  change Nat.totient (3 * 175) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 175), phi_3, phi_175]
private theorem phi_531 : Nat.totient 531 = 348 := by
  change Nat.totient (9 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 59), phi_9, phi_59]
private theorem phi_532 : Nat.totient 532 = 216 := by
  change Nat.totient (4 * 133) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 133), phi_4, phi_133]
private theorem phi_536 : Nat.totient 536 = 264 := by
  change Nat.totient (8 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 67), phi_8, phi_67]
private theorem phi_540 : Nat.totient 540 = 144 := by
  change Nat.totient (4 * 135) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 135), phi_4, phi_135]
private theorem phi_546 : Nat.totient 546 = 144 := by
  change Nat.totient (2 * 273) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 273), phi_2, phi_273]
private theorem phi_551 : Nat.totient 551 = 504 := by
  change Nat.totient (19 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 19 29), phi_19, phi_29]
private theorem phi_555 : Nat.totient 555 = 288 := by
  change Nat.totient (3 * 185) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 185), phi_3, phi_185]
private theorem phi_558 : Nat.totient 558 = 180 := by
  change Nat.totient (2 * 279) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 279), phi_2, phi_279]
private theorem phi_559 : Nat.totient 559 = 504 := by
  change Nat.totient (13 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 43), phi_13, phi_43]
private theorem phi_560 : Nat.totient 560 = 192 := by
  change Nat.totient (16 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 35), phi_16, phi_35]
private theorem phi_567 : Nat.totient 567 = 324 := by
  change Nat.totient (81 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 81 7), phi_81, phi_7]
private theorem phi_570 : Nat.totient 570 = 144 := by
  change Nat.totient (2 * 285) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 285), phi_2, phi_285]
private theorem phi_572 : Nat.totient 572 = 240 := by
  change Nat.totient (4 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 143), phi_4, phi_143]
private theorem phi_574 : Nat.totient 574 = 240 := by
  change Nat.totient (2 * 287) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 287), phi_2, phi_287]
private theorem phi_576 : Nat.totient 576 = 192 := by
  change Nat.totient (64 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 9), phi_64, phi_9]
private theorem phi_582 : Nat.totient 582 = 192 := by
  change Nat.totient (2 * 291) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 291), phi_2, phi_291]
private theorem phi_584 : Nat.totient 584 = 288 := by
  change Nat.totient (8 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 73), phi_8, phi_73]
private theorem phi_585 : Nat.totient 585 = 288 := by
  change Nat.totient (9 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 65), phi_9, phi_65]
private theorem phi_588 : Nat.totient 588 = 168 := by
  change Nat.totient (4 * 147) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 147), phi_4, phi_147]
private theorem phi_592 : Nat.totient 592 = 288 := by
  change Nat.totient (16 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 37), phi_16, phi_37]
private theorem phi_594 : Nat.totient 594 = 180 := by
  change Nat.totient (2 * 297) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 297), phi_2, phi_297]
private theorem phi_598 : Nat.totient 598 = 264 := by
  change Nat.totient (2 * 299) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 299), phi_2, phi_299]
private theorem phi_602 : Nat.totient 602 = 252 := by
  change Nat.totient (2 * 301) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 301), phi_2, phi_301]
private theorem phi_604 : Nat.totient 604 = 300 := by
  change Nat.totient (4 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 151), phi_4, phi_151]
private theorem phi_608 : Nat.totient 608 = 288 := by
  change Nat.totient (32 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 19), phi_32, phi_19]
private theorem phi_609 : Nat.totient 609 = 336 := by
  change Nat.totient (3 * 203) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 203), phi_3, phi_203]
private theorem phi_610 : Nat.totient 610 = 240 := by
  change Nat.totient (2 * 305) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 305), phi_2, phi_305]
private theorem phi_611 : Nat.totient 611 = 552 := by
  change Nat.totient (13 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 47), phi_13, phi_47]
private theorem phi_612 : Nat.totient 612 = 192 := by
  change Nat.totient (4 * 153) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 153), phi_4, phi_153]
private theorem phi_613 : Nat.totient 613 = 612 := Nat.totient_prime (by norm_num : Nat.Prime 613)
private theorem phi_616 : Nat.totient 616 = 240 := by
  change Nat.totient (8 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 77), phi_8, phi_77]
private theorem phi_620 : Nat.totient 620 = 240 := by
  change Nat.totient (4 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 155), phi_4, phi_155]
private theorem phi_623 : Nat.totient 623 = 528 := by
  change Nat.totient (7 * 89) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 89), phi_7, phi_89]
private theorem phi_624 : Nat.totient 624 = 192 := by
  change Nat.totient (16 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 39), phi_16, phi_39]
private theorem phi_626 : Nat.totient 626 = 312 := by
  change Nat.totient (2 * 313) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 313), phi_2, phi_313]
private theorem phi_628 : Nat.totient 628 = 312 := by
  change Nat.totient (4 * 157) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 157), phi_4, phi_157]
private theorem phi_629 : Nat.totient 629 = 576 := by
  change Nat.totient (17 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 17 37), phi_17, phi_37]
private theorem phi_630 : Nat.totient 630 = 144 := by
  change Nat.totient (2 * 315) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 315), phi_2, phi_315]
private theorem phi_632 : Nat.totient 632 = 312 := by
  change Nat.totient (8 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 79), phi_8, phi_79]
private theorem phi_635 : Nat.totient 635 = 504 := by
  change Nat.totient (5 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 127), phi_5, phi_127]
private theorem phi_637 : Nat.totient 637 = 504 := by
  change Nat.totient (49 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 49 13), phi_49, phi_13]
private theorem phi_645 : Nat.totient 645 = 336 := by
  change Nat.totient (3 * 215) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 215), phi_3, phi_215]
private theorem phi_646 : Nat.totient 646 = 288 := by
  change Nat.totient (2 * 323) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 323), phi_2, phi_323]
private theorem phi_650 : Nat.totient 650 = 240 := by
  change Nat.totient (2 * 325) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 325), phi_2, phi_325]
private theorem phi_652 : Nat.totient 652 = 324 := by
  change Nat.totient (4 * 163) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 163), phi_4, phi_163]
private theorem phi_654 : Nat.totient 654 = 216 := by
  change Nat.totient (2 * 327) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 327), phi_2, phi_327]
private theorem phi_657 : Nat.totient 657 = 432 := by
  change Nat.totient (9 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 73), phi_9, phi_73]
private theorem phi_666 : Nat.totient 666 = 216 := by
  change Nat.totient (2 * 333) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 333), phi_2, phi_333]
private theorem phi_670 : Nat.totient 670 = 264 := by
  change Nat.totient (2 * 335) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 335), phi_2, phi_335]
private theorem phi_671 : Nat.totient 671 = 600 := by
  change Nat.totient (11 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 61), phi_11, phi_61]
private theorem phi_672 : Nat.totient 672 = 192 := by
  change Nat.totient (32 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 21), phi_32, phi_21]
private theorem phi_673 : Nat.totient 673 = 672 := Nat.totient_prime (by norm_num : Nat.Prime 673)
private theorem phi_674 : Nat.totient 674 = 336 := by
  change Nat.totient (2 * 337) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 337), phi_2, phi_337]
private theorem phi_675 : Nat.totient 675 = 360 := by
  change Nat.totient (27 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 25), phi_27, phi_25]
private theorem phi_676 : Nat.totient 676 = 312 := by
  change Nat.totient (4 * 169) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 169), phi_4, phi_169]
private theorem phi_679 : Nat.totient 679 = 576 := by
  change Nat.totient (7 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 97), phi_7, phi_97]
private theorem phi_684 : Nat.totient 684 = 216 := by
  change Nat.totient (4 * 171) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 171), phi_4, phi_171]
private theorem phi_687 : Nat.totient 687 = 456 := by
  change Nat.totient (3 * 229) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 229), phi_3, phi_229]
private theorem phi_688 : Nat.totient 688 = 336 := by
  change Nat.totient (16 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 43), phi_16, phi_43]
private theorem phi_689 : Nat.totient 689 = 624 := by
  change Nat.totient (13 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 53), phi_13, phi_53]
private theorem phi_695 : Nat.totient 695 = 552 := by
  change Nat.totient (5 * 139) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 139), phi_5, phi_139]
private theorem phi_698 : Nat.totient 698 = 348 := by
  change Nat.totient (2 * 349) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 349), phi_2, phi_349]
private theorem phi_700 : Nat.totient 700 = 240 := by
  change Nat.totient (4 * 175) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 175), phi_4, phi_175]
private theorem phi_702 : Nat.totient 702 = 216 := by
  change Nat.totient (2 * 351) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 351), phi_2, phi_351]
private theorem phi_707 : Nat.totient 707 = 600 := by
  change Nat.totient (7 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 101), phi_7, phi_101]
private theorem phi_711 : Nat.totient 711 = 468 := by
  change Nat.totient (9 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 79), phi_9, phi_79]
private theorem phi_714 : Nat.totient 714 = 192 := by
  change Nat.totient (2 * 357) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 357), phi_2, phi_357]
private theorem phi_720 : Nat.totient 720 = 192 := by
  change Nat.totient (16 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 45), phi_16, phi_45]
private theorem phi_721 : Nat.totient 721 = 612 := by
  change Nat.totient (7 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 103), phi_7, phi_103]
private theorem phi_728 : Nat.totient 728 = 288 := by
  change Nat.totient (8 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 91), phi_8, phi_91]
private theorem phi_730 : Nat.totient 730 = 288 := by
  change Nat.totient (2 * 365) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 365), phi_2, phi_365]
private theorem phi_732 : Nat.totient 732 = 240 := by
  change Nat.totient (4 * 183) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 183), phi_4, phi_183]
private theorem phi_735 : Nat.totient 735 = 336 := by
  change Nat.totient (3 * 245) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 245), phi_3, phi_245]
private theorem phi_738 : Nat.totient 738 = 240 := by
  change Nat.totient (2 * 369) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 369), phi_2, phi_369]
private theorem phi_740 : Nat.totient 740 = 288 := by
  change Nat.totient (4 * 185) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 185), phi_4, phi_185]
private theorem phi_741 : Nat.totient 741 = 432 := by
  change Nat.totient (3 * 247) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 247), phi_3, phi_247]
private theorem phi_742 : Nat.totient 742 = 312 := by
  change Nat.totient (2 * 371) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 371), phi_2, phi_371]
private theorem phi_744 : Nat.totient 744 = 240 := by
  change Nat.totient (8 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 93), phi_8, phi_93]
private theorem phi_747 : Nat.totient 747 = 492 := by
  change Nat.totient (9 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 83), phi_9, phi_83]
private theorem phi_749 : Nat.totient 749 = 636 := by
  change Nat.totient (7 * 107) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 107), phi_7, phi_107]
private theorem phi_754 : Nat.totient 754 = 336 := by
  change Nat.totient (2 * 377) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 377), phi_2, phi_377]
private theorem phi_755 : Nat.totient 755 = 600 := by
  change Nat.totient (5 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 151), phi_5, phi_151]
private theorem phi_756 : Nat.totient 756 = 216 := by
  change Nat.totient (4 * 189) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 189), phi_4, phi_189]
private theorem phi_760 : Nat.totient 760 = 288 := by
  change Nat.totient (8 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 95), phi_8, phi_95]
private theorem phi_762 : Nat.totient 762 = 252 := by
  change Nat.totient (2 * 381) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 381), phi_2, phi_381]
private theorem phi_770 : Nat.totient 770 = 240 := by
  change Nat.totient (2 * 385) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 385), phi_2, phi_385]
private theorem phi_774 : Nat.totient 774 = 252 := by
  change Nat.totient (2 * 387) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 387), phi_2, phi_387]
private theorem phi_775 : Nat.totient 775 = 600 := by
  change Nat.totient (25 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 31), phi_25, phi_31]
private theorem phi_780 : Nat.totient 780 = 192 := by
  change Nat.totient (4 * 195) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 195), phi_4, phi_195]
private theorem phi_783 : Nat.totient 783 = 504 := by
  change Nat.totient (27 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 29), phi_27, phi_29]
private theorem phi_784 : Nat.totient 784 = 336 := by
  change Nat.totient (16 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 49), phi_16, phi_49]
private theorem phi_785 : Nat.totient 785 = 624 := by
  change Nat.totient (5 * 157) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 157), phi_5, phi_157]
private theorem phi_790 : Nat.totient 790 = 312 := by
  change Nat.totient (2 * 395) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 395), phi_2, phi_395]
private theorem phi_792 : Nat.totient 792 = 240 := by
  change Nat.totient (8 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 99), phi_8, phi_99]
private theorem phi_796 : Nat.totient 796 = 396 := by
  change Nat.totient (4 * 199) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 199), phi_4, phi_199]
private theorem phi_798 : Nat.totient 798 = 216 := by
  change Nat.totient (2 * 399) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 399), phi_2, phi_399]
private theorem phi_801 : Nat.totient 801 = 528 := by
  change Nat.totient (9 * 89) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 89), phi_9, phi_89]
private theorem phi_804 : Nat.totient 804 = 264 := by
  change Nat.totient (4 * 201) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 201), phi_4, phi_201]
private theorem phi_806 : Nat.totient 806 = 360 := by
  change Nat.totient (2 * 403) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 403), phi_2, phi_403]
private theorem phi_810 : Nat.totient 810 = 216 := by
  change Nat.totient (2 * 405) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 405), phi_2, phi_405]
private theorem phi_812 : Nat.totient 812 = 336 := by
  change Nat.totient (4 * 203) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 203), phi_4, phi_203]
private theorem phi_813 : Nat.totient 813 = 540 := by
  change Nat.totient (3 * 271) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 271), phi_3, phi_271]
private theorem phi_814 : Nat.totient 814 = 360 := by
  change Nat.totient (2 * 407) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 407), phi_2, phi_407]
private theorem phi_818 : Nat.totient 818 = 408 := by
  change Nat.totient (2 * 409) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 409), phi_2, phi_409]
private theorem phi_819 : Nat.totient 819 = 432 := by
  change Nat.totient (9 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 91), phi_9, phi_91]
private theorem phi_826 : Nat.totient 826 = 348 := by
  change Nat.totient (2 * 413) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 413), phi_2, phi_413]
private theorem phi_828 : Nat.totient 828 = 264 := by
  change Nat.totient (4 * 207) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 207), phi_4, phi_207]
private theorem phi_831 : Nat.totient 831 = 552 := by
  change Nat.totient (3 * 277) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 277), phi_3, phi_277]
private theorem phi_837 : Nat.totient 837 = 540 := by
  change Nat.totient (27 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 31), phi_27, phi_31]
private theorem phi_840 : Nat.totient 840 = 192 := by
  change Nat.totient (8 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 105), phi_8, phi_105]
private theorem phi_845 : Nat.totient 845 = 624 := by
  change Nat.totient (5 * 169) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 169), phi_5, phi_169]
private theorem phi_858 : Nat.totient 858 = 240 := by
  change Nat.totient (2 * 429) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 429), phi_2, phi_429]
private theorem phi_860 : Nat.totient 860 = 336 := by
  change Nat.totient (4 * 215) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 215), phi_4, phi_215]
private theorem phi_861 : Nat.totient 861 = 480 := by
  change Nat.totient (3 * 287) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 287), phi_3, phi_287]
private theorem phi_864 : Nat.totient 864 = 288 := by
  change Nat.totient (32 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 27), phi_32, phi_27]
private theorem phi_866 : Nat.totient 866 = 432 := by
  change Nat.totient (2 * 433) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 433), phi_2, phi_433]
private theorem phi_873 : Nat.totient 873 = 576 := by
  change Nat.totient (9 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 97), phi_9, phi_97]
private theorem phi_875 : Nat.totient 875 = 600 := by
  change Nat.totient (125 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 125 7), phi_125, phi_7]
private theorem phi_876 : Nat.totient 876 = 288 := by
  change Nat.totient (4 * 219) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 219), phi_4, phi_219]
private theorem phi_882 : Nat.totient 882 = 252 := by
  change Nat.totient (2 * 441) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 441), phi_2, phi_441]
private theorem phi_884 : Nat.totient 884 = 384 := by
  change Nat.totient (4 * 221) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 221), phi_4, phi_221]
private theorem phi_888 : Nat.totient 888 = 288 := by
  change Nat.totient (8 * 111) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 111), phi_8, phi_111]
private theorem phi_891 : Nat.totient 891 = 540 := by
  change Nat.totient (81 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 81 11), phi_81, phi_11]
private theorem phi_897 : Nat.totient 897 = 528 := by
  change Nat.totient (3 * 299) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 299), phi_3, phi_299]
private theorem phi_900 : Nat.totient 900 = 240 := by
  change Nat.totient (4 * 225) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 225), phi_4, phi_225]
private theorem phi_903 : Nat.totient 903 = 504 := by
  change Nat.totient (3 * 301) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 301), phi_3, phi_301]
private theorem phi_906 : Nat.totient 906 = 300 := by
  change Nat.totient (2 * 453) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 453), phi_2, phi_453]
private theorem phi_909 : Nat.totient 909 = 600 := by
  change Nat.totient (9 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 101), phi_9, phi_101]
private theorem phi_910 : Nat.totient 910 = 288 := by
  change Nat.totient (2 * 455) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 455), phi_2, phi_455]
private theorem phi_912 : Nat.totient 912 = 288 := by
  change Nat.totient (16 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 57), phi_16, phi_57]
private theorem phi_914 : Nat.totient 914 = 456 := by
  change Nat.totient (2 * 457) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 457), phi_2, phi_457]
private theorem phi_915 : Nat.totient 915 = 480 := by
  change Nat.totient (3 * 305) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 305), phi_3, phi_305]
private theorem phi_918 : Nat.totient 918 = 288 := by
  change Nat.totient (2 * 459) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 459), phi_2, phi_459]
private theorem phi_921 : Nat.totient 921 = 612 := by
  change Nat.totient (3 * 307) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 307), phi_3, phi_307]
private theorem phi_927 : Nat.totient 927 = 612 := by
  change Nat.totient (9 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 103), phi_9, phi_103]
private theorem phi_930 : Nat.totient 930 = 240 := by
  change Nat.totient (2 * 465) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 465), phi_2, phi_465]
private theorem phi_936 : Nat.totient 936 = 288 := by
  change Nat.totient (8 * 117) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 117), phi_8, phi_117]
private theorem phi_939 : Nat.totient 939 = 624 := by
  change Nat.totient (3 * 313) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 313), phi_3, phi_313]
private theorem phi_942 : Nat.totient 942 = 312 := by
  change Nat.totient (2 * 471) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 471), phi_2, phi_471]
private theorem phi_948 : Nat.totient 948 = 312 := by
  change Nat.totient (4 * 237) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 237), phi_4, phi_237]
private theorem phi_954 : Nat.totient 954 = 312 := by
  change Nat.totient (2 * 477) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 477), phi_2, phi_477]
private theorem phi_962 : Nat.totient 962 = 432 := by
  change Nat.totient (2 * 481) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 481), phi_2, phi_481]
private theorem phi_963 : Nat.totient 963 = 636 := by
  change Nat.totient (9 * 107) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 107), phi_9, phi_107]
private theorem phi_964 : Nat.totient 964 = 480 := by
  change Nat.totient (4 * 241) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 241), phi_4, phi_241]
private theorem phi_966 : Nat.totient 966 = 264 := by
  change Nat.totient (2 * 483) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 483), phi_2, phi_483]
private theorem phi_969 : Nat.totient 969 = 576 := by
  change Nat.totient (3 * 323) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 323), phi_3, phi_323]
private theorem phi_972 : Nat.totient 972 = 324 := by
  change Nat.totient (4 * 243) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 243), phi_4, phi_243]
private theorem phi_978 : Nat.totient 978 = 324 := by
  change Nat.totient (2 * 489) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 489), phi_2, phi_489]
private theorem phi_980 : Nat.totient 980 = 336 := by
  change Nat.totient (4 * 245) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 245), phi_4, phi_245]

private theorem rows_27 (n : ℕ) (hl : 27 ≤ n) (hh : n ≤ 58) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 6) (by decide) phi_6 phi_21 (by decide) prime_2
  · exact from_witness (k := 1) (by decide) phi_1 phi_27 (by decide) prime_2
  · exact from_witness (k := 2) (by decide) phi_2 phi_27 (by decide) prime_2
  · exact from_witness (k := 4) (by decide) phi_4 phi_26 (by decide) prime_2
  · exact from_witness (k := 3) (by decide) phi_3 phi_28 (by decide) prime_2
  · exact from_witness (k := 4) (by decide) phi_4 phi_28 (by decide) prime_2
  · exact from_witness (k := 7) (by decide) phi_7 phi_26 (by decide) prime_4
  · exact from_witness (k := 6) (by decide) phi_6 phi_28 (by decide) prime_2
  · exact from_witness (k := 7) (by decide) phi_7 phi_28 (by decide) prime_4
  · exact from_witness (k := 15) (by decide) phi_15 phi_21 (by decide) prime_5
  · exact from_witness (k := 9) (by decide) phi_9 phi_28 (by decide) prime_4
  · exact from_witness (k := 17) (by decide) phi_17 phi_21 (by decide) prime_9
  · exact from_witness (k := 1) (by decide) phi_1 phi_38 (by decide) prime_2
  · exact from_witness (k := 2) (by decide) phi_2 phi_38 (by decide) prime_2
  · exact from_witness (k := 4) (by decide) phi_4 phi_37 (by decide) prime_4
  · exact from_witness (k := 6) (by decide) phi_6 phi_36 (by decide) prime_2
  · exact from_witness (k := 6) (by decide) phi_6 phi_37 (by decide) prime_4
  · exact from_witness (k := 1) (by decide) phi_1 phi_43 (by decide) prime_4
  · exact from_witness (k := 3) (by decide) phi_3 phi_42 (by decide) prime_2
  · exact from_witness (k := 4) (by decide) phi_4 phi_42 (by decide) prime_2
  · exact from_witness (k := 8) (by decide) phi_8 phi_39 (by decide) prime_4
  · exact from_witness (k := 6) (by decide) phi_6 phi_42 (by decide) prime_2
  · exact from_witness (k := 7) (by decide) phi_7 phi_42 (by decide) prime_4
  · exact from_witness (k := 1) (by decide) phi_1 phi_49 (by decide) prime_4
  · exact from_witness (k := 2) (by decide) phi_2 phi_49 (by decide) prime_4
  · exact from_witness (k := 7) (by decide) phi_7 phi_45 (by decide) prime_5
  · exact from_witness (k := 8) (by decide) phi_8 phi_45 (by decide) prime_4
  · exact from_witness (k := 18) (by decide) phi_18 phi_36 (by decide) prime_4
  · exact from_witness (k := 1) (by decide) phi_1 phi_54 (by decide) prime_2
  · exact from_witness (k := 2) (by decide) phi_2 phi_54 (by decide) prime_2
  · exact from_witness (k := 5) (by decide) phi_5 phi_52 (by decide) prime_4
  · exact from_witness (k := 16) (by decide) phi_16 phi_42 (by decide) prime_5

private theorem rows_59 (n : ℕ) (hl : 59 ≤ n) (hh : n ≤ 90) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 7) (by decide) phi_7 phi_52 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_57 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_57 (by decide) prime_4
  · exact from_witness (k := 10) (by decide) phi_10 phi_52 (by decide) prime_4
  · exact from_witness (k := 6) (by decide) phi_6 phi_57 (by decide) prime_4
  · exact from_witness (k := 8) (by decide) phi_8 phi_56 (by decide) prime_4
  · exact from_witness (k := 8) (by decide) phi_8 phi_57 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_63 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_63 (by decide) prime_4
  · exact from_witness (k := 12) (by decide) phi_12 phi_56 (by decide) prime_4
  · exact from_witness (k := 6) (by decide) phi_6 phi_63 (by decide) prime_4
  · exact from_witness (k := 14) (by decide) phi_14 phi_56 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_65 (by decide) prime_5
  · exact from_witness (k := 30) (by decide) phi_30 phi_42 (by decide) prime_5
  · exact from_witness (k := 10) (by decide) phi_10 phi_63 (by decide) prime_5
  · exact from_witness (k := 18) (by decide) phi_18 phi_56 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_70 (by decide) prime_4
  · exact from_witness (k := 20) (by decide) phi_20 phi_56 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_74 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_74 (by decide) prime_4
  · exact from_witness (k := 3) (by decide) phi_3 phi_76 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_76 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_76 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_76 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_78 (by decide) prime_4
  · exact from_witness (k := 12) (by decide) phi_12 phi_72 (by decide) prime_4
  · exact from_witness (k := 7) (by decide) phi_7 phi_78 (by decide) prime_5
  · exact from_witness (k := 8) (by decide) phi_8 phi_78 (by decide) prime_4
  · exact from_witness (k := 1) (by decide) phi_1 phi_86 (by decide) prime_4
  · exact from_witness (k := 2) (by decide) phi_2 phi_86 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_84 (by decide) prime_4
  · exact from_witness (k := 12) (by decide) phi_12 phi_78 (by decide) prime_4

private theorem rows_91 (n : ℕ) (hl : 91 ≤ n) (hh : n ≤ 122) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 7) (by decide) phi_7 phi_84 (by decide) prime_5
  · exact from_witness (k := 8) (by decide) phi_8 phi_84 (by decide) prime_4
  · exact from_witness (k := 9) (by decide) phi_9 phi_84 (by decide) prime_5
  · exact from_witness (k := 10) (by decide) phi_10 phi_84 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_90 (by decide) prime_4
  · exact from_witness (k := 12) (by decide) phi_12 phi_84 (by decide) prime_4
  · exact from_witness (k := 7) (by decide) phi_7 phi_90 (by decide) prime_5
  · exact from_witness (k := 8) (by decide) phi_8 phi_90 (by decide) prime_4
  · exact from_witness (k := 1) (by decide) phi_1 phi_98 (by decide) prime_4
  · exact from_witness (k := 2) (by decide) phi_2 phi_98 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_97 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_90 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_99 (by decide) prime_6
  · exact from_witness (k := 14) (by decide) phi_14 phi_90 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_99 (by decide) prime_6
  · exact from_witness (k := 16) (by decide) phi_16 phi_90 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_104 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_105 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_105 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_104 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_108 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_108 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_108 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_108 (by decide) prime_4
  · exact from_witness (k := 3) (by decide) phi_3 phi_112 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_112 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_114 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_114 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_114 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_114 (by decide) prime_4
  · exact from_witness (k := 7) (by decide) phi_7 phi_114 (by decide) prime_6
  · exact from_witness (k := 8) (by decide) phi_8 phi_114 (by decide) prime_5

private theorem rows_123 (n : ℕ) (hl : 123 ≤ n) (hh : n ≤ 154) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 9) (by decide) phi_9 phi_114 (by decide) prime_6
  · exact from_witness (k := 10) (by decide) phi_10 phi_114 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_122 (by decide) prime_6
  · exact from_witness (k := 12) (by decide) phi_12 phi_114 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_124 (by decide) prime_6
  · exact from_witness (k := 4) (by decide) phi_4 phi_124 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_126 (by decide) prime_4
  · exact from_witness (k := 4) (by decide) phi_4 phi_126 (by decide) prime_4
  · exact from_witness (k := 5) (by decide) phi_5 phi_126 (by decide) prime_5
  · exact from_witness (k := 6) (by decide) phi_6 phi_126 (by decide) prime_4
  · exact from_witness (k := 3) (by decide) phi_3 phi_130 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_130 (by decide) prime_5
  · exact from_witness (k := 1) (by decide) phi_1 phi_134 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_130 (by decide) prime_5
  · exact from_witness (k := 8) (by decide) phi_8 phi_129 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_126 (by decide) prime_5
  · exact from_witness (k := 10) (by decide) phi_10 phi_129 (by decide) prime_9
  · exact from_witness (k := 10) (by decide) phi_10 phi_130 (by decide) prime_6
  · exact from_witness (k := 11) (by decide) phi_11 phi_130 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_130 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_140 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_140 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_140 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_140 (by decide) prime_5
  · exact from_witness (k := 3) (by decide) phi_3 phi_144 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_144 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_144 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_144 (by decide) prime_5
  · exact from_witness (k := 11) (by decide) phi_11 phi_140 (by decide) prime_9
  · exact from_witness (k := 8) (by decide) phi_8 phi_144 (by decide) prime_6
  · exact from_witness (k := 7) (by decide) phi_7 phi_146 (by decide) prime_9
  · exact from_witness (k := 10) (by decide) phi_10 phi_144 (by decide) prime_6

private theorem rows_155 (n : ℕ) (hl : 155 ≤ n) (hh : n ≤ 186) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 7) (by decide) phi_7 phi_148 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_144 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_154 (by decide) prime_6
  · exact from_witness (k := 4) (by decide) phi_4 phi_154 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_156 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_156 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_156 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_156 (by decide) prime_5
  · exact from_witness (k := 1) (by decide) phi_1 phi_162 (by decide) prime_5
  · exact from_witness (k := 2) (by decide) phi_2 phi_162 (by decide) prime_5
  · exact from_witness (k := 35) (by decide) phi_35 phi_130 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_156 (by decide) prime_6
  · exact from_witness (k := 11) (by decide) phi_11 phi_156 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_156 (by decide) prime_6
  · exact from_witness (k := 15) (by decide) phi_15 phi_154 (by decide) prime_9
  · exact from_witness (k := 16) (by decide) phi_16 phi_154 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_168 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_168 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_168 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_168 (by decide) prime_5
  · exact from_witness (k := 18) (by decide) phi_18 phi_157 (by decide) prime_16
  · exact from_witness (k := 8) (by decide) phi_8 phi_168 (by decide) prime_6
  · exact from_witness (k := 5) (by decide) phi_5 phi_172 (by decide) prime_9
  · exact from_witness (k := 10) (by decide) phi_10 phi_168 (by decide) prime_6
  · exact from_witness (k := 11) (by decide) phi_11 phi_168 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_168 (by decide) prime_6
  · exact from_witness (k := 26) (by decide) phi_26 phi_155 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_172 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_180 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_180 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_180 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_180 (by decide) prime_5

private theorem rows_187 (n : ℕ) (hl : 187 ≤ n) (hh : n ≤ 218) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 6) (by decide) phi_6 phi_181 (by decide) prime_16
  · exact from_witness (k := 8) (by decide) phi_8 phi_180 (by decide) prime_6
  · exact from_witness (k := 3) (by decide) phi_3 phi_186 (by decide) prime_6
  · exact from_witness (k := 4) (by decide) phi_4 phi_186 (by decide) prime_6
  · exact from_witness (k := 9) (by decide) phi_9 phi_182 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_186 (by decide) prime_6
  · exact from_witness (k := 40) (by decide) phi_40 phi_153 (by decide) prime_16
  · exact from_witness (k := 90) (by decide) phi_90 phi_104 (by decide) prime_16
  · exact from_witness (k := 39) (by decide) phi_39 phi_156 (by decide) prime_16
  · exact from_witness (k := 14) (by decide) phi_14 phi_182 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_194 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_195 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_195 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_194 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_198 (by decide) prime_6
  · exact from_witness (k := 4) (by decide) phi_4 phi_198 (by decide) prime_6
  · exact from_witness (k := 28) (by decide) phi_28 phi_175 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_198 (by decide) prime_6
  · exact from_witness (k := 20) (by decide) phi_20 phi_185 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_196 (by decide) prime_9
  · exact from_witness (k := 1) (by decide) phi_1 phi_206 (by decide) prime_9
  · exact from_witness (k := 2) (by decide) phi_2 phi_206 (by decide) prime_9
  · exact from_witness (k := 23) (by decide) phi_23 phi_186 (by decide) prime_16
  · exact from_witness (k := 24) (by decide) phi_24 phi_186 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_208 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_208 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_210 (by decide) prime_5
  · exact from_witness (k := 4) (by decide) phi_4 phi_210 (by decide) prime_5
  · exact from_witness (k := 5) (by decide) phi_5 phi_210 (by decide) prime_6
  · exact from_witness (k := 6) (by decide) phi_6 phi_210 (by decide) prime_5
  · exact from_witness (k := 42) (by decide) phi_42 phi_175 (by decide) prime_16
  · exact from_witness (k := 8) (by decide) phi_8 phi_210 (by decide) prime_6

private theorem rows_219 (n : ℕ) (hl : 219 ≤ n) (hh : n ≤ 250) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 36) (by decide) phi_36 phi_183 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_210 (by decide) prime_6
  · exact from_witness (k := 11) (by decide) phi_11 phi_210 (by decide) prime_9
  · exact from_witness (k := 12) (by decide) phi_12 phi_210 (by decide) prime_6
  · exact from_witness (k := 7) (by decide) phi_7 phi_216 (by decide) prime_9
  · exact from_witness (k := 56) (by decide) phi_56 phi_168 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_216 (by decide) prime_9
  · exact from_witness (k := 32) (by decide) phi_32 phi_194 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_224 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_224 (by decide) prime_9
  · exact from_witness (k := 7) (by decide) phi_7 phi_222 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_224 (by decide) prime_9
  · exact from_witness (k := 9) (by decide) phi_9 phi_222 (by decide) prime_9
  · exact from_witness (k := 22) (by decide) phi_22 phi_210 (by decide) prime_9
  · exact from_witness (k := 18) (by decide) phi_18 phi_215 (by decide) prime_17
  · exact from_witness (k := 18) (by decide) phi_18 phi_216 (by decide) prime_9
  · exact from_witness (k := 7) (by decide) phi_7 phi_228 (by decide) prime_9
  · exact from_witness (k := 14) (by decide) phi_14 phi_222 (by decide) prime_9
  · exact from_witness (k := 9) (by decide) phi_9 phi_228 (by decide) prime_9
  · exact from_witness (k := 13) (by decide) phi_13 phi_225 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_219 (by decide) prime_16
  · exact from_witness (k := 18) (by decide) phi_18 phi_222 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_238 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_238 (by decide) prime_9
  · exact from_witness (k := 9) (by decide) phi_9 phi_234 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_238 (by decide) prime_9
  · exact from_witness (k := 35) (by decide) phi_35 phi_210 (by decide) prime_16
  · exact from_witness (k := 18) (by decide) phi_18 phi_228 (by decide) prime_9
  · exact from_witness (k := 25) (by decide) phi_25 phi_222 (by decide) prime_16
  · exact from_witness (k := 14) (by decide) phi_14 phi_234 (by decide) prime_9
  · exact from_witness (k := 30) (by decide) phi_30 phi_219 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_245 (by decide) prime_16

private theorem rows_251 (n : ℕ) (hl : 251 ≤ n) (hh : n ≤ 282) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 14) (by decide) phi_14 phi_237 (by decide) prime_16
  · exact from_witness (k := 18) (by decide) phi_18 phi_234 (by decide) prime_9
  · exact from_witness (k := 8) (by decide) phi_8 phi_245 (by decide) prime_16
  · exact from_witness (k := 60) (by decide) phi_60 phi_194 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_245 (by decide) prime_16
  · exact from_witness (k := 32) (by decide) phi_32 phi_224 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_245 (by decide) prime_16
  · exact from_witness (k := 34) (by decide) phi_34 phi_224 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_252 (by decide) prime_9
  · exact from_witness (k := 44) (by decide) phi_44 phi_216 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_252 (by decide) prime_9
  · exact from_witness (k := 52) (by decide) phi_52 phi_210 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_260 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_260 (by decide) prime_9
  · exact from_witness (k := 21) (by decide) phi_21 phi_244 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_260 (by decide) prime_9
  · exact from_witness (k := 33) (by decide) phi_33 phi_234 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_258 (by decide) prime_9
  · exact from_witness (k := 8) (by decide) phi_8 phi_261 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_258 (by decide) prime_9
  · exact from_witness (k := 10) (by decide) phi_10 phi_261 (by decide) prime_16
  · exact from_witness (k := 28) (by decide) phi_28 phi_244 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_261 (by decide) prime_16
  · exact from_witness (k := 26) (by decide) phi_26 phi_248 (by decide) prime_16
  · exact from_witness (k := 14) (by decide) phi_14 phi_261 (by decide) prime_17
  · exact from_witness (k := 28) (by decide) phi_28 phi_248 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_270 (by decide) prime_9
  · exact from_witness (k := 40) (by decide) phi_40 phi_238 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_270 (by decide) prime_9
  · exact from_witness (k := 36) (by decide) phi_36 phi_244 (by decide) prime_16
  · exact from_witness (k := 13) (by decide) phi_13 phi_268 (by decide) prime_17
  · exact from_witness (k := 3) (by decide) phi_3 phi_279 (by decide) prime_16

private theorem rows_283 (n : ℕ) (hl : 283 ≤ n) (hh : n ≤ 314) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 3) (by decide) phi_3 phi_280 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_280 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_279 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_280 (by decide) prime_9
  · exact from_witness (k := 8) (by decide) phi_8 phi_279 (by decide) prime_17
  · exact from_witness (k := 18) (by decide) phi_18 phi_270 (by decide) prime_9
  · exact from_witness (k := 16) (by decide) phi_16 phi_273 (by decide) prime_16
  · exact from_witness (k := 22) (by decide) phi_22 phi_268 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_288 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_288 (by decide) prime_9
  · exact from_witness (k := 20) (by decide) phi_20 phi_273 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_288 (by decide) prime_9
  · exact from_witness (k := 25) (by decide) phi_25 phi_270 (by decide) prime_16
  · exact from_witness (k := 38) (by decide) phi_38 phi_258 (by decide) prime_16
  · exact from_witness (k := 17) (by decide) phi_17 phi_280 (by decide) prime_16
  · exact from_witness (k := 60) (by decide) phi_60 phi_238 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_294 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_297 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_297 (by decide) prime_16
  · exact from_witness (k := 8) (by decide) phi_8 phi_294 (by decide) prime_9
  · exact from_witness (k := 6) (by decide) phi_6 phi_297 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_294 (by decide) prime_9
  · exact from_witness (k := 17) (by decide) phi_17 phi_288 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_294 (by decide) prime_9
  · exact from_witness (k := 15) (by decide) phi_15 phi_292 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_292 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_306 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_306 (by decide) prime_9
  · exact from_witness (k := 15) (by decide) phi_15 phi_296 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_306 (by decide) prime_9
  · exact from_witness (k := 19) (by decide) phi_19 phi_294 (by decide) prime_16
  · exact from_witness (k := 28) (by decide) phi_28 phi_286 (by decide) prime_16

private theorem rows_315 (n : ℕ) (hl : 315 ≤ n) (hh : n ≤ 346) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 3) (by decide) phi_3 phi_312 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_312 (by decide) prime_9
  · exact from_witness (k := 65) (by decide) phi_65 phi_252 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_312 (by decide) prime_9
  · exact from_witness (k := 15) (by decide) phi_15 phi_304 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_304 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_314 (by decide) prime_16
  · exact from_witness (k := 30) (by decide) phi_30 phi_292 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_316 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_304 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_316 (by decide) prime_16
  · exact from_witness (k := 30) (by decide) phi_30 phi_296 (by decide) prime_16
  · exact from_witness (k := 33) (by decide) phi_33 phi_294 (by decide) prime_17
  · exact from_witness (k := 14) (by decide) phi_14 phi_314 (by decide) prime_16
  · exact from_witness (k := 17) (by decide) phi_17 phi_312 (by decide) prime_16
  · exact from_witness (k := 14) (by decide) phi_14 phi_316 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_315 (by decide) prime_16
  · exact from_witness (k := 18) (by decide) phi_18 phi_314 (by decide) prime_16
  · exact from_witness (k := 11) (by decide) phi_11 phi_322 (by decide) prime_16
  · exact from_witness (k := 18) (by decide) phi_18 phi_316 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_315 (by decide) prime_16
  · exact from_witness (k := 26) (by decide) phi_26 phi_310 (by decide) prime_16
  · exact from_witness (k := 22) (by decide) phi_22 phi_315 (by decide) prime_17
  · exact from_witness (k := 28) (by decide) phi_28 phi_310 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_336 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_336 (by decide) prime_9
  · exact from_witness (k := 17) (by decide) phi_17 phi_324 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_336 (by decide) prime_9
  · exact from_witness (k := 21) (by decide) phi_21 phi_322 (by decide) prime_17
  · exact from_witness (k := 22) (by decide) phi_22 phi_322 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_338 (by decide) prime_16
  · exact from_witness (k := 34) (by decide) phi_34 phi_312 (by decide) prime_16

private theorem rows_347 (n : ℕ) (hl : 347 ≤ n) (hh : n ≤ 378) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 9) (by decide) phi_9 phi_338 (by decide) prime_16
  · exact from_witness (k := 54) (by decide) phi_54 phi_294 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_344 (by decide) prime_16
  · exact from_witness (k := 42) (by decide) phi_42 phi_308 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_344 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_344 (by decide) prime_16
  · exact from_witness (k := 17) (by decide) phi_17 phi_336 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_344 (by decide) prime_16
  · exact from_witness (k := 19) (by decide) phi_19 phi_336 (by decide) prime_17
  · exact from_witness (k := 12) (by decide) phi_12 phi_344 (by decide) prime_16
  · exact from_witness (k := 69) (by decide) phi_69 phi_288 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_344 (by decide) prime_17
  · exact from_witness (k := 17) (by decide) phi_17 phi_342 (by decide) prime_17
  · exact from_witness (k := 48) (by decide) phi_48 phi_312 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_357 (by decide) prime_17
  · exact from_witness (k := 18) (by decide) phi_18 phi_344 (by decide) prime_17
  · exact from_witness (k := 3) (by decide) phi_3 phi_360 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_360 (by decide) prime_9
  · exact from_witness (k := 3) (by decide) phi_3 phi_362 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_360 (by decide) prime_9
  · exact from_witness (k := 5) (by decide) phi_5 phi_362 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_362 (by decide) prime_16
  · exact from_witness (k := 34) (by decide) phi_34 phi_335 (by decide) prime_30
  · exact from_witness (k := 34) (by decide) phi_34 phi_336 (by decide) prime_16
  · exact from_witness (k := 21) (by decide) phi_21 phi_350 (by decide) prime_16
  · exact from_witness (k := 60) (by decide) phi_60 phi_312 (by decide) prime_16
  · exact from_witness (k := 49) (by decide) phi_49 phi_324 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_362 (by decide) prime_17
  · exact from_witness (k := 11) (by decide) phi_11 phi_364 (by decide) prime_17
  · exact from_witness (k := 26) (by decide) phi_26 phi_350 (by decide) prime_16
  · exact from_witness (k := 17) (by decide) phi_17 phi_360 (by decide) prime_16
  · exact from_witness (k := 28) (by decide) phi_28 phi_350 (by decide) prime_16

private theorem rows_379 (n : ℕ) (hl : 379 ≤ n) (hh : n ≤ 410) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 13) (by decide) phi_13 phi_366 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_364 (by decide) prime_16
  · exact from_witness (k := 11) (by decide) phi_11 phi_370 (by decide) prime_17
  · exact from_witness (k := 40) (by decide) phi_40 phi_342 (by decide) prime_17
  · exact from_witness (k := 48) (by decide) phi_48 phi_335 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_364 (by decide) prime_16
  · exact from_witness (k := 13) (by decide) phi_13 phi_372 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_370 (by decide) prime_16
  · exact from_witness (k := 21) (by decide) phi_21 phi_366 (by decide) prime_16
  · exact from_witness (k := 24) (by decide) phi_24 phi_364 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_386 (by decide) prime_17
  · exact from_witness (k := 20) (by decide) phi_20 phi_370 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_388 (by decide) prime_17
  · exact from_witness (k := 26) (by decide) phi_26 phi_366 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_390 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_390 (by decide) prime_9
  · exact from_witness (k := 15) (by decide) phi_15 phi_380 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_390 (by decide) prime_9
  · exact from_witness (k := 5) (by decide) phi_5 phi_392 (by decide) prime_16
  · exact from_witness (k := 26) (by decide) phi_26 phi_372 (by decide) prime_16
  · exact from_witness (k := 1) (by decide) phi_1 phi_398 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_392 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_392 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_392 (by decide) prime_16
  · exact from_witness (k := 52) (by decide) phi_52 phi_351 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_392 (by decide) prime_16
  · exact from_witness (k := 55) (by decide) phi_55 phi_350 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_392 (by decide) prime_17
  · exact from_witness (k := 17) (by decide) phi_17 phi_390 (by decide) prime_16
  · exact from_witness (k := 36) (by decide) phi_36 phi_372 (by decide) prime_16
  · exact from_witness (k := 13) (by decide) phi_13 phi_396 (by decide) prime_16
  · exact from_witness (k := 30) (by decide) phi_30 phi_380 (by decide) prime_16

private theorem rows_411 (n : ℕ) (hl : 411 ≤ n) (hh : n ≤ 442) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 5) (by decide) phi_5 phi_406 (by decide) prime_16
  · exact from_witness (k := 34) (by decide) phi_34 phi_378 (by decide) prime_17
  · exact from_witness (k := 11) (by decide) phi_11 phi_402 (by decide) prime_16
  · exact from_witness (k := 8) (by decide) phi_8 phi_406 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_406 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_406 (by decide) prime_16
  · exact from_witness (k := 21) (by decide) phi_21 phi_396 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_406 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_416 (by decide) prime_17
  · exact from_witness (k := 60) (by decide) phi_60 phi_360 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_418 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_418 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_420 (by decide) prime_9
  · exact from_witness (k := 4) (by decide) phi_4 phi_420 (by decide) prime_9
  · exact from_witness (k := 11) (by decide) phi_11 phi_414 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_420 (by decide) prime_9
  · exact from_witness (k := 13) (by decide) phi_13 phi_414 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_418 (by decide) prime_17
  · exact from_witness (k := 44) (by decide) phi_44 phi_385 (by decide) prime_30
  · exact from_witness (k := 40) (by decide) phi_40 phi_390 (by decide) prime_16
  · exact from_witness (k := 276) (by decide) phi_276 phi_155 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_396 (by decide) prime_16
  · exact from_witness (k := 63) (by decide) phi_63 phi_370 (by decide) prime_30
  · exact from_witness (k := 35) (by decide) phi_35 phi_399 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_430 (by decide) prime_16
  · exact from_witness (k := 22) (by decide) phi_22 phi_414 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_434 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_434 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_434 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_434 (by decide) prime_16
  · exact from_witness (k := 54) (by decide) phi_54 phi_387 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_430 (by decide) prime_16

private theorem rows_443 (n : ℕ) (hl : 443 ≤ n) (hh : n ≤ 474) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 11) (by decide) phi_11 phi_432 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_434 (by decide) prime_17
  · exact from_witness (k := 3) (by decide) phi_3 phi_442 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_442 (by decide) prime_17
  · exact from_witness (k := 15) (by decide) phi_15 phi_432 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_432 (by decide) prime_16
  · exact from_witness (k := 11) (by decide) phi_11 phi_438 (by decide) prime_17
  · exact from_witness (k := 60) (by decide) phi_60 phi_390 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_448 (by decide) prime_17
  · exact from_witness (k := 20) (by decide) phi_20 phi_432 (by decide) prime_16
  · exact from_witness (k := 15) (by decide) phi_15 phi_438 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_438 (by decide) prime_16
  · exact from_witness (k := 11) (by decide) phi_11 phi_444 (by decide) prime_17
  · exact from_witness (k := 24) (by decide) phi_24 phi_432 (by decide) prime_16
  · exact from_witness (k := 51) (by decide) phi_51 phi_406 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_438 (by decide) prime_16
  · exact from_witness (k := 15) (by decide) phi_15 phi_444 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_444 (by decide) prime_16
  · exact from_witness (k := 56) (by decide) phi_56 phi_405 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_438 (by decide) prime_16
  · exact from_witness (k := 13) (by decide) phi_13 phi_450 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_444 (by decide) prime_16
  · exact from_witness (k := 31) (by decide) phi_31 phi_434 (by decide) prime_30
  · exact from_witness (k := 22) (by decide) phi_22 phi_444 (by decide) prime_17
  · exact from_witness (k := 11) (by decide) phi_11 phi_456 (by decide) prime_17
  · exact from_witness (k := 24) (by decide) phi_24 phi_444 (by decide) prime_16
  · exact from_witness (k := 37) (by decide) phi_37 phi_432 (by decide) prime_30
  · exact from_witness (k := 64) (by decide) phi_64 phi_406 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_456 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_456 (by decide) prime_16
  · exact from_witness (k := 44) (by decide) phi_44 phi_429 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_444 (by decide) prime_16

private theorem rows_475 (n : ℕ) (hl : 475 ≤ n) (hh : n ≤ 506) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 13) (by decide) phi_13 phi_462 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_456 (by decide) prime_16
  · exact from_witness (k := 29) (by decide) phi_29 phi_448 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_450 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_476 (by decide) prime_17
  · exact from_witness (k := 24) (by decide) phi_24 phi_456 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_474 (by decide) prime_16
  · exact from_witness (k := 6) (by decide) phi_6 phi_476 (by decide) prime_17
  · exact from_witness (k := 9) (by decide) phi_9 phi_474 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_468 (by decide) prime_16
  · exact from_witness (k := 26) (by decide) phi_26 phi_459 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_456 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_471 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_474 (by decide) prime_16
  · exact from_witness (k := 15) (by decide) phi_15 phi_474 (by decide) prime_17
  · exact from_witness (k := 28) (by decide) phi_28 phi_462 (by decide) prime_16
  · exact from_witness (k := 20) (by decide) phi_20 phi_471 (by decide) prime_30
  · exact from_witness (k := 18) (by decide) phi_18 phi_474 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_477 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_474 (by decide) prime_17
  · exact from_witness (k := 5) (by decide) phi_5 phi_490 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_489 (by decide) prime_30
  · exact from_witness (k := 7) (by decide) phi_7 phi_490 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_490 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_490 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_490 (by decide) prime_16
  · exact from_witness (k := 24) (by decide) phi_24 phi_477 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_490 (by decide) prime_16
  · exact from_witness (k := 14) (by decide) phi_14 phi_489 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_462 (by decide) prime_16
  · exact from_witness (k := 29) (by decide) phi_29 phi_476 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_448 (by decide) prime_30

private theorem rows_507 (n : ℕ) (hl : 507 ≤ n) (hh : n ≤ 538) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 18) (by decide) phi_18 phi_489 (by decide) prime_30
  · exact from_witness (k := 18) (by decide) phi_18 phi_490 (by decide) prime_17
  · exact from_witness (k := 44) (by decide) phi_44 phi_465 (by decide) prime_30
  · exact from_witness (k := 80) (by decide) phi_80 phi_430 (by decide) prime_30
  · exact from_witness (k := 104) (by decide) phi_104 phi_407 (by decide) prime_54
  · exact from_witness (k := 74) (by decide) phi_74 phi_438 (by decide) prime_30
  · exact from_witness (k := 25) (by decide) phi_25 phi_488 (by decide) prime_30
  · exact from_witness (k := 76) (by decide) phi_76 phi_438 (by decide) prime_30
  · exact from_witness (k := 11) (by decide) phi_11 phi_504 (by decide) prime_17
  · exact from_witness (k := 150) (by decide) phi_150 phi_366 (by decide) prime_30
  · exact from_witness (k := 34) (by decide) phi_34 phi_483 (by decide) prime_30
  · exact from_witness (k := 74) (by decide) phi_74 phi_444 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_504 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_504 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_516 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_513 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_520 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_516 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_516 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_516 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_522 (by decide) prime_16
  · exact from_witness (k := 12) (by decide) phi_12 phi_516 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_522 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_522 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_522 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_522 (by decide) prime_16
  · exact from_witness (k := 39) (by decide) phi_39 phi_494 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_522 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_531 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_522 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_531 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_488 (by decide) prime_30

private theorem rows_539 (n : ℕ) (hl : 539 ≤ n) (hh : n ≤ 570) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 44) (by decide) phi_44 phi_495 (by decide) prime_30
  · exact from_witness (k := 18) (by decide) phi_18 phi_522 (by decide) prime_17
  · exact from_witness (k := 37) (by decide) phi_37 phi_504 (by decide) prime_30
  · exact from_witness (k := 74) (by decide) phi_74 phi_468 (by decide) prime_30
  · exact from_witness (k := 60) (by decide) phi_60 phi_483 (by decide) prime_30
  · exact from_witness (k := 76) (by decide) phi_76 phi_468 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_495 (by decide) prime_30
  · exact from_witness (k := 38) (by decide) phi_38 phi_508 (by decide) prime_30
  · exact from_witness (k := 111) (by decide) phi_111 phi_436 (by decide) prime_54
  · exact from_witness (k := 66) (by decide) phi_66 phi_482 (by decide) prime_30
  · exact from_witness (k := 29) (by decide) phi_29 phi_520 (by decide) prime_30
  · exact from_witness (k := 25) (by decide) phi_25 phi_525 (by decide) prime_30
  · exact from_witness (k := 11) (by decide) phi_11 phi_540 (by decide) prime_17
  · exact from_witness (k := 108) (by decide) phi_108 phi_444 (by decide) prime_30
  · exact from_witness (k := 17) (by decide) phi_17 phi_536 (by decide) prime_30
  · exact from_witness (k := 64) (by decide) phi_64 phi_490 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_540 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_540 (by decide) prime_16
  · exact from_witness (k := 11) (by decide) phi_11 phi_546 (by decide) prime_17
  · exact from_witness (k := 33) (by decide) phi_33 phi_525 (by decide) prime_30
  · exact from_witness (k := 102) (by decide) phi_102 phi_457 (by decide) prime_54
  · exact from_witness (k := 20) (by decide) phi_20 phi_540 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_558 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_558 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_560 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_558 (by decide) prime_16
  · exact from_witness (k := 115) (by decide) phi_115 phi_450 (by decide) prime_54
  · exact from_witness (k := 20) (by decide) phi_20 phi_546 (by decide) prime_16
  · exact from_witness (k := 35) (by decide) phi_35 phi_532 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_558 (by decide) prime_17
  · exact from_witness (k := 44) (by decide) phi_44 phi_525 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_546 (by decide) prime_16

private theorem rows_571 (n : ℕ) (hl : 571 ≤ n) (hh : n ≤ 602) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 39) (by decide) phi_39 phi_532 (by decide) prime_30
  · exact from_witness (k := 78) (by decide) phi_78 phi_494 (by decide) prime_30
  · exact from_witness (k := 51) (by decide) phi_51 phi_522 (by decide) prime_30
  · exact from_witness (k := 7) (by decide) phi_7 phi_567 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_525 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_546 (by decide) prime_16
  · exact from_witness (k := 37) (by decide) phi_37 phi_540 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_520 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_576 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_576 (by decide) prime_17
  · exact from_witness (k := 11) (by decide) phi_11 phi_570 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_576 (by decide) prime_17
  · exact from_witness (k := 28) (by decide) phi_28 phi_555 (by decide) prime_30
  · exact from_witness (k := 48) (by decide) phi_48 phi_536 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_570 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_570 (by decide) prime_16
  · exact from_witness (k := 76) (by decide) phi_76 phi_511 (by decide) prime_54
  · exact from_witness (k := 6) (by decide) phi_6 phi_582 (by decide) prime_17
  · exact from_witness (k := 29) (by decide) phi_29 phi_560 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_570 (by decide) prime_16
  · exact from_witness (k := 36) (by decide) phi_36 phi_555 (by decide) prime_30
  · exact from_witness (k := 22) (by decide) phi_22 phi_570 (by decide) prime_17
  · exact from_witness (k := 5) (by decide) phi_5 phi_588 (by decide) prime_16
  · exact from_witness (k := 24) (by decide) phi_24 phi_570 (by decide) prime_16
  · exact from_witness (k := 7) (by decide) phi_7 phi_588 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_588 (by decide) prime_16
  · exact from_witness (k := 3) (by decide) phi_3 phi_594 (by decide) prime_16
  · exact from_witness (k := 4) (by decide) phi_4 phi_594 (by decide) prime_16
  · exact from_witness (k := 5) (by decide) phi_5 phi_594 (by decide) prime_17
  · exact from_witness (k := 6) (by decide) phi_6 phi_594 (by decide) prime_16
  · exact from_witness (k := 97) (by decide) phi_97 phi_504 (by decide) prime_60
  · exact from_witness (k := 8) (by decide) phi_8 phi_594 (by decide) prime_17

private theorem rows_603 (n : ℕ) (hl : 603 ≤ n) (hh : n ≤ 634) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 57) (by decide) phi_57 phi_546 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_594 (by decide) prime_17
  · exact from_witness (k := 13) (by decide) phi_13 phi_592 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_594 (by decide) prime_17
  · exact from_witness (k := 33) (by decide) phi_33 phi_574 (by decide) prime_30
  · exact from_witness (k := 90) (by decide) phi_90 phi_518 (by decide) prime_30
  · exact from_witness (k := 63) (by decide) phi_63 phi_546 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_584 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_585 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_584 (by decide) prime_30
  · exact from_witness (k := 21) (by decide) phi_21 phi_592 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_609 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_612 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_612 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_609 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_612 (by decide) prime_17
  · exact from_witness (k := 10) (by decide) phi_10 phi_609 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_592 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_609 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_572 (by decide) prime_30
  · exact from_witness (k := 72) (by decide) phi_72 phi_551 (by decide) prime_54
  · exact from_witness (k := 50) (by decide) phi_50 phi_574 (by decide) prime_30
  · exact from_witness (k := 31) (by decide) phi_31 phi_594 (by decide) prime_30
  · exact from_witness (k := 22) (by decide) phi_22 phi_604 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_624 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_624 (by decide) prime_17
  · exact from_witness (k := 21) (by decide) phi_21 phi_608 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_624 (by decide) prime_17
  · exact from_witness (k := 18) (by decide) phi_18 phi_613 (by decide) prime_54
  · exact from_witness (k := 34) (by decide) phi_34 phi_598 (by decide) prime_30
  · exact from_witness (k := 63) (by decide) phi_63 phi_570 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_608 (by decide) prime_30

private theorem rows_635 (n : ℕ) (hl : 635 ≤ n) (hh : n ≤ 666) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 25) (by decide) phi_25 phi_610 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_608 (by decide) prime_30
  · exact from_witness (k := 78) (by decide) phi_78 phi_559 (by decide) prime_54
  · exact from_witness (k := 40) (by decide) phi_40 phi_598 (by decide) prime_30
  · exact from_witness (k := 51) (by decide) phi_51 phi_588 (by decide) prime_30
  · exact from_witness (k := 38) (by decide) phi_38 phi_602 (by decide) prime_30
  · exact from_witness (k := 11) (by decide) phi_11 phi_630 (by decide) prime_17
  · exact from_witness (k := 16) (by decide) phi_16 phi_626 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_628 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_628 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_630 (by decide) prime_16
  · exact from_witness (k := 16) (by decide) phi_16 phi_630 (by decide) prime_16
  · exact from_witness (k := 15) (by decide) phi_15 phi_632 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_632 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_616 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_630 (by decide) prime_16
  · exact from_witness (k := 40) (by decide) phi_40 phi_611 (by decide) prime_54
  · exact from_witness (k := 22) (by decide) phi_22 phi_630 (by decide) prime_17
  · exact from_witness (k := 8) (by decide) phi_8 phi_645 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_630 (by decide) prime_16
  · exact from_witness (k := 10) (by decide) phi_10 phi_645 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_632 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_645 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_628 (by decide) prime_30
  · exact from_witness (k := 7) (by decide) phi_7 phi_652 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_630 (by decide) prime_16
  · exact from_witness (k := 9) (by decide) phi_9 phi_652 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_632 (by decide) prime_30
  · exact from_witness (k := 59) (by decide) phi_59 phi_604 (by decide) prime_54
  · exact from_witness (k := 44) (by decide) phi_44 phi_620 (by decide) prime_30
  · exact from_witness (k := 36) (by decide) phi_36 phi_629 (by decide) prime_54
  · exact from_witness (k := 14) (by decide) phi_14 phi_652 (by decide) prime_30

private theorem rows_667 (n : ℕ) (hl : 667 ≤ n) (hh : n ≤ 698) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 21) (by decide) phi_21 phi_646 (by decide) prime_30
  · exact from_witness (k := 80) (by decide) phi_80 phi_588 (by decide) prime_30
  · exact from_witness (k := 61) (by decide) phi_61 phi_608 (by decide) prime_54
  · exact from_witness (k := 18) (by decide) phi_18 phi_652 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_629 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_646 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_623 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_646 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_672 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_672 (by decide) prime_17
  · exact from_witness (k := 93) (by decide) phi_93 phi_584 (by decide) prime_54
  · exact from_witness (k := 6) (by decide) phi_6 phi_672 (by decide) prime_17
  · exact from_witness (k := 5) (by decide) phi_5 phi_674 (by decide) prime_30
  · exact from_witness (k := 45) (by decide) phi_45 phi_635 (by decide) prime_54
  · exact from_witness (k := 165) (by decide) phi_165 phi_516 (by decide) prime_54
  · exact from_witness (k := 8) (by decide) phi_8 phi_674 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_650 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_674 (by decide) prime_30
  · exact from_witness (k := 77) (by decide) phi_77 phi_608 (by decide) prime_54
  · exact from_witness (k := 12) (by decide) phi_12 phi_674 (by decide) prime_30
  · exact from_witness (k := 17) (by decide) phi_17 phi_670 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_646 (by decide) prime_30
  · exact from_witness (k := 35) (by decide) phi_35 phi_654 (by decide) prime_30
  · exact from_witness (k := 102) (by decide) phi_102 phi_588 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_676 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_676 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_688 (by decide) prime_30
  · exact from_witness (k := 44) (by decide) phi_44 phi_650 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_671 (by decide) prime_54
  · exact from_witness (k := 8) (by decide) phi_8 phi_688 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_689 (by decide) prime_54
  · exact from_witness (k := 10) (by decide) phi_10 phi_688 (by decide) prime_30

private theorem rows_699 (n : ℕ) (hl : 699 ≤ n) (hh : n ≤ 730) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 45) (by decide) phi_45 phi_654 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_688 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_698 (by decide) prime_30
  · exact from_witness (k := 4) (by decide) phi_4 phi_698 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_673 (by decide) prime_60
  · exact from_witness (k := 6) (by decide) phi_6 phi_698 (by decide) prime_30
  · exact from_witness (k := 39) (by decide) phi_39 phi_666 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_676 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_679 (by decide) prime_54
  · exact from_witness (k := 120) (by decide) phi_120 phi_588 (by decide) prime_30
  · exact from_witness (k := 72) (by decide) phi_72 phi_637 (by decide) prime_54
  · exact from_witness (k := 40) (by decide) phi_40 phi_670 (by decide) prime_30
  · exact from_witness (k := 45) (by decide) phi_45 phi_666 (by decide) prime_30
  · exact from_witness (k := 17) (by decide) phi_17 phi_695 (by decide) prime_54
  · exact from_witness (k := 78) (by decide) phi_78 phi_635 (by decide) prime_54
  · exact from_witness (k := 57) (by decide) phi_57 phi_657 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_679 (by decide) prime_54
  · exact from_witness (k := 66) (by decide) phi_66 phi_650 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_714 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_714 (by decide) prime_17
  · exact from_witness (k := 35) (by decide) phi_35 phi_684 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_714 (by decide) prime_17
  · exact from_witness (k := 42) (by decide) phi_42 phi_679 (by decide) prime_54
  · exact from_witness (k := 56) (by decide) phi_56 phi_666 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_720 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_720 (by decide) prime_17
  · exact from_witness (k := 25) (by decide) phi_25 phi_700 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_720 (by decide) prime_17
  · exact from_witness (k := 20) (by decide) phi_20 phi_707 (by decide) prime_54
  · exact from_witness (k := 7) (by decide) phi_7 phi_721 (by decide) prime_54
  · exact from_witness (k := 45) (by decide) phi_45 phi_684 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_672 (by decide) prime_30

private theorem rows_731 (n : ℕ) (hl : 731 ≤ n) (hh : n ≤ 762) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 24) (by decide) phi_24 phi_707 (by decide) prime_54
  · exact from_witness (k := 78) (by decide) phi_78 phi_654 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_700 (by decide) prime_30
  · exact from_witness (k := 136) (by decide) phi_136 phi_598 (by decide) prime_54
  · exact from_witness (k := 14) (by decide) phi_14 phi_721 (by decide) prime_54
  · exact from_witness (k := 52) (by decide) phi_52 phi_684 (by decide) prime_30
  · exact from_witness (k := 35) (by decide) phi_35 phi_702 (by decide) prime_30
  · exact from_witness (k := 72) (by decide) phi_72 phi_666 (by decide) prime_30
  · exact from_witness (k := 18) (by decide) phi_18 phi_721 (by decide) prime_54
  · exact from_witness (k := 5) (by decide) phi_5 phi_735 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_728 (by decide) prime_30
  · exact from_witness (k := 31) (by decide) phi_31 phi_711 (by decide) prime_54
  · exact from_witness (k := 8) (by decide) phi_8 phi_735 (by decide) prime_30
  · exact from_witness (k := 44) (by decide) phi_44 phi_700 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_735 (by decide) prime_30
  · exact from_witness (k := 154) (by decide) phi_154 phi_592 (by decide) prime_54
  · exact from_witness (k := 12) (by decide) phi_12 phi_735 (by decide) prime_30
  · exact from_witness (k := 116) (by decide) phi_116 phi_632 (by decide) prime_54
  · exact from_witness (k := 21) (by decide) phi_21 phi_728 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_700 (by decide) prime_30
  · exact from_witness (k := 21) (by decide) phi_21 phi_730 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_749 (by decide) prime_54
  · exact from_witness (k := 13) (by decide) phi_13 phi_740 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_728 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_749 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_730 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_742 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_742 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_754 (by decide) prime_30
  · exact from_witness (k := 228) (by decide) phi_228 phi_532 (by decide) prime_54
  · exact from_witness (k := 21) (by decide) phi_21 phi_740 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_754 (by decide) prime_30

private theorem rows_763 (n : ℕ) (hl : 763 ≤ n) (hh : n ≤ 794) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 25) (by decide) phi_25 phi_738 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_754 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_732 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_754 (by decide) prime_30
  · exact from_witness (k := 80) (by decide) phi_80 phi_687 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_740 (by decide) prime_30
  · exact from_witness (k := 25) (by decide) phi_25 phi_744 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_728 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_738 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_742 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_760 (by decide) prime_30
  · exact from_witness (k := 72) (by decide) phi_72 phi_702 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_755 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_740 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_744 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_720 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_755 (by decide) prime_54
  · exact from_witness (k := 78) (by decide) phi_78 phi_702 (by decide) prime_30
  · exact from_witness (k := 19) (by decide) phi_19 phi_762 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_740 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_780 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_780 (by decide) prime_17
  · exact from_witness (k := 30) (by decide) phi_30 phi_755 (by decide) prime_54
  · exact from_witness (k := 6) (by decide) phi_6 phi_780 (by decide) prime_17
  · exact from_witness (k := 112) (by decide) phi_112 phi_675 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_760 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_784 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_785 (by decide) prime_54
  · exact from_witness (k := 35) (by decide) phi_35 phi_756 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_784 (by decide) prime_30
  · exact from_witness (k := 19) (by decide) phi_19 phi_774 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_784 (by decide) prime_30

private theorem rows_795 (n : ℕ) (hl : 795 ≤ n) (hh : n ≤ 826) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 25) (by decide) phi_25 phi_770 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_784 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_785 (by decide) prime_54
  · exact from_witness (k := 66) (by decide) phi_66 phi_732 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_775 (by decide) prime_54
  · exact from_witness (k := 38) (by decide) phi_38 phi_762 (by decide) prime_30
  · exact from_witness (k := 27) (by decide) phi_27 phi_774 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_760 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_770 (by decide) prime_30
  · exact from_witness (k := 66) (by decide) phi_66 phi_738 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_790 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_790 (by decide) prime_30
  · exact from_witness (k := 53) (by decide) phi_53 phi_754 (by decide) prime_54
  · exact from_witness (k := 52) (by decide) phi_52 phi_756 (by decide) prime_30
  · exact from_witness (k := 29) (by decide) phi_29 phi_780 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_790 (by decide) prime_30
  · exact from_witness (k := 64) (by decide) phi_64 phi_747 (by decide) prime_57
  · exact from_witness (k := 38) (by decide) phi_38 phi_774 (by decide) prime_30
  · exact from_witness (k := 111) (by decide) phi_111 phi_702 (by decide) prime_54
  · exact from_witness (k := 24) (by decide) phi_24 phi_790 (by decide) prime_30
  · exact from_witness (k := 74) (by decide) phi_74 phi_741 (by decide) prime_54
  · exact from_witness (k := 54) (by decide) phi_54 phi_762 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_812 (by decide) prime_30
  · exact from_witness (k := 35) (by decide) phi_35 phi_783 (by decide) prime_54
  · exact from_witness (k := 117) (by decide) phi_117 phi_702 (by decide) prime_54
  · exact from_witness (k := 8) (by decide) phi_8 phi_812 (by decide) prime_30
  · exact from_witness (k := 17) (by decide) phi_17 phi_804 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_812 (by decide) prime_30
  · exact from_witness (k := 93) (by decide) phi_93 phi_730 (by decide) prime_54
  · exact from_witness (k := 12) (by decide) phi_12 phi_812 (by decide) prime_30
  · exact from_witness (k := 33) (by decide) phi_33 phi_792 (by decide) prime_30
  · exact from_witness (k := 70) (by decide) phi_70 phi_756 (by decide) prime_30

private theorem rows_827 (n : ℕ) (hl : 827 ≤ n) (hh : n ≤ 858) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 99) (by decide) phi_99 phi_728 (by decide) prime_54
  · exact from_witness (k := 54) (by decide) phi_54 phi_774 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_826 (by decide) prime_30
  · exact from_witness (k := 4) (by decide) phi_4 phi_826 (by decide) prime_30
  · exact from_witness (k := 156) (by decide) phi_156 phi_675 (by decide) prime_54
  · exact from_witness (k := 6) (by decide) phi_6 phi_826 (by decide) prime_30
  · exact from_witness (k := 35) (by decide) phi_35 phi_798 (by decide) prime_30
  · exact from_witness (k := 78) (by decide) phi_78 phi_756 (by decide) prime_30
  · exact from_witness (k := 52) (by decide) phi_52 phi_783 (by decide) prime_54
  · exact from_witness (k := 32) (by decide) phi_32 phi_804 (by decide) prime_30
  · exact from_witness (k := 39) (by decide) phi_39 phi_798 (by decide) prime_30
  · exact from_witness (k := 34) (by decide) phi_34 phi_804 (by decide) prime_30
  · exact from_witness (k := 43) (by decide) phi_43 phi_796 (by decide) prime_54
  · exact from_witness (k := 84) (by decide) phi_84 phi_756 (by decide) prime_30
  · exact from_witness (k := 67) (by decide) phi_67 phi_774 (by decide) prime_54
  · exact from_witness (k := 50) (by decide) phi_50 phi_792 (by decide) prime_30
  · exact from_witness (k := 3) (by decide) phi_3 phi_840 (by decide) prime_17
  · exact from_witness (k := 4) (by decide) phi_4 phi_840 (by decide) prime_17
  · exact from_witness (k := 17) (by decide) phi_17 phi_828 (by decide) prime_30
  · exact from_witness (k := 6) (by decide) phi_6 phi_840 (by decide) prime_17
  · exact from_witness (k := 91) (by decide) phi_91 phi_756 (by decide) prime_54
  · exact from_witness (k := 17) (by decide) phi_17 phi_831 (by decide) prime_54
  · exact from_witness (k := 39) (by decide) phi_39 phi_810 (by decide) prime_30
  · exact from_witness (k := 52) (by decide) phi_52 phi_798 (by decide) prime_30
  · exact from_witness (k := 38) (by decide) phi_38 phi_813 (by decide) prime_54
  · exact from_witness (k := 48) (by decide) phi_48 phi_804 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_845 (by decide) prime_54
  · exact from_witness (k := 56) (by decide) phi_56 phi_798 (by decide) prime_30
  · exact from_witness (k := 45) (by decide) phi_45 phi_810 (by decide) prime_30
  · exact from_witness (k := 19) (by decide) phi_19 phi_837 (by decide) prime_54
  · exact from_witness (k := 12) (by decide) phi_12 phi_845 (by decide) prime_54
  · exact from_witness (k := 66) (by decide) phi_66 phi_792 (by decide) prime_30

private theorem rows_859 (n : ℕ) (hl : 859 ≤ n) (hh : n ≤ 890) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 41) (by decide) phi_41 phi_818 (by decide) prime_54
  · exact from_witness (k := 32) (by decide) phi_32 phi_828 (by decide) prime_30
  · exact from_witness (k := 78) (by decide) phi_78 phi_783 (by decide) prime_54
  · exact from_witness (k := 34) (by decide) phi_34 phi_828 (by decide) prime_30
  · exact from_witness (k := 32) (by decide) phi_32 phi_831 (by decide) prime_54
  · exact from_witness (k := 60) (by decide) phi_60 phi_804 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_860 (by decide) prime_30
  · exact from_witness (k := 56) (by decide) phi_56 phi_810 (by decide) prime_30
  · exact from_witness (k := 54) (by decide) phi_54 phi_813 (by decide) prime_54
  · exact from_witness (k := 8) (by decide) phi_8 phi_860 (by decide) prime_30
  · exact from_witness (k := 29) (by decide) phi_29 phi_840 (by decide) prime_30
  · exact from_witness (k := 10) (by decide) phi_10 phi_860 (by decide) prime_30
  · exact from_witness (k := 40) (by decide) phi_40 phi_831 (by decide) prime_54
  · exact from_witness (k := 12) (by decide) phi_12 phi_860 (by decide) prime_30
  · exact from_witness (k := 55) (by decide) phi_55 phi_818 (by decide) prime_54
  · exact from_witness (k := 190) (by decide) phi_190 phi_684 (by decide) prime_54
  · exact from_witness (k := 38) (by decide) phi_38 phi_837 (by decide) prime_54
  · exact from_witness (k := 48) (by decide) phi_48 phi_828 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_864 (by decide) prime_30
  · exact from_witness (k := 148) (by decide) phi_148 phi_730 (by decide) prime_60
  · exact from_witness (k := 48) (by decide) phi_48 phi_831 (by decide) prime_54
  · exact from_witness (k := 70) (by decide) phi_70 phi_810 (by decide) prime_30
  · exact from_witness (k := 80) (by decide) phi_80 phi_801 (by decide) prime_60
  · exact from_witness (k := 72) (by decide) phi_72 phi_810 (by decide) prime_30
  · exact from_witness (k := 25) (by decide) phi_25 phi_858 (by decide) prime_30
  · exact from_witness (k := 124) (by decide) phi_124 phi_760 (by decide) prime_54
  · exact from_witness (k := 21) (by decide) phi_21 phi_864 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_873 (by decide) prime_54
  · exact from_witness (k := 81) (by decide) phi_81 phi_806 (by decide) prime_57
  · exact from_witness (k := 60) (by decide) phi_60 phi_828 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_876 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_864 (by decide) prime_30

private theorem rows_891 (n : ℕ) (hl : 891 ≤ n) (hh : n ≤ 922) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 33) (by decide) phi_33 phi_858 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_864 (by decide) prime_30
  · exact from_witness (k := 74) (by decide) phi_74 phi_819 (by decide) prime_54
  · exact from_witness (k := 84) (by decide) phi_84 phi_810 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_875 (by decide) prime_54
  · exact from_witness (k := 134) (by decide) phi_134 phi_762 (by decide) prime_54
  · exact from_witness (k := 21) (by decide) phi_21 phi_876 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_840 (by decide) prime_30
  · exact from_witness (k := 24) (by decide) phi_24 phi_875 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_864 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_888 (by decide) prime_30
  · exact from_witness (k := 26) (by decide) phi_26 phi_876 (by decide) prime_30
  · exact from_witness (k := 37) (by decide) phi_37 phi_866 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_876 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_875 (by decide) prime_54
  · exact from_witness (k := 42) (by decide) phi_42 phi_864 (by decide) prime_30
  · exact from_witness (k := 70) (by decide) phi_70 phi_837 (by decide) prime_57
  · exact from_witness (k := 50) (by decide) phi_50 phi_858 (by decide) prime_30
  · exact from_witness (k := 21) (by decide) phi_21 phi_888 (by decide) prime_30
  · exact from_witness (k := 19) (by decide) phi_19 phi_891 (by decide) prime_54
  · exact from_witness (k := 105) (by decide) phi_105 phi_806 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_876 (by decide) prime_30
  · exact from_witness (k := 53) (by decide) phi_53 phi_860 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_888 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_873 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_888 (by decide) prime_30
  · exact from_witness (k := 11) (by decide) phi_11 phi_906 (by decide) prime_30
  · exact from_witness (k := 42) (by decide) phi_42 phi_876 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_861 (by decide) prime_54
  · exact from_witness (k := 38) (by decide) phi_38 phi_882 (by decide) prime_30
  · exact from_witness (k := 111) (by decide) phi_111 phi_810 (by decide) prime_54
  · exact from_witness (k := 25) (by decide) phi_25 phi_897 (by decide) prime_54

private theorem rows_923 (n : ℕ) (hl : 923 ≤ n) (hh : n ≤ 954) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 13) (by decide) phi_13 phi_910 (by decide) prime_30
  · exact from_witness (k := 36) (by decide) phi_36 phi_888 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_912 (by decide) prime_30
  · exact from_witness (k := 112) (by decide) phi_112 phi_814 (by decide) prime_54
  · exact from_witness (k := 108) (by decide) phi_108 phi_819 (by decide) prime_54
  · exact from_witness (k := 22) (by decide) phi_22 phi_906 (by decide) prime_30
  · exact from_witness (k := 20) (by decide) phi_20 phi_909 (by decide) prime_54
  · exact from_witness (k := 42) (by decide) phi_42 phi_888 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_918 (by decide) prime_30
  · exact from_witness (k := 128) (by decide) phi_128 phi_804 (by decide) prime_54
  · exact from_witness (k := 21) (by decide) phi_21 phi_912 (by decide) prime_30
  · exact from_witness (k := 7) (by decide) phi_7 phi_927 (by decide) prime_54
  · exact from_witness (k := 14) (by decide) phi_14 phi_921 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_910 (by decide) prime_30
  · exact from_witness (k := 61) (by decide) phi_61 phi_876 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_912 (by decide) prime_30
  · exact from_witness (k := 21) (by decide) phi_21 phi_918 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_912 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_927 (by decide) prime_54
  · exact from_witness (k := 39) (by decide) phi_39 phi_903 (by decide) prime_54
  · exact from_witness (k := 52) (by decide) phi_52 phi_891 (by decide) prime_57
  · exact from_witness (k := 26) (by decide) phi_26 phi_918 (by decide) prime_30
  · exact from_witness (k := 18) (by decide) phi_18 phi_927 (by decide) prime_54
  · exact from_witness (k := 28) (by decide) phi_28 phi_918 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_939 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_912 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_936 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_900 (by decide) prime_30
  · exact from_witness (k := 12) (by decide) phi_12 phi_939 (by decide) prime_54
  · exact from_witness (k := 42) (by decide) phi_42 phi_910 (by decide) prime_30
  · exact from_witness (k := 69) (by decide) phi_69 phi_884 (by decide) prime_54
  · exact from_witness (k := 36) (by decide) phi_36 phi_918 (by decide) prime_30

private theorem rows_955 (n : ℕ) (hl : 955 ≤ n) (hh : n ≤ 986) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 25) (by decide) phi_25 phi_930 (by decide) prime_30
  · exact from_witness (k := 128) (by decide) phi_128 phi_828 (by decide) prime_54
  · exact from_witness (k := 15) (by decide) phi_15 phi_942 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_942 (by decide) prime_30
  · exact from_witness (k := 56) (by decide) phi_56 phi_903 (by decide) prime_54
  · exact from_witness (k := 42) (by decide) phi_42 phi_918 (by decide) prime_30
  · exact from_witness (k := 22) (by decide) phi_22 phi_939 (by decide) prime_57
  · exact from_witness (k := 20) (by decide) phi_20 phi_942 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_948 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_948 (by decide) prime_30
  · exact from_witness (k := 51) (by decide) phi_51 phi_914 (by decide) prime_54
  · exact from_witness (k := 24) (by decide) phi_24 phi_942 (by decide) prime_30
  · exact from_witness (k := 4) (by decide) phi_4 phi_963 (by decide) prime_54
  · exact from_witness (k := 20) (by decide) phi_20 phi_948 (by decide) prime_30
  · exact from_witness (k := 15) (by decide) phi_15 phi_954 (by decide) prime_30
  · exact from_witness (k := 16) (by decide) phi_16 phi_954 (by decide) prime_30
  · exact from_witness (k := 61) (by decide) phi_61 phi_910 (by decide) prime_54
  · exact from_witness (k := 24) (by decide) phi_24 phi_948 (by decide) prime_30
  · exact from_witness (k := 58) (by decide) phi_58 phi_915 (by decide) prime_54
  · exact from_witness (k := 20) (by decide) phi_20 phi_954 (by decide) prime_30
  · exact from_witness (k := 72) (by decide) phi_72 phi_903 (by decide) prime_54
  · exact from_witness (k := 92) (by decide) phi_92 phi_884 (by decide) prime_54
  · exact from_witness (k := 67) (by decide) phi_67 phi_910 (by decide) prime_57
  · exact from_witness (k := 24) (by decide) phi_24 phi_954 (by decide) prime_30
  · exact from_witness (k := 7) (by decide) phi_7 phi_972 (by decide) prime_30
  · exact from_witness (k := 50) (by decide) phi_50 phi_930 (by decide) prime_30
  · exact from_witness (k := 9) (by decide) phi_9 phi_972 (by decide) prime_30
  · exact from_witness (k := 13) (by decide) phi_13 phi_969 (by decide) prime_54
  · exact from_witness (k := 17) (by decide) phi_17 phi_966 (by decide) prime_30
  · exact from_witness (k := 30) (by decide) phi_30 phi_954 (by decide) prime_30
  · exact from_witness (k := 5) (by decide) phi_5 phi_980 (by decide) prime_30
  · exact from_witness (k := 14) (by decide) phi_14 phi_972 (by decide) prime_30

private theorem rows_987 (n : ℕ) (hl : 987 ≤ n) (hh : n ≤ 1000) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 9) (by decide) phi_9 phi_978 (by decide) prime_30
  · exact from_witness (k := 8) (by decide) phi_8 phi_980 (by decide) prime_30
  · exact from_witness (k := 77) (by decide) phi_77 phi_912 (by decide) prime_54
  · exact from_witness (k := 10) (by decide) phi_10 phi_980 (by decide) prime_30
  · exact from_witness (k := 85) (by decide) phi_85 phi_906 (by decide) prime_57
  · exact from_witness (k := 12) (by decide) phi_12 phi_980 (by decide) prime_30
  · exact from_witness (k := 29) (by decide) phi_29 phi_964 (by decide) prime_54
  · exact from_witness (k := 80) (by decide) phi_80 phi_914 (by decide) prime_54
  · exact from_witness (k := 26) (by decide) phi_26 phi_969 (by decide) prime_54
  · exact from_witness (k := 18) (by decide) phi_18 phi_978 (by decide) prime_30
  · exact from_witness (k := 28) (by decide) phi_28 phi_969 (by decide) prime_54
  · exact from_witness (k := 32) (by decide) phi_32 phi_966 (by decide) prime_30
  · exact from_witness (k := 37) (by decide) phi_37 phi_962 (by decide) prime_54
  · exact from_witness (k := 34) (by decide) phi_34 phi_966 (by decide) prime_30

private theorem finite_range_proof (n : ℕ) (hl : 26 < n) (hh : n ≤ 1000) : 0 < a n := by
  by_cases h58 : n ≤ 58
  · exact rows_27 n (by omega) h58
  by_cases h90 : n ≤ 90
  · exact rows_59 n (by omega) h90
  by_cases h122 : n ≤ 122
  · exact rows_91 n (by omega) h122
  by_cases h154 : n ≤ 154
  · exact rows_123 n (by omega) h154
  by_cases h186 : n ≤ 186
  · exact rows_155 n (by omega) h186
  by_cases h218 : n ≤ 218
  · exact rows_187 n (by omega) h218
  by_cases h250 : n ≤ 250
  · exact rows_219 n (by omega) h250
  by_cases h282 : n ≤ 282
  · exact rows_251 n (by omega) h282
  by_cases h314 : n ≤ 314
  · exact rows_283 n (by omega) h314
  by_cases h346 : n ≤ 346
  · exact rows_315 n (by omega) h346
  by_cases h378 : n ≤ 378
  · exact rows_347 n (by omega) h378
  by_cases h410 : n ≤ 410
  · exact rows_379 n (by omega) h410
  by_cases h442 : n ≤ 442
  · exact rows_411 n (by omega) h442
  by_cases h474 : n ≤ 474
  · exact rows_443 n (by omega) h474
  by_cases h506 : n ≤ 506
  · exact rows_475 n (by omega) h506
  by_cases h538 : n ≤ 538
  · exact rows_507 n (by omega) h538
  by_cases h570 : n ≤ 570
  · exact rows_539 n (by omega) h570
  by_cases h602 : n ≤ 602
  · exact rows_571 n (by omega) h602
  by_cases h634 : n ≤ 634
  · exact rows_603 n (by omega) h634
  by_cases h666 : n ≤ 666
  · exact rows_635 n (by omega) h666
  by_cases h698 : n ≤ 698
  · exact rows_667 n (by omega) h698
  by_cases h730 : n ≤ 730
  · exact rows_699 n (by omega) h730
  by_cases h762 : n ≤ 762
  · exact rows_731 n (by omega) h762
  by_cases h794 : n ≤ 794
  · exact rows_763 n (by omega) h794
  by_cases h826 : n ≤ 826
  · exact rows_795 n (by omega) h826
  by_cases h858 : n ≤ 858
  · exact rows_827 n (by omega) h858
  by_cases h890 : n ≤ 890
  · exact rows_859 n (by omega) h890
  by_cases h922 : n ≤ 922
  · exact rows_891 n (by omega) h922
  by_cases h954 : n ≤ 954
  · exact rows_923 n (by omega) h954
  by_cases h986 : n ≤ 986
  · exact rows_955 n (by omega) h986
  exact rows_987 n (by omega) hh

end OMA.S_oeis_a236358

theorem OMA.solution : OMA.R_oeis_a236358_R1.H1 := OMA.S_oeis_a236358.finite_range_proof
