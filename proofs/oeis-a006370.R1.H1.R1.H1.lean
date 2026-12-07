import OMAReductions.R_oeis_a006370_R1_H1_R1
import Mathlib

-- Step oeis-a006370.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a006370.R1.H1.R1

/-!
Uniform Collatz descent on the 185 residue classes modulo 8192 isolated by the
reduction as having a stopping time short enough for a symbolic certificate.
Each lemma tracks n = 8192 * t + r through a fixed chain of 3n+1 and n/2 steps
until the iterate is below n for every t (including t = 0).
-/

namespace OMA.Step_oeis_a006370_R1_H1_R1_H1

open OMA.S_oeis_a006370

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1) := by omega) :
    collatzStep y = v := by
  unfold collatzStep
  by_cases hE : Even y
  · rw [if_pos hE]
    have : y % 2 = 0 := Nat.even_iff.mp hE
    omega
  · rw [if_neg hE]
    have : y % 2 = 1 := Nat.not_even_iff.mp hE
    omega

lemma desc_7 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7) < 8192 * t + 7 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7) (24576 * t + 22),
    s_val (24576 * t + 22) (12288 * t + 11),
    s_val (12288 * t + 11) (36864 * t + 34),
    s_val (36864 * t + 34) (18432 * t + 17),
    s_val (18432 * t + 17) (55296 * t + 52),
    s_val (55296 * t + 52) (27648 * t + 26),
    s_val (27648 * t + 26) (13824 * t + 13),
    s_val (13824 * t + 13) (41472 * t + 40),
    s_val (41472 * t + 40) (20736 * t + 20),
    s_val (20736 * t + 20) (10368 * t + 10),
    s_val (10368 * t + 10) (5184 * t + 5)]
  omega
lemma desc_39 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 39) < 8192 * t + 39 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 39) (24576 * t + 118),
    s_val (24576 * t + 118) (12288 * t + 59),
    s_val (12288 * t + 59) (36864 * t + 178),
    s_val (36864 * t + 178) (18432 * t + 89),
    s_val (18432 * t + 89) (55296 * t + 268),
    s_val (55296 * t + 268) (27648 * t + 134),
    s_val (27648 * t + 134) (13824 * t + 67),
    s_val (13824 * t + 67) (41472 * t + 202),
    s_val (41472 * t + 202) (20736 * t + 101),
    s_val (20736 * t + 101) (62208 * t + 304),
    s_val (62208 * t + 304) (31104 * t + 152),
    s_val (31104 * t + 152) (15552 * t + 76),
    s_val (15552 * t + 76) (7776 * t + 38)]
  omega
lemma desc_135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 135) < 8192 * t + 135 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 135) (24576 * t + 406),
    s_val (24576 * t + 406) (12288 * t + 203),
    s_val (12288 * t + 203) (36864 * t + 610),
    s_val (36864 * t + 610) (18432 * t + 305),
    s_val (18432 * t + 305) (55296 * t + 916),
    s_val (55296 * t + 916) (27648 * t + 458),
    s_val (27648 * t + 458) (13824 * t + 229),
    s_val (13824 * t + 229) (41472 * t + 688),
    s_val (41472 * t + 688) (20736 * t + 344),
    s_val (20736 * t + 344) (10368 * t + 172),
    s_val (10368 * t + 172) (5184 * t + 86)]
  omega
lemma desc_199 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 199) < 8192 * t + 199 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 199) (24576 * t + 598),
    s_val (24576 * t + 598) (12288 * t + 299),
    s_val (12288 * t + 299) (36864 * t + 898),
    s_val (36864 * t + 898) (18432 * t + 449),
    s_val (18432 * t + 449) (55296 * t + 1348),
    s_val (55296 * t + 1348) (27648 * t + 674),
    s_val (27648 * t + 674) (13824 * t + 337),
    s_val (13824 * t + 337) (41472 * t + 1012),
    s_val (41472 * t + 1012) (20736 * t + 506),
    s_val (20736 * t + 506) (10368 * t + 253),
    s_val (10368 * t + 253) (31104 * t + 760),
    s_val (31104 * t + 760) (15552 * t + 380),
    s_val (15552 * t + 380) (7776 * t + 190)]
  omega
lemma desc_231 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 231) < 8192 * t + 231 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 231) (24576 * t + 694),
    s_val (24576 * t + 694) (12288 * t + 347),
    s_val (12288 * t + 347) (36864 * t + 1042),
    s_val (36864 * t + 1042) (18432 * t + 521),
    s_val (18432 * t + 521) (55296 * t + 1564),
    s_val (55296 * t + 1564) (27648 * t + 782),
    s_val (27648 * t + 782) (13824 * t + 391),
    s_val (13824 * t + 391) (41472 * t + 1174),
    s_val (41472 * t + 1174) (20736 * t + 587),
    s_val (20736 * t + 587) (62208 * t + 1762),
    s_val (62208 * t + 1762) (31104 * t + 881),
    s_val (31104 * t + 881) (93312 * t + 2644),
    s_val (93312 * t + 2644) (46656 * t + 1322),
    s_val (46656 * t + 1322) (23328 * t + 661),
    s_val (23328 * t + 661) (69984 * t + 1984),
    s_val (69984 * t + 1984) (34992 * t + 992),
    s_val (34992 * t + 992) (17496 * t + 496),
    s_val (17496 * t + 496) (8748 * t + 248),
    s_val (8748 * t + 248) (4374 * t + 124)]
  omega
lemma desc_263 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 263) < 8192 * t + 263 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 263) (24576 * t + 790),
    s_val (24576 * t + 790) (12288 * t + 395),
    s_val (12288 * t + 395) (36864 * t + 1186),
    s_val (36864 * t + 1186) (18432 * t + 593),
    s_val (18432 * t + 593) (55296 * t + 1780),
    s_val (55296 * t + 1780) (27648 * t + 890),
    s_val (27648 * t + 890) (13824 * t + 445),
    s_val (13824 * t + 445) (41472 * t + 1336),
    s_val (41472 * t + 1336) (20736 * t + 668),
    s_val (20736 * t + 668) (10368 * t + 334),
    s_val (10368 * t + 334) (5184 * t + 167)]
  omega
lemma desc_295 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 295) < 8192 * t + 295 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 295) (24576 * t + 886),
    s_val (24576 * t + 886) (12288 * t + 443),
    s_val (12288 * t + 443) (36864 * t + 1330),
    s_val (36864 * t + 1330) (18432 * t + 665),
    s_val (18432 * t + 665) (55296 * t + 1996),
    s_val (55296 * t + 1996) (27648 * t + 998),
    s_val (27648 * t + 998) (13824 * t + 499),
    s_val (13824 * t + 499) (41472 * t + 1498),
    s_val (41472 * t + 1498) (20736 * t + 749),
    s_val (20736 * t + 749) (62208 * t + 2248),
    s_val (62208 * t + 2248) (31104 * t + 1124),
    s_val (31104 * t + 1124) (15552 * t + 562),
    s_val (15552 * t + 562) (7776 * t + 281)]
  omega
lemma desc_391 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 391) < 8192 * t + 391 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 391) (24576 * t + 1174),
    s_val (24576 * t + 1174) (12288 * t + 587),
    s_val (12288 * t + 587) (36864 * t + 1762),
    s_val (36864 * t + 1762) (18432 * t + 881),
    s_val (18432 * t + 881) (55296 * t + 2644),
    s_val (55296 * t + 2644) (27648 * t + 1322),
    s_val (27648 * t + 1322) (13824 * t + 661),
    s_val (13824 * t + 661) (41472 * t + 1984),
    s_val (41472 * t + 1984) (20736 * t + 992),
    s_val (20736 * t + 992) (10368 * t + 496),
    s_val (10368 * t + 496) (5184 * t + 248)]
  omega
lemma desc_423 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 423) < 8192 * t + 423 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 423) (24576 * t + 1270),
    s_val (24576 * t + 1270) (12288 * t + 635),
    s_val (12288 * t + 635) (36864 * t + 1906),
    s_val (36864 * t + 1906) (18432 * t + 953),
    s_val (18432 * t + 953) (55296 * t + 2860),
    s_val (55296 * t + 2860) (27648 * t + 1430),
    s_val (27648 * t + 1430) (13824 * t + 715),
    s_val (13824 * t + 715) (41472 * t + 2146),
    s_val (41472 * t + 2146) (20736 * t + 1073),
    s_val (20736 * t + 1073) (62208 * t + 3220),
    s_val (62208 * t + 3220) (31104 * t + 1610),
    s_val (31104 * t + 1610) (15552 * t + 805),
    s_val (15552 * t + 805) (46656 * t + 2416),
    s_val (46656 * t + 2416) (23328 * t + 1208),
    s_val (23328 * t + 1208) (11664 * t + 604),
    s_val (11664 * t + 604) (5832 * t + 302)]
  omega
lemma desc_455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 455) < 8192 * t + 455 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 455) (24576 * t + 1366),
    s_val (24576 * t + 1366) (12288 * t + 683),
    s_val (12288 * t + 683) (36864 * t + 2050),
    s_val (36864 * t + 2050) (18432 * t + 1025),
    s_val (18432 * t + 1025) (55296 * t + 3076),
    s_val (55296 * t + 3076) (27648 * t + 1538),
    s_val (27648 * t + 1538) (13824 * t + 769),
    s_val (13824 * t + 769) (41472 * t + 2308),
    s_val (41472 * t + 2308) (20736 * t + 1154),
    s_val (20736 * t + 1154) (10368 * t + 577),
    s_val (10368 * t + 577) (31104 * t + 1732),
    s_val (31104 * t + 1732) (15552 * t + 866),
    s_val (15552 * t + 866) (7776 * t + 433)]
  omega
lemma desc_519 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 519) < 8192 * t + 519 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 519) (24576 * t + 1558),
    s_val (24576 * t + 1558) (12288 * t + 779),
    s_val (12288 * t + 779) (36864 * t + 2338),
    s_val (36864 * t + 2338) (18432 * t + 1169),
    s_val (18432 * t + 1169) (55296 * t + 3508),
    s_val (55296 * t + 3508) (27648 * t + 1754),
    s_val (27648 * t + 1754) (13824 * t + 877),
    s_val (13824 * t + 877) (41472 * t + 2632),
    s_val (41472 * t + 2632) (20736 * t + 1316),
    s_val (20736 * t + 1316) (10368 * t + 658),
    s_val (10368 * t + 658) (5184 * t + 329)]
  omega
lemma desc_551 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 551) < 8192 * t + 551 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 551) (24576 * t + 1654),
    s_val (24576 * t + 1654) (12288 * t + 827),
    s_val (12288 * t + 827) (36864 * t + 2482),
    s_val (36864 * t + 2482) (18432 * t + 1241),
    s_val (18432 * t + 1241) (55296 * t + 3724),
    s_val (55296 * t + 3724) (27648 * t + 1862),
    s_val (27648 * t + 1862) (13824 * t + 931),
    s_val (13824 * t + 931) (41472 * t + 2794),
    s_val (41472 * t + 2794) (20736 * t + 1397),
    s_val (20736 * t + 1397) (62208 * t + 4192),
    s_val (62208 * t + 4192) (31104 * t + 2096),
    s_val (31104 * t + 2096) (15552 * t + 1048),
    s_val (15552 * t + 1048) (7776 * t + 524)]
  omega
lemma desc_583 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 583) < 8192 * t + 583 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 583) (24576 * t + 1750),
    s_val (24576 * t + 1750) (12288 * t + 875),
    s_val (12288 * t + 875) (36864 * t + 2626),
    s_val (36864 * t + 2626) (18432 * t + 1313),
    s_val (18432 * t + 1313) (55296 * t + 3940),
    s_val (55296 * t + 3940) (27648 * t + 1970),
    s_val (27648 * t + 1970) (13824 * t + 985),
    s_val (13824 * t + 985) (41472 * t + 2956),
    s_val (41472 * t + 2956) (20736 * t + 1478),
    s_val (20736 * t + 1478) (10368 * t + 739),
    s_val (10368 * t + 739) (31104 * t + 2218),
    s_val (31104 * t + 2218) (15552 * t + 1109),
    s_val (15552 * t + 1109) (46656 * t + 3328),
    s_val (46656 * t + 3328) (23328 * t + 1664),
    s_val (23328 * t + 1664) (11664 * t + 832),
    s_val (11664 * t + 832) (5832 * t + 416)]
  omega
lemma desc_615 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 615) < 8192 * t + 615 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 615) (24576 * t + 1846),
    s_val (24576 * t + 1846) (12288 * t + 923),
    s_val (12288 * t + 923) (36864 * t + 2770),
    s_val (36864 * t + 2770) (18432 * t + 1385),
    s_val (18432 * t + 1385) (55296 * t + 4156),
    s_val (55296 * t + 4156) (27648 * t + 2078),
    s_val (27648 * t + 2078) (13824 * t + 1039),
    s_val (13824 * t + 1039) (41472 * t + 3118),
    s_val (41472 * t + 3118) (20736 * t + 1559),
    s_val (20736 * t + 1559) (62208 * t + 4678),
    s_val (62208 * t + 4678) (31104 * t + 2339),
    s_val (31104 * t + 2339) (93312 * t + 7018),
    s_val (93312 * t + 7018) (46656 * t + 3509),
    s_val (46656 * t + 3509) (139968 * t + 10528),
    s_val (139968 * t + 10528) (69984 * t + 5264),
    s_val (69984 * t + 5264) (34992 * t + 2632),
    s_val (34992 * t + 2632) (17496 * t + 1316),
    s_val (17496 * t + 1316) (8748 * t + 658),
    s_val (8748 * t + 658) (4374 * t + 329)]
  omega
lemma desc_647 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 647) < 8192 * t + 647 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 647) (24576 * t + 1942),
    s_val (24576 * t + 1942) (12288 * t + 971),
    s_val (12288 * t + 971) (36864 * t + 2914),
    s_val (36864 * t + 2914) (18432 * t + 1457),
    s_val (18432 * t + 1457) (55296 * t + 4372),
    s_val (55296 * t + 4372) (27648 * t + 2186),
    s_val (27648 * t + 2186) (13824 * t + 1093),
    s_val (13824 * t + 1093) (41472 * t + 3280),
    s_val (41472 * t + 3280) (20736 * t + 1640),
    s_val (20736 * t + 1640) (10368 * t + 820),
    s_val (10368 * t + 820) (5184 * t + 410)]
  omega
lemma desc_679 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 679) < 8192 * t + 679 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 679) (24576 * t + 2038),
    s_val (24576 * t + 2038) (12288 * t + 1019),
    s_val (12288 * t + 1019) (36864 * t + 3058),
    s_val (36864 * t + 3058) (18432 * t + 1529),
    s_val (18432 * t + 1529) (55296 * t + 4588),
    s_val (55296 * t + 4588) (27648 * t + 2294),
    s_val (27648 * t + 2294) (13824 * t + 1147),
    s_val (13824 * t + 1147) (41472 * t + 3442),
    s_val (41472 * t + 3442) (20736 * t + 1721),
    s_val (20736 * t + 1721) (62208 * t + 5164),
    s_val (62208 * t + 5164) (31104 * t + 2582),
    s_val (31104 * t + 2582) (15552 * t + 1291),
    s_val (15552 * t + 1291) (46656 * t + 3874),
    s_val (46656 * t + 3874) (23328 * t + 1937),
    s_val (23328 * t + 1937) (69984 * t + 5812),
    s_val (69984 * t + 5812) (34992 * t + 2906),
    s_val (34992 * t + 2906) (17496 * t + 1453),
    s_val (17496 * t + 1453) (52488 * t + 4360),
    s_val (52488 * t + 4360) (26244 * t + 2180),
    s_val (26244 * t + 2180) (13122 * t + 1090),
    s_val (13122 * t + 1090) (6561 * t + 545)]
  omega
lemma desc_711 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 711) < 8192 * t + 711 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 711) (24576 * t + 2134),
    s_val (24576 * t + 2134) (12288 * t + 1067),
    s_val (12288 * t + 1067) (36864 * t + 3202),
    s_val (36864 * t + 3202) (18432 * t + 1601),
    s_val (18432 * t + 1601) (55296 * t + 4804),
    s_val (55296 * t + 4804) (27648 * t + 2402),
    s_val (27648 * t + 2402) (13824 * t + 1201),
    s_val (13824 * t + 1201) (41472 * t + 3604),
    s_val (41472 * t + 3604) (20736 * t + 1802),
    s_val (20736 * t + 1802) (10368 * t + 901),
    s_val (10368 * t + 901) (31104 * t + 2704),
    s_val (31104 * t + 2704) (15552 * t + 1352),
    s_val (15552 * t + 1352) (7776 * t + 676)]
  omega
lemma desc_775 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 775) < 8192 * t + 775 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 775) (24576 * t + 2326),
    s_val (24576 * t + 2326) (12288 * t + 1163),
    s_val (12288 * t + 1163) (36864 * t + 3490),
    s_val (36864 * t + 3490) (18432 * t + 1745),
    s_val (18432 * t + 1745) (55296 * t + 5236),
    s_val (55296 * t + 5236) (27648 * t + 2618),
    s_val (27648 * t + 2618) (13824 * t + 1309),
    s_val (13824 * t + 1309) (41472 * t + 3928),
    s_val (41472 * t + 3928) (20736 * t + 1964),
    s_val (20736 * t + 1964) (10368 * t + 982),
    s_val (10368 * t + 982) (5184 * t + 491)]
  omega
lemma desc_807 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 807) < 8192 * t + 807 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 807) (24576 * t + 2422),
    s_val (24576 * t + 2422) (12288 * t + 1211),
    s_val (12288 * t + 1211) (36864 * t + 3634),
    s_val (36864 * t + 3634) (18432 * t + 1817),
    s_val (18432 * t + 1817) (55296 * t + 5452),
    s_val (55296 * t + 5452) (27648 * t + 2726),
    s_val (27648 * t + 2726) (13824 * t + 1363),
    s_val (13824 * t + 1363) (41472 * t + 4090),
    s_val (41472 * t + 4090) (20736 * t + 2045),
    s_val (20736 * t + 2045) (62208 * t + 6136),
    s_val (62208 * t + 6136) (31104 * t + 3068),
    s_val (31104 * t + 3068) (15552 * t + 1534),
    s_val (15552 * t + 1534) (7776 * t + 767)]
  omega
lemma desc_903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 903) < 8192 * t + 903 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 903) (24576 * t + 2710),
    s_val (24576 * t + 2710) (12288 * t + 1355),
    s_val (12288 * t + 1355) (36864 * t + 4066),
    s_val (36864 * t + 4066) (18432 * t + 2033),
    s_val (18432 * t + 2033) (55296 * t + 6100),
    s_val (55296 * t + 6100) (27648 * t + 3050),
    s_val (27648 * t + 3050) (13824 * t + 1525),
    s_val (13824 * t + 1525) (41472 * t + 4576),
    s_val (41472 * t + 4576) (20736 * t + 2288),
    s_val (20736 * t + 2288) (10368 * t + 1144),
    s_val (10368 * t + 1144) (5184 * t + 572)]
  omega
lemma desc_935 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 935) < 8192 * t + 935 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 935) (24576 * t + 2806),
    s_val (24576 * t + 2806) (12288 * t + 1403),
    s_val (12288 * t + 1403) (36864 * t + 4210),
    s_val (36864 * t + 4210) (18432 * t + 2105),
    s_val (18432 * t + 2105) (55296 * t + 6316),
    s_val (55296 * t + 6316) (27648 * t + 3158),
    s_val (27648 * t + 3158) (13824 * t + 1579),
    s_val (13824 * t + 1579) (41472 * t + 4738),
    s_val (41472 * t + 4738) (20736 * t + 2369),
    s_val (20736 * t + 2369) (62208 * t + 7108),
    s_val (62208 * t + 7108) (31104 * t + 3554),
    s_val (31104 * t + 3554) (15552 * t + 1777),
    s_val (15552 * t + 1777) (46656 * t + 5332),
    s_val (46656 * t + 5332) (23328 * t + 2666),
    s_val (23328 * t + 2666) (11664 * t + 1333),
    s_val (11664 * t + 1333) (34992 * t + 4000),
    s_val (34992 * t + 4000) (17496 * t + 2000),
    s_val (17496 * t + 2000) (8748 * t + 1000),
    s_val (8748 * t + 1000) (4374 * t + 500)]
  omega
lemma desc_967 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 967) < 8192 * t + 967 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 967) (24576 * t + 2902),
    s_val (24576 * t + 2902) (12288 * t + 1451),
    s_val (12288 * t + 1451) (36864 * t + 4354),
    s_val (36864 * t + 4354) (18432 * t + 2177),
    s_val (18432 * t + 2177) (55296 * t + 6532),
    s_val (55296 * t + 6532) (27648 * t + 3266),
    s_val (27648 * t + 3266) (13824 * t + 1633),
    s_val (13824 * t + 1633) (41472 * t + 4900),
    s_val (41472 * t + 4900) (20736 * t + 2450),
    s_val (20736 * t + 2450) (10368 * t + 1225),
    s_val (10368 * t + 1225) (31104 * t + 3676),
    s_val (31104 * t + 3676) (15552 * t + 1838),
    s_val (15552 * t + 1838) (7776 * t + 919)]
  omega
lemma desc_999 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 999) < 8192 * t + 999 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 999) (24576 * t + 2998),
    s_val (24576 * t + 2998) (12288 * t + 1499),
    s_val (12288 * t + 1499) (36864 * t + 4498),
    s_val (36864 * t + 4498) (18432 * t + 2249),
    s_val (18432 * t + 2249) (55296 * t + 6748),
    s_val (55296 * t + 6748) (27648 * t + 3374),
    s_val (27648 * t + 3374) (13824 * t + 1687),
    s_val (13824 * t + 1687) (41472 * t + 5062),
    s_val (41472 * t + 5062) (20736 * t + 2531),
    s_val (20736 * t + 2531) (62208 * t + 7594),
    s_val (62208 * t + 7594) (31104 * t + 3797),
    s_val (31104 * t + 3797) (93312 * t + 11392),
    s_val (93312 * t + 11392) (46656 * t + 5696),
    s_val (46656 * t + 5696) (23328 * t + 2848),
    s_val (23328 * t + 2848) (11664 * t + 1424),
    s_val (11664 * t + 1424) (5832 * t + 712)]
  omega
lemma desc_1031 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1031) < 8192 * t + 1031 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1031) (24576 * t + 3094),
    s_val (24576 * t + 3094) (12288 * t + 1547),
    s_val (12288 * t + 1547) (36864 * t + 4642),
    s_val (36864 * t + 4642) (18432 * t + 2321),
    s_val (18432 * t + 2321) (55296 * t + 6964),
    s_val (55296 * t + 6964) (27648 * t + 3482),
    s_val (27648 * t + 3482) (13824 * t + 1741),
    s_val (13824 * t + 1741) (41472 * t + 5224),
    s_val (41472 * t + 5224) (20736 * t + 2612),
    s_val (20736 * t + 2612) (10368 * t + 1306),
    s_val (10368 * t + 1306) (5184 * t + 653)]
  omega
lemma desc_1063 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1063) < 8192 * t + 1063 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1063) (24576 * t + 3190),
    s_val (24576 * t + 3190) (12288 * t + 1595),
    s_val (12288 * t + 1595) (36864 * t + 4786),
    s_val (36864 * t + 4786) (18432 * t + 2393),
    s_val (18432 * t + 2393) (55296 * t + 7180),
    s_val (55296 * t + 7180) (27648 * t + 3590),
    s_val (27648 * t + 3590) (13824 * t + 1795),
    s_val (13824 * t + 1795) (41472 * t + 5386),
    s_val (41472 * t + 5386) (20736 * t + 2693),
    s_val (20736 * t + 2693) (62208 * t + 8080),
    s_val (62208 * t + 8080) (31104 * t + 4040),
    s_val (31104 * t + 4040) (15552 * t + 2020),
    s_val (15552 * t + 2020) (7776 * t + 1010)]
  omega
lemma desc_1159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1159) < 8192 * t + 1159 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1159) (24576 * t + 3478),
    s_val (24576 * t + 3478) (12288 * t + 1739),
    s_val (12288 * t + 1739) (36864 * t + 5218),
    s_val (36864 * t + 5218) (18432 * t + 2609),
    s_val (18432 * t + 2609) (55296 * t + 7828),
    s_val (55296 * t + 7828) (27648 * t + 3914),
    s_val (27648 * t + 3914) (13824 * t + 1957),
    s_val (13824 * t + 1957) (41472 * t + 5872),
    s_val (41472 * t + 5872) (20736 * t + 2936),
    s_val (20736 * t + 2936) (10368 * t + 1468),
    s_val (10368 * t + 1468) (5184 * t + 734)]
  omega
lemma desc_1191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1191) < 8192 * t + 1191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1191) (24576 * t + 3574),
    s_val (24576 * t + 3574) (12288 * t + 1787),
    s_val (12288 * t + 1787) (36864 * t + 5362),
    s_val (36864 * t + 5362) (18432 * t + 2681),
    s_val (18432 * t + 2681) (55296 * t + 8044),
    s_val (55296 * t + 8044) (27648 * t + 4022),
    s_val (27648 * t + 4022) (13824 * t + 2011),
    s_val (13824 * t + 2011) (41472 * t + 6034),
    s_val (41472 * t + 6034) (20736 * t + 3017),
    s_val (20736 * t + 3017) (62208 * t + 9052),
    s_val (62208 * t + 9052) (31104 * t + 4526),
    s_val (31104 * t + 4526) (15552 * t + 2263),
    s_val (15552 * t + 2263) (46656 * t + 6790),
    s_val (46656 * t + 6790) (23328 * t + 3395),
    s_val (23328 * t + 3395) (69984 * t + 10186),
    s_val (69984 * t + 10186) (34992 * t + 5093),
    s_val (34992 * t + 5093) (104976 * t + 15280),
    s_val (104976 * t + 15280) (52488 * t + 7640),
    s_val (52488 * t + 7640) (26244 * t + 3820),
    s_val (26244 * t + 3820) (13122 * t + 1910),
    s_val (13122 * t + 1910) (6561 * t + 955)]
  omega
lemma desc_1223 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1223) < 8192 * t + 1223 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1223) (24576 * t + 3670),
    s_val (24576 * t + 3670) (12288 * t + 1835),
    s_val (12288 * t + 1835) (36864 * t + 5506),
    s_val (36864 * t + 5506) (18432 * t + 2753),
    s_val (18432 * t + 2753) (55296 * t + 8260),
    s_val (55296 * t + 8260) (27648 * t + 4130),
    s_val (27648 * t + 4130) (13824 * t + 2065),
    s_val (13824 * t + 2065) (41472 * t + 6196),
    s_val (41472 * t + 6196) (20736 * t + 3098),
    s_val (20736 * t + 3098) (10368 * t + 1549),
    s_val (10368 * t + 1549) (31104 * t + 4648),
    s_val (31104 * t + 4648) (15552 * t + 2324),
    s_val (15552 * t + 2324) (7776 * t + 1162)]
  omega
lemma desc_1287 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1287) < 8192 * t + 1287 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1287) (24576 * t + 3862),
    s_val (24576 * t + 3862) (12288 * t + 1931),
    s_val (12288 * t + 1931) (36864 * t + 5794),
    s_val (36864 * t + 5794) (18432 * t + 2897),
    s_val (18432 * t + 2897) (55296 * t + 8692),
    s_val (55296 * t + 8692) (27648 * t + 4346),
    s_val (27648 * t + 4346) (13824 * t + 2173),
    s_val (13824 * t + 2173) (41472 * t + 6520),
    s_val (41472 * t + 6520) (20736 * t + 3260),
    s_val (20736 * t + 3260) (10368 * t + 1630),
    s_val (10368 * t + 1630) (5184 * t + 815)]
  omega
lemma desc_1319 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1319) < 8192 * t + 1319 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1319) (24576 * t + 3958),
    s_val (24576 * t + 3958) (12288 * t + 1979),
    s_val (12288 * t + 1979) (36864 * t + 5938),
    s_val (36864 * t + 5938) (18432 * t + 2969),
    s_val (18432 * t + 2969) (55296 * t + 8908),
    s_val (55296 * t + 8908) (27648 * t + 4454),
    s_val (27648 * t + 4454) (13824 * t + 2227),
    s_val (13824 * t + 2227) (41472 * t + 6682),
    s_val (41472 * t + 6682) (20736 * t + 3341),
    s_val (20736 * t + 3341) (62208 * t + 10024),
    s_val (62208 * t + 10024) (31104 * t + 5012),
    s_val (31104 * t + 5012) (15552 * t + 2506),
    s_val (15552 * t + 2506) (7776 * t + 1253)]
  omega
lemma desc_1415 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1415) < 8192 * t + 1415 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1415) (24576 * t + 4246),
    s_val (24576 * t + 4246) (12288 * t + 2123),
    s_val (12288 * t + 2123) (36864 * t + 6370),
    s_val (36864 * t + 6370) (18432 * t + 3185),
    s_val (18432 * t + 3185) (55296 * t + 9556),
    s_val (55296 * t + 9556) (27648 * t + 4778),
    s_val (27648 * t + 4778) (13824 * t + 2389),
    s_val (13824 * t + 2389) (41472 * t + 7168),
    s_val (41472 * t + 7168) (20736 * t + 3584),
    s_val (20736 * t + 3584) (10368 * t + 1792),
    s_val (10368 * t + 1792) (5184 * t + 896)]
  omega
lemma desc_1447 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1447) < 8192 * t + 1447 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1447) (24576 * t + 4342),
    s_val (24576 * t + 4342) (12288 * t + 2171),
    s_val (12288 * t + 2171) (36864 * t + 6514),
    s_val (36864 * t + 6514) (18432 * t + 3257),
    s_val (18432 * t + 3257) (55296 * t + 9772),
    s_val (55296 * t + 9772) (27648 * t + 4886),
    s_val (27648 * t + 4886) (13824 * t + 2443),
    s_val (13824 * t + 2443) (41472 * t + 7330),
    s_val (41472 * t + 7330) (20736 * t + 3665),
    s_val (20736 * t + 3665) (62208 * t + 10996),
    s_val (62208 * t + 10996) (31104 * t + 5498),
    s_val (31104 * t + 5498) (15552 * t + 2749),
    s_val (15552 * t + 2749) (46656 * t + 8248),
    s_val (46656 * t + 8248) (23328 * t + 4124),
    s_val (23328 * t + 4124) (11664 * t + 2062),
    s_val (11664 * t + 2062) (5832 * t + 1031)]
  omega
lemma desc_1479 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1479) < 8192 * t + 1479 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1479) (24576 * t + 4438),
    s_val (24576 * t + 4438) (12288 * t + 2219),
    s_val (12288 * t + 2219) (36864 * t + 6658),
    s_val (36864 * t + 6658) (18432 * t + 3329),
    s_val (18432 * t + 3329) (55296 * t + 9988),
    s_val (55296 * t + 9988) (27648 * t + 4994),
    s_val (27648 * t + 4994) (13824 * t + 2497),
    s_val (13824 * t + 2497) (41472 * t + 7492),
    s_val (41472 * t + 7492) (20736 * t + 3746),
    s_val (20736 * t + 3746) (10368 * t + 1873),
    s_val (10368 * t + 1873) (31104 * t + 5620),
    s_val (31104 * t + 5620) (15552 * t + 2810),
    s_val (15552 * t + 2810) (7776 * t + 1405)]
  omega
lemma desc_1543 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1543) < 8192 * t + 1543 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1543) (24576 * t + 4630),
    s_val (24576 * t + 4630) (12288 * t + 2315),
    s_val (12288 * t + 2315) (36864 * t + 6946),
    s_val (36864 * t + 6946) (18432 * t + 3473),
    s_val (18432 * t + 3473) (55296 * t + 10420),
    s_val (55296 * t + 10420) (27648 * t + 5210),
    s_val (27648 * t + 5210) (13824 * t + 2605),
    s_val (13824 * t + 2605) (41472 * t + 7816),
    s_val (41472 * t + 7816) (20736 * t + 3908),
    s_val (20736 * t + 3908) (10368 * t + 1954),
    s_val (10368 * t + 1954) (5184 * t + 977)]
  omega
lemma desc_1575 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1575) < 8192 * t + 1575 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1575) (24576 * t + 4726),
    s_val (24576 * t + 4726) (12288 * t + 2363),
    s_val (12288 * t + 2363) (36864 * t + 7090),
    s_val (36864 * t + 7090) (18432 * t + 3545),
    s_val (18432 * t + 3545) (55296 * t + 10636),
    s_val (55296 * t + 10636) (27648 * t + 5318),
    s_val (27648 * t + 5318) (13824 * t + 2659),
    s_val (13824 * t + 2659) (41472 * t + 7978),
    s_val (41472 * t + 7978) (20736 * t + 3989),
    s_val (20736 * t + 3989) (62208 * t + 11968),
    s_val (62208 * t + 11968) (31104 * t + 5984),
    s_val (31104 * t + 5984) (15552 * t + 2992),
    s_val (15552 * t + 2992) (7776 * t + 1496)]
  omega
lemma desc_1607 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1607) < 8192 * t + 1607 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1607) (24576 * t + 4822),
    s_val (24576 * t + 4822) (12288 * t + 2411),
    s_val (12288 * t + 2411) (36864 * t + 7234),
    s_val (36864 * t + 7234) (18432 * t + 3617),
    s_val (18432 * t + 3617) (55296 * t + 10852),
    s_val (55296 * t + 10852) (27648 * t + 5426),
    s_val (27648 * t + 5426) (13824 * t + 2713),
    s_val (13824 * t + 2713) (41472 * t + 8140),
    s_val (41472 * t + 8140) (20736 * t + 4070),
    s_val (20736 * t + 4070) (10368 * t + 2035),
    s_val (10368 * t + 2035) (31104 * t + 6106),
    s_val (31104 * t + 6106) (15552 * t + 3053),
    s_val (15552 * t + 3053) (46656 * t + 9160),
    s_val (46656 * t + 9160) (23328 * t + 4580),
    s_val (23328 * t + 4580) (11664 * t + 2290),
    s_val (11664 * t + 2290) (5832 * t + 1145)]
  omega
lemma desc_1671 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1671) < 8192 * t + 1671 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1671) (24576 * t + 5014),
    s_val (24576 * t + 5014) (12288 * t + 2507),
    s_val (12288 * t + 2507) (36864 * t + 7522),
    s_val (36864 * t + 7522) (18432 * t + 3761),
    s_val (18432 * t + 3761) (55296 * t + 11284),
    s_val (55296 * t + 11284) (27648 * t + 5642),
    s_val (27648 * t + 5642) (13824 * t + 2821),
    s_val (13824 * t + 2821) (41472 * t + 8464),
    s_val (41472 * t + 8464) (20736 * t + 4232),
    s_val (20736 * t + 4232) (10368 * t + 2116),
    s_val (10368 * t + 2116) (5184 * t + 1058)]
  omega
lemma desc_1703 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1703) < 8192 * t + 1703 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1703) (24576 * t + 5110),
    s_val (24576 * t + 5110) (12288 * t + 2555),
    s_val (12288 * t + 2555) (36864 * t + 7666),
    s_val (36864 * t + 7666) (18432 * t + 3833),
    s_val (18432 * t + 3833) (55296 * t + 11500),
    s_val (55296 * t + 11500) (27648 * t + 5750),
    s_val (27648 * t + 5750) (13824 * t + 2875),
    s_val (13824 * t + 2875) (41472 * t + 8626),
    s_val (41472 * t + 8626) (20736 * t + 4313),
    s_val (20736 * t + 4313) (62208 * t + 12940),
    s_val (62208 * t + 12940) (31104 * t + 6470),
    s_val (31104 * t + 6470) (15552 * t + 3235),
    s_val (15552 * t + 3235) (46656 * t + 9706),
    s_val (46656 * t + 9706) (23328 * t + 4853),
    s_val (23328 * t + 4853) (69984 * t + 14560),
    s_val (69984 * t + 14560) (34992 * t + 7280),
    s_val (34992 * t + 7280) (17496 * t + 3640),
    s_val (17496 * t + 3640) (8748 * t + 1820),
    s_val (8748 * t + 1820) (4374 * t + 910)]
  omega
lemma desc_1735 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1735) < 8192 * t + 1735 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1735) (24576 * t + 5206),
    s_val (24576 * t + 5206) (12288 * t + 2603),
    s_val (12288 * t + 2603) (36864 * t + 7810),
    s_val (36864 * t + 7810) (18432 * t + 3905),
    s_val (18432 * t + 3905) (55296 * t + 11716),
    s_val (55296 * t + 11716) (27648 * t + 5858),
    s_val (27648 * t + 5858) (13824 * t + 2929),
    s_val (13824 * t + 2929) (41472 * t + 8788),
    s_val (41472 * t + 8788) (20736 * t + 4394),
    s_val (20736 * t + 4394) (10368 * t + 2197),
    s_val (10368 * t + 2197) (31104 * t + 6592),
    s_val (31104 * t + 6592) (15552 * t + 3296),
    s_val (15552 * t + 3296) (7776 * t + 1648)]
  omega
lemma desc_1799 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1799) < 8192 * t + 1799 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1799) (24576 * t + 5398),
    s_val (24576 * t + 5398) (12288 * t + 2699),
    s_val (12288 * t + 2699) (36864 * t + 8098),
    s_val (36864 * t + 8098) (18432 * t + 4049),
    s_val (18432 * t + 4049) (55296 * t + 12148),
    s_val (55296 * t + 12148) (27648 * t + 6074),
    s_val (27648 * t + 6074) (13824 * t + 3037),
    s_val (13824 * t + 3037) (41472 * t + 9112),
    s_val (41472 * t + 9112) (20736 * t + 4556),
    s_val (20736 * t + 4556) (10368 * t + 2278),
    s_val (10368 * t + 2278) (5184 * t + 1139)]
  omega
lemma desc_1831 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1831) < 8192 * t + 1831 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1831) (24576 * t + 5494),
    s_val (24576 * t + 5494) (12288 * t + 2747),
    s_val (12288 * t + 2747) (36864 * t + 8242),
    s_val (36864 * t + 8242) (18432 * t + 4121),
    s_val (18432 * t + 4121) (55296 * t + 12364),
    s_val (55296 * t + 12364) (27648 * t + 6182),
    s_val (27648 * t + 6182) (13824 * t + 3091),
    s_val (13824 * t + 3091) (41472 * t + 9274),
    s_val (41472 * t + 9274) (20736 * t + 4637),
    s_val (20736 * t + 4637) (62208 * t + 13912),
    s_val (62208 * t + 13912) (31104 * t + 6956),
    s_val (31104 * t + 6956) (15552 * t + 3478),
    s_val (15552 * t + 3478) (7776 * t + 1739)]
  omega
lemma desc_1927 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1927) < 8192 * t + 1927 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1927) (24576 * t + 5782),
    s_val (24576 * t + 5782) (12288 * t + 2891),
    s_val (12288 * t + 2891) (36864 * t + 8674),
    s_val (36864 * t + 8674) (18432 * t + 4337),
    s_val (18432 * t + 4337) (55296 * t + 13012),
    s_val (55296 * t + 13012) (27648 * t + 6506),
    s_val (27648 * t + 6506) (13824 * t + 3253),
    s_val (13824 * t + 3253) (41472 * t + 9760),
    s_val (41472 * t + 9760) (20736 * t + 4880),
    s_val (20736 * t + 4880) (10368 * t + 2440),
    s_val (10368 * t + 2440) (5184 * t + 1220)]
  omega
lemma desc_1991 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1991) < 8192 * t + 1991 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1991) (24576 * t + 5974),
    s_val (24576 * t + 5974) (12288 * t + 2987),
    s_val (12288 * t + 2987) (36864 * t + 8962),
    s_val (36864 * t + 8962) (18432 * t + 4481),
    s_val (18432 * t + 4481) (55296 * t + 13444),
    s_val (55296 * t + 13444) (27648 * t + 6722),
    s_val (27648 * t + 6722) (13824 * t + 3361),
    s_val (13824 * t + 3361) (41472 * t + 10084),
    s_val (41472 * t + 10084) (20736 * t + 5042),
    s_val (20736 * t + 5042) (10368 * t + 2521),
    s_val (10368 * t + 2521) (31104 * t + 7564),
    s_val (31104 * t + 7564) (15552 * t + 3782),
    s_val (15552 * t + 3782) (7776 * t + 1891)]
  omega
lemma desc_2023 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2023) < 8192 * t + 2023 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2023) (24576 * t + 6070),
    s_val (24576 * t + 6070) (12288 * t + 3035),
    s_val (12288 * t + 3035) (36864 * t + 9106),
    s_val (36864 * t + 9106) (18432 * t + 4553),
    s_val (18432 * t + 4553) (55296 * t + 13660),
    s_val (55296 * t + 13660) (27648 * t + 6830),
    s_val (27648 * t + 6830) (13824 * t + 3415),
    s_val (13824 * t + 3415) (41472 * t + 10246),
    s_val (41472 * t + 10246) (20736 * t + 5123),
    s_val (20736 * t + 5123) (62208 * t + 15370),
    s_val (62208 * t + 15370) (31104 * t + 7685),
    s_val (31104 * t + 7685) (93312 * t + 23056),
    s_val (93312 * t + 23056) (46656 * t + 11528),
    s_val (46656 * t + 11528) (23328 * t + 5764),
    s_val (23328 * t + 5764) (11664 * t + 2882),
    s_val (11664 * t + 2882) (5832 * t + 1441)]
  omega
lemma desc_2055 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2055) < 8192 * t + 2055 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2055) (24576 * t + 6166),
    s_val (24576 * t + 6166) (12288 * t + 3083),
    s_val (12288 * t + 3083) (36864 * t + 9250),
    s_val (36864 * t + 9250) (18432 * t + 4625),
    s_val (18432 * t + 4625) (55296 * t + 13876),
    s_val (55296 * t + 13876) (27648 * t + 6938),
    s_val (27648 * t + 6938) (13824 * t + 3469),
    s_val (13824 * t + 3469) (41472 * t + 10408),
    s_val (41472 * t + 10408) (20736 * t + 5204),
    s_val (20736 * t + 5204) (10368 * t + 2602),
    s_val (10368 * t + 2602) (5184 * t + 1301)]
  omega
lemma desc_2087 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2087) < 8192 * t + 2087 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2087) (24576 * t + 6262),
    s_val (24576 * t + 6262) (12288 * t + 3131),
    s_val (12288 * t + 3131) (36864 * t + 9394),
    s_val (36864 * t + 9394) (18432 * t + 4697),
    s_val (18432 * t + 4697) (55296 * t + 14092),
    s_val (55296 * t + 14092) (27648 * t + 7046),
    s_val (27648 * t + 7046) (13824 * t + 3523),
    s_val (13824 * t + 3523) (41472 * t + 10570),
    s_val (41472 * t + 10570) (20736 * t + 5285),
    s_val (20736 * t + 5285) (62208 * t + 15856),
    s_val (62208 * t + 15856) (31104 * t + 7928),
    s_val (31104 * t + 7928) (15552 * t + 3964),
    s_val (15552 * t + 3964) (7776 * t + 1982)]
  omega
lemma desc_2183 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2183) < 8192 * t + 2183 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2183) (24576 * t + 6550),
    s_val (24576 * t + 6550) (12288 * t + 3275),
    s_val (12288 * t + 3275) (36864 * t + 9826),
    s_val (36864 * t + 9826) (18432 * t + 4913),
    s_val (18432 * t + 4913) (55296 * t + 14740),
    s_val (55296 * t + 14740) (27648 * t + 7370),
    s_val (27648 * t + 7370) (13824 * t + 3685),
    s_val (13824 * t + 3685) (41472 * t + 11056),
    s_val (41472 * t + 11056) (20736 * t + 5528),
    s_val (20736 * t + 5528) (10368 * t + 2764),
    s_val (10368 * t + 2764) (5184 * t + 1382)]
  omega
lemma desc_2247 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2247) < 8192 * t + 2247 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2247) (24576 * t + 6742),
    s_val (24576 * t + 6742) (12288 * t + 3371),
    s_val (12288 * t + 3371) (36864 * t + 10114),
    s_val (36864 * t + 10114) (18432 * t + 5057),
    s_val (18432 * t + 5057) (55296 * t + 15172),
    s_val (55296 * t + 15172) (27648 * t + 7586),
    s_val (27648 * t + 7586) (13824 * t + 3793),
    s_val (13824 * t + 3793) (41472 * t + 11380),
    s_val (41472 * t + 11380) (20736 * t + 5690),
    s_val (20736 * t + 5690) (10368 * t + 2845),
    s_val (10368 * t + 2845) (31104 * t + 8536),
    s_val (31104 * t + 8536) (15552 * t + 4268),
    s_val (15552 * t + 4268) (7776 * t + 2134)]
  omega
lemma desc_2311 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2311) < 8192 * t + 2311 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2311) (24576 * t + 6934),
    s_val (24576 * t + 6934) (12288 * t + 3467),
    s_val (12288 * t + 3467) (36864 * t + 10402),
    s_val (36864 * t + 10402) (18432 * t + 5201),
    s_val (18432 * t + 5201) (55296 * t + 15604),
    s_val (55296 * t + 15604) (27648 * t + 7802),
    s_val (27648 * t + 7802) (13824 * t + 3901),
    s_val (13824 * t + 3901) (41472 * t + 11704),
    s_val (41472 * t + 11704) (20736 * t + 5852),
    s_val (20736 * t + 5852) (10368 * t + 2926),
    s_val (10368 * t + 2926) (5184 * t + 1463)]
  omega
lemma desc_2343 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2343) < 8192 * t + 2343 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2343) (24576 * t + 7030),
    s_val (24576 * t + 7030) (12288 * t + 3515),
    s_val (12288 * t + 3515) (36864 * t + 10546),
    s_val (36864 * t + 10546) (18432 * t + 5273),
    s_val (18432 * t + 5273) (55296 * t + 15820),
    s_val (55296 * t + 15820) (27648 * t + 7910),
    s_val (27648 * t + 7910) (13824 * t + 3955),
    s_val (13824 * t + 3955) (41472 * t + 11866),
    s_val (41472 * t + 11866) (20736 * t + 5933),
    s_val (20736 * t + 5933) (62208 * t + 17800),
    s_val (62208 * t + 17800) (31104 * t + 8900),
    s_val (31104 * t + 8900) (15552 * t + 4450),
    s_val (15552 * t + 4450) (7776 * t + 2225)]
  omega
lemma desc_2439 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2439) < 8192 * t + 2439 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2439) (24576 * t + 7318),
    s_val (24576 * t + 7318) (12288 * t + 3659),
    s_val (12288 * t + 3659) (36864 * t + 10978),
    s_val (36864 * t + 10978) (18432 * t + 5489),
    s_val (18432 * t + 5489) (55296 * t + 16468),
    s_val (55296 * t + 16468) (27648 * t + 8234),
    s_val (27648 * t + 8234) (13824 * t + 4117),
    s_val (13824 * t + 4117) (41472 * t + 12352),
    s_val (41472 * t + 12352) (20736 * t + 6176),
    s_val (20736 * t + 6176) (10368 * t + 3088),
    s_val (10368 * t + 3088) (5184 * t + 1544)]
  omega
lemma desc_2471 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2471) < 8192 * t + 2471 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2471) (24576 * t + 7414),
    s_val (24576 * t + 7414) (12288 * t + 3707),
    s_val (12288 * t + 3707) (36864 * t + 11122),
    s_val (36864 * t + 11122) (18432 * t + 5561),
    s_val (18432 * t + 5561) (55296 * t + 16684),
    s_val (55296 * t + 16684) (27648 * t + 8342),
    s_val (27648 * t + 8342) (13824 * t + 4171),
    s_val (13824 * t + 4171) (41472 * t + 12514),
    s_val (41472 * t + 12514) (20736 * t + 6257),
    s_val (20736 * t + 6257) (62208 * t + 18772),
    s_val (62208 * t + 18772) (31104 * t + 9386),
    s_val (31104 * t + 9386) (15552 * t + 4693),
    s_val (15552 * t + 4693) (46656 * t + 14080),
    s_val (46656 * t + 14080) (23328 * t + 7040),
    s_val (23328 * t + 7040) (11664 * t + 3520),
    s_val (11664 * t + 3520) (5832 * t + 1760)]
  omega
lemma desc_2503 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2503) < 8192 * t + 2503 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2503) (24576 * t + 7510),
    s_val (24576 * t + 7510) (12288 * t + 3755),
    s_val (12288 * t + 3755) (36864 * t + 11266),
    s_val (36864 * t + 11266) (18432 * t + 5633),
    s_val (18432 * t + 5633) (55296 * t + 16900),
    s_val (55296 * t + 16900) (27648 * t + 8450),
    s_val (27648 * t + 8450) (13824 * t + 4225),
    s_val (13824 * t + 4225) (41472 * t + 12676),
    s_val (41472 * t + 12676) (20736 * t + 6338),
    s_val (20736 * t + 6338) (10368 * t + 3169),
    s_val (10368 * t + 3169) (31104 * t + 9508),
    s_val (31104 * t + 9508) (15552 * t + 4754),
    s_val (15552 * t + 4754) (7776 * t + 2377)]
  omega
lemma desc_2567 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2567) < 8192 * t + 2567 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2567) (24576 * t + 7702),
    s_val (24576 * t + 7702) (12288 * t + 3851),
    s_val (12288 * t + 3851) (36864 * t + 11554),
    s_val (36864 * t + 11554) (18432 * t + 5777),
    s_val (18432 * t + 5777) (55296 * t + 17332),
    s_val (55296 * t + 17332) (27648 * t + 8666),
    s_val (27648 * t + 8666) (13824 * t + 4333),
    s_val (13824 * t + 4333) (41472 * t + 13000),
    s_val (41472 * t + 13000) (20736 * t + 6500),
    s_val (20736 * t + 6500) (10368 * t + 3250),
    s_val (10368 * t + 3250) (5184 * t + 1625)]
  omega
lemma desc_2599 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2599) < 8192 * t + 2599 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2599) (24576 * t + 7798),
    s_val (24576 * t + 7798) (12288 * t + 3899),
    s_val (12288 * t + 3899) (36864 * t + 11698),
    s_val (36864 * t + 11698) (18432 * t + 5849),
    s_val (18432 * t + 5849) (55296 * t + 17548),
    s_val (55296 * t + 17548) (27648 * t + 8774),
    s_val (27648 * t + 8774) (13824 * t + 4387),
    s_val (13824 * t + 4387) (41472 * t + 13162),
    s_val (41472 * t + 13162) (20736 * t + 6581),
    s_val (20736 * t + 6581) (62208 * t + 19744),
    s_val (62208 * t + 19744) (31104 * t + 9872),
    s_val (31104 * t + 9872) (15552 * t + 4936),
    s_val (15552 * t + 4936) (7776 * t + 2468)]
  omega
lemma desc_2631 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2631) < 8192 * t + 2631 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2631) (24576 * t + 7894),
    s_val (24576 * t + 7894) (12288 * t + 3947),
    s_val (12288 * t + 3947) (36864 * t + 11842),
    s_val (36864 * t + 11842) (18432 * t + 5921),
    s_val (18432 * t + 5921) (55296 * t + 17764),
    s_val (55296 * t + 17764) (27648 * t + 8882),
    s_val (27648 * t + 8882) (13824 * t + 4441),
    s_val (13824 * t + 4441) (41472 * t + 13324),
    s_val (41472 * t + 13324) (20736 * t + 6662),
    s_val (20736 * t + 6662) (10368 * t + 3331),
    s_val (10368 * t + 3331) (31104 * t + 9994),
    s_val (31104 * t + 9994) (15552 * t + 4997),
    s_val (15552 * t + 4997) (46656 * t + 14992),
    s_val (46656 * t + 14992) (23328 * t + 7496),
    s_val (23328 * t + 7496) (11664 * t + 3748),
    s_val (11664 * t + 3748) (5832 * t + 1874)]
  omega
lemma desc_2663 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2663) < 8192 * t + 2663 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2663) (24576 * t + 7990),
    s_val (24576 * t + 7990) (12288 * t + 3995),
    s_val (12288 * t + 3995) (36864 * t + 11986),
    s_val (36864 * t + 11986) (18432 * t + 5993),
    s_val (18432 * t + 5993) (55296 * t + 17980),
    s_val (55296 * t + 17980) (27648 * t + 8990),
    s_val (27648 * t + 8990) (13824 * t + 4495),
    s_val (13824 * t + 4495) (41472 * t + 13486),
    s_val (41472 * t + 13486) (20736 * t + 6743),
    s_val (20736 * t + 6743) (62208 * t + 20230),
    s_val (62208 * t + 20230) (31104 * t + 10115),
    s_val (31104 * t + 10115) (93312 * t + 30346),
    s_val (93312 * t + 30346) (46656 * t + 15173),
    s_val (46656 * t + 15173) (139968 * t + 45520),
    s_val (139968 * t + 45520) (69984 * t + 22760),
    s_val (69984 * t + 22760) (34992 * t + 11380),
    s_val (34992 * t + 11380) (17496 * t + 5690),
    s_val (17496 * t + 5690) (8748 * t + 2845),
    s_val (8748 * t + 2845) (26244 * t + 8536),
    s_val (26244 * t + 8536) (13122 * t + 4268),
    s_val (13122 * t + 4268) (6561 * t + 2134)]
  omega
lemma desc_2695 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2695) < 8192 * t + 2695 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2695) (24576 * t + 8086),
    s_val (24576 * t + 8086) (12288 * t + 4043),
    s_val (12288 * t + 4043) (36864 * t + 12130),
    s_val (36864 * t + 12130) (18432 * t + 6065),
    s_val (18432 * t + 6065) (55296 * t + 18196),
    s_val (55296 * t + 18196) (27648 * t + 9098),
    s_val (27648 * t + 9098) (13824 * t + 4549),
    s_val (13824 * t + 4549) (41472 * t + 13648),
    s_val (41472 * t + 13648) (20736 * t + 6824),
    s_val (20736 * t + 6824) (10368 * t + 3412),
    s_val (10368 * t + 3412) (5184 * t + 1706)]
  omega
lemma desc_2759 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2759) < 8192 * t + 2759 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2759) (24576 * t + 8278),
    s_val (24576 * t + 8278) (12288 * t + 4139),
    s_val (12288 * t + 4139) (36864 * t + 12418),
    s_val (36864 * t + 12418) (18432 * t + 6209),
    s_val (18432 * t + 6209) (55296 * t + 18628),
    s_val (55296 * t + 18628) (27648 * t + 9314),
    s_val (27648 * t + 9314) (13824 * t + 4657),
    s_val (13824 * t + 4657) (41472 * t + 13972),
    s_val (41472 * t + 13972) (20736 * t + 6986),
    s_val (20736 * t + 6986) (10368 * t + 3493),
    s_val (10368 * t + 3493) (31104 * t + 10480),
    s_val (31104 * t + 10480) (15552 * t + 5240),
    s_val (15552 * t + 5240) (7776 * t + 2620)]
  omega
lemma desc_2823 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2823) < 8192 * t + 2823 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2823) (24576 * t + 8470),
    s_val (24576 * t + 8470) (12288 * t + 4235),
    s_val (12288 * t + 4235) (36864 * t + 12706),
    s_val (36864 * t + 12706) (18432 * t + 6353),
    s_val (18432 * t + 6353) (55296 * t + 19060),
    s_val (55296 * t + 19060) (27648 * t + 9530),
    s_val (27648 * t + 9530) (13824 * t + 4765),
    s_val (13824 * t + 4765) (41472 * t + 14296),
    s_val (41472 * t + 14296) (20736 * t + 7148),
    s_val (20736 * t + 7148) (10368 * t + 3574),
    s_val (10368 * t + 3574) (5184 * t + 1787)]
  omega
lemma desc_2855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2855) < 8192 * t + 2855 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2855) (24576 * t + 8566),
    s_val (24576 * t + 8566) (12288 * t + 4283),
    s_val (12288 * t + 4283) (36864 * t + 12850),
    s_val (36864 * t + 12850) (18432 * t + 6425),
    s_val (18432 * t + 6425) (55296 * t + 19276),
    s_val (55296 * t + 19276) (27648 * t + 9638),
    s_val (27648 * t + 9638) (13824 * t + 4819),
    s_val (13824 * t + 4819) (41472 * t + 14458),
    s_val (41472 * t + 14458) (20736 * t + 7229),
    s_val (20736 * t + 7229) (62208 * t + 21688),
    s_val (62208 * t + 21688) (31104 * t + 10844),
    s_val (31104 * t + 10844) (15552 * t + 5422),
    s_val (15552 * t + 5422) (7776 * t + 2711)]
  omega
lemma desc_2951 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2951) < 8192 * t + 2951 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2951) (24576 * t + 8854),
    s_val (24576 * t + 8854) (12288 * t + 4427),
    s_val (12288 * t + 4427) (36864 * t + 13282),
    s_val (36864 * t + 13282) (18432 * t + 6641),
    s_val (18432 * t + 6641) (55296 * t + 19924),
    s_val (55296 * t + 19924) (27648 * t + 9962),
    s_val (27648 * t + 9962) (13824 * t + 4981),
    s_val (13824 * t + 4981) (41472 * t + 14944),
    s_val (41472 * t + 14944) (20736 * t + 7472),
    s_val (20736 * t + 7472) (10368 * t + 3736),
    s_val (10368 * t + 3736) (5184 * t + 1868)]
  omega
lemma desc_3015 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3015) < 8192 * t + 3015 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3015) (24576 * t + 9046),
    s_val (24576 * t + 9046) (12288 * t + 4523),
    s_val (12288 * t + 4523) (36864 * t + 13570),
    s_val (36864 * t + 13570) (18432 * t + 6785),
    s_val (18432 * t + 6785) (55296 * t + 20356),
    s_val (55296 * t + 20356) (27648 * t + 10178),
    s_val (27648 * t + 10178) (13824 * t + 5089),
    s_val (13824 * t + 5089) (41472 * t + 15268),
    s_val (41472 * t + 15268) (20736 * t + 7634),
    s_val (20736 * t + 7634) (10368 * t + 3817),
    s_val (10368 * t + 3817) (31104 * t + 11452),
    s_val (31104 * t + 11452) (15552 * t + 5726),
    s_val (15552 * t + 5726) (7776 * t + 2863)]
  omega
lemma desc_3047 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3047) < 8192 * t + 3047 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3047) (24576 * t + 9142),
    s_val (24576 * t + 9142) (12288 * t + 4571),
    s_val (12288 * t + 4571) (36864 * t + 13714),
    s_val (36864 * t + 13714) (18432 * t + 6857),
    s_val (18432 * t + 6857) (55296 * t + 20572),
    s_val (55296 * t + 20572) (27648 * t + 10286),
    s_val (27648 * t + 10286) (13824 * t + 5143),
    s_val (13824 * t + 5143) (41472 * t + 15430),
    s_val (41472 * t + 15430) (20736 * t + 7715),
    s_val (20736 * t + 7715) (62208 * t + 23146),
    s_val (62208 * t + 23146) (31104 * t + 11573),
    s_val (31104 * t + 11573) (93312 * t + 34720),
    s_val (93312 * t + 34720) (46656 * t + 17360),
    s_val (46656 * t + 17360) (23328 * t + 8680),
    s_val (23328 * t + 8680) (11664 * t + 4340),
    s_val (11664 * t + 4340) (5832 * t + 2170)]
  omega
lemma desc_3079 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3079) < 8192 * t + 3079 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3079) (24576 * t + 9238),
    s_val (24576 * t + 9238) (12288 * t + 4619),
    s_val (12288 * t + 4619) (36864 * t + 13858),
    s_val (36864 * t + 13858) (18432 * t + 6929),
    s_val (18432 * t + 6929) (55296 * t + 20788),
    s_val (55296 * t + 20788) (27648 * t + 10394),
    s_val (27648 * t + 10394) (13824 * t + 5197),
    s_val (13824 * t + 5197) (41472 * t + 15592),
    s_val (41472 * t + 15592) (20736 * t + 7796),
    s_val (20736 * t + 7796) (10368 * t + 3898),
    s_val (10368 * t + 3898) (5184 * t + 1949)]
  omega
lemma desc_3111 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3111) < 8192 * t + 3111 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3111) (24576 * t + 9334),
    s_val (24576 * t + 9334) (12288 * t + 4667),
    s_val (12288 * t + 4667) (36864 * t + 14002),
    s_val (36864 * t + 14002) (18432 * t + 7001),
    s_val (18432 * t + 7001) (55296 * t + 21004),
    s_val (55296 * t + 21004) (27648 * t + 10502),
    s_val (27648 * t + 10502) (13824 * t + 5251),
    s_val (13824 * t + 5251) (41472 * t + 15754),
    s_val (41472 * t + 15754) (20736 * t + 7877),
    s_val (20736 * t + 7877) (62208 * t + 23632),
    s_val (62208 * t + 23632) (31104 * t + 11816),
    s_val (31104 * t + 11816) (15552 * t + 5908),
    s_val (15552 * t + 5908) (7776 * t + 2954)]
  omega
lemma desc_3143 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3143) < 8192 * t + 3143 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3143) (24576 * t + 9430),
    s_val (24576 * t + 9430) (12288 * t + 4715),
    s_val (12288 * t + 4715) (36864 * t + 14146),
    s_val (36864 * t + 14146) (18432 * t + 7073),
    s_val (18432 * t + 7073) (55296 * t + 21220),
    s_val (55296 * t + 21220) (27648 * t + 10610),
    s_val (27648 * t + 10610) (13824 * t + 5305),
    s_val (13824 * t + 5305) (41472 * t + 15916),
    s_val (41472 * t + 15916) (20736 * t + 7958),
    s_val (20736 * t + 7958) (10368 * t + 3979),
    s_val (10368 * t + 3979) (31104 * t + 11938),
    s_val (31104 * t + 11938) (15552 * t + 5969),
    s_val (15552 * t + 5969) (46656 * t + 17908),
    s_val (46656 * t + 17908) (23328 * t + 8954),
    s_val (23328 * t + 8954) (11664 * t + 4477),
    s_val (11664 * t + 4477) (34992 * t + 13432),
    s_val (34992 * t + 13432) (17496 * t + 6716),
    s_val (17496 * t + 6716) (8748 * t + 3358),
    s_val (8748 * t + 3358) (4374 * t + 1679)]
  omega
lemma desc_3207 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3207) < 8192 * t + 3207 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3207) (24576 * t + 9622),
    s_val (24576 * t + 9622) (12288 * t + 4811),
    s_val (12288 * t + 4811) (36864 * t + 14434),
    s_val (36864 * t + 14434) (18432 * t + 7217),
    s_val (18432 * t + 7217) (55296 * t + 21652),
    s_val (55296 * t + 21652) (27648 * t + 10826),
    s_val (27648 * t + 10826) (13824 * t + 5413),
    s_val (13824 * t + 5413) (41472 * t + 16240),
    s_val (41472 * t + 16240) (20736 * t + 8120),
    s_val (20736 * t + 8120) (10368 * t + 4060),
    s_val (10368 * t + 4060) (5184 * t + 2030)]
  omega
lemma desc_3271 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3271) < 8192 * t + 3271 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3271) (24576 * t + 9814),
    s_val (24576 * t + 9814) (12288 * t + 4907),
    s_val (12288 * t + 4907) (36864 * t + 14722),
    s_val (36864 * t + 14722) (18432 * t + 7361),
    s_val (18432 * t + 7361) (55296 * t + 22084),
    s_val (55296 * t + 22084) (27648 * t + 11042),
    s_val (27648 * t + 11042) (13824 * t + 5521),
    s_val (13824 * t + 5521) (41472 * t + 16564),
    s_val (41472 * t + 16564) (20736 * t + 8282),
    s_val (20736 * t + 8282) (10368 * t + 4141),
    s_val (10368 * t + 4141) (31104 * t + 12424),
    s_val (31104 * t + 12424) (15552 * t + 6212),
    s_val (15552 * t + 6212) (7776 * t + 3106)]
  omega
lemma desc_3335 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3335) < 8192 * t + 3335 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3335) (24576 * t + 10006),
    s_val (24576 * t + 10006) (12288 * t + 5003),
    s_val (12288 * t + 5003) (36864 * t + 15010),
    s_val (36864 * t + 15010) (18432 * t + 7505),
    s_val (18432 * t + 7505) (55296 * t + 22516),
    s_val (55296 * t + 22516) (27648 * t + 11258),
    s_val (27648 * t + 11258) (13824 * t + 5629),
    s_val (13824 * t + 5629) (41472 * t + 16888),
    s_val (41472 * t + 16888) (20736 * t + 8444),
    s_val (20736 * t + 8444) (10368 * t + 4222),
    s_val (10368 * t + 4222) (5184 * t + 2111)]
  omega
lemma desc_3367 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3367) < 8192 * t + 3367 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3367) (24576 * t + 10102),
    s_val (24576 * t + 10102) (12288 * t + 5051),
    s_val (12288 * t + 5051) (36864 * t + 15154),
    s_val (36864 * t + 15154) (18432 * t + 7577),
    s_val (18432 * t + 7577) (55296 * t + 22732),
    s_val (55296 * t + 22732) (27648 * t + 11366),
    s_val (27648 * t + 11366) (13824 * t + 5683),
    s_val (13824 * t + 5683) (41472 * t + 17050),
    s_val (41472 * t + 17050) (20736 * t + 8525),
    s_val (20736 * t + 8525) (62208 * t + 25576),
    s_val (62208 * t + 25576) (31104 * t + 12788),
    s_val (31104 * t + 12788) (15552 * t + 6394),
    s_val (15552 * t + 6394) (7776 * t + 3197)]
  omega
lemma desc_3463 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3463) < 8192 * t + 3463 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3463) (24576 * t + 10390),
    s_val (24576 * t + 10390) (12288 * t + 5195),
    s_val (12288 * t + 5195) (36864 * t + 15586),
    s_val (36864 * t + 15586) (18432 * t + 7793),
    s_val (18432 * t + 7793) (55296 * t + 23380),
    s_val (55296 * t + 23380) (27648 * t + 11690),
    s_val (27648 * t + 11690) (13824 * t + 5845),
    s_val (13824 * t + 5845) (41472 * t + 17536),
    s_val (41472 * t + 17536) (20736 * t + 8768),
    s_val (20736 * t + 8768) (10368 * t + 4384),
    s_val (10368 * t + 4384) (5184 * t + 2192)]
  omega
lemma desc_3495 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3495) < 8192 * t + 3495 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3495) (24576 * t + 10486),
    s_val (24576 * t + 10486) (12288 * t + 5243),
    s_val (12288 * t + 5243) (36864 * t + 15730),
    s_val (36864 * t + 15730) (18432 * t + 7865),
    s_val (18432 * t + 7865) (55296 * t + 23596),
    s_val (55296 * t + 23596) (27648 * t + 11798),
    s_val (27648 * t + 11798) (13824 * t + 5899),
    s_val (13824 * t + 5899) (41472 * t + 17698),
    s_val (41472 * t + 17698) (20736 * t + 8849),
    s_val (20736 * t + 8849) (62208 * t + 26548),
    s_val (62208 * t + 26548) (31104 * t + 13274),
    s_val (31104 * t + 13274) (15552 * t + 6637),
    s_val (15552 * t + 6637) (46656 * t + 19912),
    s_val (46656 * t + 19912) (23328 * t + 9956),
    s_val (23328 * t + 9956) (11664 * t + 4978),
    s_val (11664 * t + 4978) (5832 * t + 2489)]
  omega
lemma desc_3527 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3527) < 8192 * t + 3527 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3527) (24576 * t + 10582),
    s_val (24576 * t + 10582) (12288 * t + 5291),
    s_val (12288 * t + 5291) (36864 * t + 15874),
    s_val (36864 * t + 15874) (18432 * t + 7937),
    s_val (18432 * t + 7937) (55296 * t + 23812),
    s_val (55296 * t + 23812) (27648 * t + 11906),
    s_val (27648 * t + 11906) (13824 * t + 5953),
    s_val (13824 * t + 5953) (41472 * t + 17860),
    s_val (41472 * t + 17860) (20736 * t + 8930),
    s_val (20736 * t + 8930) (10368 * t + 4465),
    s_val (10368 * t + 4465) (31104 * t + 13396),
    s_val (31104 * t + 13396) (15552 * t + 6698),
    s_val (15552 * t + 6698) (7776 * t + 3349)]
  omega
lemma desc_3559 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3559) < 8192 * t + 3559 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3559) (24576 * t + 10678),
    s_val (24576 * t + 10678) (12288 * t + 5339),
    s_val (12288 * t + 5339) (36864 * t + 16018),
    s_val (36864 * t + 16018) (18432 * t + 8009),
    s_val (18432 * t + 8009) (55296 * t + 24028),
    s_val (55296 * t + 24028) (27648 * t + 12014),
    s_val (27648 * t + 12014) (13824 * t + 6007),
    s_val (13824 * t + 6007) (41472 * t + 18022),
    s_val (41472 * t + 18022) (20736 * t + 9011),
    s_val (20736 * t + 9011) (62208 * t + 27034),
    s_val (62208 * t + 27034) (31104 * t + 13517),
    s_val (31104 * t + 13517) (93312 * t + 40552),
    s_val (93312 * t + 40552) (46656 * t + 20276),
    s_val (46656 * t + 20276) (23328 * t + 10138),
    s_val (23328 * t + 10138) (11664 * t + 5069),
    s_val (11664 * t + 5069) (34992 * t + 15208),
    s_val (34992 * t + 15208) (17496 * t + 7604),
    s_val (17496 * t + 7604) (8748 * t + 3802),
    s_val (8748 * t + 3802) (4374 * t + 1901)]
  omega
lemma desc_3591 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3591) < 8192 * t + 3591 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3591) (24576 * t + 10774),
    s_val (24576 * t + 10774) (12288 * t + 5387),
    s_val (12288 * t + 5387) (36864 * t + 16162),
    s_val (36864 * t + 16162) (18432 * t + 8081),
    s_val (18432 * t + 8081) (55296 * t + 24244),
    s_val (55296 * t + 24244) (27648 * t + 12122),
    s_val (27648 * t + 12122) (13824 * t + 6061),
    s_val (13824 * t + 6061) (41472 * t + 18184),
    s_val (41472 * t + 18184) (20736 * t + 9092),
    s_val (20736 * t + 9092) (10368 * t + 4546),
    s_val (10368 * t + 4546) (5184 * t + 2273)]
  omega
lemma desc_3623 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3623) < 8192 * t + 3623 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3623) (24576 * t + 10870),
    s_val (24576 * t + 10870) (12288 * t + 5435),
    s_val (12288 * t + 5435) (36864 * t + 16306),
    s_val (36864 * t + 16306) (18432 * t + 8153),
    s_val (18432 * t + 8153) (55296 * t + 24460),
    s_val (55296 * t + 24460) (27648 * t + 12230),
    s_val (27648 * t + 12230) (13824 * t + 6115),
    s_val (13824 * t + 6115) (41472 * t + 18346),
    s_val (41472 * t + 18346) (20736 * t + 9173),
    s_val (20736 * t + 9173) (62208 * t + 27520),
    s_val (62208 * t + 27520) (31104 * t + 13760),
    s_val (31104 * t + 13760) (15552 * t + 6880),
    s_val (15552 * t + 6880) (7776 * t + 3440)]
  omega
lemma desc_3655 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3655) < 8192 * t + 3655 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3655) (24576 * t + 10966),
    s_val (24576 * t + 10966) (12288 * t + 5483),
    s_val (12288 * t + 5483) (36864 * t + 16450),
    s_val (36864 * t + 16450) (18432 * t + 8225),
    s_val (18432 * t + 8225) (55296 * t + 24676),
    s_val (55296 * t + 24676) (27648 * t + 12338),
    s_val (27648 * t + 12338) (13824 * t + 6169),
    s_val (13824 * t + 6169) (41472 * t + 18508),
    s_val (41472 * t + 18508) (20736 * t + 9254),
    s_val (20736 * t + 9254) (10368 * t + 4627),
    s_val (10368 * t + 4627) (31104 * t + 13882),
    s_val (31104 * t + 13882) (15552 * t + 6941),
    s_val (15552 * t + 6941) (46656 * t + 20824),
    s_val (46656 * t + 20824) (23328 * t + 10412),
    s_val (23328 * t + 10412) (11664 * t + 5206),
    s_val (11664 * t + 5206) (5832 * t + 2603)]
  omega
lemma desc_3687 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3687) < 8192 * t + 3687 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3687) (24576 * t + 11062),
    s_val (24576 * t + 11062) (12288 * t + 5531),
    s_val (12288 * t + 5531) (36864 * t + 16594),
    s_val (36864 * t + 16594) (18432 * t + 8297),
    s_val (18432 * t + 8297) (55296 * t + 24892),
    s_val (55296 * t + 24892) (27648 * t + 12446),
    s_val (27648 * t + 12446) (13824 * t + 6223),
    s_val (13824 * t + 6223) (41472 * t + 18670),
    s_val (41472 * t + 18670) (20736 * t + 9335),
    s_val (20736 * t + 9335) (62208 * t + 28006),
    s_val (62208 * t + 28006) (31104 * t + 14003),
    s_val (31104 * t + 14003) (93312 * t + 42010),
    s_val (93312 * t + 42010) (46656 * t + 21005),
    s_val (46656 * t + 21005) (139968 * t + 63016),
    s_val (139968 * t + 63016) (69984 * t + 31508),
    s_val (69984 * t + 31508) (34992 * t + 15754),
    s_val (34992 * t + 15754) (17496 * t + 7877),
    s_val (17496 * t + 7877) (52488 * t + 23632),
    s_val (52488 * t + 23632) (26244 * t + 11816),
    s_val (26244 * t + 11816) (13122 * t + 5908),
    s_val (13122 * t + 5908) (6561 * t + 2954)]
  omega
lemma desc_3719 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3719) < 8192 * t + 3719 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3719) (24576 * t + 11158),
    s_val (24576 * t + 11158) (12288 * t + 5579),
    s_val (12288 * t + 5579) (36864 * t + 16738),
    s_val (36864 * t + 16738) (18432 * t + 8369),
    s_val (18432 * t + 8369) (55296 * t + 25108),
    s_val (55296 * t + 25108) (27648 * t + 12554),
    s_val (27648 * t + 12554) (13824 * t + 6277),
    s_val (13824 * t + 6277) (41472 * t + 18832),
    s_val (41472 * t + 18832) (20736 * t + 9416),
    s_val (20736 * t + 9416) (10368 * t + 4708),
    s_val (10368 * t + 4708) (5184 * t + 2354)]
  omega
lemma desc_3783 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3783) < 8192 * t + 3783 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3783) (24576 * t + 11350),
    s_val (24576 * t + 11350) (12288 * t + 5675),
    s_val (12288 * t + 5675) (36864 * t + 17026),
    s_val (36864 * t + 17026) (18432 * t + 8513),
    s_val (18432 * t + 8513) (55296 * t + 25540),
    s_val (55296 * t + 25540) (27648 * t + 12770),
    s_val (27648 * t + 12770) (13824 * t + 6385),
    s_val (13824 * t + 6385) (41472 * t + 19156),
    s_val (41472 * t + 19156) (20736 * t + 9578),
    s_val (20736 * t + 9578) (10368 * t + 4789),
    s_val (10368 * t + 4789) (31104 * t + 14368),
    s_val (31104 * t + 14368) (15552 * t + 7184),
    s_val (15552 * t + 7184) (7776 * t + 3592)]
  omega
lemma desc_3847 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3847) < 8192 * t + 3847 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3847) (24576 * t + 11542),
    s_val (24576 * t + 11542) (12288 * t + 5771),
    s_val (12288 * t + 5771) (36864 * t + 17314),
    s_val (36864 * t + 17314) (18432 * t + 8657),
    s_val (18432 * t + 8657) (55296 * t + 25972),
    s_val (55296 * t + 25972) (27648 * t + 12986),
    s_val (27648 * t + 12986) (13824 * t + 6493),
    s_val (13824 * t + 6493) (41472 * t + 19480),
    s_val (41472 * t + 19480) (20736 * t + 9740),
    s_val (20736 * t + 9740) (10368 * t + 4870),
    s_val (10368 * t + 4870) (5184 * t + 2435)]
  omega
lemma desc_3879 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3879) < 8192 * t + 3879 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3879) (24576 * t + 11638),
    s_val (24576 * t + 11638) (12288 * t + 5819),
    s_val (12288 * t + 5819) (36864 * t + 17458),
    s_val (36864 * t + 17458) (18432 * t + 8729),
    s_val (18432 * t + 8729) (55296 * t + 26188),
    s_val (55296 * t + 26188) (27648 * t + 13094),
    s_val (27648 * t + 13094) (13824 * t + 6547),
    s_val (13824 * t + 6547) (41472 * t + 19642),
    s_val (41472 * t + 19642) (20736 * t + 9821),
    s_val (20736 * t + 9821) (62208 * t + 29464),
    s_val (62208 * t + 29464) (31104 * t + 14732),
    s_val (31104 * t + 14732) (15552 * t + 7366),
    s_val (15552 * t + 7366) (7776 * t + 3683)]
  omega
lemma desc_3911 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3911) < 8192 * t + 3911 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3911) (24576 * t + 11734),
    s_val (24576 * t + 11734) (12288 * t + 5867),
    s_val (12288 * t + 5867) (36864 * t + 17602),
    s_val (36864 * t + 17602) (18432 * t + 8801),
    s_val (18432 * t + 8801) (55296 * t + 26404),
    s_val (55296 * t + 26404) (27648 * t + 13202),
    s_val (27648 * t + 13202) (13824 * t + 6601),
    s_val (13824 * t + 6601) (41472 * t + 19804),
    s_val (41472 * t + 19804) (20736 * t + 9902),
    s_val (20736 * t + 9902) (10368 * t + 4951),
    s_val (10368 * t + 4951) (31104 * t + 14854),
    s_val (31104 * t + 14854) (15552 * t + 7427),
    s_val (15552 * t + 7427) (46656 * t + 22282),
    s_val (46656 * t + 22282) (23328 * t + 11141),
    s_val (23328 * t + 11141) (69984 * t + 33424),
    s_val (69984 * t + 33424) (34992 * t + 16712),
    s_val (34992 * t + 16712) (17496 * t + 8356),
    s_val (17496 * t + 8356) (8748 * t + 4178),
    s_val (8748 * t + 4178) (4374 * t + 2089)]
  omega
lemma desc_3975 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3975) < 8192 * t + 3975 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3975) (24576 * t + 11926),
    s_val (24576 * t + 11926) (12288 * t + 5963),
    s_val (12288 * t + 5963) (36864 * t + 17890),
    s_val (36864 * t + 17890) (18432 * t + 8945),
    s_val (18432 * t + 8945) (55296 * t + 26836),
    s_val (55296 * t + 26836) (27648 * t + 13418),
    s_val (27648 * t + 13418) (13824 * t + 6709),
    s_val (13824 * t + 6709) (41472 * t + 20128),
    s_val (41472 * t + 20128) (20736 * t + 10064),
    s_val (20736 * t + 10064) (10368 * t + 5032),
    s_val (10368 * t + 5032) (5184 * t + 2516)]
  omega
lemma desc_4039 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4039) < 8192 * t + 4039 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4039) (24576 * t + 12118),
    s_val (24576 * t + 12118) (12288 * t + 6059),
    s_val (12288 * t + 6059) (36864 * t + 18178),
    s_val (36864 * t + 18178) (18432 * t + 9089),
    s_val (18432 * t + 9089) (55296 * t + 27268),
    s_val (55296 * t + 27268) (27648 * t + 13634),
    s_val (27648 * t + 13634) (13824 * t + 6817),
    s_val (13824 * t + 6817) (41472 * t + 20452),
    s_val (41472 * t + 20452) (20736 * t + 10226),
    s_val (20736 * t + 10226) (10368 * t + 5113),
    s_val (10368 * t + 5113) (31104 * t + 15340),
    s_val (31104 * t + 15340) (15552 * t + 7670),
    s_val (15552 * t + 7670) (7776 * t + 3835)]
  omega
lemma desc_4071 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4071) < 8192 * t + 4071 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4071) (24576 * t + 12214),
    s_val (24576 * t + 12214) (12288 * t + 6107),
    s_val (12288 * t + 6107) (36864 * t + 18322),
    s_val (36864 * t + 18322) (18432 * t + 9161),
    s_val (18432 * t + 9161) (55296 * t + 27484),
    s_val (55296 * t + 27484) (27648 * t + 13742),
    s_val (27648 * t + 13742) (13824 * t + 6871),
    s_val (13824 * t + 6871) (41472 * t + 20614),
    s_val (41472 * t + 20614) (20736 * t + 10307),
    s_val (20736 * t + 10307) (62208 * t + 30922),
    s_val (62208 * t + 30922) (31104 * t + 15461),
    s_val (31104 * t + 15461) (93312 * t + 46384),
    s_val (93312 * t + 46384) (46656 * t + 23192),
    s_val (46656 * t + 23192) (23328 * t + 11596),
    s_val (23328 * t + 11596) (11664 * t + 5798),
    s_val (11664 * t + 5798) (5832 * t + 2899)]
  omega
lemma desc_4103 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4103) < 8192 * t + 4103 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4103) (24576 * t + 12310),
    s_val (24576 * t + 12310) (12288 * t + 6155),
    s_val (12288 * t + 6155) (36864 * t + 18466),
    s_val (36864 * t + 18466) (18432 * t + 9233),
    s_val (18432 * t + 9233) (55296 * t + 27700),
    s_val (55296 * t + 27700) (27648 * t + 13850),
    s_val (27648 * t + 13850) (13824 * t + 6925),
    s_val (13824 * t + 6925) (41472 * t + 20776),
    s_val (41472 * t + 20776) (20736 * t + 10388),
    s_val (20736 * t + 10388) (10368 * t + 5194),
    s_val (10368 * t + 5194) (5184 * t + 2597)]
  omega
lemma desc_4135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4135) < 8192 * t + 4135 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4135) (24576 * t + 12406),
    s_val (24576 * t + 12406) (12288 * t + 6203),
    s_val (12288 * t + 6203) (36864 * t + 18610),
    s_val (36864 * t + 18610) (18432 * t + 9305),
    s_val (18432 * t + 9305) (55296 * t + 27916),
    s_val (55296 * t + 27916) (27648 * t + 13958),
    s_val (27648 * t + 13958) (13824 * t + 6979),
    s_val (13824 * t + 6979) (41472 * t + 20938),
    s_val (41472 * t + 20938) (20736 * t + 10469),
    s_val (20736 * t + 10469) (62208 * t + 31408),
    s_val (62208 * t + 31408) (31104 * t + 15704),
    s_val (31104 * t + 15704) (15552 * t + 7852),
    s_val (15552 * t + 7852) (7776 * t + 3926)]
  omega
lemma desc_4199 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4199) < 8192 * t + 4199 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4199) (24576 * t + 12598),
    s_val (24576 * t + 12598) (12288 * t + 6299),
    s_val (12288 * t + 6299) (36864 * t + 18898),
    s_val (36864 * t + 18898) (18432 * t + 9449),
    s_val (18432 * t + 9449) (55296 * t + 28348),
    s_val (55296 * t + 28348) (27648 * t + 14174),
    s_val (27648 * t + 14174) (13824 * t + 7087),
    s_val (13824 * t + 7087) (41472 * t + 21262),
    s_val (41472 * t + 21262) (20736 * t + 10631),
    s_val (20736 * t + 10631) (62208 * t + 31894),
    s_val (62208 * t + 31894) (31104 * t + 15947),
    s_val (31104 * t + 15947) (93312 * t + 47842),
    s_val (93312 * t + 47842) (46656 * t + 23921),
    s_val (46656 * t + 23921) (139968 * t + 71764),
    s_val (139968 * t + 71764) (69984 * t + 35882),
    s_val (69984 * t + 35882) (34992 * t + 17941),
    s_val (34992 * t + 17941) (104976 * t + 53824),
    s_val (104976 * t + 53824) (52488 * t + 26912),
    s_val (52488 * t + 26912) (26244 * t + 13456),
    s_val (26244 * t + 13456) (13122 * t + 6728),
    s_val (13122 * t + 6728) (6561 * t + 3364)]
  omega
lemma desc_4231 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4231) < 8192 * t + 4231 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4231) (24576 * t + 12694),
    s_val (24576 * t + 12694) (12288 * t + 6347),
    s_val (12288 * t + 6347) (36864 * t + 19042),
    s_val (36864 * t + 19042) (18432 * t + 9521),
    s_val (18432 * t + 9521) (55296 * t + 28564),
    s_val (55296 * t + 28564) (27648 * t + 14282),
    s_val (27648 * t + 14282) (13824 * t + 7141),
    s_val (13824 * t + 7141) (41472 * t + 21424),
    s_val (41472 * t + 21424) (20736 * t + 10712),
    s_val (20736 * t + 10712) (10368 * t + 5356),
    s_val (10368 * t + 5356) (5184 * t + 2678)]
  omega
lemma desc_4295 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4295) < 8192 * t + 4295 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4295) (24576 * t + 12886),
    s_val (24576 * t + 12886) (12288 * t + 6443),
    s_val (12288 * t + 6443) (36864 * t + 19330),
    s_val (36864 * t + 19330) (18432 * t + 9665),
    s_val (18432 * t + 9665) (55296 * t + 28996),
    s_val (55296 * t + 28996) (27648 * t + 14498),
    s_val (27648 * t + 14498) (13824 * t + 7249),
    s_val (13824 * t + 7249) (41472 * t + 21748),
    s_val (41472 * t + 21748) (20736 * t + 10874),
    s_val (20736 * t + 10874) (10368 * t + 5437),
    s_val (10368 * t + 5437) (31104 * t + 16312),
    s_val (31104 * t + 16312) (15552 * t + 8156),
    s_val (15552 * t + 8156) (7776 * t + 4078)]
  omega
lemma desc_4327 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4327) < 8192 * t + 4327 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4327) (24576 * t + 12982),
    s_val (24576 * t + 12982) (12288 * t + 6491),
    s_val (12288 * t + 6491) (36864 * t + 19474),
    s_val (36864 * t + 19474) (18432 * t + 9737),
    s_val (18432 * t + 9737) (55296 * t + 29212),
    s_val (55296 * t + 29212) (27648 * t + 14606),
    s_val (27648 * t + 14606) (13824 * t + 7303),
    s_val (13824 * t + 7303) (41472 * t + 21910),
    s_val (41472 * t + 21910) (20736 * t + 10955),
    s_val (20736 * t + 10955) (62208 * t + 32866),
    s_val (62208 * t + 32866) (31104 * t + 16433),
    s_val (31104 * t + 16433) (93312 * t + 49300),
    s_val (93312 * t + 49300) (46656 * t + 24650),
    s_val (46656 * t + 24650) (23328 * t + 12325),
    s_val (23328 * t + 12325) (69984 * t + 36976),
    s_val (69984 * t + 36976) (34992 * t + 18488),
    s_val (34992 * t + 18488) (17496 * t + 9244),
    s_val (17496 * t + 9244) (8748 * t + 4622),
    s_val (8748 * t + 4622) (4374 * t + 2311)]
  omega
lemma desc_4359 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4359) < 8192 * t + 4359 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4359) (24576 * t + 13078),
    s_val (24576 * t + 13078) (12288 * t + 6539),
    s_val (12288 * t + 6539) (36864 * t + 19618),
    s_val (36864 * t + 19618) (18432 * t + 9809),
    s_val (18432 * t + 9809) (55296 * t + 29428),
    s_val (55296 * t + 29428) (27648 * t + 14714),
    s_val (27648 * t + 14714) (13824 * t + 7357),
    s_val (13824 * t + 7357) (41472 * t + 22072),
    s_val (41472 * t + 22072) (20736 * t + 11036),
    s_val (20736 * t + 11036) (10368 * t + 5518),
    s_val (10368 * t + 5518) (5184 * t + 2759)]
  omega
lemma desc_4391 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4391) < 8192 * t + 4391 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4391) (24576 * t + 13174),
    s_val (24576 * t + 13174) (12288 * t + 6587),
    s_val (12288 * t + 6587) (36864 * t + 19762),
    s_val (36864 * t + 19762) (18432 * t + 9881),
    s_val (18432 * t + 9881) (55296 * t + 29644),
    s_val (55296 * t + 29644) (27648 * t + 14822),
    s_val (27648 * t + 14822) (13824 * t + 7411),
    s_val (13824 * t + 7411) (41472 * t + 22234),
    s_val (41472 * t + 22234) (20736 * t + 11117),
    s_val (20736 * t + 11117) (62208 * t + 33352),
    s_val (62208 * t + 33352) (31104 * t + 16676),
    s_val (31104 * t + 16676) (15552 * t + 8338),
    s_val (15552 * t + 8338) (7776 * t + 4169)]
  omega
lemma desc_4455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4455) < 8192 * t + 4455 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4455) (24576 * t + 13366),
    s_val (24576 * t + 13366) (12288 * t + 6683),
    s_val (12288 * t + 6683) (36864 * t + 20050),
    s_val (36864 * t + 20050) (18432 * t + 10025),
    s_val (18432 * t + 10025) (55296 * t + 30076),
    s_val (55296 * t + 30076) (27648 * t + 15038),
    s_val (27648 * t + 15038) (13824 * t + 7519),
    s_val (13824 * t + 7519) (41472 * t + 22558),
    s_val (41472 * t + 22558) (20736 * t + 11279),
    s_val (20736 * t + 11279) (62208 * t + 33838),
    s_val (62208 * t + 33838) (31104 * t + 16919),
    s_val (31104 * t + 16919) (93312 * t + 50758),
    s_val (93312 * t + 50758) (46656 * t + 25379),
    s_val (46656 * t + 25379) (139968 * t + 76138),
    s_val (139968 * t + 76138) (69984 * t + 38069),
    s_val (69984 * t + 38069) (209952 * t + 114208),
    s_val (209952 * t + 114208) (104976 * t + 57104),
    s_val (104976 * t + 57104) (52488 * t + 28552),
    s_val (52488 * t + 28552) (26244 * t + 14276),
    s_val (26244 * t + 14276) (13122 * t + 7138),
    s_val (13122 * t + 7138) (6561 * t + 3569)]
  omega
lemma desc_4487 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4487) < 8192 * t + 4487 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4487) (24576 * t + 13462),
    s_val (24576 * t + 13462) (12288 * t + 6731),
    s_val (12288 * t + 6731) (36864 * t + 20194),
    s_val (36864 * t + 20194) (18432 * t + 10097),
    s_val (18432 * t + 10097) (55296 * t + 30292),
    s_val (55296 * t + 30292) (27648 * t + 15146),
    s_val (27648 * t + 15146) (13824 * t + 7573),
    s_val (13824 * t + 7573) (41472 * t + 22720),
    s_val (41472 * t + 22720) (20736 * t + 11360),
    s_val (20736 * t + 11360) (10368 * t + 5680),
    s_val (10368 * t + 5680) (5184 * t + 2840)]
  omega
lemma desc_4519 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4519) < 8192 * t + 4519 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4519) (24576 * t + 13558),
    s_val (24576 * t + 13558) (12288 * t + 6779),
    s_val (12288 * t + 6779) (36864 * t + 20338),
    s_val (36864 * t + 20338) (18432 * t + 10169),
    s_val (18432 * t + 10169) (55296 * t + 30508),
    s_val (55296 * t + 30508) (27648 * t + 15254),
    s_val (27648 * t + 15254) (13824 * t + 7627),
    s_val (13824 * t + 7627) (41472 * t + 22882),
    s_val (41472 * t + 22882) (20736 * t + 11441),
    s_val (20736 * t + 11441) (62208 * t + 34324),
    s_val (62208 * t + 34324) (31104 * t + 17162),
    s_val (31104 * t + 17162) (15552 * t + 8581),
    s_val (15552 * t + 8581) (46656 * t + 25744),
    s_val (46656 * t + 25744) (23328 * t + 12872),
    s_val (23328 * t + 12872) (11664 * t + 6436),
    s_val (11664 * t + 6436) (5832 * t + 3218)]
  omega
lemma desc_4551 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4551) < 8192 * t + 4551 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4551) (24576 * t + 13654),
    s_val (24576 * t + 13654) (12288 * t + 6827),
    s_val (12288 * t + 6827) (36864 * t + 20482),
    s_val (36864 * t + 20482) (18432 * t + 10241),
    s_val (18432 * t + 10241) (55296 * t + 30724),
    s_val (55296 * t + 30724) (27648 * t + 15362),
    s_val (27648 * t + 15362) (13824 * t + 7681),
    s_val (13824 * t + 7681) (41472 * t + 23044),
    s_val (41472 * t + 23044) (20736 * t + 11522),
    s_val (20736 * t + 11522) (10368 * t + 5761),
    s_val (10368 * t + 5761) (31104 * t + 17284),
    s_val (31104 * t + 17284) (15552 * t + 8642),
    s_val (15552 * t + 8642) (7776 * t + 4321)]
  omega
lemma desc_4615 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4615) < 8192 * t + 4615 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4615) (24576 * t + 13846),
    s_val (24576 * t + 13846) (12288 * t + 6923),
    s_val (12288 * t + 6923) (36864 * t + 20770),
    s_val (36864 * t + 20770) (18432 * t + 10385),
    s_val (18432 * t + 10385) (55296 * t + 31156),
    s_val (55296 * t + 31156) (27648 * t + 15578),
    s_val (27648 * t + 15578) (13824 * t + 7789),
    s_val (13824 * t + 7789) (41472 * t + 23368),
    s_val (41472 * t + 23368) (20736 * t + 11684),
    s_val (20736 * t + 11684) (10368 * t + 5842),
    s_val (10368 * t + 5842) (5184 * t + 2921)]
  omega
lemma desc_4647 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4647) < 8192 * t + 4647 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4647) (24576 * t + 13942),
    s_val (24576 * t + 13942) (12288 * t + 6971),
    s_val (12288 * t + 6971) (36864 * t + 20914),
    s_val (36864 * t + 20914) (18432 * t + 10457),
    s_val (18432 * t + 10457) (55296 * t + 31372),
    s_val (55296 * t + 31372) (27648 * t + 15686),
    s_val (27648 * t + 15686) (13824 * t + 7843),
    s_val (13824 * t + 7843) (41472 * t + 23530),
    s_val (41472 * t + 23530) (20736 * t + 11765),
    s_val (20736 * t + 11765) (62208 * t + 35296),
    s_val (62208 * t + 35296) (31104 * t + 17648),
    s_val (31104 * t + 17648) (15552 * t + 8824),
    s_val (15552 * t + 8824) (7776 * t + 4412)]
  omega
lemma desc_4679 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4679) < 8192 * t + 4679 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4679) (24576 * t + 14038),
    s_val (24576 * t + 14038) (12288 * t + 7019),
    s_val (12288 * t + 7019) (36864 * t + 21058),
    s_val (36864 * t + 21058) (18432 * t + 10529),
    s_val (18432 * t + 10529) (55296 * t + 31588),
    s_val (55296 * t + 31588) (27648 * t + 15794),
    s_val (27648 * t + 15794) (13824 * t + 7897),
    s_val (13824 * t + 7897) (41472 * t + 23692),
    s_val (41472 * t + 23692) (20736 * t + 11846),
    s_val (20736 * t + 11846) (10368 * t + 5923),
    s_val (10368 * t + 5923) (31104 * t + 17770),
    s_val (31104 * t + 17770) (15552 * t + 8885),
    s_val (15552 * t + 8885) (46656 * t + 26656),
    s_val (46656 * t + 26656) (23328 * t + 13328),
    s_val (23328 * t + 13328) (11664 * t + 6664),
    s_val (11664 * t + 6664) (5832 * t + 3332)]
  omega
lemma desc_4711 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4711) < 8192 * t + 4711 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4711) (24576 * t + 14134),
    s_val (24576 * t + 14134) (12288 * t + 7067),
    s_val (12288 * t + 7067) (36864 * t + 21202),
    s_val (36864 * t + 21202) (18432 * t + 10601),
    s_val (18432 * t + 10601) (55296 * t + 31804),
    s_val (55296 * t + 31804) (27648 * t + 15902),
    s_val (27648 * t + 15902) (13824 * t + 7951),
    s_val (13824 * t + 7951) (41472 * t + 23854),
    s_val (41472 * t + 23854) (20736 * t + 11927),
    s_val (20736 * t + 11927) (62208 * t + 35782),
    s_val (62208 * t + 35782) (31104 * t + 17891),
    s_val (31104 * t + 17891) (93312 * t + 53674),
    s_val (93312 * t + 53674) (46656 * t + 26837),
    s_val (46656 * t + 26837) (139968 * t + 80512),
    s_val (139968 * t + 80512) (69984 * t + 40256),
    s_val (69984 * t + 40256) (34992 * t + 20128),
    s_val (34992 * t + 20128) (17496 * t + 10064),
    s_val (17496 * t + 10064) (8748 * t + 5032),
    s_val (8748 * t + 5032) (4374 * t + 2516)]
  omega
lemma desc_4743 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4743) < 8192 * t + 4743 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4743) (24576 * t + 14230),
    s_val (24576 * t + 14230) (12288 * t + 7115),
    s_val (12288 * t + 7115) (36864 * t + 21346),
    s_val (36864 * t + 21346) (18432 * t + 10673),
    s_val (18432 * t + 10673) (55296 * t + 32020),
    s_val (55296 * t + 32020) (27648 * t + 16010),
    s_val (27648 * t + 16010) (13824 * t + 8005),
    s_val (13824 * t + 8005) (41472 * t + 24016),
    s_val (41472 * t + 24016) (20736 * t + 12008),
    s_val (20736 * t + 12008) (10368 * t + 6004),
    s_val (10368 * t + 6004) (5184 * t + 3002)]
  omega
lemma desc_4807 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4807) < 8192 * t + 4807 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4807) (24576 * t + 14422),
    s_val (24576 * t + 14422) (12288 * t + 7211),
    s_val (12288 * t + 7211) (36864 * t + 21634),
    s_val (36864 * t + 21634) (18432 * t + 10817),
    s_val (18432 * t + 10817) (55296 * t + 32452),
    s_val (55296 * t + 32452) (27648 * t + 16226),
    s_val (27648 * t + 16226) (13824 * t + 8113),
    s_val (13824 * t + 8113) (41472 * t + 24340),
    s_val (41472 * t + 24340) (20736 * t + 12170),
    s_val (20736 * t + 12170) (10368 * t + 6085),
    s_val (10368 * t + 6085) (31104 * t + 18256),
    s_val (31104 * t + 18256) (15552 * t + 9128),
    s_val (15552 * t + 9128) (7776 * t + 4564)]
  omega
lemma desc_4871 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4871) < 8192 * t + 4871 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4871) (24576 * t + 14614),
    s_val (24576 * t + 14614) (12288 * t + 7307),
    s_val (12288 * t + 7307) (36864 * t + 21922),
    s_val (36864 * t + 21922) (18432 * t + 10961),
    s_val (18432 * t + 10961) (55296 * t + 32884),
    s_val (55296 * t + 32884) (27648 * t + 16442),
    s_val (27648 * t + 16442) (13824 * t + 8221),
    s_val (13824 * t + 8221) (41472 * t + 24664),
    s_val (41472 * t + 24664) (20736 * t + 12332),
    s_val (20736 * t + 12332) (10368 * t + 6166),
    s_val (10368 * t + 6166) (5184 * t + 3083)]
  omega
lemma desc_4903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4903) < 8192 * t + 4903 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4903) (24576 * t + 14710),
    s_val (24576 * t + 14710) (12288 * t + 7355),
    s_val (12288 * t + 7355) (36864 * t + 22066),
    s_val (36864 * t + 22066) (18432 * t + 11033),
    s_val (18432 * t + 11033) (55296 * t + 33100),
    s_val (55296 * t + 33100) (27648 * t + 16550),
    s_val (27648 * t + 16550) (13824 * t + 8275),
    s_val (13824 * t + 8275) (41472 * t + 24826),
    s_val (41472 * t + 24826) (20736 * t + 12413),
    s_val (20736 * t + 12413) (62208 * t + 37240),
    s_val (62208 * t + 37240) (31104 * t + 18620),
    s_val (31104 * t + 18620) (15552 * t + 9310),
    s_val (15552 * t + 9310) (7776 * t + 4655)]
  omega
lemma desc_4999 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4999) < 8192 * t + 4999 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4999) (24576 * t + 14998),
    s_val (24576 * t + 14998) (12288 * t + 7499),
    s_val (12288 * t + 7499) (36864 * t + 22498),
    s_val (36864 * t + 22498) (18432 * t + 11249),
    s_val (18432 * t + 11249) (55296 * t + 33748),
    s_val (55296 * t + 33748) (27648 * t + 16874),
    s_val (27648 * t + 16874) (13824 * t + 8437),
    s_val (13824 * t + 8437) (41472 * t + 25312),
    s_val (41472 * t + 25312) (20736 * t + 12656),
    s_val (20736 * t + 12656) (10368 * t + 6328),
    s_val (10368 * t + 6328) (5184 * t + 3164)]
  omega
lemma desc_5031 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5031) < 8192 * t + 5031 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5031) (24576 * t + 15094),
    s_val (24576 * t + 15094) (12288 * t + 7547),
    s_val (12288 * t + 7547) (36864 * t + 22642),
    s_val (36864 * t + 22642) (18432 * t + 11321),
    s_val (18432 * t + 11321) (55296 * t + 33964),
    s_val (55296 * t + 33964) (27648 * t + 16982),
    s_val (27648 * t + 16982) (13824 * t + 8491),
    s_val (13824 * t + 8491) (41472 * t + 25474),
    s_val (41472 * t + 25474) (20736 * t + 12737),
    s_val (20736 * t + 12737) (62208 * t + 38212),
    s_val (62208 * t + 38212) (31104 * t + 19106),
    s_val (31104 * t + 19106) (15552 * t + 9553),
    s_val (15552 * t + 9553) (46656 * t + 28660),
    s_val (46656 * t + 28660) (23328 * t + 14330),
    s_val (23328 * t + 14330) (11664 * t + 7165),
    s_val (11664 * t + 7165) (34992 * t + 21496),
    s_val (34992 * t + 21496) (17496 * t + 10748),
    s_val (17496 * t + 10748) (8748 * t + 5374),
    s_val (8748 * t + 5374) (4374 * t + 2687)]
  omega
lemma desc_5063 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5063) < 8192 * t + 5063 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5063) (24576 * t + 15190),
    s_val (24576 * t + 15190) (12288 * t + 7595),
    s_val (12288 * t + 7595) (36864 * t + 22786),
    s_val (36864 * t + 22786) (18432 * t + 11393),
    s_val (18432 * t + 11393) (55296 * t + 34180),
    s_val (55296 * t + 34180) (27648 * t + 17090),
    s_val (27648 * t + 17090) (13824 * t + 8545),
    s_val (13824 * t + 8545) (41472 * t + 25636),
    s_val (41472 * t + 25636) (20736 * t + 12818),
    s_val (20736 * t + 12818) (10368 * t + 6409),
    s_val (10368 * t + 6409) (31104 * t + 19228),
    s_val (31104 * t + 19228) (15552 * t + 9614),
    s_val (15552 * t + 9614) (7776 * t + 4807)]
  omega
lemma desc_5095 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5095) < 8192 * t + 5095 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5095) (24576 * t + 15286),
    s_val (24576 * t + 15286) (12288 * t + 7643),
    s_val (12288 * t + 7643) (36864 * t + 22930),
    s_val (36864 * t + 22930) (18432 * t + 11465),
    s_val (18432 * t + 11465) (55296 * t + 34396),
    s_val (55296 * t + 34396) (27648 * t + 17198),
    s_val (27648 * t + 17198) (13824 * t + 8599),
    s_val (13824 * t + 8599) (41472 * t + 25798),
    s_val (41472 * t + 25798) (20736 * t + 12899),
    s_val (20736 * t + 12899) (62208 * t + 38698),
    s_val (62208 * t + 38698) (31104 * t + 19349),
    s_val (31104 * t + 19349) (93312 * t + 58048),
    s_val (93312 * t + 58048) (46656 * t + 29024),
    s_val (46656 * t + 29024) (23328 * t + 14512),
    s_val (23328 * t + 14512) (11664 * t + 7256),
    s_val (11664 * t + 7256) (5832 * t + 3628)]
  omega
lemma desc_5127 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5127) < 8192 * t + 5127 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5127) (24576 * t + 15382),
    s_val (24576 * t + 15382) (12288 * t + 7691),
    s_val (12288 * t + 7691) (36864 * t + 23074),
    s_val (36864 * t + 23074) (18432 * t + 11537),
    s_val (18432 * t + 11537) (55296 * t + 34612),
    s_val (55296 * t + 34612) (27648 * t + 17306),
    s_val (27648 * t + 17306) (13824 * t + 8653),
    s_val (13824 * t + 8653) (41472 * t + 25960),
    s_val (41472 * t + 25960) (20736 * t + 12980),
    s_val (20736 * t + 12980) (10368 * t + 6490),
    s_val (10368 * t + 6490) (5184 * t + 3245)]
  omega
lemma desc_5159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5159) < 8192 * t + 5159 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5159) (24576 * t + 15478),
    s_val (24576 * t + 15478) (12288 * t + 7739),
    s_val (12288 * t + 7739) (36864 * t + 23218),
    s_val (36864 * t + 23218) (18432 * t + 11609),
    s_val (18432 * t + 11609) (55296 * t + 34828),
    s_val (55296 * t + 34828) (27648 * t + 17414),
    s_val (27648 * t + 17414) (13824 * t + 8707),
    s_val (13824 * t + 8707) (41472 * t + 26122),
    s_val (41472 * t + 26122) (20736 * t + 13061),
    s_val (20736 * t + 13061) (62208 * t + 39184),
    s_val (62208 * t + 39184) (31104 * t + 19592),
    s_val (31104 * t + 19592) (15552 * t + 9796),
    s_val (15552 * t + 9796) (7776 * t + 4898)]
  omega
lemma desc_5191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5191) < 8192 * t + 5191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5191) (24576 * t + 15574),
    s_val (24576 * t + 15574) (12288 * t + 7787),
    s_val (12288 * t + 7787) (36864 * t + 23362),
    s_val (36864 * t + 23362) (18432 * t + 11681),
    s_val (18432 * t + 11681) (55296 * t + 35044),
    s_val (55296 * t + 35044) (27648 * t + 17522),
    s_val (27648 * t + 17522) (13824 * t + 8761),
    s_val (13824 * t + 8761) (41472 * t + 26284),
    s_val (41472 * t + 26284) (20736 * t + 13142),
    s_val (20736 * t + 13142) (10368 * t + 6571),
    s_val (10368 * t + 6571) (31104 * t + 19714),
    s_val (31104 * t + 19714) (15552 * t + 9857),
    s_val (15552 * t + 9857) (46656 * t + 29572),
    s_val (46656 * t + 29572) (23328 * t + 14786),
    s_val (23328 * t + 14786) (11664 * t + 7393),
    s_val (11664 * t + 7393) (34992 * t + 22180),
    s_val (34992 * t + 22180) (17496 * t + 11090),
    s_val (17496 * t + 11090) (8748 * t + 5545),
    s_val (8748 * t + 5545) (26244 * t + 16636),
    s_val (26244 * t + 16636) (13122 * t + 8318),
    s_val (13122 * t + 8318) (6561 * t + 4159)]
  omega
lemma desc_5255 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5255) < 8192 * t + 5255 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5255) (24576 * t + 15766),
    s_val (24576 * t + 15766) (12288 * t + 7883),
    s_val (12288 * t + 7883) (36864 * t + 23650),
    s_val (36864 * t + 23650) (18432 * t + 11825),
    s_val (18432 * t + 11825) (55296 * t + 35476),
    s_val (55296 * t + 35476) (27648 * t + 17738),
    s_val (27648 * t + 17738) (13824 * t + 8869),
    s_val (13824 * t + 8869) (41472 * t + 26608),
    s_val (41472 * t + 26608) (20736 * t + 13304),
    s_val (20736 * t + 13304) (10368 * t + 6652),
    s_val (10368 * t + 6652) (5184 * t + 3326)]
  omega
lemma desc_5319 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5319) < 8192 * t + 5319 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5319) (24576 * t + 15958),
    s_val (24576 * t + 15958) (12288 * t + 7979),
    s_val (12288 * t + 7979) (36864 * t + 23938),
    s_val (36864 * t + 23938) (18432 * t + 11969),
    s_val (18432 * t + 11969) (55296 * t + 35908),
    s_val (55296 * t + 35908) (27648 * t + 17954),
    s_val (27648 * t + 17954) (13824 * t + 8977),
    s_val (13824 * t + 8977) (41472 * t + 26932),
    s_val (41472 * t + 26932) (20736 * t + 13466),
    s_val (20736 * t + 13466) (10368 * t + 6733),
    s_val (10368 * t + 6733) (31104 * t + 20200),
    s_val (31104 * t + 20200) (15552 * t + 10100),
    s_val (15552 * t + 10100) (7776 * t + 5050)]
  omega
lemma desc_5383 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5383) < 8192 * t + 5383 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5383) (24576 * t + 16150),
    s_val (24576 * t + 16150) (12288 * t + 8075),
    s_val (12288 * t + 8075) (36864 * t + 24226),
    s_val (36864 * t + 24226) (18432 * t + 12113),
    s_val (18432 * t + 12113) (55296 * t + 36340),
    s_val (55296 * t + 36340) (27648 * t + 18170),
    s_val (27648 * t + 18170) (13824 * t + 9085),
    s_val (13824 * t + 9085) (41472 * t + 27256),
    s_val (41472 * t + 27256) (20736 * t + 13628),
    s_val (20736 * t + 13628) (10368 * t + 6814),
    s_val (10368 * t + 6814) (5184 * t + 3407)]
  omega
lemma desc_5415 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5415) < 8192 * t + 5415 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5415) (24576 * t + 16246),
    s_val (24576 * t + 16246) (12288 * t + 8123),
    s_val (12288 * t + 8123) (36864 * t + 24370),
    s_val (36864 * t + 24370) (18432 * t + 12185),
    s_val (18432 * t + 12185) (55296 * t + 36556),
    s_val (55296 * t + 36556) (27648 * t + 18278),
    s_val (27648 * t + 18278) (13824 * t + 9139),
    s_val (13824 * t + 9139) (41472 * t + 27418),
    s_val (41472 * t + 27418) (20736 * t + 13709),
    s_val (20736 * t + 13709) (62208 * t + 41128),
    s_val (62208 * t + 41128) (31104 * t + 20564),
    s_val (31104 * t + 20564) (15552 * t + 10282),
    s_val (15552 * t + 10282) (7776 * t + 5141)]
  omega
lemma desc_5511 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5511) < 8192 * t + 5511 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5511) (24576 * t + 16534),
    s_val (24576 * t + 16534) (12288 * t + 8267),
    s_val (12288 * t + 8267) (36864 * t + 24802),
    s_val (36864 * t + 24802) (18432 * t + 12401),
    s_val (18432 * t + 12401) (55296 * t + 37204),
    s_val (55296 * t + 37204) (27648 * t + 18602),
    s_val (27648 * t + 18602) (13824 * t + 9301),
    s_val (13824 * t + 9301) (41472 * t + 27904),
    s_val (41472 * t + 27904) (20736 * t + 13952),
    s_val (20736 * t + 13952) (10368 * t + 6976),
    s_val (10368 * t + 6976) (5184 * t + 3488)]
  omega
lemma desc_5543 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5543) < 8192 * t + 5543 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5543) (24576 * t + 16630),
    s_val (24576 * t + 16630) (12288 * t + 8315),
    s_val (12288 * t + 8315) (36864 * t + 24946),
    s_val (36864 * t + 24946) (18432 * t + 12473),
    s_val (18432 * t + 12473) (55296 * t + 37420),
    s_val (55296 * t + 37420) (27648 * t + 18710),
    s_val (27648 * t + 18710) (13824 * t + 9355),
    s_val (13824 * t + 9355) (41472 * t + 28066),
    s_val (41472 * t + 28066) (20736 * t + 14033),
    s_val (20736 * t + 14033) (62208 * t + 42100),
    s_val (62208 * t + 42100) (31104 * t + 21050),
    s_val (31104 * t + 21050) (15552 * t + 10525),
    s_val (15552 * t + 10525) (46656 * t + 31576),
    s_val (46656 * t + 31576) (23328 * t + 15788),
    s_val (23328 * t + 15788) (11664 * t + 7894),
    s_val (11664 * t + 7894) (5832 * t + 3947)]
  omega
lemma desc_5575 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5575) < 8192 * t + 5575 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5575) (24576 * t + 16726),
    s_val (24576 * t + 16726) (12288 * t + 8363),
    s_val (12288 * t + 8363) (36864 * t + 25090),
    s_val (36864 * t + 25090) (18432 * t + 12545),
    s_val (18432 * t + 12545) (55296 * t + 37636),
    s_val (55296 * t + 37636) (27648 * t + 18818),
    s_val (27648 * t + 18818) (13824 * t + 9409),
    s_val (13824 * t + 9409) (41472 * t + 28228),
    s_val (41472 * t + 28228) (20736 * t + 14114),
    s_val (20736 * t + 14114) (10368 * t + 7057),
    s_val (10368 * t + 7057) (31104 * t + 21172),
    s_val (31104 * t + 21172) (15552 * t + 10586),
    s_val (15552 * t + 10586) (7776 * t + 5293)]
  omega
lemma desc_5607 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5607) < 8192 * t + 5607 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5607) (24576 * t + 16822),
    s_val (24576 * t + 16822) (12288 * t + 8411),
    s_val (12288 * t + 8411) (36864 * t + 25234),
    s_val (36864 * t + 25234) (18432 * t + 12617),
    s_val (18432 * t + 12617) (55296 * t + 37852),
    s_val (55296 * t + 37852) (27648 * t + 18926),
    s_val (27648 * t + 18926) (13824 * t + 9463),
    s_val (13824 * t + 9463) (41472 * t + 28390),
    s_val (41472 * t + 28390) (20736 * t + 14195),
    s_val (20736 * t + 14195) (62208 * t + 42586),
    s_val (62208 * t + 42586) (31104 * t + 21293),
    s_val (31104 * t + 21293) (93312 * t + 63880),
    s_val (93312 * t + 63880) (46656 * t + 31940),
    s_val (46656 * t + 31940) (23328 * t + 15970),
    s_val (23328 * t + 15970) (11664 * t + 7985),
    s_val (11664 * t + 7985) (34992 * t + 23956),
    s_val (34992 * t + 23956) (17496 * t + 11978),
    s_val (17496 * t + 11978) (8748 * t + 5989),
    s_val (8748 * t + 5989) (26244 * t + 17968),
    s_val (26244 * t + 17968) (13122 * t + 8984),
    s_val (13122 * t + 8984) (6561 * t + 4492)]
  omega
lemma desc_5639 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5639) < 8192 * t + 5639 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5639) (24576 * t + 16918),
    s_val (24576 * t + 16918) (12288 * t + 8459),
    s_val (12288 * t + 8459) (36864 * t + 25378),
    s_val (36864 * t + 25378) (18432 * t + 12689),
    s_val (18432 * t + 12689) (55296 * t + 38068),
    s_val (55296 * t + 38068) (27648 * t + 19034),
    s_val (27648 * t + 19034) (13824 * t + 9517),
    s_val (13824 * t + 9517) (41472 * t + 28552),
    s_val (41472 * t + 28552) (20736 * t + 14276),
    s_val (20736 * t + 14276) (10368 * t + 7138),
    s_val (10368 * t + 7138) (5184 * t + 3569)]
  omega
lemma desc_5671 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5671) < 8192 * t + 5671 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5671) (24576 * t + 17014),
    s_val (24576 * t + 17014) (12288 * t + 8507),
    s_val (12288 * t + 8507) (36864 * t + 25522),
    s_val (36864 * t + 25522) (18432 * t + 12761),
    s_val (18432 * t + 12761) (55296 * t + 38284),
    s_val (55296 * t + 38284) (27648 * t + 19142),
    s_val (27648 * t + 19142) (13824 * t + 9571),
    s_val (13824 * t + 9571) (41472 * t + 28714),
    s_val (41472 * t + 28714) (20736 * t + 14357),
    s_val (20736 * t + 14357) (62208 * t + 43072),
    s_val (62208 * t + 43072) (31104 * t + 21536),
    s_val (31104 * t + 21536) (15552 * t + 10768),
    s_val (15552 * t + 10768) (7776 * t + 5384)]
  omega
lemma desc_5703 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5703) < 8192 * t + 5703 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5703) (24576 * t + 17110),
    s_val (24576 * t + 17110) (12288 * t + 8555),
    s_val (12288 * t + 8555) (36864 * t + 25666),
    s_val (36864 * t + 25666) (18432 * t + 12833),
    s_val (18432 * t + 12833) (55296 * t + 38500),
    s_val (55296 * t + 38500) (27648 * t + 19250),
    s_val (27648 * t + 19250) (13824 * t + 9625),
    s_val (13824 * t + 9625) (41472 * t + 28876),
    s_val (41472 * t + 28876) (20736 * t + 14438),
    s_val (20736 * t + 14438) (10368 * t + 7219),
    s_val (10368 * t + 7219) (31104 * t + 21658),
    s_val (31104 * t + 21658) (15552 * t + 10829),
    s_val (15552 * t + 10829) (46656 * t + 32488),
    s_val (46656 * t + 32488) (23328 * t + 16244),
    s_val (23328 * t + 16244) (11664 * t + 8122),
    s_val (11664 * t + 8122) (5832 * t + 4061)]
  omega
lemma desc_5767 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5767) < 8192 * t + 5767 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5767) (24576 * t + 17302),
    s_val (24576 * t + 17302) (12288 * t + 8651),
    s_val (12288 * t + 8651) (36864 * t + 25954),
    s_val (36864 * t + 25954) (18432 * t + 12977),
    s_val (18432 * t + 12977) (55296 * t + 38932),
    s_val (55296 * t + 38932) (27648 * t + 19466),
    s_val (27648 * t + 19466) (13824 * t + 9733),
    s_val (13824 * t + 9733) (41472 * t + 29200),
    s_val (41472 * t + 29200) (20736 * t + 14600),
    s_val (20736 * t + 14600) (10368 * t + 7300),
    s_val (10368 * t + 7300) (5184 * t + 3650)]
  omega
lemma desc_5799 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5799) < 8192 * t + 5799 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5799) (24576 * t + 17398),
    s_val (24576 * t + 17398) (12288 * t + 8699),
    s_val (12288 * t + 8699) (36864 * t + 26098),
    s_val (36864 * t + 26098) (18432 * t + 13049),
    s_val (18432 * t + 13049) (55296 * t + 39148),
    s_val (55296 * t + 39148) (27648 * t + 19574),
    s_val (27648 * t + 19574) (13824 * t + 9787),
    s_val (13824 * t + 9787) (41472 * t + 29362),
    s_val (41472 * t + 29362) (20736 * t + 14681),
    s_val (20736 * t + 14681) (62208 * t + 44044),
    s_val (62208 * t + 44044) (31104 * t + 22022),
    s_val (31104 * t + 22022) (15552 * t + 11011),
    s_val (15552 * t + 11011) (46656 * t + 33034),
    s_val (46656 * t + 33034) (23328 * t + 16517),
    s_val (23328 * t + 16517) (69984 * t + 49552),
    s_val (69984 * t + 49552) (34992 * t + 24776),
    s_val (34992 * t + 24776) (17496 * t + 12388),
    s_val (17496 * t + 12388) (8748 * t + 6194),
    s_val (8748 * t + 6194) (4374 * t + 3097)]
  omega
lemma desc_5831 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5831) < 8192 * t + 5831 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5831) (24576 * t + 17494),
    s_val (24576 * t + 17494) (12288 * t + 8747),
    s_val (12288 * t + 8747) (36864 * t + 26242),
    s_val (36864 * t + 26242) (18432 * t + 13121),
    s_val (18432 * t + 13121) (55296 * t + 39364),
    s_val (55296 * t + 39364) (27648 * t + 19682),
    s_val (27648 * t + 19682) (13824 * t + 9841),
    s_val (13824 * t + 9841) (41472 * t + 29524),
    s_val (41472 * t + 29524) (20736 * t + 14762),
    s_val (20736 * t + 14762) (10368 * t + 7381),
    s_val (10368 * t + 7381) (31104 * t + 22144),
    s_val (31104 * t + 22144) (15552 * t + 11072),
    s_val (15552 * t + 11072) (7776 * t + 5536)]
  omega
lemma desc_5895 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5895) < 8192 * t + 5895 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5895) (24576 * t + 17686),
    s_val (24576 * t + 17686) (12288 * t + 8843),
    s_val (12288 * t + 8843) (36864 * t + 26530),
    s_val (36864 * t + 26530) (18432 * t + 13265),
    s_val (18432 * t + 13265) (55296 * t + 39796),
    s_val (55296 * t + 39796) (27648 * t + 19898),
    s_val (27648 * t + 19898) (13824 * t + 9949),
    s_val (13824 * t + 9949) (41472 * t + 29848),
    s_val (41472 * t + 29848) (20736 * t + 14924),
    s_val (20736 * t + 14924) (10368 * t + 7462),
    s_val (10368 * t + 7462) (5184 * t + 3731)]
  omega
lemma desc_5927 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5927) < 8192 * t + 5927 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5927) (24576 * t + 17782),
    s_val (24576 * t + 17782) (12288 * t + 8891),
    s_val (12288 * t + 8891) (36864 * t + 26674),
    s_val (36864 * t + 26674) (18432 * t + 13337),
    s_val (18432 * t + 13337) (55296 * t + 40012),
    s_val (55296 * t + 40012) (27648 * t + 20006),
    s_val (27648 * t + 20006) (13824 * t + 10003),
    s_val (13824 * t + 10003) (41472 * t + 30010),
    s_val (41472 * t + 30010) (20736 * t + 15005),
    s_val (20736 * t + 15005) (62208 * t + 45016),
    s_val (62208 * t + 45016) (31104 * t + 22508),
    s_val (31104 * t + 22508) (15552 * t + 11254),
    s_val (15552 * t + 11254) (7776 * t + 5627)]
  omega
lemma desc_5959 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5959) < 8192 * t + 5959 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5959) (24576 * t + 17878),
    s_val (24576 * t + 17878) (12288 * t + 8939),
    s_val (12288 * t + 8939) (36864 * t + 26818),
    s_val (36864 * t + 26818) (18432 * t + 13409),
    s_val (18432 * t + 13409) (55296 * t + 40228),
    s_val (55296 * t + 40228) (27648 * t + 20114),
    s_val (27648 * t + 20114) (13824 * t + 10057),
    s_val (13824 * t + 10057) (41472 * t + 30172),
    s_val (41472 * t + 30172) (20736 * t + 15086),
    s_val (20736 * t + 15086) (10368 * t + 7543),
    s_val (10368 * t + 7543) (31104 * t + 22630),
    s_val (31104 * t + 22630) (15552 * t + 11315),
    s_val (15552 * t + 11315) (46656 * t + 33946),
    s_val (46656 * t + 33946) (23328 * t + 16973),
    s_val (23328 * t + 16973) (69984 * t + 50920),
    s_val (69984 * t + 50920) (34992 * t + 25460),
    s_val (34992 * t + 25460) (17496 * t + 12730),
    s_val (17496 * t + 12730) (8748 * t + 6365),
    s_val (8748 * t + 6365) (26244 * t + 19096),
    s_val (26244 * t + 19096) (13122 * t + 9548),
    s_val (13122 * t + 9548) (6561 * t + 4774)]
  omega
lemma desc_6023 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6023) < 8192 * t + 6023 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6023) (24576 * t + 18070),
    s_val (24576 * t + 18070) (12288 * t + 9035),
    s_val (12288 * t + 9035) (36864 * t + 27106),
    s_val (36864 * t + 27106) (18432 * t + 13553),
    s_val (18432 * t + 13553) (55296 * t + 40660),
    s_val (55296 * t + 40660) (27648 * t + 20330),
    s_val (27648 * t + 20330) (13824 * t + 10165),
    s_val (13824 * t + 10165) (41472 * t + 30496),
    s_val (41472 * t + 30496) (20736 * t + 15248),
    s_val (20736 * t + 15248) (10368 * t + 7624),
    s_val (10368 * t + 7624) (5184 * t + 3812)]
  omega
lemma desc_6087 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6087) < 8192 * t + 6087 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6087) (24576 * t + 18262),
    s_val (24576 * t + 18262) (12288 * t + 9131),
    s_val (12288 * t + 9131) (36864 * t + 27394),
    s_val (36864 * t + 27394) (18432 * t + 13697),
    s_val (18432 * t + 13697) (55296 * t + 41092),
    s_val (55296 * t + 41092) (27648 * t + 20546),
    s_val (27648 * t + 20546) (13824 * t + 10273),
    s_val (13824 * t + 10273) (41472 * t + 30820),
    s_val (41472 * t + 30820) (20736 * t + 15410),
    s_val (20736 * t + 15410) (10368 * t + 7705),
    s_val (10368 * t + 7705) (31104 * t + 23116),
    s_val (31104 * t + 23116) (15552 * t + 11558),
    s_val (15552 * t + 11558) (7776 * t + 5779)]
  omega
lemma desc_6119 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6119) < 8192 * t + 6119 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6119) (24576 * t + 18358),
    s_val (24576 * t + 18358) (12288 * t + 9179),
    s_val (12288 * t + 9179) (36864 * t + 27538),
    s_val (36864 * t + 27538) (18432 * t + 13769),
    s_val (18432 * t + 13769) (55296 * t + 41308),
    s_val (55296 * t + 41308) (27648 * t + 20654),
    s_val (27648 * t + 20654) (13824 * t + 10327),
    s_val (13824 * t + 10327) (41472 * t + 30982),
    s_val (41472 * t + 30982) (20736 * t + 15491),
    s_val (20736 * t + 15491) (62208 * t + 46474),
    s_val (62208 * t + 46474) (31104 * t + 23237),
    s_val (31104 * t + 23237) (93312 * t + 69712),
    s_val (93312 * t + 69712) (46656 * t + 34856),
    s_val (46656 * t + 34856) (23328 * t + 17428),
    s_val (23328 * t + 17428) (11664 * t + 8714),
    s_val (11664 * t + 8714) (5832 * t + 4357)]
  omega
lemma desc_6151 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6151) < 8192 * t + 6151 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6151) (24576 * t + 18454),
    s_val (24576 * t + 18454) (12288 * t + 9227),
    s_val (12288 * t + 9227) (36864 * t + 27682),
    s_val (36864 * t + 27682) (18432 * t + 13841),
    s_val (18432 * t + 13841) (55296 * t + 41524),
    s_val (55296 * t + 41524) (27648 * t + 20762),
    s_val (27648 * t + 20762) (13824 * t + 10381),
    s_val (13824 * t + 10381) (41472 * t + 31144),
    s_val (41472 * t + 31144) (20736 * t + 15572),
    s_val (20736 * t + 15572) (10368 * t + 7786),
    s_val (10368 * t + 7786) (5184 * t + 3893)]
  omega
lemma desc_6183 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6183) < 8192 * t + 6183 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6183) (24576 * t + 18550),
    s_val (24576 * t + 18550) (12288 * t + 9275),
    s_val (12288 * t + 9275) (36864 * t + 27826),
    s_val (36864 * t + 27826) (18432 * t + 13913),
    s_val (18432 * t + 13913) (55296 * t + 41740),
    s_val (55296 * t + 41740) (27648 * t + 20870),
    s_val (27648 * t + 20870) (13824 * t + 10435),
    s_val (13824 * t + 10435) (41472 * t + 31306),
    s_val (41472 * t + 31306) (20736 * t + 15653),
    s_val (20736 * t + 15653) (62208 * t + 46960),
    s_val (62208 * t + 46960) (31104 * t + 23480),
    s_val (31104 * t + 23480) (15552 * t + 11740),
    s_val (15552 * t + 11740) (7776 * t + 5870)]
  omega
lemma desc_6215 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6215) < 8192 * t + 6215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6215) (24576 * t + 18646),
    s_val (24576 * t + 18646) (12288 * t + 9323),
    s_val (12288 * t + 9323) (36864 * t + 27970),
    s_val (36864 * t + 27970) (18432 * t + 13985),
    s_val (18432 * t + 13985) (55296 * t + 41956),
    s_val (55296 * t + 41956) (27648 * t + 20978),
    s_val (27648 * t + 20978) (13824 * t + 10489),
    s_val (13824 * t + 10489) (41472 * t + 31468),
    s_val (41472 * t + 31468) (20736 * t + 15734),
    s_val (20736 * t + 15734) (10368 * t + 7867),
    s_val (10368 * t + 7867) (31104 * t + 23602),
    s_val (31104 * t + 23602) (15552 * t + 11801),
    s_val (15552 * t + 11801) (46656 * t + 35404),
    s_val (46656 * t + 35404) (23328 * t + 17702),
    s_val (23328 * t + 17702) (11664 * t + 8851),
    s_val (11664 * t + 8851) (34992 * t + 26554),
    s_val (34992 * t + 26554) (17496 * t + 13277),
    s_val (17496 * t + 13277) (52488 * t + 39832),
    s_val (52488 * t + 39832) (26244 * t + 19916),
    s_val (26244 * t + 19916) (13122 * t + 9958),
    s_val (13122 * t + 9958) (6561 * t + 4979)]
  omega
lemma desc_6279 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6279) < 8192 * t + 6279 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6279) (24576 * t + 18838),
    s_val (24576 * t + 18838) (12288 * t + 9419),
    s_val (12288 * t + 9419) (36864 * t + 28258),
    s_val (36864 * t + 28258) (18432 * t + 14129),
    s_val (18432 * t + 14129) (55296 * t + 42388),
    s_val (55296 * t + 42388) (27648 * t + 21194),
    s_val (27648 * t + 21194) (13824 * t + 10597),
    s_val (13824 * t + 10597) (41472 * t + 31792),
    s_val (41472 * t + 31792) (20736 * t + 15896),
    s_val (20736 * t + 15896) (10368 * t + 7948),
    s_val (10368 * t + 7948) (5184 * t + 3974)]
  omega
lemma desc_6343 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6343) < 8192 * t + 6343 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6343) (24576 * t + 19030),
    s_val (24576 * t + 19030) (12288 * t + 9515),
    s_val (12288 * t + 9515) (36864 * t + 28546),
    s_val (36864 * t + 28546) (18432 * t + 14273),
    s_val (18432 * t + 14273) (55296 * t + 42820),
    s_val (55296 * t + 42820) (27648 * t + 21410),
    s_val (27648 * t + 21410) (13824 * t + 10705),
    s_val (13824 * t + 10705) (41472 * t + 32116),
    s_val (41472 * t + 32116) (20736 * t + 16058),
    s_val (20736 * t + 16058) (10368 * t + 8029),
    s_val (10368 * t + 8029) (31104 * t + 24088),
    s_val (31104 * t + 24088) (15552 * t + 12044),
    s_val (15552 * t + 12044) (7776 * t + 6022)]
  omega
lemma desc_6375 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6375) < 8192 * t + 6375 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6375) (24576 * t + 19126),
    s_val (24576 * t + 19126) (12288 * t + 9563),
    s_val (12288 * t + 9563) (36864 * t + 28690),
    s_val (36864 * t + 28690) (18432 * t + 14345),
    s_val (18432 * t + 14345) (55296 * t + 43036),
    s_val (55296 * t + 43036) (27648 * t + 21518),
    s_val (27648 * t + 21518) (13824 * t + 10759),
    s_val (13824 * t + 10759) (41472 * t + 32278),
    s_val (41472 * t + 32278) (20736 * t + 16139),
    s_val (20736 * t + 16139) (62208 * t + 48418),
    s_val (62208 * t + 48418) (31104 * t + 24209),
    s_val (31104 * t + 24209) (93312 * t + 72628),
    s_val (93312 * t + 72628) (46656 * t + 36314),
    s_val (46656 * t + 36314) (23328 * t + 18157),
    s_val (23328 * t + 18157) (69984 * t + 54472),
    s_val (69984 * t + 54472) (34992 * t + 27236),
    s_val (34992 * t + 27236) (17496 * t + 13618),
    s_val (17496 * t + 13618) (8748 * t + 6809),
    s_val (8748 * t + 6809) (26244 * t + 20428),
    s_val (26244 * t + 20428) (13122 * t + 10214),
    s_val (13122 * t + 10214) (6561 * t + 5107)]
  omega
lemma desc_6407 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6407) < 8192 * t + 6407 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6407) (24576 * t + 19222),
    s_val (24576 * t + 19222) (12288 * t + 9611),
    s_val (12288 * t + 9611) (36864 * t + 28834),
    s_val (36864 * t + 28834) (18432 * t + 14417),
    s_val (18432 * t + 14417) (55296 * t + 43252),
    s_val (55296 * t + 43252) (27648 * t + 21626),
    s_val (27648 * t + 21626) (13824 * t + 10813),
    s_val (13824 * t + 10813) (41472 * t + 32440),
    s_val (41472 * t + 32440) (20736 * t + 16220),
    s_val (20736 * t + 16220) (10368 * t + 8110),
    s_val (10368 * t + 8110) (5184 * t + 4055)]
  omega
lemma desc_6439 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6439) < 8192 * t + 6439 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6439) (24576 * t + 19318),
    s_val (24576 * t + 19318) (12288 * t + 9659),
    s_val (12288 * t + 9659) (36864 * t + 28978),
    s_val (36864 * t + 28978) (18432 * t + 14489),
    s_val (18432 * t + 14489) (55296 * t + 43468),
    s_val (55296 * t + 43468) (27648 * t + 21734),
    s_val (27648 * t + 21734) (13824 * t + 10867),
    s_val (13824 * t + 10867) (41472 * t + 32602),
    s_val (41472 * t + 32602) (20736 * t + 16301),
    s_val (20736 * t + 16301) (62208 * t + 48904),
    s_val (62208 * t + 48904) (31104 * t + 24452),
    s_val (31104 * t + 24452) (15552 * t + 12226),
    s_val (15552 * t + 12226) (7776 * t + 6113)]
  omega
lemma desc_6535 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6535) < 8192 * t + 6535 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6535) (24576 * t + 19606),
    s_val (24576 * t + 19606) (12288 * t + 9803),
    s_val (12288 * t + 9803) (36864 * t + 29410),
    s_val (36864 * t + 29410) (18432 * t + 14705),
    s_val (18432 * t + 14705) (55296 * t + 44116),
    s_val (55296 * t + 44116) (27648 * t + 22058),
    s_val (27648 * t + 22058) (13824 * t + 11029),
    s_val (13824 * t + 11029) (41472 * t + 33088),
    s_val (41472 * t + 33088) (20736 * t + 16544),
    s_val (20736 * t + 16544) (10368 * t + 8272),
    s_val (10368 * t + 8272) (5184 * t + 4136)]
  omega
lemma desc_6567 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6567) < 8192 * t + 6567 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6567) (24576 * t + 19702),
    s_val (24576 * t + 19702) (12288 * t + 9851),
    s_val (12288 * t + 9851) (36864 * t + 29554),
    s_val (36864 * t + 29554) (18432 * t + 14777),
    s_val (18432 * t + 14777) (55296 * t + 44332),
    s_val (55296 * t + 44332) (27648 * t + 22166),
    s_val (27648 * t + 22166) (13824 * t + 11083),
    s_val (13824 * t + 11083) (41472 * t + 33250),
    s_val (41472 * t + 33250) (20736 * t + 16625),
    s_val (20736 * t + 16625) (62208 * t + 49876),
    s_val (62208 * t + 49876) (31104 * t + 24938),
    s_val (31104 * t + 24938) (15552 * t + 12469),
    s_val (15552 * t + 12469) (46656 * t + 37408),
    s_val (46656 * t + 37408) (23328 * t + 18704),
    s_val (23328 * t + 18704) (11664 * t + 9352),
    s_val (11664 * t + 9352) (5832 * t + 4676)]
  omega
lemma desc_6599 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6599) < 8192 * t + 6599 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6599) (24576 * t + 19798),
    s_val (24576 * t + 19798) (12288 * t + 9899),
    s_val (12288 * t + 9899) (36864 * t + 29698),
    s_val (36864 * t + 29698) (18432 * t + 14849),
    s_val (18432 * t + 14849) (55296 * t + 44548),
    s_val (55296 * t + 44548) (27648 * t + 22274),
    s_val (27648 * t + 22274) (13824 * t + 11137),
    s_val (13824 * t + 11137) (41472 * t + 33412),
    s_val (41472 * t + 33412) (20736 * t + 16706),
    s_val (20736 * t + 16706) (10368 * t + 8353),
    s_val (10368 * t + 8353) (31104 * t + 25060),
    s_val (31104 * t + 25060) (15552 * t + 12530),
    s_val (15552 * t + 12530) (7776 * t + 6265)]
  omega
lemma desc_6631 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6631) < 8192 * t + 6631 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6631) (24576 * t + 19894),
    s_val (24576 * t + 19894) (12288 * t + 9947),
    s_val (12288 * t + 9947) (36864 * t + 29842),
    s_val (36864 * t + 29842) (18432 * t + 14921),
    s_val (18432 * t + 14921) (55296 * t + 44764),
    s_val (55296 * t + 44764) (27648 * t + 22382),
    s_val (27648 * t + 22382) (13824 * t + 11191),
    s_val (13824 * t + 11191) (41472 * t + 33574),
    s_val (41472 * t + 33574) (20736 * t + 16787),
    s_val (20736 * t + 16787) (62208 * t + 50362),
    s_val (62208 * t + 50362) (31104 * t + 25181),
    s_val (31104 * t + 25181) (93312 * t + 75544),
    s_val (93312 * t + 75544) (46656 * t + 37772),
    s_val (46656 * t + 37772) (23328 * t + 18886),
    s_val (23328 * t + 18886) (11664 * t + 9443),
    s_val (11664 * t + 9443) (34992 * t + 28330),
    s_val (34992 * t + 28330) (17496 * t + 14165),
    s_val (17496 * t + 14165) (52488 * t + 42496),
    s_val (52488 * t + 42496) (26244 * t + 21248),
    s_val (26244 * t + 21248) (13122 * t + 10624),
    s_val (13122 * t + 10624) (6561 * t + 5312)]
  omega
lemma desc_6663 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6663) < 8192 * t + 6663 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6663) (24576 * t + 19990),
    s_val (24576 * t + 19990) (12288 * t + 9995),
    s_val (12288 * t + 9995) (36864 * t + 29986),
    s_val (36864 * t + 29986) (18432 * t + 14993),
    s_val (18432 * t + 14993) (55296 * t + 44980),
    s_val (55296 * t + 44980) (27648 * t + 22490),
    s_val (27648 * t + 22490) (13824 * t + 11245),
    s_val (13824 * t + 11245) (41472 * t + 33736),
    s_val (41472 * t + 33736) (20736 * t + 16868),
    s_val (20736 * t + 16868) (10368 * t + 8434),
    s_val (10368 * t + 8434) (5184 * t + 4217)]
  omega
lemma desc_6695 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6695) < 8192 * t + 6695 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6695) (24576 * t + 20086),
    s_val (24576 * t + 20086) (12288 * t + 10043),
    s_val (12288 * t + 10043) (36864 * t + 30130),
    s_val (36864 * t + 30130) (18432 * t + 15065),
    s_val (18432 * t + 15065) (55296 * t + 45196),
    s_val (55296 * t + 45196) (27648 * t + 22598),
    s_val (27648 * t + 22598) (13824 * t + 11299),
    s_val (13824 * t + 11299) (41472 * t + 33898),
    s_val (41472 * t + 33898) (20736 * t + 16949),
    s_val (20736 * t + 16949) (62208 * t + 50848),
    s_val (62208 * t + 50848) (31104 * t + 25424),
    s_val (31104 * t + 25424) (15552 * t + 12712),
    s_val (15552 * t + 12712) (7776 * t + 6356)]
  omega
lemma desc_6727 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6727) < 8192 * t + 6727 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6727) (24576 * t + 20182),
    s_val (24576 * t + 20182) (12288 * t + 10091),
    s_val (12288 * t + 10091) (36864 * t + 30274),
    s_val (36864 * t + 30274) (18432 * t + 15137),
    s_val (18432 * t + 15137) (55296 * t + 45412),
    s_val (55296 * t + 45412) (27648 * t + 22706),
    s_val (27648 * t + 22706) (13824 * t + 11353),
    s_val (13824 * t + 11353) (41472 * t + 34060),
    s_val (41472 * t + 34060) (20736 * t + 17030),
    s_val (20736 * t + 17030) (10368 * t + 8515),
    s_val (10368 * t + 8515) (31104 * t + 25546),
    s_val (31104 * t + 25546) (15552 * t + 12773),
    s_val (15552 * t + 12773) (46656 * t + 38320),
    s_val (46656 * t + 38320) (23328 * t + 19160),
    s_val (23328 * t + 19160) (11664 * t + 9580),
    s_val (11664 * t + 9580) (5832 * t + 4790)]
  omega
lemma desc_6791 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6791) < 8192 * t + 6791 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6791) (24576 * t + 20374),
    s_val (24576 * t + 20374) (12288 * t + 10187),
    s_val (12288 * t + 10187) (36864 * t + 30562),
    s_val (36864 * t + 30562) (18432 * t + 15281),
    s_val (18432 * t + 15281) (55296 * t + 45844),
    s_val (55296 * t + 45844) (27648 * t + 22922),
    s_val (27648 * t + 22922) (13824 * t + 11461),
    s_val (13824 * t + 11461) (41472 * t + 34384),
    s_val (41472 * t + 34384) (20736 * t + 17192),
    s_val (20736 * t + 17192) (10368 * t + 8596),
    s_val (10368 * t + 8596) (5184 * t + 4298)]
  omega
lemma desc_6855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6855) < 8192 * t + 6855 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6855) (24576 * t + 20566),
    s_val (24576 * t + 20566) (12288 * t + 10283),
    s_val (12288 * t + 10283) (36864 * t + 30850),
    s_val (36864 * t + 30850) (18432 * t + 15425),
    s_val (18432 * t + 15425) (55296 * t + 46276),
    s_val (55296 * t + 46276) (27648 * t + 23138),
    s_val (27648 * t + 23138) (13824 * t + 11569),
    s_val (13824 * t + 11569) (41472 * t + 34708),
    s_val (41472 * t + 34708) (20736 * t + 17354),
    s_val (20736 * t + 17354) (10368 * t + 8677),
    s_val (10368 * t + 8677) (31104 * t + 26032),
    s_val (31104 * t + 26032) (15552 * t + 13016),
    s_val (15552 * t + 13016) (7776 * t + 6508)]
  omega
lemma desc_6919 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6919) < 8192 * t + 6919 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6919) (24576 * t + 20758),
    s_val (24576 * t + 20758) (12288 * t + 10379),
    s_val (12288 * t + 10379) (36864 * t + 31138),
    s_val (36864 * t + 31138) (18432 * t + 15569),
    s_val (18432 * t + 15569) (55296 * t + 46708),
    s_val (55296 * t + 46708) (27648 * t + 23354),
    s_val (27648 * t + 23354) (13824 * t + 11677),
    s_val (13824 * t + 11677) (41472 * t + 35032),
    s_val (41472 * t + 35032) (20736 * t + 17516),
    s_val (20736 * t + 17516) (10368 * t + 8758),
    s_val (10368 * t + 8758) (5184 * t + 4379)]
  omega
lemma desc_6951 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6951) < 8192 * t + 6951 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6951) (24576 * t + 20854),
    s_val (24576 * t + 20854) (12288 * t + 10427),
    s_val (12288 * t + 10427) (36864 * t + 31282),
    s_val (36864 * t + 31282) (18432 * t + 15641),
    s_val (18432 * t + 15641) (55296 * t + 46924),
    s_val (55296 * t + 46924) (27648 * t + 23462),
    s_val (27648 * t + 23462) (13824 * t + 11731),
    s_val (13824 * t + 11731) (41472 * t + 35194),
    s_val (41472 * t + 35194) (20736 * t + 17597),
    s_val (20736 * t + 17597) (62208 * t + 52792),
    s_val (62208 * t + 52792) (31104 * t + 26396),
    s_val (31104 * t + 26396) (15552 * t + 13198),
    s_val (15552 * t + 13198) (7776 * t + 6599)]
  omega
lemma desc_6983 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6983) < 8192 * t + 6983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6983) (24576 * t + 20950),
    s_val (24576 * t + 20950) (12288 * t + 10475),
    s_val (12288 * t + 10475) (36864 * t + 31426),
    s_val (36864 * t + 31426) (18432 * t + 15713),
    s_val (18432 * t + 15713) (55296 * t + 47140),
    s_val (55296 * t + 47140) (27648 * t + 23570),
    s_val (27648 * t + 23570) (13824 * t + 11785),
    s_val (13824 * t + 11785) (41472 * t + 35356),
    s_val (41472 * t + 35356) (20736 * t + 17678),
    s_val (20736 * t + 17678) (10368 * t + 8839),
    s_val (10368 * t + 8839) (31104 * t + 26518),
    s_val (31104 * t + 26518) (15552 * t + 13259),
    s_val (15552 * t + 13259) (46656 * t + 39778),
    s_val (46656 * t + 39778) (23328 * t + 19889),
    s_val (23328 * t + 19889) (69984 * t + 59668),
    s_val (69984 * t + 59668) (34992 * t + 29834),
    s_val (34992 * t + 29834) (17496 * t + 14917),
    s_val (17496 * t + 14917) (52488 * t + 44752),
    s_val (52488 * t + 44752) (26244 * t + 22376),
    s_val (26244 * t + 22376) (13122 * t + 11188),
    s_val (13122 * t + 11188) (6561 * t + 5594)]
  omega
lemma desc_7047 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7047) < 8192 * t + 7047 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7047) (24576 * t + 21142),
    s_val (24576 * t + 21142) (12288 * t + 10571),
    s_val (12288 * t + 10571) (36864 * t + 31714),
    s_val (36864 * t + 31714) (18432 * t + 15857),
    s_val (18432 * t + 15857) (55296 * t + 47572),
    s_val (55296 * t + 47572) (27648 * t + 23786),
    s_val (27648 * t + 23786) (13824 * t + 11893),
    s_val (13824 * t + 11893) (41472 * t + 35680),
    s_val (41472 * t + 35680) (20736 * t + 17840),
    s_val (20736 * t + 17840) (10368 * t + 8920),
    s_val (10368 * t + 8920) (5184 * t + 4460)]
  omega
lemma desc_7079 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7079) < 8192 * t + 7079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7079) (24576 * t + 21238),
    s_val (24576 * t + 21238) (12288 * t + 10619),
    s_val (12288 * t + 10619) (36864 * t + 31858),
    s_val (36864 * t + 31858) (18432 * t + 15929),
    s_val (18432 * t + 15929) (55296 * t + 47788),
    s_val (55296 * t + 47788) (27648 * t + 23894),
    s_val (27648 * t + 23894) (13824 * t + 11947),
    s_val (13824 * t + 11947) (41472 * t + 35842),
    s_val (41472 * t + 35842) (20736 * t + 17921),
    s_val (20736 * t + 17921) (62208 * t + 53764),
    s_val (62208 * t + 53764) (31104 * t + 26882),
    s_val (31104 * t + 26882) (15552 * t + 13441),
    s_val (15552 * t + 13441) (46656 * t + 40324),
    s_val (46656 * t + 40324) (23328 * t + 20162),
    s_val (23328 * t + 20162) (11664 * t + 10081),
    s_val (11664 * t + 10081) (34992 * t + 30244),
    s_val (34992 * t + 30244) (17496 * t + 15122),
    s_val (17496 * t + 15122) (8748 * t + 7561),
    s_val (8748 * t + 7561) (26244 * t + 22684),
    s_val (26244 * t + 22684) (13122 * t + 11342),
    s_val (13122 * t + 11342) (6561 * t + 5671)]
  omega
lemma desc_7111 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7111) < 8192 * t + 7111 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7111) (24576 * t + 21334),
    s_val (24576 * t + 21334) (12288 * t + 10667),
    s_val (12288 * t + 10667) (36864 * t + 32002),
    s_val (36864 * t + 32002) (18432 * t + 16001),
    s_val (18432 * t + 16001) (55296 * t + 48004),
    s_val (55296 * t + 48004) (27648 * t + 24002),
    s_val (27648 * t + 24002) (13824 * t + 12001),
    s_val (13824 * t + 12001) (41472 * t + 36004),
    s_val (41472 * t + 36004) (20736 * t + 18002),
    s_val (20736 * t + 18002) (10368 * t + 9001),
    s_val (10368 * t + 9001) (31104 * t + 27004),
    s_val (31104 * t + 27004) (15552 * t + 13502),
    s_val (15552 * t + 13502) (7776 * t + 6751)]
  omega
lemma desc_7143 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7143) < 8192 * t + 7143 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7143) (24576 * t + 21430),
    s_val (24576 * t + 21430) (12288 * t + 10715),
    s_val (12288 * t + 10715) (36864 * t + 32146),
    s_val (36864 * t + 32146) (18432 * t + 16073),
    s_val (18432 * t + 16073) (55296 * t + 48220),
    s_val (55296 * t + 48220) (27648 * t + 24110),
    s_val (27648 * t + 24110) (13824 * t + 12055),
    s_val (13824 * t + 12055) (41472 * t + 36166),
    s_val (41472 * t + 36166) (20736 * t + 18083),
    s_val (20736 * t + 18083) (62208 * t + 54250),
    s_val (62208 * t + 54250) (31104 * t + 27125),
    s_val (31104 * t + 27125) (93312 * t + 81376),
    s_val (93312 * t + 81376) (46656 * t + 40688),
    s_val (46656 * t + 40688) (23328 * t + 20344),
    s_val (23328 * t + 20344) (11664 * t + 10172),
    s_val (11664 * t + 10172) (5832 * t + 5086)]
  omega
lemma desc_7175 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7175) < 8192 * t + 7175 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7175) (24576 * t + 21526),
    s_val (24576 * t + 21526) (12288 * t + 10763),
    s_val (12288 * t + 10763) (36864 * t + 32290),
    s_val (36864 * t + 32290) (18432 * t + 16145),
    s_val (18432 * t + 16145) (55296 * t + 48436),
    s_val (55296 * t + 48436) (27648 * t + 24218),
    s_val (27648 * t + 24218) (13824 * t + 12109),
    s_val (13824 * t + 12109) (41472 * t + 36328),
    s_val (41472 * t + 36328) (20736 * t + 18164),
    s_val (20736 * t + 18164) (10368 * t + 9082),
    s_val (10368 * t + 9082) (5184 * t + 4541)]
  omega
lemma desc_7207 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7207) < 8192 * t + 7207 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7207) (24576 * t + 21622),
    s_val (24576 * t + 21622) (12288 * t + 10811),
    s_val (12288 * t + 10811) (36864 * t + 32434),
    s_val (36864 * t + 32434) (18432 * t + 16217),
    s_val (18432 * t + 16217) (55296 * t + 48652),
    s_val (55296 * t + 48652) (27648 * t + 24326),
    s_val (27648 * t + 24326) (13824 * t + 12163),
    s_val (13824 * t + 12163) (41472 * t + 36490),
    s_val (41472 * t + 36490) (20736 * t + 18245),
    s_val (20736 * t + 18245) (62208 * t + 54736),
    s_val (62208 * t + 54736) (31104 * t + 27368),
    s_val (31104 * t + 27368) (15552 * t + 13684),
    s_val (15552 * t + 13684) (7776 * t + 6842)]
  omega
lemma desc_7239 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7239) < 8192 * t + 7239 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7239) (24576 * t + 21718),
    s_val (24576 * t + 21718) (12288 * t + 10859),
    s_val (12288 * t + 10859) (36864 * t + 32578),
    s_val (36864 * t + 32578) (18432 * t + 16289),
    s_val (18432 * t + 16289) (55296 * t + 48868),
    s_val (55296 * t + 48868) (27648 * t + 24434),
    s_val (27648 * t + 24434) (13824 * t + 12217),
    s_val (13824 * t + 12217) (41472 * t + 36652),
    s_val (41472 * t + 36652) (20736 * t + 18326),
    s_val (20736 * t + 18326) (10368 * t + 9163),
    s_val (10368 * t + 9163) (31104 * t + 27490),
    s_val (31104 * t + 27490) (15552 * t + 13745),
    s_val (15552 * t + 13745) (46656 * t + 41236),
    s_val (46656 * t + 41236) (23328 * t + 20618),
    s_val (23328 * t + 20618) (11664 * t + 10309),
    s_val (11664 * t + 10309) (34992 * t + 30928),
    s_val (34992 * t + 30928) (17496 * t + 15464),
    s_val (17496 * t + 15464) (8748 * t + 7732),
    s_val (8748 * t + 7732) (4374 * t + 3866)]
  omega
lemma desc_7303 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7303) < 8192 * t + 7303 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7303) (24576 * t + 21910),
    s_val (24576 * t + 21910) (12288 * t + 10955),
    s_val (12288 * t + 10955) (36864 * t + 32866),
    s_val (36864 * t + 32866) (18432 * t + 16433),
    s_val (18432 * t + 16433) (55296 * t + 49300),
    s_val (55296 * t + 49300) (27648 * t + 24650),
    s_val (27648 * t + 24650) (13824 * t + 12325),
    s_val (13824 * t + 12325) (41472 * t + 36976),
    s_val (41472 * t + 36976) (20736 * t + 18488),
    s_val (20736 * t + 18488) (10368 * t + 9244),
    s_val (10368 * t + 9244) (5184 * t + 4622)]
  omega
lemma desc_7367 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7367) < 8192 * t + 7367 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7367) (24576 * t + 22102),
    s_val (24576 * t + 22102) (12288 * t + 11051),
    s_val (12288 * t + 11051) (36864 * t + 33154),
    s_val (36864 * t + 33154) (18432 * t + 16577),
    s_val (18432 * t + 16577) (55296 * t + 49732),
    s_val (55296 * t + 49732) (27648 * t + 24866),
    s_val (27648 * t + 24866) (13824 * t + 12433),
    s_val (13824 * t + 12433) (41472 * t + 37300),
    s_val (41472 * t + 37300) (20736 * t + 18650),
    s_val (20736 * t + 18650) (10368 * t + 9325),
    s_val (10368 * t + 9325) (31104 * t + 27976),
    s_val (31104 * t + 27976) (15552 * t + 13988),
    s_val (15552 * t + 13988) (7776 * t + 6994)]
  omega
lemma desc_7399 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7399) < 8192 * t + 7399 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7399) (24576 * t + 22198),
    s_val (24576 * t + 22198) (12288 * t + 11099),
    s_val (12288 * t + 11099) (36864 * t + 33298),
    s_val (36864 * t + 33298) (18432 * t + 16649),
    s_val (18432 * t + 16649) (55296 * t + 49948),
    s_val (55296 * t + 49948) (27648 * t + 24974),
    s_val (27648 * t + 24974) (13824 * t + 12487),
    s_val (13824 * t + 12487) (41472 * t + 37462),
    s_val (41472 * t + 37462) (20736 * t + 18731),
    s_val (20736 * t + 18731) (62208 * t + 56194),
    s_val (62208 * t + 56194) (31104 * t + 28097),
    s_val (31104 * t + 28097) (93312 * t + 84292),
    s_val (93312 * t + 84292) (46656 * t + 42146),
    s_val (46656 * t + 42146) (23328 * t + 21073),
    s_val (23328 * t + 21073) (69984 * t + 63220),
    s_val (69984 * t + 63220) (34992 * t + 31610),
    s_val (34992 * t + 31610) (17496 * t + 15805),
    s_val (17496 * t + 15805) (52488 * t + 47416),
    s_val (52488 * t + 47416) (26244 * t + 23708),
    s_val (26244 * t + 23708) (13122 * t + 11854),
    s_val (13122 * t + 11854) (6561 * t + 5927)]
  omega
lemma desc_7431 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7431) < 8192 * t + 7431 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7431) (24576 * t + 22294),
    s_val (24576 * t + 22294) (12288 * t + 11147),
    s_val (12288 * t + 11147) (36864 * t + 33442),
    s_val (36864 * t + 33442) (18432 * t + 16721),
    s_val (18432 * t + 16721) (55296 * t + 50164),
    s_val (55296 * t + 50164) (27648 * t + 25082),
    s_val (27648 * t + 25082) (13824 * t + 12541),
    s_val (13824 * t + 12541) (41472 * t + 37624),
    s_val (41472 * t + 37624) (20736 * t + 18812),
    s_val (20736 * t + 18812) (10368 * t + 9406),
    s_val (10368 * t + 9406) (5184 * t + 4703)]
  omega
lemma desc_7463 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7463) < 8192 * t + 7463 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7463) (24576 * t + 22390),
    s_val (24576 * t + 22390) (12288 * t + 11195),
    s_val (12288 * t + 11195) (36864 * t + 33586),
    s_val (36864 * t + 33586) (18432 * t + 16793),
    s_val (18432 * t + 16793) (55296 * t + 50380),
    s_val (55296 * t + 50380) (27648 * t + 25190),
    s_val (27648 * t + 25190) (13824 * t + 12595),
    s_val (13824 * t + 12595) (41472 * t + 37786),
    s_val (41472 * t + 37786) (20736 * t + 18893),
    s_val (20736 * t + 18893) (62208 * t + 56680),
    s_val (62208 * t + 56680) (31104 * t + 28340),
    s_val (31104 * t + 28340) (15552 * t + 14170),
    s_val (15552 * t + 14170) (7776 * t + 7085)]
  omega
lemma desc_7495 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7495) < 8192 * t + 7495 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7495) (24576 * t + 22486),
    s_val (24576 * t + 22486) (12288 * t + 11243),
    s_val (12288 * t + 11243) (36864 * t + 33730),
    s_val (36864 * t + 33730) (18432 * t + 16865),
    s_val (18432 * t + 16865) (55296 * t + 50596),
    s_val (55296 * t + 50596) (27648 * t + 25298),
    s_val (27648 * t + 25298) (13824 * t + 12649),
    s_val (13824 * t + 12649) (41472 * t + 37948),
    s_val (41472 * t + 37948) (20736 * t + 18974),
    s_val (20736 * t + 18974) (10368 * t + 9487),
    s_val (10368 * t + 9487) (31104 * t + 28462),
    s_val (31104 * t + 28462) (15552 * t + 14231),
    s_val (15552 * t + 14231) (46656 * t + 42694),
    s_val (46656 * t + 42694) (23328 * t + 21347),
    s_val (23328 * t + 21347) (69984 * t + 64042),
    s_val (69984 * t + 64042) (34992 * t + 32021),
    s_val (34992 * t + 32021) (104976 * t + 96064),
    s_val (104976 * t + 96064) (52488 * t + 48032),
    s_val (52488 * t + 48032) (26244 * t + 24016),
    s_val (26244 * t + 24016) (13122 * t + 12008),
    s_val (13122 * t + 12008) (6561 * t + 6004)]
  omega
lemma desc_7559 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7559) < 8192 * t + 7559 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7559) (24576 * t + 22678),
    s_val (24576 * t + 22678) (12288 * t + 11339),
    s_val (12288 * t + 11339) (36864 * t + 34018),
    s_val (36864 * t + 34018) (18432 * t + 17009),
    s_val (18432 * t + 17009) (55296 * t + 51028),
    s_val (55296 * t + 51028) (27648 * t + 25514),
    s_val (27648 * t + 25514) (13824 * t + 12757),
    s_val (13824 * t + 12757) (41472 * t + 38272),
    s_val (41472 * t + 38272) (20736 * t + 19136),
    s_val (20736 * t + 19136) (10368 * t + 9568),
    s_val (10368 * t + 9568) (5184 * t + 4784)]
  omega
lemma desc_7591 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7591) < 8192 * t + 7591 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7591) (24576 * t + 22774),
    s_val (24576 * t + 22774) (12288 * t + 11387),
    s_val (12288 * t + 11387) (36864 * t + 34162),
    s_val (36864 * t + 34162) (18432 * t + 17081),
    s_val (18432 * t + 17081) (55296 * t + 51244),
    s_val (55296 * t + 51244) (27648 * t + 25622),
    s_val (27648 * t + 25622) (13824 * t + 12811),
    s_val (13824 * t + 12811) (41472 * t + 38434),
    s_val (41472 * t + 38434) (20736 * t + 19217),
    s_val (20736 * t + 19217) (62208 * t + 57652),
    s_val (62208 * t + 57652) (31104 * t + 28826),
    s_val (31104 * t + 28826) (15552 * t + 14413),
    s_val (15552 * t + 14413) (46656 * t + 43240),
    s_val (46656 * t + 43240) (23328 * t + 21620),
    s_val (23328 * t + 21620) (11664 * t + 10810),
    s_val (11664 * t + 10810) (5832 * t + 5405)]
  omega
lemma desc_7623 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7623) < 8192 * t + 7623 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7623) (24576 * t + 22870),
    s_val (24576 * t + 22870) (12288 * t + 11435),
    s_val (12288 * t + 11435) (36864 * t + 34306),
    s_val (36864 * t + 34306) (18432 * t + 17153),
    s_val (18432 * t + 17153) (55296 * t + 51460),
    s_val (55296 * t + 51460) (27648 * t + 25730),
    s_val (27648 * t + 25730) (13824 * t + 12865),
    s_val (13824 * t + 12865) (41472 * t + 38596),
    s_val (41472 * t + 38596) (20736 * t + 19298),
    s_val (20736 * t + 19298) (10368 * t + 9649),
    s_val (10368 * t + 9649) (31104 * t + 28948),
    s_val (31104 * t + 28948) (15552 * t + 14474),
    s_val (15552 * t + 14474) (7776 * t + 7237)]
  omega
lemma desc_7655 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7655) < 8192 * t + 7655 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7655) (24576 * t + 22966),
    s_val (24576 * t + 22966) (12288 * t + 11483),
    s_val (12288 * t + 11483) (36864 * t + 34450),
    s_val (36864 * t + 34450) (18432 * t + 17225),
    s_val (18432 * t + 17225) (55296 * t + 51676),
    s_val (55296 * t + 51676) (27648 * t + 25838),
    s_val (27648 * t + 25838) (13824 * t + 12919),
    s_val (13824 * t + 12919) (41472 * t + 38758),
    s_val (41472 * t + 38758) (20736 * t + 19379),
    s_val (20736 * t + 19379) (62208 * t + 58138),
    s_val (62208 * t + 58138) (31104 * t + 29069),
    s_val (31104 * t + 29069) (93312 * t + 87208),
    s_val (93312 * t + 87208) (46656 * t + 43604),
    s_val (46656 * t + 43604) (23328 * t + 21802),
    s_val (23328 * t + 21802) (11664 * t + 10901),
    s_val (11664 * t + 10901) (34992 * t + 32704),
    s_val (34992 * t + 32704) (17496 * t + 16352),
    s_val (17496 * t + 16352) (8748 * t + 8176),
    s_val (8748 * t + 8176) (4374 * t + 4088)]
  omega
lemma desc_7687 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7687) < 8192 * t + 7687 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7687) (24576 * t + 23062),
    s_val (24576 * t + 23062) (12288 * t + 11531),
    s_val (12288 * t + 11531) (36864 * t + 34594),
    s_val (36864 * t + 34594) (18432 * t + 17297),
    s_val (18432 * t + 17297) (55296 * t + 51892),
    s_val (55296 * t + 51892) (27648 * t + 25946),
    s_val (27648 * t + 25946) (13824 * t + 12973),
    s_val (13824 * t + 12973) (41472 * t + 38920),
    s_val (41472 * t + 38920) (20736 * t + 19460),
    s_val (20736 * t + 19460) (10368 * t + 9730),
    s_val (10368 * t + 9730) (5184 * t + 4865)]
  omega
lemma desc_7719 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7719) < 8192 * t + 7719 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7719) (24576 * t + 23158),
    s_val (24576 * t + 23158) (12288 * t + 11579),
    s_val (12288 * t + 11579) (36864 * t + 34738),
    s_val (36864 * t + 34738) (18432 * t + 17369),
    s_val (18432 * t + 17369) (55296 * t + 52108),
    s_val (55296 * t + 52108) (27648 * t + 26054),
    s_val (27648 * t + 26054) (13824 * t + 13027),
    s_val (13824 * t + 13027) (41472 * t + 39082),
    s_val (41472 * t + 39082) (20736 * t + 19541),
    s_val (20736 * t + 19541) (62208 * t + 58624),
    s_val (62208 * t + 58624) (31104 * t + 29312),
    s_val (31104 * t + 29312) (15552 * t + 14656),
    s_val (15552 * t + 14656) (7776 * t + 7328)]
  omega
lemma desc_7751 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7751) < 8192 * t + 7751 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7751) (24576 * t + 23254),
    s_val (24576 * t + 23254) (12288 * t + 11627),
    s_val (12288 * t + 11627) (36864 * t + 34882),
    s_val (36864 * t + 34882) (18432 * t + 17441),
    s_val (18432 * t + 17441) (55296 * t + 52324),
    s_val (55296 * t + 52324) (27648 * t + 26162),
    s_val (27648 * t + 26162) (13824 * t + 13081),
    s_val (13824 * t + 13081) (41472 * t + 39244),
    s_val (41472 * t + 39244) (20736 * t + 19622),
    s_val (20736 * t + 19622) (10368 * t + 9811),
    s_val (10368 * t + 9811) (31104 * t + 29434),
    s_val (31104 * t + 29434) (15552 * t + 14717),
    s_val (15552 * t + 14717) (46656 * t + 44152),
    s_val (46656 * t + 44152) (23328 * t + 22076),
    s_val (23328 * t + 22076) (11664 * t + 11038),
    s_val (11664 * t + 11038) (5832 * t + 5519)]
  omega
lemma desc_7815 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7815) < 8192 * t + 7815 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7815) (24576 * t + 23446),
    s_val (24576 * t + 23446) (12288 * t + 11723),
    s_val (12288 * t + 11723) (36864 * t + 35170),
    s_val (36864 * t + 35170) (18432 * t + 17585),
    s_val (18432 * t + 17585) (55296 * t + 52756),
    s_val (55296 * t + 52756) (27648 * t + 26378),
    s_val (27648 * t + 26378) (13824 * t + 13189),
    s_val (13824 * t + 13189) (41472 * t + 39568),
    s_val (41472 * t + 39568) (20736 * t + 19784),
    s_val (20736 * t + 19784) (10368 * t + 9892),
    s_val (10368 * t + 9892) (5184 * t + 4946)]
  omega
lemma desc_7847 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7847) < 8192 * t + 7847 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7847) (24576 * t + 23542),
    s_val (24576 * t + 23542) (12288 * t + 11771),
    s_val (12288 * t + 11771) (36864 * t + 35314),
    s_val (36864 * t + 35314) (18432 * t + 17657),
    s_val (18432 * t + 17657) (55296 * t + 52972),
    s_val (55296 * t + 52972) (27648 * t + 26486),
    s_val (27648 * t + 26486) (13824 * t + 13243),
    s_val (13824 * t + 13243) (41472 * t + 39730),
    s_val (41472 * t + 39730) (20736 * t + 19865),
    s_val (20736 * t + 19865) (62208 * t + 59596),
    s_val (62208 * t + 59596) (31104 * t + 29798),
    s_val (31104 * t + 29798) (15552 * t + 14899),
    s_val (15552 * t + 14899) (46656 * t + 44698),
    s_val (46656 * t + 44698) (23328 * t + 22349),
    s_val (23328 * t + 22349) (69984 * t + 67048),
    s_val (69984 * t + 67048) (34992 * t + 33524),
    s_val (34992 * t + 33524) (17496 * t + 16762),
    s_val (17496 * t + 16762) (8748 * t + 8381),
    s_val (8748 * t + 8381) (26244 * t + 25144),
    s_val (26244 * t + 25144) (13122 * t + 12572),
    s_val (13122 * t + 12572) (6561 * t + 6286)]
  omega
lemma desc_7879 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7879) < 8192 * t + 7879 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7879) (24576 * t + 23638),
    s_val (24576 * t + 23638) (12288 * t + 11819),
    s_val (12288 * t + 11819) (36864 * t + 35458),
    s_val (36864 * t + 35458) (18432 * t + 17729),
    s_val (18432 * t + 17729) (55296 * t + 53188),
    s_val (55296 * t + 53188) (27648 * t + 26594),
    s_val (27648 * t + 26594) (13824 * t + 13297),
    s_val (13824 * t + 13297) (41472 * t + 39892),
    s_val (41472 * t + 39892) (20736 * t + 19946),
    s_val (20736 * t + 19946) (10368 * t + 9973),
    s_val (10368 * t + 9973) (31104 * t + 29920),
    s_val (31104 * t + 29920) (15552 * t + 14960),
    s_val (15552 * t + 14960) (7776 * t + 7480)]
  omega
lemma desc_7911 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7911) < 8192 * t + 7911 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7911) (24576 * t + 23734),
    s_val (24576 * t + 23734) (12288 * t + 11867),
    s_val (12288 * t + 11867) (36864 * t + 35602),
    s_val (36864 * t + 35602) (18432 * t + 17801),
    s_val (18432 * t + 17801) (55296 * t + 53404),
    s_val (55296 * t + 53404) (27648 * t + 26702),
    s_val (27648 * t + 26702) (13824 * t + 13351),
    s_val (13824 * t + 13351) (41472 * t + 40054),
    s_val (41472 * t + 40054) (20736 * t + 20027),
    s_val (20736 * t + 20027) (62208 * t + 60082),
    s_val (62208 * t + 60082) (31104 * t + 30041),
    s_val (31104 * t + 30041) (93312 * t + 90124),
    s_val (93312 * t + 90124) (46656 * t + 45062),
    s_val (46656 * t + 45062) (23328 * t + 22531),
    s_val (23328 * t + 22531) (69984 * t + 67594),
    s_val (69984 * t + 67594) (34992 * t + 33797),
    s_val (34992 * t + 33797) (104976 * t + 101392),
    s_val (104976 * t + 101392) (52488 * t + 50696),
    s_val (52488 * t + 50696) (26244 * t + 25348),
    s_val (26244 * t + 25348) (13122 * t + 12674),
    s_val (13122 * t + 12674) (6561 * t + 6337)]
  omega
lemma desc_7943 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7943) < 8192 * t + 7943 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7943) (24576 * t + 23830),
    s_val (24576 * t + 23830) (12288 * t + 11915),
    s_val (12288 * t + 11915) (36864 * t + 35746),
    s_val (36864 * t + 35746) (18432 * t + 17873),
    s_val (18432 * t + 17873) (55296 * t + 53620),
    s_val (55296 * t + 53620) (27648 * t + 26810),
    s_val (27648 * t + 26810) (13824 * t + 13405),
    s_val (13824 * t + 13405) (41472 * t + 40216),
    s_val (41472 * t + 40216) (20736 * t + 20108),
    s_val (20736 * t + 20108) (10368 * t + 10054),
    s_val (10368 * t + 10054) (5184 * t + 5027)]
  omega
lemma desc_7975 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7975) < 8192 * t + 7975 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7975) (24576 * t + 23926),
    s_val (24576 * t + 23926) (12288 * t + 11963),
    s_val (12288 * t + 11963) (36864 * t + 35890),
    s_val (36864 * t + 35890) (18432 * t + 17945),
    s_val (18432 * t + 17945) (55296 * t + 53836),
    s_val (55296 * t + 53836) (27648 * t + 26918),
    s_val (27648 * t + 26918) (13824 * t + 13459),
    s_val (13824 * t + 13459) (41472 * t + 40378),
    s_val (41472 * t + 40378) (20736 * t + 20189),
    s_val (20736 * t + 20189) (62208 * t + 60568),
    s_val (62208 * t + 60568) (31104 * t + 30284),
    s_val (31104 * t + 30284) (15552 * t + 15142),
    s_val (15552 * t + 15142) (7776 * t + 7571)]
  omega
lemma desc_8007 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8007) < 8192 * t + 8007 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8007) (24576 * t + 24022),
    s_val (24576 * t + 24022) (12288 * t + 12011),
    s_val (12288 * t + 12011) (36864 * t + 36034),
    s_val (36864 * t + 36034) (18432 * t + 18017),
    s_val (18432 * t + 18017) (55296 * t + 54052),
    s_val (55296 * t + 54052) (27648 * t + 27026),
    s_val (27648 * t + 27026) (13824 * t + 13513),
    s_val (13824 * t + 13513) (41472 * t + 40540),
    s_val (41472 * t + 40540) (20736 * t + 20270),
    s_val (20736 * t + 20270) (10368 * t + 10135),
    s_val (10368 * t + 10135) (31104 * t + 30406),
    s_val (31104 * t + 30406) (15552 * t + 15203),
    s_val (15552 * t + 15203) (46656 * t + 45610),
    s_val (46656 * t + 45610) (23328 * t + 22805),
    s_val (23328 * t + 22805) (69984 * t + 68416),
    s_val (69984 * t + 68416) (34992 * t + 34208),
    s_val (34992 * t + 34208) (17496 * t + 17104),
    s_val (17496 * t + 17104) (8748 * t + 8552),
    s_val (8748 * t + 8552) (4374 * t + 4276)]
  omega
lemma desc_8071 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8071) < 8192 * t + 8071 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8071) (24576 * t + 24214),
    s_val (24576 * t + 24214) (12288 * t + 12107),
    s_val (12288 * t + 12107) (36864 * t + 36322),
    s_val (36864 * t + 36322) (18432 * t + 18161),
    s_val (18432 * t + 18161) (55296 * t + 54484),
    s_val (55296 * t + 54484) (27648 * t + 27242),
    s_val (27648 * t + 27242) (13824 * t + 13621),
    s_val (13824 * t + 13621) (41472 * t + 40864),
    s_val (41472 * t + 40864) (20736 * t + 20432),
    s_val (20736 * t + 20432) (10368 * t + 10216),
    s_val (10368 * t + 10216) (5184 * t + 5108)]
  omega
lemma desc_8103 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8103) < 8192 * t + 8103 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8103) (24576 * t + 24310),
    s_val (24576 * t + 24310) (12288 * t + 12155),
    s_val (12288 * t + 12155) (36864 * t + 36466),
    s_val (36864 * t + 36466) (18432 * t + 18233),
    s_val (18432 * t + 18233) (55296 * t + 54700),
    s_val (55296 * t + 54700) (27648 * t + 27350),
    s_val (27648 * t + 27350) (13824 * t + 13675),
    s_val (13824 * t + 13675) (41472 * t + 41026),
    s_val (41472 * t + 41026) (20736 * t + 20513),
    s_val (20736 * t + 20513) (62208 * t + 61540),
    s_val (62208 * t + 61540) (31104 * t + 30770),
    s_val (31104 * t + 30770) (15552 * t + 15385),
    s_val (15552 * t + 15385) (46656 * t + 46156),
    s_val (46656 * t + 46156) (23328 * t + 23078),
    s_val (23328 * t + 23078) (11664 * t + 11539),
    s_val (11664 * t + 11539) (34992 * t + 34618),
    s_val (34992 * t + 34618) (17496 * t + 17309),
    s_val (17496 * t + 17309) (52488 * t + 51928),
    s_val (52488 * t + 51928) (26244 * t + 25964),
    s_val (26244 * t + 25964) (13122 * t + 12982),
    s_val (13122 * t + 12982) (6561 * t + 6491)]
  omega
lemma desc_8135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8135) < 8192 * t + 8135 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8135) (24576 * t + 24406),
    s_val (24576 * t + 24406) (12288 * t + 12203),
    s_val (12288 * t + 12203) (36864 * t + 36610),
    s_val (36864 * t + 36610) (18432 * t + 18305),
    s_val (18432 * t + 18305) (55296 * t + 54916),
    s_val (55296 * t + 54916) (27648 * t + 27458),
    s_val (27648 * t + 27458) (13824 * t + 13729),
    s_val (13824 * t + 13729) (41472 * t + 41188),
    s_val (41472 * t + 41188) (20736 * t + 20594),
    s_val (20736 * t + 20594) (10368 * t + 10297),
    s_val (10368 * t + 10297) (31104 * t + 30892),
    s_val (31104 * t + 30892) (15552 * t + 15446),
    s_val (15552 * t + 15446) (7776 * t + 7723)]
  omega
lemma desc_8167 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8167) < 8192 * t + 8167 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8167) (24576 * t + 24502),
    s_val (24576 * t + 24502) (12288 * t + 12251),
    s_val (12288 * t + 12251) (36864 * t + 36754),
    s_val (36864 * t + 36754) (18432 * t + 18377),
    s_val (18432 * t + 18377) (55296 * t + 55132),
    s_val (55296 * t + 55132) (27648 * t + 27566),
    s_val (27648 * t + 27566) (13824 * t + 13783),
    s_val (13824 * t + 13783) (41472 * t + 41350),
    s_val (41472 * t + 41350) (20736 * t + 20675),
    s_val (20736 * t + 20675) (62208 * t + 62026),
    s_val (62208 * t + 62026) (31104 * t + 31013),
    s_val (31104 * t + 31013) (93312 * t + 93040),
    s_val (93312 * t + 93040) (46656 * t + 46520),
    s_val (46656 * t + 46520) (23328 * t + 23260),
    s_val (23328 * t + 23260) (11664 * t + 11630),
    s_val (11664 * t + 11630) (5832 * t + 5815)]
  omega

set_option maxRecDepth 20000 in
lemma mem_to_or {n : ℕ}
    (h : n % 8192 ∈ ([7, 39, 135, 199, 231, 263, 295, 391, 423, 455, 519, 551, 583, 615, 647, 679, 711, 775, 807, 903, 935, 967, 999, 1031, 1063, 1159, 1191, 1223, 1287, 1319, 1415, 1447, 1479, 1543, 1575, 1607, 1671, 1703, 1735, 1799, 1831, 1927, 1991, 2023, 2055, 2087, 2183, 2247, 2311, 2343, 2439, 2471, 2503, 2567, 2599, 2631, 2663, 2695, 2759, 2823, 2855, 2951, 3015, 3047, 3079, 3111, 3143, 3207, 3271, 3335, 3367, 3463, 3495, 3527, 3559, 3591, 3623, 3655, 3687, 3719, 3783, 3847, 3879, 3911, 3975, 4039, 4071, 4103, 4135, 4199, 4231, 4295, 4327, 4359, 4391, 4455, 4487, 4519, 4551, 4615, 4647, 4679, 4711, 4743, 4807, 4871, 4903, 4999, 5031, 5063, 5095, 5127, 5159, 5191, 5255, 5319, 5383, 5415, 5511, 5543, 5575, 5607, 5639, 5671, 5703, 5767, 5799, 5831, 5895, 5927, 5959, 6023, 6087, 6119, 6151, 6183, 6215, 6279, 6343, 6375, 6407, 6439, 6535, 6567, 6599, 6631, 6663, 6695, 6727, 6791, 6855, 6919, 6951, 6983, 7047, 7079, 7111, 7143, 7175, 7207, 7239, 7303, 7367, 7399, 7431, 7463, 7495, 7559, 7591, 7623, 7655, 7687, 7719, 7751, 7815, 7847, 7879, 7911, 7943, 7975, 8007, 8071, 8103, 8135, 8167] : List ℕ)) :
    n % 8192 = 7 ∨ n % 8192 = 39 ∨ n % 8192 = 135 ∨ n % 8192 = 199 ∨ n % 8192 = 231 ∨ n % 8192 = 263 ∨ n % 8192 = 295 ∨ n % 8192 = 391 ∨ n % 8192 = 423 ∨ n % 8192 = 455 ∨ n % 8192 = 519 ∨ n % 8192 = 551 ∨ n % 8192 = 583 ∨ n % 8192 = 615 ∨ n % 8192 = 647 ∨ n % 8192 = 679 ∨ n % 8192 = 711 ∨ n % 8192 = 775 ∨ n % 8192 = 807 ∨ n % 8192 = 903 ∨ n % 8192 = 935 ∨ n % 8192 = 967 ∨ n % 8192 = 999 ∨ n % 8192 = 1031 ∨ n % 8192 = 1063 ∨ n % 8192 = 1159 ∨ n % 8192 = 1191 ∨ n % 8192 = 1223 ∨ n % 8192 = 1287 ∨ n % 8192 = 1319 ∨ n % 8192 = 1415 ∨ n % 8192 = 1447 ∨ n % 8192 = 1479 ∨ n % 8192 = 1543 ∨ n % 8192 = 1575 ∨ n % 8192 = 1607 ∨ n % 8192 = 1671 ∨ n % 8192 = 1703 ∨ n % 8192 = 1735 ∨ n % 8192 = 1799 ∨ n % 8192 = 1831 ∨ n % 8192 = 1927 ∨ n % 8192 = 1991 ∨ n % 8192 = 2023 ∨ n % 8192 = 2055 ∨ n % 8192 = 2087 ∨ n % 8192 = 2183 ∨ n % 8192 = 2247 ∨ n % 8192 = 2311 ∨ n % 8192 = 2343 ∨ n % 8192 = 2439 ∨ n % 8192 = 2471 ∨ n % 8192 = 2503 ∨ n % 8192 = 2567 ∨ n % 8192 = 2599 ∨ n % 8192 = 2631 ∨ n % 8192 = 2663 ∨ n % 8192 = 2695 ∨ n % 8192 = 2759 ∨ n % 8192 = 2823 ∨ n % 8192 = 2855 ∨ n % 8192 = 2951 ∨ n % 8192 = 3015 ∨ n % 8192 = 3047 ∨ n % 8192 = 3079 ∨ n % 8192 = 3111 ∨ n % 8192 = 3143 ∨ n % 8192 = 3207 ∨ n % 8192 = 3271 ∨ n % 8192 = 3335 ∨ n % 8192 = 3367 ∨ n % 8192 = 3463 ∨ n % 8192 = 3495 ∨ n % 8192 = 3527 ∨ n % 8192 = 3559 ∨ n % 8192 = 3591 ∨ n % 8192 = 3623 ∨ n % 8192 = 3655 ∨ n % 8192 = 3687 ∨ n % 8192 = 3719 ∨ n % 8192 = 3783 ∨ n % 8192 = 3847 ∨ n % 8192 = 3879 ∨ n % 8192 = 3911 ∨ n % 8192 = 3975 ∨ n % 8192 = 4039 ∨ n % 8192 = 4071 ∨ n % 8192 = 4103 ∨ n % 8192 = 4135 ∨ n % 8192 = 4199 ∨ n % 8192 = 4231 ∨ n % 8192 = 4295 ∨ n % 8192 = 4327 ∨ n % 8192 = 4359 ∨ n % 8192 = 4391 ∨ n % 8192 = 4455 ∨ n % 8192 = 4487 ∨ n % 8192 = 4519 ∨ n % 8192 = 4551 ∨ n % 8192 = 4615 ∨ n % 8192 = 4647 ∨ n % 8192 = 4679 ∨ n % 8192 = 4711 ∨ n % 8192 = 4743 ∨ n % 8192 = 4807 ∨ n % 8192 = 4871 ∨ n % 8192 = 4903 ∨ n % 8192 = 4999 ∨ n % 8192 = 5031 ∨ n % 8192 = 5063 ∨ n % 8192 = 5095 ∨ n % 8192 = 5127 ∨ n % 8192 = 5159 ∨ n % 8192 = 5191 ∨ n % 8192 = 5255 ∨ n % 8192 = 5319 ∨ n % 8192 = 5383 ∨ n % 8192 = 5415 ∨ n % 8192 = 5511 ∨ n % 8192 = 5543 ∨ n % 8192 = 5575 ∨ n % 8192 = 5607 ∨ n % 8192 = 5639 ∨ n % 8192 = 5671 ∨ n % 8192 = 5703 ∨ n % 8192 = 5767 ∨ n % 8192 = 5799 ∨ n % 8192 = 5831 ∨ n % 8192 = 5895 ∨ n % 8192 = 5927 ∨ n % 8192 = 5959 ∨ n % 8192 = 6023 ∨ n % 8192 = 6087 ∨ n % 8192 = 6119 ∨ n % 8192 = 6151 ∨ n % 8192 = 6183 ∨ n % 8192 = 6215 ∨ n % 8192 = 6279 ∨ n % 8192 = 6343 ∨ n % 8192 = 6375 ∨ n % 8192 = 6407 ∨ n % 8192 = 6439 ∨ n % 8192 = 6535 ∨ n % 8192 = 6567 ∨ n % 8192 = 6599 ∨ n % 8192 = 6631 ∨ n % 8192 = 6663 ∨ n % 8192 = 6695 ∨ n % 8192 = 6727 ∨ n % 8192 = 6791 ∨ n % 8192 = 6855 ∨ n % 8192 = 6919 ∨ n % 8192 = 6951 ∨ n % 8192 = 6983 ∨ n % 8192 = 7047 ∨ n % 8192 = 7079 ∨ n % 8192 = 7111 ∨ n % 8192 = 7143 ∨ n % 8192 = 7175 ∨ n % 8192 = 7207 ∨ n % 8192 = 7239 ∨ n % 8192 = 7303 ∨ n % 8192 = 7367 ∨ n % 8192 = 7399 ∨ n % 8192 = 7431 ∨ n % 8192 = 7463 ∨ n % 8192 = 7495 ∨ n % 8192 = 7559 ∨ n % 8192 = 7591 ∨ n % 8192 = 7623 ∨ n % 8192 = 7655 ∨ n % 8192 = 7687 ∨ n % 8192 = 7719 ∨ n % 8192 = 7751 ∨ n % 8192 = 7815 ∨ n % 8192 = 7847 ∨ n % 8192 = 7879 ∨ n % 8192 = 7911 ∨ n % 8192 = 7943 ∨ n % 8192 = 7975 ∨ n % 8192 = 8007 ∨ n % 8192 = 8071 ∨ n % 8192 = 8103 ∨ n % 8192 = 8135 ∨ n % 8192 = 8167 := by
  simpa [List.mem_cons, List.mem_singleton] using h

theorem main_proof : OMA.R_oeis_a006370_R1_H1_R1.H1 := by
  intro n h32 hlist
  have hor := mem_to_or hlist
  rcases hor with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ht : n = 8192 * (n / 8192) + 7 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 39 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_39 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 199 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_199 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 231 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_231 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 263 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_263 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 295 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_295 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 391 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_391 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 423 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_423 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 519 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_519 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 551 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_551 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 583 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_583 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 615 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_615 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 647 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_647 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 679 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_679 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 711 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_711 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 775 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_775 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 807 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_807 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 935 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_935 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 967 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_967 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 999 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_999 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1031 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1031 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1063 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1063 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1159 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1223 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1223 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1287 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1287 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1319 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1319 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1415 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1415 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1447 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1447 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1479 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1479 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1543 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1543 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1575 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1575 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1607 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1607 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1671 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1671 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1703 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1703 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1735 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1735 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1799 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1799 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1831 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1831 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1927 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1927 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1991 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1991 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2023 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2023 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2055 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2055 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2087 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2087 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2183 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2183 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2247 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2247 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2311 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2311 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2343 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2343 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2439 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2439 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2471 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2471 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2503 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2503 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2567 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2567 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2599 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2599 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2631 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2631 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2663 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2663 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2695 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2695 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2759 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2759 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2823 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2823 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2951 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2951 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3015 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3015 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3047 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3047 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3079 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3079 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3111 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3111 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3143 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3143 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3207 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3207 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3271 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3271 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3335 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3335 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3367 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3367 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3463 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3463 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3495 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3495 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3527 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3527 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3559 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3559 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3591 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3591 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3623 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3623 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3655 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3655 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3687 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3687 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3719 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3719 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3783 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3783 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3847 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3847 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3879 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3879 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3911 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3911 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3975 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3975 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4039 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4039 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4071 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4071 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4103 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4103 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4199 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4199 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4231 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4231 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4295 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4295 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4327 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4327 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4359 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4359 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4391 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4391 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4487 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4487 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4519 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4519 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4551 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4551 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4615 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4615 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4647 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4647 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4679 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4679 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4711 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4711 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4743 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4743 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4807 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4807 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4871 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4871 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4999 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4999 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5031 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5031 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5063 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5063 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5095 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5095 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5127 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5127 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5159 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5255 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5255 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5319 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5319 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5383 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5383 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5415 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5415 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5511 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5511 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5543 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5543 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5575 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5575 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5607 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5607 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5639 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5639 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5671 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5671 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5703 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5703 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5767 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5767 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5799 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5799 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5831 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5831 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5895 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5895 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5927 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5927 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5959 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5959 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6023 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6023 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6087 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6087 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6119 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6119 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6151 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6151 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6183 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6183 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6215 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6215 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6279 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6279 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6343 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6343 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6375 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6375 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6407 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6407 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6439 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6439 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6535 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6535 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6567 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6567 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6599 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6599 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6631 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6631 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6663 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6663 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6695 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6695 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6727 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6727 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6791 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6791 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6919 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6919 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6951 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6951 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6983 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6983 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7047 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7047 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7079 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7079 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7111 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7111 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7143 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7143 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7175 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7175 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7207 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7207 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7239 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7239 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7303 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7303 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7367 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7367 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7399 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7399 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7431 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7431 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7463 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7463 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7495 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7495 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7559 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7559 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7591 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7591 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7623 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7623 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7655 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7655 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7687 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7687 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7719 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7719 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7751 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7751 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7815 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7815 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7847 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7847 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7879 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7879 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7911 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7911 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7943 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7943 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7975 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7975 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8007 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8007 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8071 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8071 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8103 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8103 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8167 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8167 (n / 8192)

end OMA.Step_oeis_a006370_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a006370_R1_H1_R1.H1 :=
  OMA.Step_oeis_a006370_R1_H1_R1_H1.main_proof
