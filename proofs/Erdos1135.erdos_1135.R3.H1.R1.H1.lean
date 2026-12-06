import OMAReductions.R_Erdos1135_erdos_1135_R3_H1_R1
import Mathlib

/-!
Both parts are residue-class or finite computations for `collatzStep`.

* For `n ≡ r (mod 1024)` with `r` in the twelve listed classes, the first sixteen steps have a
  parity pattern fixed by `r`, and write `n = 1024 q + r` as `729 q + b` with `b < r`, so the orbit
  drops below `n` after sixteen steps. Each step is one linear identity.
* The second part concerns finitely many `n < 1000`; the kernel finds a step `k < 140` with
  `collatzStep^[k] n < n` for each of them (the largest stopping time needed is `132`, at `703`).
-/

namespace OMA.P_Erdos1135_erdos_1135_R3_H1_R1_H1

open CollatzConjecture

lemma se (m : ℕ) (h : m % 2 = 0) : collatzStep m = m / 2 := by
  have he : Even m := ⟨m / 2, by omega⟩
  simp [collatzStep, he]

lemma so (m : ℕ) (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : ¬ Even m := by
    rintro ⟨r, hr⟩
    omega
  simp [collatzStep, hne]

theorem fin_part : ∀ n < 1000, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    ∃ k < 140, collatzStep^[k] n < n := by
  decide +kernel

theorem res_part : ∀ n : ℕ, n % 1024 ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n hn
  have hc : n % 1024 = 287 ∨ n % 1024 = 347 ∨ n % 1024 = 367 ∨ n % 1024 = 423 ∨ n % 1024 = 507 ∨ n % 1024 = 575 ∨ n % 1024 = 583 ∨ n % 1024 = 735 ∨ n % 1024 = 815 ∨ n % 1024 = 923 ∨ n % 1024 = 975 ∨ n % 1024 = 999 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 287 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 287) = 3072 * q + 862 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 862) = 1536 * q + 431 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 431) = 4608 * q + 1294 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 1294) = 2304 * q + 647 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 647) = 6912 * q + 1942 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 1942) = 3456 * q + 971 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 971) = 10368 * q + 2914 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 2914) = 5184 * q + 1457 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 1457) = 15552 * q + 4372 := by rw [so _ (by omega)]; omega
    have p9 : collatzStep (15552 * q + 4372) = 7776 * q + 2186 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 2186) = 3888 * q + 1093 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 1093) = 11664 * q + 3280 := by rw [so _ (by omega)]; omega
    have p12 : collatzStep (11664 * q + 3280) = 5832 * q + 1640 := by rw [se _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 1640) = 2916 * q + 820 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 820) = 1458 * q + 410 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 410) = 729 * q + 205 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 347 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 347) = 3072 * q + 1042 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1042) = 1536 * q + 521 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 521) = 4608 * q + 1564 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 1564) = 2304 * q + 782 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 782) = 1152 * q + 391 := by rw [se _ (by omega)]; omega
    have p5 : collatzStep (1152 * q + 391) = 3456 * q + 1174 := by rw [so _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1174) = 1728 * q + 587 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 587) = 5184 * q + 1762 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 1762) = 2592 * q + 881 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 881) = 7776 * q + 2644 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 2644) = 3888 * q + 1322 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 1322) = 1944 * q + 661 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 661) = 5832 * q + 1984 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 1984) = 2916 * q + 992 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 992) = 1458 * q + 496 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 496) = 729 * q + 248 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 367 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 367) = 3072 * q + 1102 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1102) = 1536 * q + 551 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 551) = 4608 * q + 1654 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 1654) = 2304 * q + 827 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 827) = 6912 * q + 2482 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 2482) = 3456 * q + 1241 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1241) = 10368 * q + 3724 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 3724) = 5184 * q + 1862 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 1862) = 2592 * q + 931 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 931) = 7776 * q + 2794 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 2794) = 3888 * q + 1397 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 1397) = 11664 * q + 4192 := by rw [so _ (by omega)]; omega
    have p12 : collatzStep (11664 * q + 4192) = 5832 * q + 2096 := by rw [se _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 2096) = 2916 * q + 1048 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 1048) = 1458 * q + 524 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 524) = 729 * q + 262 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 423 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 423) = 3072 * q + 1270 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1270) = 1536 * q + 635 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 635) = 4608 * q + 1906 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 1906) = 2304 * q + 953 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 953) = 6912 * q + 2860 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 2860) = 3456 * q + 1430 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1430) = 1728 * q + 715 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 715) = 5184 * q + 2146 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 2146) = 2592 * q + 1073 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 1073) = 7776 * q + 3220 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 3220) = 3888 * q + 1610 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 1610) = 1944 * q + 805 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 805) = 5832 * q + 2416 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 2416) = 2916 * q + 1208 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 1208) = 1458 * q + 604 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 604) = 729 * q + 302 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 507 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 507) = 3072 * q + 1522 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1522) = 1536 * q + 761 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 761) = 4608 * q + 2284 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 2284) = 2304 * q + 1142 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 1142) = 1152 * q + 571 := by rw [se _ (by omega)]; omega
    have p5 : collatzStep (1152 * q + 571) = 3456 * q + 1714 := by rw [so _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1714) = 1728 * q + 857 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 857) = 5184 * q + 2572 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 2572) = 2592 * q + 1286 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 1286) = 1296 * q + 643 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (1296 * q + 643) = 3888 * q + 1930 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 1930) = 1944 * q + 965 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 965) = 5832 * q + 2896 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 2896) = 2916 * q + 1448 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 1448) = 1458 * q + 724 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 724) = 729 * q + 362 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 575 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 575) = 3072 * q + 1726 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1726) = 1536 * q + 863 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 863) = 4608 * q + 2590 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 2590) = 2304 * q + 1295 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 1295) = 6912 * q + 3886 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 3886) = 3456 * q + 1943 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1943) = 10368 * q + 5830 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 5830) = 5184 * q + 2915 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 2915) = 15552 * q + 8746 := by rw [so _ (by omega)]; omega
    have p9 : collatzStep (15552 * q + 8746) = 7776 * q + 4373 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 4373) = 23328 * q + 13120 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (23328 * q + 13120) = 11664 * q + 6560 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (11664 * q + 6560) = 5832 * q + 3280 := by rw [se _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 3280) = 2916 * q + 1640 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 1640) = 1458 * q + 820 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 820) = 729 * q + 410 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 583 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 583) = 3072 * q + 1750 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 1750) = 1536 * q + 875 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 875) = 4608 * q + 2626 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 2626) = 2304 * q + 1313 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 1313) = 6912 * q + 3940 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 3940) = 3456 * q + 1970 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 1970) = 1728 * q + 985 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 985) = 5184 * q + 2956 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 2956) = 2592 * q + 1478 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 1478) = 1296 * q + 739 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (1296 * q + 739) = 3888 * q + 2218 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 2218) = 1944 * q + 1109 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 1109) = 5832 * q + 3328 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 3328) = 2916 * q + 1664 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 1664) = 1458 * q + 832 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 832) = 729 * q + 416 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 735 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 735) = 3072 * q + 2206 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 2206) = 1536 * q + 1103 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 1103) = 4608 * q + 3310 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 3310) = 2304 * q + 1655 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 1655) = 6912 * q + 4966 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 4966) = 3456 * q + 2483 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 2483) = 10368 * q + 7450 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 7450) = 5184 * q + 3725 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 3725) = 15552 * q + 11176 := by rw [so _ (by omega)]; omega
    have p9 : collatzStep (15552 * q + 11176) = 7776 * q + 5588 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 5588) = 3888 * q + 2794 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 2794) = 1944 * q + 1397 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 1397) = 5832 * q + 4192 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 4192) = 2916 * q + 2096 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 2096) = 1458 * q + 1048 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 1048) = 729 * q + 524 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 815 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 815) = 3072 * q + 2446 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 2446) = 1536 * q + 1223 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 1223) = 4608 * q + 3670 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 3670) = 2304 * q + 1835 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 1835) = 6912 * q + 5506 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 5506) = 3456 * q + 2753 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 2753) = 10368 * q + 8260 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 8260) = 5184 * q + 4130 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 4130) = 2592 * q + 2065 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 2065) = 7776 * q + 6196 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 6196) = 3888 * q + 3098 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 3098) = 1944 * q + 1549 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 1549) = 5832 * q + 4648 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 4648) = 2916 * q + 2324 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 2324) = 1458 * q + 1162 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 1162) = 729 * q + 581 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 923 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 923) = 3072 * q + 2770 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 2770) = 1536 * q + 1385 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 1385) = 4608 * q + 4156 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 4156) = 2304 * q + 2078 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 2078) = 1152 * q + 1039 := by rw [se _ (by omega)]; omega
    have p5 : collatzStep (1152 * q + 1039) = 3456 * q + 3118 := by rw [so _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 3118) = 1728 * q + 1559 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 1559) = 5184 * q + 4678 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 4678) = 2592 * q + 2339 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 2339) = 7776 * q + 7018 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 7018) = 3888 * q + 3509 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 3509) = 11664 * q + 10528 := by rw [so _ (by omega)]; omega
    have p12 : collatzStep (11664 * q + 10528) = 5832 * q + 5264 := by rw [se _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 5264) = 2916 * q + 2632 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 2632) = 1458 * q + 1316 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 1316) = 729 * q + 658 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 975 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 975) = 3072 * q + 2926 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 2926) = 1536 * q + 1463 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 1463) = 4608 * q + 4390 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 4390) = 2304 * q + 2195 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 2195) = 6912 * q + 6586 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 6586) = 3456 * q + 3293 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 3293) = 10368 * q + 9880 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (10368 * q + 9880) = 5184 * q + 4940 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 4940) = 2592 * q + 2470 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 2470) = 1296 * q + 1235 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (1296 * q + 1235) = 3888 * q + 3706 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 3706) = 1944 * q + 1853 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (1944 * q + 1853) = 5832 * q + 5560 := by rw [so _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 5560) = 2916 * q + 2780 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 2780) = 1458 * q + 1390 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 1390) = 729 * q + 695 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 1024 * q + 999 := ⟨n / 1024, by omega⟩
    have p0 : collatzStep (1024 * q + 999) = 3072 * q + 2998 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (3072 * q + 2998) = 1536 * q + 1499 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (1536 * q + 1499) = 4608 * q + 4498 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (4608 * q + 4498) = 2304 * q + 2249 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (2304 * q + 2249) = 6912 * q + 6748 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (6912 * q + 6748) = 3456 * q + 3374 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (3456 * q + 3374) = 1728 * q + 1687 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (1728 * q + 1687) = 5184 * q + 5062 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (5184 * q + 5062) = 2592 * q + 2531 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (2592 * q + 2531) = 7776 * q + 7594 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (7776 * q + 7594) = 3888 * q + 3797 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (3888 * q + 3797) = 11664 * q + 11392 := by rw [so _ (by omega)]; omega
    have p12 : collatzStep (11664 * q + 11392) = 5832 * q + 5696 := by rw [se _ (by omega)]; omega
    have p13 : collatzStep (5832 * q + 5696) = 2916 * q + 2848 := by rw [se _ (by omega)]; omega
    have p14 : collatzStep (2916 * q + 2848) = 1458 * q + 1424 := by rw [se _ (by omega)]; omega
    have p15 : collatzStep (1458 * q + 1424) = 729 * q + 712 := by rw [se _ (by omega)]; omega
    refine ⟨16, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
    omega

end OMA.P_Erdos1135_erdos_1135_R3_H1_R1_H1

open CollatzConjecture OMA.P_Erdos1135_erdos_1135_R3_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R3_H1_R1.H1 := by
  refine ⟨res_part, ?_⟩
  intro n h1 h2 h3 h4
  obtain ⟨k, -, hk⟩ := fin_part n h2 h1 h3 h4
  exact ⟨k, hk⟩
