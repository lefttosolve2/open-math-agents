import OMAReductions.R_oeis_a000079_R1_H1_R1

/-!
Step oeis-a000079.R1.H1.R1.H1 (Collatz map: `n / 2` for even `n`, `3 n + 1` for odd `n`).
For each of the 57 listed residues `r` modulo `8192 = 2 ^ 13`, write `n = 8192 q + r`.
While the coefficient of `q` is even, the parity of `A q + B` is the parity of `B`, so every
iterate is an explicit affine function `A q + B`: an even step gives `(A / 2) q + B / 2`, an
odd step gives `(3 A) q + (3 B + 1)`. The certificate stops at the first iterate with
`A ≤ 8192` and `B < r`, which is then smaller than `n` for every `q`.
Each single step is checked by unfolding `hailstoneStep` and `omega`; there is one lemma per
residue class, and the main theorem only dispatches on the residue.
-/

open OMA.S_oeis_a000079

/-- Peel off one step of the iterate, using a computed value of `hailstoneStep`. -/
private lemma a000079_iter {k x y : ℕ} (h : hailstoneStep x = y) :
    hailstoneStep^[k + 1] x = hailstoneStep^[k] y := by
  rw [Function.iterate_succ_apply, h]

private theorem a000079_cert_347 (y : ℕ) (h : y % 8192 = 347) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 347 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 347) = 24576 * q + 1042 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 1042) = 12288 * q + 521 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 521) = 36864 * q + 1564 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 1564) = 18432 * q + 782 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 782) = 9216 * q + 391 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 391) = 27648 * q + 1174 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 1174) = 13824 * q + 587 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 587) = 41472 * q + 1762 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 1762) = 20736 * q + 881 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 881) = 62208 * q + 2644 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 2644) = 31104 * q + 1322 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 1322) = 15552 * q + 661 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 661) = 46656 * q + 1984 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 1984) = 23328 * q + 992 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 992) = 11664 * q + 496 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 496) = 5832 * q + 248 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_507 (y : ℕ) (h : y % 8192 = 507) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 507 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 507) = 24576 * q + 1522 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 1522) = 12288 * q + 761 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 761) = 36864 * q + 2284 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 2284) = 18432 * q + 1142 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 1142) = 9216 * q + 571 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 571) = 27648 * q + 1714 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 1714) = 13824 * q + 857 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 857) = 41472 * q + 2572 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 2572) = 20736 * q + 1286 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 1286) = 10368 * q + 643 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 643) = 31104 * q + 1930 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 1930) = 15552 * q + 965 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 965) = 46656 * q + 2896 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 2896) = 23328 * q + 1448 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 1448) = 11664 * q + 724 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 724) = 5832 * q + 362 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_539 (y : ℕ) (h : y % 8192 = 539) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 539 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 539) = 24576 * q + 1618 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 1618) = 12288 * q + 809 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 809) = 36864 * q + 2428 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 2428) = 18432 * q + 1214 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 1214) = 9216 * q + 607 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 607) = 27648 * q + 1822 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 1822) = 13824 * q + 911 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 911) = 41472 * q + 2734 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 2734) = 20736 * q + 1367 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 1367) = 62208 * q + 4102 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 4102) = 31104 * q + 2051 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 2051) = 93312 * q + 6154 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 6154) = 46656 * q + 3077 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 3077) = 139968 * q + 9232 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 9232) = 69984 * q + 4616 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 4616) = 34992 * q + 2308 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 2308) = 17496 * q + 1154 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 1154) = 8748 * q + 577 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 577) = 26244 * q + 1732 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 1732) = 13122 * q + 866 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 866) = 6561 * q + 433 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_923 (y : ℕ) (h : y % 8192 = 923) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 923 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 923) = 24576 * q + 2770 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 2770) = 12288 * q + 1385 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 1385) = 36864 * q + 4156 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 4156) = 18432 * q + 2078 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 2078) = 9216 * q + 1039 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1039) = 27648 * q + 3118 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 3118) = 13824 * q + 1559 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 1559) = 41472 * q + 4678 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 4678) = 20736 * q + 2339 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 2339) = 62208 * q + 7018 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 7018) = 31104 * q + 3509 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 3509) = 93312 * q + 10528 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 10528) = 46656 * q + 5264 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 5264) = 23328 * q + 2632 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 2632) = 11664 * q + 1316 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 1316) = 5832 * q + 658 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1019 (y : ℕ) (h : y % 8192 = 1019) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1019 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1019) = 24576 * q + 3058 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 3058) = 12288 * q + 1529 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 1529) = 36864 * q + 4588 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 4588) = 18432 * q + 2294 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 2294) = 9216 * q + 1147 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1147) = 27648 * q + 3442 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 3442) = 13824 * q + 1721 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 1721) = 41472 * q + 5164 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 5164) = 20736 * q + 2582 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 2582) = 10368 * q + 1291 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 1291) = 31104 * q + 3874 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 3874) = 15552 * q + 1937 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 1937) = 46656 * q + 5812 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 5812) = 23328 * q + 2906 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 2906) = 11664 * q + 1453 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 1453) = 34992 * q + 4360 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 4360) = 17496 * q + 2180 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 2180) = 8748 * q + 1090 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 1090) = 4374 * q + 545 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1371 (y : ℕ) (h : y % 8192 = 1371) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1371 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1371) = 24576 * q + 4114 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 4114) = 12288 * q + 2057 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2057) = 36864 * q + 6172 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 6172) = 18432 * q + 3086 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 3086) = 9216 * q + 1543 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1543) = 27648 * q + 4630 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 4630) = 13824 * q + 2315 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 2315) = 41472 * q + 6946 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 6946) = 20736 * q + 3473 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 3473) = 62208 * q + 10420 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 10420) = 31104 * q + 5210 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 5210) = 15552 * q + 2605 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 2605) = 46656 * q + 7816 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 7816) = 23328 * q + 3908 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 3908) = 11664 * q + 1954 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 1954) = 5832 * q + 977 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1435 (y : ℕ) (h : y % 8192 = 1435) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1435 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1435) = 24576 * q + 4306 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 4306) = 12288 * q + 2153 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2153) = 36864 * q + 6460 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 6460) = 18432 * q + 3230 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 3230) = 9216 * q + 1615 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1615) = 27648 * q + 4846 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 4846) = 13824 * q + 2423 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 2423) = 41472 * q + 7270 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 7270) = 20736 * q + 3635 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 3635) = 62208 * q + 10906 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 10906) = 31104 * q + 5453 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 5453) = 93312 * q + 16360 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 16360) = 46656 * q + 8180 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 8180) = 23328 * q + 4090 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 4090) = 11664 * q + 2045 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 2045) = 34992 * q + 6136 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 6136) = 17496 * q + 3068 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 3068) = 8748 * q + 1534 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 1534) = 4374 * q + 767 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1531 (y : ℕ) (h : y % 8192 = 1531) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1531 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1531) = 24576 * q + 4594 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 4594) = 12288 * q + 2297 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2297) = 36864 * q + 6892 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 6892) = 18432 * q + 3446 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 3446) = 9216 * q + 1723 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1723) = 27648 * q + 5170 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 5170) = 13824 * q + 2585 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 2585) = 41472 * q + 7756 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 7756) = 20736 * q + 3878 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 3878) = 10368 * q + 1939 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 1939) = 31104 * q + 5818 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 5818) = 15552 * q + 2909 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 2909) = 46656 * q + 8728 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 8728) = 23328 * q + 4364 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 4364) = 11664 * q + 2182 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 2182) = 5832 * q + 1091 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1563 (y : ℕ) (h : y % 8192 = 1563) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1563 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1563) = 24576 * q + 4690 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 4690) = 12288 * q + 2345 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2345) = 36864 * q + 7036 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 7036) = 18432 * q + 3518 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 3518) = 9216 * q + 1759 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 1759) = 27648 * q + 5278 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 5278) = 13824 * q + 2639 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 2639) = 41472 * q + 7918 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 7918) = 20736 * q + 3959 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 3959) = 62208 * q + 11878 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 11878) = 31104 * q + 5939 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 5939) = 93312 * q + 17818 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 17818) = 46656 * q + 8909 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 8909) = 139968 * q + 26728 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 26728) = 69984 * q + 13364 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 13364) = 34992 * q + 6682 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 6682) = 17496 * q + 3341 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 3341) = 52488 * q + 10024 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 10024) = 26244 * q + 5012 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 5012) = 13122 * q + 2506 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 2506) = 6561 * q + 1253 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1787 (y : ℕ) (h : y % 8192 = 1787) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1787 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1787) = 24576 * q + 5362 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 5362) = 12288 * q + 2681 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2681) = 36864 * q + 8044 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 8044) = 18432 * q + 4022 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 4022) = 9216 * q + 2011 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2011) = 27648 * q + 6034 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 6034) = 13824 * q + 3017 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 3017) = 41472 * q + 9052 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 9052) = 20736 * q + 4526 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 4526) = 10368 * q + 2263 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 2263) = 31104 * q + 6790 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 6790) = 15552 * q + 3395 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 3395) = 46656 * q + 10186 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 10186) = 23328 * q + 5093 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 5093) = 69984 * q + 15280 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 15280) = 34992 * q + 7640 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 7640) = 17496 * q + 3820 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 3820) = 8748 * q + 1910 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 1910) = 4374 * q + 955 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_1947 (y : ℕ) (h : y % 8192 = 1947) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 1947 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 1947) = 24576 * q + 5842 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 5842) = 12288 * q + 2921 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 2921) = 36864 * q + 8764 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 8764) = 18432 * q + 4382 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 4382) = 9216 * q + 2191 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2191) = 27648 * q + 6574 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 6574) = 13824 * q + 3287 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 3287) = 41472 * q + 9862 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 9862) = 20736 * q + 4931 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 4931) = 62208 * q + 14794 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 14794) = 31104 * q + 7397 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 7397) = 93312 * q + 22192 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 22192) = 46656 * q + 11096 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 11096) = 23328 * q + 5548 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 5548) = 11664 * q + 2774 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 2774) = 5832 * q + 1387 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2075 (y : ℕ) (h : y % 8192 = 2075) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2075 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2075) = 24576 * q + 6226 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 6226) = 12288 * q + 3113 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3113) = 36864 * q + 9340 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 9340) = 18432 * q + 4670 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 4670) = 9216 * q + 2335 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2335) = 27648 * q + 7006 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 7006) = 13824 * q + 3503 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 3503) = 41472 * q + 10510 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 10510) = 20736 * q + 5255 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 5255) = 62208 * q + 15766 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 15766) = 31104 * q + 7883 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 7883) = 93312 * q + 23650 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 23650) = 46656 * q + 11825 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 11825) = 139968 * q + 35476 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 35476) = 69984 * q + 17738 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 17738) = 34992 * q + 8869 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 8869) = 104976 * q + 26608 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (104976 * q + 26608) = 52488 * q + 13304 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 13304) = 26244 * q + 6652 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 6652) = 13122 * q + 3326 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 3326) = 6561 * q + 1663 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2203 (y : ℕ) (h : y % 8192 = 2203) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2203 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2203) = 24576 * q + 6610 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 6610) = 12288 * q + 3305 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3305) = 36864 * q + 9916 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 9916) = 18432 * q + 4958 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 4958) = 9216 * q + 2479 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2479) = 27648 * q + 7438 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 7438) = 13824 * q + 3719 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 3719) = 41472 * q + 11158 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 11158) = 20736 * q + 5579 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 5579) = 62208 * q + 16738 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 16738) = 31104 * q + 8369 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 8369) = 93312 * q + 25108 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 25108) = 46656 * q + 12554 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 12554) = 23328 * q + 6277 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 6277) = 69984 * q + 18832 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 18832) = 34992 * q + 9416 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 9416) = 17496 * q + 4708 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 4708) = 8748 * q + 2354 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 2354) = 4374 * q + 1177 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2331 (y : ℕ) (h : y % 8192 = 2331) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2331 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2331) = 24576 * q + 6994 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 6994) = 12288 * q + 3497 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3497) = 36864 * q + 10492 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 10492) = 18432 * q + 5246 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 5246) = 9216 * q + 2623 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2623) = 27648 * q + 7870 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 7870) = 13824 * q + 3935 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 3935) = 41472 * q + 11806 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 11806) = 20736 * q + 5903 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 5903) = 62208 * q + 17710 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 17710) = 31104 * q + 8855 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 8855) = 93312 * q + 26566 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 26566) = 46656 * q + 13283 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 13283) = 139968 * q + 39850 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 39850) = 69984 * q + 19925 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 19925) = 209952 * q + 59776 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (209952 * q + 59776) = 104976 * q + 29888 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (104976 * q + 29888) = 52488 * q + 14944 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 14944) = 26244 * q + 7472 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 7472) = 13122 * q + 3736 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 3736) = 6561 * q + 1868 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2395 (y : ℕ) (h : y % 8192 = 2395) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2395 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2395) = 24576 * q + 7186 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 7186) = 12288 * q + 3593 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3593) = 36864 * q + 10780 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 10780) = 18432 * q + 5390 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 5390) = 9216 * q + 2695 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2695) = 27648 * q + 8086 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 8086) = 13824 * q + 4043 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 4043) = 41472 * q + 12130 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 12130) = 20736 * q + 6065 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 6065) = 62208 * q + 18196 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 18196) = 31104 * q + 9098 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 9098) = 15552 * q + 4549 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 4549) = 46656 * q + 13648 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 13648) = 23328 * q + 6824 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 6824) = 11664 * q + 3412 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 3412) = 5832 * q + 1706 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2555 (y : ℕ) (h : y % 8192 = 2555) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2555 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2555) = 24576 * q + 7666 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 7666) = 12288 * q + 3833 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3833) = 36864 * q + 11500 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 11500) = 18432 * q + 5750 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 5750) = 9216 * q + 2875 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2875) = 27648 * q + 8626 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 8626) = 13824 * q + 4313 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 4313) = 41472 * q + 12940 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 12940) = 20736 * q + 6470 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 6470) = 10368 * q + 3235 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 3235) = 31104 * q + 9706 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 9706) = 15552 * q + 4853 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 4853) = 46656 * q + 14560 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 14560) = 23328 * q + 7280 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 7280) = 11664 * q + 3640 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 3640) = 5832 * q + 1820 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2587 (y : ℕ) (h : y % 8192 = 2587) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2587 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2587) = 24576 * q + 7762 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 7762) = 12288 * q + 3881 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 3881) = 36864 * q + 11644 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 11644) = 18432 * q + 5822 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 5822) = 9216 * q + 2911 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 2911) = 27648 * q + 8734 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 8734) = 13824 * q + 4367 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 4367) = 41472 * q + 13102 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 13102) = 20736 * q + 6551 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 6551) = 62208 * q + 19654 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 19654) = 31104 * q + 9827 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 9827) = 93312 * q + 29482 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 29482) = 46656 * q + 14741 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 14741) = 139968 * q + 44224 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 44224) = 69984 * q + 22112 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 22112) = 34992 * q + 11056 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 11056) = 17496 * q + 5528 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 5528) = 8748 * q + 2764 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 2764) = 4374 * q + 1382 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2907 (y : ℕ) (h : y % 8192 = 2907) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2907 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2907) = 24576 * q + 8722 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 8722) = 12288 * q + 4361 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 4361) = 36864 * q + 13084 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 13084) = 18432 * q + 6542 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 6542) = 9216 * q + 3271 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 3271) = 27648 * q + 9814 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 9814) = 13824 * q + 4907 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 4907) = 41472 * q + 14722 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 14722) = 20736 * q + 7361 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 7361) = 62208 * q + 22084 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 22084) = 31104 * q + 11042 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 11042) = 15552 * q + 5521 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 5521) = 46656 * q + 16564 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 16564) = 23328 * q + 8282 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 8282) = 11664 * q + 4141 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 4141) = 34992 * q + 12424 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 12424) = 17496 * q + 6212 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 6212) = 8748 * q + 3106 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 3106) = 4374 * q + 1553 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_2971 (y : ℕ) (h : y % 8192 = 2971) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 2971 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 2971) = 24576 * q + 8914 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 8914) = 12288 * q + 4457 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 4457) = 36864 * q + 13372 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 13372) = 18432 * q + 6686 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 6686) = 9216 * q + 3343 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 3343) = 27648 * q + 10030 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 10030) = 13824 * q + 5015 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 5015) = 41472 * q + 15046 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 15046) = 20736 * q + 7523 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 7523) = 62208 * q + 22570 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 22570) = 31104 * q + 11285 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 11285) = 93312 * q + 33856 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 33856) = 46656 * q + 16928 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 16928) = 23328 * q + 8464 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 8464) = 11664 * q + 4232 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 4232) = 5832 * q + 2116 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3067 (y : ℕ) (h : y % 8192 = 3067) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3067 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3067) = 24576 * q + 9202 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 9202) = 12288 * q + 4601 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 4601) = 36864 * q + 13804 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 13804) = 18432 * q + 6902 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 6902) = 9216 * q + 3451 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 3451) = 27648 * q + 10354 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 10354) = 13824 * q + 5177 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 5177) = 41472 * q + 15532 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 15532) = 20736 * q + 7766 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 7766) = 10368 * q + 3883 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 3883) = 31104 * q + 11650 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 11650) = 15552 * q + 5825 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 5825) = 46656 * q + 17476 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 17476) = 23328 * q + 8738 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 8738) = 11664 * q + 4369 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 4369) = 34992 * q + 13108 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 13108) = 17496 * q + 6554 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 6554) = 8748 * q + 3277 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 3277) = 26244 * q + 9832 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 9832) = 13122 * q + 4916 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 4916) = 6561 * q + 2458 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3419 (y : ℕ) (h : y % 8192 = 3419) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3419 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3419) = 24576 * q + 10258 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 10258) = 12288 * q + 5129 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5129) = 36864 * q + 15388 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 15388) = 18432 * q + 7694 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 7694) = 9216 * q + 3847 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 3847) = 27648 * q + 11542 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 11542) = 13824 * q + 5771 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 5771) = 41472 * q + 17314 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 17314) = 20736 * q + 8657 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 8657) = 62208 * q + 25972 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 25972) = 31104 * q + 12986 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 12986) = 15552 * q + 6493 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 6493) = 46656 * q + 19480 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 19480) = 23328 * q + 9740 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 9740) = 11664 * q + 4870 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 4870) = 5832 * q + 2435 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3483 (y : ℕ) (h : y % 8192 = 3483) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3483 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3483) = 24576 * q + 10450 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 10450) = 12288 * q + 5225 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5225) = 36864 * q + 15676 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 15676) = 18432 * q + 7838 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 7838) = 9216 * q + 3919 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 3919) = 27648 * q + 11758 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 11758) = 13824 * q + 5879 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 5879) = 41472 * q + 17638 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 17638) = 20736 * q + 8819 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 8819) = 62208 * q + 26458 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 26458) = 31104 * q + 13229 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 13229) = 93312 * q + 39688 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 39688) = 46656 * q + 19844 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 19844) = 23328 * q + 9922 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 9922) = 11664 * q + 4961 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 4961) = 34992 * q + 14884 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 14884) = 17496 * q + 7442 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 7442) = 8748 * q + 3721 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 3721) = 26244 * q + 11164 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 11164) = 13122 * q + 5582 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 5582) = 6561 * q + 2791 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3579 (y : ℕ) (h : y % 8192 = 3579) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3579 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3579) = 24576 * q + 10738 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 10738) = 12288 * q + 5369 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5369) = 36864 * q + 16108 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 16108) = 18432 * q + 8054 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 8054) = 9216 * q + 4027 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4027) = 27648 * q + 12082 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 12082) = 13824 * q + 6041 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 6041) = 41472 * q + 18124 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 18124) = 20736 * q + 9062 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 9062) = 10368 * q + 4531 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 4531) = 31104 * q + 13594 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 13594) = 15552 * q + 6797 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 6797) = 46656 * q + 20392 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 20392) = 23328 * q + 10196 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 10196) = 11664 * q + 5098 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 5098) = 5832 * q + 2549 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3675 (y : ℕ) (h : y % 8192 = 3675) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3675 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3675) = 24576 * q + 11026 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 11026) = 12288 * q + 5513 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5513) = 36864 * q + 16540 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 16540) = 18432 * q + 8270 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 8270) = 9216 * q + 4135 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4135) = 27648 * q + 12406 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 12406) = 13824 * q + 6203 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 6203) = 41472 * q + 18610 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 18610) = 20736 * q + 9305 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 9305) = 62208 * q + 27916 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 27916) = 31104 * q + 13958 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 13958) = 15552 * q + 6979 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 6979) = 46656 * q + 20938 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 20938) = 23328 * q + 10469 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 10469) = 69984 * q + 31408 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 31408) = 34992 * q + 15704 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 15704) = 17496 * q + 7852 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 7852) = 8748 * q + 3926 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 3926) = 4374 * q + 1963 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3835 (y : ℕ) (h : y % 8192 = 3835) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3835 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3835) = 24576 * q + 11506 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 11506) = 12288 * q + 5753 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5753) = 36864 * q + 17260 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 17260) = 18432 * q + 8630 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 8630) = 9216 * q + 4315 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4315) = 27648 * q + 12946 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 12946) = 13824 * q + 6473 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 6473) = 41472 * q + 19420 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 19420) = 20736 * q + 9710 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 9710) = 10368 * q + 4855 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 4855) = 31104 * q + 14566 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 14566) = 15552 * q + 7283 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 7283) = 46656 * q + 21850 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 21850) = 23328 * q + 10925 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 10925) = 69984 * q + 32776 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 32776) = 34992 * q + 16388 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 16388) = 17496 * q + 8194 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 8194) = 8748 * q + 4097 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 4097) = 26244 * q + 12292 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 12292) = 13122 * q + 6146 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 6146) = 6561 * q + 3073 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_3995 (y : ℕ) (h : y % 8192 = 3995) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 3995 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 3995) = 24576 * q + 11986 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 11986) = 12288 * q + 5993 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 5993) = 36864 * q + 17980 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 17980) = 18432 * q + 8990 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 8990) = 9216 * q + 4495 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4495) = 27648 * q + 13486 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 13486) = 13824 * q + 6743 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 6743) = 41472 * q + 20230 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 20230) = 20736 * q + 10115 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 10115) = 62208 * q + 30346 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 30346) = 31104 * q + 15173 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 15173) = 93312 * q + 45520 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 45520) = 46656 * q + 22760 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 22760) = 23328 * q + 11380 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 11380) = 11664 * q + 5690 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 5690) = 5832 * q + 2845 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4091 (y : ℕ) (h : y % 8192 = 4091) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4091 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4091) = 24576 * q + 12274 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 12274) = 12288 * q + 6137 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 6137) = 36864 * q + 18412 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 18412) = 18432 * q + 9206 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 9206) = 9216 * q + 4603 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4603) = 27648 * q + 13810 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 13810) = 13824 * q + 6905 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 6905) = 41472 * q + 20716 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 20716) = 20736 * q + 10358 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 10358) = 10368 * q + 5179 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 5179) = 31104 * q + 15538 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 15538) = 15552 * q + 7769 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 7769) = 46656 * q + 23308 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 23308) = 23328 * q + 11654 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 11654) = 11664 * q + 5827 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 5827) = 34992 * q + 17482 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 17482) = 17496 * q + 8741 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 8741) = 52488 * q + 26224 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 26224) = 26244 * q + 13112 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 13112) = 13122 * q + 6556 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 6556) = 6561 * q + 3278 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4251 (y : ℕ) (h : y % 8192 = 4251) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4251 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4251) = 24576 * q + 12754 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 12754) = 12288 * q + 6377 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 6377) = 36864 * q + 19132 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 19132) = 18432 * q + 9566 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 9566) = 9216 * q + 4783 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4783) = 27648 * q + 14350 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 14350) = 13824 * q + 7175 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 7175) = 41472 * q + 21526 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 21526) = 20736 * q + 10763 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 10763) = 62208 * q + 32290 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 32290) = 31104 * q + 16145 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 16145) = 93312 * q + 48436 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 48436) = 46656 * q + 24218 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 24218) = 23328 * q + 12109 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 12109) = 69984 * q + 36328 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 36328) = 34992 * q + 18164 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 18164) = 17496 * q + 9082 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 9082) = 8748 * q + 4541 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 4541) = 26244 * q + 13624 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 13624) = 13122 * q + 6812 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 6812) = 6561 * q + 3406 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4443 (y : ℕ) (h : y % 8192 = 4443) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4443 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4443) = 24576 * q + 13330 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 13330) = 12288 * q + 6665 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 6665) = 36864 * q + 19996 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 19996) = 18432 * q + 9998 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 9998) = 9216 * q + 4999 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 4999) = 27648 * q + 14998 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 14998) = 13824 * q + 7499 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 7499) = 41472 * q + 22498 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 22498) = 20736 * q + 11249 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 11249) = 62208 * q + 33748 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 33748) = 31104 * q + 16874 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 16874) = 15552 * q + 8437 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 8437) = 46656 * q + 25312 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 25312) = 23328 * q + 12656 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 12656) = 11664 * q + 6328 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 6328) = 5832 * q + 3164 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4507 (y : ℕ) (h : y % 8192 = 4507) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4507 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4507) = 24576 * q + 13522 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 13522) = 12288 * q + 6761 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 6761) = 36864 * q + 20284 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 20284) = 18432 * q + 10142 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 10142) = 9216 * q + 5071 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5071) = 27648 * q + 15214 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 15214) = 13824 * q + 7607 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 7607) = 41472 * q + 22822 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 22822) = 20736 * q + 11411 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 11411) = 62208 * q + 34234 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 34234) = 31104 * q + 17117 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 17117) = 93312 * q + 51352 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 51352) = 46656 * q + 25676 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 25676) = 23328 * q + 12838 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 12838) = 11664 * q + 6419 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 6419) = 34992 * q + 19258 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 19258) = 17496 * q + 9629 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 9629) = 52488 * q + 28888 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 28888) = 26244 * q + 14444 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 14444) = 13122 * q + 7222 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 7222) = 6561 * q + 3611 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4603 (y : ℕ) (h : y % 8192 = 4603) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4603 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4603) = 24576 * q + 13810 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 13810) = 12288 * q + 6905 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 6905) = 36864 * q + 20716 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 20716) = 18432 * q + 10358 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 10358) = 9216 * q + 5179 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5179) = 27648 * q + 15538 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 15538) = 13824 * q + 7769 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 7769) = 41472 * q + 23308 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 23308) = 20736 * q + 11654 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 11654) = 10368 * q + 5827 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 5827) = 31104 * q + 17482 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 17482) = 15552 * q + 8741 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 8741) = 46656 * q + 26224 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 26224) = 23328 * q + 13112 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 13112) = 11664 * q + 6556 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 6556) = 5832 * q + 3278 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4859 (y : ℕ) (h : y % 8192 = 4859) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4859 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4859) = 24576 * q + 14578 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 14578) = 12288 * q + 7289 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 7289) = 36864 * q + 21868 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 21868) = 18432 * q + 10934 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 10934) = 9216 * q + 5467 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5467) = 27648 * q + 16402 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 16402) = 13824 * q + 8201 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 8201) = 41472 * q + 24604 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 24604) = 20736 * q + 12302 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 12302) = 10368 * q + 6151 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 6151) = 31104 * q + 18454 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 18454) = 15552 * q + 9227 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 9227) = 46656 * q + 27682 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 27682) = 23328 * q + 13841 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 13841) = 69984 * q + 41524 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 41524) = 34992 * q + 20762 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 20762) = 17496 * q + 10381 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 10381) = 52488 * q + 31144 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 31144) = 26244 * q + 15572 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 15572) = 13122 * q + 7786 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 7786) = 6561 * q + 3893 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_4955 (y : ℕ) (h : y % 8192 = 4955) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 4955 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 4955) = 24576 * q + 14866 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 14866) = 12288 * q + 7433 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 7433) = 36864 * q + 22300 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 22300) = 18432 * q + 11150 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 11150) = 9216 * q + 5575 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5575) = 27648 * q + 16726 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 16726) = 13824 * q + 8363 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 8363) = 41472 * q + 25090 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 25090) = 20736 * q + 12545 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 12545) = 62208 * q + 37636 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 37636) = 31104 * q + 18818 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 18818) = 15552 * q + 9409 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 9409) = 46656 * q + 28228 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 28228) = 23328 * q + 14114 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 14114) = 11664 * q + 7057 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 7057) = 34992 * q + 21172 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 21172) = 17496 * q + 10586 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 10586) = 8748 * q + 5293 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 5293) = 26244 * q + 15880 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 15880) = 13122 * q + 7940 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 7940) = 6561 * q + 3970 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5019 (y : ℕ) (h : y % 8192 = 5019) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5019 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5019) = 24576 * q + 15058 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 15058) = 12288 * q + 7529 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 7529) = 36864 * q + 22588 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 22588) = 18432 * q + 11294 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 11294) = 9216 * q + 5647 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5647) = 27648 * q + 16942 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 16942) = 13824 * q + 8471 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 8471) = 41472 * q + 25414 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 25414) = 20736 * q + 12707 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 12707) = 62208 * q + 38122 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 38122) = 31104 * q + 19061 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 19061) = 93312 * q + 57184 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 57184) = 46656 * q + 28592 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 28592) = 23328 * q + 14296 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 14296) = 11664 * q + 7148 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 7148) = 5832 * q + 3574 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5115 (y : ℕ) (h : y % 8192 = 5115) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5115 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5115) = 24576 * q + 15346 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 15346) = 12288 * q + 7673 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 7673) = 36864 * q + 23020 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 23020) = 18432 * q + 11510 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 11510) = 9216 * q + 5755 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5755) = 27648 * q + 17266 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 17266) = 13824 * q + 8633 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 8633) = 41472 * q + 25900 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 25900) = 20736 * q + 12950 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 12950) = 10368 * q + 6475 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 6475) = 31104 * q + 19426 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 19426) = 15552 * q + 9713 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 9713) = 46656 * q + 29140 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 29140) = 23328 * q + 14570 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 14570) = 11664 * q + 7285 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 7285) = 34992 * q + 21856 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 21856) = 17496 * q + 10928 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 10928) = 8748 * q + 5464 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 5464) = 4374 * q + 2732 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5275 (y : ℕ) (h : y % 8192 = 5275) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5275 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5275) = 24576 * q + 15826 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 15826) = 12288 * q + 7913 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 7913) = 36864 * q + 23740 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 23740) = 18432 * q + 11870 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 11870) = 9216 * q + 5935 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 5935) = 27648 * q + 17806 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 17806) = 13824 * q + 8903 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 8903) = 41472 * q + 26710 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 26710) = 20736 * q + 13355 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 13355) = 62208 * q + 40066 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 40066) = 31104 * q + 20033 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 20033) = 93312 * q + 60100 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 60100) = 46656 * q + 30050 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 30050) = 23328 * q + 15025 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 15025) = 69984 * q + 45076 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 45076) = 34992 * q + 22538 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 22538) = 17496 * q + 11269 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 11269) = 52488 * q + 33808 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 33808) = 26244 * q + 16904 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 16904) = 13122 * q + 8452 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 8452) = 6561 * q + 4226 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5371 (y : ℕ) (h : y % 8192 = 5371) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5371 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5371) = 24576 * q + 16114 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 16114) = 12288 * q + 8057 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8057) = 36864 * q + 24172 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 24172) = 18432 * q + 12086 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 12086) = 9216 * q + 6043 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6043) = 27648 * q + 18130 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 18130) = 13824 * q + 9065 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9065) = 41472 * q + 27196 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 27196) = 20736 * q + 13598 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 13598) = 10368 * q + 6799 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 6799) = 31104 * q + 20398 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 20398) = 15552 * q + 10199 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 10199) = 46656 * q + 30598 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 30598) = 23328 * q + 15299 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 15299) = 69984 * q + 45898 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 45898) = 34992 * q + 22949 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 22949) = 104976 * q + 68848 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (104976 * q + 68848) = 52488 * q + 34424 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 34424) = 26244 * q + 17212 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 17212) = 13122 * q + 8606 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 8606) = 6561 * q + 4303 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5467 (y : ℕ) (h : y % 8192 = 5467) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5467 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5467) = 24576 * q + 16402 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 16402) = 12288 * q + 8201 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8201) = 36864 * q + 24604 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 24604) = 18432 * q + 12302 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 12302) = 9216 * q + 6151 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6151) = 27648 * q + 18454 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 18454) = 13824 * q + 9227 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9227) = 41472 * q + 27682 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 27682) = 20736 * q + 13841 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 13841) = 62208 * q + 41524 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 41524) = 31104 * q + 20762 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 20762) = 15552 * q + 10381 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 10381) = 46656 * q + 31144 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 31144) = 23328 * q + 15572 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 15572) = 11664 * q + 7786 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 7786) = 5832 * q + 3893 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5531 (y : ℕ) (h : y % 8192 = 5531) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5531 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5531) = 24576 * q + 16594 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 16594) = 12288 * q + 8297 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8297) = 36864 * q + 24892 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 24892) = 18432 * q + 12446 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 12446) = 9216 * q + 6223 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6223) = 27648 * q + 18670 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 18670) = 13824 * q + 9335 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9335) = 41472 * q + 28006 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 28006) = 20736 * q + 14003 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 14003) = 62208 * q + 42010 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 42010) = 31104 * q + 21005 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 21005) = 93312 * q + 63016 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 63016) = 46656 * q + 31508 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 31508) = 23328 * q + 15754 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 15754) = 11664 * q + 7877 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 7877) = 34992 * q + 23632 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 23632) = 17496 * q + 11816 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 11816) = 8748 * q + 5908 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 5908) = 4374 * q + 2954 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5627 (y : ℕ) (h : y % 8192 = 5627) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5627 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5627) = 24576 * q + 16882 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 16882) = 12288 * q + 8441 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8441) = 36864 * q + 25324 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 25324) = 18432 * q + 12662 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 12662) = 9216 * q + 6331 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6331) = 27648 * q + 18994 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 18994) = 13824 * q + 9497 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9497) = 41472 * q + 28492 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 28492) = 20736 * q + 14246 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 14246) = 10368 * q + 7123 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 7123) = 31104 * q + 21370 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 21370) = 15552 * q + 10685 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 10685) = 46656 * q + 32056 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 32056) = 23328 * q + 16028 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 16028) = 11664 * q + 8014 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 8014) = 5832 * q + 4007 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5723 (y : ℕ) (h : y % 8192 = 5723) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5723 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5723) = 24576 * q + 17170 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 17170) = 12288 * q + 8585 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8585) = 36864 * q + 25756 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 25756) = 18432 * q + 12878 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 12878) = 9216 * q + 6439 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6439) = 27648 * q + 19318 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 19318) = 13824 * q + 9659 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9659) = 41472 * q + 28978 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 28978) = 20736 * q + 14489 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 14489) = 62208 * q + 43468 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 43468) = 31104 * q + 21734 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 21734) = 15552 * q + 10867 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 10867) = 46656 * q + 32602 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 32602) = 23328 * q + 16301 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 16301) = 69984 * q + 48904 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 48904) = 34992 * q + 24452 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 24452) = 17496 * q + 12226 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 12226) = 8748 * q + 6113 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 6113) = 26244 * q + 18340 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 18340) = 13122 * q + 9170 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 9170) = 6561 * q + 4585 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5787 (y : ℕ) (h : y % 8192 = 5787) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5787 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5787) = 24576 * q + 17362 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 17362) = 12288 * q + 8681 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8681) = 36864 * q + 26044 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 26044) = 18432 * q + 13022 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 13022) = 9216 * q + 6511 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6511) = 27648 * q + 19534 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 19534) = 13824 * q + 9767 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9767) = 41472 * q + 29302 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 29302) = 20736 * q + 14651 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 14651) = 62208 * q + 43954 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 43954) = 31104 * q + 21977 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 21977) = 93312 * q + 65932 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 65932) = 46656 * q + 32966 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 32966) = 23328 * q + 16483 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 16483) = 69984 * q + 49450 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 49450) = 34992 * q + 24725 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 24725) = 104976 * q + 74176 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (104976 * q + 74176) = 52488 * q + 37088 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 37088) = 26244 * q + 18544 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 18544) = 13122 * q + 9272 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 9272) = 6561 * q + 4636 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5883 (y : ℕ) (h : y % 8192 = 5883) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5883 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5883) = 24576 * q + 17650 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 17650) = 12288 * q + 8825 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8825) = 36864 * q + 26476 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 26476) = 18432 * q + 13238 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 13238) = 9216 * q + 6619 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6619) = 27648 * q + 19858 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 19858) = 13824 * q + 9929 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 9929) = 41472 * q + 29788 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 29788) = 20736 * q + 14894 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 14894) = 10368 * q + 7447 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 7447) = 31104 * q + 22342 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 22342) = 15552 * q + 11171 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 11171) = 46656 * q + 33514 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 33514) = 23328 * q + 16757 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 16757) = 69984 * q + 50272 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 50272) = 34992 * q + 25136 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 25136) = 17496 * q + 12568 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 12568) = 8748 * q + 6284 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 6284) = 4374 * q + 3142 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_5979 (y : ℕ) (h : y % 8192 = 5979) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 5979 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 5979) = 24576 * q + 17938 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 17938) = 12288 * q + 8969 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 8969) = 36864 * q + 26908 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 26908) = 18432 * q + 13454 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 13454) = 9216 * q + 6727 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6727) = 27648 * q + 20182 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 20182) = 13824 * q + 10091 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 10091) = 41472 * q + 30274 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 30274) = 20736 * q + 15137 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 15137) = 62208 * q + 45412 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 45412) = 31104 * q + 22706 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 22706) = 15552 * q + 11353 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 11353) = 46656 * q + 34060 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 34060) = 23328 * q + 17030 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 17030) = 11664 * q + 8515 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 8515) = 34992 * q + 25546 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 25546) = 17496 * q + 12773 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 12773) = 52488 * q + 38320 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 38320) = 26244 * q + 19160 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 19160) = 13122 * q + 9580 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 9580) = 6561 * q + 4790 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6043 (y : ℕ) (h : y % 8192 = 6043) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6043 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6043) = 24576 * q + 18130 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 18130) = 12288 * q + 9065 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 9065) = 36864 * q + 27196 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 27196) = 18432 * q + 13598 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 13598) = 9216 * q + 6799 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 6799) = 27648 * q + 20398 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 20398) = 13824 * q + 10199 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 10199) = 41472 * q + 30598 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 30598) = 20736 * q + 15299 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 15299) = 62208 * q + 45898 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 45898) = 31104 * q + 22949 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 22949) = 93312 * q + 68848 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 68848) = 46656 * q + 34424 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 34424) = 23328 * q + 17212 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 17212) = 11664 * q + 8606 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 8606) = 5832 * q + 4303 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6299 (y : ℕ) (h : y % 8192 = 6299) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6299 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6299) = 24576 * q + 18898 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 18898) = 12288 * q + 9449 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 9449) = 36864 * q + 28348 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 28348) = 18432 * q + 14174 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 14174) = 9216 * q + 7087 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7087) = 27648 * q + 21262 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 21262) = 13824 * q + 10631 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 10631) = 41472 * q + 31894 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 31894) = 20736 * q + 15947 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 15947) = 62208 * q + 47842 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 47842) = 31104 * q + 23921 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 23921) = 93312 * q + 71764 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 71764) = 46656 * q + 35882 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 35882) = 23328 * q + 17941 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 17941) = 69984 * q + 53824 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 53824) = 34992 * q + 26912 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 26912) = 17496 * q + 13456 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 13456) = 8748 * q + 6728 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 6728) = 4374 * q + 3364 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6491 (y : ℕ) (h : y % 8192 = 6491) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6491 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6491) = 24576 * q + 19474 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 19474) = 12288 * q + 9737 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 9737) = 36864 * q + 29212 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 29212) = 18432 * q + 14606 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 14606) = 9216 * q + 7303 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7303) = 27648 * q + 21910 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 21910) = 13824 * q + 10955 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 10955) = 41472 * q + 32866 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 32866) = 20736 * q + 16433 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 16433) = 62208 * q + 49300 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 49300) = 31104 * q + 24650 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 24650) = 15552 * q + 12325 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 12325) = 46656 * q + 36976 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 36976) = 23328 * q + 18488 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 18488) = 11664 * q + 9244 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 9244) = 5832 * q + 4622 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6651 (y : ℕ) (h : y % 8192 = 6651) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6651 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6651) = 24576 * q + 19954 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 19954) = 12288 * q + 9977 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 9977) = 36864 * q + 29932 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 29932) = 18432 * q + 14966 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 14966) = 9216 * q + 7483 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7483) = 27648 * q + 22450 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 22450) = 13824 * q + 11225 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 11225) = 41472 * q + 33676 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 33676) = 20736 * q + 16838 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 16838) = 10368 * q + 8419 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 8419) = 31104 * q + 25258 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 25258) = 15552 * q + 12629 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 12629) = 46656 * q + 37888 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 37888) = 23328 * q + 18944 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 18944) = 11664 * q + 9472 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 9472) = 5832 * q + 4736 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6683 (y : ℕ) (h : y % 8192 = 6683) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6683 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6683) = 24576 * q + 20050 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 20050) = 12288 * q + 10025 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 10025) = 36864 * q + 30076 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 30076) = 18432 * q + 15038 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 15038) = 9216 * q + 7519 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7519) = 27648 * q + 22558 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 22558) = 13824 * q + 11279 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 11279) = 41472 * q + 33838 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 33838) = 20736 * q + 16919 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 16919) = 62208 * q + 50758 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 50758) = 31104 * q + 25379 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 25379) = 93312 * q + 76138 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 76138) = 46656 * q + 38069 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 38069) = 139968 * q + 114208 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (139968 * q + 114208) = 69984 * q + 57104 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 57104) = 34992 * q + 28552 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 28552) = 17496 * q + 14276 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 14276) = 8748 * q + 7138 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 7138) = 4374 * q + 3569 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_6747 (y : ℕ) (h : y % 8192 = 6747) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 6747 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 6747) = 24576 * q + 20242 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 20242) = 12288 * q + 10121 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 10121) = 36864 * q + 30364 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 30364) = 18432 * q + 15182 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 15182) = 9216 * q + 7591 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7591) = 27648 * q + 22774 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 22774) = 13824 * q + 11387 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 11387) = 41472 * q + 34162 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 34162) = 20736 * q + 17081 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 17081) = 62208 * q + 51244 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 51244) = 31104 * q + 25622 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 25622) = 15552 * q + 12811 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 12811) = 46656 * q + 38434 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 38434) = 23328 * q + 19217 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 19217) = 69984 * q + 57652 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 57652) = 34992 * q + 28826 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 28826) = 17496 * q + 14413 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 14413) = 52488 * q + 43240 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 43240) = 26244 * q + 21620 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 21620) = 13122 * q + 10810 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 10810) = 6561 * q + 5405 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7003 (y : ℕ) (h : y % 8192 = 7003) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7003 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7003) = 24576 * q + 21010 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 21010) = 12288 * q + 10505 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 10505) = 36864 * q + 31516 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 31516) = 18432 * q + 15758 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 15758) = 9216 * q + 7879 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7879) = 27648 * q + 23638 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 23638) = 13824 * q + 11819 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 11819) = 41472 * q + 35458 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 35458) = 20736 * q + 17729 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 17729) = 62208 * q + 53188 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 53188) = 31104 * q + 26594 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 26594) = 15552 * q + 13297 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 13297) = 46656 * q + 39892 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 39892) = 23328 * q + 19946 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 19946) = 11664 * q + 9973 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 9973) = 34992 * q + 29920 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 29920) = 17496 * q + 14960 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 14960) = 8748 * q + 7480 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 7480) = 4374 * q + 3740 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7067 (y : ℕ) (h : y % 8192 = 7067) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7067 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7067) = 24576 * q + 21202 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 21202) = 12288 * q + 10601 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 10601) = 36864 * q + 31804 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 31804) = 18432 * q + 15902 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 15902) = 9216 * q + 7951 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 7951) = 27648 * q + 23854 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 23854) = 13824 * q + 11927 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 11927) = 41472 * q + 35782 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 35782) = 20736 * q + 17891 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 17891) = 62208 * q + 53674 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 53674) = 31104 * q + 26837 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 26837) = 93312 * q + 80512 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 80512) = 46656 * q + 40256 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 40256) = 23328 * q + 20128 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 20128) = 11664 * q + 10064 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 10064) = 5832 * q + 5032 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7259 (y : ℕ) (h : y % 8192 = 7259) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7259 := ⟨y / 8192, by omega⟩
  refine ⟨21, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7259) = 24576 * q + 21778 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 21778) = 12288 * q + 10889 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 10889) = 36864 * q + 32668 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 32668) = 18432 * q + 16334 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 16334) = 9216 * q + 8167 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 8167) = 27648 * q + 24502 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 24502) = 13824 * q + 12251 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 12251) = 41472 * q + 36754 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 36754) = 20736 * q + 18377 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 18377) = 62208 * q + 55132 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 55132) = 31104 * q + 27566 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 27566) = 15552 * q + 13783 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 13783) = 46656 * q + 41350 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 41350) = 23328 * q + 20675 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 20675) = 69984 * q + 62026 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 62026) = 34992 * q + 31013 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 31013) = 104976 * q + 93040 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (104976 * q + 93040) = 52488 * q + 46520 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (52488 * q + 46520) = 26244 * q + 23260 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e20 : hailstoneStep (26244 * q + 23260) = 13122 * q + 11630 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e21 : hailstoneStep (13122 * q + 11630) = 6561 * q + 5815 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19, a000079_iter e20, a000079_iter e21,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7515 (y : ℕ) (h : y % 8192 = 7515) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7515 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7515) = 24576 * q + 22546 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 22546) = 12288 * q + 11273 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 11273) = 36864 * q + 33820 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 33820) = 18432 * q + 16910 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 16910) = 9216 * q + 8455 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 8455) = 27648 * q + 25366 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 25366) = 13824 * q + 12683 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 12683) = 41472 * q + 38050 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 38050) = 20736 * q + 19025 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 19025) = 62208 * q + 57076 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 57076) = 31104 * q + 28538 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 28538) = 15552 * q + 14269 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 14269) = 46656 * q + 42808 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 42808) = 23328 * q + 21404 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 21404) = 11664 * q + 10702 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 10702) = 5832 * q + 5351 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7675 (y : ℕ) (h : y % 8192 = 7675) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7675 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7675) = 24576 * q + 23026 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 23026) = 12288 * q + 11513 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 11513) = 36864 * q + 34540 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 34540) = 18432 * q + 17270 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 17270) = 9216 * q + 8635 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 8635) = 27648 * q + 25906 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 25906) = 13824 * q + 12953 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 12953) = 41472 * q + 38860 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 38860) = 20736 * q + 19430 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 19430) = 10368 * q + 9715 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (10368 * q + 9715) = 31104 * q + 29146 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 29146) = 15552 * q + 14573 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 14573) = 46656 * q + 43720 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 43720) = 23328 * q + 21860 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 21860) = 11664 * q + 10930 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 10930) = 5832 * q + 5465 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_7771 (y : ℕ) (h : y % 8192 = 7771) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 7771 := ⟨y / 8192, by omega⟩
  refine ⟨19, ?_⟩
  have e1 : hailstoneStep (8192 * q + 7771) = 24576 * q + 23314 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 23314) = 12288 * q + 11657 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 11657) = 36864 * q + 34972 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 34972) = 18432 * q + 17486 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 17486) = 9216 * q + 8743 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 8743) = 27648 * q + 26230 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 26230) = 13824 * q + 13115 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 13115) = 41472 * q + 39346 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 39346) = 20736 * q + 19673 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 19673) = 62208 * q + 59020 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 59020) = 31104 * q + 29510 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 29510) = 15552 * q + 14755 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (15552 * q + 14755) = 46656 * q + 44266 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 44266) = 23328 * q + 22133 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 22133) = 69984 * q + 66400 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (69984 * q + 66400) = 34992 * q + 33200 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e17 : hailstoneStep (34992 * q + 33200) = 17496 * q + 16600 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e18 : hailstoneStep (17496 * q + 16600) = 8748 * q + 8300 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e19 : hailstoneStep (8748 * q + 8300) = 4374 * q + 4150 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16, a000079_iter e17, a000079_iter e18, a000079_iter e19,
    Function.iterate_zero_apply]
  omega

private theorem a000079_cert_8091 (y : ℕ) (h : y % 8192 = 8091) :
    ∃ k : ℕ, hailstoneStep^[k] y < y := by
  obtain ⟨q, rfl⟩ : ∃ q, y = 8192 * q + 8091 := ⟨y / 8192, by omega⟩
  refine ⟨16, ?_⟩
  have e1 : hailstoneStep (8192 * q + 8091) = 24576 * q + 24274 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e2 : hailstoneStep (24576 * q + 24274) = 12288 * q + 12137 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e3 : hailstoneStep (12288 * q + 12137) = 36864 * q + 36412 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e4 : hailstoneStep (36864 * q + 36412) = 18432 * q + 18206 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e5 : hailstoneStep (18432 * q + 18206) = 9216 * q + 9103 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e6 : hailstoneStep (9216 * q + 9103) = 27648 * q + 27310 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e7 : hailstoneStep (27648 * q + 27310) = 13824 * q + 13655 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e8 : hailstoneStep (13824 * q + 13655) = 41472 * q + 40966 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e9 : hailstoneStep (41472 * q + 40966) = 20736 * q + 20483 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e10 : hailstoneStep (20736 * q + 20483) = 62208 * q + 61450 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e11 : hailstoneStep (62208 * q + 61450) = 31104 * q + 30725 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e12 : hailstoneStep (31104 * q + 30725) = 93312 * q + 92176 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e13 : hailstoneStep (93312 * q + 92176) = 46656 * q + 46088 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e14 : hailstoneStep (46656 * q + 46088) = 23328 * q + 23044 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e15 : hailstoneStep (23328 * q + 23044) = 11664 * q + 11522 := by
    unfold hailstoneStep; split_ifs <;> omega
  have e16 : hailstoneStep (11664 * q + 11522) = 5832 * q + 5761 := by
    unfold hailstoneStep; split_ifs <;> omega
  rw [a000079_iter e1, a000079_iter e2, a000079_iter e3, a000079_iter e4, a000079_iter e5, a000079_iter e6, a000079_iter e7, a000079_iter e8, a000079_iter e9, a000079_iter e10, a000079_iter e11, a000079_iter e12, a000079_iter e13, a000079_iter e14, a000079_iter e15, a000079_iter e16,
    Function.iterate_zero_apply]
  omega

theorem OMA.solution : OMA.R_oeis_a000079_R1_H1_R1.H1 := by
  intro n _hn _h256 hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [a000079_cert_347 n h, a000079_cert_507 n h, a000079_cert_539 n h, a000079_cert_923 n h, a000079_cert_1019 n h, a000079_cert_1371 n h, a000079_cert_1435 n h, a000079_cert_1531 n h, a000079_cert_1563 n h, a000079_cert_1787 n h, a000079_cert_1947 n h, a000079_cert_2075 n h, a000079_cert_2203 n h, a000079_cert_2331 n h, a000079_cert_2395 n h, a000079_cert_2555 n h, a000079_cert_2587 n h, a000079_cert_2907 n h, a000079_cert_2971 n h, a000079_cert_3067 n h, a000079_cert_3419 n h, a000079_cert_3483 n h, a000079_cert_3579 n h, a000079_cert_3675 n h, a000079_cert_3835 n h, a000079_cert_3995 n h, a000079_cert_4091 n h, a000079_cert_4251 n h, a000079_cert_4443 n h, a000079_cert_4507 n h, a000079_cert_4603 n h, a000079_cert_4859 n h, a000079_cert_4955 n h, a000079_cert_5019 n h, a000079_cert_5115 n h, a000079_cert_5275 n h, a000079_cert_5371 n h, a000079_cert_5467 n h, a000079_cert_5531 n h, a000079_cert_5627 n h, a000079_cert_5723 n h, a000079_cert_5787 n h, a000079_cert_5883 n h, a000079_cert_5979 n h, a000079_cert_6043 n h, a000079_cert_6299 n h, a000079_cert_6491 n h, a000079_cert_6651 n h, a000079_cert_6683 n h, a000079_cert_6747 n h, a000079_cert_7003 n h, a000079_cert_7067 n h, a000079_cert_7259 n h, a000079_cert_7515 n h, a000079_cert_7675 n h, a000079_cert_7771 n h, a000079_cert_8091 n h]
