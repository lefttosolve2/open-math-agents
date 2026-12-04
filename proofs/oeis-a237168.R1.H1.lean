import OMAReductions.R_oeis_a237168_R1

-- Step oeis-a237168.R1.H1: hypothesis H1 of reduction oeis-a237168.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 12 < n → n ≤ 3000 → 0 < a n





-- Finite range of Zhi-Wei Sun's totient conjecture, formalized by @JeremyDevs.
-- @goldjoshua81-dev supplied the finite-range reduction and earlier computation.
namespace OMA.S_oeis_a237168

private def good (p : ℕ) : Prop := p.Prime ∧ (Nat.totient (p+1)-1).Prime ∧ (Nat.totient (p+1)+1).Prime

private theorem good_of_totient {p v : ℕ} (hp : Nat.Prime p)
    (hv : Nat.totient (p+1) = v) (hm : (v-1).Prime) (ha : (v+1).Prime) : good p := by
  unfold good
  rw [hv]
  exact ⟨hp, hm, ha⟩

private theorem from_witness {n p q : ℕ} (he : 2*p+q+1=2*n) (hp : good p) (hq : q.Prime) : 0 < a n := by
  classical
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro t ht
    obtain ⟨i,j⟩ := t
    have h : 2*i+j+1=2*n := ht.1
    exact ⟨by change i ≤ 2*n; omega, by change j ≤ 2*n; omega⟩
  exact (Set.ncard_pos hf).mpr ⟨(p,q),he,hp.1,hq,hp.2⟩

private theorem phi_2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num : Nat.Prime 2)

private theorem phi_3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num : Nat.Prime 3)

private theorem phi_4 : Nat.totient 4 = 2 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 1

private theorem phi_5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)

private theorem phi_7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num : Nat.Prime 7)

private theorem phi_8 : Nat.totient 8 = 4 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 2

private theorem phi_9 : Nat.totient 9 = 6 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 1

private theorem phi_11 : Nat.totient 11 = 10 := Nat.totient_prime (by norm_num : Nat.Prime 11)

private theorem phi_12 : Nat.totient 12 = 4 := by
  change Nat.totient (4 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 3), phi_4, phi_3]

private theorem phi_13 : Nat.totient 13 = 12 := Nat.totient_prime (by norm_num : Nat.Prime 13)

private theorem phi_14 : Nat.totient 14 = 6 := by
  change Nat.totient (2 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 7), phi_2, phi_7]

private theorem phi_18 : Nat.totient 18 = 6 := by
  change Nat.totient (2 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 9), phi_2, phi_9]

private theorem phi_19 : Nat.totient 19 = 18 := Nat.totient_prime (by norm_num : Nat.Prime 19)

private theorem phi_21 : Nat.totient 21 = 12 := by
  change Nat.totient (3 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 7), phi_3, phi_7]

private theorem phi_27 : Nat.totient 27 = 18 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 2

private theorem phi_31 : Nat.totient 31 = 30 := Nat.totient_prime (by norm_num : Nat.Prime 31)

private theorem phi_35 : Nat.totient 35 = 24 := by
  change Nat.totient (5 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 7), phi_5, phi_7]

private theorem phi_38 : Nat.totient 38 = 18 := by
  change Nat.totient (2 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 19), phi_2, phi_19]

private theorem phi_42 : Nat.totient 42 = 12 := by
  change Nat.totient (2 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 21), phi_2, phi_21]

private theorem phi_49 : Nat.totient 49 = 42 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1

private theorem phi_54 : Nat.totient 54 = 18 := by
  change Nat.totient (2 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 27), phi_2, phi_27]

private theorem phi_57 : Nat.totient 57 = 36 := by
  change Nat.totient (3 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 19), phi_3, phi_19]

private theorem phi_62 : Nat.totient 62 = 30 := by
  change Nat.totient (2 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 31), phi_2, phi_31]

private theorem phi_63 : Nat.totient 63 = 36 := by
  change Nat.totient (9 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 7), phi_9, phi_7]

private theorem phi_91 : Nat.totient 91 = 72 := by
  change Nat.totient (7 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 13), phi_7, phi_13]

private theorem phi_98 : Nat.totient 98 = 42 := by
  change Nat.totient (2 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 49), phi_2, phi_49]

private theorem phi_99 : Nat.totient 99 = 60 := by
  change Nat.totient (9 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 11), phi_9, phi_11]

private theorem phi_105 : Nat.totient 105 = 48 := by
  change Nat.totient (3 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 35), phi_3, phi_35]

private theorem phi_117 : Nat.totient 117 = 72 := by
  change Nat.totient (9 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 13), phi_9, phi_13]

private theorem phi_135 : Nat.totient 135 = 72 := by
  change Nat.totient (27 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 5), phi_27, phi_5]

private theorem phi_152 : Nat.totient 152 = 72 := by
  change Nat.totient (8 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 19), phi_8, phi_19]

private theorem phi_155 : Nat.totient 155 = 120 := by
  change Nat.totient (5 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 31), phi_5, phi_31]

private theorem phi_182 : Nat.totient 182 = 72 := by
  change Nat.totient (2 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 91), phi_2, phi_91]

private theorem phi_198 : Nat.totient 198 = 60 := by
  change Nat.totient (2 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 99), phi_2, phi_99]

private theorem phi_217 : Nat.totient 217 = 180 := by
  change Nat.totient (7 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 31), phi_7, phi_31]

private theorem phi_228 : Nat.totient 228 = 72 := by
  change Nat.totient (4 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 57), phi_4, phi_57]

private theorem phi_229 : Nat.totient 229 = 228 := Nat.totient_prime (by norm_num : Nat.Prime 229)

private theorem phi_234 : Nat.totient 234 = 72 := by
  change Nat.totient (2 * 117) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 117), phi_2, phi_117]

private theorem phi_252 : Nat.totient 252 = 72 := by
  change Nat.totient (4 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 63), phi_4, phi_63]

private theorem phi_270 : Nat.totient 270 = 72 := by
  change Nat.totient (2 * 135) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 135), phi_2, phi_135]

private theorem phi_271 : Nat.totient 271 = 270 := Nat.totient_prime (by norm_num : Nat.Prime 271)

private theorem phi_297 : Nat.totient 297 = 180 := by
  change Nat.totient (27 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 11), phi_27, phi_11]

private theorem phi_434 : Nat.totient 434 = 180 := by
  change Nat.totient (2 * 217) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 217), phi_2, phi_217]

private theorem phi_458 : Nat.totient 458 = 228 := by
  change Nat.totient (2 * 229) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 229), phi_2, phi_229]

private theorem phi_465 : Nat.totient 465 = 240 := by
  change Nat.totient (3 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 155), phi_3, phi_155]

private theorem phi_542 : Nat.totient 542 = 270 := by
  change Nat.totient (2 * 271) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 271), phi_2, phi_271]

private theorem phi_594 : Nat.totient 594 = 180 := by
  change Nat.totient (2 * 297) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 297), phi_2, phi_297]

private theorem phi_620 : Nat.totient 620 = 240 := by
  change Nat.totient (4 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 155), phi_4, phi_155]

private theorem phi_840 : Nat.totient 840 = 192 := by
  change Nat.totient (8 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 105), phi_8, phi_105]

private theorem phi_930 : Nat.totient 930 = 240 := by
  change Nat.totient (2 * 465) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 465), phi_2, phi_465]

private theorem good_11 : good 11 := good_of_totient (v := 4) (by norm_num) phi_12 (by norm_num) (by norm_num)

private theorem good_13 : good 13 := good_of_totient (v := 6) (by norm_num) phi_14 (by norm_num) (by norm_num)

private theorem good_7 : good 7 := good_of_totient (v := 4) (by norm_num) phi_8 (by norm_num) (by norm_num)

private theorem good_17 : good 17 := good_of_totient (v := 6) (by norm_num) phi_18 (by norm_num) (by norm_num)

private theorem good_61 : good 61 := good_of_totient (v := 30) (by norm_num) phi_62 (by norm_num) (by norm_num)

private theorem good_233 : good 233 := good_of_totient (v := 72) (by norm_num) phi_234 (by norm_num) (by norm_num)

private theorem good_41 : good 41 := good_of_totient (v := 12) (by norm_num) phi_42 (by norm_num) (by norm_num)

private theorem good_619 : good 619 := good_of_totient (v := 240) (by norm_num) phi_620 (by norm_num) (by norm_num)

private theorem good_197 : good 197 := good_of_totient (v := 60) (by norm_num) phi_198 (by norm_num) (by norm_num)

private theorem good_97 : good 97 := good_of_totient (v := 42) (by norm_num) phi_98 (by norm_num) (by norm_num)

private theorem good_53 : good 53 := good_of_totient (v := 18) (by norm_num) phi_54 (by norm_num) (by norm_num)

private theorem good_151 : good 151 := good_of_totient (v := 72) (by norm_num) phi_152 (by norm_num) (by norm_num)

private theorem good_839 : good 839 := good_of_totient (v := 192) (by norm_num) phi_840 (by norm_num) (by norm_num)

private theorem good_433 : good 433 := good_of_totient (v := 180) (by norm_num) phi_434 (by norm_num) (by norm_num)

private theorem good_457 : good 457 := good_of_totient (v := 228) (by norm_num) phi_458 (by norm_num) (by norm_num)

private theorem good_227 : good 227 := good_of_totient (v := 72) (by norm_num) phi_228 (by norm_num) (by norm_num)

private theorem good_181 : good 181 := good_of_totient (v := 72) (by norm_num) phi_182 (by norm_num) (by norm_num)

private theorem good_929 : good 929 := good_of_totient (v := 240) (by norm_num) phi_930 (by norm_num) (by norm_num)

private theorem good_37 : good 37 := good_of_totient (v := 18) (by norm_num) phi_38 (by norm_num) (by norm_num)

private theorem good_593 : good 593 := good_of_totient (v := 180) (by norm_num) phi_594 (by norm_num) (by norm_num)

private theorem good_541 : good 541 := good_of_totient (v := 270) (by norm_num) phi_542 (by norm_num) (by norm_num)

private theorem good_251 : good 251 := good_of_totient (v := 72) (by norm_num) phi_252 (by norm_num) (by norm_num)

private theorem good_269 : good 269 := good_of_totient (v := 72) (by norm_num) phi_270 (by norm_num) (by norm_num)

private theorem pr_3 : Nat.Prime 3 := by norm_num

private theorem pr_5 : Nat.Prime 5 := by norm_num

private theorem pr_7 : Nat.Prime 7 := by norm_num

private theorem pr_11 : Nat.Prime 11 := by norm_num

private theorem pr_13 : Nat.Prime 13 := by norm_num

private theorem pr_17 : Nat.Prime 17 := by norm_num

private theorem pr_19 : Nat.Prime 19 := by norm_num

private theorem pr_23 : Nat.Prime 23 := by norm_num

private theorem pr_29 : Nat.Prime 29 := by norm_num

private theorem pr_31 : Nat.Prime 31 := by norm_num

private theorem pr_37 : Nat.Prime 37 := by norm_num

private theorem pr_41 : Nat.Prime 41 := by norm_num

private theorem pr_43 : Nat.Prime 43 := by norm_num

private theorem pr_47 : Nat.Prime 47 := by norm_num

private theorem pr_53 : Nat.Prime 53 := by norm_num

private theorem pr_59 : Nat.Prime 59 := by norm_num

private theorem pr_61 : Nat.Prime 61 := by norm_num

private theorem pr_67 : Nat.Prime 67 := by norm_num

private theorem pr_71 : Nat.Prime 71 := by norm_num

private theorem pr_73 : Nat.Prime 73 := by norm_num

private theorem pr_79 : Nat.Prime 79 := by norm_num

private theorem pr_83 : Nat.Prime 83 := by norm_num

private theorem pr_89 : Nat.Prime 89 := by norm_num

private theorem pr_97 : Nat.Prime 97 := by norm_num

private theorem pr_101 : Nat.Prime 101 := by norm_num

private theorem pr_103 : Nat.Prime 103 := by norm_num

private theorem pr_107 : Nat.Prime 107 := by norm_num

private theorem pr_109 : Nat.Prime 109 := by norm_num

private theorem pr_113 : Nat.Prime 113 := by norm_num

private theorem pr_127 : Nat.Prime 127 := by norm_num

private theorem pr_131 : Nat.Prime 131 := by norm_num

private theorem pr_137 : Nat.Prime 137 := by norm_num

private theorem pr_139 : Nat.Prime 139 := by norm_num

private theorem pr_149 : Nat.Prime 149 := by norm_num

private theorem pr_151 : Nat.Prime 151 := by norm_num

private theorem pr_157 : Nat.Prime 157 := by norm_num

private theorem pr_163 : Nat.Prime 163 := by norm_num

private theorem pr_167 : Nat.Prime 167 := by norm_num

private theorem pr_173 : Nat.Prime 173 := by norm_num

private theorem pr_179 : Nat.Prime 179 := by norm_num

private theorem pr_181 : Nat.Prime 181 := by norm_num

private theorem pr_191 : Nat.Prime 191 := by norm_num

private theorem pr_193 : Nat.Prime 193 := by norm_num

private theorem pr_197 : Nat.Prime 197 := by norm_num

private theorem pr_199 : Nat.Prime 199 := by norm_num

private theorem pr_211 : Nat.Prime 211 := by norm_num

private theorem pr_223 : Nat.Prime 223 := by norm_num

private theorem pr_227 : Nat.Prime 227 := by norm_num

private theorem pr_229 : Nat.Prime 229 := by norm_num

private theorem pr_233 : Nat.Prime 233 := by norm_num

private theorem pr_239 : Nat.Prime 239 := by norm_num

private theorem pr_241 : Nat.Prime 241 := by norm_num

private theorem pr_251 : Nat.Prime 251 := by norm_num

private theorem pr_257 : Nat.Prime 257 := by norm_num

private theorem pr_263 : Nat.Prime 263 := by norm_num

private theorem pr_269 : Nat.Prime 269 := by norm_num

private theorem pr_271 : Nat.Prime 271 := by norm_num

private theorem pr_277 : Nat.Prime 277 := by norm_num

private theorem pr_281 : Nat.Prime 281 := by norm_num

private theorem pr_283 : Nat.Prime 283 := by norm_num

private theorem pr_293 : Nat.Prime 293 := by norm_num

private theorem pr_307 : Nat.Prime 307 := by norm_num

private theorem pr_311 : Nat.Prime 311 := by norm_num

private theorem pr_313 : Nat.Prime 313 := by norm_num

private theorem pr_317 : Nat.Prime 317 := by norm_num

private theorem pr_331 : Nat.Prime 331 := by norm_num

private theorem pr_337 : Nat.Prime 337 := by norm_num

private theorem pr_347 : Nat.Prime 347 := by norm_num

private theorem pr_349 : Nat.Prime 349 := by norm_num

private theorem pr_353 : Nat.Prime 353 := by norm_num

private theorem pr_359 : Nat.Prime 359 := by norm_num

private theorem pr_367 : Nat.Prime 367 := by norm_num

private theorem pr_373 : Nat.Prime 373 := by norm_num

private theorem pr_379 : Nat.Prime 379 := by norm_num

private theorem pr_383 : Nat.Prime 383 := by norm_num

private theorem pr_389 : Nat.Prime 389 := by norm_num

private theorem pr_397 : Nat.Prime 397 := by norm_num

private theorem pr_401 : Nat.Prime 401 := by norm_num

private theorem pr_409 : Nat.Prime 409 := by norm_num

private theorem pr_419 : Nat.Prime 419 := by norm_num

private theorem pr_421 : Nat.Prime 421 := by norm_num

private theorem pr_431 : Nat.Prime 431 := by norm_num

private theorem pr_433 : Nat.Prime 433 := by norm_num

private theorem pr_439 : Nat.Prime 439 := by norm_num

private theorem pr_443 : Nat.Prime 443 := by norm_num

private theorem pr_449 : Nat.Prime 449 := by norm_num

private theorem pr_457 : Nat.Prime 457 := by norm_num

private theorem pr_461 : Nat.Prime 461 := by norm_num

private theorem pr_463 : Nat.Prime 463 := by norm_num

private theorem pr_467 : Nat.Prime 467 := by norm_num

private theorem pr_479 : Nat.Prime 479 := by norm_num

private theorem pr_487 : Nat.Prime 487 := by norm_num

private theorem pr_491 : Nat.Prime 491 := by norm_num

private theorem pr_499 : Nat.Prime 499 := by norm_num

private theorem pr_503 : Nat.Prime 503 := by norm_num

private theorem pr_509 : Nat.Prime 509 := by norm_num

private theorem pr_521 : Nat.Prime 521 := by norm_num

private theorem pr_523 : Nat.Prime 523 := by norm_num

private theorem pr_541 : Nat.Prime 541 := by norm_num

private theorem pr_547 : Nat.Prime 547 := by norm_num

private theorem pr_557 : Nat.Prime 557 := by norm_num

private theorem pr_563 : Nat.Prime 563 := by norm_num

private theorem pr_569 : Nat.Prime 569 := by norm_num

private theorem pr_571 : Nat.Prime 571 := by norm_num

private theorem pr_577 : Nat.Prime 577 := by norm_num

private theorem pr_587 : Nat.Prime 587 := by norm_num

private theorem pr_593 : Nat.Prime 593 := by norm_num

private theorem pr_599 : Nat.Prime 599 := by norm_num

private theorem pr_601 : Nat.Prime 601 := by norm_num

private theorem pr_607 : Nat.Prime 607 := by norm_num

private theorem pr_613 : Nat.Prime 613 := by norm_num

private theorem pr_617 : Nat.Prime 617 := by norm_num

private theorem pr_619 : Nat.Prime 619 := by norm_num

private theorem pr_631 : Nat.Prime 631 := by norm_num

private theorem pr_641 : Nat.Prime 641 := by norm_num

private theorem pr_643 : Nat.Prime 643 := by norm_num

private theorem pr_647 : Nat.Prime 647 := by norm_num

private theorem pr_653 : Nat.Prime 653 := by norm_num

private theorem pr_659 : Nat.Prime 659 := by norm_num

private theorem pr_661 : Nat.Prime 661 := by norm_num

private theorem pr_673 : Nat.Prime 673 := by norm_num

private theorem pr_677 : Nat.Prime 677 := by norm_num

private theorem pr_683 : Nat.Prime 683 := by norm_num

private theorem pr_691 : Nat.Prime 691 := by norm_num

private theorem pr_701 : Nat.Prime 701 := by norm_num

private theorem pr_709 : Nat.Prime 709 := by norm_num

private theorem pr_719 : Nat.Prime 719 := by norm_num

private theorem pr_727 : Nat.Prime 727 := by norm_num

private theorem pr_733 : Nat.Prime 733 := by norm_num

private theorem pr_739 : Nat.Prime 739 := by norm_num

private theorem pr_743 : Nat.Prime 743 := by norm_num

private theorem pr_751 : Nat.Prime 751 := by norm_num

private theorem pr_757 : Nat.Prime 757 := by norm_num

private theorem pr_761 : Nat.Prime 761 := by norm_num

private theorem pr_769 : Nat.Prime 769 := by norm_num

private theorem pr_773 : Nat.Prime 773 := by norm_num

private theorem pr_787 : Nat.Prime 787 := by norm_num

private theorem pr_797 : Nat.Prime 797 := by norm_num

private theorem pr_809 : Nat.Prime 809 := by norm_num

private theorem pr_811 : Nat.Prime 811 := by norm_num

private theorem pr_821 : Nat.Prime 821 := by norm_num

private theorem pr_823 : Nat.Prime 823 := by norm_num

private theorem pr_827 : Nat.Prime 827 := by norm_num

private theorem pr_829 : Nat.Prime 829 := by norm_num

private theorem pr_839 : Nat.Prime 839 := by norm_num

private theorem pr_853 : Nat.Prime 853 := by norm_num

private theorem pr_857 : Nat.Prime 857 := by norm_num

private theorem pr_859 : Nat.Prime 859 := by norm_num

private theorem pr_863 : Nat.Prime 863 := by norm_num

private theorem pr_877 : Nat.Prime 877 := by norm_num

private theorem pr_881 : Nat.Prime 881 := by norm_num

private theorem pr_883 : Nat.Prime 883 := by norm_num

private theorem pr_887 : Nat.Prime 887 := by norm_num

private theorem pr_907 : Nat.Prime 907 := by norm_num

private theorem pr_911 : Nat.Prime 911 := by norm_num

private theorem pr_919 : Nat.Prime 919 := by norm_num

private theorem pr_929 : Nat.Prime 929 := by norm_num

private theorem pr_937 : Nat.Prime 937 := by norm_num

private theorem pr_941 : Nat.Prime 941 := by norm_num

private theorem pr_947 : Nat.Prime 947 := by norm_num

private theorem pr_953 : Nat.Prime 953 := by norm_num

private theorem pr_967 : Nat.Prime 967 := by norm_num

private theorem pr_971 : Nat.Prime 971 := by norm_num

private theorem pr_977 : Nat.Prime 977 := by norm_num

private theorem pr_983 : Nat.Prime 983 := by norm_num

private theorem pr_991 : Nat.Prime 991 := by norm_num

private theorem pr_997 : Nat.Prime 997 := by norm_num

private theorem pr_1009 : Nat.Prime 1009 := by norm_num

private theorem pr_1013 : Nat.Prime 1013 := by norm_num

private theorem pr_1019 : Nat.Prime 1019 := by norm_num

private theorem pr_1021 : Nat.Prime 1021 := by norm_num

private theorem pr_1031 : Nat.Prime 1031 := by norm_num

private theorem pr_1033 : Nat.Prime 1033 := by norm_num

private theorem pr_1039 : Nat.Prime 1039 := by norm_num

private theorem pr_1049 : Nat.Prime 1049 := by norm_num

private theorem pr_1051 : Nat.Prime 1051 := by norm_num

private theorem pr_1061 : Nat.Prime 1061 := by norm_num

private theorem pr_1063 : Nat.Prime 1063 := by norm_num

private theorem pr_1069 : Nat.Prime 1069 := by norm_num

private theorem pr_1087 : Nat.Prime 1087 := by norm_num

private theorem pr_1091 : Nat.Prime 1091 := by norm_num

private theorem pr_1093 : Nat.Prime 1093 := by norm_num

private theorem pr_1097 : Nat.Prime 1097 := by norm_num

private theorem pr_1103 : Nat.Prime 1103 := by norm_num

private theorem pr_1109 : Nat.Prime 1109 := by norm_num

private theorem pr_1117 : Nat.Prime 1117 := by norm_num

private theorem pr_1123 : Nat.Prime 1123 := by norm_num

private theorem pr_1129 : Nat.Prime 1129 := by norm_num

private theorem pr_1151 : Nat.Prime 1151 := by norm_num

private theorem pr_1153 : Nat.Prime 1153 := by norm_num

private theorem pr_1163 : Nat.Prime 1163 := by norm_num

private theorem pr_1171 : Nat.Prime 1171 := by norm_num

private theorem pr_1181 : Nat.Prime 1181 := by norm_num

private theorem pr_1187 : Nat.Prime 1187 := by norm_num

private theorem pr_1193 : Nat.Prime 1193 := by norm_num

private theorem pr_1201 : Nat.Prime 1201 := by norm_num

private theorem pr_1213 : Nat.Prime 1213 := by norm_num

private theorem pr_1217 : Nat.Prime 1217 := by norm_num

private theorem pr_1223 : Nat.Prime 1223 := by norm_num

private theorem pr_1229 : Nat.Prime 1229 := by norm_num

private theorem pr_1231 : Nat.Prime 1231 := by norm_num

private theorem pr_1237 : Nat.Prime 1237 := by norm_num

private theorem pr_1249 : Nat.Prime 1249 := by norm_num

private theorem pr_1259 : Nat.Prime 1259 := by norm_num

private theorem pr_1277 : Nat.Prime 1277 := by norm_num

private theorem pr_1279 : Nat.Prime 1279 := by norm_num

private theorem pr_1283 : Nat.Prime 1283 := by norm_num

private theorem pr_1289 : Nat.Prime 1289 := by norm_num

private theorem pr_1291 : Nat.Prime 1291 := by norm_num

private theorem pr_1297 : Nat.Prime 1297 := by norm_num

private theorem pr_1301 : Nat.Prime 1301 := by norm_num

private theorem pr_1303 : Nat.Prime 1303 := by norm_num

private theorem pr_1307 : Nat.Prime 1307 := by norm_num

private theorem pr_1319 : Nat.Prime 1319 := by norm_num

private theorem pr_1321 : Nat.Prime 1321 := by norm_num

private theorem pr_1327 : Nat.Prime 1327 := by norm_num

private theorem pr_1361 : Nat.Prime 1361 := by norm_num

private theorem pr_1367 : Nat.Prime 1367 := by norm_num

private theorem pr_1373 : Nat.Prime 1373 := by norm_num

private theorem pr_1381 : Nat.Prime 1381 := by norm_num

private theorem pr_1399 : Nat.Prime 1399 := by norm_num

private theorem pr_1409 : Nat.Prime 1409 := by norm_num

private theorem pr_1423 : Nat.Prime 1423 := by norm_num

private theorem pr_1427 : Nat.Prime 1427 := by norm_num

private theorem pr_1429 : Nat.Prime 1429 := by norm_num

private theorem pr_1433 : Nat.Prime 1433 := by norm_num

private theorem pr_1439 : Nat.Prime 1439 := by norm_num

private theorem pr_1447 : Nat.Prime 1447 := by norm_num

private theorem pr_1451 : Nat.Prime 1451 := by norm_num

private theorem pr_1453 : Nat.Prime 1453 := by norm_num

private theorem pr_1459 : Nat.Prime 1459 := by norm_num

private theorem pr_1471 : Nat.Prime 1471 := by norm_num

private theorem pr_1481 : Nat.Prime 1481 := by norm_num

private theorem pr_1483 : Nat.Prime 1483 := by norm_num

private theorem pr_1487 : Nat.Prime 1487 := by norm_num

private theorem pr_1489 : Nat.Prime 1489 := by norm_num

private theorem pr_1493 : Nat.Prime 1493 := by norm_num

private theorem pr_1499 : Nat.Prime 1499 := by norm_num

private theorem pr_1511 : Nat.Prime 1511 := by norm_num

private theorem pr_1523 : Nat.Prime 1523 := by norm_num

private theorem pr_1531 : Nat.Prime 1531 := by norm_num

private theorem pr_1543 : Nat.Prime 1543 := by norm_num

private theorem pr_1549 : Nat.Prime 1549 := by norm_num

private theorem pr_1553 : Nat.Prime 1553 := by norm_num

private theorem pr_1559 : Nat.Prime 1559 := by norm_num

private theorem pr_1567 : Nat.Prime 1567 := by norm_num

private theorem pr_1571 : Nat.Prime 1571 := by norm_num

private theorem pr_1579 : Nat.Prime 1579 := by norm_num

private theorem pr_1583 : Nat.Prime 1583 := by norm_num

private theorem pr_1597 : Nat.Prime 1597 := by norm_num

private theorem pr_1601 : Nat.Prime 1601 := by norm_num

private theorem pr_1607 : Nat.Prime 1607 := by norm_num

private theorem pr_1609 : Nat.Prime 1609 := by norm_num

private theorem pr_1613 : Nat.Prime 1613 := by norm_num

private theorem pr_1619 : Nat.Prime 1619 := by norm_num

private theorem pr_1621 : Nat.Prime 1621 := by norm_num

private theorem pr_1627 : Nat.Prime 1627 := by norm_num

private theorem pr_1637 : Nat.Prime 1637 := by norm_num

private theorem pr_1657 : Nat.Prime 1657 := by norm_num

private theorem pr_1663 : Nat.Prime 1663 := by norm_num

private theorem pr_1667 : Nat.Prime 1667 := by norm_num

private theorem pr_1669 : Nat.Prime 1669 := by norm_num

private theorem pr_1693 : Nat.Prime 1693 := by norm_num

private theorem pr_1697 : Nat.Prime 1697 := by norm_num

private theorem pr_1699 : Nat.Prime 1699 := by norm_num

private theorem pr_1709 : Nat.Prime 1709 := by norm_num

private theorem pr_1721 : Nat.Prime 1721 := by norm_num

private theorem pr_1723 : Nat.Prime 1723 := by norm_num

private theorem pr_1733 : Nat.Prime 1733 := by norm_num

private theorem pr_1741 : Nat.Prime 1741 := by norm_num

private theorem pr_1747 : Nat.Prime 1747 := by norm_num

private theorem pr_1753 : Nat.Prime 1753 := by norm_num

private theorem pr_1759 : Nat.Prime 1759 := by norm_num

private theorem pr_1777 : Nat.Prime 1777 := by norm_num

private theorem pr_1783 : Nat.Prime 1783 := by norm_num

private theorem pr_1787 : Nat.Prime 1787 := by norm_num

private theorem pr_1789 : Nat.Prime 1789 := by norm_num

private theorem pr_1801 : Nat.Prime 1801 := by norm_num

private theorem pr_1811 : Nat.Prime 1811 := by norm_num

private theorem pr_1823 : Nat.Prime 1823 := by norm_num

private theorem pr_1831 : Nat.Prime 1831 := by norm_num

private theorem pr_1847 : Nat.Prime 1847 := by norm_num

private theorem pr_1861 : Nat.Prime 1861 := by norm_num

private theorem pr_1867 : Nat.Prime 1867 := by norm_num

private theorem pr_1871 : Nat.Prime 1871 := by norm_num

private theorem pr_1873 : Nat.Prime 1873 := by norm_num

private theorem pr_1877 : Nat.Prime 1877 := by norm_num

private theorem pr_1879 : Nat.Prime 1879 := by norm_num

private theorem pr_1889 : Nat.Prime 1889 := by norm_num

private theorem pr_1901 : Nat.Prime 1901 := by norm_num

private theorem pr_1907 : Nat.Prime 1907 := by norm_num

private theorem pr_1913 : Nat.Prime 1913 := by norm_num

private theorem pr_1931 : Nat.Prime 1931 := by norm_num

private theorem pr_1933 : Nat.Prime 1933 := by norm_num

private theorem pr_1949 : Nat.Prime 1949 := by norm_num

private theorem pr_1951 : Nat.Prime 1951 := by norm_num

private theorem pr_1973 : Nat.Prime 1973 := by norm_num

private theorem pr_1979 : Nat.Prime 1979 := by norm_num

private theorem pr_1987 : Nat.Prime 1987 := by norm_num

private theorem pr_1993 : Nat.Prime 1993 := by norm_num

private theorem pr_1997 : Nat.Prime 1997 := by norm_num

private theorem pr_1999 : Nat.Prime 1999 := by norm_num

private theorem pr_2003 : Nat.Prime 2003 := by norm_num

private theorem pr_2011 : Nat.Prime 2011 := by norm_num

private theorem pr_2017 : Nat.Prime 2017 := by norm_num

private theorem pr_2027 : Nat.Prime 2027 := by norm_num

private theorem pr_2029 : Nat.Prime 2029 := by norm_num

private theorem pr_2039 : Nat.Prime 2039 := by norm_num

private theorem pr_2053 : Nat.Prime 2053 := by norm_num

private theorem pr_2063 : Nat.Prime 2063 := by norm_num

private theorem pr_2069 : Nat.Prime 2069 := by norm_num

private theorem pr_2081 : Nat.Prime 2081 := by norm_num

private theorem pr_2083 : Nat.Prime 2083 := by norm_num

private theorem pr_2087 : Nat.Prime 2087 := by norm_num

private theorem pr_2089 : Nat.Prime 2089 := by norm_num

private theorem pr_2099 : Nat.Prime 2099 := by norm_num

private theorem pr_2111 : Nat.Prime 2111 := by norm_num

private theorem pr_2113 : Nat.Prime 2113 := by norm_num

private theorem pr_2129 : Nat.Prime 2129 := by norm_num

private theorem pr_2131 : Nat.Prime 2131 := by norm_num

private theorem pr_2137 : Nat.Prime 2137 := by norm_num

private theorem pr_2141 : Nat.Prime 2141 := by norm_num

private theorem pr_2143 : Nat.Prime 2143 := by norm_num

private theorem pr_2153 : Nat.Prime 2153 := by norm_num

private theorem pr_2161 : Nat.Prime 2161 := by norm_num

private theorem pr_2179 : Nat.Prime 2179 := by norm_num

private theorem pr_2203 : Nat.Prime 2203 := by norm_num

private theorem pr_2207 : Nat.Prime 2207 := by norm_num

private theorem pr_2213 : Nat.Prime 2213 := by norm_num

private theorem pr_2221 : Nat.Prime 2221 := by norm_num

private theorem pr_2237 : Nat.Prime 2237 := by norm_num

private theorem pr_2239 : Nat.Prime 2239 := by norm_num

private theorem pr_2243 : Nat.Prime 2243 := by norm_num

private theorem pr_2251 : Nat.Prime 2251 := by norm_num

private theorem pr_2267 : Nat.Prime 2267 := by norm_num

private theorem pr_2269 : Nat.Prime 2269 := by norm_num

private theorem pr_2273 : Nat.Prime 2273 := by norm_num

private theorem pr_2281 : Nat.Prime 2281 := by norm_num

private theorem pr_2287 : Nat.Prime 2287 := by norm_num

private theorem pr_2293 : Nat.Prime 2293 := by norm_num

private theorem pr_2297 : Nat.Prime 2297 := by norm_num

private theorem pr_2309 : Nat.Prime 2309 := by norm_num

private theorem pr_2311 : Nat.Prime 2311 := by norm_num

private theorem pr_2333 : Nat.Prime 2333 := by norm_num

private theorem pr_2339 : Nat.Prime 2339 := by norm_num

private theorem pr_2341 : Nat.Prime 2341 := by norm_num

private theorem pr_2347 : Nat.Prime 2347 := by norm_num

private theorem pr_2351 : Nat.Prime 2351 := by norm_num

private theorem pr_2357 : Nat.Prime 2357 := by norm_num

private theorem pr_2371 : Nat.Prime 2371 := by norm_num

private theorem pr_2377 : Nat.Prime 2377 := by norm_num

private theorem pr_2381 : Nat.Prime 2381 := by norm_num

private theorem pr_2383 : Nat.Prime 2383 := by norm_num

private theorem pr_2389 : Nat.Prime 2389 := by norm_num

private theorem pr_2393 : Nat.Prime 2393 := by norm_num

private theorem pr_2399 : Nat.Prime 2399 := by norm_num

private theorem pr_2411 : Nat.Prime 2411 := by norm_num

private theorem pr_2417 : Nat.Prime 2417 := by norm_num

private theorem pr_2423 : Nat.Prime 2423 := by norm_num

private theorem pr_2437 : Nat.Prime 2437 := by norm_num

private theorem pr_2441 : Nat.Prime 2441 := by norm_num

private theorem pr_2447 : Nat.Prime 2447 := by norm_num

private theorem pr_2459 : Nat.Prime 2459 := by norm_num

private theorem pr_2467 : Nat.Prime 2467 := by norm_num

private theorem pr_2473 : Nat.Prime 2473 := by norm_num

private theorem pr_2477 : Nat.Prime 2477 := by norm_num

private theorem pr_2503 : Nat.Prime 2503 := by norm_num

private theorem pr_2521 : Nat.Prime 2521 := by norm_num

private theorem pr_2531 : Nat.Prime 2531 := by norm_num

private theorem pr_2539 : Nat.Prime 2539 := by norm_num

private theorem pr_2543 : Nat.Prime 2543 := by norm_num

private theorem pr_2549 : Nat.Prime 2549 := by norm_num

private theorem pr_2551 : Nat.Prime 2551 := by norm_num

private theorem pr_2557 : Nat.Prime 2557 := by norm_num

private theorem pr_2579 : Nat.Prime 2579 := by norm_num

private theorem pr_2591 : Nat.Prime 2591 := by norm_num

private theorem pr_2593 : Nat.Prime 2593 := by norm_num

private theorem pr_2609 : Nat.Prime 2609 := by norm_num

private theorem pr_2617 : Nat.Prime 2617 := by norm_num

private theorem pr_2621 : Nat.Prime 2621 := by norm_num

private theorem pr_2633 : Nat.Prime 2633 := by norm_num

private theorem pr_2647 : Nat.Prime 2647 := by norm_num

private theorem pr_2657 : Nat.Prime 2657 := by norm_num

private theorem pr_2659 : Nat.Prime 2659 := by norm_num

private theorem pr_2663 : Nat.Prime 2663 := by norm_num

private theorem pr_2671 : Nat.Prime 2671 := by norm_num

private theorem pr_2677 : Nat.Prime 2677 := by norm_num

private theorem pr_2683 : Nat.Prime 2683 := by norm_num

private theorem pr_2687 : Nat.Prime 2687 := by norm_num

private theorem pr_2689 : Nat.Prime 2689 := by norm_num

private theorem pr_2693 : Nat.Prime 2693 := by norm_num

private theorem pr_2699 : Nat.Prime 2699 := by norm_num

private theorem pr_2707 : Nat.Prime 2707 := by norm_num

private theorem pr_2711 : Nat.Prime 2711 := by norm_num

private theorem pr_2713 : Nat.Prime 2713 := by norm_num

private theorem pr_2719 : Nat.Prime 2719 := by norm_num

private theorem pr_2729 : Nat.Prime 2729 := by norm_num

private theorem pr_2731 : Nat.Prime 2731 := by norm_num

private theorem pr_2741 : Nat.Prime 2741 := by norm_num

private theorem pr_2749 : Nat.Prime 2749 := by norm_num

private theorem pr_2753 : Nat.Prime 2753 := by norm_num

private theorem pr_2767 : Nat.Prime 2767 := by norm_num

private theorem pr_2777 : Nat.Prime 2777 := by norm_num

private theorem pr_2789 : Nat.Prime 2789 := by norm_num

private theorem pr_2791 : Nat.Prime 2791 := by norm_num

private theorem pr_2797 : Nat.Prime 2797 := by norm_num

private theorem pr_2801 : Nat.Prime 2801 := by norm_num

private theorem pr_2803 : Nat.Prime 2803 := by norm_num

private theorem pr_2819 : Nat.Prime 2819 := by norm_num

private theorem pr_2833 : Nat.Prime 2833 := by norm_num

private theorem pr_2837 : Nat.Prime 2837 := by norm_num

private theorem pr_2843 : Nat.Prime 2843 := by norm_num

private theorem pr_2851 : Nat.Prime 2851 := by norm_num

private theorem pr_2857 : Nat.Prime 2857 := by norm_num

private theorem pr_2861 : Nat.Prime 2861 := by norm_num

private theorem pr_2879 : Nat.Prime 2879 := by norm_num

private theorem pr_2887 : Nat.Prime 2887 := by norm_num

private theorem pr_2897 : Nat.Prime 2897 := by norm_num

private theorem pr_2903 : Nat.Prime 2903 := by norm_num

private theorem pr_2909 : Nat.Prime 2909 := by norm_num

private theorem pr_2917 : Nat.Prime 2917 := by norm_num

private theorem pr_2927 : Nat.Prime 2927 := by norm_num

private theorem pr_2939 : Nat.Prime 2939 := by norm_num

private theorem pr_2953 : Nat.Prime 2953 := by norm_num

private theorem pr_2957 : Nat.Prime 2957 := by norm_num

private theorem pr_2963 : Nat.Prime 2963 := by norm_num

private theorem pr_2969 : Nat.Prime 2969 := by norm_num

private theorem pr_2971 : Nat.Prime 2971 := by norm_num

private theorem pr_2999 : Nat.Prime 2999 := by norm_num

private theorem pr_3001 : Nat.Prime 3001 := by norm_num

private theorem pr_3011 : Nat.Prime 3011 := by norm_num

private theorem pr_3019 : Nat.Prime 3019 := by norm_num

private theorem pr_3023 : Nat.Prime 3023 := by norm_num

private theorem pr_3037 : Nat.Prime 3037 := by norm_num

private theorem pr_3041 : Nat.Prime 3041 := by norm_num

private theorem pr_3049 : Nat.Prime 3049 := by norm_num

private theorem pr_3061 : Nat.Prime 3061 := by norm_num

private theorem pr_3067 : Nat.Prime 3067 := by norm_num

private theorem pr_3079 : Nat.Prime 3079 := by norm_num

private theorem pr_3083 : Nat.Prime 3083 := by norm_num

private theorem pr_3089 : Nat.Prime 3089 := by norm_num

private theorem pr_3109 : Nat.Prime 3109 := by norm_num

private theorem pr_3119 : Nat.Prime 3119 := by norm_num

private theorem pr_3121 : Nat.Prime 3121 := by norm_num

private theorem pr_3137 : Nat.Prime 3137 := by norm_num

private theorem pr_3163 : Nat.Prime 3163 := by norm_num

private theorem pr_3167 : Nat.Prime 3167 := by norm_num

private theorem pr_3169 : Nat.Prime 3169 := by norm_num

private theorem pr_3181 : Nat.Prime 3181 := by norm_num

private theorem pr_3187 : Nat.Prime 3187 := by norm_num

private theorem pr_3191 : Nat.Prime 3191 := by norm_num

private theorem pr_3203 : Nat.Prime 3203 := by norm_num

private theorem pr_3209 : Nat.Prime 3209 := by norm_num

private theorem pr_3217 : Nat.Prime 3217 := by norm_num

private theorem pr_3221 : Nat.Prime 3221 := by norm_num

private theorem pr_3229 : Nat.Prime 3229 := by norm_num

private theorem pr_3251 : Nat.Prime 3251 := by norm_num

private theorem pr_3253 : Nat.Prime 3253 := by norm_num

private theorem pr_3257 : Nat.Prime 3257 := by norm_num

private theorem pr_3259 : Nat.Prime 3259 := by norm_num

private theorem pr_3271 : Nat.Prime 3271 := by norm_num

private theorem pr_3299 : Nat.Prime 3299 := by norm_num

private theorem pr_3301 : Nat.Prime 3301 := by norm_num

private theorem pr_3307 : Nat.Prime 3307 := by norm_num

private theorem pr_3313 : Nat.Prime 3313 := by norm_num

private theorem pr_3319 : Nat.Prime 3319 := by norm_num

private theorem pr_3323 : Nat.Prime 3323 := by norm_num

private theorem pr_3329 : Nat.Prime 3329 := by norm_num

private theorem pr_3331 : Nat.Prime 3331 := by norm_num

private theorem pr_3343 : Nat.Prime 3343 := by norm_num

private theorem pr_3347 : Nat.Prime 3347 := by norm_num

private theorem pr_3359 : Nat.Prime 3359 := by norm_num

private theorem pr_3361 : Nat.Prime 3361 := by norm_num

private theorem pr_3371 : Nat.Prime 3371 := by norm_num

private theorem pr_3373 : Nat.Prime 3373 := by norm_num

private theorem pr_3389 : Nat.Prime 3389 := by norm_num

private theorem pr_3391 : Nat.Prime 3391 := by norm_num

private theorem pr_3407 : Nat.Prime 3407 := by norm_num

private theorem pr_3413 : Nat.Prime 3413 := by norm_num

private theorem pr_3433 : Nat.Prime 3433 := by norm_num

private theorem pr_3449 : Nat.Prime 3449 := by norm_num

private theorem pr_3457 : Nat.Prime 3457 := by norm_num

private theorem pr_3461 : Nat.Prime 3461 := by norm_num

private theorem pr_3463 : Nat.Prime 3463 := by norm_num

private theorem pr_3467 : Nat.Prime 3467 := by norm_num

private theorem pr_3469 : Nat.Prime 3469 := by norm_num

private theorem pr_3491 : Nat.Prime 3491 := by norm_num

private theorem pr_3499 : Nat.Prime 3499 := by norm_num

private theorem pr_3511 : Nat.Prime 3511 := by norm_num

private theorem pr_3517 : Nat.Prime 3517 := by norm_num

private theorem pr_3527 : Nat.Prime 3527 := by norm_num

private theorem pr_3529 : Nat.Prime 3529 := by norm_num

private theorem pr_3533 : Nat.Prime 3533 := by norm_num

private theorem pr_3539 : Nat.Prime 3539 := by norm_num

private theorem pr_3541 : Nat.Prime 3541 := by norm_num

private theorem pr_3547 : Nat.Prime 3547 := by norm_num

private theorem pr_3557 : Nat.Prime 3557 := by norm_num

private theorem pr_3559 : Nat.Prime 3559 := by norm_num

private theorem pr_3571 : Nat.Prime 3571 := by norm_num

private theorem pr_3581 : Nat.Prime 3581 := by norm_num

private theorem pr_3583 : Nat.Prime 3583 := by norm_num

private theorem pr_3593 : Nat.Prime 3593 := by norm_num

private theorem pr_3607 : Nat.Prime 3607 := by norm_num

private theorem pr_3613 : Nat.Prime 3613 := by norm_num

private theorem pr_3617 : Nat.Prime 3617 := by norm_num

private theorem pr_3623 : Nat.Prime 3623 := by norm_num

private theorem pr_3631 : Nat.Prime 3631 := by norm_num

private theorem pr_3637 : Nat.Prime 3637 := by norm_num

private theorem pr_3643 : Nat.Prime 3643 := by norm_num

private theorem pr_3659 : Nat.Prime 3659 := by norm_num

private theorem pr_3671 : Nat.Prime 3671 := by norm_num

private theorem pr_3673 : Nat.Prime 3673 := by norm_num

private theorem pr_3677 : Nat.Prime 3677 := by norm_num

private theorem pr_3691 : Nat.Prime 3691 := by norm_num

private theorem pr_3697 : Nat.Prime 3697 := by norm_num

private theorem pr_3701 : Nat.Prime 3701 := by norm_num

private theorem pr_3709 : Nat.Prime 3709 := by norm_num

private theorem pr_3719 : Nat.Prime 3719 := by norm_num

private theorem pr_3727 : Nat.Prime 3727 := by norm_num

private theorem pr_3733 : Nat.Prime 3733 := by norm_num

private theorem pr_3739 : Nat.Prime 3739 := by norm_num

private theorem pr_3761 : Nat.Prime 3761 := by norm_num

private theorem pr_3767 : Nat.Prime 3767 := by norm_num

private theorem pr_3769 : Nat.Prime 3769 := by norm_num

private theorem pr_3779 : Nat.Prime 3779 := by norm_num

private theorem pr_3793 : Nat.Prime 3793 := by norm_num

private theorem pr_3797 : Nat.Prime 3797 := by norm_num

private theorem pr_3803 : Nat.Prime 3803 := by norm_num

private theorem pr_3821 : Nat.Prime 3821 := by norm_num

private theorem pr_3823 : Nat.Prime 3823 := by norm_num

private theorem pr_3833 : Nat.Prime 3833 := by norm_num

private theorem pr_3847 : Nat.Prime 3847 := by norm_num

private theorem pr_3851 : Nat.Prime 3851 := by norm_num

private theorem pr_3853 : Nat.Prime 3853 := by norm_num

private theorem pr_3863 : Nat.Prime 3863 := by norm_num

private theorem pr_3877 : Nat.Prime 3877 := by norm_num

private theorem pr_3881 : Nat.Prime 3881 := by norm_num

private theorem pr_3889 : Nat.Prime 3889 := by norm_num

private theorem pr_3907 : Nat.Prime 3907 := by norm_num

private theorem pr_3911 : Nat.Prime 3911 := by norm_num

private theorem pr_3917 : Nat.Prime 3917 := by norm_num

private theorem pr_3919 : Nat.Prime 3919 := by norm_num

private theorem pr_3923 : Nat.Prime 3923 := by norm_num

private theorem pr_3929 : Nat.Prime 3929 := by norm_num

private theorem pr_3931 : Nat.Prime 3931 := by norm_num

private theorem pr_3943 : Nat.Prime 3943 := by norm_num

private theorem pr_3947 : Nat.Prime 3947 := by norm_num

private theorem pr_3967 : Nat.Prime 3967 := by norm_num

private theorem pr_3989 : Nat.Prime 3989 := by norm_num

private theorem pr_4001 : Nat.Prime 4001 := by norm_num

private theorem pr_4003 : Nat.Prime 4003 := by norm_num

private theorem pr_4007 : Nat.Prime 4007 := by norm_num

private theorem pr_4013 : Nat.Prime 4013 := by norm_num

private theorem pr_4019 : Nat.Prime 4019 := by norm_num

private theorem pr_4021 : Nat.Prime 4021 := by norm_num

private theorem pr_4027 : Nat.Prime 4027 := by norm_num

private theorem pr_4049 : Nat.Prime 4049 := by norm_num

private theorem pr_4051 : Nat.Prime 4051 := by norm_num

private theorem pr_4057 : Nat.Prime 4057 := by norm_num

private theorem pr_4073 : Nat.Prime 4073 := by norm_num

private theorem pr_4079 : Nat.Prime 4079 := by norm_num

private theorem pr_4091 : Nat.Prime 4091 := by norm_num

private theorem pr_4093 : Nat.Prime 4093 := by norm_num

private theorem pr_4099 : Nat.Prime 4099 := by norm_num

private theorem pr_4111 : Nat.Prime 4111 := by norm_num

private theorem pr_4127 : Nat.Prime 4127 := by norm_num

private theorem pr_4129 : Nat.Prime 4129 := by norm_num

private theorem pr_4133 : Nat.Prime 4133 := by norm_num

private theorem pr_4139 : Nat.Prime 4139 := by norm_num

private theorem pr_4153 : Nat.Prime 4153 := by norm_num

private theorem pr_4157 : Nat.Prime 4157 := by norm_num

private theorem pr_4159 : Nat.Prime 4159 := by norm_num

private theorem pr_4177 : Nat.Prime 4177 := by norm_num

private theorem pr_4201 : Nat.Prime 4201 := by norm_num

private theorem pr_4211 : Nat.Prime 4211 := by norm_num

private theorem pr_4217 : Nat.Prime 4217 := by norm_num

private theorem pr_4219 : Nat.Prime 4219 := by norm_num

private theorem pr_4229 : Nat.Prime 4229 := by norm_num

private theorem pr_4231 : Nat.Prime 4231 := by norm_num

private theorem pr_4241 : Nat.Prime 4241 := by norm_num

private theorem pr_4243 : Nat.Prime 4243 := by norm_num

private theorem pr_4253 : Nat.Prime 4253 := by norm_num

private theorem pr_4259 : Nat.Prime 4259 := by norm_num

private theorem pr_4261 : Nat.Prime 4261 := by norm_num

private theorem pr_4271 : Nat.Prime 4271 := by norm_num

private theorem pr_4273 : Nat.Prime 4273 := by norm_num

private theorem pr_4283 : Nat.Prime 4283 := by norm_num

private theorem pr_4289 : Nat.Prime 4289 := by norm_num

private theorem pr_4297 : Nat.Prime 4297 := by norm_num

private theorem pr_4327 : Nat.Prime 4327 := by norm_num

private theorem pr_4337 : Nat.Prime 4337 := by norm_num

private theorem pr_4339 : Nat.Prime 4339 := by norm_num

private theorem pr_4349 : Nat.Prime 4349 := by norm_num

private theorem pr_4357 : Nat.Prime 4357 := by norm_num

private theorem pr_4363 : Nat.Prime 4363 := by norm_num

private theorem pr_4373 : Nat.Prime 4373 := by norm_num

private theorem pr_4391 : Nat.Prime 4391 := by norm_num

private theorem pr_4397 : Nat.Prime 4397 := by norm_num

private theorem pr_4409 : Nat.Prime 4409 := by norm_num

private theorem pr_4421 : Nat.Prime 4421 := by norm_num

private theorem pr_4423 : Nat.Prime 4423 := by norm_num

private theorem pr_4441 : Nat.Prime 4441 := by norm_num

private theorem pr_4447 : Nat.Prime 4447 := by norm_num

private theorem pr_4451 : Nat.Prime 4451 := by norm_num

private theorem pr_4457 : Nat.Prime 4457 := by norm_num

private theorem pr_4463 : Nat.Prime 4463 := by norm_num

private theorem pr_4481 : Nat.Prime 4481 := by norm_num

private theorem pr_4483 : Nat.Prime 4483 := by norm_num

private theorem pr_4493 : Nat.Prime 4493 := by norm_num

private theorem pr_4507 : Nat.Prime 4507 := by norm_num

private theorem pr_4513 : Nat.Prime 4513 := by norm_num

private theorem pr_4517 : Nat.Prime 4517 := by norm_num

private theorem pr_4519 : Nat.Prime 4519 := by norm_num

private theorem pr_4523 : Nat.Prime 4523 := by norm_num

private theorem pr_4547 : Nat.Prime 4547 := by norm_num

private theorem pr_4549 : Nat.Prime 4549 := by norm_num

private theorem pr_4561 : Nat.Prime 4561 := by norm_num

private theorem pr_4567 : Nat.Prime 4567 := by norm_num

private theorem pr_4583 : Nat.Prime 4583 := by norm_num

private theorem pr_4591 : Nat.Prime 4591 := by norm_num

private theorem pr_4597 : Nat.Prime 4597 := by norm_num

private theorem pr_4603 : Nat.Prime 4603 := by norm_num

private theorem pr_4621 : Nat.Prime 4621 := by norm_num

private theorem pr_4637 : Nat.Prime 4637 := by norm_num

private theorem pr_4639 : Nat.Prime 4639 := by norm_num

private theorem pr_4643 : Nat.Prime 4643 := by norm_num

private theorem pr_4649 : Nat.Prime 4649 := by norm_num

private theorem pr_4651 : Nat.Prime 4651 := by norm_num

private theorem pr_4657 : Nat.Prime 4657 := by norm_num

private theorem pr_4663 : Nat.Prime 4663 := by norm_num

private theorem pr_4673 : Nat.Prime 4673 := by norm_num

private theorem pr_4679 : Nat.Prime 4679 := by norm_num

private theorem pr_4691 : Nat.Prime 4691 := by norm_num

private theorem pr_4703 : Nat.Prime 4703 := by norm_num

private theorem pr_4721 : Nat.Prime 4721 := by norm_num

private theorem pr_4723 : Nat.Prime 4723 := by norm_num

private theorem pr_4729 : Nat.Prime 4729 := by norm_num

private theorem pr_4733 : Nat.Prime 4733 := by norm_num

private theorem pr_4751 : Nat.Prime 4751 := by norm_num

private theorem pr_4759 : Nat.Prime 4759 := by norm_num

private theorem pr_4783 : Nat.Prime 4783 := by norm_num

private theorem pr_4787 : Nat.Prime 4787 := by norm_num

private theorem pr_4789 : Nat.Prime 4789 := by norm_num

private theorem pr_4793 : Nat.Prime 4793 := by norm_num

private theorem pr_4799 : Nat.Prime 4799 := by norm_num

private theorem pr_4801 : Nat.Prime 4801 := by norm_num

private theorem pr_4813 : Nat.Prime 4813 := by norm_num

private theorem pr_4817 : Nat.Prime 4817 := by norm_num

private theorem pr_4831 : Nat.Prime 4831 := by norm_num

private theorem pr_4861 : Nat.Prime 4861 := by norm_num

private theorem pr_4871 : Nat.Prime 4871 := by norm_num

private theorem pr_4877 : Nat.Prime 4877 := by norm_num

private theorem pr_4889 : Nat.Prime 4889 := by norm_num

private theorem pr_4903 : Nat.Prime 4903 := by norm_num

private theorem pr_4909 : Nat.Prime 4909 := by norm_num

private theorem pr_4919 : Nat.Prime 4919 := by norm_num

private theorem pr_4931 : Nat.Prime 4931 := by norm_num

private theorem pr_4933 : Nat.Prime 4933 := by norm_num

private theorem pr_4937 : Nat.Prime 4937 := by norm_num

private theorem pr_4943 : Nat.Prime 4943 := by norm_num

private theorem pr_4951 : Nat.Prime 4951 := by norm_num

private theorem pr_4957 : Nat.Prime 4957 := by norm_num

private theorem pr_4967 : Nat.Prime 4967 := by norm_num

private theorem pr_4969 : Nat.Prime 4969 := by norm_num

private theorem pr_4973 : Nat.Prime 4973 := by norm_num

private theorem pr_4987 : Nat.Prime 4987 := by norm_num

private theorem pr_4993 : Nat.Prime 4993 := by norm_num

private theorem pr_4999 : Nat.Prime 4999 := by norm_num

private theorem pr_5003 : Nat.Prime 5003 := by norm_num

private theorem pr_5009 : Nat.Prime 5009 := by norm_num

private theorem pr_5011 : Nat.Prime 5011 := by norm_num

private theorem pr_5021 : Nat.Prime 5021 := by norm_num

private theorem pr_5023 : Nat.Prime 5023 := by norm_num

private theorem pr_5039 : Nat.Prime 5039 := by norm_num

private theorem pr_5051 : Nat.Prime 5051 := by norm_num

private theorem pr_5059 : Nat.Prime 5059 := by norm_num

private theorem pr_5077 : Nat.Prime 5077 := by norm_num

private theorem pr_5081 : Nat.Prime 5081 := by norm_num

private theorem pr_5087 : Nat.Prime 5087 := by norm_num

private theorem pr_5099 : Nat.Prime 5099 := by norm_num

private theorem pr_5101 : Nat.Prime 5101 := by norm_num

private theorem pr_5107 : Nat.Prime 5107 := by norm_num

private theorem pr_5113 : Nat.Prime 5113 := by norm_num

private theorem pr_5119 : Nat.Prime 5119 := by norm_num

private theorem pr_5147 : Nat.Prime 5147 := by norm_num

private theorem pr_5153 : Nat.Prime 5153 := by norm_num

private theorem pr_5167 : Nat.Prime 5167 := by norm_num

private theorem pr_5171 : Nat.Prime 5171 := by norm_num

private theorem pr_5179 : Nat.Prime 5179 := by norm_num

private theorem pr_5189 : Nat.Prime 5189 := by norm_num

private theorem pr_5197 : Nat.Prime 5197 := by norm_num

private theorem pr_5209 : Nat.Prime 5209 := by norm_num

private theorem pr_5227 : Nat.Prime 5227 := by norm_num

private theorem pr_5231 : Nat.Prime 5231 := by norm_num

private theorem pr_5233 : Nat.Prime 5233 := by norm_num

private theorem pr_5237 : Nat.Prime 5237 := by norm_num

private theorem pr_5261 : Nat.Prime 5261 := by norm_num

private theorem pr_5273 : Nat.Prime 5273 := by norm_num

private theorem pr_5279 : Nat.Prime 5279 := by norm_num

private theorem pr_5281 : Nat.Prime 5281 := by norm_num

private theorem pr_5297 : Nat.Prime 5297 := by norm_num

private theorem pr_5303 : Nat.Prime 5303 := by norm_num

private theorem pr_5309 : Nat.Prime 5309 := by norm_num

private theorem pr_5323 : Nat.Prime 5323 := by norm_num

private theorem pr_5333 : Nat.Prime 5333 := by norm_num

private theorem pr_5347 : Nat.Prime 5347 := by norm_num

private theorem pr_5351 : Nat.Prime 5351 := by norm_num

private theorem pr_5381 : Nat.Prime 5381 := by norm_num

private theorem pr_5387 : Nat.Prime 5387 := by norm_num

private theorem pr_5393 : Nat.Prime 5393 := by norm_num

private theorem pr_5399 : Nat.Prime 5399 := by norm_num

private theorem pr_5407 : Nat.Prime 5407 := by norm_num

private theorem pr_5413 : Nat.Prime 5413 := by norm_num

private theorem pr_5417 : Nat.Prime 5417 := by norm_num

private theorem pr_5419 : Nat.Prime 5419 := by norm_num

private theorem pr_5431 : Nat.Prime 5431 := by norm_num

private theorem pr_5437 : Nat.Prime 5437 := by norm_num

private theorem pr_5441 : Nat.Prime 5441 := by norm_num

private theorem pr_5443 : Nat.Prime 5443 := by norm_num

private theorem pr_5449 : Nat.Prime 5449 := by norm_num

private theorem pr_5471 : Nat.Prime 5471 := by norm_num

private theorem pr_5477 : Nat.Prime 5477 := by norm_num

private theorem pr_5479 : Nat.Prime 5479 := by norm_num

private theorem pr_5483 : Nat.Prime 5483 := by norm_num

private theorem pr_5501 : Nat.Prime 5501 := by norm_num

private theorem pr_5503 : Nat.Prime 5503 := by norm_num

private theorem pr_5507 : Nat.Prime 5507 := by norm_num

private theorem pr_5519 : Nat.Prime 5519 := by norm_num

private theorem pr_5521 : Nat.Prime 5521 := by norm_num

private theorem pr_5527 : Nat.Prime 5527 := by norm_num

private theorem pr_5531 : Nat.Prime 5531 := by norm_num

private theorem pr_5557 : Nat.Prime 5557 := by norm_num

private theorem pr_5563 : Nat.Prime 5563 := by norm_num

private theorem pr_5569 : Nat.Prime 5569 := by norm_num

private theorem pr_5573 : Nat.Prime 5573 := by norm_num

private theorem pr_5581 : Nat.Prime 5581 := by norm_num

private theorem pr_5591 : Nat.Prime 5591 := by norm_num

private theorem pr_5623 : Nat.Prime 5623 := by norm_num

private theorem pr_5639 : Nat.Prime 5639 := by norm_num

private theorem pr_5641 : Nat.Prime 5641 := by norm_num

private theorem pr_5647 : Nat.Prime 5647 := by norm_num

private theorem pr_5651 : Nat.Prime 5651 := by norm_num

private theorem pr_5653 : Nat.Prime 5653 := by norm_num

private theorem pr_5657 : Nat.Prime 5657 := by norm_num

private theorem pr_5659 : Nat.Prime 5659 := by norm_num

private theorem pr_5669 : Nat.Prime 5669 := by norm_num

private theorem pr_5683 : Nat.Prime 5683 := by norm_num

private theorem pr_5689 : Nat.Prime 5689 := by norm_num

private theorem pr_5693 : Nat.Prime 5693 := by norm_num

private theorem pr_5701 : Nat.Prime 5701 := by norm_num

private theorem pr_5711 : Nat.Prime 5711 := by norm_num

private theorem pr_5717 : Nat.Prime 5717 := by norm_num

private theorem pr_5737 : Nat.Prime 5737 := by norm_num

private theorem pr_5741 : Nat.Prime 5741 := by norm_num

private theorem pr_5743 : Nat.Prime 5743 := by norm_num

private theorem pr_5749 : Nat.Prime 5749 := by norm_num

private theorem pr_5779 : Nat.Prime 5779 := by norm_num

private theorem pr_5783 : Nat.Prime 5783 := by norm_num

private theorem pr_5791 : Nat.Prime 5791 := by norm_num

private theorem pr_5801 : Nat.Prime 5801 := by norm_num

private theorem pr_5807 : Nat.Prime 5807 := by norm_num

private theorem pr_5813 : Nat.Prime 5813 := by norm_num

private theorem pr_5821 : Nat.Prime 5821 := by norm_num

private theorem pr_5827 : Nat.Prime 5827 := by norm_num

private theorem pr_5839 : Nat.Prime 5839 := by norm_num

private theorem pr_5843 : Nat.Prime 5843 := by norm_num

private theorem pr_5849 : Nat.Prime 5849 := by norm_num

private theorem pr_5851 : Nat.Prime 5851 := by norm_num

private theorem pr_5857 : Nat.Prime 5857 := by norm_num

private theorem pr_5861 : Nat.Prime 5861 := by norm_num

private theorem pr_5867 : Nat.Prime 5867 := by norm_num

private theorem pr_5869 : Nat.Prime 5869 := by norm_num

private theorem pr_5879 : Nat.Prime 5879 := by norm_num

private theorem pr_5881 : Nat.Prime 5881 := by norm_num

private theorem pr_5897 : Nat.Prime 5897 := by norm_num

private theorem pr_5903 : Nat.Prime 5903 := by norm_num

private theorem pr_5923 : Nat.Prime 5923 := by norm_num

private theorem pr_5927 : Nat.Prime 5927 := by norm_num

private theorem pr_5939 : Nat.Prime 5939 := by norm_num

private theorem pr_5953 : Nat.Prime 5953 := by norm_num

private theorem pr_5981 : Nat.Prime 5981 := by norm_num

private theorem rows_13 (n : ℕ) (hl : 13 ≤ n) (hh : n ≤ 44) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3
  · exact from_witness (by decide) good_11 pr_5
  · exact from_witness (by decide) good_11 pr_7
  · exact from_witness (by decide) good_13 pr_5
  · exact from_witness (by decide) good_11 pr_11
  · exact from_witness (by decide) good_11 pr_13
  · exact from_witness (by decide) good_13 pr_11
  · exact from_witness (by decide) good_11 pr_17
  · exact from_witness (by decide) good_11 pr_19
  · exact from_witness (by decide) good_13 pr_17
  · exact from_witness (by decide) good_11 pr_23
  · exact from_witness (by decide) good_17 pr_13
  · exact from_witness (by decide) good_13 pr_23
  · exact from_witness (by decide) good_11 pr_29
  · exact from_witness (by decide) good_11 pr_31
  · exact from_witness (by decide) good_13 pr_29
  · exact from_witness (by decide) good_13 pr_31
  · exact from_witness (by decide) good_11 pr_37
  · exact from_witness (by decide) good_7 pr_47
  · exact from_witness (by decide) good_11 pr_41
  · exact from_witness (by decide) good_11 pr_43
  · exact from_witness (by decide) good_13 pr_41
  · exact from_witness (by decide) good_11 pr_47
  · exact from_witness (by decide) good_17 pr_37
  · exact from_witness (by decide) good_13 pr_47
  · exact from_witness (by decide) good_11 pr_53
  · exact from_witness (by decide) good_17 pr_43
  · exact from_witness (by decide) good_13 pr_53
  · exact from_witness (by decide) good_11 pr_59
  · exact from_witness (by decide) good_11 pr_61
  · exact from_witness (by decide) good_13 pr_59
  · exact from_witness (by decide) good_13 pr_61

private theorem rows_45 (n : ℕ) (hl : 45 ≤ n) (hh : n ≤ 76) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_67
  · exact from_witness (by decide) good_37 pr_17
  · exact from_witness (by decide) good_11 pr_71
  · exact from_witness (by decide) good_11 pr_73
  · exact from_witness (by decide) good_13 pr_71
  · exact from_witness (by decide) good_13 pr_73
  · exact from_witness (by decide) good_11 pr_79
  · exact from_witness (by decide) good_7 pr_89
  · exact from_witness (by decide) good_11 pr_83
  · exact from_witness (by decide) good_17 pr_73
  · exact from_witness (by decide) good_13 pr_83
  · exact from_witness (by decide) good_11 pr_89
  · exact from_witness (by decide) good_17 pr_79
  · exact from_witness (by decide) good_13 pr_89
  · exact from_witness (by decide) good_7 pr_103
  · exact from_witness (by decide) good_11 pr_97
  · exact from_witness (by decide) good_7 pr_107
  · exact from_witness (by decide) good_11 pr_101
  · exact from_witness (by decide) good_11 pr_103
  · exact from_witness (by decide) good_13 pr_101
  · exact from_witness (by decide) good_11 pr_107
  · exact from_witness (by decide) good_11 pr_109
  · exact from_witness (by decide) good_13 pr_107
  · exact from_witness (by decide) good_11 pr_113
  · exact from_witness (by decide) good_17 pr_103
  · exact from_witness (by decide) good_13 pr_113
  · exact from_witness (by decide) good_7 pr_127
  · exact from_witness (by decide) good_17 pr_109
  · exact from_witness (by decide) good_7 pr_131
  · exact from_witness (by decide) good_17 pr_113
  · exact from_witness (by decide) good_11 pr_127
  · exact from_witness (by decide) good_7 pr_137

private theorem rows_77 (n : ℕ) (hl : 77 ≤ n) (hh : n ≤ 108) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_131
  · exact from_witness (by decide) good_41 pr_73
  · exact from_witness (by decide) good_13 pr_131
  · exact from_witness (by decide) good_11 pr_137
  · exact from_witness (by decide) good_11 pr_139
  · exact from_witness (by decide) good_13 pr_137
  · exact from_witness (by decide) good_13 pr_139
  · exact from_witness (by decide) good_53 pr_61
  · exact from_witness (by decide) good_61 pr_47
  · exact from_witness (by decide) good_11 pr_149
  · exact from_witness (by decide) good_11 pr_151
  · exact from_witness (by decide) good_13 pr_149
  · exact from_witness (by decide) good_13 pr_151
  · exact from_witness (by decide) good_11 pr_157
  · exact from_witness (by decide) good_7 pr_167
  · exact from_witness (by decide) good_13 pr_157
  · exact from_witness (by decide) good_11 pr_163
  · exact from_witness (by decide) good_7 pr_173
  · exact from_witness (by decide) good_11 pr_167
  · exact from_witness (by decide) good_17 pr_157
  · exact from_witness (by decide) good_13 pr_167
  · exact from_witness (by decide) good_11 pr_173
  · exact from_witness (by decide) good_17 pr_163
  · exact from_witness (by decide) good_13 pr_173
  · exact from_witness (by decide) good_11 pr_179
  · exact from_witness (by decide) good_11 pr_181
  · exact from_witness (by decide) good_13 pr_179
  · exact from_witness (by decide) good_13 pr_181
  · exact from_witness (by decide) good_41 pr_127
  · exact from_witness (by decide) good_7 pr_197
  · exact from_witness (by decide) good_11 pr_191
  · exact from_witness (by decide) good_11 pr_193

private theorem rows_109 (n : ℕ) (hl : 109 ≤ n) (hh : n ≤ 140) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_191
  · exact from_witness (by decide) good_11 pr_197
  · exact from_witness (by decide) good_11 pr_199
  · exact from_witness (by decide) good_13 pr_197
  · exact from_witness (by decide) good_13 pr_199
  · exact from_witness (by decide) good_17 pr_193
  · exact from_witness (by decide) good_61 pr_107
  · exact from_witness (by decide) good_17 pr_197
  · exact from_witness (by decide) good_11 pr_211
  · exact from_witness (by decide) good_61 pr_113
  · exact from_witness (by decide) good_13 pr_211
  · exact from_witness (by decide) good_41 pr_157
  · exact from_witness (by decide) good_7 pr_227
  · exact from_witness (by decide) good_7 pr_229
  · exact from_witness (by decide) good_11 pr_223
  · exact from_witness (by decide) good_7 pr_233
  · exact from_witness (by decide) good_11 pr_227
  · exact from_witness (by decide) good_11 pr_229
  · exact from_witness (by decide) good_13 pr_227
  · exact from_witness (by decide) good_11 pr_233
  · exact from_witness (by decide) good_17 pr_223
  · exact from_witness (by decide) good_13 pr_233
  · exact from_witness (by decide) good_11 pr_239
  · exact from_witness (by decide) good_11 pr_241
  · exact from_witness (by decide) good_13 pr_239
  · exact from_witness (by decide) good_13 pr_241
  · exact from_witness (by decide) good_53 pr_163
  · exact from_witness (by decide) good_7 pr_257
  · exact from_witness (by decide) good_11 pr_251
  · exact from_witness (by decide) good_17 pr_241
  · exact from_witness (by decide) good_13 pr_251
  · exact from_witness (by decide) good_11 pr_257

private theorem rows_141 (n : ℕ) (hl : 141 ≤ n) (hh : n ≤ 172) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_41 pr_199
  · exact from_witness (by decide) good_13 pr_257
  · exact from_witness (by decide) good_11 pr_263
  · exact from_witness (by decide) good_53 pr_181
  · exact from_witness (by decide) good_13 pr_263
  · exact from_witness (by decide) good_11 pr_269
  · exact from_witness (by decide) good_11 pr_271
  · exact from_witness (by decide) good_13 pr_269
  · exact from_witness (by decide) good_13 pr_271
  · exact from_witness (by decide) good_11 pr_277
  · exact from_witness (by decide) good_61 pr_179
  · exact from_witness (by decide) good_11 pr_281
  · exact from_witness (by decide) good_11 pr_283
  · exact from_witness (by decide) good_13 pr_281
  · exact from_witness (by decide) good_13 pr_283
  · exact from_witness (by decide) good_17 pr_277
  · exact from_witness (by decide) good_61 pr_191
  · exact from_witness (by decide) good_11 pr_293
  · exact from_witness (by decide) good_17 pr_283
  · exact from_witness (by decide) good_13 pr_293
  · exact from_witness (by decide) good_7 pr_307
  · exact from_witness (by decide) good_41 pr_241
  · exact from_witness (by decide) good_7 pr_311
  · exact from_witness (by decide) good_7 pr_313
  · exact from_witness (by decide) good_11 pr_307
  · exact from_witness (by decide) good_7 pr_317
  · exact from_witness (by decide) good_11 pr_311
  · exact from_witness (by decide) good_11 pr_313
  · exact from_witness (by decide) good_13 pr_311
  · exact from_witness (by decide) good_11 pr_317
  · exact from_witness (by decide) good_17 pr_307
  · exact from_witness (by decide) good_13 pr_317

private theorem rows_173 (n : ℕ) (hl : 173 ≤ n) (hh : n ≤ 204) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_331
  · exact from_witness (by decide) good_17 pr_313
  · exact from_witness (by decide) good_61 pr_227
  · exact from_witness (by decide) good_7 pr_337
  · exact from_witness (by decide) good_11 pr_331
  · exact from_witness (by decide) good_61 pr_233
  · exact from_witness (by decide) good_13 pr_331
  · exact from_witness (by decide) good_11 pr_337
  · exact from_witness (by decide) good_7 pr_347
  · exact from_witness (by decide) good_13 pr_337
  · exact from_witness (by decide) good_17 pr_331
  · exact from_witness (by decide) good_7 pr_353
  · exact from_witness (by decide) good_11 pr_347
  · exact from_witness (by decide) good_11 pr_349
  · exact from_witness (by decide) good_13 pr_347
  · exact from_witness (by decide) good_11 pr_353
  · exact from_witness (by decide) good_53 pr_271
  · exact from_witness (by decide) good_13 pr_353
  · exact from_witness (by decide) good_11 pr_359
  · exact from_witness (by decide) good_17 pr_349
  · exact from_witness (by decide) good_13 pr_359
  · exact from_witness (by decide) good_7 pr_373
  · exact from_witness (by decide) good_11 pr_367
  · exact from_witness (by decide) good_61 pr_269
  · exact from_witness (by decide) good_13 pr_367
  · exact from_witness (by decide) good_11 pr_373
  · exact from_witness (by decide) good_7 pr_383
  · exact from_witness (by decide) good_13 pr_373
  · exact from_witness (by decide) good_11 pr_379
  · exact from_witness (by decide) good_7 pr_389
  · exact from_witness (by decide) good_11 pr_383
  · exact from_witness (by decide) good_17 pr_373

private theorem rows_205 (n : ℕ) (hl : 205 ≤ n) (hh : n ≤ 236) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_383
  · exact from_witness (by decide) good_11 pr_389
  · exact from_witness (by decide) good_17 pr_379
  · exact from_witness (by decide) good_13 pr_389
  · exact from_witness (by decide) good_17 pr_383
  · exact from_witness (by decide) good_11 pr_397
  · exact from_witness (by decide) good_97 pr_227
  · exact from_witness (by decide) good_11 pr_401
  · exact from_witness (by decide) good_197 pr_31
  · exact from_witness (by decide) good_13 pr_401
  · exact from_witness (by decide) good_61 pr_307
  · exact from_witness (by decide) good_11 pr_409
  · exact from_witness (by decide) good_7 pr_419
  · exact from_witness (by decide) good_13 pr_409
  · exact from_witness (by decide) good_197 pr_43
  · exact from_witness (by decide) good_61 pr_317
  · exact from_witness (by decide) good_11 pr_419
  · exact from_witness (by decide) good_11 pr_421
  · exact from_witness (by decide) good_13 pr_419
  · exact from_witness (by decide) good_13 pr_421
  · exact from_witness (by decide) good_41 pr_367
  · exact from_witness (by decide) good_97 pr_257
  · exact from_witness (by decide) good_11 pr_431
  · exact from_witness (by decide) good_11 pr_433
  · exact from_witness (by decide) good_13 pr_431
  · exact from_witness (by decide) good_13 pr_433
  · exact from_witness (by decide) good_11 pr_439
  · exact from_witness (by decide) good_7 pr_449
  · exact from_witness (by decide) good_11 pr_443
  · exact from_witness (by decide) good_17 pr_433
  · exact from_witness (by decide) good_13 pr_443
  · exact from_witness (by decide) good_11 pr_449

private theorem rows_237 (n : ℕ) (hl : 237 ≤ n) (hh : n ≤ 268) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_439
  · exact from_witness (by decide) good_13 pr_449
  · exact from_witness (by decide) good_7 pr_463
  · exact from_witness (by decide) good_11 pr_457
  · exact from_witness (by decide) good_7 pr_467
  · exact from_witness (by decide) good_11 pr_461
  · exact from_witness (by decide) good_11 pr_463
  · exact from_witness (by decide) good_13 pr_461
  · exact from_witness (by decide) good_11 pr_467
  · exact from_witness (by decide) good_17 pr_457
  · exact from_witness (by decide) good_13 pr_467
  · exact from_witness (by decide) good_17 pr_461
  · exact from_witness (by decide) good_17 pr_463
  · exact from_witness (by decide) good_151 pr_197
  · exact from_witness (by decide) good_11 pr_479
  · exact from_witness (by decide) good_233 pr_37
  · exact from_witness (by decide) good_13 pr_479
  · exact from_witness (by decide) good_233 pr_41
  · exact from_witness (by decide) good_11 pr_487
  · exact from_witness (by decide) good_61 pr_389
  · exact from_witness (by decide) good_11 pr_491
  · exact from_witness (by decide) good_41 pr_433
  · exact from_witness (by decide) good_13 pr_491
  · exact from_witness (by decide) good_61 pr_397
  · exact from_witness (by decide) good_11 pr_499
  · exact from_witness (by decide) good_7 pr_509
  · exact from_witness (by decide) good_11 pr_503
  · exact from_witness (by decide) good_233 pr_61
  · exact from_witness (by decide) good_13 pr_503
  · exact from_witness (by decide) good_11 pr_509
  · exact from_witness (by decide) good_17 pr_499
  · exact from_witness (by decide) good_13 pr_509

private theorem rows_269 (n : ℕ) (hl : 269 ≤ n) (hh : n ≤ 300) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_523
  · exact from_witness (by decide) good_233 pr_73
  · exact from_witness (by decide) good_61 pr_419
  · exact from_witness (by decide) good_11 pr_521
  · exact from_witness (by decide) good_11 pr_523
  · exact from_witness (by decide) good_13 pr_521
  · exact from_witness (by decide) good_13 pr_523
  · exact from_witness (by decide) good_197 pr_157
  · exact from_witness (by decide) good_61 pr_431
  · exact from_witness (by decide) good_7 pr_541
  · exact from_witness (by decide) good_17 pr_523
  · exact from_witness (by decide) good_151 pr_257
  · exact from_witness (by decide) good_7 pr_547
  · exact from_witness (by decide) good_11 pr_541
  · exact from_witness (by decide) good_61 pr_443
  · exact from_witness (by decide) good_13 pr_541
  · exact from_witness (by decide) good_11 pr_547
  · exact from_witness (by decide) good_7 pr_557
  · exact from_witness (by decide) good_13 pr_547
  · exact from_witness (by decide) good_17 pr_541
  · exact from_witness (by decide) good_7 pr_563
  · exact from_witness (by decide) good_11 pr_557
  · exact from_witness (by decide) good_17 pr_547
  · exact from_witness (by decide) good_13 pr_557
  · exact from_witness (by decide) good_11 pr_563
  · exact from_witness (by decide) good_197 pr_193
  · exact from_witness (by decide) good_13 pr_563
  · exact from_witness (by decide) good_11 pr_569
  · exact from_witness (by decide) good_11 pr_571
  · exact from_witness (by decide) good_13 pr_569
  · exact from_witness (by decide) good_13 pr_571
  · exact from_witness (by decide) good_11 pr_577

private theorem rows_301 (n : ℕ) (hl : 301 ≤ n) (hh : n ≤ 332) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_587
  · exact from_witness (by decide) good_13 pr_577
  · exact from_witness (by decide) good_17 pr_571
  · exact from_witness (by decide) good_7 pr_593
  · exact from_witness (by decide) good_11 pr_587
  · exact from_witness (by decide) good_17 pr_577
  · exact from_witness (by decide) good_13 pr_587
  · exact from_witness (by decide) good_11 pr_593
  · exact from_witness (by decide) good_233 pr_151
  · exact from_witness (by decide) good_13 pr_593
  · exact from_witness (by decide) good_11 pr_599
  · exact from_witness (by decide) good_11 pr_601
  · exact from_witness (by decide) good_13 pr_599
  · exact from_witness (by decide) good_13 pr_601
  · exact from_witness (by decide) good_11 pr_607
  · exact from_witness (by decide) good_7 pr_617
  · exact from_witness (by decide) good_13 pr_607
  · exact from_witness (by decide) good_11 pr_613
  · exact from_witness (by decide) good_97 pr_443
  · exact from_witness (by decide) good_11 pr_617
  · exact from_witness (by decide) good_11 pr_619
  · exact from_witness (by decide) good_13 pr_617
  · exact from_witness (by decide) good_13 pr_619
  · exact from_witness (by decide) good_17 pr_613
  · exact from_witness (by decide) good_151 pr_347
  · exact from_witness (by decide) good_17 pr_617
  · exact from_witness (by decide) good_11 pr_631
  · exact from_witness (by decide) good_7 pr_641
  · exact from_witness (by decide) good_13 pr_631
  · exact from_witness (by decide) good_233 pr_193
  · exact from_witness (by decide) good_7 pr_647
  · exact from_witness (by decide) good_11 pr_641

private theorem rows_333 (n : ℕ) (hl : 333 ≤ n) (hh : n ≤ 364) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_643
  · exact from_witness (by decide) good_13 pr_641
  · exact from_witness (by decide) good_11 pr_647
  · exact from_witness (by decide) good_197 pr_277
  · exact from_witness (by decide) good_13 pr_647
  · exact from_witness (by decide) good_11 pr_653
  · exact from_witness (by decide) good_17 pr_643
  · exact from_witness (by decide) good_13 pr_653
  · exact from_witness (by decide) good_11 pr_659
  · exact from_witness (by decide) good_11 pr_661
  · exact from_witness (by decide) good_13 pr_659
  · exact from_witness (by decide) good_13 pr_661
  · exact from_witness (by decide) good_233 pr_223
  · exact from_witness (by decide) good_7 pr_677
  · exact from_witness (by decide) good_17 pr_659
  · exact from_witness (by decide) good_11 pr_673
  · exact from_witness (by decide) good_7 pr_683
  · exact from_witness (by decide) good_11 pr_677
  · exact from_witness (by decide) good_41 pr_619
  · exact from_witness (by decide) good_13 pr_677
  · exact from_witness (by decide) good_11 pr_683
  · exact from_witness (by decide) good_17 pr_673
  · exact from_witness (by decide) good_13 pr_683
  · exact from_witness (by decide) good_17 pr_677
  · exact from_witness (by decide) good_11 pr_691
  · exact from_witness (by decide) good_7 pr_701
  · exact from_witness (by decide) good_13 pr_691
  · exact from_witness (by decide) good_53 pr_613
  · exact from_witness (by decide) good_61 pr_599
  · exact from_witness (by decide) good_11 pr_701
  · exact from_witness (by decide) good_17 pr_691
  · exact from_witness (by decide) good_13 pr_701

private theorem rows_365 (n : ℕ) (hl : 365 ≤ n) (hh : n ≤ 396) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_607
  · exact from_witness (by decide) good_11 pr_709
  · exact from_witness (by decide) good_7 pr_719
  · exact from_witness (by decide) good_13 pr_709
  · exact from_witness (by decide) good_233 pr_271
  · exact from_witness (by decide) good_61 pr_617
  · exact from_witness (by decide) good_11 pr_719
  · exact from_witness (by decide) good_17 pr_709
  · exact from_witness (by decide) good_13 pr_719
  · exact from_witness (by decide) good_7 pr_733
  · exact from_witness (by decide) good_11 pr_727
  · exact from_witness (by decide) good_97 pr_557
  · exact from_witness (by decide) good_13 pr_727
  · exact from_witness (by decide) good_11 pr_733
  · exact from_witness (by decide) good_7 pr_743
  · exact from_witness (by decide) good_13 pr_733
  · exact from_witness (by decide) good_11 pr_739
  · exact from_witness (by decide) good_61 pr_641
  · exact from_witness (by decide) good_11 pr_743
  · exact from_witness (by decide) good_17 pr_733
  · exact from_witness (by decide) good_13 pr_743
  · exact from_witness (by decide) good_7 pr_757
  · exact from_witness (by decide) good_11 pr_751
  · exact from_witness (by decide) good_7 pr_761
  · exact from_witness (by decide) good_13 pr_751
  · exact from_witness (by decide) good_11 pr_757
  · exact from_witness (by decide) good_61 pr_659
  · exact from_witness (by decide) good_11 pr_761
  · exact from_witness (by decide) good_17 pr_751
  · exact from_witness (by decide) good_13 pr_761
  · exact from_witness (by decide) good_53 pr_683
  · exact from_witness (by decide) good_11 pr_769

private theorem rows_397 (n : ℕ) (hl : 397 ≤ n) (hh : n ≤ 428) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_97 pr_599
  · exact from_witness (by decide) good_11 pr_773
  · exact from_witness (by decide) good_233 pr_331
  · exact from_witness (by decide) good_13 pr_773
  · exact from_witness (by decide) good_7 pr_787
  · exact from_witness (by decide) good_17 pr_769
  · exact from_witness (by decide) good_61 pr_683
  · exact from_witness (by decide) good_17 pr_773
  · exact from_witness (by decide) good_11 pr_787
  · exact from_witness (by decide) good_7 pr_797
  · exact from_witness (by decide) good_13 pr_787
  · exact from_witness (by decide) good_233 pr_349
  · exact from_witness (by decide) good_37 pr_743
  · exact from_witness (by decide) good_11 pr_797
  · exact from_witness (by decide) good_17 pr_787
  · exact from_witness (by decide) good_13 pr_797
  · exact from_witness (by decide) good_7 pr_811
  · exact from_witness (by decide) good_197 pr_433
  · exact from_witness (by decide) good_181 pr_467
  · exact from_witness (by decide) good_11 pr_809
  · exact from_witness (by decide) good_11 pr_811
  · exact from_witness (by decide) good_13 pr_809
  · exact from_witness (by decide) good_13 pr_811
  · exact from_witness (by decide) good_233 pr_373
  · exact from_witness (by decide) good_7 pr_827
  · exact from_witness (by decide) good_11 pr_821
  · exact from_witness (by decide) good_11 pr_823
  · exact from_witness (by decide) good_13 pr_821
  · exact from_witness (by decide) good_11 pr_827
  · exact from_witness (by decide) good_11 pr_829
  · exact from_witness (by decide) good_13 pr_827
  · exact from_witness (by decide) good_13 pr_829

private theorem rows_429 (n : ℕ) (hl : 429 ≤ n) (hh : n ≤ 460) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_823
  · exact from_witness (by decide) good_151 pr_557
  · exact from_witness (by decide) good_11 pr_839
  · exact from_witness (by decide) good_17 pr_829
  · exact from_witness (by decide) good_13 pr_839
  · exact from_witness (by decide) good_7 pr_853
  · exact from_witness (by decide) good_41 pr_787
  · exact from_witness (by decide) good_7 pr_857
  · exact from_witness (by decide) good_7 pr_859
  · exact from_witness (by decide) good_11 pr_853
  · exact from_witness (by decide) good_7 pr_863
  · exact from_witness (by decide) good_11 pr_857
  · exact from_witness (by decide) good_11 pr_859
  · exact from_witness (by decide) good_13 pr_857
  · exact from_witness (by decide) good_11 pr_863
  · exact from_witness (by decide) good_17 pr_853
  · exact from_witness (by decide) good_13 pr_863
  · exact from_witness (by decide) good_7 pr_877
  · exact from_witness (by decide) good_17 pr_859
  · exact from_witness (by decide) good_7 pr_881
  · exact from_witness (by decide) good_7 pr_883
  · exact from_witness (by decide) good_11 pr_877
  · exact from_witness (by decide) good_7 pr_887
  · exact from_witness (by decide) good_11 pr_881
  · exact from_witness (by decide) good_11 pr_883
  · exact from_witness (by decide) good_13 pr_881
  · exact from_witness (by decide) good_11 pr_887
  · exact from_witness (by decide) good_17 pr_877
  · exact from_witness (by decide) good_13 pr_887
  · exact from_witness (by decide) good_17 pr_881
  · exact from_witness (by decide) good_17 pr_883
  · exact from_witness (by decide) good_61 pr_797

private theorem rows_461 (n : ℕ) (hl : 461 ≤ n) (hh : n ≤ 492) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_907
  · exact from_witness (by decide) good_233 pr_457
  · exact from_witness (by decide) good_7 pr_911
  · exact from_witness (by decide) good_233 pr_461
  · exact from_witness (by decide) good_11 pr_907
  · exact from_witness (by decide) good_61 pr_809
  · exact from_witness (by decide) good_11 pr_911
  · exact from_witness (by decide) good_41 pr_853
  · exact from_witness (by decide) good_13 pr_911
  · exact from_witness (by decide) good_41 pr_857
  · exact from_witness (by decide) good_11 pr_919
  · exact from_witness (by decide) good_7 pr_929
  · exact from_witness (by decide) good_13 pr_919
  · exact from_witness (by decide) good_269 pr_409
  · exact from_witness (by decide) good_61 pr_827
  · exact from_witness (by decide) good_11 pr_929
  · exact from_witness (by decide) good_17 pr_919
  · exact from_witness (by decide) good_13 pr_929
  · exact from_witness (by decide) good_233 pr_491
  · exact from_witness (by decide) good_11 pr_937
  · exact from_witness (by decide) good_7 pr_947
  · exact from_witness (by decide) good_11 pr_941
  · exact from_witness (by decide) good_233 pr_499
  · exact from_witness (by decide) good_13 pr_941
  · exact from_witness (by decide) good_11 pr_947
  · exact from_witness (by decide) good_17 pr_937
  · exact from_witness (by decide) good_13 pr_947
  · exact from_witness (by decide) good_11 pr_953
  · exact from_witness (by decide) good_227 pr_523
  · exact from_witness (by decide) good_13 pr_953
  · exact from_witness (by decide) good_7 pr_967
  · exact from_witness (by decide) good_53 pr_877

private theorem rows_493 (n : ℕ) (hl : 493 ≤ n) (hh : n ≤ 524) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_971
  · exact from_witness (by decide) good_17 pr_953
  · exact from_witness (by decide) good_11 pr_967
  · exact from_witness (by decide) good_7 pr_977
  · exact from_witness (by decide) good_11 pr_971
  · exact from_witness (by decide) good_197 pr_601
  · exact from_witness (by decide) good_13 pr_971
  · exact from_witness (by decide) good_11 pr_977
  · exact from_witness (by decide) good_17 pr_967
  · exact from_witness (by decide) good_13 pr_977
  · exact from_witness (by decide) good_11 pr_983
  · exact from_witness (by decide) good_233 pr_541
  · exact from_witness (by decide) good_13 pr_983
  · exact from_witness (by decide) good_7 pr_997
  · exact from_witness (by decide) good_11 pr_991
  · exact from_witness (by decide) good_97 pr_821
  · exact from_witness (by decide) good_13 pr_991
  · exact from_witness (by decide) good_11 pr_997
  · exact from_witness (by decide) good_97 pr_827
  · exact from_witness (by decide) good_13 pr_997
  · exact from_witness (by decide) good_17 pr_991
  · exact from_witness (by decide) good_7 pr_1013
  · exact from_witness (by decide) good_61 pr_907
  · exact from_witness (by decide) good_11 pr_1009
  · exact from_witness (by decide) good_7 pr_1019
  · exact from_witness (by decide) good_11 pr_1013
  · exact from_witness (by decide) good_233 pr_571
  · exact from_witness (by decide) good_13 pr_1013
  · exact from_witness (by decide) good_11 pr_1019
  · exact from_witness (by decide) good_11 pr_1021
  · exact from_witness (by decide) good_13 pr_1019
  · exact from_witness (by decide) good_13 pr_1021

private theorem rows_525 (n : ℕ) (hl : 525 ≤ n) (hh : n ≤ 556) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_41 pr_967
  · exact from_witness (by decide) good_61 pr_929
  · exact from_witness (by decide) good_11 pr_1031
  · exact from_witness (by decide) good_11 pr_1033
  · exact from_witness (by decide) good_13 pr_1031
  · exact from_witness (by decide) good_13 pr_1033
  · exact from_witness (by decide) good_11 pr_1039
  · exact from_witness (by decide) good_7 pr_1049
  · exact from_witness (by decide) good_13 pr_1039
  · exact from_witness (by decide) good_17 pr_1033
  · exact from_witness (by decide) good_61 pr_947
  · exact from_witness (by decide) good_11 pr_1049
  · exact from_witness (by decide) good_11 pr_1051
  · exact from_witness (by decide) good_13 pr_1049
  · exact from_witness (by decide) good_13 pr_1051
  · exact from_witness (by decide) good_233 pr_613
  · exact from_witness (by decide) good_97 pr_887
  · exact from_witness (by decide) good_11 pr_1061
  · exact from_witness (by decide) good_11 pr_1063
  · exact from_witness (by decide) good_13 pr_1061
  · exact from_witness (by decide) good_13 pr_1063
  · exact from_witness (by decide) good_11 pr_1069
  · exact from_witness (by decide) good_61 pr_971
  · exact from_witness (by decide) good_13 pr_1069
  · exact from_witness (by decide) good_17 pr_1063
  · exact from_witness (by decide) good_61 pr_977
  · exact from_witness (by decide) good_7 pr_1087
  · exact from_witness (by decide) good_17 pr_1069
  · exact from_witness (by decide) good_7 pr_1091
  · exact from_witness (by decide) good_7 pr_1093
  · exact from_witness (by decide) good_11 pr_1087
  · exact from_witness (by decide) good_7 pr_1097

private theorem rows_557 (n : ℕ) (hl : 557 ≤ n) (hh : n ≤ 588) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_1091
  · exact from_witness (by decide) good_11 pr_1093
  · exact from_witness (by decide) good_13 pr_1091
  · exact from_witness (by decide) good_11 pr_1097
  · exact from_witness (by decide) good_17 pr_1087
  · exact from_witness (by decide) good_13 pr_1097
  · exact from_witness (by decide) good_11 pr_1103
  · exact from_witness (by decide) good_17 pr_1093
  · exact from_witness (by decide) good_13 pr_1103
  · exact from_witness (by decide) good_11 pr_1109
  · exact from_witness (by decide) good_41 pr_1051
  · exact from_witness (by decide) good_13 pr_1109
  · exact from_witness (by decide) good_7 pr_1123
  · exact from_witness (by decide) good_11 pr_1117
  · exact from_witness (by decide) good_61 pr_1019
  · exact from_witness (by decide) good_13 pr_1117
  · exact from_witness (by decide) good_11 pr_1123
  · exact from_witness (by decide) good_97 pr_953
  · exact from_witness (by decide) good_13 pr_1123
  · exact from_witness (by decide) good_11 pr_1129
  · exact from_witness (by decide) good_61 pr_1031
  · exact from_witness (by decide) good_13 pr_1129
  · exact from_witness (by decide) good_17 pr_1123
  · exact from_witness (by decide) good_151 pr_857
  · exact from_witness (by decide) good_61 pr_1039
  · exact from_witness (by decide) good_17 pr_1129
  · exact from_witness (by decide) good_7 pr_1151
  · exact from_witness (by decide) good_7 pr_1153
  · exact from_witness (by decide) good_41 pr_1087
  · exact from_witness (by decide) good_61 pr_1049
  · exact from_witness (by decide) good_11 pr_1151
  · exact from_witness (by decide) good_11 pr_1153

private theorem rows_589 (n : ℕ) (hl : 589 ≤ n) (hh : n ≤ 620) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_1151
  · exact from_witness (by decide) good_13 pr_1153
  · exact from_witness (by decide) good_197 pr_787
  · exact from_witness (by decide) good_61 pr_1061
  · exact from_witness (by decide) good_11 pr_1163
  · exact from_witness (by decide) good_17 pr_1153
  · exact from_witness (by decide) good_13 pr_1163
  · exact from_witness (by decide) good_61 pr_1069
  · exact from_witness (by decide) good_11 pr_1171
  · exact from_witness (by decide) good_7 pr_1181
  · exact from_witness (by decide) good_13 pr_1171
  · exact from_witness (by decide) good_233 pr_733
  · exact from_witness (by decide) good_7 pr_1187
  · exact from_witness (by decide) good_11 pr_1181
  · exact from_witness (by decide) good_17 pr_1171
  · exact from_witness (by decide) good_13 pr_1181
  · exact from_witness (by decide) good_11 pr_1187
  · exact from_witness (by decide) good_41 pr_1129
  · exact from_witness (by decide) good_13 pr_1187
  · exact from_witness (by decide) good_11 pr_1193
  · exact from_witness (by decide) good_233 pr_751
  · exact from_witness (by decide) good_13 pr_1193
  · exact from_witness (by decide) good_17 pr_1187
  · exact from_witness (by decide) good_11 pr_1201
  · exact from_witness (by decide) good_61 pr_1103
  · exact from_witness (by decide) good_13 pr_1201
  · exact from_witness (by decide) good_53 pr_1123
  · exact from_witness (by decide) good_7 pr_1217
  · exact from_witness (by decide) good_41 pr_1151
  · exact from_witness (by decide) good_11 pr_1213
  · exact from_witness (by decide) good_7 pr_1223
  · exact from_witness (by decide) good_11 pr_1217

private theorem rows_621 (n : ℕ) (hl : 621 ≤ n) (hh : n ≤ 652) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_619 pr_3
  · exact from_witness (by decide) good_13 pr_1217
  · exact from_witness (by decide) good_11 pr_1223
  · exact from_witness (by decide) good_17 pr_1213
  · exact from_witness (by decide) good_13 pr_1223
  · exact from_witness (by decide) good_11 pr_1229
  · exact from_witness (by decide) good_11 pr_1231
  · exact from_witness (by decide) good_13 pr_1229
  · exact from_witness (by decide) good_13 pr_1231
  · exact from_witness (by decide) good_11 pr_1237
  · exact from_witness (by decide) good_619 pr_23
  · exact from_witness (by decide) good_13 pr_1237
  · exact from_witness (by decide) good_17 pr_1231
  · exact from_witness (by decide) good_619 pr_29
  · exact from_witness (by decide) good_41 pr_1187
  · exact from_witness (by decide) good_11 pr_1249
  · exact from_witness (by decide) good_7 pr_1259
  · exact from_witness (by decide) good_13 pr_1249
  · exact from_witness (by decide) good_233 pr_811
  · exact from_witness (by decide) good_619 pr_41
  · exact from_witness (by decide) good_11 pr_1259
  · exact from_witness (by decide) good_17 pr_1249
  · exact from_witness (by decide) good_13 pr_1259
  · exact from_witness (by decide) good_233 pr_821
  · exact from_witness (by decide) good_233 pr_823
  · exact from_witness (by decide) good_7 pr_1277
  · exact from_witness (by decide) good_7 pr_1279
  · exact from_witness (by decide) good_233 pr_829
  · exact from_witness (by decide) good_7 pr_1283
  · exact from_witness (by decide) good_11 pr_1277
  · exact from_witness (by decide) good_11 pr_1279
  · exact from_witness (by decide) good_13 pr_1277

private theorem rows_653 (n : ℕ) (hl : 653 ≤ n) (hh : n ≤ 684) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_1283
  · exact from_witness (by decide) good_53 pr_1201
  · exact from_witness (by decide) good_13 pr_1283
  · exact from_witness (by decide) good_11 pr_1289
  · exact from_witness (by decide) good_11 pr_1291
  · exact from_witness (by decide) good_13 pr_1289
  · exact from_witness (by decide) good_13 pr_1291
  · exact from_witness (by decide) good_11 pr_1297
  · exact from_witness (by decide) good_7 pr_1307
  · exact from_witness (by decide) good_11 pr_1301
  · exact from_witness (by decide) good_11 pr_1303
  · exact from_witness (by decide) good_13 pr_1301
  · exact from_witness (by decide) good_11 pr_1307
  · exact from_witness (by decide) good_17 pr_1297
  · exact from_witness (by decide) good_13 pr_1307
  · exact from_witness (by decide) good_7 pr_1321
  · exact from_witness (by decide) good_17 pr_1303
  · exact from_witness (by decide) good_61 pr_1217
  · exact from_witness (by decide) good_11 pr_1319
  · exact from_witness (by decide) good_11 pr_1321
  · exact from_witness (by decide) good_13 pr_1319
  · exact from_witness (by decide) good_13 pr_1321
  · exact from_witness (by decide) good_11 pr_1327
  · exact from_witness (by decide) good_61 pr_1229
  · exact from_witness (by decide) good_13 pr_1327
  · exact from_witness (by decide) good_17 pr_1321
  · exact from_witness (by decide) good_97 pr_1163
  · exact from_witness (by decide) good_61 pr_1237
  · exact from_witness (by decide) good_17 pr_1327
  · exact from_witness (by decide) good_151 pr_1061
  · exact from_witness (by decide) good_41 pr_1283
  · exact from_witness (by decide) good_593 pr_181

private theorem rows_685 (n : ℕ) (hl : 685 ≤ n) (hh : n ≤ 716) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_619 pr_131
  · exact from_witness (by decide) good_61 pr_1249
  · exact from_witness (by decide) good_233 pr_907
  · exact from_witness (by decide) good_7 pr_1361
  · exact from_witness (by decide) good_233 pr_911
  · exact from_witness (by decide) good_41 pr_1297
  · exact from_witness (by decide) good_7 pr_1367
  · exact from_witness (by decide) good_11 pr_1361
  · exact from_witness (by decide) good_233 pr_919
  · exact from_witness (by decide) good_13 pr_1361
  · exact from_witness (by decide) good_11 pr_1367
  · exact from_witness (by decide) good_197 pr_997
  · exact from_witness (by decide) good_13 pr_1367
  · exact from_witness (by decide) good_11 pr_1373
  · exact from_witness (by decide) good_53 pr_1291
  · exact from_witness (by decide) good_13 pr_1373
  · exact from_witness (by decide) good_17 pr_1367
  · exact from_witness (by decide) good_11 pr_1381
  · exact from_witness (by decide) good_61 pr_1283
  · exact from_witness (by decide) good_13 pr_1381
  · exact from_witness (by decide) good_41 pr_1327
  · exact from_witness (by decide) good_61 pr_1289
  · exact from_witness (by decide) good_7 pr_1399
  · exact from_witness (by decide) good_17 pr_1381
  · exact from_witness (by decide) good_619 pr_179
  · exact from_witness (by decide) good_61 pr_1297
  · exact from_witness (by decide) good_11 pr_1399
  · exact from_witness (by decide) good_7 pr_1409
  · exact from_witness (by decide) good_13 pr_1399
  · exact from_witness (by decide) good_197 pr_1033
  · exact from_witness (by decide) good_61 pr_1307
  · exact from_witness (by decide) good_11 pr_1409

private theorem rows_717 (n : ℕ) (hl : 717 ≤ n) (hh : n ≤ 748) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_1399
  · exact from_witness (by decide) good_13 pr_1409
  · exact from_witness (by decide) good_7 pr_1423
  · exact from_witness (by decide) good_251 pr_937
  · exact from_witness (by decide) good_7 pr_1427
  · exact from_witness (by decide) good_7 pr_1429
  · exact from_witness (by decide) good_11 pr_1423
  · exact from_witness (by decide) good_7 pr_1433
  · exact from_witness (by decide) good_11 pr_1427
  · exact from_witness (by decide) good_11 pr_1429
  · exact from_witness (by decide) good_13 pr_1427
  · exact from_witness (by decide) good_11 pr_1433
  · exact from_witness (by decide) good_17 pr_1423
  · exact from_witness (by decide) good_13 pr_1433
  · exact from_witness (by decide) good_11 pr_1439
  · exact from_witness (by decide) good_17 pr_1429
  · exact from_witness (by decide) good_13 pr_1439
  · exact from_witness (by decide) good_7 pr_1453
  · exact from_witness (by decide) good_11 pr_1447
  · exact from_witness (by decide) good_619 pr_233
  · exact from_witness (by decide) good_11 pr_1451
  · exact from_witness (by decide) good_11 pr_1453
  · exact from_witness (by decide) good_13 pr_1451
  · exact from_witness (by decide) good_13 pr_1453
  · exact from_witness (by decide) good_11 pr_1459
  · exact from_witness (by decide) good_61 pr_1361
  · exact from_witness (by decide) good_13 pr_1459
  · exact from_witness (by decide) good_17 pr_1453
  · exact from_witness (by decide) good_61 pr_1367
  · exact from_witness (by decide) good_41 pr_1409
  · exact from_witness (by decide) good_11 pr_1471
  · exact from_witness (by decide) good_7 pr_1481

private theorem rows_749 (n : ℕ) (hl : 749 ≤ n) (hh : n ≤ 780) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_1471
  · exact from_witness (by decide) good_233 pr_1033
  · exact from_witness (by decide) good_7 pr_1487
  · exact from_witness (by decide) good_11 pr_1481
  · exact from_witness (by decide) good_11 pr_1483
  · exact from_witness (by decide) good_13 pr_1481
  · exact from_witness (by decide) good_11 pr_1487
  · exact from_witness (by decide) good_11 pr_1489
  · exact from_witness (by decide) good_13 pr_1487
  · exact from_witness (by decide) good_11 pr_1493
  · exact from_witness (by decide) good_17 pr_1483
  · exact from_witness (by decide) good_13 pr_1493
  · exact from_witness (by decide) good_11 pr_1499
  · exact from_witness (by decide) good_17 pr_1489
  · exact from_witness (by decide) good_13 pr_1499
  · exact from_witness (by decide) good_17 pr_1493
  · exact from_witness (by decide) good_233 pr_1063
  · exact from_witness (by decide) good_61 pr_1409
  · exact from_witness (by decide) good_11 pr_1511
  · exact from_witness (by decide) good_233 pr_1069
  · exact from_witness (by decide) good_13 pr_1511
  · exact from_witness (by decide) good_53 pr_1433
  · exact from_witness (by decide) good_41 pr_1459
  · exact from_witness (by decide) good_433 pr_677
  · exact from_witness (by decide) good_11 pr_1523
  · exact from_witness (by decide) good_197 pr_1153
  · exact from_witness (by decide) good_13 pr_1523
  · exact from_witness (by decide) good_61 pr_1429
  · exact from_witness (by decide) good_11 pr_1531
  · exact from_witness (by decide) good_61 pr_1433
  · exact from_witness (by decide) good_13 pr_1531
  · exact from_witness (by decide) good_233 pr_1093

private theorem rows_781 (n : ℕ) (hl : 781 ≤ n) (hh : n ≤ 812) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_1439
  · exact from_witness (by decide) good_7 pr_1549
  · exact from_witness (by decide) good_11 pr_1543
  · exact from_witness (by decide) good_7 pr_1553
  · exact from_witness (by decide) good_13 pr_1543
  · exact from_witness (by decide) good_11 pr_1549
  · exact from_witness (by decide) good_7 pr_1559
  · exact from_witness (by decide) good_11 pr_1553
  · exact from_witness (by decide) good_17 pr_1543
  · exact from_witness (by decide) good_13 pr_1553
  · exact from_witness (by decide) good_11 pr_1559
  · exact from_witness (by decide) good_17 pr_1549
  · exact from_witness (by decide) good_13 pr_1559
  · exact from_witness (by decide) good_17 pr_1553
  · exact from_witness (by decide) good_11 pr_1567
  · exact from_witness (by decide) good_619 pr_353
  · exact from_witness (by decide) good_11 pr_1571
  · exact from_witness (by decide) good_233 pr_1129
  · exact from_witness (by decide) good_13 pr_1571
  · exact from_witness (by decide) good_53 pr_1493
  · exact from_witness (by decide) good_11 pr_1579
  · exact from_witness (by decide) good_61 pr_1481
  · exact from_witness (by decide) good_11 pr_1583
  · exact from_witness (by decide) good_197 pr_1213
  · exact from_witness (by decide) good_13 pr_1583
  · exact from_witness (by decide) good_7 pr_1597
  · exact from_witness (by decide) good_17 pr_1579
  · exact from_witness (by decide) good_7 pr_1601
  · exact from_witness (by decide) good_17 pr_1583
  · exact from_witness (by decide) good_11 pr_1597
  · exact from_witness (by decide) good_7 pr_1607
  · exact from_witness (by decide) good_11 pr_1601

private theorem rows_813 (n : ℕ) (hl : 813 ≤ n) (hh : n ≤ 844) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_41 pr_1543
  · exact from_witness (by decide) good_13 pr_1601
  · exact from_witness (by decide) good_11 pr_1607
  · exact from_witness (by decide) good_11 pr_1609
  · exact from_witness (by decide) good_13 pr_1607
  · exact from_witness (by decide) good_11 pr_1613
  · exact from_witness (by decide) good_233 pr_1171
  · exact from_witness (by decide) good_13 pr_1613
  · exact from_witness (by decide) good_11 pr_1619
  · exact from_witness (by decide) good_11 pr_1621
  · exact from_witness (by decide) good_13 pr_1619
  · exact from_witness (by decide) good_13 pr_1621
  · exact from_witness (by decide) good_11 pr_1627
  · exact from_witness (by decide) good_7 pr_1637
  · exact from_witness (by decide) good_13 pr_1627
  · exact from_witness (by decide) good_17 pr_1621
  · exact from_witness (by decide) good_619 pr_419
  · exact from_witness (by decide) good_11 pr_1637
  · exact from_witness (by decide) good_17 pr_1627
  · exact from_witness (by decide) good_13 pr_1637
  · exact from_witness (by decide) good_61 pr_1543
  · exact from_witness (by decide) good_233 pr_1201
  · exact from_witness (by decide) good_619 pr_431
  · exact from_witness (by decide) good_7 pr_1657
  · exact from_witness (by decide) good_197 pr_1279
  · exact from_witness (by decide) good_61 pr_1553
  · exact from_witness (by decide) good_7 pr_1663
  · exact from_witness (by decide) good_11 pr_1657
  · exact from_witness (by decide) good_7 pr_1667
  · exact from_witness (by decide) good_13 pr_1657
  · exact from_witness (by decide) good_11 pr_1663
  · exact from_witness (by decide) good_619 pr_449

private theorem rows_845 (n : ℕ) (hl : 845 ≤ n) (hh : n ≤ 876) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_1667
  · exact from_witness (by decide) good_11 pr_1669
  · exact from_witness (by decide) good_13 pr_1667
  · exact from_witness (by decide) good_13 pr_1669
  · exact from_witness (by decide) good_17 pr_1663
  · exact from_witness (by decide) good_619 pr_461
  · exact from_witness (by decide) good_17 pr_1667
  · exact from_witness (by decide) good_17 pr_1669
  · exact from_witness (by decide) good_61 pr_1583
  · exact from_witness (by decide) good_7 pr_1693
  · exact from_witness (by decide) good_41 pr_1627
  · exact from_witness (by decide) good_7 pr_1697
  · exact from_witness (by decide) good_7 pr_1699
  · exact from_witness (by decide) good_11 pr_1693
  · exact from_witness (by decide) good_619 pr_479
  · exact from_witness (by decide) good_11 pr_1697
  · exact from_witness (by decide) good_11 pr_1699
  · exact from_witness (by decide) good_13 pr_1697
  · exact from_witness (by decide) good_13 pr_1699
  · exact from_witness (by decide) good_17 pr_1693
  · exact from_witness (by decide) good_61 pr_1607
  · exact from_witness (by decide) good_11 pr_1709
  · exact from_witness (by decide) good_17 pr_1699
  · exact from_witness (by decide) good_13 pr_1709
  · exact from_witness (by decide) good_7 pr_1723
  · exact from_witness (by decide) good_41 pr_1657
  · exact from_witness (by decide) good_61 pr_1619
  · exact from_witness (by decide) good_11 pr_1721
  · exact from_witness (by decide) good_11 pr_1723
  · exact from_witness (by decide) good_13 pr_1721
  · exact from_witness (by decide) good_13 pr_1723
  · exact from_witness (by decide) good_41 pr_1669

private theorem rows_877 (n : ℕ) (hl : 877 ≤ n) (hh : n ≤ 908) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_97 pr_1559
  · exact from_witness (by decide) good_11 pr_1733
  · exact from_witness (by decide) good_17 pr_1723
  · exact from_witness (by decide) good_13 pr_1733
  · exact from_witness (by decide) good_7 pr_1747
  · exact from_witness (by decide) good_11 pr_1741
  · exact from_witness (by decide) good_97 pr_1571
  · exact from_witness (by decide) good_13 pr_1741
  · exact from_witness (by decide) good_11 pr_1747
  · exact from_witness (by decide) good_457 pr_857
  · exact from_witness (by decide) good_13 pr_1747
  · exact from_witness (by decide) good_11 pr_1753
  · exact from_witness (by decide) good_97 pr_1583
  · exact from_witness (by decide) good_13 pr_1753
  · exact from_witness (by decide) good_11 pr_1759
  · exact from_witness (by decide) good_151 pr_1481
  · exact from_witness (by decide) good_13 pr_1759
  · exact from_witness (by decide) good_17 pr_1753
  · exact from_witness (by decide) good_61 pr_1667
  · exact from_witness (by decide) good_7 pr_1777
  · exact from_witness (by decide) good_17 pr_1759
  · exact from_witness (by decide) good_619 pr_557
  · exact from_witness (by decide) good_7 pr_1783
  · exact from_witness (by decide) good_11 pr_1777
  · exact from_witness (by decide) good_7 pr_1787
  · exact from_witness (by decide) good_13 pr_1777
  · exact from_witness (by decide) good_11 pr_1783
  · exact from_witness (by decide) good_619 pr_569
  · exact from_witness (by decide) good_11 pr_1787
  · exact from_witness (by decide) good_11 pr_1789
  · exact from_witness (by decide) good_13 pr_1787
  · exact from_witness (by decide) good_13 pr_1789

private theorem rows_909 (n : ℕ) (hl : 909 ≤ n) (hh : n ≤ 940) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_1783
  · exact from_witness (by decide) good_61 pr_1697
  · exact from_witness (by decide) good_17 pr_1787
  · exact from_witness (by decide) good_11 pr_1801
  · exact from_witness (by decide) good_7 pr_1811
  · exact from_witness (by decide) good_13 pr_1801
  · exact from_witness (by decide) good_41 pr_1747
  · exact from_witness (by decide) good_61 pr_1709
  · exact from_witness (by decide) good_11 pr_1811
  · exact from_witness (by decide) good_17 pr_1801
  · exact from_witness (by decide) good_13 pr_1811
  · exact from_witness (by decide) good_233 pr_1373
  · exact from_witness (by decide) good_41 pr_1759
  · exact from_witness (by decide) good_61 pr_1721
  · exact from_witness (by decide) good_11 pr_1823
  · exact from_witness (by decide) good_233 pr_1381
  · exact from_witness (by decide) good_13 pr_1823
  · exact from_witness (by decide) good_619 pr_613
  · exact from_witness (by decide) good_11 pr_1831
  · exact from_witness (by decide) good_61 pr_1733
  · exact from_witness (by decide) good_13 pr_1831
  · exact from_witness (by decide) good_41 pr_1777
  · exact from_witness (by decide) good_7 pr_1847
  · exact from_witness (by decide) good_61 pr_1741
  · exact from_witness (by decide) good_17 pr_1831
  · exact from_witness (by decide) good_457 pr_953
  · exact from_witness (by decide) good_11 pr_1847
  · exact from_witness (by decide) good_41 pr_1789
  · exact from_witness (by decide) good_13 pr_1847
  · exact from_witness (by decide) good_7 pr_1861
  · exact from_witness (by decide) good_197 pr_1483
  · exact from_witness (by decide) good_619 pr_641

private theorem rows_941 (n : ℕ) (hl : 941 ≤ n) (hh : n ≤ 972) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_1867
  · exact from_witness (by decide) good_11 pr_1861
  · exact from_witness (by decide) good_7 pr_1871
  · exact from_witness (by decide) good_13 pr_1861
  · exact from_witness (by decide) good_11 pr_1867
  · exact from_witness (by decide) good_7 pr_1877
  · exact from_witness (by decide) good_11 pr_1871
  · exact from_witness (by decide) good_11 pr_1873
  · exact from_witness (by decide) good_13 pr_1871
  · exact from_witness (by decide) good_11 pr_1877
  · exact from_witness (by decide) good_11 pr_1879
  · exact from_witness (by decide) good_13 pr_1877
  · exact from_witness (by decide) good_13 pr_1879
  · exact from_witness (by decide) good_17 pr_1873
  · exact from_witness (by decide) good_61 pr_1787
  · exact from_witness (by decide) good_11 pr_1889
  · exact from_witness (by decide) good_17 pr_1879
  · exact from_witness (by decide) good_13 pr_1889
  · exact from_witness (by decide) good_233 pr_1451
  · exact from_witness (by decide) good_233 pr_1453
  · exact from_witness (by decide) good_7 pr_1907
  · exact from_witness (by decide) good_11 pr_1901
  · exact from_witness (by decide) good_233 pr_1459
  · exact from_witness (by decide) good_13 pr_1901
  · exact from_witness (by decide) good_11 pr_1907
  · exact from_witness (by decide) good_929 pr_73
  · exact from_witness (by decide) good_13 pr_1907
  · exact from_witness (by decide) good_11 pr_1913
  · exact from_witness (by decide) good_233 pr_1471
  · exact from_witness (by decide) good_13 pr_1913
  · exact from_witness (by decide) good_17 pr_1907
  · exact from_witness (by decide) good_41 pr_1861

private theorem rows_973 (n : ℕ) (hl : 973 ≤ n) (hh : n ≤ 1004) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_1931
  · exact from_witness (by decide) good_7 pr_1933
  · exact from_witness (by decide) good_233 pr_1483
  · exact from_witness (by decide) good_37 pr_1877
  · exact from_witness (by decide) good_11 pr_1931
  · exact from_witness (by decide) good_11 pr_1933
  · exact from_witness (by decide) good_13 pr_1931
  · exact from_witness (by decide) good_13 pr_1933
  · exact from_witness (by decide) good_41 pr_1879
  · exact from_witness (by decide) good_7 pr_1949
  · exact from_witness (by decide) good_7 pr_1951
  · exact from_witness (by decide) good_17 pr_1933
  · exact from_witness (by decide) good_61 pr_1847
  · exact from_witness (by decide) good_11 pr_1949
  · exact from_witness (by decide) good_11 pr_1951
  · exact from_witness (by decide) good_13 pr_1949
  · exact from_witness (by decide) good_13 pr_1951
  · exact from_witness (by decide) good_53 pr_1873
  · exact from_witness (by decide) good_619 pr_743
  · exact from_witness (by decide) good_17 pr_1949
  · exact from_witness (by decide) good_17 pr_1951
  · exact from_witness (by decide) good_7 pr_1973
  · exact from_witness (by decide) good_61 pr_1867
  · exact from_witness (by decide) good_197 pr_1597
  · exact from_witness (by decide) good_7 pr_1979
  · exact from_witness (by decide) good_11 pr_1973
  · exact from_witness (by decide) good_233 pr_1531
  · exact from_witness (by decide) good_13 pr_1973
  · exact from_witness (by decide) good_11 pr_1979
  · exact from_witness (by decide) good_197 pr_1609
  · exact from_witness (by decide) good_13 pr_1979
  · exact from_witness (by decide) good_7 pr_1993

private theorem rows_1005 (n : ℕ) (hl : 1005 ≤ n) (hh : n ≤ 1036) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_1987
  · exact from_witness (by decide) good_7 pr_1997
  · exact from_witness (by decide) good_13 pr_1987
  · exact from_witness (by decide) good_11 pr_1993
  · exact from_witness (by decide) good_7 pr_2003
  · exact from_witness (by decide) good_11 pr_1997
  · exact from_witness (by decide) good_11 pr_1999
  · exact from_witness (by decide) good_13 pr_1997
  · exact from_witness (by decide) good_11 pr_2003
  · exact from_witness (by decide) good_17 pr_1993
  · exact from_witness (by decide) good_13 pr_2003
  · exact from_witness (by decide) good_7 pr_2017
  · exact from_witness (by decide) good_11 pr_2011
  · exact from_witness (by decide) good_61 pr_1913
  · exact from_witness (by decide) good_13 pr_2011
  · exact from_witness (by decide) good_11 pr_2017
  · exact from_witness (by decide) good_7 pr_2027
  · exact from_witness (by decide) good_13 pr_2017
  · exact from_witness (by decide) good_17 pr_2011
  · exact from_witness (by decide) good_619 pr_809
  · exact from_witness (by decide) good_11 pr_2027
  · exact from_witness (by decide) good_11 pr_2029
  · exact from_witness (by decide) good_13 pr_2027
  · exact from_witness (by decide) good_13 pr_2029
  · exact from_witness (by decide) good_197 pr_1663
  · exact from_witness (by decide) good_619 pr_821
  · exact from_witness (by decide) good_11 pr_2039
  · exact from_witness (by decide) good_17 pr_2029
  · exact from_witness (by decide) good_13 pr_2039
  · exact from_witness (by decide) good_7 pr_2053
  · exact from_witness (by decide) good_41 pr_1987
  · exact from_witness (by decide) good_61 pr_1949

private theorem rows_1037 (n : ℕ) (hl : 1037 ≤ n) (hh : n ≤ 1068) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_2039
  · exact from_witness (by decide) good_11 pr_2053
  · exact from_witness (by decide) good_7 pr_2063
  · exact from_witness (by decide) good_13 pr_2053
  · exact from_witness (by decide) good_41 pr_1999
  · exact from_witness (by decide) good_7 pr_2069
  · exact from_witness (by decide) good_11 pr_2063
  · exact from_witness (by decide) good_17 pr_2053
  · exact from_witness (by decide) good_13 pr_2063
  · exact from_witness (by decide) good_11 pr_2069
  · exact from_witness (by decide) good_233 pr_1627
  · exact from_witness (by decide) good_13 pr_2069
  · exact from_witness (by decide) good_7 pr_2083
  · exact from_witness (by decide) good_41 pr_2017
  · exact from_witness (by decide) good_7 pr_2087
  · exact from_witness (by decide) good_11 pr_2081
  · exact from_witness (by decide) good_11 pr_2083
  · exact from_witness (by decide) good_13 pr_2081
  · exact from_witness (by decide) good_11 pr_2087
  · exact from_witness (by decide) good_11 pr_2089
  · exact from_witness (by decide) good_13 pr_2087
  · exact from_witness (by decide) good_13 pr_2089
  · exact from_witness (by decide) good_17 pr_2083
  · exact from_witness (by decide) good_61 pr_1997
  · exact from_witness (by decide) good_11 pr_2099
  · exact from_witness (by decide) good_17 pr_2089
  · exact from_witness (by decide) good_13 pr_2099
  · exact from_witness (by decide) good_7 pr_2113
  · exact from_witness (by decide) good_233 pr_1663
  · exact from_witness (by decide) good_457 pr_1217
  · exact from_witness (by decide) good_11 pr_2111
  · exact from_witness (by decide) good_11 pr_2113

private theorem rows_1069 (n : ℕ) (hl : 1069 ≤ n) (hh : n ≤ 1100) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_2111
  · exact from_witness (by decide) good_13 pr_2113
  · exact from_witness (by decide) good_197 pr_1747
  · exact from_witness (by decide) good_7 pr_2129
  · exact from_witness (by decide) good_7 pr_2131
  · exact from_witness (by decide) good_17 pr_2113
  · exact from_witness (by decide) good_61 pr_2027
  · exact from_witness (by decide) good_11 pr_2129
  · exact from_witness (by decide) good_11 pr_2131
  · exact from_witness (by decide) good_13 pr_2129
  · exact from_witness (by decide) good_13 pr_2131
  · exact from_witness (by decide) good_11 pr_2137
  · exact from_witness (by decide) good_61 pr_2039
  · exact from_witness (by decide) good_11 pr_2141
  · exact from_witness (by decide) good_11 pr_2143
  · exact from_witness (by decide) good_13 pr_2141
  · exact from_witness (by decide) good_13 pr_2143
  · exact from_witness (by decide) good_17 pr_2137
  · exact from_witness (by decide) good_97 pr_1979
  · exact from_witness (by decide) good_11 pr_2153
  · exact from_witness (by decide) good_17 pr_2143
  · exact from_witness (by decide) good_13 pr_2153
  · exact from_witness (by decide) good_41 pr_2099
  · exact from_witness (by decide) good_11 pr_2161
  · exact from_witness (by decide) good_61 pr_2063
  · exact from_witness (by decide) good_13 pr_2161
  · exact from_witness (by decide) good_233 pr_1723
  · exact from_witness (by decide) good_61 pr_2069
  · exact from_witness (by decide) good_7 pr_2179
  · exact from_witness (by decide) good_17 pr_2161
  · exact from_witness (by decide) good_97 pr_2003
  · exact from_witness (by decide) good_233 pr_1733

private theorem rows_1101 (n : ℕ) (hl : 1101 ≤ n) (hh : n ≤ 1132) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_2179
  · exact from_witness (by decide) good_61 pr_2081
  · exact from_witness (by decide) good_13 pr_2179
  · exact from_witness (by decide) good_233 pr_1741
  · exact from_witness (by decide) good_61 pr_2087
  · exact from_witness (by decide) good_61 pr_2089
  · exact from_witness (by decide) good_17 pr_2179
  · exact from_witness (by decide) good_619 pr_977
  · exact from_witness (by decide) good_7 pr_2203
  · exact from_witness (by decide) good_233 pr_1753
  · exact from_witness (by decide) good_7 pr_2207
  · exact from_witness (by decide) good_41 pr_2141
  · exact from_witness (by decide) good_11 pr_2203
  · exact from_witness (by decide) good_7 pr_2213
  · exact from_witness (by decide) good_11 pr_2207
  · exact from_witness (by decide) good_227 pr_1777
  · exact from_witness (by decide) good_13 pr_2207
  · exact from_witness (by decide) good_11 pr_2213
  · exact from_witness (by decide) good_17 pr_2203
  · exact from_witness (by decide) good_13 pr_2213
  · exact from_witness (by decide) good_17 pr_2207
  · exact from_witness (by decide) good_11 pr_2221
  · exact from_witness (by decide) good_541 pr_1163
  · exact from_witness (by decide) good_13 pr_2221
  · exact from_witness (by decide) good_233 pr_1783
  · exact from_witness (by decide) good_7 pr_2237
  · exact from_witness (by decide) good_7 pr_2239
  · exact from_witness (by decide) good_17 pr_2221
  · exact from_witness (by decide) good_7 pr_2243
  · exact from_witness (by decide) good_11 pr_2237
  · exact from_witness (by decide) good_11 pr_2239
  · exact from_witness (by decide) good_13 pr_2237

private theorem rows_1133 (n : ℕ) (hl : 1133 ≤ n) (hh : n ≤ 1164) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_2243
  · exact from_witness (by decide) good_233 pr_1801
  · exact from_witness (by decide) good_13 pr_2243
  · exact from_witness (by decide) good_17 pr_2237
  · exact from_witness (by decide) good_11 pr_2251
  · exact from_witness (by decide) good_61 pr_2153
  · exact from_witness (by decide) good_13 pr_2251
  · exact from_witness (by decide) good_839 pr_601
  · exact from_witness (by decide) good_7 pr_2267
  · exact from_witness (by decide) good_7 pr_2269
  · exact from_witness (by decide) good_17 pr_2251
  · exact from_witness (by decide) good_7 pr_2273
  · exact from_witness (by decide) good_11 pr_2267
  · exact from_witness (by decide) good_11 pr_2269
  · exact from_witness (by decide) good_13 pr_2267
  · exact from_witness (by decide) good_11 pr_2273
  · exact from_witness (by decide) good_233 pr_1831
  · exact from_witness (by decide) good_13 pr_2273
  · exact from_witness (by decide) good_7 pr_2287
  · exact from_witness (by decide) good_11 pr_2281
  · exact from_witness (by decide) good_97 pr_2111
  · exact from_witness (by decide) good_13 pr_2281
  · exact from_witness (by decide) good_11 pr_2287
  · exact from_witness (by decide) good_7 pr_2297
  · exact from_witness (by decide) good_13 pr_2287
  · exact from_witness (by decide) good_11 pr_2293
  · exact from_witness (by decide) good_433 pr_1451
  · exact from_witness (by decide) good_11 pr_2297
  · exact from_witness (by decide) good_17 pr_2287
  · exact from_witness (by decide) good_13 pr_2297
  · exact from_witness (by decide) good_7 pr_2311
  · exact from_witness (by decide) good_17 pr_2293

private theorem rows_1165 (n : ℕ) (hl : 1165 ≤ n) (hh : n ≤ 1196) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_2207
  · exact from_witness (by decide) good_11 pr_2309
  · exact from_witness (by decide) good_11 pr_2311
  · exact from_witness (by decide) good_13 pr_2309
  · exact from_witness (by decide) good_13 pr_2311
  · exact from_witness (by decide) good_233 pr_1873
  · exact from_witness (by decide) good_619 pr_1103
  · exact from_witness (by decide) good_17 pr_2309
  · exact from_witness (by decide) good_17 pr_2311
  · exact from_witness (by decide) good_7 pr_2333
  · exact from_witness (by decide) good_41 pr_2267
  · exact from_witness (by decide) good_41 pr_2269
  · exact from_witness (by decide) good_7 pr_2339
  · exact from_witness (by decide) good_11 pr_2333
  · exact from_witness (by decide) good_53 pr_2251
  · exact from_witness (by decide) good_13 pr_2333
  · exact from_witness (by decide) good_11 pr_2339
  · exact from_witness (by decide) good_11 pr_2341
  · exact from_witness (by decide) good_13 pr_2339
  · exact from_witness (by decide) good_13 pr_2341
  · exact from_witness (by decide) good_11 pr_2347
  · exact from_witness (by decide) good_7 pr_2357
  · exact from_witness (by decide) good_11 pr_2351
  · exact from_witness (by decide) good_17 pr_2341
  · exact from_witness (by decide) good_13 pr_2351
  · exact from_witness (by decide) good_11 pr_2357
  · exact from_witness (by decide) good_17 pr_2347
  · exact from_witness (by decide) good_13 pr_2357
  · exact from_witness (by decide) good_7 pr_2371
  · exact from_witness (by decide) good_197 pr_1993
  · exact from_witness (by decide) good_61 pr_2267
  · exact from_witness (by decide) good_7 pr_2377

private theorem rows_1197 (n : ℕ) (hl : 1197 ≤ n) (hh : n ≤ 1228) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_2371
  · exact from_witness (by decide) good_7 pr_2381
  · exact from_witness (by decide) good_13 pr_2371
  · exact from_witness (by decide) good_11 pr_2377
  · exact from_witness (by decide) good_619 pr_1163
  · exact from_witness (by decide) good_11 pr_2381
  · exact from_witness (by decide) good_11 pr_2383
  · exact from_witness (by decide) good_13 pr_2381
  · exact from_witness (by decide) good_13 pr_2383
  · exact from_witness (by decide) good_11 pr_2389
  · exact from_witness (by decide) good_7 pr_2399
  · exact from_witness (by decide) good_11 pr_2393
  · exact from_witness (by decide) good_17 pr_2383
  · exact from_witness (by decide) good_13 pr_2393
  · exact from_witness (by decide) good_11 pr_2399
  · exact from_witness (by decide) good_17 pr_2389
  · exact from_witness (by decide) good_13 pr_2399
  · exact from_witness (by decide) good_17 pr_2393
  · exact from_witness (by decide) good_41 pr_2347
  · exact from_witness (by decide) good_7 pr_2417
  · exact from_witness (by decide) good_11 pr_2411
  · exact from_witness (by decide) good_839 pr_757
  · exact from_witness (by decide) good_13 pr_2411
  · exact from_witness (by decide) good_11 pr_2417
  · exact from_witness (by decide) good_227 pr_1987
  · exact from_witness (by decide) good_13 pr_2417
  · exact from_witness (by decide) good_11 pr_2423
  · exact from_witness (by decide) good_197 pr_2053
  · exact from_witness (by decide) good_13 pr_2423
  · exact from_witness (by decide) good_7 pr_2437
  · exact from_witness (by decide) good_233 pr_1987
  · exact from_witness (by decide) good_7 pr_2441

private theorem rows_1229 (n : ℕ) (hl : 1229 ≤ n) (hh : n ≤ 1260) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_2423
  · exact from_witness (by decide) good_11 pr_2437
  · exact from_witness (by decide) good_7 pr_2447
  · exact from_witness (by decide) good_11 pr_2441
  · exact from_witness (by decide) good_233 pr_1999
  · exact from_witness (by decide) good_13 pr_2441
  · exact from_witness (by decide) good_11 pr_2447
  · exact from_witness (by decide) good_17 pr_2437
  · exact from_witness (by decide) good_13 pr_2447
  · exact from_witness (by decide) good_17 pr_2441
  · exact from_witness (by decide) good_233 pr_2011
  · exact from_witness (by decide) good_61 pr_2357
  · exact from_witness (by decide) good_11 pr_2459
  · exact from_witness (by decide) good_233 pr_2017
  · exact from_witness (by decide) good_13 pr_2459
  · exact from_witness (by decide) good_7 pr_2473
  · exact from_witness (by decide) good_11 pr_2467
  · exact from_witness (by decide) good_7 pr_2477
  · exact from_witness (by decide) good_13 pr_2467
  · exact from_witness (by decide) good_11 pr_2473
  · exact from_witness (by decide) good_619 pr_1259
  · exact from_witness (by decide) good_11 pr_2477
  · exact from_witness (by decide) good_17 pr_2467
  · exact from_witness (by decide) good_13 pr_2477
  · exact from_witness (by decide) good_61 pr_2383
  · exact from_witness (by decide) good_17 pr_2473
  · exact from_witness (by decide) good_151 pr_2207
  · exact from_witness (by decide) good_17 pr_2477
  · exact from_witness (by decide) good_593 pr_1327
  · exact from_witness (by decide) good_61 pr_2393
  · exact from_witness (by decide) good_7 pr_2503
  · exact from_witness (by decide) good_233 pr_2053

private theorem rows_1261 (n : ℕ) (hl : 1261 ≤ n) (hh : n ≤ 1292) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_2399
  · exact from_witness (by decide) good_41 pr_2441
  · exact from_witness (by decide) good_11 pr_2503
  · exact from_witness (by decide) good_619 pr_1289
  · exact from_witness (by decide) good_13 pr_2503
  · exact from_witness (by decide) good_197 pr_2137
  · exact from_witness (by decide) good_61 pr_2411
  · exact from_witness (by decide) good_7 pr_2521
  · exact from_witness (by decide) good_17 pr_2503
  · exact from_witness (by decide) good_61 pr_2417
  · exact from_witness (by decide) good_41 pr_2459
  · exact from_witness (by decide) good_11 pr_2521
  · exact from_witness (by decide) good_7 pr_2531
  · exact from_witness (by decide) good_13 pr_2521
  · exact from_witness (by decide) good_233 pr_2083
  · exact from_witness (by decide) good_97 pr_2357
  · exact from_witness (by decide) good_11 pr_2531
  · exact from_witness (by decide) good_17 pr_2521
  · exact from_witness (by decide) good_13 pr_2531
  · exact from_witness (by decide) good_61 pr_2437
  · exact from_witness (by decide) good_11 pr_2539
  · exact from_witness (by decide) good_7 pr_2549
  · exact from_witness (by decide) good_11 pr_2543
  · exact from_witness (by decide) good_227 pr_2113
  · exact from_witness (by decide) good_13 pr_2543
  · exact from_witness (by decide) good_11 pr_2549
  · exact from_witness (by decide) good_11 pr_2551
  · exact from_witness (by decide) good_13 pr_2549
  · exact from_witness (by decide) good_13 pr_2551
  · exact from_witness (by decide) good_11 pr_2557
  · exact from_witness (by decide) good_61 pr_2459
  · exact from_witness (by decide) good_13 pr_2557

private theorem rows_1293 (n : ℕ) (hl : 1293 ≤ n) (hh : n ≤ 1324) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_2551
  · exact from_witness (by decide) good_97 pr_2393
  · exact from_witness (by decide) good_61 pr_2467
  · exact from_witness (by decide) good_17 pr_2557
  · exact from_witness (by decide) good_7 pr_2579
  · exact from_witness (by decide) good_61 pr_2473
  · exact from_witness (by decide) good_233 pr_2131
  · exact from_witness (by decide) good_61 pr_2477
  · exact from_witness (by decide) good_11 pr_2579
  · exact from_witness (by decide) good_233 pr_2137
  · exact from_witness (by decide) good_13 pr_2579
  · exact from_witness (by decide) good_7 pr_2593
  · exact from_witness (by decide) good_233 pr_2143
  · exact from_witness (by decide) good_619 pr_1373
  · exact from_witness (by decide) good_11 pr_2591
  · exact from_witness (by decide) good_11 pr_2593
  · exact from_witness (by decide) good_13 pr_2591
  · exact from_witness (by decide) good_13 pr_2593
  · exact from_witness (by decide) good_41 pr_2539
  · exact from_witness (by decide) good_7 pr_2609
  · exact from_witness (by decide) good_17 pr_2591
  · exact from_witness (by decide) good_17 pr_2593
  · exact from_witness (by decide) good_181 pr_2267
  · exact from_witness (by decide) good_11 pr_2609
  · exact from_witness (by decide) good_41 pr_2551
  · exact from_witness (by decide) good_13 pr_2609
  · exact from_witness (by decide) good_619 pr_1399
  · exact from_witness (by decide) good_11 pr_2617
  · exact from_witness (by decide) good_97 pr_2447
  · exact from_witness (by decide) good_11 pr_2621
  · exact from_witness (by decide) good_233 pr_2179
  · exact from_witness (by decide) good_13 pr_2621

private theorem rows_1325 (n : ℕ) (hl : 1325 ≤ n) (hh : n ≤ 1356) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_53 pr_2543
  · exact from_witness (by decide) good_17 pr_2617
  · exact from_witness (by decide) good_61 pr_2531
  · exact from_witness (by decide) good_11 pr_2633
  · exact from_witness (by decide) good_53 pr_2551
  · exact from_witness (by decide) good_13 pr_2633
  · exact from_witness (by decide) good_7 pr_2647
  · exact from_witness (by decide) good_197 pr_2269
  · exact from_witness (by decide) good_61 pr_2543
  · exact from_witness (by decide) good_17 pr_2633
  · exact from_witness (by decide) good_11 pr_2647
  · exact from_witness (by decide) good_7 pr_2657
  · exact from_witness (by decide) good_13 pr_2647
  · exact from_witness (by decide) good_41 pr_2593
  · exact from_witness (by decide) good_7 pr_2663
  · exact from_witness (by decide) good_11 pr_2657
  · exact from_witness (by decide) good_11 pr_2659
  · exact from_witness (by decide) good_13 pr_2657
  · exact from_witness (by decide) good_11 pr_2663
  · exact from_witness (by decide) good_233 pr_2221
  · exact from_witness (by decide) good_13 pr_2663
  · exact from_witness (by decide) good_7 pr_2677
  · exact from_witness (by decide) good_11 pr_2671
  · exact from_witness (by decide) good_151 pr_2393
  · exact from_witness (by decide) good_13 pr_2671
  · exact from_witness (by decide) good_11 pr_2677
  · exact from_witness (by decide) good_7 pr_2687
  · exact from_witness (by decide) good_13 pr_2677
  · exact from_witness (by decide) good_11 pr_2683
  · exact from_witness (by decide) good_7 pr_2693
  · exact from_witness (by decide) good_11 pr_2687
  · exact from_witness (by decide) good_11 pr_2689

private theorem rows_1357 (n : ℕ) (hl : 1357 ≤ n) (hh : n ≤ 1388) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_2687
  · exact from_witness (by decide) good_11 pr_2693
  · exact from_witness (by decide) good_17 pr_2683
  · exact from_witness (by decide) good_13 pr_2693
  · exact from_witness (by decide) good_11 pr_2699
  · exact from_witness (by decide) good_17 pr_2689
  · exact from_witness (by decide) good_13 pr_2699
  · exact from_witness (by decide) good_7 pr_2713
  · exact from_witness (by decide) good_11 pr_2707
  · exact from_witness (by decide) good_61 pr_2609
  · exact from_witness (by decide) good_11 pr_2711
  · exact from_witness (by decide) good_11 pr_2713
  · exact from_witness (by decide) good_13 pr_2711
  · exact from_witness (by decide) good_13 pr_2713
  · exact from_witness (by decide) good_11 pr_2719
  · exact from_witness (by decide) good_7 pr_2729
  · exact from_witness (by decide) good_13 pr_2719
  · exact from_witness (by decide) good_17 pr_2713
  · exact from_witness (by decide) good_619 pr_1511
  · exact from_witness (by decide) good_11 pr_2729
  · exact from_witness (by decide) good_11 pr_2731
  · exact from_witness (by decide) good_13 pr_2729
  · exact from_witness (by decide) good_13 pr_2731
  · exact from_witness (by decide) good_233 pr_2293
  · exact from_witness (by decide) good_619 pr_1523
  · exact from_witness (by decide) good_11 pr_2741
  · exact from_witness (by decide) good_17 pr_2731
  · exact from_witness (by decide) good_13 pr_2741
  · exact from_witness (by decide) good_61 pr_2647
  · exact from_witness (by decide) good_11 pr_2749
  · exact from_witness (by decide) good_97 pr_2579
  · exact from_witness (by decide) good_11 pr_2753

private theorem rows_1389 (n : ℕ) (hl : 1389 ≤ n) (hh : n ≤ 1420) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_233 pr_2311
  · exact from_witness (by decide) good_13 pr_2753
  · exact from_witness (by decide) good_7 pr_2767
  · exact from_witness (by decide) good_17 pr_2749
  · exact from_witness (by decide) good_61 pr_2663
  · exact from_witness (by decide) good_17 pr_2753
  · exact from_witness (by decide) good_11 pr_2767
  · exact from_witness (by decide) good_7 pr_2777
  · exact from_witness (by decide) good_13 pr_2767
  · exact from_witness (by decide) good_41 pr_2713
  · exact from_witness (by decide) good_619 pr_1559
  · exact from_witness (by decide) good_11 pr_2777
  · exact from_witness (by decide) good_17 pr_2767
  · exact from_witness (by decide) good_13 pr_2777
  · exact from_witness (by decide) good_7 pr_2791
  · exact from_witness (by decide) good_233 pr_2341
  · exact from_witness (by decide) good_61 pr_2687
  · exact from_witness (by decide) good_11 pr_2789
  · exact from_witness (by decide) good_11 pr_2791
  · exact from_witness (by decide) good_13 pr_2789
  · exact from_witness (by decide) good_13 pr_2791
  · exact from_witness (by decide) good_11 pr_2797
  · exact from_witness (by decide) good_61 pr_2699
  · exact from_witness (by decide) good_11 pr_2801
  · exact from_witness (by decide) good_11 pr_2803
  · exact from_witness (by decide) good_13 pr_2801
  · exact from_witness (by decide) good_13 pr_2803
  · exact from_witness (by decide) good_17 pr_2797
  · exact from_witness (by decide) good_7 pr_2819
  · exact from_witness (by decide) good_17 pr_2801
  · exact from_witness (by decide) good_17 pr_2803
  · exact from_witness (by decide) good_619 pr_1601

private theorem rows_1421 (n : ℕ) (hl : 1421 ≤ n) (hh : n ≤ 1452) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_2819
  · exact from_witness (by decide) good_233 pr_2377
  · exact from_witness (by decide) good_13 pr_2819
  · exact from_witness (by decide) good_7 pr_2833
  · exact from_witness (by decide) good_233 pr_2383
  · exact from_witness (by decide) good_7 pr_2837
  · exact from_witness (by decide) good_17 pr_2819
  · exact from_witness (by decide) good_11 pr_2833
  · exact from_witness (by decide) good_7 pr_2843
  · exact from_witness (by decide) good_11 pr_2837
  · exact from_witness (by decide) good_197 pr_2467
  · exact from_witness (by decide) good_13 pr_2837
  · exact from_witness (by decide) good_11 pr_2843
  · exact from_witness (by decide) good_17 pr_2833
  · exact from_witness (by decide) good_13 pr_2843
  · exact from_witness (by decide) good_7 pr_2857
  · exact from_witness (by decide) good_11 pr_2851
  · exact from_witness (by decide) good_7 pr_2861
  · exact from_witness (by decide) good_13 pr_2851
  · exact from_witness (by decide) good_11 pr_2857
  · exact from_witness (by decide) good_97 pr_2687
  · exact from_witness (by decide) good_11 pr_2861
  · exact from_witness (by decide) good_17 pr_2851
  · exact from_witness (by decide) good_13 pr_2861
  · exact from_witness (by decide) good_61 pr_2767
  · exact from_witness (by decide) good_17 pr_2857
  · exact from_witness (by decide) good_7 pr_2879
  · exact from_witness (by decide) good_17 pr_2861
  · exact from_witness (by decide) good_197 pr_2503
  · exact from_witness (by decide) good_61 pr_2777
  · exact from_witness (by decide) good_11 pr_2879
  · exact from_witness (by decide) good_233 pr_2437

private theorem rows_1453 (n : ℕ) (hl : 1453 ≤ n) (hh : n ≤ 1484) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_2879
  · exact from_witness (by decide) good_233 pr_2441
  · exact from_witness (by decide) good_11 pr_2887
  · exact from_witness (by decide) good_7 pr_2897
  · exact from_witness (by decide) good_13 pr_2887
  · exact from_witness (by decide) good_41 pr_2833
  · exact from_witness (by decide) good_7 pr_2903
  · exact from_witness (by decide) good_11 pr_2897
  · exact from_witness (by decide) good_17 pr_2887
  · exact from_witness (by decide) good_13 pr_2897
  · exact from_witness (by decide) good_11 pr_2903
  · exact from_witness (by decide) good_839 pr_1249
  · exact from_witness (by decide) good_13 pr_2903
  · exact from_witness (by decide) good_11 pr_2909
  · exact from_witness (by decide) good_233 pr_2467
  · exact from_witness (by decide) good_13 pr_2909
  · exact from_witness (by decide) good_17 pr_2903
  · exact from_witness (by decide) good_11 pr_2917
  · exact from_witness (by decide) good_7 pr_2927
  · exact from_witness (by decide) good_13 pr_2917
  · exact from_witness (by decide) good_197 pr_2551
  · exact from_witness (by decide) good_619 pr_1709
  · exact from_witness (by decide) good_11 pr_2927
  · exact from_witness (by decide) good_17 pr_2917
  · exact from_witness (by decide) good_13 pr_2927
  · exact from_witness (by decide) good_61 pr_2833
  · exact from_witness (by decide) good_53 pr_2851
  · exact from_witness (by decide) good_61 pr_2837
  · exact from_witness (by decide) good_11 pr_2939
  · exact from_witness (by decide) good_53 pr_2857
  · exact from_witness (by decide) good_13 pr_2939
  · exact from_witness (by decide) good_7 pr_2953

private theorem rows_1485 (n : ℕ) (hl : 1485 ≤ n) (hh : n ≤ 1516) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_233 pr_2503
  · exact from_witness (by decide) good_7 pr_2957
  · exact from_witness (by decide) good_17 pr_2939
  · exact from_witness (by decide) good_11 pr_2953
  · exact from_witness (by decide) good_7 pr_2963
  · exact from_witness (by decide) good_11 pr_2957
  · exact from_witness (by decide) good_839 pr_1303
  · exact from_witness (by decide) good_13 pr_2957
  · exact from_witness (by decide) good_11 pr_2963
  · exact from_witness (by decide) good_17 pr_2953
  · exact from_witness (by decide) good_13 pr_2963
  · exact from_witness (by decide) good_11 pr_2969
  · exact from_witness (by decide) good_11 pr_2971
  · exact from_witness (by decide) good_13 pr_2969
  · exact from_witness (by decide) good_13 pr_2971
  · exact from_witness (by decide) good_41 pr_2917
  · exact from_witness (by decide) good_61 pr_2879
  · exact from_witness (by decide) good_17 pr_2969
  · exact from_witness (by decide) good_17 pr_2971
  · exact from_witness (by decide) good_433 pr_2141
  · exact from_witness (by decide) good_61 pr_2887
  · exact from_witness (by decide) good_197 pr_2617
  · exact from_witness (by decide) good_7 pr_2999
  · exact from_witness (by decide) good_7 pr_3001
  · exact from_witness (by decide) good_233 pr_2551
  · exact from_witness (by decide) good_61 pr_2897
  · exact from_witness (by decide) good_11 pr_2999
  · exact from_witness (by decide) good_11 pr_3001
  · exact from_witness (by decide) good_13 pr_2999
  · exact from_witness (by decide) good_13 pr_3001
  · exact from_witness (by decide) good_929 pr_1171
  · exact from_witness (by decide) good_61 pr_2909

private theorem rows_1517 (n : ℕ) (hl : 1517 ≤ n) (hh : n ≤ 1548) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3011
  · exact from_witness (by decide) good_17 pr_3001
  · exact from_witness (by decide) good_13 pr_3011
  · exact from_witness (by decide) good_61 pr_2917
  · exact from_witness (by decide) good_11 pr_3019
  · exact from_witness (by decide) good_151 pr_2741
  · exact from_witness (by decide) good_11 pr_3023
  · exact from_witness (by decide) good_227 pr_2593
  · exact from_witness (by decide) good_13 pr_3023
  · exact from_witness (by decide) good_7 pr_3037
  · exact from_witness (by decide) good_17 pr_3019
  · exact from_witness (by decide) good_7 pr_3041
  · exact from_witness (by decide) good_17 pr_3023
  · exact from_witness (by decide) good_11 pr_3037
  · exact from_witness (by decide) good_61 pr_2939
  · exact from_witness (by decide) good_11 pr_3041
  · exact from_witness (by decide) good_197 pr_2671
  · exact from_witness (by decide) good_13 pr_3041
  · exact from_witness (by decide) good_619 pr_1831
  · exact from_witness (by decide) good_11 pr_3049
  · exact from_witness (by decide) good_97 pr_2879
  · exact from_witness (by decide) good_13 pr_3049
  · exact from_witness (by decide) good_197 pr_2683
  · exact from_witness (by decide) good_61 pr_2957
  · exact from_witness (by decide) good_7 pr_3067
  · exact from_witness (by decide) good_11 pr_3061
  · exact from_witness (by decide) good_61 pr_2963
  · exact from_witness (by decide) good_13 pr_3061
  · exact from_witness (by decide) good_11 pr_3067
  · exact from_witness (by decide) good_61 pr_2969
  · exact from_witness (by decide) good_13 pr_3067
  · exact from_witness (by decide) good_17 pr_3061

private theorem rows_1549 (n : ℕ) (hl : 1549 ≤ n) (hh : n ≤ 1580) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_3083
  · exact from_witness (by decide) good_233 pr_2633
  · exact from_witness (by decide) good_11 pr_3079
  · exact from_witness (by decide) good_7 pr_3089
  · exact from_witness (by decide) good_11 pr_3083
  · exact from_witness (by decide) good_197 pr_2713
  · exact from_witness (by decide) good_13 pr_3083
  · exact from_witness (by decide) good_11 pr_3089
  · exact from_witness (by decide) good_17 pr_3079
  · exact from_witness (by decide) good_13 pr_3089
  · exact from_witness (by decide) good_17 pr_3083
  · exact from_witness (by decide) good_41 pr_3037
  · exact from_witness (by decide) good_61 pr_2999
  · exact from_witness (by decide) good_7 pr_3109
  · exact from_witness (by decide) good_233 pr_2659
  · exact from_witness (by decide) good_619 pr_1889
  · exact from_witness (by decide) good_233 pr_2663
  · exact from_witness (by decide) good_11 pr_3109
  · exact from_witness (by decide) good_7 pr_3119
  · exact from_witness (by decide) good_13 pr_3109
  · exact from_witness (by decide) good_233 pr_2671
  · exact from_witness (by decide) good_619 pr_1901
  · exact from_witness (by decide) good_11 pr_3119
  · exact from_witness (by decide) good_11 pr_3121
  · exact from_witness (by decide) good_13 pr_3119
  · exact from_witness (by decide) good_13 pr_3121
  · exact from_witness (by decide) good_233 pr_2683
  · exact from_witness (by decide) good_7 pr_3137
  · exact from_witness (by decide) good_17 pr_3119
  · exact from_witness (by decide) good_17 pr_3121
  · exact from_witness (by decide) good_97 pr_2963
  · exact from_witness (by decide) good_11 pr_3137

private theorem rows_1581 (n : ℕ) (hl : 1581 ≤ n) (hh : n ≤ 1612) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_41 pr_3079
  · exact from_witness (by decide) good_13 pr_3137
  · exact from_witness (by decide) good_233 pr_2699
  · exact from_witness (by decide) good_53 pr_3061
  · exact from_witness (by decide) good_619 pr_1931
  · exact from_witness (by decide) good_17 pr_3137
  · exact from_witness (by decide) good_233 pr_2707
  · exact from_witness (by decide) good_433 pr_2309
  · exact from_witness (by decide) good_7 pr_3163
  · exact from_witness (by decide) good_233 pr_2713
  · exact from_witness (by decide) good_7 pr_3167
  · exact from_witness (by decide) good_7 pr_3169
  · exact from_witness (by decide) good_11 pr_3163
  · exact from_witness (by decide) good_619 pr_1949
  · exact from_witness (by decide) good_11 pr_3167
  · exact from_witness (by decide) good_11 pr_3169
  · exact from_witness (by decide) good_13 pr_3167
  · exact from_witness (by decide) good_13 pr_3169
  · exact from_witness (by decide) good_17 pr_3163
  · exact from_witness (by decide) good_151 pr_2897
  · exact from_witness (by decide) good_7 pr_3187
  · exact from_witness (by decide) good_11 pr_3181
  · exact from_witness (by decide) good_7 pr_3191
  · exact from_witness (by decide) good_13 pr_3181
  · exact from_witness (by decide) good_11 pr_3187
  · exact from_witness (by decide) good_61 pr_3089
  · exact from_witness (by decide) good_11 pr_3191
  · exact from_witness (by decide) good_17 pr_3181
  · exact from_witness (by decide) good_13 pr_3191
  · exact from_witness (by decide) good_233 pr_2753
  · exact from_witness (by decide) good_17 pr_3187
  · exact from_witness (by decide) good_7 pr_3209

private theorem rows_1613 (n : ℕ) (hl : 1613 ≤ n) (hh : n ≤ 1644) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3203
  · exact from_witness (by decide) good_197 pr_2833
  · exact from_witness (by decide) good_13 pr_3203
  · exact from_witness (by decide) good_11 pr_3209
  · exact from_witness (by decide) good_233 pr_2767
  · exact from_witness (by decide) good_13 pr_3209
  · exact from_witness (by decide) good_17 pr_3203
  · exact from_witness (by decide) good_11 pr_3217
  · exact from_witness (by decide) good_61 pr_3119
  · exact from_witness (by decide) good_11 pr_3221
  · exact from_witness (by decide) good_41 pr_3163
  · exact from_witness (by decide) good_13 pr_3221
  · exact from_witness (by decide) good_41 pr_3167
  · exact from_witness (by decide) good_11 pr_3229
  · exact from_witness (by decide) good_457 pr_2339
  · exact from_witness (by decide) good_13 pr_3229
  · exact from_witness (by decide) good_233 pr_2791
  · exact from_witness (by decide) good_61 pr_3137
  · exact from_witness (by decide) good_97 pr_3067
  · exact from_witness (by decide) good_17 pr_3229
  · exact from_witness (by decide) good_7 pr_3251
  · exact from_witness (by decide) good_7 pr_3253
  · exact from_witness (by decide) good_233 pr_2803
  · exact from_witness (by decide) good_7 pr_3257
  · exact from_witness (by decide) good_11 pr_3251
  · exact from_witness (by decide) good_11 pr_3253
  · exact from_witness (by decide) good_13 pr_3251
  · exact from_witness (by decide) good_11 pr_3257
  · exact from_witness (by decide) good_11 pr_3259
  · exact from_witness (by decide) good_13 pr_3257
  · exact from_witness (by decide) good_13 pr_3259
  · exact from_witness (by decide) good_17 pr_3253

private theorem rows_1645 (n : ℕ) (hl : 1645 ≤ n) (hh : n ≤ 1676) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_3167
  · exact from_witness (by decide) good_17 pr_3257
  · exact from_witness (by decide) good_11 pr_3271
  · exact from_witness (by decide) good_457 pr_2381
  · exact from_witness (by decide) good_13 pr_3271
  · exact from_witness (by decide) good_233 pr_2833
  · exact from_witness (by decide) good_619 pr_2063
  · exact from_witness (by decide) good_61 pr_3181
  · exact from_witness (by decide) good_17 pr_3271
  · exact from_witness (by decide) good_619 pr_2069
  · exact from_witness (by decide) good_61 pr_3187
  · exact from_witness (by decide) good_41 pr_3229
  · exact from_witness (by decide) good_7 pr_3299
  · exact from_witness (by decide) good_7 pr_3301
  · exact from_witness (by decide) good_233 pr_2851
  · exact from_witness (by decide) good_619 pr_2081
  · exact from_witness (by decide) good_11 pr_3299
  · exact from_witness (by decide) good_11 pr_3301
  · exact from_witness (by decide) good_13 pr_3299
  · exact from_witness (by decide) good_13 pr_3301
  · exact from_witness (by decide) good_11 pr_3307
  · exact from_witness (by decide) good_61 pr_3209
  · exact from_witness (by decide) good_13 pr_3307
  · exact from_witness (by decide) good_11 pr_3313
  · exact from_witness (by decide) good_7 pr_3323
  · exact from_witness (by decide) good_13 pr_3313
  · exact from_witness (by decide) good_11 pr_3319
  · exact from_witness (by decide) good_7 pr_3329
  · exact from_witness (by decide) good_11 pr_3323
  · exact from_witness (by decide) good_17 pr_3313
  · exact from_witness (by decide) good_13 pr_3323
  · exact from_witness (by decide) good_11 pr_3329

private theorem rows_1677 (n : ℕ) (hl : 1677 ≤ n) (hh : n ≤ 1708) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3331
  · exact from_witness (by decide) good_13 pr_3329
  · exact from_witness (by decide) good_13 pr_3331
  · exact from_witness (by decide) good_53 pr_3253
  · exact from_witness (by decide) good_7 pr_3347
  · exact from_witness (by decide) good_17 pr_3329
  · exact from_witness (by decide) good_11 pr_3343
  · exact from_witness (by decide) good_619 pr_2129
  · exact from_witness (by decide) good_11 pr_3347
  · exact from_witness (by decide) good_839 pr_1693
  · exact from_witness (by decide) good_13 pr_3347
  · exact from_witness (by decide) good_7 pr_3361
  · exact from_witness (by decide) good_17 pr_3343
  · exact from_witness (by decide) good_61 pr_3257
  · exact from_witness (by decide) good_11 pr_3359
  · exact from_witness (by decide) good_11 pr_3361
  · exact from_witness (by decide) good_13 pr_3359
  · exact from_witness (by decide) good_13 pr_3361
  · exact from_witness (by decide) good_41 pr_3307
  · exact from_witness (by decide) good_619 pr_2153
  · exact from_witness (by decide) good_11 pr_3371
  · exact from_witness (by decide) good_11 pr_3373
  · exact from_witness (by decide) good_13 pr_3371
  · exact from_witness (by decide) good_13 pr_3373
  · exact from_witness (by decide) good_41 pr_3319
  · exact from_witness (by decide) good_7 pr_3389
  · exact from_witness (by decide) good_7 pr_3391
  · exact from_witness (by decide) good_17 pr_3373
  · exact from_witness (by decide) good_433 pr_2543
  · exact from_witness (by decide) good_11 pr_3389
  · exact from_witness (by decide) good_11 pr_3391
  · exact from_witness (by decide) good_13 pr_3389

private theorem rows_1709 (n : ℕ) (hl : 1709 ≤ n) (hh : n ≤ 1740) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_3391
  · exact from_witness (by decide) good_233 pr_2953
  · exact from_witness (by decide) good_7 pr_3407
  · exact from_witness (by decide) good_17 pr_3389
  · exact from_witness (by decide) good_17 pr_3391
  · exact from_witness (by decide) good_7 pr_3413
  · exact from_witness (by decide) good_11 pr_3407
  · exact from_witness (by decide) good_197 pr_3037
  · exact from_witness (by decide) good_13 pr_3407
  · exact from_witness (by decide) good_11 pr_3413
  · exact from_witness (by decide) good_233 pr_2971
  · exact from_witness (by decide) good_13 pr_3413
  · exact from_witness (by decide) good_17 pr_3407
  · exact from_witness (by decide) good_41 pr_3361
  · exact from_witness (by decide) good_61 pr_3323
  · exact from_witness (by decide) good_7 pr_3433
  · exact from_witness (by decide) good_53 pr_3343
  · exact from_witness (by decide) good_61 pr_3329
  · exact from_witness (by decide) good_61 pr_3331
  · exact from_witness (by decide) good_11 pr_3433
  · exact from_witness (by decide) good_433 pr_2591
  · exact from_witness (by decide) good_13 pr_3433
  · exact from_witness (by decide) good_197 pr_3067
  · exact from_witness (by decide) good_7 pr_3449
  · exact from_witness (by decide) good_61 pr_3343
  · exact from_witness (by decide) good_17 pr_3433
  · exact from_witness (by decide) good_61 pr_3347
  · exact from_witness (by decide) good_11 pr_3449
  · exact from_witness (by decide) good_41 pr_3391
  · exact from_witness (by decide) good_13 pr_3449
  · exact from_witness (by decide) good_7 pr_3463
  · exact from_witness (by decide) good_11 pr_3457

private theorem rows_1741 (n : ℕ) (hl : 1741 ≤ n) (hh : n ≤ 1772) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_3467
  · exact from_witness (by decide) good_11 pr_3461
  · exact from_witness (by decide) good_11 pr_3463
  · exact from_witness (by decide) good_13 pr_3461
  · exact from_witness (by decide) good_11 pr_3467
  · exact from_witness (by decide) good_11 pr_3469
  · exact from_witness (by decide) good_13 pr_3467
  · exact from_witness (by decide) good_13 pr_3469
  · exact from_witness (by decide) good_17 pr_3463
  · exact from_witness (by decide) good_433 pr_2633
  · exact from_witness (by decide) good_17 pr_3467
  · exact from_witness (by decide) good_17 pr_3469
  · exact from_witness (by decide) good_7 pr_3491
  · exact from_witness (by decide) good_233 pr_3041
  · exact from_witness (by decide) good_839 pr_1831
  · exact from_witness (by decide) good_61 pr_3389
  · exact from_witness (by decide) good_11 pr_3491
  · exact from_witness (by decide) good_233 pr_3049
  · exact from_witness (by decide) good_13 pr_3491
  · exact from_witness (by decide) good_619 pr_2281
  · exact from_witness (by decide) good_11 pr_3499
  · exact from_witness (by decide) good_97 pr_3329
  · exact from_witness (by decide) good_13 pr_3499
  · exact from_witness (by decide) good_233 pr_3061
  · exact from_witness (by decide) good_61 pr_3407
  · exact from_witness (by decide) good_7 pr_3517
  · exact from_witness (by decide) good_11 pr_3511
  · exact from_witness (by decide) good_61 pr_3413
  · exact from_witness (by decide) good_13 pr_3511
  · exact from_witness (by decide) good_11 pr_3517
  · exact from_witness (by decide) good_7 pr_3527
  · exact from_witness (by decide) good_13 pr_3517

private theorem rows_1773 (n : ℕ) (hl : 1773 ≤ n) (hh : n ≤ 1804) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_3511
  · exact from_witness (by decide) good_7 pr_3533
  · exact from_witness (by decide) good_11 pr_3527
  · exact from_witness (by decide) good_11 pr_3529
  · exact from_witness (by decide) good_13 pr_3527
  · exact from_witness (by decide) good_11 pr_3533
  · exact from_witness (by decide) good_197 pr_3163
  · exact from_witness (by decide) good_13 pr_3533
  · exact from_witness (by decide) good_11 pr_3539
  · exact from_witness (by decide) good_11 pr_3541
  · exact from_witness (by decide) good_13 pr_3539
  · exact from_witness (by decide) good_13 pr_3541
  · exact from_witness (by decide) good_11 pr_3547
  · exact from_witness (by decide) good_7 pr_3557
  · exact from_witness (by decide) good_13 pr_3547
  · exact from_witness (by decide) good_17 pr_3541
  · exact from_witness (by decide) good_619 pr_2339
  · exact from_witness (by decide) good_11 pr_3557
  · exact from_witness (by decide) good_11 pr_3559
  · exact from_witness (by decide) good_13 pr_3557
  · exact from_witness (by decide) good_13 pr_3559
  · exact from_witness (by decide) good_233 pr_3121
  · exact from_witness (by decide) good_61 pr_3467
  · exact from_witness (by decide) good_17 pr_3557
  · exact from_witness (by decide) good_11 pr_3571
  · exact from_witness (by decide) good_7 pr_3581
  · exact from_witness (by decide) good_13 pr_3571
  · exact from_witness (by decide) good_41 pr_3517
  · exact from_witness (by decide) good_97 pr_3407
  · exact from_witness (by decide) good_11 pr_3581
  · exact from_witness (by decide) good_11 pr_3583
  · exact from_witness (by decide) good_13 pr_3581

private theorem rows_1805 (n : ℕ) (hl : 1805 ≤ n) (hh : n ≤ 1836) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_3583
  · exact from_witness (by decide) good_41 pr_3529
  · exact from_witness (by decide) good_61 pr_3491
  · exact from_witness (by decide) good_11 pr_3593
  · exact from_witness (by decide) good_17 pr_3583
  · exact from_witness (by decide) good_13 pr_3593
  · exact from_witness (by decide) good_7 pr_3607
  · exact from_witness (by decide) good_41 pr_3541
  · exact from_witness (by decide) good_151 pr_3323
  · exact from_witness (by decide) good_7 pr_3613
  · exact from_witness (by decide) good_11 pr_3607
  · exact from_witness (by decide) good_7 pr_3617
  · exact from_witness (by decide) good_13 pr_3607
  · exact from_witness (by decide) good_11 pr_3613
  · exact from_witness (by decide) good_7 pr_3623
  · exact from_witness (by decide) good_11 pr_3617
  · exact from_witness (by decide) good_17 pr_3607
  · exact from_witness (by decide) good_13 pr_3617
  · exact from_witness (by decide) good_11 pr_3623
  · exact from_witness (by decide) good_17 pr_3613
  · exact from_witness (by decide) good_13 pr_3623
  · exact from_witness (by decide) good_7 pr_3637
  · exact from_witness (by decide) good_11 pr_3631
  · exact from_witness (by decide) good_61 pr_3533
  · exact from_witness (by decide) good_13 pr_3631
  · exact from_witness (by decide) good_11 pr_3637
  · exact from_witness (by decide) good_61 pr_3539
  · exact from_witness (by decide) good_13 pr_3637
  · exact from_witness (by decide) good_11 pr_3643
  · exact from_witness (by decide) good_433 pr_2801
  · exact from_witness (by decide) good_13 pr_3643
  · exact from_witness (by decide) good_17 pr_3637

private theorem rows_1837 (n : ℕ) (hl : 1837 ≤ n) (hh : n ≤ 1868) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_3659
  · exact from_witness (by decide) good_233 pr_3209
  · exact from_witness (by decide) good_17 pr_3643
  · exact from_witness (by decide) good_61 pr_3557
  · exact from_witness (by decide) good_11 pr_3659
  · exact from_witness (by decide) good_233 pr_3217
  · exact from_witness (by decide) good_13 pr_3659
  · exact from_witness (by decide) good_7 pr_3673
  · exact from_witness (by decide) good_41 pr_3607
  · exact from_witness (by decide) good_7 pr_3677
  · exact from_witness (by decide) good_11 pr_3671
  · exact from_witness (by decide) good_11 pr_3673
  · exact from_witness (by decide) good_13 pr_3671
  · exact from_witness (by decide) good_11 pr_3677
  · exact from_witness (by decide) good_197 pr_3307
  · exact from_witness (by decide) good_13 pr_3677
  · exact from_witness (by decide) good_7 pr_3691
  · exact from_witness (by decide) good_17 pr_3673
  · exact from_witness (by decide) good_151 pr_3407
  · exact from_witness (by decide) good_7 pr_3697
  · exact from_witness (by decide) good_11 pr_3691
  · exact from_witness (by decide) good_7 pr_3701
  · exact from_witness (by decide) good_13 pr_3691
  · exact from_witness (by decide) good_11 pr_3697
  · exact from_witness (by decide) good_97 pr_3527
  · exact from_witness (by decide) good_11 pr_3701
  · exact from_witness (by decide) good_17 pr_3691
  · exact from_witness (by decide) good_13 pr_3701
  · exact from_witness (by decide) good_61 pr_3607
  · exact from_witness (by decide) good_11 pr_3709
  · exact from_witness (by decide) good_7 pr_3719
  · exact from_witness (by decide) good_13 pr_3709

private theorem rows_1869 (n : ℕ) (hl : 1869 ≤ n) (hh : n ≤ 1900) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_233 pr_3271
  · exact from_witness (by decide) good_61 pr_3617
  · exact from_witness (by decide) good_11 pr_3719
  · exact from_witness (by decide) good_17 pr_3709
  · exact from_witness (by decide) good_13 pr_3719
  · exact from_witness (by decide) good_7 pr_3733
  · exact from_witness (by decide) good_11 pr_3727
  · exact from_witness (by decide) good_97 pr_3557
  · exact from_witness (by decide) good_13 pr_3727
  · exact from_witness (by decide) good_11 pr_3733
  · exact from_witness (by decide) good_457 pr_2843
  · exact from_witness (by decide) good_13 pr_3733
  · exact from_witness (by decide) good_11 pr_3739
  · exact from_witness (by decide) good_151 pr_3461
  · exact from_witness (by decide) good_13 pr_3739
  · exact from_witness (by decide) good_17 pr_3733
  · exact from_witness (by decide) good_619 pr_2531
  · exact from_witness (by decide) good_151 pr_3469
  · exact from_witness (by decide) good_17 pr_3739
  · exact from_witness (by decide) good_7 pr_3761
  · exact from_witness (by decide) good_619 pr_2539
  · exact from_witness (by decide) good_233 pr_3313
  · exact from_witness (by decide) good_7 pr_3767
  · exact from_witness (by decide) good_11 pr_3761
  · exact from_witness (by decide) good_233 pr_3319
  · exact from_witness (by decide) good_13 pr_3761
  · exact from_witness (by decide) good_11 pr_3767
  · exact from_witness (by decide) good_11 pr_3769
  · exact from_witness (by decide) good_13 pr_3767
  · exact from_witness (by decide) good_13 pr_3769
  · exact from_witness (by decide) good_233 pr_3331
  · exact from_witness (by decide) good_61 pr_3677

private theorem rows_1901 (n : ℕ) (hl : 1901 ≤ n) (hh : n ≤ 1932) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3779
  · exact from_witness (by decide) good_17 pr_3769
  · exact from_witness (by decide) good_13 pr_3779
  · exact from_witness (by decide) good_7 pr_3793
  · exact from_witness (by decide) good_233 pr_3343
  · exact from_witness (by decide) good_7 pr_3797
  · exact from_witness (by decide) good_17 pr_3779
  · exact from_witness (by decide) good_11 pr_3793
  · exact from_witness (by decide) good_7 pr_3803
  · exact from_witness (by decide) good_11 pr_3797
  · exact from_witness (by decide) good_41 pr_3739
  · exact from_witness (by decide) good_13 pr_3797
  · exact from_witness (by decide) good_11 pr_3803
  · exact from_witness (by decide) good_17 pr_3793
  · exact from_witness (by decide) good_13 pr_3803
  · exact from_witness (by decide) good_17 pr_3797
  · exact from_witness (by decide) good_53 pr_3727
  · exact from_witness (by decide) good_7 pr_3821
  · exact from_witness (by decide) good_7 pr_3823
  · exact from_witness (by decide) good_233 pr_3373
  · exact from_witness (by decide) good_61 pr_3719
  · exact from_witness (by decide) good_11 pr_3821
  · exact from_witness (by decide) good_11 pr_3823
  · exact from_witness (by decide) good_13 pr_3821
  · exact from_witness (by decide) good_13 pr_3823
  · exact from_witness (by decide) good_41 pr_3769
  · exact from_witness (by decide) good_97 pr_3659
  · exact from_witness (by decide) good_11 pr_3833
  · exact from_witness (by decide) good_17 pr_3823
  · exact from_witness (by decide) good_13 pr_3833
  · exact from_witness (by decide) good_7 pr_3847
  · exact from_witness (by decide) good_197 pr_3469

private theorem rows_1933 (n : ℕ) (hl : 1933 ≤ n) (hh : n ≤ 1964) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_3851
  · exact from_witness (by decide) good_7 pr_3853
  · exact from_witness (by decide) good_11 pr_3847
  · exact from_witness (by decide) good_619 pr_2633
  · exact from_witness (by decide) good_11 pr_3851
  · exact from_witness (by decide) good_11 pr_3853
  · exact from_witness (by decide) good_13 pr_3851
  · exact from_witness (by decide) good_13 pr_3853
  · exact from_witness (by decide) good_17 pr_3847
  · exact from_witness (by decide) good_61 pr_3761
  · exact from_witness (by decide) good_11 pr_3863
  · exact from_witness (by decide) good_17 pr_3853
  · exact from_witness (by decide) good_13 pr_3863
  · exact from_witness (by decide) good_7 pr_3877
  · exact from_witness (by decide) good_197 pr_3499
  · exact from_witness (by decide) good_7 pr_3881
  · exact from_witness (by decide) good_17 pr_3863
  · exact from_witness (by decide) good_11 pr_3877
  · exact from_witness (by decide) good_61 pr_3779
  · exact from_witness (by decide) good_11 pr_3881
  · exact from_witness (by decide) good_41 pr_3823
  · exact from_witness (by decide) good_13 pr_3881
  · exact from_witness (by decide) good_619 pr_2671
  · exact from_witness (by decide) good_11 pr_3889
  · exact from_witness (by decide) good_97 pr_3719
  · exact from_witness (by decide) good_13 pr_3889
  · exact from_witness (by decide) good_839 pr_2239
  · exact from_witness (by decide) good_61 pr_3797
  · exact from_witness (by decide) good_7 pr_3907
  · exact from_witness (by decide) good_17 pr_3889
  · exact from_witness (by decide) good_7 pr_3911
  · exact from_witness (by decide) good_233 pr_3461

private theorem rows_1965 (n : ℕ) (hl : 1965 ≤ n) (hh : n ≤ 1996) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_3907
  · exact from_witness (by decide) good_7 pr_3917
  · exact from_witness (by decide) good_11 pr_3911
  · exact from_witness (by decide) good_233 pr_3469
  · exact from_witness (by decide) good_13 pr_3911
  · exact from_witness (by decide) good_11 pr_3917
  · exact from_witness (by decide) good_11 pr_3919
  · exact from_witness (by decide) good_13 pr_3917
  · exact from_witness (by decide) good_11 pr_3923
  · exact from_witness (by decide) good_839 pr_2269
  · exact from_witness (by decide) good_13 pr_3923
  · exact from_witness (by decide) good_11 pr_3929
  · exact from_witness (by decide) good_11 pr_3931
  · exact from_witness (by decide) good_13 pr_3929
  · exact from_witness (by decide) good_13 pr_3931
  · exact from_witness (by decide) good_41 pr_3877
  · exact from_witness (by decide) good_7 pr_3947
  · exact from_witness (by decide) good_17 pr_3929
  · exact from_witness (by decide) good_11 pr_3943
  · exact from_witness (by decide) good_619 pr_2729
  · exact from_witness (by decide) good_11 pr_3947
  · exact from_witness (by decide) good_41 pr_3889
  · exact from_witness (by decide) good_13 pr_3947
  · exact from_witness (by decide) good_61 pr_3853
  · exact from_witness (by decide) good_17 pr_3943
  · exact from_witness (by decide) good_619 pr_2741
  · exact from_witness (by decide) good_7 pr_3967
  · exact from_witness (by decide) good_233 pr_3517
  · exact from_witness (by decide) good_61 pr_3863
  · exact from_witness (by decide) good_619 pr_2749
  · exact from_witness (by decide) good_11 pr_3967
  · exact from_witness (by decide) good_619 pr_2753

private theorem rows_1997 (n : ℕ) (hl : 1997 ≤ n) (hh : n ≤ 2028) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_3967
  · exact from_witness (by decide) good_233 pr_3529
  · exact from_witness (by decide) good_97 pr_3803
  · exact from_witness (by decide) good_61 pr_3877
  · exact from_witness (by decide) good_17 pr_3967
  · exact from_witness (by decide) good_7 pr_3989
  · exact from_witness (by decide) good_233 pr_3539
  · exact from_witness (by decide) good_233 pr_3541
  · exact from_witness (by decide) good_541 pr_2927
  · exact from_witness (by decide) good_11 pr_3989
  · exact from_witness (by decide) good_233 pr_3547
  · exact from_witness (by decide) good_13 pr_3989
  · exact from_witness (by decide) good_7 pr_4003
  · exact from_witness (by decide) good_839 pr_2341
  · exact from_witness (by decide) good_7 pr_4007
  · exact from_witness (by decide) good_11 pr_4001
  · exact from_witness (by decide) good_11 pr_4003
  · exact from_witness (by decide) good_13 pr_4001
  · exact from_witness (by decide) good_11 pr_4007
  · exact from_witness (by decide) good_197 pr_3637
  · exact from_witness (by decide) good_13 pr_4007
  · exact from_witness (by decide) good_11 pr_4013
  · exact from_witness (by decide) good_17 pr_4003
  · exact from_witness (by decide) good_13 pr_4013
  · exact from_witness (by decide) good_11 pr_4019
  · exact from_witness (by decide) good_11 pr_4021
  · exact from_witness (by decide) good_13 pr_4019
  · exact from_witness (by decide) good_13 pr_4021
  · exact from_witness (by decide) good_11 pr_4027
  · exact from_witness (by decide) good_61 pr_3929
  · exact from_witness (by decide) good_13 pr_4027
  · exact from_witness (by decide) good_17 pr_4021

private theorem rows_2029 (n : ℕ) (hl : 2029 ≤ n) (hh : n ≤ 2060) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_619 pr_2819
  · exact from_witness (by decide) good_233 pr_3593
  · exact from_witness (by decide) good_17 pr_4027
  · exact from_witness (by decide) good_7 pr_4049
  · exact from_witness (by decide) good_7 pr_4051
  · exact from_witness (by decide) good_197 pr_3673
  · exact from_witness (by decide) good_61 pr_3947
  · exact from_witness (by decide) good_11 pr_4049
  · exact from_witness (by decide) good_11 pr_4051
  · exact from_witness (by decide) good_13 pr_4049
  · exact from_witness (by decide) good_13 pr_4051
  · exact from_witness (by decide) good_11 pr_4057
  · exact from_witness (by decide) good_619 pr_2843
  · exact from_witness (by decide) good_13 pr_4057
  · exact from_witness (by decide) good_17 pr_4051
  · exact from_witness (by decide) good_7 pr_4073
  · exact from_witness (by decide) good_61 pr_3967
  · exact from_witness (by decide) good_17 pr_4057
  · exact from_witness (by decide) good_7 pr_4079
  · exact from_witness (by decide) good_11 pr_4073
  · exact from_witness (by decide) good_233 pr_3631
  · exact from_witness (by decide) good_13 pr_4073
  · exact from_witness (by decide) good_11 pr_4079
  · exact from_witness (by decide) good_233 pr_3637
  · exact from_witness (by decide) good_13 pr_4079
  · exact from_witness (by decide) good_7 pr_4093
  · exact from_witness (by decide) good_233 pr_3643
  · exact from_witness (by decide) good_61 pr_3989
  · exact from_witness (by decide) good_11 pr_4091
  · exact from_witness (by decide) good_11 pr_4093
  · exact from_witness (by decide) good_13 pr_4091
  · exact from_witness (by decide) good_13 pr_4093

private theorem rows_2061 (n : ℕ) (hl : 2061 ≤ n) (hh : n ≤ 2092) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_4099
  · exact from_witness (by decide) good_61 pr_4001
  · exact from_witness (by decide) good_13 pr_4099
  · exact from_witness (by decide) good_17 pr_4093
  · exact from_witness (by decide) good_61 pr_4007
  · exact from_witness (by decide) good_41 pr_4049
  · exact from_witness (by decide) good_11 pr_4111
  · exact from_witness (by decide) good_61 pr_4013
  · exact from_witness (by decide) good_13 pr_4111
  · exact from_witness (by decide) good_233 pr_3673
  · exact from_witness (by decide) good_7 pr_4127
  · exact from_witness (by decide) good_7 pr_4129
  · exact from_witness (by decide) good_17 pr_4111
  · exact from_witness (by decide) good_7 pr_4133
  · exact from_witness (by decide) good_11 pr_4127
  · exact from_witness (by decide) good_11 pr_4129
  · exact from_witness (by decide) good_13 pr_4127
  · exact from_witness (by decide) good_11 pr_4133
  · exact from_witness (by decide) good_233 pr_3691
  · exact from_witness (by decide) good_13 pr_4133
  · exact from_witness (by decide) good_11 pr_4139
  · exact from_witness (by decide) good_17 pr_4129
  · exact from_witness (by decide) good_13 pr_4139
  · exact from_witness (by decide) good_7 pr_4153
  · exact from_witness (by decide) good_929 pr_2311
  · exact from_witness (by decide) good_7 pr_4157
  · exact from_witness (by decide) good_7 pr_4159
  · exact from_witness (by decide) good_11 pr_4153
  · exact from_witness (by decide) good_619 pr_2939
  · exact from_witness (by decide) good_11 pr_4157
  · exact from_witness (by decide) good_11 pr_4159
  · exact from_witness (by decide) good_13 pr_4157

private theorem rows_2093 (n : ℕ) (hl : 2093 ≤ n) (hh : n ≤ 2124) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_4159
  · exact from_witness (by decide) good_17 pr_4153
  · exact from_witness (by decide) good_433 pr_3323
  · exact from_witness (by decide) good_7 pr_4177
  · exact from_witness (by decide) good_17 pr_4159
  · exact from_witness (by decide) good_61 pr_4073
  · exact from_witness (by decide) good_197 pr_3803
  · exact from_witness (by decide) good_11 pr_4177
  · exact from_witness (by decide) good_61 pr_4079
  · exact from_witness (by decide) good_13 pr_4177
  · exact from_witness (by decide) good_233 pr_3739
  · exact from_witness (by decide) good_619 pr_2969
  · exact from_witness (by decide) good_41 pr_4127
  · exact from_witness (by decide) good_17 pr_4177
  · exact from_witness (by decide) good_61 pr_4091
  · exact from_witness (by decide) good_7 pr_4201
  · exact from_witness (by decide) good_197 pr_3823
  · exact from_witness (by decide) good_151 pr_3917
  · exact from_witness (by decide) good_61 pr_4099
  · exact from_witness (by decide) good_11 pr_4201
  · exact from_witness (by decide) good_7 pr_4211
  · exact from_witness (by decide) good_13 pr_4201
  · exact from_witness (by decide) good_839 pr_2551
  · exact from_witness (by decide) good_7 pr_4217
  · exact from_witness (by decide) good_11 pr_4211
  · exact from_witness (by decide) good_17 pr_4201
  · exact from_witness (by decide) good_13 pr_4211
  · exact from_witness (by decide) good_11 pr_4217
  · exact from_witness (by decide) good_11 pr_4219
  · exact from_witness (by decide) good_13 pr_4217
  · exact from_witness (by decide) good_13 pr_4219
  · exact from_witness (by decide) good_197 pr_3853

private theorem rows_2125 (n : ℕ) (hl : 2125 ≤ n) (hh : n ≤ 2156) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_4127
  · exact from_witness (by decide) good_11 pr_4229
  · exact from_witness (by decide) good_11 pr_4231
  · exact from_witness (by decide) good_13 pr_4229
  · exact from_witness (by decide) good_13 pr_4231
  · exact from_witness (by decide) good_233 pr_3793
  · exact from_witness (by decide) good_61 pr_4139
  · exact from_witness (by decide) good_11 pr_4241
  · exact from_witness (by decide) good_11 pr_4243
  · exact from_witness (by decide) good_13 pr_4241
  · exact from_witness (by decide) good_13 pr_4243
  · exact from_witness (by decide) good_197 pr_3877
  · exact from_witness (by decide) good_7 pr_4259
  · exact from_witness (by decide) good_11 pr_4253
  · exact from_witness (by decide) good_17 pr_4243
  · exact from_witness (by decide) good_13 pr_4253
  · exact from_witness (by decide) good_11 pr_4259
  · exact from_witness (by decide) good_11 pr_4261
  · exact from_witness (by decide) good_13 pr_4259
  · exact from_witness (by decide) good_13 pr_4261
  · exact from_witness (by decide) good_233 pr_3823
  · exact from_witness (by decide) good_151 pr_3989
  · exact from_witness (by decide) good_11 pr_4271
  · exact from_witness (by decide) good_11 pr_4273
  · exact from_witness (by decide) good_13 pr_4271
  · exact from_witness (by decide) good_13 pr_4273
  · exact from_witness (by decide) good_41 pr_4219
  · exact from_witness (by decide) good_7 pr_4289
  · exact from_witness (by decide) good_11 pr_4283
  · exact from_witness (by decide) good_17 pr_4273
  · exact from_witness (by decide) good_13 pr_4283
  · exact from_witness (by decide) good_11 pr_4289

private theorem rows_2157 (n : ℕ) (hl : 2157 ≤ n) (hh : n ≤ 2188) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_233 pr_3847
  · exact from_witness (by decide) good_13 pr_4289
  · exact from_witness (by decide) good_17 pr_4283
  · exact from_witness (by decide) good_11 pr_4297
  · exact from_witness (by decide) good_619 pr_3083
  · exact from_witness (by decide) good_13 pr_4297
  · exact from_witness (by decide) good_41 pr_4243
  · exact from_witness (by decide) good_619 pr_3089
  · exact from_witness (by decide) good_233 pr_3863
  · exact from_witness (by decide) good_17 pr_4297
  · exact from_witness (by decide) good_61 pr_4211
  · exact from_witness (by decide) good_41 pr_4253
  · exact from_witness (by decide) good_197 pr_3943
  · exact from_witness (by decide) good_61 pr_4217
  · exact from_witness (by decide) good_7 pr_4327
  · exact from_witness (by decide) good_233 pr_3877
  · exact from_witness (by decide) good_37 pr_4271
  · exact from_witness (by decide) good_233 pr_3881
  · exact from_witness (by decide) good_11 pr_4327
  · exact from_witness (by decide) good_7 pr_4337
  · exact from_witness (by decide) good_13 pr_4327
  · exact from_witness (by decide) good_233 pr_3889
  · exact from_witness (by decide) good_619 pr_3119
  · exact from_witness (by decide) good_11 pr_4337
  · exact from_witness (by decide) good_11 pr_4339
  · exact from_witness (by decide) good_13 pr_4337
  · exact from_witness (by decide) good_13 pr_4339
  · exact from_witness (by decide) good_53 pr_4261
  · exact from_witness (by decide) good_181 pr_4007
  · exact from_witness (by decide) good_11 pr_4349
  · exact from_witness (by decide) good_17 pr_4339
  · exact from_witness (by decide) good_13 pr_4349

private theorem rows_2189 (n : ℕ) (hl : 2189 ≤ n) (hh : n ≤ 2220) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_4363
  · exact from_witness (by decide) good_11 pr_4357
  · exact from_witness (by decide) good_61 pr_4259
  · exact from_witness (by decide) good_13 pr_4357
  · exact from_witness (by decide) good_11 pr_4363
  · exact from_witness (by decide) good_7 pr_4373
  · exact from_witness (by decide) good_13 pr_4363
  · exact from_witness (by decide) good_17 pr_4357
  · exact from_witness (by decide) good_61 pr_4271
  · exact from_witness (by decide) good_11 pr_4373
  · exact from_witness (by decide) good_17 pr_4363
  · exact from_witness (by decide) good_13 pr_4373
  · exact from_witness (by decide) good_619 pr_3163
  · exact from_witness (by decide) good_53 pr_4297
  · exact from_witness (by decide) good_7 pr_4391
  · exact from_witness (by decide) good_17 pr_4373
  · exact from_witness (by decide) good_233 pr_3943
  · exact from_witness (by decide) good_7 pr_4397
  · exact from_witness (by decide) good_11 pr_4391
  · exact from_witness (by decide) good_197 pr_4021
  · exact from_witness (by decide) good_13 pr_4391
  · exact from_witness (by decide) good_11 pr_4397
  · exact from_witness (by decide) good_41 pr_4339
  · exact from_witness (by decide) good_13 pr_4397
  · exact from_witness (by decide) good_17 pr_4391
  · exact from_witness (by decide) good_839 pr_2749
  · exact from_witness (by decide) good_619 pr_3191
  · exact from_witness (by decide) good_11 pr_4409
  · exact from_witness (by decide) good_233 pr_3967
  · exact from_witness (by decide) good_13 pr_4409
  · exact from_witness (by decide) good_7 pr_4423
  · exact from_witness (by decide) good_41 pr_4357

private theorem rows_2221 (n : ℕ) (hl : 2221 ≤ n) (hh : n ≤ 2252) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_619 pr_3203
  · exact from_witness (by decide) good_11 pr_4421
  · exact from_witness (by decide) good_11 pr_4423
  · exact from_witness (by decide) good_13 pr_4421
  · exact from_witness (by decide) good_13 pr_4423
  · exact from_witness (by decide) good_197 pr_4057
  · exact from_witness (by decide) good_97 pr_4259
  · exact from_witness (by decide) good_7 pr_4441
  · exact from_witness (by decide) good_17 pr_4423
  · exact from_witness (by decide) good_61 pr_4337
  · exact from_witness (by decide) good_7 pr_4447
  · exact from_witness (by decide) good_11 pr_4441
  · exact from_witness (by decide) good_7 pr_4451
  · exact from_witness (by decide) good_13 pr_4441
  · exact from_witness (by decide) good_11 pr_4447
  · exact from_witness (by decide) good_7 pr_4457
  · exact from_witness (by decide) good_11 pr_4451
  · exact from_witness (by decide) good_17 pr_4441
  · exact from_witness (by decide) good_13 pr_4451
  · exact from_witness (by decide) good_11 pr_4457
  · exact from_witness (by decide) good_17 pr_4447
  · exact from_witness (by decide) good_13 pr_4457
  · exact from_witness (by decide) good_11 pr_4463
  · exact from_witness (by decide) good_233 pr_4021
  · exact from_witness (by decide) good_13 pr_4463
  · exact from_witness (by decide) good_17 pr_4457
  · exact from_witness (by decide) good_233 pr_4027
  · exact from_witness (by decide) good_7 pr_4481
  · exact from_witness (by decide) good_7 pr_4483
  · exact from_witness (by decide) good_593 pr_3313
  · exact from_witness (by decide) good_181 pr_4139
  · exact from_witness (by decide) good_11 pr_4481

private theorem rows_2253 (n : ℕ) (hl : 2253 ≤ n) (hh : n ≤ 2284) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_4483
  · exact from_witness (by decide) good_13 pr_4481
  · exact from_witness (by decide) good_13 pr_4483
  · exact from_witness (by decide) good_839 pr_2833
  · exact from_witness (by decide) good_61 pr_4391
  · exact from_witness (by decide) good_11 pr_4493
  · exact from_witness (by decide) good_17 pr_4483
  · exact from_witness (by decide) good_13 pr_4493
  · exact from_witness (by decide) good_7 pr_4507
  · exact from_witness (by decide) good_233 pr_4057
  · exact from_witness (by decide) good_433 pr_3659
  · exact from_witness (by decide) good_7 pr_4513
  · exact from_witness (by decide) good_11 pr_4507
  · exact from_witness (by decide) good_7 pr_4517
  · exact from_witness (by decide) good_13 pr_4507
  · exact from_witness (by decide) good_11 pr_4513
  · exact from_witness (by decide) good_7 pr_4523
  · exact from_witness (by decide) good_11 pr_4517
  · exact from_witness (by decide) good_11 pr_4519
  · exact from_witness (by decide) good_13 pr_4517
  · exact from_witness (by decide) good_11 pr_4523
  · exact from_witness (by decide) good_17 pr_4513
  · exact from_witness (by decide) good_13 pr_4523
  · exact from_witness (by decide) good_17 pr_4517
  · exact from_witness (by decide) good_17 pr_4519
  · exact from_witness (by decide) good_151 pr_4253
  · exact from_witness (by decide) good_17 pr_4523
  · exact from_witness (by decide) good_233 pr_4093
  · exact from_witness (by decide) good_7 pr_4547
  · exact from_witness (by decide) good_7 pr_4549
  · exact from_witness (by decide) good_233 pr_4099
  · exact from_witness (by decide) good_619 pr_3329

private theorem rows_2285 (n : ℕ) (hl : 2285 ≤ n) (hh : n ≤ 2316) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_4547
  · exact from_witness (by decide) good_11 pr_4549
  · exact from_witness (by decide) good_13 pr_4547
  · exact from_witness (by decide) good_13 pr_4549
  · exact from_witness (by decide) good_233 pr_4111
  · exact from_witness (by decide) good_61 pr_4457
  · exact from_witness (by decide) good_7 pr_4567
  · exact from_witness (by decide) good_11 pr_4561
  · exact from_witness (by decide) good_61 pr_4463
  · exact from_witness (by decide) good_13 pr_4561
  · exact from_witness (by decide) good_11 pr_4567
  · exact from_witness (by decide) good_97 pr_4397
  · exact from_witness (by decide) good_13 pr_4567
  · exact from_witness (by decide) good_17 pr_4561
  · exact from_witness (by decide) good_7 pr_4583
  · exact from_witness (by decide) good_233 pr_4133
  · exact from_witness (by decide) good_17 pr_4567
  · exact from_witness (by decide) good_61 pr_4481
  · exact from_witness (by decide) good_11 pr_4583
  · exact from_witness (by decide) good_227 pr_4153
  · exact from_witness (by decide) good_13 pr_4583
  · exact from_witness (by decide) good_7 pr_4597
  · exact from_witness (by decide) good_11 pr_4591
  · exact from_witness (by decide) good_61 pr_4493
  · exact from_witness (by decide) good_13 pr_4591
  · exact from_witness (by decide) good_11 pr_4597
  · exact from_witness (by decide) good_181 pr_4259
  · exact from_witness (by decide) good_13 pr_4597
  · exact from_witness (by decide) good_11 pr_4603
  · exact from_witness (by decide) good_619 pr_3389
  · exact from_witness (by decide) good_13 pr_4603
  · exact from_witness (by decide) good_17 pr_4597

private theorem rows_2317 (n : ℕ) (hl : 2317 ≤ n) (hh : n ≤ 2348) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_433 pr_3767
  · exact from_witness (by decide) good_7 pr_4621
  · exact from_witness (by decide) good_17 pr_4603
  · exact from_witness (by decide) good_61 pr_4517
  · exact from_witness (by decide) good_61 pr_4519
  · exact from_witness (by decide) good_11 pr_4621
  · exact from_witness (by decide) good_61 pr_4523
  · exact from_witness (by decide) good_13 pr_4621
  · exact from_witness (by decide) good_41 pr_4567
  · exact from_witness (by decide) good_7 pr_4637
  · exact from_witness (by decide) good_7 pr_4639
  · exact from_witness (by decide) good_17 pr_4621
  · exact from_witness (by decide) good_7 pr_4643
  · exact from_witness (by decide) good_11 pr_4637
  · exact from_witness (by decide) good_11 pr_4639
  · exact from_witness (by decide) good_13 pr_4637
  · exact from_witness (by decide) good_11 pr_4643
  · exact from_witness (by decide) good_233 pr_4201
  · exact from_witness (by decide) good_13 pr_4643
  · exact from_witness (by decide) good_11 pr_4649
  · exact from_witness (by decide) good_11 pr_4651
  · exact from_witness (by decide) good_13 pr_4649
  · exact from_witness (by decide) good_13 pr_4651
  · exact from_witness (by decide) good_11 pr_4657
  · exact from_witness (by decide) good_457 pr_3767
  · exact from_witness (by decide) good_13 pr_4657
  · exact from_witness (by decide) good_11 pr_4663
  · exact from_witness (by decide) good_7 pr_4673
  · exact from_witness (by decide) good_13 pr_4663
  · exact from_witness (by decide) good_17 pr_4657
  · exact from_witness (by decide) good_7 pr_4679
  · exact from_witness (by decide) good_11 pr_4673

private theorem rows_2349 (n : ℕ) (hl : 2349 ≤ n) (hh : n ≤ 2380) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_4663
  · exact from_witness (by decide) good_13 pr_4673
  · exact from_witness (by decide) good_11 pr_4679
  · exact from_witness (by decide) good_41 pr_4621
  · exact from_witness (by decide) good_13 pr_4679
  · exact from_witness (by decide) good_17 pr_4673
  · exact from_witness (by decide) good_233 pr_4243
  · exact from_witness (by decide) good_97 pr_4517
  · exact from_witness (by decide) good_11 pr_4691
  · exact from_witness (by decide) good_839 pr_3037
  · exact from_witness (by decide) good_13 pr_4691
  · exact from_witness (by decide) good_61 pr_4597
  · exact from_witness (by decide) good_41 pr_4639
  · exact from_witness (by decide) good_151 pr_4421
  · exact from_witness (by decide) good_11 pr_4703
  · exact from_witness (by decide) good_233 pr_4261
  · exact from_witness (by decide) good_13 pr_4703
  · exact from_witness (by decide) good_41 pr_4649
  · exact from_witness (by decide) good_41 pr_4651
  · exact from_witness (by decide) good_7 pr_4721
  · exact from_witness (by decide) good_7 pr_4723
  · exact from_witness (by decide) good_233 pr_4273
  · exact from_witness (by decide) good_97 pr_4547
  · exact from_witness (by decide) good_11 pr_4721
  · exact from_witness (by decide) good_11 pr_4723
  · exact from_witness (by decide) good_13 pr_4721
  · exact from_witness (by decide) good_13 pr_4723
  · exact from_witness (by decide) good_11 pr_4729
  · exact from_witness (by decide) good_151 pr_4451
  · exact from_witness (by decide) good_11 pr_4733
  · exact from_witness (by decide) good_17 pr_4723
  · exact from_witness (by decide) good_13 pr_4733

private theorem rows_2381 (n : ℕ) (hl : 2381 ≤ n) (hh : n ≤ 2412) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_4639
  · exact from_witness (by decide) good_17 pr_4729
  · exact from_witness (by decide) good_7 pr_4751
  · exact from_witness (by decide) good_17 pr_4733
  · exact from_witness (by decide) good_53 pr_4663
  · exact from_witness (by decide) good_61 pr_4649
  · exact from_witness (by decide) good_11 pr_4751
  · exact from_witness (by decide) good_929 pr_2917
  · exact from_witness (by decide) good_13 pr_4751
  · exact from_witness (by decide) good_61 pr_4657
  · exact from_witness (by decide) good_11 pr_4759
  · exact from_witness (by decide) good_151 pr_4481
  · exact from_witness (by decide) good_13 pr_4759
  · exact from_witness (by decide) good_839 pr_3109
  · exact from_witness (by decide) good_433 pr_3923
  · exact from_witness (by decide) good_197 pr_4397
  · exact from_witness (by decide) good_17 pr_4759
  · exact from_witness (by decide) good_61 pr_4673
  · exact from_witness (by decide) good_7 pr_4783
  · exact from_witness (by decide) good_839 pr_3121
  · exact from_witness (by decide) good_7 pr_4787
  · exact from_witness (by decide) good_7 pr_4789
  · exact from_witness (by decide) good_11 pr_4783
  · exact from_witness (by decide) good_7 pr_4793
  · exact from_witness (by decide) good_11 pr_4787
  · exact from_witness (by decide) good_11 pr_4789
  · exact from_witness (by decide) good_13 pr_4787
  · exact from_witness (by decide) good_11 pr_4793
  · exact from_witness (by decide) good_17 pr_4783
  · exact from_witness (by decide) good_13 pr_4793
  · exact from_witness (by decide) good_11 pr_4799
  · exact from_witness (by decide) good_11 pr_4801

private theorem rows_2413 (n : ℕ) (hl : 2413 ≤ n) (hh : n ≤ 2444) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_4799
  · exact from_witness (by decide) good_13 pr_4801
  · exact from_witness (by decide) good_233 pr_4363
  · exact from_witness (by decide) good_7 pr_4817
  · exact from_witness (by decide) good_17 pr_4799
  · exact from_witness (by decide) good_11 pr_4813
  · exact from_witness (by decide) good_97 pr_4643
  · exact from_witness (by decide) good_11 pr_4817
  · exact from_witness (by decide) good_41 pr_4759
  · exact from_witness (by decide) good_13 pr_4817
  · exact from_witness (by decide) good_7 pr_4831
  · exact from_witness (by decide) good_17 pr_4813
  · exact from_witness (by decide) good_151 pr_4547
  · exact from_witness (by decide) good_17 pr_4817
  · exact from_witness (by decide) good_11 pr_4831
  · exact from_witness (by decide) good_61 pr_4733
  · exact from_witness (by decide) good_13 pr_4831
  · exact from_witness (by decide) good_839 pr_3181
  · exact from_witness (by decide) good_619 pr_3623
  · exact from_witness (by decide) good_233 pr_4397
  · exact from_witness (by decide) good_17 pr_4831
  · exact from_witness (by decide) good_97 pr_4673
  · exact from_witness (by decide) good_41 pr_4787
  · exact from_witness (by decide) good_41 pr_4789
  · exact from_witness (by decide) good_61 pr_4751
  · exact from_witness (by decide) good_7 pr_4861
  · exact from_witness (by decide) good_197 pr_4483
  · exact from_witness (by decide) good_433 pr_4013
  · exact from_witness (by decide) good_61 pr_4759
  · exact from_witness (by decide) good_11 pr_4861
  · exact from_witness (by decide) good_7 pr_4871
  · exact from_witness (by decide) good_13 pr_4861

private theorem rows_2445 (n : ℕ) (hl : 2445 ≤ n) (hh : n ≤ 2476) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_233 pr_4423
  · exact from_witness (by decide) good_7 pr_4877
  · exact from_witness (by decide) good_11 pr_4871
  · exact from_witness (by decide) good_17 pr_4861
  · exact from_witness (by decide) good_13 pr_4871
  · exact from_witness (by decide) good_11 pr_4877
  · exact from_witness (by decide) good_197 pr_4507
  · exact from_witness (by decide) good_13 pr_4877
  · exact from_witness (by decide) good_17 pr_4871
  · exact from_witness (by decide) good_233 pr_4441
  · exact from_witness (by decide) good_61 pr_4787
  · exact from_witness (by decide) good_11 pr_4889
  · exact from_witness (by decide) good_233 pr_4447
  · exact from_witness (by decide) good_13 pr_4889
  · exact from_witness (by decide) good_7 pr_4903
  · exact from_witness (by decide) good_53 pr_4813
  · exact from_witness (by decide) good_61 pr_4799
  · exact from_witness (by decide) good_7 pr_4909
  · exact from_witness (by decide) good_11 pr_4903
  · exact from_witness (by decide) good_97 pr_4733
  · exact from_witness (by decide) good_13 pr_4903
  · exact from_witness (by decide) good_11 pr_4909
  · exact from_witness (by decide) good_7 pr_4919
  · exact from_witness (by decide) good_13 pr_4909
  · exact from_witness (by decide) good_17 pr_4903
  · exact from_witness (by decide) good_61 pr_4817
  · exact from_witness (by decide) good_11 pr_4919
  · exact from_witness (by decide) good_17 pr_4909
  · exact from_witness (by decide) good_13 pr_4919
  · exact from_witness (by decide) good_7 pr_4933
  · exact from_witness (by decide) good_233 pr_4483
  · exact from_witness (by decide) good_7 pr_4937

private theorem rows_2477 (n : ℕ) (hl : 2477 ≤ n) (hh : n ≤ 2508) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_4931
  · exact from_witness (by decide) good_11 pr_4933
  · exact from_witness (by decide) good_13 pr_4931
  · exact from_witness (by decide) good_11 pr_4937
  · exact from_witness (by decide) good_197 pr_4567
  · exact from_witness (by decide) good_13 pr_4937
  · exact from_witness (by decide) good_11 pr_4943
  · exact from_witness (by decide) good_17 pr_4933
  · exact from_witness (by decide) good_13 pr_4943
  · exact from_witness (by decide) good_7 pr_4957
  · exact from_witness (by decide) good_11 pr_4951
  · exact from_witness (by decide) good_151 pr_4673
  · exact from_witness (by decide) good_13 pr_4951
  · exact from_witness (by decide) good_11 pr_4957
  · exact from_witness (by decide) good_7 pr_4967
  · exact from_witness (by decide) good_13 pr_4957
  · exact from_witness (by decide) good_17 pr_4951
  · exact from_witness (by decide) good_7 pr_4973
  · exact from_witness (by decide) good_11 pr_4967
  · exact from_witness (by decide) good_11 pr_4969
  · exact from_witness (by decide) good_13 pr_4967
  · exact from_witness (by decide) good_11 pr_4973
  · exact from_witness (by decide) good_197 pr_4603
  · exact from_witness (by decide) good_13 pr_4973
  · exact from_witness (by decide) good_7 pr_4987
  · exact from_witness (by decide) good_17 pr_4969
  · exact from_witness (by decide) good_619 pr_3767
  · exact from_witness (by decide) good_7 pr_4993
  · exact from_witness (by decide) good_11 pr_4987
  · exact from_witness (by decide) good_61 pr_4889
  · exact from_witness (by decide) good_13 pr_4987
  · exact from_witness (by decide) good_11 pr_4993

private theorem rows_2509 (n : ℕ) (hl : 2509 ≤ n) (hh : n ≤ 2540) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_5003
  · exact from_witness (by decide) good_13 pr_4993
  · exact from_witness (by decide) good_11 pr_4999
  · exact from_witness (by decide) good_7 pr_5009
  · exact from_witness (by decide) good_11 pr_5003
  · exact from_witness (by decide) good_17 pr_4993
  · exact from_witness (by decide) good_13 pr_5003
  · exact from_witness (by decide) good_11 pr_5009
  · exact from_witness (by decide) good_11 pr_5011
  · exact from_witness (by decide) good_13 pr_5009
  · exact from_witness (by decide) good_13 pr_5011
  · exact from_witness (by decide) good_41 pr_4957
  · exact from_witness (by decide) good_61 pr_4919
  · exact from_witness (by decide) good_11 pr_5021
  · exact from_witness (by decide) good_11 pr_5023
  · exact from_witness (by decide) good_13 pr_5021
  · exact from_witness (by decide) good_13 pr_5023
  · exact from_witness (by decide) good_41 pr_4969
  · exact from_witness (by decide) good_7 pr_5039
  · exact from_witness (by decide) good_17 pr_5021
  · exact from_witness (by decide) good_17 pr_5023
  · exact from_witness (by decide) good_61 pr_4937
  · exact from_witness (by decide) good_11 pr_5039
  · exact from_witness (by decide) good_233 pr_4597
  · exact from_witness (by decide) good_13 pr_5039
  · exact from_witness (by decide) good_197 pr_4673
  · exact from_witness (by decide) good_233 pr_4603
  · exact from_witness (by decide) good_619 pr_3833
  · exact from_witness (by decide) good_11 pr_5051
  · exact from_witness (by decide) good_41 pr_4993
  · exact from_witness (by decide) good_13 pr_5051
  · exact from_witness (by decide) good_61 pr_4957

private theorem rows_2541 (n : ℕ) (hl : 2541 ≤ n) (hh : n ≤ 2572) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_5059
  · exact from_witness (by decide) good_97 pr_4889
  · exact from_witness (by decide) good_13 pr_5059
  · exact from_witness (by decide) good_233 pr_4621
  · exact from_witness (by decide) good_61 pr_4967
  · exact from_witness (by decide) good_7 pr_5077
  · exact from_witness (by decide) good_17 pr_5059
  · exact from_witness (by decide) good_7 pr_5081
  · exact from_witness (by decide) good_197 pr_4703
  · exact from_witness (by decide) good_11 pr_5077
  · exact from_witness (by decide) good_7 pr_5087
  · exact from_witness (by decide) good_11 pr_5081
  · exact from_witness (by decide) good_233 pr_4639
  · exact from_witness (by decide) good_13 pr_5081
  · exact from_witness (by decide) good_11 pr_5087
  · exact from_witness (by decide) good_17 pr_5077
  · exact from_witness (by decide) good_13 pr_5087
  · exact from_witness (by decide) good_7 pr_5101
  · exact from_witness (by decide) good_233 pr_4651
  · exact from_witness (by decide) good_619 pr_3881
  · exact from_witness (by decide) good_11 pr_5099
  · exact from_witness (by decide) good_11 pr_5101
  · exact from_witness (by decide) good_13 pr_5099
  · exact from_witness (by decide) good_13 pr_5101
  · exact from_witness (by decide) good_11 pr_5107
  · exact from_witness (by decide) good_61 pr_5009
  · exact from_witness (by decide) good_13 pr_5107
  · exact from_witness (by decide) good_11 pr_5113
  · exact from_witness (by decide) good_97 pr_4943
  · exact from_witness (by decide) good_13 pr_5113
  · exact from_witness (by decide) good_11 pr_5119
  · exact from_witness (by decide) good_61 pr_5021

private theorem rows_2573 (n : ℕ) (hl : 2573 ≤ n) (hh : n ≤ 2604) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_13 pr_5119
  · exact from_witness (by decide) good_17 pr_5113
  · exact from_witness (by decide) good_619 pr_3911
  · exact from_witness (by decide) good_97 pr_4957
  · exact from_witness (by decide) good_17 pr_5119
  · exact from_witness (by decide) good_619 pr_3917
  · exact from_witness (by decide) good_233 pr_4691
  · exact from_witness (by decide) good_41 pr_5077
  · exact from_witness (by decide) good_7 pr_5147
  · exact from_witness (by decide) good_41 pr_5081
  · exact from_witness (by decide) good_53 pr_5059
  · exact from_witness (by decide) good_7 pr_5153
  · exact from_witness (by decide) good_11 pr_5147
  · exact from_witness (by decide) good_929 pr_3313
  · exact from_witness (by decide) good_13 pr_5147
  · exact from_witness (by decide) good_11 pr_5153
  · exact from_witness (by decide) good_197 pr_4783
  · exact from_witness (by decide) good_13 pr_5153
  · exact from_witness (by decide) good_7 pr_5167
  · exact from_witness (by decide) good_41 pr_5101
  · exact from_witness (by decide) good_7 pr_5171
  · exact from_witness (by decide) good_17 pr_5153
  · exact from_witness (by decide) good_11 pr_5167
  · exact from_witness (by decide) good_151 pr_4889
  · exact from_witness (by decide) good_11 pr_5171
  · exact from_witness (by decide) good_233 pr_4729
  · exact from_witness (by decide) good_13 pr_5171
  · exact from_witness (by decide) good_61 pr_5077
  · exact from_witness (by decide) good_11 pr_5179
  · exact from_witness (by decide) good_7 pr_5189
  · exact from_witness (by decide) good_13 pr_5179
  · exact from_witness (by decide) good_197 pr_4813

private theorem rows_2605 (n : ℕ) (hl : 2605 ≤ n) (hh : n ≤ 2636) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_5087
  · exact from_witness (by decide) good_11 pr_5189
  · exact from_witness (by decide) good_17 pr_5179
  · exact from_witness (by decide) good_13 pr_5189
  · exact from_witness (by decide) good_233 pr_4751
  · exact from_witness (by decide) good_11 pr_5197
  · exact from_witness (by decide) good_61 pr_5099
  · exact from_witness (by decide) good_13 pr_5197
  · exact from_witness (by decide) good_233 pr_4759
  · exact from_witness (by decide) good_619 pr_3989
  · exact from_witness (by decide) good_61 pr_5107
  · exact from_witness (by decide) good_11 pr_5209
  · exact from_witness (by decide) good_97 pr_5039
  · exact from_witness (by decide) good_13 pr_5209
  · exact from_witness (by decide) good_839 pr_3559
  · exact from_witness (by decide) good_619 pr_4001
  · exact from_witness (by decide) good_7 pr_5227
  · exact from_witness (by decide) good_17 pr_5209
  · exact from_witness (by decide) good_7 pr_5231
  · exact from_witness (by decide) good_7 pr_5233
  · exact from_witness (by decide) good_11 pr_5227
  · exact from_witness (by decide) good_7 pr_5237
  · exact from_witness (by decide) good_11 pr_5231
  · exact from_witness (by decide) good_11 pr_5233
  · exact from_witness (by decide) good_13 pr_5231
  · exact from_witness (by decide) good_11 pr_5237
  · exact from_witness (by decide) good_17 pr_5227
  · exact from_witness (by decide) good_13 pr_5237
  · exact from_witness (by decide) good_17 pr_5231
  · exact from_witness (by decide) good_17 pr_5233
  · exact from_witness (by decide) good_61 pr_5147
  · exact from_witness (by decide) good_17 pr_5237

private theorem rows_2637 (n : ℕ) (hl : 2637 ≤ n) (hh : n ≤ 2668) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_53 pr_5167
  · exact from_witness (by decide) good_7 pr_5261
  · exact from_witness (by decide) good_53 pr_5171
  · exact from_witness (by decide) good_233 pr_4813
  · exact from_witness (by decide) good_97 pr_5087
  · exact from_witness (by decide) good_11 pr_5261
  · exact from_witness (by decide) good_53 pr_5179
  · exact from_witness (by decide) good_13 pr_5261
  · exact from_witness (by decide) good_61 pr_5167
  · exact from_witness (by decide) good_41 pr_5209
  · exact from_witness (by decide) good_7 pr_5279
  · exact from_witness (by decide) good_11 pr_5273
  · exact from_witness (by decide) good_233 pr_4831
  · exact from_witness (by decide) good_13 pr_5273
  · exact from_witness (by decide) good_11 pr_5279
  · exact from_witness (by decide) good_11 pr_5281
  · exact from_witness (by decide) good_13 pr_5279
  · exact from_witness (by decide) good_13 pr_5281
  · exact from_witness (by decide) good_41 pr_5227
  · exact from_witness (by decide) good_7 pr_5297
  · exact from_witness (by decide) good_17 pr_5279
  · exact from_witness (by decide) good_17 pr_5281
  · exact from_witness (by decide) good_7 pr_5303
  · exact from_witness (by decide) good_11 pr_5297
  · exact from_witness (by decide) good_839 pr_3643
  · exact from_witness (by decide) good_13 pr_5297
  · exact from_witness (by decide) good_11 pr_5303
  · exact from_witness (by decide) good_233 pr_4861
  · exact from_witness (by decide) good_13 pr_5303
  · exact from_witness (by decide) good_11 pr_5309
  · exact from_witness (by decide) good_53 pr_5227
  · exact from_witness (by decide) good_13 pr_5309

private theorem rows_2669 (n : ℕ) (hl : 2669 ≤ n) (hh : n ≤ 2700) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_5323
  · exact from_witness (by decide) good_53 pr_5233
  · exact from_witness (by decide) good_97 pr_5147
  · exact from_witness (by decide) good_17 pr_5309
  · exact from_witness (by decide) good_11 pr_5323
  · exact from_witness (by decide) good_7 pr_5333
  · exact from_witness (by decide) good_13 pr_5323
  · exact from_witness (by decide) good_197 pr_4957
  · exact from_witness (by decide) good_61 pr_5231
  · exact from_witness (by decide) good_11 pr_5333
  · exact from_witness (by decide) good_17 pr_5323
  · exact from_witness (by decide) good_13 pr_5333
  · exact from_witness (by decide) good_7 pr_5347
  · exact from_witness (by decide) good_41 pr_5281
  · exact from_witness (by decide) good_7 pr_5351
  · exact from_witness (by decide) good_17 pr_5333
  · exact from_witness (by decide) good_11 pr_5347
  · exact from_witness (by decide) good_619 pr_4133
  · exact from_witness (by decide) good_11 pr_5351
  · exact from_witness (by decide) good_233 pr_4909
  · exact from_witness (by decide) good_13 pr_5351
  · exact from_witness (by decide) good_41 pr_5297
  · exact from_witness (by decide) good_17 pr_5347
  · exact from_witness (by decide) good_61 pr_5261
  · exact from_witness (by decide) good_17 pr_5351
  · exact from_witness (by decide) good_197 pr_4993
  · exact from_witness (by decide) good_151 pr_5087
  · exact from_witness (by decide) good_41 pr_5309
  · exact from_witness (by decide) good_197 pr_4999
  · exact from_witness (by decide) good_7 pr_5381
  · exact from_witness (by decide) good_233 pr_4931
  · exact from_witness (by decide) good_233 pr_4933

private theorem rows_2701 (n : ℕ) (hl : 2701 ≤ n) (hh : n ≤ 2732) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_7 pr_5387
  · exact from_witness (by decide) good_11 pr_5381
  · exact from_witness (by decide) good_41 pr_5323
  · exact from_witness (by decide) good_13 pr_5381
  · exact from_witness (by decide) good_11 pr_5387
  · exact from_witness (by decide) good_839 pr_3733
  · exact from_witness (by decide) good_13 pr_5387
  · exact from_witness (by decide) good_11 pr_5393
  · exact from_witness (by decide) good_233 pr_4951
  · exact from_witness (by decide) good_13 pr_5393
  · exact from_witness (by decide) good_11 pr_5399
  · exact from_witness (by decide) good_233 pr_4957
  · exact from_witness (by decide) good_13 pr_5399
  · exact from_witness (by decide) good_7 pr_5413
  · exact from_witness (by decide) good_11 pr_5407
  · exact from_witness (by decide) good_7 pr_5417
  · exact from_witness (by decide) good_13 pr_5407
  · exact from_witness (by decide) good_11 pr_5413
  · exact from_witness (by decide) good_457 pr_4523
  · exact from_witness (by decide) good_11 pr_5417
  · exact from_witness (by decide) good_11 pr_5419
  · exact from_witness (by decide) good_13 pr_5417
  · exact from_witness (by decide) good_13 pr_5419
  · exact from_witness (by decide) good_17 pr_5413
  · exact from_witness (by decide) good_619 pr_4211
  · exact from_witness (by decide) good_7 pr_5437
  · exact from_witness (by decide) good_11 pr_5431
  · exact from_witness (by decide) good_7 pr_5441
  · exact from_witness (by decide) good_13 pr_5431
  · exact from_witness (by decide) good_11 pr_5437
  · exact from_witness (by decide) good_457 pr_4547
  · exact from_witness (by decide) good_11 pr_5441

private theorem rows_2733 (n : ℕ) (hl : 2733 ≤ n) (hh : n ≤ 2764) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_5443
  · exact from_witness (by decide) good_13 pr_5441
  · exact from_witness (by decide) good_13 pr_5443
  · exact from_witness (by decide) good_11 pr_5449
  · exact from_witness (by decide) good_61 pr_5351
  · exact from_witness (by decide) good_13 pr_5449
  · exact from_witness (by decide) good_17 pr_5443
  · exact from_witness (by decide) good_619 pr_4241
  · exact from_witness (by decide) good_41 pr_5399
  · exact from_witness (by decide) good_17 pr_5449
  · exact from_witness (by decide) good_7 pr_5471
  · exact from_witness (by decide) good_233 pr_5021
  · exact from_witness (by decide) good_233 pr_5023
  · exact from_witness (by decide) good_7 pr_5477
  · exact from_witness (by decide) good_11 pr_5471
  · exact from_witness (by decide) good_41 pr_5413
  · exact from_witness (by decide) good_13 pr_5471
  · exact from_witness (by decide) good_11 pr_5477
  · exact from_witness (by decide) good_11 pr_5479
  · exact from_witness (by decide) good_13 pr_5477
  · exact from_witness (by decide) good_11 pr_5483
  · exact from_witness (by decide) good_197 pr_5113
  · exact from_witness (by decide) good_13 pr_5483
  · exact from_witness (by decide) good_17 pr_5477
  · exact from_witness (by decide) good_17 pr_5479
  · exact from_witness (by decide) good_7 pr_5501
  · exact from_witness (by decide) good_7 pr_5503
  · exact from_witness (by decide) good_41 pr_5437
  · exact from_witness (by decide) good_7 pr_5507
  · exact from_witness (by decide) good_11 pr_5501
  · exact from_witness (by decide) good_11 pr_5503
  · exact from_witness (by decide) good_13 pr_5501

private theorem rows_2765 (n : ℕ) (hl : 2765 ≤ n) (hh : n ≤ 2796) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_5507
  · exact from_witness (by decide) good_41 pr_5449
  · exact from_witness (by decide) good_13 pr_5507
  · exact from_witness (by decide) good_7 pr_5521
  · exact from_witness (by decide) good_17 pr_5503
  · exact from_witness (by decide) good_61 pr_5417
  · exact from_witness (by decide) good_11 pr_5519
  · exact from_witness (by decide) good_11 pr_5521
  · exact from_witness (by decide) good_13 pr_5519
  · exact from_witness (by decide) good_13 pr_5521
  · exact from_witness (by decide) good_11 pr_5527
  · exact from_witness (by decide) good_457 pr_4637
  · exact from_witness (by decide) good_11 pr_5531
  · exact from_witness (by decide) good_17 pr_5521
  · exact from_witness (by decide) good_13 pr_5531
  · exact from_witness (by decide) good_61 pr_5437
  · exact from_witness (by decide) good_17 pr_5527
  · exact from_witness (by decide) good_61 pr_5441
  · exact from_witness (by decide) good_17 pr_5531
  · exact from_witness (by decide) good_233 pr_5101
  · exact from_witness (by decide) good_433 pr_4703
  · exact from_witness (by decide) good_7 pr_5557
  · exact from_witness (by decide) good_233 pr_5107
  · exact from_witness (by decide) good_619 pr_4337
  · exact from_witness (by decide) good_7 pr_5563
  · exact from_witness (by decide) good_11 pr_5557
  · exact from_witness (by decide) good_97 pr_5387
  · exact from_witness (by decide) good_13 pr_5557
  · exact from_witness (by decide) good_11 pr_5563
  · exact from_witness (by decide) good_7 pr_5573
  · exact from_witness (by decide) good_13 pr_5563
  · exact from_witness (by decide) good_11 pr_5569

private theorem rows_2797 (n : ℕ) (hl : 2797 ≤ n) (hh : n ≤ 2828) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_61 pr_5471
  · exact from_witness (by decide) good_11 pr_5573
  · exact from_witness (by decide) good_17 pr_5563
  · exact from_witness (by decide) good_13 pr_5573
  · exact from_witness (by decide) good_61 pr_5479
  · exact from_witness (by decide) good_11 pr_5581
  · exact from_witness (by decide) good_7 pr_5591
  · exact from_witness (by decide) good_13 pr_5581
  · exact from_witness (by decide) good_41 pr_5527
  · exact from_witness (by decide) good_619 pr_4373
  · exact from_witness (by decide) good_11 pr_5591
  · exact from_witness (by decide) good_17 pr_5581
  · exact from_witness (by decide) good_13 pr_5591
  · exact from_witness (by decide) good_233 pr_5153
  · exact from_witness (by decide) good_197 pr_5227
  · exact from_witness (by decide) good_61 pr_5501
  · exact from_witness (by decide) good_17 pr_5591
  · exact from_witness (by decide) good_197 pr_5233
  · exact from_witness (by decide) good_61 pr_5507
  · exact from_witness (by decide) good_197 pr_5237
  · exact from_witness (by decide) good_233 pr_5167
  · exact from_witness (by decide) good_619 pr_4397
  · exact from_witness (by decide) good_7 pr_5623
  · exact from_witness (by decide) good_41 pr_5557
  · exact from_witness (by decide) good_61 pr_5519
  · exact from_witness (by decide) good_61 pr_5521
  · exact from_witness (by decide) good_11 pr_5623
  · exact from_witness (by decide) good_619 pr_4409
  · exact from_witness (by decide) good_13 pr_5623
  · exact from_witness (by decide) good_41 pr_5569
  · exact from_witness (by decide) good_7 pr_5639
  · exact from_witness (by decide) good_7 pr_5641

private theorem rows_2829 (n : ℕ) (hl : 2829 ≤ n) (hh : n ≤ 2860) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_5623
  · exact from_witness (by decide) good_619 pr_4421
  · exact from_witness (by decide) good_11 pr_5639
  · exact from_witness (by decide) good_11 pr_5641
  · exact from_witness (by decide) good_13 pr_5639
  · exact from_witness (by decide) good_13 pr_5641
  · exact from_witness (by decide) good_11 pr_5647
  · exact from_witness (by decide) good_7 pr_5657
  · exact from_witness (by decide) good_11 pr_5651
  · exact from_witness (by decide) good_11 pr_5653
  · exact from_witness (by decide) good_13 pr_5651
  · exact from_witness (by decide) good_11 pr_5657
  · exact from_witness (by decide) good_11 pr_5659
  · exact from_witness (by decide) good_13 pr_5657
  · exact from_witness (by decide) good_13 pr_5659
  · exact from_witness (by decide) good_17 pr_5653
  · exact from_witness (by decide) good_619 pr_4451
  · exact from_witness (by decide) good_11 pr_5669
  · exact from_witness (by decide) good_17 pr_5659
  · exact from_witness (by decide) good_13 pr_5669
  · exact from_witness (by decide) good_7 pr_5683
  · exact from_witness (by decide) good_233 pr_5233
  · exact from_witness (by decide) good_619 pr_4463
  · exact from_witness (by decide) good_7 pr_5689
  · exact from_witness (by decide) good_11 pr_5683
  · exact from_witness (by decide) good_7 pr_5693
  · exact from_witness (by decide) good_13 pr_5683
  · exact from_witness (by decide) good_11 pr_5689
  · exact from_witness (by decide) good_61 pr_5591
  · exact from_witness (by decide) good_11 pr_5693
  · exact from_witness (by decide) good_17 pr_5683
  · exact from_witness (by decide) good_13 pr_5693

private theorem rows_2861 (n : ℕ) (hl : 2861 ≤ n) (hh : n ≤ 2892) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_41 pr_5639
  · exact from_witness (by decide) good_11 pr_5701
  · exact from_witness (by decide) good_7 pr_5711
  · exact from_witness (by decide) good_13 pr_5701
  · exact from_witness (by decide) good_41 pr_5647
  · exact from_witness (by decide) good_7 pr_5717
  · exact from_witness (by decide) good_11 pr_5711
  · exact from_witness (by decide) good_17 pr_5701
  · exact from_witness (by decide) good_13 pr_5711
  · exact from_witness (by decide) good_11 pr_5717
  · exact from_witness (by decide) good_41 pr_5659
  · exact from_witness (by decide) good_13 pr_5717
  · exact from_witness (by decide) good_17 pr_5711
  · exact from_witness (by decide) good_233 pr_5281
  · exact from_witness (by decide) good_181 pr_5387
  · exact from_witness (by decide) good_7 pr_5737
  · exact from_witness (by decide) good_53 pr_5647
  · exact from_witness (by decide) good_7 pr_5741
  · exact from_witness (by decide) good_7 pr_5743
  · exact from_witness (by decide) good_11 pr_5737
  · exact from_witness (by decide) good_61 pr_5639
  · exact from_witness (by decide) good_11 pr_5741
  · exact from_witness (by decide) good_11 pr_5743
  · exact from_witness (by decide) good_13 pr_5741
  · exact from_witness (by decide) good_13 pr_5743
  · exact from_witness (by decide) good_11 pr_5749
  · exact from_witness (by decide) good_61 pr_5651
  · exact from_witness (by decide) good_13 pr_5749
  · exact from_witness (by decide) good_17 pr_5743
  · exact from_witness (by decide) good_61 pr_5657
  · exact from_witness (by decide) good_61 pr_5659
  · exact from_witness (by decide) good_17 pr_5749

private theorem rows_2893 (n : ℕ) (hl : 2893 ≤ n) (hh : n ≤ 2924) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_619 pr_4547
  · exact from_witness (by decide) good_619 pr_4549
  · exact from_witness (by decide) good_233 pr_5323
  · exact from_witness (by decide) good_61 pr_5669
  · exact from_witness (by decide) good_7 pr_5779
  · exact from_witness (by decide) good_53 pr_5689
  · exact from_witness (by decide) good_7 pr_5783
  · exact from_witness (by decide) good_233 pr_5333
  · exact from_witness (by decide) good_11 pr_5779
  · exact from_witness (by decide) good_151 pr_5501
  · exact from_witness (by decide) good_11 pr_5783
  · exact from_witness (by decide) good_197 pr_5413
  · exact from_witness (by decide) good_13 pr_5783
  · exact from_witness (by decide) good_61 pr_5689
  · exact from_witness (by decide) good_11 pr_5791
  · exact from_witness (by decide) good_7 pr_5801
  · exact from_witness (by decide) good_13 pr_5791
  · exact from_witness (by decide) good_41 pr_5737
  · exact from_witness (by decide) good_7 pr_5807
  · exact from_witness (by decide) good_11 pr_5801
  · exact from_witness (by decide) good_17 pr_5791
  · exact from_witness (by decide) good_13 pr_5801
  · exact from_witness (by decide) good_11 pr_5807
  · exact from_witness (by decide) good_41 pr_5749
  · exact from_witness (by decide) good_13 pr_5807
  · exact from_witness (by decide) good_11 pr_5813
  · exact from_witness (by decide) good_197 pr_5443
  · exact from_witness (by decide) good_13 pr_5813
  · exact from_witness (by decide) good_7 pr_5827
  · exact from_witness (by decide) good_11 pr_5821
  · exact from_witness (by decide) good_97 pr_5651
  · exact from_witness (by decide) good_13 pr_5821

private theorem rows_2925 (n : ℕ) (hl : 2925 ≤ n) (hh : n ≤ 2956) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_11 pr_5827
  · exact from_witness (by decide) good_97 pr_5657
  · exact from_witness (by decide) good_13 pr_5827
  · exact from_witness (by decide) good_17 pr_5821
  · exact from_witness (by decide) good_7 pr_5843
  · exact from_witness (by decide) good_61 pr_5737
  · exact from_witness (by decide) good_11 pr_5839
  · exact from_witness (by decide) good_7 pr_5849
  · exact from_witness (by decide) good_11 pr_5843
  · exact from_witness (by decide) good_227 pr_5413
  · exact from_witness (by decide) good_13 pr_5843
  · exact from_witness (by decide) good_11 pr_5849
  · exact from_witness (by decide) good_11 pr_5851
  · exact from_witness (by decide) good_13 pr_5849
  · exact from_witness (by decide) good_13 pr_5851
  · exact from_witness (by decide) good_11 pr_5857
  · exact from_witness (by decide) good_7 pr_5867
  · exact from_witness (by decide) good_11 pr_5861
  · exact from_witness (by decide) good_17 pr_5851
  · exact from_witness (by decide) good_13 pr_5861
  · exact from_witness (by decide) good_11 pr_5867
  · exact from_witness (by decide) good_11 pr_5869
  · exact from_witness (by decide) good_13 pr_5867
  · exact from_witness (by decide) good_13 pr_5869
  · exact from_witness (by decide) good_233 pr_5431
  · exact from_witness (by decide) good_541 pr_4817
  · exact from_witness (by decide) good_11 pr_5879
  · exact from_witness (by decide) good_11 pr_5881
  · exact from_witness (by decide) good_13 pr_5879
  · exact from_witness (by decide) good_13 pr_5881
  · exact from_witness (by decide) good_233 pr_5443
  · exact from_witness (by decide) good_7 pr_5897

private theorem rows_2957 (n : ℕ) (hl : 2957 ≤ n) (hh : n ≤ 2988) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_17 pr_5879
  · exact from_witness (by decide) good_17 pr_5881
  · exact from_witness (by decide) good_7 pr_5903
  · exact from_witness (by decide) good_11 pr_5897
  · exact from_witness (by decide) good_41 pr_5839
  · exact from_witness (by decide) good_13 pr_5897
  · exact from_witness (by decide) good_11 pr_5903
  · exact from_witness (by decide) good_53 pr_5821
  · exact from_witness (by decide) good_13 pr_5903
  · exact from_witness (by decide) good_17 pr_5897
  · exact from_witness (by decide) good_41 pr_5851
  · exact from_witness (by decide) good_61 pr_5813
  · exact from_witness (by decide) good_7 pr_5923
  · exact from_witness (by decide) good_41 pr_5857
  · exact from_witness (by decide) good_7 pr_5927
  · exact from_witness (by decide) good_61 pr_5821
  · exact from_witness (by decide) good_11 pr_5923
  · exact from_witness (by decide) good_433 pr_5081
  · exact from_witness (by decide) good_11 pr_5927
  · exact from_witness (by decide) good_41 pr_5869
  · exact from_witness (by decide) good_13 pr_5927
  · exact from_witness (by decide) good_53 pr_5849
  · exact from_witness (by decide) good_17 pr_5923
  · exact from_witness (by decide) good_619 pr_4721
  · exact from_witness (by decide) good_11 pr_5939
  · exact from_witness (by decide) good_41 pr_5881
  · exact from_witness (by decide) good_13 pr_5939
  · exact from_witness (by decide) good_7 pr_5953
  · exact from_witness (by decide) good_233 pr_5503
  · exact from_witness (by decide) good_61 pr_5849
  · exact from_witness (by decide) good_17 pr_5939
  · exact from_witness (by decide) good_11 pr_5953

private theorem rows_2989 (n : ℕ) (hl : 2989 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) good_97 pr_5783
  · exact from_witness (by decide) good_13 pr_5953
  · exact from_witness (by decide) good_227 pr_5527
  · exact from_witness (by decide) good_61 pr_5861
  · exact from_witness (by decide) good_233 pr_5519
  · exact from_witness (by decide) good_17 pr_5953
  · exact from_witness (by decide) good_61 pr_5867
  · exact from_witness (by decide) good_61 pr_5869
  · exact from_witness (by decide) good_233 pr_5527
  · exact from_witness (by decide) good_7 pr_5981
  · exact from_witness (by decide) good_233 pr_5531
  · exact from_witness (by decide) good_593 pr_4813

private theorem group_13 (n : ℕ) (hl : 13 ≤ n) (hh : n ≤ 396) : 0 < a n := by
  by_cases h44 : n ≤ 44
  · exact rows_13 n (by omega) h44
  by_cases h76 : n ≤ 76
  · exact rows_45 n (by omega) h76
  by_cases h108 : n ≤ 108
  · exact rows_77 n (by omega) h108
  by_cases h140 : n ≤ 140
  · exact rows_109 n (by omega) h140
  by_cases h172 : n ≤ 172
  · exact rows_141 n (by omega) h172
  by_cases h204 : n ≤ 204
  · exact rows_173 n (by omega) h204
  by_cases h236 : n ≤ 236
  · exact rows_205 n (by omega) h236
  by_cases h268 : n ≤ 268
  · exact rows_237 n (by omega) h268
  by_cases h300 : n ≤ 300
  · exact rows_269 n (by omega) h300
  by_cases h332 : n ≤ 332
  · exact rows_301 n (by omega) h332
  by_cases h364 : n ≤ 364
  · exact rows_333 n (by omega) h364
  exact rows_365 n (by omega) hh

private theorem group_397 (n : ℕ) (hl : 397 ≤ n) (hh : n ≤ 780) : 0 < a n := by
  by_cases h428 : n ≤ 428
  · exact rows_397 n (by omega) h428
  by_cases h460 : n ≤ 460
  · exact rows_429 n (by omega) h460
  by_cases h492 : n ≤ 492
  · exact rows_461 n (by omega) h492
  by_cases h524 : n ≤ 524
  · exact rows_493 n (by omega) h524
  by_cases h556 : n ≤ 556
  · exact rows_525 n (by omega) h556
  by_cases h588 : n ≤ 588
  · exact rows_557 n (by omega) h588
  by_cases h620 : n ≤ 620
  · exact rows_589 n (by omega) h620
  by_cases h652 : n ≤ 652
  · exact rows_621 n (by omega) h652
  by_cases h684 : n ≤ 684
  · exact rows_653 n (by omega) h684
  by_cases h716 : n ≤ 716
  · exact rows_685 n (by omega) h716
  by_cases h748 : n ≤ 748
  · exact rows_717 n (by omega) h748
  exact rows_749 n (by omega) hh

private theorem group_781 (n : ℕ) (hl : 781 ≤ n) (hh : n ≤ 1164) : 0 < a n := by
  by_cases h812 : n ≤ 812
  · exact rows_781 n (by omega) h812
  by_cases h844 : n ≤ 844
  · exact rows_813 n (by omega) h844
  by_cases h876 : n ≤ 876
  · exact rows_845 n (by omega) h876
  by_cases h908 : n ≤ 908
  · exact rows_877 n (by omega) h908
  by_cases h940 : n ≤ 940
  · exact rows_909 n (by omega) h940
  by_cases h972 : n ≤ 972
  · exact rows_941 n (by omega) h972
  by_cases h1004 : n ≤ 1004
  · exact rows_973 n (by omega) h1004
  by_cases h1036 : n ≤ 1036
  · exact rows_1005 n (by omega) h1036
  by_cases h1068 : n ≤ 1068
  · exact rows_1037 n (by omega) h1068
  by_cases h1100 : n ≤ 1100
  · exact rows_1069 n (by omega) h1100
  by_cases h1132 : n ≤ 1132
  · exact rows_1101 n (by omega) h1132
  exact rows_1133 n (by omega) hh

private theorem group_1165 (n : ℕ) (hl : 1165 ≤ n) (hh : n ≤ 1548) : 0 < a n := by
  by_cases h1196 : n ≤ 1196
  · exact rows_1165 n (by omega) h1196
  by_cases h1228 : n ≤ 1228
  · exact rows_1197 n (by omega) h1228
  by_cases h1260 : n ≤ 1260
  · exact rows_1229 n (by omega) h1260
  by_cases h1292 : n ≤ 1292
  · exact rows_1261 n (by omega) h1292
  by_cases h1324 : n ≤ 1324
  · exact rows_1293 n (by omega) h1324
  by_cases h1356 : n ≤ 1356
  · exact rows_1325 n (by omega) h1356
  by_cases h1388 : n ≤ 1388
  · exact rows_1357 n (by omega) h1388
  by_cases h1420 : n ≤ 1420
  · exact rows_1389 n (by omega) h1420
  by_cases h1452 : n ≤ 1452
  · exact rows_1421 n (by omega) h1452
  by_cases h1484 : n ≤ 1484
  · exact rows_1453 n (by omega) h1484
  by_cases h1516 : n ≤ 1516
  · exact rows_1485 n (by omega) h1516
  exact rows_1517 n (by omega) hh

private theorem group_1549 (n : ℕ) (hl : 1549 ≤ n) (hh : n ≤ 1932) : 0 < a n := by
  by_cases h1580 : n ≤ 1580
  · exact rows_1549 n (by omega) h1580
  by_cases h1612 : n ≤ 1612
  · exact rows_1581 n (by omega) h1612
  by_cases h1644 : n ≤ 1644
  · exact rows_1613 n (by omega) h1644
  by_cases h1676 : n ≤ 1676
  · exact rows_1645 n (by omega) h1676
  by_cases h1708 : n ≤ 1708
  · exact rows_1677 n (by omega) h1708
  by_cases h1740 : n ≤ 1740
  · exact rows_1709 n (by omega) h1740
  by_cases h1772 : n ≤ 1772
  · exact rows_1741 n (by omega) h1772
  by_cases h1804 : n ≤ 1804
  · exact rows_1773 n (by omega) h1804
  by_cases h1836 : n ≤ 1836
  · exact rows_1805 n (by omega) h1836
  by_cases h1868 : n ≤ 1868
  · exact rows_1837 n (by omega) h1868
  by_cases h1900 : n ≤ 1900
  · exact rows_1869 n (by omega) h1900
  exact rows_1901 n (by omega) hh

private theorem group_1933 (n : ℕ) (hl : 1933 ≤ n) (hh : n ≤ 2316) : 0 < a n := by
  by_cases h1964 : n ≤ 1964
  · exact rows_1933 n (by omega) h1964
  by_cases h1996 : n ≤ 1996
  · exact rows_1965 n (by omega) h1996
  by_cases h2028 : n ≤ 2028
  · exact rows_1997 n (by omega) h2028
  by_cases h2060 : n ≤ 2060
  · exact rows_2029 n (by omega) h2060
  by_cases h2092 : n ≤ 2092
  · exact rows_2061 n (by omega) h2092
  by_cases h2124 : n ≤ 2124
  · exact rows_2093 n (by omega) h2124
  by_cases h2156 : n ≤ 2156
  · exact rows_2125 n (by omega) h2156
  by_cases h2188 : n ≤ 2188
  · exact rows_2157 n (by omega) h2188
  by_cases h2220 : n ≤ 2220
  · exact rows_2189 n (by omega) h2220
  by_cases h2252 : n ≤ 2252
  · exact rows_2221 n (by omega) h2252
  by_cases h2284 : n ≤ 2284
  · exact rows_2253 n (by omega) h2284
  exact rows_2285 n (by omega) hh

private theorem group_2317 (n : ℕ) (hl : 2317 ≤ n) (hh : n ≤ 2700) : 0 < a n := by
  by_cases h2348 : n ≤ 2348
  · exact rows_2317 n (by omega) h2348
  by_cases h2380 : n ≤ 2380
  · exact rows_2349 n (by omega) h2380
  by_cases h2412 : n ≤ 2412
  · exact rows_2381 n (by omega) h2412
  by_cases h2444 : n ≤ 2444
  · exact rows_2413 n (by omega) h2444
  by_cases h2476 : n ≤ 2476
  · exact rows_2445 n (by omega) h2476
  by_cases h2508 : n ≤ 2508
  · exact rows_2477 n (by omega) h2508
  by_cases h2540 : n ≤ 2540
  · exact rows_2509 n (by omega) h2540
  by_cases h2572 : n ≤ 2572
  · exact rows_2541 n (by omega) h2572
  by_cases h2604 : n ≤ 2604
  · exact rows_2573 n (by omega) h2604
  by_cases h2636 : n ≤ 2636
  · exact rows_2605 n (by omega) h2636
  by_cases h2668 : n ≤ 2668
  · exact rows_2637 n (by omega) h2668
  exact rows_2669 n (by omega) hh

private theorem group_2701 (n : ℕ) (hl : 2701 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases h2732 : n ≤ 2732
  · exact rows_2701 n (by omega) h2732
  by_cases h2764 : n ≤ 2764
  · exact rows_2733 n (by omega) h2764
  by_cases h2796 : n ≤ 2796
  · exact rows_2765 n (by omega) h2796
  by_cases h2828 : n ≤ 2828
  · exact rows_2797 n (by omega) h2828
  by_cases h2860 : n ≤ 2860
  · exact rows_2829 n (by omega) h2860
  by_cases h2892 : n ≤ 2892
  · exact rows_2861 n (by omega) h2892
  by_cases h2924 : n ≤ 2924
  · exact rows_2893 n (by omega) h2924
  by_cases h2956 : n ≤ 2956
  · exact rows_2925 n (by omega) h2956
  by_cases h2988 : n ≤ 2988
  · exact rows_2957 n (by omega) h2988
  exact rows_2989 n (by omega) hh

private theorem all_13 (n : ℕ) (hl : 13 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases h396 : n ≤ 396
  · exact group_13 n (by omega) h396
  by_cases h780 : n ≤ 780
  · exact group_397 n (by omega) h780
  by_cases h1164 : n ≤ 1164
  · exact group_781 n (by omega) h1164
  by_cases h1548 : n ≤ 1548
  · exact group_1165 n (by omega) h1548
  by_cases h1932 : n ≤ 1932
  · exact group_1549 n (by omega) h1932
  by_cases h2316 : n ≤ 2316
  · exact group_1933 n (by omega) h2316
  by_cases h2700 : n ≤ 2700
  · exact group_2317 n (by omega) h2700
  exact group_2701 n (by omega) hh

end OMA.S_oeis_a237168

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := by
  intro n hl hh
  exact OMA.S_oeis_a237168.all_13 n (by omega) hh
