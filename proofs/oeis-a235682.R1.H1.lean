import OMAReductions.R_oeis_a235682_R1

-- Step oeis-a235682.R1.H1: hypothesis H1 of reduction oeis-a235682.R1
-- Credit: @edward

open OMA.S_oeis_a235682

private lemma pos_a_of_mem {n k m : ℕ} (h : P n k m) : 0 < a n := by
  have hsub : {t : ℕ × ℕ | P n t.1 t.2} ⊆ ↑(Finset.range (n + 1) ×ˢ Finset.range (n + 1)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, P] at ht
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := (Finset.finite_toSet _).subset hsub
  exact Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem (a := (k, m)) h hfin)

private lemma count_p {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : n.Prime) :
    Nat.count Nat.Prime (n + 1) = c + 1 := by
  rw [Nat.count_succ, if_pos hp, hc]

private lemma count_np {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : ¬ n.Prime) :
    Nat.count Nat.Prime (n + 1) = c := by
  rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]

private lemma np_mul {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (heq : a * b = n) : ¬ n.Prime :=
  heq ▸ Nat.not_prime_mul (by omega) (by omega)

private lemma t_mul {a b c d e : ℕ} (hcop : Nat.Coprime a b) (ha : Nat.totient a = c)
    (hb : Nat.totient b = d) (hm : a * b = e) : Nat.totient e = c * d := by
  rw [← hm, Nat.totient_mul hcop, ha, hb]

private lemma t_ppow {p k v e : ℕ} (hp : p.Prime) (hk : 0 < k) (he : p ^ k = e)
    (hv : p ^ (k - 1) * (p - 1) = v) : Nat.totient e = v := by
  rw [← he, Nat.totient_prime_pow hp hk, hv]

private lemma pm2 : Nat.Prime 2 := by norm_num
private lemma pm3 : Nat.Prime 3 := by norm_num
private lemma pm5 : Nat.Prime 5 := by norm_num
private lemma pm7 : Nat.Prime 7 := by norm_num
private lemma pm11 : Nat.Prime 11 := by norm_num
private lemma pm13 : Nat.Prime 13 := by norm_num
private lemma pm17 : Nat.Prime 17 := by norm_num
private lemma pm19 : Nat.Prime 19 := by norm_num
private lemma pm23 : Nat.Prime 23 := by norm_num
private lemma pm29 : Nat.Prime 29 := by norm_num
private lemma pm31 : Nat.Prime 31 := by norm_num
private lemma pm37 : Nat.Prime 37 := by norm_num
private lemma pm41 : Nat.Prime 41 := by norm_num
private lemma pm43 : Nat.Prime 43 := by norm_num
private lemma pm47 : Nat.Prime 47 := by norm_num
private lemma pm53 : Nat.Prime 53 := by norm_num
private lemma pm59 : Nat.Prime 59 := by norm_num
private lemma pm61 : Nat.Prime 61 := by norm_num
private lemma pm67 : Nat.Prime 67 := by norm_num
private lemma pm71 : Nat.Prime 71 := by norm_num
private lemma pm73 : Nat.Prime 73 := by norm_num
private lemma pm79 : Nat.Prime 79 := by norm_num
private lemma pm83 : Nat.Prime 83 := by norm_num
private lemma pm89 : Nat.Prime 89 := by norm_num
private lemma pm97 : Nat.Prime 97 := by norm_num
private lemma pm101 : Nat.Prime 101 := by norm_num
private lemma pm103 : Nat.Prime 103 := by norm_num
private lemma pm107 : Nat.Prime 107 := by norm_num
private lemma pm109 : Nat.Prime 109 := by norm_num
private lemma pm113 : Nat.Prime 113 := by norm_num
private lemma pm127 : Nat.Prime 127 := by norm_num
private lemma pm131 : Nat.Prime 131 := by norm_num
private lemma pm137 : Nat.Prime 137 := by norm_num
private lemma pm139 : Nat.Prime 139 := by norm_num
private lemma pm149 : Nat.Prime 149 := by norm_num
private lemma pm151 : Nat.Prime 151 := by norm_num
private lemma pm157 : Nat.Prime 157 := by norm_num
private lemma pm163 : Nat.Prime 163 := by norm_num
private lemma pm167 : Nat.Prime 167 := by norm_num
private lemma pm173 : Nat.Prime 173 := by norm_num
private lemma pm179 : Nat.Prime 179 := by norm_num
private lemma pm181 : Nat.Prime 181 := by norm_num
private lemma pm191 : Nat.Prime 191 := by norm_num
private lemma pm193 : Nat.Prime 193 := by norm_num
private lemma pm197 : Nat.Prime 197 := by norm_num
private lemma pm199 : Nat.Prime 199 := by norm_num
private lemma pm211 : Nat.Prime 211 := by norm_num
private lemma pm223 : Nat.Prime 223 := by norm_num
private lemma pm227 : Nat.Prime 227 := by norm_num
private lemma pm229 : Nat.Prime 229 := by norm_num
private lemma pm233 : Nat.Prime 233 := by norm_num
private lemma pm239 : Nat.Prime 239 := by norm_num
private lemma pm241 : Nat.Prime 241 := by norm_num
private lemma pm251 : Nat.Prime 251 := by norm_num
private lemma pm257 : Nat.Prime 257 := by norm_num
private lemma pm263 : Nat.Prime 263 := by norm_num
private lemma pm269 : Nat.Prime 269 := by norm_num
private lemma pm271 : Nat.Prime 271 := by norm_num
private lemma pm277 : Nat.Prime 277 := by norm_num
private lemma pm281 : Nat.Prime 281 := by norm_num
private lemma pm283 : Nat.Prime 283 := by norm_num
private lemma pm293 : Nat.Prime 293 := by norm_num
private lemma pm307 : Nat.Prime 307 := by norm_num
private lemma pm311 : Nat.Prime 311 := by norm_num
private lemma pm313 : Nat.Prime 313 := by norm_num
private lemma pm317 : Nat.Prime 317 := by norm_num
private lemma pm331 : Nat.Prime 331 := by norm_num
private lemma pm337 : Nat.Prime 337 := by norm_num
private lemma pm347 : Nat.Prime 347 := by norm_num
private lemma pm349 : Nat.Prime 349 := by norm_num
private lemma pm353 : Nat.Prime 353 := by norm_num
private lemma pm359 : Nat.Prime 359 := by norm_num
private lemma pm367 : Nat.Prime 367 := by norm_num
private lemma pm373 : Nat.Prime 373 := by norm_num
private lemma pm379 : Nat.Prime 379 := by norm_num
private lemma pm383 : Nat.Prime 383 := by norm_num
private lemma pm389 : Nat.Prime 389 := by norm_num
private lemma pm397 : Nat.Prime 397 := by norm_num
private lemma pm401 : Nat.Prime 401 := by norm_num
private lemma pm409 : Nat.Prime 409 := by norm_num
private lemma pm419 : Nat.Prime 419 := by norm_num
private lemma pm421 : Nat.Prime 421 := by norm_num
private lemma pm431 : Nat.Prime 431 := by norm_num
private lemma pm433 : Nat.Prime 433 := by norm_num
private lemma pm439 : Nat.Prime 439 := by norm_num
private lemma pm443 : Nat.Prime 443 := by norm_num
private lemma pm449 : Nat.Prime 449 := by norm_num
private lemma pm457 : Nat.Prime 457 := by norm_num
private lemma pm461 : Nat.Prime 461 := by norm_num
private lemma pm463 : Nat.Prime 463 := by norm_num
private lemma pm467 : Nat.Prime 467 := by norm_num
private lemma pm479 : Nat.Prime 479 := by norm_num
private lemma pm487 : Nat.Prime 487 := by norm_num
private lemma pm491 : Nat.Prime 491 := by norm_num
private lemma pm499 : Nat.Prime 499 := by norm_num
private lemma pm503 : Nat.Prime 503 := by norm_num
private lemma pm509 : Nat.Prime 509 := by norm_num
private lemma pm521 : Nat.Prime 521 := by norm_num
private lemma pm523 : Nat.Prime 523 := by norm_num
private lemma pm541 : Nat.Prime 541 := by norm_num
private lemma pm547 : Nat.Prime 547 := by norm_num
private lemma pm557 : Nat.Prime 557 := by norm_num
private lemma pm563 : Nat.Prime 563 := by norm_num
private lemma pm569 : Nat.Prime 569 := by norm_num
private lemma pm571 : Nat.Prime 571 := by norm_num
private lemma pm577 : Nat.Prime 577 := by norm_num
private lemma pm587 : Nat.Prime 587 := by norm_num
private lemma pm593 : Nat.Prime 593 := by norm_num
private lemma pm599 : Nat.Prime 599 := by norm_num
private lemma pm601 : Nat.Prime 601 := by norm_num
private lemma pm607 : Nat.Prime 607 := by norm_num
private lemma pm613 : Nat.Prime 613 := by norm_num
private lemma pm617 : Nat.Prime 617 := by norm_num
private lemma pm619 : Nat.Prime 619 := by norm_num
private lemma pm631 : Nat.Prime 631 := by norm_num
private lemma pm641 : Nat.Prime 641 := by norm_num
private lemma pm643 : Nat.Prime 643 := by norm_num
private lemma pm647 : Nat.Prime 647 := by norm_num
private lemma pm653 : Nat.Prime 653 := by norm_num
private lemma pm659 : Nat.Prime 659 := by norm_num
private lemma pm661 : Nat.Prime 661 := by norm_num
private lemma pm673 : Nat.Prime 673 := by norm_num
private lemma pm677 : Nat.Prime 677 := by norm_num
private lemma pm683 : Nat.Prime 683 := by norm_num
private lemma pm691 : Nat.Prime 691 := by norm_num
private lemma pm701 : Nat.Prime 701 := by norm_num
private lemma pm709 : Nat.Prime 709 := by norm_num
private lemma pm719 : Nat.Prime 719 := by norm_num
private lemma pm727 : Nat.Prime 727 := by norm_num
private lemma pm733 : Nat.Prime 733 := by norm_num
private lemma pm739 : Nat.Prime 739 := by norm_num
private lemma pm743 : Nat.Prime 743 := by norm_num
private lemma pm751 : Nat.Prime 751 := by norm_num
private lemma pm757 : Nat.Prime 757 := by norm_num
private lemma pm761 : Nat.Prime 761 := by norm_num
private lemma pm769 : Nat.Prime 769 := by norm_num
private lemma pm773 : Nat.Prime 773 := by norm_num
private lemma pm787 : Nat.Prime 787 := by norm_num
private lemma pm797 : Nat.Prime 797 := by norm_num
private lemma pm809 : Nat.Prime 809 := by norm_num
private lemma pm811 : Nat.Prime 811 := by norm_num
private lemma pm821 : Nat.Prime 821 := by norm_num
private lemma pm823 : Nat.Prime 823 := by norm_num
private lemma pm827 : Nat.Prime 827 := by norm_num
private lemma pm829 : Nat.Prime 829 := by norm_num
private lemma pm839 : Nat.Prime 839 := by norm_num
private lemma pm853 : Nat.Prime 853 := by norm_num
private lemma pm857 : Nat.Prime 857 := by norm_num
private lemma pm859 : Nat.Prime 859 := by norm_num
private lemma pm863 : Nat.Prime 863 := by norm_num
private lemma pm877 : Nat.Prime 877 := by norm_num
private lemma pm881 : Nat.Prime 881 := by norm_num
private lemma pm883 : Nat.Prime 883 := by norm_num
private lemma pm887 : Nat.Prime 887 := by norm_num
private lemma pm907 : Nat.Prime 907 := by norm_num
private lemma pm911 : Nat.Prime 911 := by norm_num
private lemma pm919 : Nat.Prime 919 := by norm_num
private lemma pm929 : Nat.Prime 929 := by norm_num
private lemma pm937 : Nat.Prime 937 := by norm_num
private lemma pm941 : Nat.Prime 941 := by norm_num
private lemma pm947 : Nat.Prime 947 := by norm_num
private lemma pm953 : Nat.Prime 953 := by norm_num
private lemma pm967 : Nat.Prime 967 := by norm_num
private lemma pm971 : Nat.Prime 971 := by norm_num
private lemma pm977 : Nat.Prime 977 := by norm_num
private lemma pm983 : Nat.Prime 983 := by norm_num
private lemma pm991 : Nat.Prime 991 := by norm_num
private lemma pm997 : Nat.Prime 997 := by norm_num
private lemma pm1009 : Nat.Prime 1009 := by norm_num
private lemma pm1013 : Nat.Prime 1013 := by norm_num
private lemma pm1019 : Nat.Prime 1019 := by norm_num
private lemma pm1021 : Nat.Prime 1021 := by norm_num
private lemma pm1031 : Nat.Prime 1031 := by norm_num
private lemma pm1033 : Nat.Prime 1033 := by norm_num
private lemma pm1039 : Nat.Prime 1039 := by norm_num
private lemma pm1049 : Nat.Prime 1049 := by norm_num
private lemma pm1051 : Nat.Prime 1051 := by norm_num
private lemma pm1061 : Nat.Prime 1061 := by norm_num
private lemma pm1063 : Nat.Prime 1063 := by norm_num
private lemma pm1069 : Nat.Prime 1069 := by norm_num
private lemma pm1087 : Nat.Prime 1087 := by norm_num
private lemma pm1091 : Nat.Prime 1091 := by norm_num
private lemma pm1093 : Nat.Prime 1093 := by norm_num
private lemma pm1097 : Nat.Prime 1097 := by norm_num
private lemma pm1103 : Nat.Prime 1103 := by norm_num
private lemma pm1109 : Nat.Prime 1109 := by norm_num
private lemma pm1117 : Nat.Prime 1117 := by norm_num
private lemma pm1123 : Nat.Prime 1123 := by norm_num
private lemma pm1129 : Nat.Prime 1129 := by norm_num
private lemma pm1151 : Nat.Prime 1151 := by norm_num
private lemma pm1153 : Nat.Prime 1153 := by norm_num
private lemma pm1163 : Nat.Prime 1163 := by norm_num
private lemma pm1171 : Nat.Prime 1171 := by norm_num
private lemma pm1181 : Nat.Prime 1181 := by norm_num
private lemma pm1187 : Nat.Prime 1187 := by norm_num
private lemma pm1193 : Nat.Prime 1193 := by norm_num
private lemma pm1201 : Nat.Prime 1201 := by norm_num
private lemma pm1213 : Nat.Prime 1213 := by norm_num
private lemma pm1217 : Nat.Prime 1217 := by norm_num
private lemma pm1223 : Nat.Prime 1223 := by norm_num
private lemma pm1229 : Nat.Prime 1229 := by norm_num
private lemma pm1231 : Nat.Prime 1231 := by norm_num
private lemma pm1237 : Nat.Prime 1237 := by norm_num
private lemma pm1249 : Nat.Prime 1249 := by norm_num
private lemma pm1259 : Nat.Prime 1259 := by norm_num
private lemma pm1277 : Nat.Prime 1277 := by norm_num
private lemma pm1279 : Nat.Prime 1279 := by norm_num
private lemma pm1283 : Nat.Prime 1283 := by norm_num
private lemma pm1289 : Nat.Prime 1289 := by norm_num
private lemma pm1291 : Nat.Prime 1291 := by norm_num
private lemma pm1297 : Nat.Prime 1297 := by norm_num
private lemma pm1301 : Nat.Prime 1301 := by norm_num
private lemma pm1303 : Nat.Prime 1303 := by norm_num
private lemma pm1307 : Nat.Prime 1307 := by norm_num
private lemma pm1319 : Nat.Prime 1319 := by norm_num
private lemma pm1321 : Nat.Prime 1321 := by norm_num
private lemma pm1327 : Nat.Prime 1327 := by norm_num
private lemma pm1361 : Nat.Prime 1361 := by norm_num
private lemma pm1367 : Nat.Prime 1367 := by norm_num
private lemma pm1373 : Nat.Prime 1373 := by norm_num
private lemma pm1381 : Nat.Prime 1381 := by norm_num
private lemma pm1399 : Nat.Prime 1399 := by norm_num
private lemma pm1409 : Nat.Prime 1409 := by norm_num
private lemma pm1423 : Nat.Prime 1423 := by norm_num
private lemma pm1427 : Nat.Prime 1427 := by norm_num
private lemma pm1429 : Nat.Prime 1429 := by norm_num
private lemma pm1433 : Nat.Prime 1433 := by norm_num
private lemma pm1439 : Nat.Prime 1439 := by norm_num
private lemma pm1447 : Nat.Prime 1447 := by norm_num
private lemma pm1451 : Nat.Prime 1451 := by norm_num
private lemma pm1453 : Nat.Prime 1453 := by norm_num
private lemma pm1459 : Nat.Prime 1459 := by norm_num
private lemma pm1471 : Nat.Prime 1471 := by norm_num
private lemma pm1481 : Nat.Prime 1481 := by norm_num
private lemma pm1483 : Nat.Prime 1483 := by norm_num
private lemma pm1487 : Nat.Prime 1487 := by norm_num
private lemma pm1489 : Nat.Prime 1489 := by norm_num
private lemma pm1493 : Nat.Prime 1493 := by norm_num
private lemma pm1499 : Nat.Prime 1499 := by norm_num
private lemma pm1511 : Nat.Prime 1511 := by norm_num
private lemma pm1523 : Nat.Prime 1523 := by norm_num
private lemma pm1531 : Nat.Prime 1531 := by norm_num
private lemma pm1543 : Nat.Prime 1543 := by norm_num
private lemma pm1549 : Nat.Prime 1549 := by norm_num
private lemma pm1553 : Nat.Prime 1553 := by norm_num
private lemma pm1559 : Nat.Prime 1559 := by norm_num
private lemma pm1567 : Nat.Prime 1567 := by norm_num
private lemma pm1571 : Nat.Prime 1571 := by norm_num
private lemma pm1579 : Nat.Prime 1579 := by norm_num
private lemma pm1583 : Nat.Prime 1583 := by norm_num
private lemma pm1597 : Nat.Prime 1597 := by norm_num
private lemma pm1601 : Nat.Prime 1601 := by norm_num
private lemma pm1607 : Nat.Prime 1607 := by norm_num
private lemma pm1609 : Nat.Prime 1609 := by norm_num
private lemma pm1613 : Nat.Prime 1613 := by norm_num
private lemma pm1619 : Nat.Prime 1619 := by norm_num
private lemma pm1621 : Nat.Prime 1621 := by norm_num
private lemma pm1627 : Nat.Prime 1627 := by norm_num
private lemma pm1637 : Nat.Prime 1637 := by norm_num
private lemma pm1657 : Nat.Prime 1657 := by norm_num
private lemma pm1663 : Nat.Prime 1663 := by norm_num
private lemma pm1667 : Nat.Prime 1667 := by norm_num
private lemma pm1669 : Nat.Prime 1669 := by norm_num
private lemma pm1693 : Nat.Prime 1693 := by norm_num
private lemma pm1697 : Nat.Prime 1697 := by norm_num
private lemma pm1699 : Nat.Prime 1699 := by norm_num
private lemma pm1709 : Nat.Prime 1709 := by norm_num
private lemma pm1721 : Nat.Prime 1721 := by norm_num
private lemma pm1723 : Nat.Prime 1723 := by norm_num
private lemma pm1733 : Nat.Prime 1733 := by norm_num
private lemma pm1741 : Nat.Prime 1741 := by norm_num
private lemma pm1747 : Nat.Prime 1747 := by norm_num
private lemma pm1753 : Nat.Prime 1753 := by norm_num
private lemma pm1759 : Nat.Prime 1759 := by norm_num
private lemma pm1777 : Nat.Prime 1777 := by norm_num
private lemma pm1783 : Nat.Prime 1783 := by norm_num
private lemma pm1787 : Nat.Prime 1787 := by norm_num
private lemma pm1789 : Nat.Prime 1789 := by norm_num
private lemma pm1801 : Nat.Prime 1801 := by norm_num
private lemma pm1811 : Nat.Prime 1811 := by norm_num
private lemma pm1823 : Nat.Prime 1823 := by norm_num
private lemma pm1831 : Nat.Prime 1831 := by norm_num
private lemma pm1847 : Nat.Prime 1847 := by norm_num
private lemma pm1861 : Nat.Prime 1861 := by norm_num
private lemma pm1867 : Nat.Prime 1867 := by norm_num
private lemma pm1871 : Nat.Prime 1871 := by norm_num
private lemma pm1873 : Nat.Prime 1873 := by norm_num
private lemma pm1877 : Nat.Prime 1877 := by norm_num
private lemma pm1879 : Nat.Prime 1879 := by norm_num
private lemma pm1889 : Nat.Prime 1889 := by norm_num
private lemma pm1901 : Nat.Prime 1901 := by norm_num
private lemma pm1907 : Nat.Prime 1907 := by norm_num
private lemma pm1913 : Nat.Prime 1913 := by norm_num
private lemma pm3499 : Nat.Prime 3499 := by norm_num
private lemma pm4759 : Nat.Prime 4759 := by norm_num
private lemma pm7549 : Nat.Prime 7549 := by norm_num
private lemma pm71971 : Nat.Prime 71971 := by norm_num
private lemma pm77419 : Nat.Prime 77419 := by norm_num
private lemma pm84229 : Nat.Prime 84229 := by norm_num

private lemma cnt_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma cnt_80 : Nat.count Nat.Prime 80 = 22 := by
  have h := cnt_0
  replace h := count_np h (by decide)
  replace h := count_np h (by decide)
  replace h := count_p h pm2
  replace h := count_p h pm3
  replace h := count_np h (np_mul (a := 2) (b := 2) (by decide) (by decide) rfl)
  replace h := count_p h pm5
  replace h := count_np h (np_mul (a := 2) (b := 3) (by decide) (by decide) rfl)
  replace h := count_p h pm7
  replace h := count_np h (np_mul (a := 2) (b := 4) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 3) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 5) (by decide) (by decide) rfl)
  replace h := count_p h pm11
  replace h := count_np h (np_mul (a := 2) (b := 6) (by decide) (by decide) rfl)
  replace h := count_p h pm13
  replace h := count_np h (np_mul (a := 2) (b := 7) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 5) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 8) (by decide) (by decide) rfl)
  replace h := count_p h pm17
  replace h := count_np h (np_mul (a := 2) (b := 9) (by decide) (by decide) rfl)
  replace h := count_p h pm19
  replace h := count_np h (np_mul (a := 2) (b := 10) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 7) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 11) (by decide) (by decide) rfl)
  replace h := count_p h pm23
  replace h := count_np h (np_mul (a := 2) (b := 12) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 5) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 9) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 14) (by decide) (by decide) rfl)
  replace h := count_p h pm29
  replace h := count_np h (np_mul (a := 2) (b := 15) (by decide) (by decide) rfl)
  replace h := count_p h pm31
  replace h := count_np h (np_mul (a := 2) (b := 16) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 11) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 7) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 18) (by decide) (by decide) rfl)
  replace h := count_p h pm37
  replace h := count_np h (np_mul (a := 2) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 20) (by decide) (by decide) rfl)
  replace h := count_p h pm41
  replace h := count_np h (np_mul (a := 2) (b := 21) (by decide) (by decide) rfl)
  replace h := count_p h pm43
  replace h := count_np h (np_mul (a := 2) (b := 22) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 15) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 23) (by decide) (by decide) rfl)
  replace h := count_p h pm47
  replace h := count_np h (np_mul (a := 2) (b := 24) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 7) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 25) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 26) (by decide) (by decide) rfl)
  replace h := count_p h pm53
  replace h := count_np h (np_mul (a := 2) (b := 27) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 11) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 28) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 29) (by decide) (by decide) rfl)
  replace h := count_p h pm59
  replace h := count_np h (np_mul (a := 2) (b := 30) (by decide) (by decide) rfl)
  replace h := count_p h pm61
  replace h := count_np h (np_mul (a := 2) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 21) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 32) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 33) (by decide) (by decide) rfl)
  replace h := count_p h pm67
  replace h := count_np h (np_mul (a := 2) (b := 34) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 35) (by decide) (by decide) rfl)
  replace h := count_p h pm71
  replace h := count_np h (np_mul (a := 2) (b := 36) (by decide) (by decide) rfl)
  replace h := count_p h pm73
  replace h := count_np h (np_mul (a := 2) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 25) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 38) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 11) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 39) (by decide) (by decide) rfl)
  replace h := count_p h pm79
  exact h
private lemma cnt_160 : Nat.count Nat.Prime 160 = 37 := by
  have h := cnt_80
  replace h := count_np h (np_mul (a := 2) (b := 40) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 27) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 41) (by decide) (by decide) rfl)
  replace h := count_p h pm83
  replace h := count_np h (np_mul (a := 2) (b := 42) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 44) (by decide) (by decide) rfl)
  replace h := count_p h pm89
  replace h := count_np h (np_mul (a := 2) (b := 45) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 46) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 48) (by decide) (by decide) rfl)
  replace h := count_p h pm97
  replace h := count_np h (np_mul (a := 2) (b := 49) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 33) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 50) (by decide) (by decide) rfl)
  replace h := count_p h pm101
  replace h := count_np h (np_mul (a := 2) (b := 51) (by decide) (by decide) rfl)
  replace h := count_p h pm103
  replace h := count_np h (np_mul (a := 2) (b := 52) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 35) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 53) (by decide) (by decide) rfl)
  replace h := count_p h pm107
  replace h := count_np h (np_mul (a := 2) (b := 54) (by decide) (by decide) rfl)
  replace h := count_p h pm109
  replace h := count_np h (np_mul (a := 2) (b := 55) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 56) (by decide) (by decide) rfl)
  replace h := count_p h pm113
  replace h := count_np h (np_mul (a := 2) (b := 57) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 58) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 39) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 60) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 11) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 62) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 25) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 63) (by decide) (by decide) rfl)
  replace h := count_p h pm127
  replace h := count_np h (np_mul (a := 2) (b := 64) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 65) (by decide) (by decide) rfl)
  replace h := count_p h pm131
  replace h := count_np h (np_mul (a := 2) (b := 66) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 45) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 68) (by decide) (by decide) rfl)
  replace h := count_p h pm137
  replace h := count_np h (np_mul (a := 2) (b := 69) (by decide) (by decide) rfl)
  replace h := count_p h pm139
  replace h := count_np h (np_mul (a := 2) (b := 70) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 72) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 49) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 74) (by decide) (by decide) rfl)
  replace h := count_p h pm149
  replace h := count_np h (np_mul (a := 2) (b := 75) (by decide) (by decide) rfl)
  replace h := count_p h pm151
  replace h := count_np h (np_mul (a := 2) (b := 76) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 51) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 77) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 78) (by decide) (by decide) rfl)
  replace h := count_p h pm157
  replace h := count_np h (np_mul (a := 2) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 53) (by decide) (by decide) rfl)
  exact h
private lemma cnt_179 : Nat.count Nat.Prime 179 = 40 := by
  have h := cnt_160
  replace h := count_np h (np_mul (a := 2) (b := 80) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 81) (by decide) (by decide) rfl)
  replace h := count_p h pm163
  replace h := count_np h (np_mul (a := 2) (b := 82) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 55) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 83) (by decide) (by decide) rfl)
  replace h := count_p h pm167
  replace h := count_np h (np_mul (a := 2) (b := 84) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 13) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 85) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 57) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 86) (by decide) (by decide) rfl)
  replace h := count_p h pm173
  replace h := count_np h (np_mul (a := 2) (b := 87) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 35) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 88) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 89) (by decide) (by decide) rfl)
  exact h
private lemma pr_41 : pr 41 = 179 := by rw [pr, show 41 - 1 = 40 from rfl, ← cnt_179]; exact Nat.nth_count pm179
private lemma cnt_259 : Nat.count Nat.Prime 259 = 55 := by
  have h := cnt_179
  replace h := count_p h pm179
  replace h := count_np h (np_mul (a := 2) (b := 90) (by decide) (by decide) rfl)
  replace h := count_p h pm181
  replace h := count_np h (np_mul (a := 2) (b := 91) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 92) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 93) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 94) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 63) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 95) (by decide) (by decide) rfl)
  replace h := count_p h pm191
  replace h := count_np h (np_mul (a := 2) (b := 96) (by decide) (by decide) rfl)
  replace h := count_p h pm193
  replace h := count_np h (np_mul (a := 2) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 65) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 98) (by decide) (by decide) rfl)
  replace h := count_p h pm197
  replace h := count_np h (np_mul (a := 2) (b := 99) (by decide) (by decide) rfl)
  replace h := count_p h pm199
  replace h := count_np h (np_mul (a := 2) (b := 100) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 102) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 69) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 104) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 105) (by decide) (by decide) rfl)
  replace h := count_p h pm211
  replace h := count_np h (np_mul (a := 2) (b := 106) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 108) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 110) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 111) (by decide) (by decide) rfl)
  replace h := count_p h pm223
  replace h := count_np h (np_mul (a := 2) (b := 112) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 75) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 113) (by decide) (by decide) rfl)
  replace h := count_p h pm227
  replace h := count_np h (np_mul (a := 2) (b := 114) (by decide) (by decide) rfl)
  replace h := count_p h pm229
  replace h := count_np h (np_mul (a := 2) (b := 115) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 77) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 116) (by decide) (by decide) rfl)
  replace h := count_p h pm233
  replace h := count_np h (np_mul (a := 2) (b := 117) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 118) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 119) (by decide) (by decide) rfl)
  replace h := count_p h pm239
  replace h := count_np h (np_mul (a := 2) (b := 120) (by decide) (by decide) rfl)
  replace h := count_p h pm241
  replace h := count_np h (np_mul (a := 2) (b := 121) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 81) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 122) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 49) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 123) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 124) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 125) (by decide) (by decide) rfl)
  replace h := count_p h pm251
  replace h := count_np h (np_mul (a := 2) (b := 126) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 85) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 128) (by decide) (by decide) rfl)
  replace h := count_p h pm257
  replace h := count_np h (np_mul (a := 2) (b := 129) (by decide) (by decide) rfl)
  exact h
private lemma cnt_283 : Nat.count Nat.Prime 283 = 60 := by
  have h := cnt_259
  replace h := count_np h (np_mul (a := 7) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 130) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 87) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 131) (by decide) (by decide) rfl)
  replace h := count_p h pm263
  replace h := count_np h (np_mul (a := 2) (b := 132) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 133) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 134) (by decide) (by decide) rfl)
  replace h := count_p h pm269
  replace h := count_np h (np_mul (a := 2) (b := 135) (by decide) (by decide) rfl)
  replace h := count_p h pm271
  replace h := count_np h (np_mul (a := 2) (b := 136) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 91) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 55) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 138) (by decide) (by decide) rfl)
  replace h := count_p h pm277
  replace h := count_np h (np_mul (a := 2) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 93) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 140) (by decide) (by decide) rfl)
  replace h := count_p h pm281
  replace h := count_np h (np_mul (a := 2) (b := 141) (by decide) (by decide) rfl)
  exact h
private lemma pr_61 : pr 61 = 283 := by rw [pr, show 61 - 1 = 60 from rfl, ← cnt_283]; exact Nat.nth_count pm283
private lemma cnt_353 : Nat.count Nat.Prime 353 = 70 := by
  have h := cnt_283
  replace h := count_p h pm283
  replace h := count_np h (np_mul (a := 2) (b := 142) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 95) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 143) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 144) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 17) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 145) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 146) (by decide) (by decide) rfl)
  replace h := count_p h pm293
  replace h := count_np h (np_mul (a := 2) (b := 147) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 148) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 99) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 149) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 150) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 151) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 152) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 153) (by decide) (by decide) rfl)
  replace h := count_p h pm307
  replace h := count_np h (np_mul (a := 2) (b := 154) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 155) (by decide) (by decide) rfl)
  replace h := count_p h pm311
  replace h := count_np h (np_mul (a := 2) (b := 156) (by decide) (by decide) rfl)
  replace h := count_p h pm313
  replace h := count_np h (np_mul (a := 2) (b := 157) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 105) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 158) (by decide) (by decide) rfl)
  replace h := count_p h pm317
  replace h := count_np h (np_mul (a := 2) (b := 159) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 160) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 161) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 162) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 65) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 163) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 164) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 165) (by decide) (by decide) rfl)
  replace h := count_p h pm331
  replace h := count_np h (np_mul (a := 2) (b := 166) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 111) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 167) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 168) (by decide) (by decide) rfl)
  replace h := count_p h pm337
  replace h := count_np h (np_mul (a := 2) (b := 169) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 113) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 170) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 171) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 49) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 172) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 115) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 173) (by decide) (by decide) rfl)
  replace h := count_p h pm347
  replace h := count_np h (np_mul (a := 2) (b := 174) (by decide) (by decide) rfl)
  replace h := count_p h pm349
  replace h := count_np h (np_mul (a := 2) (b := 175) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 117) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 176) (by decide) (by decide) rfl)
  exact h
private lemma pr_71 : pr 71 = 353 := by rw [pr, show 71 - 1 = 70 from rfl, ← cnt_353]; exact Nat.nth_count pm353
private lemma cnt_433 : Nat.count Nat.Prime 433 = 83 := by
  have h := cnt_353
  replace h := count_p h pm353
  replace h := count_np h (np_mul (a := 2) (b := 177) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 178) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 119) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 179) (by decide) (by decide) rfl)
  replace h := count_p h pm359
  replace h := count_np h (np_mul (a := 2) (b := 180) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 19) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 181) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 121) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 182) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 183) (by decide) (by decide) rfl)
  replace h := count_p h pm367
  replace h := count_np h (np_mul (a := 2) (b := 184) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 123) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 185) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 186) (by decide) (by decide) rfl)
  replace h := count_p h pm373
  replace h := count_np h (np_mul (a := 2) (b := 187) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 125) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 188) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 189) (by decide) (by decide) rfl)
  replace h := count_p h pm379
  replace h := count_np h (np_mul (a := 2) (b := 190) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 191) (by decide) (by decide) rfl)
  replace h := count_p h pm383
  replace h := count_np h (np_mul (a := 2) (b := 192) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 77) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 193) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 129) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 194) (by decide) (by decide) rfl)
  replace h := count_p h pm389
  replace h := count_np h (np_mul (a := 2) (b := 195) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 196) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 131) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 197) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 198) (by decide) (by decide) rfl)
  replace h := count_p h pm397
  replace h := count_np h (np_mul (a := 2) (b := 199) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 133) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 200) (by decide) (by decide) rfl)
  replace h := count_p h pm401
  replace h := count_np h (np_mul (a := 2) (b := 201) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 202) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 135) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 203) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 204) (by decide) (by decide) rfl)
  replace h := count_p h pm409
  replace h := count_np h (np_mul (a := 2) (b := 205) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 206) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 207) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 208) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 209) (by decide) (by decide) rfl)
  replace h := count_p h pm419
  replace h := count_np h (np_mul (a := 2) (b := 210) (by decide) (by decide) rfl)
  replace h := count_p h pm421
  replace h := count_np h (np_mul (a := 2) (b := 211) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 141) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 212) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 85) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 213) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 214) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 143) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 215) (by decide) (by decide) rfl)
  replace h := count_p h pm431
  replace h := count_np h (np_mul (a := 2) (b := 216) (by decide) (by decide) rfl)
  exact h
private lemma cnt_461 : Nat.count Nat.Prime 461 = 88 := by
  have h := cnt_433
  replace h := count_p h pm433
  replace h := count_np h (np_mul (a := 2) (b := 217) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 145) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 218) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 219) (by decide) (by decide) rfl)
  replace h := count_p h pm439
  replace h := count_np h (np_mul (a := 2) (b := 220) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 147) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 221) (by decide) (by decide) rfl)
  replace h := count_p h pm443
  replace h := count_np h (np_mul (a := 2) (b := 222) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 223) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 149) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 224) (by decide) (by decide) rfl)
  replace h := count_p h pm449
  replace h := count_np h (np_mul (a := 2) (b := 225) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 226) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 151) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 227) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 91) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 228) (by decide) (by decide) rfl)
  replace h := count_p h pm457
  replace h := count_np h (np_mul (a := 2) (b := 229) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 153) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 230) (by decide) (by decide) rfl)
  exact h
private lemma pr_89 : pr 89 = 461 := by rw [pr, show 89 - 1 = 88 from rfl, ← cnt_461]; exact Nat.nth_count pm461
private lemma cnt_541 : Nat.count Nat.Prime 541 = 99 := by
  have h := cnt_461
  replace h := count_p h pm461
  replace h := count_np h (np_mul (a := 2) (b := 231) (by decide) (by decide) rfl)
  replace h := count_p h pm463
  replace h := count_np h (np_mul (a := 2) (b := 232) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 155) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 233) (by decide) (by decide) rfl)
  replace h := count_p h pm467
  replace h := count_np h (np_mul (a := 2) (b := 234) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 235) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 157) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 236) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 237) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 95) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 238) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 159) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 239) (by decide) (by decide) rfl)
  replace h := count_p h pm479
  replace h := count_np h (np_mul (a := 2) (b := 240) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 241) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 161) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 242) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 243) (by decide) (by decide) rfl)
  replace h := count_p h pm487
  replace h := count_np h (np_mul (a := 2) (b := 244) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 163) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 245) (by decide) (by decide) rfl)
  replace h := count_p h pm491
  replace h := count_np h (np_mul (a := 2) (b := 246) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 247) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 165) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 248) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 249) (by decide) (by decide) rfl)
  replace h := count_p h pm499
  replace h := count_np h (np_mul (a := 2) (b := 250) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 167) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 251) (by decide) (by decide) rfl)
  replace h := count_p h pm503
  replace h := count_np h (np_mul (a := 2) (b := 252) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 253) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 169) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 254) (by decide) (by decide) rfl)
  replace h := count_p h pm509
  replace h := count_np h (np_mul (a := 2) (b := 255) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 256) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 171) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 257) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 258) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 259) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 173) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 260) (by decide) (by decide) rfl)
  replace h := count_p h pm521
  replace h := count_np h (np_mul (a := 2) (b := 261) (by decide) (by decide) rfl)
  replace h := count_p h pm523
  replace h := count_np h (np_mul (a := 2) (b := 262) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 175) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 263) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 264) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 23) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 265) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 177) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 266) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 267) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 268) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 179) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 269) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 77) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 270) (by decide) (by decide) rfl)
  exact h
private lemma cnt_621 : Nat.count Nat.Prime 621 = 114 := by
  have h := cnt_541
  replace h := count_p h pm541
  replace h := count_np h (np_mul (a := 2) (b := 271) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 181) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 272) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 273) (by decide) (by decide) rfl)
  replace h := count_p h pm547
  replace h := count_np h (np_mul (a := 2) (b := 274) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 183) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 275) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 276) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 277) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 185) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 278) (by decide) (by decide) rfl)
  replace h := count_p h pm557
  replace h := count_np h (np_mul (a := 2) (b := 279) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 280) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 187) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 281) (by decide) (by decide) rfl)
  replace h := count_p h pm563
  replace h := count_np h (np_mul (a := 2) (b := 282) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 113) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 283) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 189) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 284) (by decide) (by decide) rfl)
  replace h := count_p h pm569
  replace h := count_np h (np_mul (a := 2) (b := 285) (by decide) (by decide) rfl)
  replace h := count_p h pm571
  replace h := count_np h (np_mul (a := 2) (b := 286) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 191) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 287) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 115) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 288) (by decide) (by decide) rfl)
  replace h := count_p h pm577
  replace h := count_np h (np_mul (a := 2) (b := 289) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 193) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 290) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 291) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 292) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 195) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 293) (by decide) (by decide) rfl)
  replace h := count_p h pm587
  replace h := count_np h (np_mul (a := 2) (b := 294) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 295) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 197) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 296) (by decide) (by decide) rfl)
  replace h := count_p h pm593
  replace h := count_np h (np_mul (a := 2) (b := 297) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 119) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 298) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 199) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 299) (by decide) (by decide) rfl)
  replace h := count_p h pm599
  replace h := count_np h (np_mul (a := 2) (b := 300) (by decide) (by decide) rfl)
  replace h := count_p h pm601
  replace h := count_np h (np_mul (a := 2) (b := 301) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 201) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 302) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 121) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 303) (by decide) (by decide) rfl)
  replace h := count_p h pm607
  replace h := count_np h (np_mul (a := 2) (b := 304) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 203) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 305) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 306) (by decide) (by decide) rfl)
  replace h := count_p h pm613
  replace h := count_np h (np_mul (a := 2) (b := 307) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 205) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 308) (by decide) (by decide) rfl)
  replace h := count_p h pm617
  replace h := count_np h (np_mul (a := 2) (b := 309) (by decide) (by decide) rfl)
  replace h := count_p h pm619
  replace h := count_np h (np_mul (a := 2) (b := 310) (by decide) (by decide) rfl)
  exact h
private lemma cnt_701 : Nat.count Nat.Prime 701 = 125 := by
  have h := cnt_621
  replace h := count_np h (np_mul (a := 3) (b := 207) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 311) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 312) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 125) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 313) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 209) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 314) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 315) (by decide) (by decide) rfl)
  replace h := count_p h pm631
  replace h := count_np h (np_mul (a := 2) (b := 316) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 211) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 317) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 318) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 91) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 319) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 213) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 320) (by decide) (by decide) rfl)
  replace h := count_p h pm641
  replace h := count_np h (np_mul (a := 2) (b := 321) (by decide) (by decide) rfl)
  replace h := count_p h pm643
  replace h := count_np h (np_mul (a := 2) (b := 322) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 215) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 323) (by decide) (by decide) rfl)
  replace h := count_p h pm647
  replace h := count_np h (np_mul (a := 2) (b := 324) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 325) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 217) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 326) (by decide) (by decide) rfl)
  replace h := count_p h pm653
  replace h := count_np h (np_mul (a := 2) (b := 327) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 131) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 328) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 219) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 329) (by decide) (by decide) rfl)
  replace h := count_p h pm659
  replace h := count_np h (np_mul (a := 2) (b := 330) (by decide) (by decide) rfl)
  replace h := count_p h pm661
  replace h := count_np h (np_mul (a := 2) (b := 331) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 221) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 332) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 133) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 333) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 334) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 223) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 335) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 336) (by decide) (by decide) rfl)
  replace h := count_p h pm673
  replace h := count_np h (np_mul (a := 2) (b := 337) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 225) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 338) (by decide) (by decide) rfl)
  replace h := count_p h pm677
  replace h := count_np h (np_mul (a := 2) (b := 339) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 340) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 227) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 341) (by decide) (by decide) rfl)
  replace h := count_p h pm683
  replace h := count_np h (np_mul (a := 2) (b := 342) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 343) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 229) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 344) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 345) (by decide) (by decide) rfl)
  replace h := count_p h pm691
  replace h := count_np h (np_mul (a := 2) (b := 346) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 231) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 347) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 348) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 349) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 233) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 350) (by decide) (by decide) rfl)
  exact h
private lemma cnt_781 : Nat.count Nat.Prime 781 = 137 := by
  have h := cnt_701
  replace h := count_p h pm701
  replace h := count_np h (np_mul (a := 2) (b := 351) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 352) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 235) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 353) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 354) (by decide) (by decide) rfl)
  replace h := count_p h pm709
  replace h := count_np h (np_mul (a := 2) (b := 355) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 237) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 356) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 357) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 143) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 358) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 239) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 359) (by decide) (by decide) rfl)
  replace h := count_p h pm719
  replace h := count_np h (np_mul (a := 2) (b := 360) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 361) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 241) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 362) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 145) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 363) (by decide) (by decide) rfl)
  replace h := count_p h pm727
  replace h := count_np h (np_mul (a := 2) (b := 364) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 243) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 365) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 366) (by decide) (by decide) rfl)
  replace h := count_p h pm733
  replace h := count_np h (np_mul (a := 2) (b := 367) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 245) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 368) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 369) (by decide) (by decide) rfl)
  replace h := count_p h pm739
  replace h := count_np h (np_mul (a := 2) (b := 370) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 247) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 371) (by decide) (by decide) rfl)
  replace h := count_p h pm743
  replace h := count_np h (np_mul (a := 2) (b := 372) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 149) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 373) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 249) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 374) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 375) (by decide) (by decide) rfl)
  replace h := count_p h pm751
  replace h := count_np h (np_mul (a := 2) (b := 376) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 251) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 377) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 151) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 378) (by decide) (by decide) rfl)
  replace h := count_p h pm757
  replace h := count_np h (np_mul (a := 2) (b := 379) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 253) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 380) (by decide) (by decide) rfl)
  replace h := count_p h pm761
  replace h := count_np h (np_mul (a := 2) (b := 381) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 382) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 255) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 383) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 384) (by decide) (by decide) rfl)
  replace h := count_p h pm769
  replace h := count_np h (np_mul (a := 2) (b := 385) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 257) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 386) (by decide) (by decide) rfl)
  replace h := count_p h pm773
  replace h := count_np h (np_mul (a := 2) (b := 387) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 155) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 388) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 259) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 389) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 390) (by decide) (by decide) rfl)
  exact h
private lemma cnt_861 : Nat.count Nat.Prime 861 = 149 := by
  have h := cnt_781
  replace h := count_np h (np_mul (a := 11) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 391) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 261) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 392) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 157) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 393) (by decide) (by decide) rfl)
  replace h := count_p h pm787
  replace h := count_np h (np_mul (a := 2) (b := 394) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 263) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 395) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 113) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 396) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 397) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 265) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 398) (by decide) (by decide) rfl)
  replace h := count_p h pm797
  replace h := count_np h (np_mul (a := 2) (b := 399) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 400) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 267) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 401) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 402) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 161) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 403) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 269) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 404) (by decide) (by decide) rfl)
  replace h := count_p h pm809
  replace h := count_np h (np_mul (a := 2) (b := 405) (by decide) (by decide) rfl)
  replace h := count_p h pm811
  replace h := count_np h (np_mul (a := 2) (b := 406) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 271) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 407) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 163) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 408) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 409) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 273) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 410) (by decide) (by decide) rfl)
  replace h := count_p h pm821
  replace h := count_np h (np_mul (a := 2) (b := 411) (by decide) (by decide) rfl)
  replace h := count_p h pm823
  replace h := count_np h (np_mul (a := 2) (b := 412) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 275) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 413) (by decide) (by decide) rfl)
  replace h := count_p h pm827
  replace h := count_np h (np_mul (a := 2) (b := 414) (by decide) (by decide) rfl)
  replace h := count_p h pm829
  replace h := count_np h (np_mul (a := 2) (b := 415) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 277) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 416) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 119) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 417) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 167) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 418) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 279) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 419) (by decide) (by decide) rfl)
  replace h := count_p h pm839
  replace h := count_np h (np_mul (a := 2) (b := 420) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 29) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 421) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 281) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 422) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 169) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 423) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 121) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 424) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 283) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 425) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 426) (by decide) (by decide) rfl)
  replace h := count_p h pm853
  replace h := count_np h (np_mul (a := 2) (b := 427) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 285) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 428) (by decide) (by decide) rfl)
  replace h := count_p h pm857
  replace h := count_np h (np_mul (a := 2) (b := 429) (by decide) (by decide) rfl)
  replace h := count_p h pm859
  replace h := count_np h (np_mul (a := 2) (b := 430) (by decide) (by decide) rfl)
  exact h
private lemma cnt_941 : Nat.count Nat.Prime 941 = 159 := by
  have h := cnt_861
  replace h := count_np h (np_mul (a := 3) (b := 287) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 431) (by decide) (by decide) rfl)
  replace h := count_p h pm863
  replace h := count_np h (np_mul (a := 2) (b := 432) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 173) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 433) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 289) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 434) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 435) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 436) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 291) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 437) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 175) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 438) (by decide) (by decide) rfl)
  replace h := count_p h pm877
  replace h := count_np h (np_mul (a := 2) (b := 439) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 293) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 440) (by decide) (by decide) rfl)
  replace h := count_p h pm881
  replace h := count_np h (np_mul (a := 2) (b := 441) (by decide) (by decide) rfl)
  replace h := count_p h pm883
  replace h := count_np h (np_mul (a := 2) (b := 442) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 295) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 443) (by decide) (by decide) rfl)
  replace h := count_p h pm887
  replace h := count_np h (np_mul (a := 2) (b := 444) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 445) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 297) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 446) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 447) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 179) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 448) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 299) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 449) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 450) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 451) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 301) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 452) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 181) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 453) (by decide) (by decide) rfl)
  replace h := count_p h pm907
  replace h := count_np h (np_mul (a := 2) (b := 454) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 303) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 455) (by decide) (by decide) rfl)
  replace h := count_p h pm911
  replace h := count_np h (np_mul (a := 2) (b := 456) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 457) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 305) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 458) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 131) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 459) (by decide) (by decide) rfl)
  replace h := count_p h pm919
  replace h := count_np h (np_mul (a := 2) (b := 460) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 307) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 461) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 462) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 185) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 463) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 309) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 464) (by decide) (by decide) rfl)
  replace h := count_p h pm929
  replace h := count_np h (np_mul (a := 2) (b := 465) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 133) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 466) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 311) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 467) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 187) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 468) (by decide) (by decide) rfl)
  replace h := count_p h pm937
  replace h := count_np h (np_mul (a := 2) (b := 469) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 313) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 470) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1021 : Nat.count Nat.Prime 1021 = 171 := by
  have h := cnt_941
  replace h := count_p h pm941
  replace h := count_np h (np_mul (a := 2) (b := 471) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 472) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 315) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 473) (by decide) (by decide) rfl)
  replace h := count_p h pm947
  replace h := count_np h (np_mul (a := 2) (b := 474) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 475) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 317) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 476) (by decide) (by decide) rfl)
  replace h := count_p h pm953
  replace h := count_np h (np_mul (a := 2) (b := 477) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 191) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 478) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 319) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 479) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 480) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 31) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 481) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 321) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 482) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 193) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 483) (by decide) (by decide) rfl)
  replace h := count_p h pm967
  replace h := count_np h (np_mul (a := 2) (b := 484) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 323) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 485) (by decide) (by decide) rfl)
  replace h := count_p h pm971
  replace h := count_np h (np_mul (a := 2) (b := 486) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 487) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 325) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 488) (by decide) (by decide) rfl)
  replace h := count_p h pm977
  replace h := count_np h (np_mul (a := 2) (b := 489) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 490) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 327) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 491) (by decide) (by decide) rfl)
  replace h := count_p h pm983
  replace h := count_np h (np_mul (a := 2) (b := 492) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 197) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 493) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 329) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 494) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 495) (by decide) (by decide) rfl)
  replace h := count_p h pm991
  replace h := count_np h (np_mul (a := 2) (b := 496) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 331) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 497) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 199) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 498) (by decide) (by decide) rfl)
  replace h := count_p h pm997
  replace h := count_np h (np_mul (a := 2) (b := 499) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 333) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 500) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 143) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 501) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 502) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 335) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 503) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 504) (by decide) (by decide) rfl)
  replace h := count_p h pm1009
  replace h := count_np h (np_mul (a := 2) (b := 505) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 337) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 506) (by decide) (by decide) rfl)
  replace h := count_p h pm1013
  replace h := count_np h (np_mul (a := 2) (b := 507) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 203) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 508) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 339) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 509) (by decide) (by decide) rfl)
  replace h := count_p h pm1019
  replace h := count_np h (np_mul (a := 2) (b := 510) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1101 : Nat.count Nat.Prime 1101 = 184 := by
  have h := cnt_1021
  replace h := count_p h pm1021
  replace h := count_np h (np_mul (a := 2) (b := 511) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 341) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 512) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 205) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 513) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 514) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 343) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 515) (by decide) (by decide) rfl)
  replace h := count_p h pm1031
  replace h := count_np h (np_mul (a := 2) (b := 516) (by decide) (by decide) rfl)
  replace h := count_p h pm1033
  replace h := count_np h (np_mul (a := 2) (b := 517) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 345) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 518) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 519) (by decide) (by decide) rfl)
  replace h := count_p h pm1039
  replace h := count_np h (np_mul (a := 2) (b := 520) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 347) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 521) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 149) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 522) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 209) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 523) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 349) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 524) (by decide) (by decide) rfl)
  replace h := count_p h pm1049
  replace h := count_np h (np_mul (a := 2) (b := 525) (by decide) (by decide) rfl)
  replace h := count_p h pm1051
  replace h := count_np h (np_mul (a := 2) (b := 526) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 351) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 527) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 211) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 528) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 151) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 529) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 353) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 530) (by decide) (by decide) rfl)
  replace h := count_p h pm1061
  replace h := count_np h (np_mul (a := 2) (b := 531) (by decide) (by decide) rfl)
  replace h := count_p h pm1063
  replace h := count_np h (np_mul (a := 2) (b := 532) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 355) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 533) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 534) (by decide) (by decide) rfl)
  replace h := count_p h pm1069
  replace h := count_np h (np_mul (a := 2) (b := 535) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 357) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 536) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 537) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 215) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 538) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 359) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 539) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 540) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 541) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 361) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 542) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 217) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 543) (by decide) (by decide) rfl)
  replace h := count_p h pm1087
  replace h := count_np h (np_mul (a := 2) (b := 544) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 363) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 545) (by decide) (by decide) rfl)
  replace h := count_p h pm1091
  replace h := count_np h (np_mul (a := 2) (b := 546) (by decide) (by decide) rfl)
  replace h := count_p h pm1093
  replace h := count_np h (np_mul (a := 2) (b := 547) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 365) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 548) (by decide) (by decide) rfl)
  replace h := count_p h pm1097
  replace h := count_np h (np_mul (a := 2) (b := 549) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 157) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 550) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1181 : Nat.count Nat.Prime 1181 = 193 := by
  have h := cnt_1101
  replace h := count_np h (np_mul (a := 3) (b := 367) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 551) (by decide) (by decide) rfl)
  replace h := count_p h pm1103
  replace h := count_np h (np_mul (a := 2) (b := 552) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 221) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 553) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 369) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 554) (by decide) (by decide) rfl)
  replace h := count_p h pm1109
  replace h := count_np h (np_mul (a := 2) (b := 555) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 556) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 371) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 557) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 223) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 558) (by decide) (by decide) rfl)
  replace h := count_p h pm1117
  replace h := count_np h (np_mul (a := 2) (b := 559) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 373) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 560) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 561) (by decide) (by decide) rfl)
  replace h := count_p h pm1123
  replace h := count_np h (np_mul (a := 2) (b := 562) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 375) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 563) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 161) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 564) (by decide) (by decide) rfl)
  replace h := count_p h pm1129
  replace h := count_np h (np_mul (a := 2) (b := 565) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 377) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 566) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 567) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 227) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 568) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 379) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 569) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 570) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 163) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 571) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 381) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 572) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 229) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 573) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 574) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 383) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 575) (by decide) (by decide) rfl)
  replace h := count_p h pm1151
  replace h := count_np h (np_mul (a := 2) (b := 576) (by decide) (by decide) rfl)
  replace h := count_p h pm1153
  replace h := count_np h (np_mul (a := 2) (b := 577) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 385) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 578) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 579) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 580) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 387) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 581) (by decide) (by decide) rfl)
  replace h := count_p h pm1163
  replace h := count_np h (np_mul (a := 2) (b := 582) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 233) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 583) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 389) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 584) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 167) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 585) (by decide) (by decide) rfl)
  replace h := count_p h pm1171
  replace h := count_np h (np_mul (a := 2) (b := 586) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 391) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 587) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 235) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 588) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 589) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 393) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 590) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1261 : Nat.count Nat.Prime 1261 = 205 := by
  have h := cnt_1181
  replace h := count_p h pm1181
  replace h := count_np h (np_mul (a := 2) (b := 591) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 169) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 592) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 395) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 593) (by decide) (by decide) rfl)
  replace h := count_p h pm1187
  replace h := count_np h (np_mul (a := 2) (b := 594) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 595) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 397) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 596) (by decide) (by decide) rfl)
  replace h := count_p h pm1193
  replace h := count_np h (np_mul (a := 2) (b := 597) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 239) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 598) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 399) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 599) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 600) (by decide) (by decide) rfl)
  replace h := count_p h pm1201
  replace h := count_np h (np_mul (a := 2) (b := 601) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 401) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 602) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 241) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 603) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 604) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 403) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 605) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 173) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 606) (by decide) (by decide) rfl)
  replace h := count_p h pm1213
  replace h := count_np h (np_mul (a := 2) (b := 607) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 405) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 608) (by decide) (by decide) rfl)
  replace h := count_p h pm1217
  replace h := count_np h (np_mul (a := 2) (b := 609) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 610) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 407) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 611) (by decide) (by decide) rfl)
  replace h := count_p h pm1223
  replace h := count_np h (np_mul (a := 2) (b := 612) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 245) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 613) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 409) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 614) (by decide) (by decide) rfl)
  replace h := count_p h pm1229
  replace h := count_np h (np_mul (a := 2) (b := 615) (by decide) (by decide) rfl)
  replace h := count_p h pm1231
  replace h := count_np h (np_mul (a := 2) (b := 616) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 411) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 617) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 247) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 618) (by decide) (by decide) rfl)
  replace h := count_p h pm1237
  replace h := count_np h (np_mul (a := 2) (b := 619) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 413) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 620) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 621) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 113) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 622) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 415) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 623) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 624) (by decide) (by decide) rfl)
  replace h := count_p h pm1249
  replace h := count_np h (np_mul (a := 2) (b := 625) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 417) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 626) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 179) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 627) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 251) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 628) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 419) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 629) (by decide) (by decide) rfl)
  replace h := count_p h pm1259
  replace h := count_np h (np_mul (a := 2) (b := 630) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1341 : Nat.count Nat.Prime 1341 = 217 := by
  have h := cnt_1261
  replace h := count_np h (np_mul (a := 13) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 631) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 421) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 632) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 253) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 633) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 181) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 634) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 423) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 635) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 636) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 637) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 425) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 638) (by decide) (by decide) rfl)
  replace h := count_p h pm1277
  replace h := count_np h (np_mul (a := 2) (b := 639) (by decide) (by decide) rfl)
  replace h := count_p h pm1279
  replace h := count_np h (np_mul (a := 2) (b := 640) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 427) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 641) (by decide) (by decide) rfl)
  replace h := count_p h pm1283
  replace h := count_np h (np_mul (a := 2) (b := 642) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 257) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 643) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 429) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 644) (by decide) (by decide) rfl)
  replace h := count_p h pm1289
  replace h := count_np h (np_mul (a := 2) (b := 645) (by decide) (by decide) rfl)
  replace h := count_p h pm1291
  replace h := count_np h (np_mul (a := 2) (b := 646) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 431) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 647) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 259) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 648) (by decide) (by decide) rfl)
  replace h := count_p h pm1297
  replace h := count_np h (np_mul (a := 2) (b := 649) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 433) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 650) (by decide) (by decide) rfl)
  replace h := count_p h pm1301
  replace h := count_np h (np_mul (a := 2) (b := 651) (by decide) (by decide) rfl)
  replace h := count_p h pm1303
  replace h := count_np h (np_mul (a := 2) (b := 652) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 435) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 653) (by decide) (by decide) rfl)
  replace h := count_p h pm1307
  replace h := count_np h (np_mul (a := 2) (b := 654) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 187) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 655) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 437) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 656) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 657) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 263) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 658) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 439) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 659) (by decide) (by decide) rfl)
  replace h := count_p h pm1319
  replace h := count_np h (np_mul (a := 2) (b := 660) (by decide) (by decide) rfl)
  replace h := count_p h pm1321
  replace h := count_np h (np_mul (a := 2) (b := 661) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 441) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 662) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 265) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 663) (by decide) (by decide) rfl)
  replace h := count_p h pm1327
  replace h := count_np h (np_mul (a := 2) (b := 664) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 443) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 665) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 121) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 666) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 667) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 445) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 668) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 191) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 669) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 670) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1421 : Nat.count Nat.Prime 1421 = 223 := by
  have h := cnt_1341
  replace h := count_np h (np_mul (a := 3) (b := 447) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 671) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 672) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 269) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 673) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 449) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 674) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 675) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 193) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 676) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 451) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 677) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 271) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 678) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 679) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 453) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 680) (by decide) (by decide) rfl)
  replace h := count_p h pm1361
  replace h := count_np h (np_mul (a := 2) (b := 681) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 682) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 455) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 683) (by decide) (by decide) rfl)
  replace h := count_p h pm1367
  replace h := count_np h (np_mul (a := 2) (b := 684) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 37) (b := 37) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 685) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 457) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 686) (by decide) (by decide) rfl)
  replace h := count_p h pm1373
  replace h := count_np h (np_mul (a := 2) (b := 687) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 275) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 688) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 459) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 689) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 197) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 690) (by decide) (by decide) rfl)
  replace h := count_p h pm1381
  replace h := count_np h (np_mul (a := 2) (b := 691) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 461) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 692) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 277) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 693) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 694) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 463) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 695) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 696) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 199) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 697) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 465) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 698) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 699) (by decide) (by decide) rfl)
  replace h := count_p h pm1399
  replace h := count_np h (np_mul (a := 2) (b := 700) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 467) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 701) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 702) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 281) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 703) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 469) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 704) (by decide) (by decide) rfl)
  replace h := count_p h pm1409
  replace h := count_np h (np_mul (a := 2) (b := 705) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 706) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 471) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 707) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 283) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 708) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 709) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 473) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 710) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1501 : Nat.count Nat.Prime 1501 = 239 := by
  have h := cnt_1421
  replace h := count_np h (np_mul (a := 7) (b := 203) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 711) (by decide) (by decide) rfl)
  replace h := count_p h pm1423
  replace h := count_np h (np_mul (a := 2) (b := 712) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 475) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 713) (by decide) (by decide) rfl)
  replace h := count_p h pm1427
  replace h := count_np h (np_mul (a := 2) (b := 714) (by decide) (by decide) rfl)
  replace h := count_p h pm1429
  replace h := count_np h (np_mul (a := 2) (b := 715) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 477) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 716) (by decide) (by decide) rfl)
  replace h := count_p h pm1433
  replace h := count_np h (np_mul (a := 2) (b := 717) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 287) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 718) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 479) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 719) (by decide) (by decide) rfl)
  replace h := count_p h pm1439
  replace h := count_np h (np_mul (a := 2) (b := 720) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 131) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 721) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 481) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 722) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 289) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 723) (by decide) (by decide) rfl)
  replace h := count_p h pm1447
  replace h := count_np h (np_mul (a := 2) (b := 724) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 483) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 725) (by decide) (by decide) rfl)
  replace h := count_p h pm1451
  replace h := count_np h (np_mul (a := 2) (b := 726) (by decide) (by decide) rfl)
  replace h := count_p h pm1453
  replace h := count_np h (np_mul (a := 2) (b := 727) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 485) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 728) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 729) (by decide) (by decide) rfl)
  replace h := count_p h pm1459
  replace h := count_np h (np_mul (a := 2) (b := 730) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 487) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 731) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 209) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 732) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 293) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 733) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 489) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 734) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 113) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 735) (by decide) (by decide) rfl)
  replace h := count_p h pm1471
  replace h := count_np h (np_mul (a := 2) (b := 736) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 491) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 737) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 295) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 738) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 211) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 739) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 493) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 740) (by decide) (by decide) rfl)
  replace h := count_p h pm1481
  replace h := count_np h (np_mul (a := 2) (b := 741) (by decide) (by decide) rfl)
  replace h := count_p h pm1483
  replace h := count_np h (np_mul (a := 2) (b := 742) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 495) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 743) (by decide) (by decide) rfl)
  replace h := count_p h pm1487
  replace h := count_np h (np_mul (a := 2) (b := 744) (by decide) (by decide) rfl)
  replace h := count_p h pm1489
  replace h := count_np h (np_mul (a := 2) (b := 745) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 497) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 746) (by decide) (by decide) rfl)
  replace h := count_p h pm1493
  replace h := count_np h (np_mul (a := 2) (b := 747) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 299) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 748) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 499) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 749) (by decide) (by decide) rfl)
  replace h := count_p h pm1499
  replace h := count_np h (np_mul (a := 2) (b := 750) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1581 : Nat.count Nat.Prime 1581 = 249 := by
  have h := cnt_1501
  replace h := count_np h (np_mul (a := 19) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 751) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 501) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 752) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 301) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 753) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 754) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 503) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 755) (by decide) (by decide) rfl)
  replace h := count_p h pm1511
  replace h := count_np h (np_mul (a := 2) (b := 756) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 757) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 505) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 758) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 37) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 759) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 217) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 760) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 507) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 761) (by decide) (by decide) rfl)
  replace h := count_p h pm1523
  replace h := count_np h (np_mul (a := 2) (b := 762) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 305) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 763) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 509) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 764) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 765) (by decide) (by decide) rfl)
  replace h := count_p h pm1531
  replace h := count_np h (np_mul (a := 2) (b := 766) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 511) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 767) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 307) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 768) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 769) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 513) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 770) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 67) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 771) (by decide) (by decide) rfl)
  replace h := count_p h pm1543
  replace h := count_np h (np_mul (a := 2) (b := 772) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 515) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 773) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 221) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 774) (by decide) (by decide) rfl)
  replace h := count_p h pm1549
  replace h := count_np h (np_mul (a := 2) (b := 775) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 517) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 776) (by decide) (by decide) rfl)
  replace h := count_p h pm1553
  replace h := count_np h (np_mul (a := 2) (b := 777) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 311) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 778) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 519) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 779) (by decide) (by decide) rfl)
  replace h := count_p h pm1559
  replace h := count_np h (np_mul (a := 2) (b := 780) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 223) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 781) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 521) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 782) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 313) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 783) (by decide) (by decide) rfl)
  replace h := count_p h pm1567
  replace h := count_np h (np_mul (a := 2) (b := 784) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 523) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 785) (by decide) (by decide) rfl)
  replace h := count_p h pm1571
  replace h := count_np h (np_mul (a := 2) (b := 786) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 143) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 787) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 525) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 788) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 789) (by decide) (by decide) rfl)
  replace h := count_p h pm1579
  replace h := count_np h (np_mul (a := 2) (b := 790) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1661 : Nat.count Nat.Prime 1661 = 260 := by
  have h := cnt_1581
  replace h := count_np h (np_mul (a := 3) (b := 527) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 791) (by decide) (by decide) rfl)
  replace h := count_p h pm1583
  replace h := count_np h (np_mul (a := 2) (b := 792) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 317) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 793) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 529) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 794) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 227) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 795) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 37) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 796) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 531) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 797) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 319) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 798) (by decide) (by decide) rfl)
  replace h := count_p h pm1597
  replace h := count_np h (np_mul (a := 2) (b := 799) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 533) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 800) (by decide) (by decide) rfl)
  replace h := count_p h pm1601
  replace h := count_np h (np_mul (a := 2) (b := 801) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 229) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 802) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 535) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 803) (by decide) (by decide) rfl)
  replace h := count_p h pm1607
  replace h := count_np h (np_mul (a := 2) (b := 804) (by decide) (by decide) rfl)
  replace h := count_p h pm1609
  replace h := count_np h (np_mul (a := 2) (b := 805) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 537) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 806) (by decide) (by decide) rfl)
  replace h := count_p h pm1613
  replace h := count_np h (np_mul (a := 2) (b := 807) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 323) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 808) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 539) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 809) (by decide) (by decide) rfl)
  replace h := count_p h pm1619
  replace h := count_np h (np_mul (a := 2) (b := 810) (by decide) (by decide) rfl)
  replace h := count_p h pm1621
  replace h := count_np h (np_mul (a := 2) (b := 811) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 541) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 812) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 325) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 813) (by decide) (by decide) rfl)
  replace h := count_p h pm1627
  replace h := count_np h (np_mul (a := 2) (b := 814) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 543) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 815) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 233) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 816) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 71) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 817) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 545) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 818) (by decide) (by decide) rfl)
  replace h := count_p h pm1637
  replace h := count_np h (np_mul (a := 2) (b := 819) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 149) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 820) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 547) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 821) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 53) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 822) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 329) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 823) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 549) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 824) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 825) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 127) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 826) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 551) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 827) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 331) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 828) (by decide) (by decide) rfl)
  replace h := count_p h pm1657
  replace h := count_np h (np_mul (a := 2) (b := 829) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 553) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 830) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1741 : Nat.count Nat.Prime 1741 = 270 := by
  have h := cnt_1661
  replace h := count_np h (np_mul (a := 11) (b := 151) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 831) (by decide) (by decide) rfl)
  replace h := count_p h pm1663
  replace h := count_np h (np_mul (a := 2) (b := 832) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 555) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 833) (by decide) (by decide) rfl)
  replace h := count_p h pm1667
  replace h := count_np h (np_mul (a := 2) (b := 834) (by decide) (by decide) rfl)
  replace h := count_p h pm1669
  replace h := count_np h (np_mul (a := 2) (b := 835) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 557) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 836) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 239) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 837) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 335) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 838) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 559) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 839) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 73) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 840) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 41) (b := 41) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 841) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 561) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 842) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 337) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 843) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 241) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 844) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 563) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 845) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 89) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 846) (by decide) (by decide) rfl)
  replace h := count_p h pm1693
  replace h := count_np h (np_mul (a := 2) (b := 847) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 565) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 848) (by decide) (by decide) rfl)
  replace h := count_p h pm1697
  replace h := count_np h (np_mul (a := 2) (b := 849) (by decide) (by decide) rfl)
  replace h := count_p h pm1699
  replace h := count_np h (np_mul (a := 2) (b := 850) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 567) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 851) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 131) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 852) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 341) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 853) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 569) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 854) (by decide) (by decide) rfl)
  replace h := count_p h pm1709
  replace h := count_np h (np_mul (a := 2) (b := 855) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 856) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 571) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 857) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 343) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 858) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 101) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 859) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 573) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 860) (by decide) (by decide) rfl)
  replace h := count_p h pm1721
  replace h := count_np h (np_mul (a := 2) (b := 861) (by decide) (by decide) rfl)
  replace h := count_p h pm1723
  replace h := count_np h (np_mul (a := 2) (b := 862) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 575) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 863) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 157) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 864) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 247) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 865) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 577) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 866) (by decide) (by decide) rfl)
  replace h := count_p h pm1733
  replace h := count_np h (np_mul (a := 2) (b := 867) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 347) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 868) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 579) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 869) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 37) (b := 47) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 870) (by decide) (by decide) rfl)
  exact h
private lemma pr_271 : pr 271 = 1741 := by rw [pr, show 271 - 1 = 270 from rfl, ← cnt_1741]; exact Nat.nth_count pm1741
private lemma cnt_1821 : Nat.count Nat.Prime 1821 = 280 := by
  have h := cnt_1741
  replace h := count_p h pm1741
  replace h := count_np h (np_mul (a := 2) (b := 871) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 581) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 872) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 349) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 873) (by decide) (by decide) rfl)
  replace h := count_p h pm1747
  replace h := count_np h (np_mul (a := 2) (b := 874) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 583) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 875) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 103) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 876) (by decide) (by decide) rfl)
  replace h := count_p h pm1753
  replace h := count_np h (np_mul (a := 2) (b := 877) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 585) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 878) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 251) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 879) (by decide) (by decide) rfl)
  replace h := count_p h pm1759
  replace h := count_np h (np_mul (a := 2) (b := 880) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 587) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 881) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 41) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 882) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 353) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 883) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 589) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 884) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 29) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 885) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 253) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 886) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 591) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 887) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 355) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 888) (by decide) (by decide) rfl)
  replace h := count_p h pm1777
  replace h := count_np h (np_mul (a := 2) (b := 889) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 593) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 890) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 137) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 891) (by decide) (by decide) rfl)
  replace h := count_p h pm1783
  replace h := count_np h (np_mul (a := 2) (b := 892) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 595) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 893) (by decide) (by decide) rfl)
  replace h := count_p h pm1787
  replace h := count_np h (np_mul (a := 2) (b := 894) (by decide) (by decide) rfl)
  replace h := count_p h pm1789
  replace h := count_np h (np_mul (a := 2) (b := 895) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 597) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 896) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 163) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 897) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 359) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 898) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 599) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 899) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 257) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 900) (by decide) (by decide) rfl)
  replace h := count_p h pm1801
  replace h := count_np h (np_mul (a := 2) (b := 901) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 601) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 902) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 361) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 903) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 13) (b := 139) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 904) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 603) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 905) (by decide) (by decide) rfl)
  replace h := count_p h pm1811
  replace h := count_np h (np_mul (a := 2) (b := 906) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 259) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 907) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 605) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 908) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 79) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 909) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 107) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 910) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1823 : Nat.count Nat.Prime 1823 = 280 := by
  have h := cnt_1821
  replace h := count_np h (np_mul (a := 3) (b := 607) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 911) (by decide) (by decide) rfl)
  exact h
private lemma pr_281 : pr 281 = 1823 := by rw [pr, show 281 - 1 = 280 from rfl, ← cnt_1823]; exact Nat.nth_count pm1823
private lemma cnt_1903 : Nat.count Nat.Prime 1903 = 291 := by
  have h := cnt_1823
  replace h := count_p h pm1823
  replace h := count_np h (np_mul (a := 2) (b := 912) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 365) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 913) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 609) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 914) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 59) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 915) (by decide) (by decide) rfl)
  replace h := count_p h pm1831
  replace h := count_np h (np_mul (a := 2) (b := 916) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 611) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 917) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 367) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 918) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 167) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 919) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 613) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 920) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 263) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 921) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 19) (b := 97) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 922) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 615) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 923) (by decide) (by decide) rfl)
  replace h := count_p h pm1847
  replace h := count_np h (np_mul (a := 2) (b := 924) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 43) (b := 43) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 925) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 617) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 926) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 17) (b := 109) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 927) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 371) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 928) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 619) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 929) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 11) (b := 169) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 930) (by decide) (by decide) rfl)
  replace h := count_p h pm1861
  replace h := count_np h (np_mul (a := 2) (b := 931) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 621) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 932) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 373) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 933) (by decide) (by decide) rfl)
  replace h := count_p h pm1867
  replace h := count_np h (np_mul (a := 2) (b := 934) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 623) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 935) (by decide) (by decide) rfl)
  replace h := count_p h pm1871
  replace h := count_np h (np_mul (a := 2) (b := 936) (by decide) (by decide) rfl)
  replace h := count_p h pm1873
  replace h := count_np h (np_mul (a := 2) (b := 937) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 625) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 938) (by decide) (by decide) rfl)
  replace h := count_p h pm1877
  replace h := count_np h (np_mul (a := 2) (b := 939) (by decide) (by decide) rfl)
  replace h := count_p h pm1879
  replace h := count_np h (np_mul (a := 2) (b := 940) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 627) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 941) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 269) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 942) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 377) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 943) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 629) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 944) (by decide) (by decide) rfl)
  replace h := count_p h pm1889
  replace h := count_np h (np_mul (a := 2) (b := 945) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 31) (b := 61) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 946) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 631) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 947) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 5) (b := 379) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 948) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 7) (b := 271) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 949) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 633) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 950) (by decide) (by decide) rfl)
  replace h := count_p h pm1901
  replace h := count_np h (np_mul (a := 2) (b := 951) (by decide) (by decide) rfl)
  exact h
private lemma cnt_1913 : Nat.count Nat.Prime 1913 = 292 := by
  have h := cnt_1903
  replace h := count_np h (np_mul (a := 11) (b := 173) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 952) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 635) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 953) (by decide) (by decide) rfl)
  replace h := count_p h pm1907
  replace h := count_np h (np_mul (a := 2) (b := 954) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 23) (b := 83) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 955) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 3) (b := 637) (by decide) (by decide) rfl)
  replace h := count_np h (np_mul (a := 2) (b := 956) (by decide) (by decide) rfl)
  exact h
private lemma pr_293 : pr 293 = 1913 := by rw [pr, show 293 - 1 = 292 from rfl, ← cnt_1913]; exact Nat.nth_count pm1913

private lemma tot1 : Nat.totient 1 = 1 := Nat.totient_one
private lemma tot2 : Nat.totient 2 = 1 := Nat.totient_prime pm2
private lemma tot3 : Nat.totient 3 = 2 := Nat.totient_prime pm3
private lemma tot4 : Nat.totient 4 = 2 := t_ppow (k := 2) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot5 : Nat.totient 5 = 4 := Nat.totient_prime pm5
private lemma tot7 : Nat.totient 7 = 6 := Nat.totient_prime pm7
private lemma tot8 : Nat.totient 8 = 4 := t_ppow (k := 3) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot9 : Nat.totient 9 = 6 := t_ppow (k := 2) pm3 (by decide) (by norm_num) (by norm_num)
private lemma tot11 : Nat.totient 11 = 10 := Nat.totient_prime pm11
private lemma tot13 : Nat.totient 13 = 12 := Nat.totient_prime pm13
private lemma tot16 : Nat.totient 16 = 8 := t_ppow (k := 4) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot17 : Nat.totient 17 = 16 := Nat.totient_prime pm17
private lemma tot19 : Nat.totient 19 = 18 := Nat.totient_prime pm19
private lemma tot23 : Nat.totient 23 = 22 := Nat.totient_prime pm23
private lemma tot25 : Nat.totient 25 = 20 := t_ppow (k := 2) pm5 (by decide) (by norm_num) (by norm_num)
private lemma tot27 : Nat.totient 27 = 18 := t_ppow (k := 3) pm3 (by decide) (by norm_num) (by norm_num)
private lemma tot29 : Nat.totient 29 = 28 := Nat.totient_prime pm29
private lemma tot31 : Nat.totient 31 = 30 := Nat.totient_prime pm31
private lemma tot32 : Nat.totient 32 = 16 := t_ppow (k := 5) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot37 : Nat.totient 37 = 36 := Nat.totient_prime pm37
private lemma tot41 : Nat.totient 41 = 40 := Nat.totient_prime pm41
private lemma tot43 : Nat.totient 43 = 42 := Nat.totient_prime pm43
private lemma tot47 : Nat.totient 47 = 46 := Nat.totient_prime pm47
private lemma tot49 : Nat.totient 49 = 42 := t_ppow (k := 2) pm7 (by decide) (by norm_num) (by norm_num)
private lemma tot53 : Nat.totient 53 = 52 := Nat.totient_prime pm53
private lemma tot59 : Nat.totient 59 = 58 := Nat.totient_prime pm59
private lemma tot61 : Nat.totient 61 = 60 := Nat.totient_prime pm61
private lemma tot64 : Nat.totient 64 = 32 := t_ppow (k := 6) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot67 : Nat.totient 67 = 66 := Nat.totient_prime pm67
private lemma tot71 : Nat.totient 71 = 70 := Nat.totient_prime pm71
private lemma tot73 : Nat.totient 73 = 72 := Nat.totient_prime pm73
private lemma tot79 : Nat.totient 79 = 78 := Nat.totient_prime pm79
private lemma tot81 : Nat.totient 81 = 54 := t_ppow (k := 4) pm3 (by decide) (by norm_num) (by norm_num)
private lemma tot83 : Nat.totient 83 = 82 := Nat.totient_prime pm83
private lemma tot89 : Nat.totient 89 = 88 := Nat.totient_prime pm89
private lemma tot97 : Nat.totient 97 = 96 := Nat.totient_prime pm97
private lemma tot101 : Nat.totient 101 = 100 := Nat.totient_prime pm101
private lemma tot103 : Nat.totient 103 = 102 := Nat.totient_prime pm103
private lemma tot107 : Nat.totient 107 = 106 := Nat.totient_prime pm107
private lemma tot109 : Nat.totient 109 = 108 := Nat.totient_prime pm109
private lemma tot113 : Nat.totient 113 = 112 := Nat.totient_prime pm113
private lemma tot121 : Nat.totient 121 = 110 := t_ppow (k := 2) pm11 (by decide) (by norm_num) (by norm_num)
private lemma tot125 : Nat.totient 125 = 100 := t_ppow (k := 3) pm5 (by decide) (by norm_num) (by norm_num)
private lemma tot127 : Nat.totient 127 = 126 := Nat.totient_prime pm127
private lemma tot128 : Nat.totient 128 = 64 := t_ppow (k := 7) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot131 : Nat.totient 131 = 130 := Nat.totient_prime pm131
private lemma tot137 : Nat.totient 137 = 136 := Nat.totient_prime pm137
private lemma tot139 : Nat.totient 139 = 138 := Nat.totient_prime pm139
private lemma tot149 : Nat.totient 149 = 148 := Nat.totient_prime pm149
private lemma tot151 : Nat.totient 151 = 150 := Nat.totient_prime pm151
private lemma tot157 : Nat.totient 157 = 156 := Nat.totient_prime pm157
private lemma tot163 : Nat.totient 163 = 162 := Nat.totient_prime pm163
private lemma tot167 : Nat.totient 167 = 166 := Nat.totient_prime pm167
private lemma tot169 : Nat.totient 169 = 156 := t_ppow (k := 2) pm13 (by decide) (by norm_num) (by norm_num)
private lemma tot173 : Nat.totient 173 = 172 := Nat.totient_prime pm173
private lemma tot179 : Nat.totient 179 = 178 := Nat.totient_prime pm179
private lemma tot181 : Nat.totient 181 = 180 := Nat.totient_prime pm181
private lemma tot191 : Nat.totient 191 = 190 := Nat.totient_prime pm191
private lemma tot193 : Nat.totient 193 = 192 := Nat.totient_prime pm193
private lemma tot197 : Nat.totient 197 = 196 := Nat.totient_prime pm197
private lemma tot199 : Nat.totient 199 = 198 := Nat.totient_prime pm199
private lemma tot211 : Nat.totient 211 = 210 := Nat.totient_prime pm211
private lemma tot223 : Nat.totient 223 = 222 := Nat.totient_prime pm223
private lemma tot227 : Nat.totient 227 = 226 := Nat.totient_prime pm227
private lemma tot229 : Nat.totient 229 = 228 := Nat.totient_prime pm229
private lemma tot233 : Nat.totient 233 = 232 := Nat.totient_prime pm233
private lemma tot239 : Nat.totient 239 = 238 := Nat.totient_prime pm239
private lemma tot241 : Nat.totient 241 = 240 := Nat.totient_prime pm241
private lemma tot243 : Nat.totient 243 = 162 := t_ppow (k := 5) pm3 (by decide) (by norm_num) (by norm_num)
private lemma tot251 : Nat.totient 251 = 250 := Nat.totient_prime pm251
private lemma tot256 : Nat.totient 256 = 128 := t_ppow (k := 8) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot257 : Nat.totient 257 = 256 := Nat.totient_prime pm257
private lemma tot263 : Nat.totient 263 = 262 := Nat.totient_prime pm263
private lemma tot269 : Nat.totient 269 = 268 := Nat.totient_prime pm269
private lemma tot271 : Nat.totient 271 = 270 := Nat.totient_prime pm271
private lemma tot277 : Nat.totient 277 = 276 := Nat.totient_prime pm277
private lemma tot281 : Nat.totient 281 = 280 := Nat.totient_prime pm281
private lemma tot283 : Nat.totient 283 = 282 := Nat.totient_prime pm283
private lemma tot289 : Nat.totient 289 = 272 := t_ppow (k := 2) pm17 (by decide) (by norm_num) (by norm_num)
private lemma tot313 : Nat.totient 313 = 312 := Nat.totient_prime pm313
private lemma tot317 : Nat.totient 317 = 316 := Nat.totient_prime pm317
private lemma tot337 : Nat.totient 337 = 336 := Nat.totient_prime pm337
private lemma tot349 : Nat.totient 349 = 348 := Nat.totient_prime pm349
private lemma tot353 : Nat.totient 353 = 352 := Nat.totient_prime pm353
private lemma tot373 : Nat.totient 373 = 372 := Nat.totient_prime pm373
private lemma tot397 : Nat.totient 397 = 396 := Nat.totient_prime pm397
private lemma tot401 : Nat.totient 401 = 400 := Nat.totient_prime pm401
private lemma tot409 : Nat.totient 409 = 408 := Nat.totient_prime pm409
private lemma tot421 : Nat.totient 421 = 420 := Nat.totient_prime pm421
private lemma tot433 : Nat.totient 433 = 432 := Nat.totient_prime pm433
private lemma tot449 : Nat.totient 449 = 448 := Nat.totient_prime pm449
private lemma tot457 : Nat.totient 457 = 456 := Nat.totient_prime pm457
private lemma tot461 : Nat.totient 461 = 460 := Nat.totient_prime pm461
private lemma tot509 : Nat.totient 509 = 508 := Nat.totient_prime pm509
private lemma tot512 : Nat.totient 512 = 256 := t_ppow (k := 9) pm2 (by decide) (by norm_num) (by norm_num)
private lemma tot521 : Nat.totient 521 = 520 := Nat.totient_prime pm521
private lemma tot541 : Nat.totient 541 = 540 := Nat.totient_prime pm541
private lemma tot557 : Nat.totient 557 = 556 := Nat.totient_prime pm557
private lemma tot577 : Nat.totient 577 = 576 := Nat.totient_prime pm577
private lemma tot625 : Nat.totient 625 = 500 := t_ppow (k := 4) pm5 (by decide) (by norm_num) (by norm_num)
private lemma tot6 : Nat.totient 6 = 2 := t_mul (by norm_num) tot2 tot3 rfl
private lemma tot10 : Nat.totient 10 = 4 := t_mul (by norm_num) tot2 tot5 rfl
private lemma tot12 : Nat.totient 12 = 4 := t_mul (by norm_num) tot4 tot3 rfl
private lemma tot14 : Nat.totient 14 = 6 := t_mul (by norm_num) tot2 tot7 rfl
private lemma tot15 : Nat.totient 15 = 8 := t_mul (by norm_num) tot3 tot5 rfl
private lemma tot18 : Nat.totient 18 = 6 := t_mul (by norm_num) tot2 tot9 rfl
private lemma tot20 : Nat.totient 20 = 8 := t_mul (by norm_num) tot4 tot5 rfl
private lemma tot21 : Nat.totient 21 = 12 := t_mul (by norm_num) tot3 tot7 rfl
private lemma tot22 : Nat.totient 22 = 10 := t_mul (by norm_num) tot2 tot11 rfl
private lemma tot28 : Nat.totient 28 = 12 := t_mul (by norm_num) tot4 tot7 rfl
private lemma tot33 : Nat.totient 33 = 20 := t_mul (by norm_num) tot3 tot11 rfl
private lemma tot34 : Nat.totient 34 = 16 := t_mul (by norm_num) tot2 tot17 rfl
private lemma tot35 : Nat.totient 35 = 24 := t_mul (by norm_num) tot5 tot7 rfl
private lemma tot36 : Nat.totient 36 = 12 := t_mul (by norm_num) tot4 tot9 rfl
private lemma tot39 : Nat.totient 39 = 24 := t_mul (by norm_num) tot3 tot13 rfl
private lemma tot40 : Nat.totient 40 = 16 := t_mul (by norm_num) tot8 tot5 rfl
private lemma tot42 : Nat.totient 42 = 12 := t_mul (by norm_num) tot2 tot21 rfl
private lemma tot44 : Nat.totient 44 = 20 := t_mul (by norm_num) tot4 tot11 rfl
private lemma tot45 : Nat.totient 45 = 24 := t_mul (by norm_num) tot9 tot5 rfl
private lemma tot48 : Nat.totient 48 = 16 := t_mul (by norm_num) tot16 tot3 rfl
private lemma tot50 : Nat.totient 50 = 20 := t_mul (by norm_num) tot2 tot25 rfl
private lemma tot51 : Nat.totient 51 = 32 := t_mul (by norm_num) tot3 tot17 rfl
private lemma tot52 : Nat.totient 52 = 24 := t_mul (by norm_num) tot4 tot13 rfl
private lemma tot54 : Nat.totient 54 = 18 := t_mul (by norm_num) tot2 tot27 rfl
private lemma tot55 : Nat.totient 55 = 40 := t_mul (by norm_num) tot5 tot11 rfl
private lemma tot56 : Nat.totient 56 = 24 := t_mul (by norm_num) tot8 tot7 rfl
private lemma tot57 : Nat.totient 57 = 36 := t_mul (by norm_num) tot3 tot19 rfl
private lemma tot58 : Nat.totient 58 = 28 := t_mul (by norm_num) tot2 tot29 rfl
private lemma tot62 : Nat.totient 62 = 30 := t_mul (by norm_num) tot2 tot31 rfl
private lemma tot63 : Nat.totient 63 = 36 := t_mul (by norm_num) tot9 tot7 rfl
private lemma tot65 : Nat.totient 65 = 48 := t_mul (by norm_num) tot5 tot13 rfl
private lemma tot69 : Nat.totient 69 = 44 := t_mul (by norm_num) tot3 tot23 rfl
private lemma tot72 : Nat.totient 72 = 24 := t_mul (by norm_num) tot8 tot9 rfl
private lemma tot74 : Nat.totient 74 = 36 := t_mul (by norm_num) tot2 tot37 rfl
private lemma tot75 : Nat.totient 75 = 40 := t_mul (by norm_num) tot3 tot25 rfl
private lemma tot76 : Nat.totient 76 = 36 := t_mul (by norm_num) tot4 tot19 rfl
private lemma tot77 : Nat.totient 77 = 60 := t_mul (by norm_num) tot7 tot11 rfl
private lemma tot80 : Nat.totient 80 = 32 := t_mul (by norm_num) tot16 tot5 rfl
private lemma tot82 : Nat.totient 82 = 40 := t_mul (by norm_num) tot2 tot41 rfl
private lemma tot85 : Nat.totient 85 = 64 := t_mul (by norm_num) tot5 tot17 rfl
private lemma tot87 : Nat.totient 87 = 56 := t_mul (by norm_num) tot3 tot29 rfl
private lemma tot88 : Nat.totient 88 = 40 := t_mul (by norm_num) tot8 tot11 rfl
private lemma tot91 : Nat.totient 91 = 72 := t_mul (by norm_num) tot7 tot13 rfl
private lemma tot92 : Nat.totient 92 = 44 := t_mul (by norm_num) tot4 tot23 rfl
private lemma tot93 : Nat.totient 93 = 60 := t_mul (by norm_num) tot3 tot31 rfl
private lemma tot94 : Nat.totient 94 = 46 := t_mul (by norm_num) tot2 tot47 rfl
private lemma tot95 : Nat.totient 95 = 72 := t_mul (by norm_num) tot5 tot19 rfl
private lemma tot96 : Nat.totient 96 = 32 := t_mul (by norm_num) tot32 tot3 rfl
private lemma tot98 : Nat.totient 98 = 42 := t_mul (by norm_num) tot2 tot49 rfl
private lemma tot99 : Nat.totient 99 = 60 := t_mul (by norm_num) tot9 tot11 rfl
private lemma tot100 : Nat.totient 100 = 40 := t_mul (by norm_num) tot4 tot25 rfl
private lemma tot104 : Nat.totient 104 = 48 := t_mul (by norm_num) tot8 tot13 rfl
private lemma tot105 : Nat.totient 105 = 48 := t_mul (by norm_num) tot3 tot35 rfl
private lemma tot108 : Nat.totient 108 = 36 := t_mul (by norm_num) tot4 tot27 rfl
private lemma tot111 : Nat.totient 111 = 72 := t_mul (by norm_num) tot3 tot37 rfl
private lemma tot112 : Nat.totient 112 = 48 := t_mul (by norm_num) tot16 tot7 rfl
private lemma tot115 : Nat.totient 115 = 88 := t_mul (by norm_num) tot5 tot23 rfl
private lemma tot116 : Nat.totient 116 = 56 := t_mul (by norm_num) tot4 tot29 rfl
private lemma tot117 : Nat.totient 117 = 72 := t_mul (by norm_num) tot9 tot13 rfl
private lemma tot118 : Nat.totient 118 = 58 := t_mul (by norm_num) tot2 tot59 rfl
private lemma tot119 : Nat.totient 119 = 96 := t_mul (by norm_num) tot7 tot17 rfl
private lemma tot122 : Nat.totient 122 = 60 := t_mul (by norm_num) tot2 tot61 rfl
private lemma tot123 : Nat.totient 123 = 80 := t_mul (by norm_num) tot3 tot41 rfl
private lemma tot124 : Nat.totient 124 = 60 := t_mul (by norm_num) tot4 tot31 rfl
private lemma tot129 : Nat.totient 129 = 84 := t_mul (by norm_num) tot3 tot43 rfl
private lemma tot130 : Nat.totient 130 = 48 := t_mul (by norm_num) tot2 tot65 rfl
private lemma tot132 : Nat.totient 132 = 40 := t_mul (by norm_num) tot4 tot33 rfl
private lemma tot133 : Nat.totient 133 = 108 := t_mul (by norm_num) tot7 tot19 rfl
private lemma tot134 : Nat.totient 134 = 66 := t_mul (by norm_num) tot2 tot67 rfl
private lemma tot135 : Nat.totient 135 = 72 := t_mul (by norm_num) tot27 tot5 rfl
private lemma tot136 : Nat.totient 136 = 64 := t_mul (by norm_num) tot8 tot17 rfl
private lemma tot142 : Nat.totient 142 = 70 := t_mul (by norm_num) tot2 tot71 rfl
private lemma tot143 : Nat.totient 143 = 120 := t_mul (by norm_num) tot11 tot13 rfl
private lemma tot144 : Nat.totient 144 = 48 := t_mul (by norm_num) tot16 tot9 rfl
private lemma tot145 : Nat.totient 145 = 112 := t_mul (by norm_num) tot5 tot29 rfl
private lemma tot146 : Nat.totient 146 = 72 := t_mul (by norm_num) tot2 tot73 rfl
private lemma tot147 : Nat.totient 147 = 84 := t_mul (by norm_num) tot3 tot49 rfl
private lemma tot148 : Nat.totient 148 = 72 := t_mul (by norm_num) tot4 tot37 rfl
private lemma tot150 : Nat.totient 150 = 40 := t_mul (by norm_num) tot2 tot75 rfl
private lemma tot152 : Nat.totient 152 = 72 := t_mul (by norm_num) tot8 tot19 rfl
private lemma tot153 : Nat.totient 153 = 96 := t_mul (by norm_num) tot9 tot17 rfl
private lemma tot154 : Nat.totient 154 = 60 := t_mul (by norm_num) tot2 tot77 rfl
private lemma tot155 : Nat.totient 155 = 120 := t_mul (by norm_num) tot5 tot31 rfl
private lemma tot156 : Nat.totient 156 = 48 := t_mul (by norm_num) tot4 tot39 rfl
private lemma tot158 : Nat.totient 158 = 78 := t_mul (by norm_num) tot2 tot79 rfl
private lemma tot159 : Nat.totient 159 = 104 := t_mul (by norm_num) tot3 tot53 rfl
private lemma tot160 : Nat.totient 160 = 64 := t_mul (by norm_num) tot32 tot5 rfl
private lemma tot161 : Nat.totient 161 = 132 := t_mul (by norm_num) tot7 tot23 rfl
private lemma tot162 : Nat.totient 162 = 54 := t_mul (by norm_num) tot2 tot81 rfl
private lemma tot164 : Nat.totient 164 = 80 := t_mul (by norm_num) tot4 tot41 rfl
private lemma tot166 : Nat.totient 166 = 82 := t_mul (by norm_num) tot2 tot83 rfl
private lemma tot168 : Nat.totient 168 = 48 := t_mul (by norm_num) tot8 tot21 rfl
private lemma tot171 : Nat.totient 171 = 108 := t_mul (by norm_num) tot9 tot19 rfl
private lemma tot172 : Nat.totient 172 = 84 := t_mul (by norm_num) tot4 tot43 rfl
private lemma tot175 : Nat.totient 175 = 120 := t_mul (by norm_num) tot25 tot7 rfl
private lemma tot176 : Nat.totient 176 = 80 := t_mul (by norm_num) tot16 tot11 rfl
private lemma tot177 : Nat.totient 177 = 116 := t_mul (by norm_num) tot3 tot59 rfl
private lemma tot178 : Nat.totient 178 = 88 := t_mul (by norm_num) tot2 tot89 rfl
private lemma tot182 : Nat.totient 182 = 72 := t_mul (by norm_num) tot2 tot91 rfl
private lemma tot183 : Nat.totient 183 = 120 := t_mul (by norm_num) tot3 tot61 rfl
private lemma tot184 : Nat.totient 184 = 88 := t_mul (by norm_num) tot8 tot23 rfl
private lemma tot185 : Nat.totient 185 = 144 := t_mul (by norm_num) tot5 tot37 rfl
private lemma tot187 : Nat.totient 187 = 160 := t_mul (by norm_num) tot11 tot17 rfl
private lemma tot189 : Nat.totient 189 = 108 := t_mul (by norm_num) tot27 tot7 rfl
private lemma tot192 : Nat.totient 192 = 64 := t_mul (by norm_num) tot64 tot3 rfl
private lemma tot194 : Nat.totient 194 = 96 := t_mul (by norm_num) tot2 tot97 rfl
private lemma tot196 : Nat.totient 196 = 84 := t_mul (by norm_num) tot4 tot49 rfl
private lemma tot200 : Nat.totient 200 = 80 := t_mul (by norm_num) tot8 tot25 rfl
private lemma tot201 : Nat.totient 201 = 132 := t_mul (by norm_num) tot3 tot67 rfl
private lemma tot202 : Nat.totient 202 = 100 := t_mul (by norm_num) tot2 tot101 rfl
private lemma tot203 : Nat.totient 203 = 168 := t_mul (by norm_num) tot7 tot29 rfl
private lemma tot205 : Nat.totient 205 = 160 := t_mul (by norm_num) tot5 tot41 rfl
private lemma tot206 : Nat.totient 206 = 102 := t_mul (by norm_num) tot2 tot103 rfl
private lemma tot207 : Nat.totient 207 = 132 := t_mul (by norm_num) tot9 tot23 rfl
private lemma tot208 : Nat.totient 208 = 96 := t_mul (by norm_num) tot16 tot13 rfl
private lemma tot209 : Nat.totient 209 = 180 := t_mul (by norm_num) tot11 tot19 rfl
private lemma tot210 : Nat.totient 210 = 48 := t_mul (by norm_num) tot2 tot105 rfl
private lemma tot212 : Nat.totient 212 = 104 := t_mul (by norm_num) tot4 tot53 rfl
private lemma tot213 : Nat.totient 213 = 140 := t_mul (by norm_num) tot3 tot71 rfl
private lemma tot214 : Nat.totient 214 = 106 := t_mul (by norm_num) tot2 tot107 rfl
private lemma tot215 : Nat.totient 215 = 168 := t_mul (by norm_num) tot5 tot43 rfl
private lemma tot216 : Nat.totient 216 = 72 := t_mul (by norm_num) tot8 tot27 rfl
private lemma tot217 : Nat.totient 217 = 180 := t_mul (by norm_num) tot7 tot31 rfl
private lemma tot218 : Nat.totient 218 = 108 := t_mul (by norm_num) tot2 tot109 rfl
private lemma tot219 : Nat.totient 219 = 144 := t_mul (by norm_num) tot3 tot73 rfl
private lemma tot221 : Nat.totient 221 = 192 := t_mul (by norm_num) tot13 tot17 rfl
private lemma tot224 : Nat.totient 224 = 96 := t_mul (by norm_num) tot32 tot7 rfl
private lemma tot225 : Nat.totient 225 = 120 := t_mul (by norm_num) tot9 tot25 rfl
private lemma tot226 : Nat.totient 226 = 112 := t_mul (by norm_num) tot2 tot113 rfl
private lemma tot228 : Nat.totient 228 = 72 := t_mul (by norm_num) tot4 tot57 rfl
private lemma tot230 : Nat.totient 230 = 88 := t_mul (by norm_num) tot2 tot115 rfl
private lemma tot232 : Nat.totient 232 = 112 := t_mul (by norm_num) tot8 tot29 rfl
private lemma tot234 : Nat.totient 234 = 72 := t_mul (by norm_num) tot2 tot117 rfl
private lemma tot236 : Nat.totient 236 = 116 := t_mul (by norm_num) tot4 tot59 rfl
private lemma tot237 : Nat.totient 237 = 156 := t_mul (by norm_num) tot3 tot79 rfl
private lemma tot238 : Nat.totient 238 = 96 := t_mul (by norm_num) tot2 tot119 rfl
private lemma tot242 : Nat.totient 242 = 110 := t_mul (by norm_num) tot2 tot121 rfl
private lemma tot244 : Nat.totient 244 = 120 := t_mul (by norm_num) tot4 tot61 rfl
private lemma tot245 : Nat.totient 245 = 168 := t_mul (by norm_num) tot5 tot49 rfl
private lemma tot246 : Nat.totient 246 = 80 := t_mul (by norm_num) tot2 tot123 rfl
private lemma tot247 : Nat.totient 247 = 216 := t_mul (by norm_num) tot13 tot19 rfl
private lemma tot248 : Nat.totient 248 = 120 := t_mul (by norm_num) tot8 tot31 rfl
private lemma tot249 : Nat.totient 249 = 164 := t_mul (by norm_num) tot3 tot83 rfl
private lemma tot250 : Nat.totient 250 = 100 := t_mul (by norm_num) tot2 tot125 rfl
private lemma tot252 : Nat.totient 252 = 72 := t_mul (by norm_num) tot4 tot63 rfl
private lemma tot253 : Nat.totient 253 = 220 := t_mul (by norm_num) tot11 tot23 rfl
private lemma tot254 : Nat.totient 254 = 126 := t_mul (by norm_num) tot2 tot127 rfl
private lemma tot255 : Nat.totient 255 = 128 := t_mul (by norm_num) tot3 tot85 rfl
private lemma tot258 : Nat.totient 258 = 84 := t_mul (by norm_num) tot2 tot129 rfl
private lemma tot259 : Nat.totient 259 = 216 := t_mul (by norm_num) tot7 tot37 rfl
private lemma tot260 : Nat.totient 260 = 96 := t_mul (by norm_num) tot4 tot65 rfl
private lemma tot261 : Nat.totient 261 = 168 := t_mul (by norm_num) tot9 tot29 rfl
private lemma tot264 : Nat.totient 264 = 80 := t_mul (by norm_num) tot8 tot33 rfl
private lemma tot265 : Nat.totient 265 = 208 := t_mul (by norm_num) tot5 tot53 rfl
private lemma tot266 : Nat.totient 266 = 108 := t_mul (by norm_num) tot2 tot133 rfl
private lemma tot267 : Nat.totient 267 = 176 := t_mul (by norm_num) tot3 tot89 rfl
private lemma tot268 : Nat.totient 268 = 132 := t_mul (by norm_num) tot4 tot67 rfl
private lemma tot272 : Nat.totient 272 = 128 := t_mul (by norm_num) tot16 tot17 rfl
private lemma tot273 : Nat.totient 273 = 144 := t_mul (by norm_num) tot3 tot91 rfl
private lemma tot274 : Nat.totient 274 = 136 := t_mul (by norm_num) tot2 tot137 rfl
private lemma tot275 : Nat.totient 275 = 200 := t_mul (by norm_num) tot25 tot11 rfl
private lemma tot278 : Nat.totient 278 = 138 := t_mul (by norm_num) tot2 tot139 rfl
private lemma tot279 : Nat.totient 279 = 180 := t_mul (by norm_num) tot9 tot31 rfl
private lemma tot280 : Nat.totient 280 = 96 := t_mul (by norm_num) tot8 tot35 rfl
private lemma tot284 : Nat.totient 284 = 140 := t_mul (by norm_num) tot4 tot71 rfl
private lemma tot285 : Nat.totient 285 = 144 := t_mul (by norm_num) tot3 tot95 rfl
private lemma tot286 : Nat.totient 286 = 120 := t_mul (by norm_num) tot2 tot143 rfl
private lemma tot287 : Nat.totient 287 = 240 := t_mul (by norm_num) tot7 tot41 rfl
private lemma tot288 : Nat.totient 288 = 96 := t_mul (by norm_num) tot32 tot9 rfl
private lemma tot290 : Nat.totient 290 = 112 := t_mul (by norm_num) tot2 tot145 rfl
private lemma tot291 : Nat.totient 291 = 192 := t_mul (by norm_num) tot3 tot97 rfl
private lemma tot292 : Nat.totient 292 = 144 := t_mul (by norm_num) tot4 tot73 rfl
private lemma tot294 : Nat.totient 294 = 84 := t_mul (by norm_num) tot2 tot147 rfl
private lemma tot296 : Nat.totient 296 = 144 := t_mul (by norm_num) tot8 tot37 rfl
private lemma tot297 : Nat.totient 297 = 180 := t_mul (by norm_num) tot27 tot11 rfl
private lemma tot298 : Nat.totient 298 = 148 := t_mul (by norm_num) tot2 tot149 rfl
private lemma tot299 : Nat.totient 299 = 264 := t_mul (by norm_num) tot13 tot23 rfl
private lemma tot301 : Nat.totient 301 = 252 := t_mul (by norm_num) tot7 tot43 rfl
private lemma tot302 : Nat.totient 302 = 150 := t_mul (by norm_num) tot2 tot151 rfl
private lemma tot304 : Nat.totient 304 = 144 := t_mul (by norm_num) tot16 tot19 rfl
private lemma tot305 : Nat.totient 305 = 240 := t_mul (by norm_num) tot5 tot61 rfl
private lemma tot306 : Nat.totient 306 = 96 := t_mul (by norm_num) tot2 tot153 rfl
private lemma tot312 : Nat.totient 312 = 96 := t_mul (by norm_num) tot8 tot39 rfl
private lemma tot314 : Nat.totient 314 = 156 := t_mul (by norm_num) tot2 tot157 rfl
private lemma tot315 : Nat.totient 315 = 144 := t_mul (by norm_num) tot9 tot35 rfl
private lemma tot316 : Nat.totient 316 = 156 := t_mul (by norm_num) tot4 tot79 rfl
private lemma tot318 : Nat.totient 318 = 104 := t_mul (by norm_num) tot2 tot159 rfl
private lemma tot319 : Nat.totient 319 = 280 := t_mul (by norm_num) tot11 tot29 rfl
private lemma tot320 : Nat.totient 320 = 128 := t_mul (by norm_num) tot64 tot5 rfl
private lemma tot324 : Nat.totient 324 = 108 := t_mul (by norm_num) tot4 tot81 rfl
private lemma tot325 : Nat.totient 325 = 240 := t_mul (by norm_num) tot25 tot13 rfl
private lemma tot327 : Nat.totient 327 = 216 := t_mul (by norm_num) tot3 tot109 rfl
private lemma tot328 : Nat.totient 328 = 160 := t_mul (by norm_num) tot8 tot41 rfl
private lemma tot329 : Nat.totient 329 = 276 := t_mul (by norm_num) tot7 tot47 rfl
private lemma tot332 : Nat.totient 332 = 164 := t_mul (by norm_num) tot4 tot83 rfl
private lemma tot333 : Nat.totient 333 = 216 := t_mul (by norm_num) tot9 tot37 rfl
private lemma tot335 : Nat.totient 335 = 264 := t_mul (by norm_num) tot5 tot67 rfl
private lemma tot338 : Nat.totient 338 = 156 := t_mul (by norm_num) tot2 tot169 rfl
private lemma tot339 : Nat.totient 339 = 224 := t_mul (by norm_num) tot3 tot113 rfl
private lemma tot340 : Nat.totient 340 = 128 := t_mul (by norm_num) tot4 tot85 rfl
private lemma tot342 : Nat.totient 342 = 108 := t_mul (by norm_num) tot2 tot171 rfl
private lemma tot344 : Nat.totient 344 = 168 := t_mul (by norm_num) tot8 tot43 rfl
private lemma tot346 : Nat.totient 346 = 172 := t_mul (by norm_num) tot2 tot173 rfl
private lemma tot348 : Nat.totient 348 = 112 := t_mul (by norm_num) tot4 tot87 rfl
private lemma tot350 : Nat.totient 350 = 120 := t_mul (by norm_num) tot2 tot175 rfl
private lemma tot351 : Nat.totient 351 = 216 := t_mul (by norm_num) tot27 tot13 rfl
private lemma tot352 : Nat.totient 352 = 160 := t_mul (by norm_num) tot32 tot11 rfl
private lemma tot355 : Nat.totient 355 = 280 := t_mul (by norm_num) tot5 tot71 rfl
private lemma tot356 : Nat.totient 356 = 176 := t_mul (by norm_num) tot4 tot89 rfl
private lemma tot360 : Nat.totient 360 = 96 := t_mul (by norm_num) tot8 tot45 rfl
private lemma tot362 : Nat.totient 362 = 180 := t_mul (by norm_num) tot2 tot181 rfl
private lemma tot369 : Nat.totient 369 = 240 := t_mul (by norm_num) tot9 tot41 rfl
private lemma tot372 : Nat.totient 372 = 120 := t_mul (by norm_num) tot4 tot93 rfl
private lemma tot375 : Nat.totient 375 = 200 := t_mul (by norm_num) tot3 tot125 rfl
private lemma tot377 : Nat.totient 377 = 336 := t_mul (by norm_num) tot13 tot29 rfl
private lemma tot378 : Nat.totient 378 = 108 := t_mul (by norm_num) tot2 tot189 rfl
private lemma tot381 : Nat.totient 381 = 252 := t_mul (by norm_num) tot3 tot127 rfl
private lemma tot382 : Nat.totient 382 = 190 := t_mul (by norm_num) tot2 tot191 rfl
private lemma tot384 : Nat.totient 384 = 128 := t_mul (by norm_num) tot128 tot3 rfl
private lemma tot387 : Nat.totient 387 = 252 := t_mul (by norm_num) tot9 tot43 rfl
private lemma tot392 : Nat.totient 392 = 168 := t_mul (by norm_num) tot8 tot49 rfl
private lemma tot393 : Nat.totient 393 = 260 := t_mul (by norm_num) tot3 tot131 rfl
private lemma tot394 : Nat.totient 394 = 196 := t_mul (by norm_num) tot2 tot197 rfl
private lemma tot396 : Nat.totient 396 = 120 := t_mul (by norm_num) tot4 tot99 rfl
private lemma tot398 : Nat.totient 398 = 198 := t_mul (by norm_num) tot2 tot199 rfl
private lemma tot399 : Nat.totient 399 = 216 := t_mul (by norm_num) tot3 tot133 rfl
private lemma tot400 : Nat.totient 400 = 160 := t_mul (by norm_num) tot16 tot25 rfl
private lemma tot402 : Nat.totient 402 = 132 := t_mul (by norm_num) tot2 tot201 rfl
private lemma tot404 : Nat.totient 404 = 200 := t_mul (by norm_num) tot4 tot101 rfl
private lemma tot405 : Nat.totient 405 = 216 := t_mul (by norm_num) tot81 tot5 rfl
private lemma tot408 : Nat.totient 408 = 128 := t_mul (by norm_num) tot8 tot51 rfl
private lemma tot410 : Nat.totient 410 = 160 := t_mul (by norm_num) tot2 tot205 rfl
private lemma tot411 : Nat.totient 411 = 272 := t_mul (by norm_num) tot3 tot137 rfl
private lemma tot412 : Nat.totient 412 = 204 := t_mul (by norm_num) tot4 tot103 rfl
private lemma tot413 : Nat.totient 413 = 348 := t_mul (by norm_num) tot7 tot59 rfl
private lemma tot414 : Nat.totient 414 = 132 := t_mul (by norm_num) tot2 tot207 rfl
private lemma tot415 : Nat.totient 415 = 328 := t_mul (by norm_num) tot5 tot83 rfl
private lemma tot417 : Nat.totient 417 = 276 := t_mul (by norm_num) tot3 tot139 rfl
private lemma tot422 : Nat.totient 422 = 210 := t_mul (by norm_num) tot2 tot211 rfl
private lemma tot423 : Nat.totient 423 = 276 := t_mul (by norm_num) tot9 tot47 rfl
private lemma tot424 : Nat.totient 424 = 208 := t_mul (by norm_num) tot8 tot53 rfl
private lemma tot425 : Nat.totient 425 = 320 := t_mul (by norm_num) tot25 tot17 rfl
private lemma tot427 : Nat.totient 427 = 360 := t_mul (by norm_num) tot7 tot61 rfl
private lemma tot432 : Nat.totient 432 = 144 := t_mul (by norm_num) tot16 tot27 rfl
private lemma tot436 : Nat.totient 436 = 216 := t_mul (by norm_num) tot4 tot109 rfl
private lemma tot441 : Nat.totient 441 = 252 := t_mul (by norm_num) tot9 tot49 rfl
private lemma tot448 : Nat.totient 448 = 192 := t_mul (by norm_num) tot64 tot7 rfl
private lemma tot450 : Nat.totient 450 = 120 := t_mul (by norm_num) tot2 tot225 rfl
private lemma tot451 : Nat.totient 451 = 400 := t_mul (by norm_num) tot11 tot41 rfl
private lemma tot453 : Nat.totient 453 = 300 := t_mul (by norm_num) tot3 tot151 rfl
private lemma tot458 : Nat.totient 458 = 228 := t_mul (by norm_num) tot2 tot229 rfl
private lemma tot459 : Nat.totient 459 = 288 := t_mul (by norm_num) tot27 tot17 rfl
private lemma tot460 : Nat.totient 460 = 176 := t_mul (by norm_num) tot4 tot115 rfl
private lemma tot464 : Nat.totient 464 = 224 := t_mul (by norm_num) tot16 tot29 rfl
private lemma tot469 : Nat.totient 469 = 396 := t_mul (by norm_num) tot7 tot67 rfl
private lemma tot473 : Nat.totient 473 = 420 := t_mul (by norm_num) tot11 tot43 rfl
private lemma tot474 : Nat.totient 474 = 156 := t_mul (by norm_num) tot2 tot237 rfl
private lemma tot477 : Nat.totient 477 = 312 := t_mul (by norm_num) tot9 tot53 rfl
private lemma tot478 : Nat.totient 478 = 238 := t_mul (by norm_num) tot2 tot239 rfl
private lemma tot480 : Nat.totient 480 = 128 := t_mul (by norm_num) tot32 tot15 rfl
private lemma tot481 : Nat.totient 481 = 432 := t_mul (by norm_num) tot13 tot37 rfl
private lemma tot482 : Nat.totient 482 = 240 := t_mul (by norm_num) tot2 tot241 rfl
private lemma tot484 : Nat.totient 484 = 220 := t_mul (by norm_num) tot4 tot121 rfl
private lemma tot488 : Nat.totient 488 = 240 := t_mul (by norm_num) tot8 tot61 rfl
private lemma tot489 : Nat.totient 489 = 324 := t_mul (by norm_num) tot3 tot163 rfl
private lemma tot492 : Nat.totient 492 = 160 := t_mul (by norm_num) tot4 tot123 rfl
private lemma tot493 : Nat.totient 493 = 448 := t_mul (by norm_num) tot17 tot29 rfl
private lemma tot494 : Nat.totient 494 = 216 := t_mul (by norm_num) tot2 tot247 rfl
private lemma tot496 : Nat.totient 496 = 240 := t_mul (by norm_num) tot16 tot31 rfl
private lemma tot497 : Nat.totient 497 = 420 := t_mul (by norm_num) tot7 tot71 rfl
private lemma tot498 : Nat.totient 498 = 164 := t_mul (by norm_num) tot2 tot249 rfl
private lemma tot500 : Nat.totient 500 = 200 := t_mul (by norm_num) tot4 tot125 rfl
private lemma tot502 : Nat.totient 502 = 250 := t_mul (by norm_num) tot2 tot251 rfl
private lemma tot505 : Nat.totient 505 = 400 := t_mul (by norm_num) tot5 tot101 rfl
private lemma tot511 : Nat.totient 511 = 432 := t_mul (by norm_num) tot7 tot73 rfl
private lemma tot513 : Nat.totient 513 = 324 := t_mul (by norm_num) tot27 tot19 rfl
private lemma tot515 : Nat.totient 515 = 408 := t_mul (by norm_num) tot5 tot103 rfl
private lemma tot522 : Nat.totient 522 = 168 := t_mul (by norm_num) tot2 tot261 rfl
private lemma tot524 : Nat.totient 524 = 260 := t_mul (by norm_num) tot4 tot131 rfl
private lemma tot527 : Nat.totient 527 = 480 := t_mul (by norm_num) tot17 tot31 rfl
private lemma tot530 : Nat.totient 530 = 208 := t_mul (by norm_num) tot2 tot265 rfl
private lemma tot531 : Nat.totient 531 = 348 := t_mul (by norm_num) tot9 tot59 rfl
private lemma tot532 : Nat.totient 532 = 216 := t_mul (by norm_num) tot4 tot133 rfl
private lemma tot533 : Nat.totient 533 = 480 := t_mul (by norm_num) tot13 tot41 rfl
private lemma tot536 : Nat.totient 536 = 264 := t_mul (by norm_num) tot8 tot67 rfl
private lemma tot539 : Nat.totient 539 = 420 := t_mul (by norm_num) tot49 tot11 rfl
private lemma tot540 : Nat.totient 540 = 144 := t_mul (by norm_num) tot4 tot135 rfl
private lemma tot543 : Nat.totient 543 = 360 := t_mul (by norm_num) tot3 tot181 rfl
private lemma tot544 : Nat.totient 544 = 256 := t_mul (by norm_num) tot32 tot17 rfl
private lemma tot545 : Nat.totient 545 = 432 := t_mul (by norm_num) tot5 tot109 rfl
private lemma tot548 : Nat.totient 548 = 272 := t_mul (by norm_num) tot4 tot137 rfl
private lemma tot551 : Nat.totient 551 = 504 := t_mul (by norm_num) tot19 tot29 rfl
private lemma tot553 : Nat.totient 553 = 468 := t_mul (by norm_num) tot7 tot79 rfl
private lemma tot554 : Nat.totient 554 = 276 := t_mul (by norm_num) tot2 tot277 rfl
private lemma tot556 : Nat.totient 556 = 276 := t_mul (by norm_num) tot4 tot139 rfl
private lemma tot558 : Nat.totient 558 = 180 := t_mul (by norm_num) tot2 tot279 rfl
private lemma tot559 : Nat.totient 559 = 504 := t_mul (by norm_num) tot13 tot43 rfl
private lemma tot561 : Nat.totient 561 = 320 := t_mul (by norm_num) tot3 tot187 rfl
private lemma tot562 : Nat.totient 562 = 280 := t_mul (by norm_num) tot2 tot281 rfl
private lemma tot565 : Nat.totient 565 = 448 := t_mul (by norm_num) tot5 tot113 rfl
private lemma tot567 : Nat.totient 567 = 324 := t_mul (by norm_num) tot81 tot7 rfl
private lemma tot568 : Nat.totient 568 = 280 := t_mul (by norm_num) tot8 tot71 rfl
private lemma tot573 : Nat.totient 573 = 380 := t_mul (by norm_num) tot3 tot191 rfl
private lemma tot574 : Nat.totient 574 = 240 := t_mul (by norm_num) tot2 tot287 rfl
private lemma tot575 : Nat.totient 575 = 440 := t_mul (by norm_num) tot25 tot23 rfl
private lemma tot576 : Nat.totient 576 = 192 := t_mul (by norm_num) tot64 tot9 rfl
private lemma tot578 : Nat.totient 578 = 272 := t_mul (by norm_num) tot2 tot289 rfl
private lemma tot583 : Nat.totient 583 = 520 := t_mul (by norm_num) tot11 tot53 rfl
private lemma tot584 : Nat.totient 584 = 288 := t_mul (by norm_num) tot8 tot73 rfl
private lemma tot591 : Nat.totient 591 = 392 := t_mul (by norm_num) tot3 tot197 rfl
private lemma tot592 : Nat.totient 592 = 288 := t_mul (by norm_num) tot16 tot37 rfl
private lemma tot594 : Nat.totient 594 = 180 := t_mul (by norm_num) tot2 tot297 rfl
private lemma tot596 : Nat.totient 596 = 296 := t_mul (by norm_num) tot4 tot149 rfl
private lemma tot597 : Nat.totient 597 = 396 := t_mul (by norm_num) tot3 tot199 rfl
private lemma tot598 : Nat.totient 598 = 264 := t_mul (by norm_num) tot2 tot299 rfl
private lemma tot603 : Nat.totient 603 = 396 := t_mul (by norm_num) tot9 tot67 rfl
private lemma tot604 : Nat.totient 604 = 300 := t_mul (by norm_num) tot4 tot151 rfl
private lemma tot608 : Nat.totient 608 = 288 := t_mul (by norm_num) tot32 tot19 rfl
private lemma tot611 : Nat.totient 611 = 552 := t_mul (by norm_num) tot13 tot47 rfl
private lemma tot620 : Nat.totient 620 = 240 := t_mul (by norm_num) tot4 tot155 rfl
private lemma tot621 : Nat.totient 621 = 396 := t_mul (by norm_num) tot27 tot23 rfl
private lemma tot623 : Nat.totient 623 = 528 := t_mul (by norm_num) tot7 tot89 rfl
private lemma tot624 : Nat.totient 624 = 192 := t_mul (by norm_num) tot16 tot39 rfl
private lemma tot626 : Nat.totient 626 = 312 := t_mul (by norm_num) tot2 tot313 rfl
private lemma tot628 : Nat.totient 628 = 312 := t_mul (by norm_num) tot4 tot157 rfl
private lemma tot629 : Nat.totient 629 = 576 := t_mul (by norm_num) tot17 tot37 rfl
private lemma tot632 : Nat.totient 632 = 312 := t_mul (by norm_num) tot8 tot79 rfl
private lemma tot633 : Nat.totient 633 = 420 := t_mul (by norm_num) tot3 tot211 rfl
private lemma tot634 : Nat.totient 634 = 316 := t_mul (by norm_num) tot2 tot317 rfl
private lemma tot635 : Nat.totient 635 = 504 := t_mul (by norm_num) tot5 tot127 rfl
private lemma tot637 : Nat.totient 637 = 504 := t_mul (by norm_num) tot49 tot13 rfl
private lemma tot639 : Nat.totient 639 = 420 := t_mul (by norm_num) tot9 tot71 rfl
private lemma tot640 : Nat.totient 640 = 256 := t_mul (by norm_num) tot128 tot5 rfl
private lemma tot648 : Nat.totient 648 = 216 := t_mul (by norm_num) tot8 tot81 rfl
private lemma tot649 : Nat.totient 649 = 580 := t_mul (by norm_num) tot11 tot59 rfl
private lemma tot652 : Nat.totient 652 = 324 := t_mul (by norm_num) tot4 tot163 rfl
private lemma tot655 : Nat.totient 655 = 520 := t_mul (by norm_num) tot5 tot131 rfl
private lemma tot656 : Nat.totient 656 = 320 := t_mul (by norm_num) tot16 tot41 rfl
private lemma tot657 : Nat.totient 657 = 432 := t_mul (by norm_num) tot9 tot73 rfl
private lemma tot663 : Nat.totient 663 = 384 := t_mul (by norm_num) tot3 tot221 rfl
private lemma tot664 : Nat.totient 664 = 328 := t_mul (by norm_num) tot8 tot83 rfl
private lemma tot666 : Nat.totient 666 = 216 := t_mul (by norm_num) tot2 tot333 rfl
private lemma tot668 : Nat.totient 668 = 332 := t_mul (by norm_num) tot4 tot167 rfl
private lemma tot669 : Nat.totient 669 = 444 := t_mul (by norm_num) tot3 tot223 rfl
private lemma tot672 : Nat.totient 672 = 192 := t_mul (by norm_num) tot32 tot21 rfl
private lemma tot674 : Nat.totient 674 = 336 := t_mul (by norm_num) tot2 tot337 rfl
private lemma tot675 : Nat.totient 675 = 360 := t_mul (by norm_num) tot27 tot25 rfl
private lemma tot676 : Nat.totient 676 = 312 := t_mul (by norm_num) tot4 tot169 rfl
private lemma tot679 : Nat.totient 679 = 576 := t_mul (by norm_num) tot7 tot97 rfl
private lemma tot681 : Nat.totient 681 = 452 := t_mul (by norm_num) tot3 tot227 rfl
private lemma tot684 : Nat.totient 684 = 216 := t_mul (by norm_num) tot4 tot171 rfl
private lemma tot685 : Nat.totient 685 = 544 := t_mul (by norm_num) tot5 tot137 rfl
private lemma tot687 : Nat.totient 687 = 456 := t_mul (by norm_num) tot3 tot229 rfl
private lemma tot688 : Nat.totient 688 = 336 := t_mul (by norm_num) tot16 tot43 rfl
private lemma tot692 : Nat.totient 692 = 344 := t_mul (by norm_num) tot4 tot173 rfl
private lemma tot695 : Nat.totient 695 = 552 := t_mul (by norm_num) tot5 tot139 rfl
private lemma tot698 : Nat.totient 698 = 348 := t_mul (by norm_num) tot2 tot349 rfl
private lemma tot704 : Nat.totient 704 = 320 := t_mul (by norm_num) tot64 tot11 rfl
private lemma tot711 : Nat.totient 711 = 468 := t_mul (by norm_num) tot9 tot79 rfl
private lemma tot712 : Nat.totient 712 = 352 := t_mul (by norm_num) tot8 tot89 rfl
private lemma tot715 : Nat.totient 715 = 480 := t_mul (by norm_num) tot5 tot143 rfl
private lemma tot716 : Nat.totient 716 = 356 := t_mul (by norm_num) tot4 tot179 rfl
private lemma tot717 : Nat.totient 717 = 476 := t_mul (by norm_num) tot3 tot239 rfl
private lemma tot720 : Nat.totient 720 = 192 := t_mul (by norm_num) tot16 tot45 rfl
private lemma tot723 : Nat.totient 723 = 480 := t_mul (by norm_num) tot3 tot241 rfl
private lemma tot724 : Nat.totient 724 = 360 := t_mul (by norm_num) tot4 tot181 rfl
private lemma tot725 : Nat.totient 725 = 560 := t_mul (by norm_num) tot25 tot29 rfl
private lemma tot735 : Nat.totient 735 = 336 := t_mul (by norm_num) tot3 tot245 rfl
private lemma tot741 : Nat.totient 741 = 432 := t_mul (by norm_num) tot3 tot247 rfl
private lemma tot744 : Nat.totient 744 = 240 := t_mul (by norm_num) tot8 tot93 rfl
private lemma tot746 : Nat.totient 746 = 372 := t_mul (by norm_num) tot2 tot373 rfl
private lemma tot747 : Nat.totient 747 = 492 := t_mul (by norm_num) tot9 tot83 rfl
private lemma tot752 : Nat.totient 752 = 368 := t_mul (by norm_num) tot16 tot47 rfl
private lemma tot753 : Nat.totient 753 = 500 := t_mul (by norm_num) tot3 tot251 rfl
private lemma tot754 : Nat.totient 754 = 336 := t_mul (by norm_num) tot2 tot377 rfl
private lemma tot759 : Nat.totient 759 = 440 := t_mul (by norm_num) tot3 tot253 rfl
private lemma tot764 : Nat.totient 764 = 380 := t_mul (by norm_num) tot4 tot191 rfl
private lemma tot765 : Nat.totient 765 = 384 := t_mul (by norm_num) tot9 tot85 rfl
private lemma tot768 : Nat.totient 768 = 256 := t_mul (by norm_num) tot256 tot3 rfl
private lemma tot771 : Nat.totient 771 = 512 := t_mul (by norm_num) tot3 tot257 rfl
private lemma tot772 : Nat.totient 772 = 384 := t_mul (by norm_num) tot4 tot193 rfl
private lemma tot776 : Nat.totient 776 = 384 := t_mul (by norm_num) tot8 tot97 rfl
private lemma tot777 : Nat.totient 777 = 432 := t_mul (by norm_num) tot3 tot259 rfl
private lemma tot783 : Nat.totient 783 = 504 := t_mul (by norm_num) tot27 tot29 rfl
private lemma tot784 : Nat.totient 784 = 336 := t_mul (by norm_num) tot16 tot49 rfl
private lemma tot788 : Nat.totient 788 = 392 := t_mul (by norm_num) tot4 tot197 rfl
private lemma tot789 : Nat.totient 789 = 524 := t_mul (by norm_num) tot3 tot263 rfl
private lemma tot794 : Nat.totient 794 = 396 := t_mul (by norm_num) tot2 tot397 rfl
private lemma tot795 : Nat.totient 795 = 416 := t_mul (by norm_num) tot3 tot265 rfl
private lemma tot796 : Nat.totient 796 = 396 := t_mul (by norm_num) tot4 tot199 rfl
private lemma tot800 : Nat.totient 800 = 320 := t_mul (by norm_num) tot32 tot25 rfl
private lemma tot801 : Nat.totient 801 = 528 := t_mul (by norm_num) tot9 tot89 rfl
private lemma tot802 : Nat.totient 802 = 400 := t_mul (by norm_num) tot2 tot401 rfl
private lemma tot805 : Nat.totient 805 = 528 := t_mul (by norm_num) tot5 tot161 rfl
private lemma tot807 : Nat.totient 807 = 536 := t_mul (by norm_num) tot3 tot269 rfl
private lemma tot808 : Nat.totient 808 = 400 := t_mul (by norm_num) tot8 tot101 rfl
private lemma tot813 : Nat.totient 813 = 540 := t_mul (by norm_num) tot3 tot271 rfl
private lemma tot816 : Nat.totient 816 = 256 := t_mul (by norm_num) tot16 tot51 rfl
private lemma tot818 : Nat.totient 818 = 408 := t_mul (by norm_num) tot2 tot409 rfl
private lemma tot819 : Nat.totient 819 = 432 := t_mul (by norm_num) tot9 tot91 rfl
private lemma tot824 : Nat.totient 824 = 408 := t_mul (by norm_num) tot8 tot103 rfl
private lemma tot825 : Nat.totient 825 = 400 := t_mul (by norm_num) tot3 tot275 rfl
private lemma tot826 : Nat.totient 826 = 348 := t_mul (by norm_num) tot2 tot413 rfl
private lemma tot831 : Nat.totient 831 = 552 := t_mul (by norm_num) tot3 tot277 rfl
private lemma tot832 : Nat.totient 832 = 384 := t_mul (by norm_num) tot64 tot13 rfl
private lemma tot834 : Nat.totient 834 = 276 := t_mul (by norm_num) tot2 tot417 rfl
private lemma tot836 : Nat.totient 836 = 360 := t_mul (by norm_num) tot4 tot209 rfl
private lemma tot837 : Nat.totient 837 = 540 := t_mul (by norm_num) tot27 tot31 rfl
private lemma tot842 : Nat.totient 842 = 420 := t_mul (by norm_num) tot2 tot421 rfl
private lemma tot843 : Nat.totient 843 = 560 := t_mul (by norm_num) tot3 tot281 rfl
private lemma tot844 : Nat.totient 844 = 420 := t_mul (by norm_num) tot4 tot211 rfl
private lemma tot848 : Nat.totient 848 = 416 := t_mul (by norm_num) tot16 tot53 rfl
private lemma tot849 : Nat.totient 849 = 564 := t_mul (by norm_num) tot3 tot283 rfl
private lemma tot850 : Nat.totient 850 = 320 := t_mul (by norm_num) tot2 tot425 rfl
private lemma tot852 : Nat.totient 852 = 280 := t_mul (by norm_num) tot4 tot213 rfl
private lemma tot854 : Nat.totient 854 = 360 := t_mul (by norm_num) tot2 tot427 rfl
private lemma tot855 : Nat.totient 855 = 432 := t_mul (by norm_num) tot9 tot95 rfl
private lemma tot856 : Nat.totient 856 = 424 := t_mul (by norm_num) tot8 tot107 rfl
private lemma tot864 : Nat.totient 864 = 288 := t_mul (by norm_num) tot32 tot27 rfl
private lemma tot866 : Nat.totient 866 = 432 := t_mul (by norm_num) tot2 tot433 rfl
private lemma tot867 : Nat.totient 867 = 544 := t_mul (by norm_num) tot3 tot289 rfl
private lemma tot868 : Nat.totient 868 = 360 := t_mul (by norm_num) tot4 tot217 rfl
private lemma tot872 : Nat.totient 872 = 432 := t_mul (by norm_num) tot8 tot109 rfl
private lemma tot873 : Nat.totient 873 = 576 := t_mul (by norm_num) tot9 tot97 rfl
private lemma tot891 : Nat.totient 891 = 540 := t_mul (by norm_num) tot81 tot11 rfl
private lemma tot892 : Nat.totient 892 = 444 := t_mul (by norm_num) tot4 tot223 rfl
private lemma tot896 : Nat.totient 896 = 384 := t_mul (by norm_num) tot128 tot7 rfl
private lemma tot897 : Nat.totient 897 = 528 := t_mul (by norm_num) tot3 tot299 rfl
private lemma tot898 : Nat.totient 898 = 448 := t_mul (by norm_num) tot2 tot449 rfl
private lemma tot900 : Nat.totient 900 = 240 := t_mul (by norm_num) tot4 tot225 rfl
private lemma tot902 : Nat.totient 902 = 400 := t_mul (by norm_num) tot2 tot451 rfl
private lemma tot903 : Nat.totient 903 = 504 := t_mul (by norm_num) tot3 tot301 rfl
private lemma tot904 : Nat.totient 904 = 448 := t_mul (by norm_num) tot8 tot113 rfl
private lemma tot908 : Nat.totient 908 = 452 := t_mul (by norm_num) tot4 tot227 rfl
private lemma tot914 : Nat.totient 914 = 456 := t_mul (by norm_num) tot2 tot457 rfl
private lemma tot915 : Nat.totient 915 = 480 := t_mul (by norm_num) tot3 tot305 rfl
private lemma tot916 : Nat.totient 916 = 456 := t_mul (by norm_num) tot4 tot229 rfl
private lemma tot922 : Nat.totient 922 = 460 := t_mul (by norm_num) tot2 tot461 rfl
private lemma tot928 : Nat.totient 928 = 448 := t_mul (by norm_num) tot32 tot29 rfl
private lemma tot932 : Nat.totient 932 = 464 := t_mul (by norm_num) tot4 tot233 rfl
private lemma tot956 : Nat.totient 956 = 476 := t_mul (by norm_num) tot4 tot239 rfl
private lemma tot957 : Nat.totient 957 = 560 := t_mul (by norm_num) tot3 tot319 rfl
private lemma tot964 : Nat.totient 964 = 480 := t_mul (by norm_num) tot4 tot241 rfl

private lemma wit_ok {n k m phik phim p0 q0 v1 v2 : ℕ} (hkm : k + m = n) (hk : 0 < k) (hm : 2 < m)
    (htk : Nat.totient k = phik) (htm : Nat.totient m = phim)
    (hp_eq : phik + phim / 2 + 1 = p0) (hp : p0.Prime) (hpr : pr p0 = q0)
    (hv1_eq : q0 - p0 + 1 = v1) (hv1 : v1.Prime)
    (hv2_eq : p0 * (p0 + 1) - q0 = v2) (hv2 : v2.Prime) : 0 < a n := by
  apply pos_a_of_mem (k := k) (m := m)
  refine ⟨hkm, hk, hm, ?_, ?_, ?_⟩
  · have : p k m = p0 := by rw [p, htk, htm]; exact hp_eq
    rwa [this]
  · have hpk : p k m = p0 := by rw [p, htk, htm]; exact hp_eq
    rw [hpk, hpr, hv1_eq]; exact hv1
  · have hpk : p k m = p0 := by rw [p, htk, htm]; exact hp_eq
    rw [hpk, hpr, hv2_eq]; exact hv2

private lemma solve0 (n : ℕ) (l0 : 85 ≤ n) (r0 : n < 180) : 0 < a n := by
  rcases Nat.lt_or_ge n 133 with r1 | l1
  · rcases Nat.lt_or_ge n 109 with r2 | l2
    · rcases Nat.lt_or_ge n 97 with r3 | l3
      · rcases Nat.lt_or_ge n 91 with r4 | l4
        · rcases Nat.lt_or_ge n 88 with r5 | l5
          · rcases Nat.lt_or_ge n 87 with r6 | l6
            · rcases Nat.lt_or_ge n 86 with r7 | l7
              · obtain rfl : n = 85 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 53) (m := 32) rfl (by decide) (by decide) tot53 tot32 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 86 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 49) (m := 37) rfl (by decide) (by decide) tot49 tot37 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 87 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 62) (m := 25) rfl (by decide) (by decide) tot62 tot25 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 90 with r6 | l6
            · rcases Nat.lt_or_ge n 89 with r7 | l7
              · obtain rfl : n = 88 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 77) rfl (by decide) (by decide) tot11 tot77 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 89 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 74) (m := 15) rfl (by decide) (by decide) tot74 tot15 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 90 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 53) (m := 37) rfl (by decide) (by decide) tot53 tot37 rfl pm71 pr_71 rfl pm283 rfl pm4759
        · rcases Nat.lt_or_ge n 94 with r5 | l5
          · rcases Nat.lt_or_ge n 93 with r6 | l6
            · rcases Nat.lt_or_ge n 92 with r7 | l7
              · obtain rfl : n = 91 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 50) (m := 41) rfl (by decide) (by decide) tot50 tot41 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 92 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 61) rfl (by decide) (by decide) tot31 tot61 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 93 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 53) (m := 40) rfl (by decide) (by decide) tot53 tot40 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 96 with r6 | l6
            · rcases Nat.lt_or_ge n 95 with r7 | l7
              · obtain rfl : n = 94 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 81) (m := 13) rfl (by decide) (by decide) tot81 tot13 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 95 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 62) (m := 33) rfl (by decide) (by decide) tot62 tot33 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 96 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 64) (m := 32) rfl (by decide) (by decide) tot64 tot32 rfl pm41 pr_41 rfl pm139 rfl pm1543
      · rcases Nat.lt_or_ge n 103 with r4 | l4
        · rcases Nat.lt_or_ge n 100 with r5 | l5
          · rcases Nat.lt_or_ge n 99 with r6 | l6
            · rcases Nat.lt_or_ge n 98 with r7 | l7
              · obtain rfl : n = 97 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 23) (m := 74) rfl (by decide) (by decide) tot23 tot74 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 98 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 64) (m := 34) rfl (by decide) (by decide) tot64 tot34 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 99 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 8) (m := 91) rfl (by decide) (by decide) tot8 tot91 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 102 with r6 | l6
            · rcases Nat.lt_or_ge n 101 with r7 | l7
              · obtain rfl : n = 100 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 95) rfl (by decide) (by decide) tot5 tot95 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 101 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 85) rfl (by decide) (by decide) tot16 tot85 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 102 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 41) (m := 61) rfl (by decide) (by decide) tot41 tot61 rfl pm71 pr_71 rfl pm283 rfl pm4759
        · rcases Nat.lt_or_ge n 106 with r5 | l5
          · rcases Nat.lt_or_ge n 105 with r6 | l6
            · rcases Nat.lt_or_ge n 104 with r7 | l7
              · obtain rfl : n = 103 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 8) (m := 95) rfl (by decide) (by decide) tot8 tot95 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 104 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 79) (m := 25) rfl (by decide) (by decide) tot79 tot25 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 105 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 47) (m := 58) rfl (by decide) (by decide) tot47 tot58 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 108 with r6 | l6
            · rcases Nat.lt_or_ge n 107 with r7 | l7
              · obtain rfl : n = 106 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 17) (m := 89) rfl (by decide) (by decide) tot17 tot89 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 107 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 25) (m := 82) rfl (by decide) (by decide) tot25 tot82 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 108 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 71) (m := 37) rfl (by decide) (by decide) tot71 tot37 rfl pm89 pr_89 rfl pm373 rfl pm7549
    · rcases Nat.lt_or_ge n 121 with r3 | l3
      · rcases Nat.lt_or_ge n 115 with r4 | l4
        · rcases Nat.lt_or_ge n 112 with r5 | l5
          · rcases Nat.lt_or_ge n 111 with r6 | l6
            · rcases Nat.lt_or_ge n 110 with r7 | l7
              · obtain rfl : n = 109 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 45) (m := 64) rfl (by decide) (by decide) tot45 tot64 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 110 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 13) (m := 97) rfl (by decide) (by decide) tot13 tot97 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 111 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 19) (m := 92) rfl (by decide) (by decide) tot19 tot92 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 114 with r6 | l6
            · rcases Nat.lt_or_ge n 113 with r7 | l7
              · obtain rfl : n = 112 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 101) rfl (by decide) (by decide) tot11 tot101 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 113 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 25) (m := 88) rfl (by decide) (by decide) tot25 tot88 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 114 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 29) (m := 85) rfl (by decide) (by decide) tot29 tot85 rfl pm61 pr_61 rfl pm223 rfl pm3499
        · rcases Nat.lt_or_ge n 118 with r5 | l5
          · rcases Nat.lt_or_ge n 117 with r6 | l6
            · rcases Nat.lt_or_ge n 116 with r7 | l7
              · obtain rfl : n = 115 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 59) (m := 56) rfl (by decide) (by decide) tot59 tot56 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 116 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 109) rfl (by decide) (by decide) tot7 tot109 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 117 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 43) (m := 74) rfl (by decide) (by decide) tot43 tot74 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 120 with r6 | l6
            · rcases Nat.lt_or_ge n 119 with r7 | l7
              · obtain rfl : n = 118 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 113) rfl (by decide) (by decide) tot5 tot113 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 119 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 111) rfl (by decide) (by decide) tot8 tot111 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 120 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 23) (m := 97) rfl (by decide) (by decide) tot23 tot97 rfl pm71 pr_71 rfl pm283 rfl pm4759
      · rcases Nat.lt_or_ge n 127 with r4 | l4
        · rcases Nat.lt_or_ge n 124 with r5 | l5
          · rcases Nat.lt_or_ge n 123 with r6 | l6
            · rcases Nat.lt_or_ge n 122 with r7 | l7
              · obtain rfl : n = 121 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 8) (m := 113) rfl (by decide) (by decide) tot8 tot113 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 122 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 5) (m := 117) rfl (by decide) (by decide) tot5 tot117 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 123 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 10) (m := 113) rfl (by decide) (by decide) tot10 tot113 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 126 with r6 | l6
            · rcases Nat.lt_or_ge n 125 with r7 | l7
              · obtain rfl : n = 124 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 108) (m := 16) rfl (by decide) (by decide) tot108 tot16 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 125 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 117) rfl (by decide) (by decide) tot8 tot117 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 126 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 17) (m := 109) rfl (by decide) (by decide) tot17 tot109 rfl pm71 pr_71 rfl pm283 rfl pm4759
        · rcases Nat.lt_or_ge n 130 with r5 | l5
          · rcases Nat.lt_or_ge n 129 with r6 | l6
            · rcases Nat.lt_or_ge n 128 with r7 | l7
              · obtain rfl : n = 127 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 18) (m := 109) rfl (by decide) (by decide) tot18 tot109 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 128 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 96) (m := 32) rfl (by decide) (by decide) tot96 tot32 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 129 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 13) (m := 116) rfl (by decide) (by decide) tot13 tot116 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 132 with r6 | l6
            · rcases Nat.lt_or_ge n 131 with r7 | l7
              · obtain rfl : n = 130 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 31) (m := 99) rfl (by decide) (by decide) tot31 tot99 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 131 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 108) rfl (by decide) (by decide) tot23 tot108 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 132 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 13) (m := 119) rfl (by decide) (by decide) tot13 tot119 rfl pm61 pr_61 rfl pm223 rfl pm3499
  · rcases Nat.lt_or_ge n 157 with r2 | l2
    · rcases Nat.lt_or_ge n 145 with r3 | l3
      · rcases Nat.lt_or_ge n 139 with r4 | l4
        · rcases Nat.lt_or_ge n 136 with r5 | l5
          · rcases Nat.lt_or_ge n 135 with r6 | l6
            · rcases Nat.lt_or_ge n 134 with r7 | l7
              · obtain rfl : n = 133 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 11) (m := 122) rfl (by decide) (by decide) tot11 tot122 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 134 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 33) (m := 101) rfl (by decide) (by decide) tot33 tot101 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 135 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 124) rfl (by decide) (by decide) tot11 tot124 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 138 with r6 | l6
            · rcases Nat.lt_or_ge n 137 with r7 | l7
              · obtain rfl : n = 136 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 125) rfl (by decide) (by decide) tot11 tot125 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 137 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 73) (m := 64) rfl (by decide) (by decide) tot73 tot64 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 138 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 41) (m := 97) rfl (by decide) (by decide) tot41 tot97 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 142 with r5 | l5
          · rcases Nat.lt_or_ge n 141 with r6 | l6
            · rcases Nat.lt_or_ge n 140 with r7 | l7
              · obtain rfl : n = 139 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 42) (m := 97) rfl (by decide) (by decide) tot42 tot97 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 140 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 1) (m := 139) rfl (by decide) (by decide) tot1 tot139 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 141 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 2) (m := 139) rfl (by decide) (by decide) tot2 tot139 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 144 with r6 | l6
            · rcases Nat.lt_or_ge n 143 with r7 | l7
              · obtain rfl : n = 142 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 9) (m := 133) rfl (by decide) (by decide) tot9 tot133 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 143 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 135) rfl (by decide) (by decide) tot8 tot135 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 144 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 16) (m := 128) rfl (by decide) (by decide) tot16 tot128 rfl pm41 pr_41 rfl pm139 rfl pm1543
      · rcases Nat.lt_or_ge n 151 with r4 | l4
        · rcases Nat.lt_or_ge n 148 with r5 | l5
          · rcases Nat.lt_or_ge n 147 with r6 | l6
            · rcases Nat.lt_or_ge n 146 with r7 | l7
              · obtain rfl : n = 145 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 81) (m := 64) rfl (by decide) (by decide) tot81 tot64 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 146 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 22) (m := 124) rfl (by decide) (by decide) tot22 tot124 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 147 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 22) (m := 125) rfl (by decide) (by decide) tot22 tot125 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 150 with r6 | l6
            · rcases Nat.lt_or_ge n 149 with r7 | l7
              · obtain rfl : n = 148 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 20) (m := 128) rfl (by decide) (by decide) tot20 tot128 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 149 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 37) (m := 112) rfl (by decide) (by decide) tot37 tot112 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 150 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 25) (m := 125) rfl (by decide) (by decide) tot25 tot125 rfl pm71 pr_71 rfl pm283 rfl pm4759
        · rcases Nat.lt_or_ge n 154 with r5 | l5
          · rcases Nat.lt_or_ge n 153 with r6 | l6
            · rcases Nat.lt_or_ge n 152 with r7 | l7
              · obtain rfl : n = 151 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 5) (m := 146) rfl (by decide) (by decide) tot5 tot146 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 152 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 136) rfl (by decide) (by decide) tot16 tot136 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 153 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 148) rfl (by decide) (by decide) tot5 tot148 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 156 with r6 | l6
            · rcases Nat.lt_or_ge n 155 with r7 | l7
              · obtain rfl : n = 154 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 8) (m := 146) rfl (by decide) (by decide) tot8 tot146 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 155 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 124) rfl (by decide) (by decide) tot31 tot124 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 156 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 8) (m := 148) rfl (by decide) (by decide) tot8 tot148 rfl pm41 pr_41 rfl pm139 rfl pm1543
    · rcases Nat.lt_or_ge n 169 with r3 | l3
      · rcases Nat.lt_or_ge n 163 with r4 | l4
        · rcases Nat.lt_or_ge n 160 with r5 | l5
          · rcases Nat.lt_or_ge n 159 with r6 | l6
            · rcases Nat.lt_or_ge n 158 with r7 | l7
              · obtain rfl : n = 157 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 29) (m := 128) rfl (by decide) (by decide) tot29 tot128 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 158 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 29) (m := 129) rfl (by decide) (by decide) tot29 tot129 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 159 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 1) (m := 158) rfl (by decide) (by decide) tot1 tot158 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 162 with r6 | l6
            · rcases Nat.lt_or_ge n 161 with r7 | l7
              · obtain rfl : n = 160 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 2) (m := 158) rfl (by decide) (by decide) tot2 tot158 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 161 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 144) rfl (by decide) (by decide) tot17 tot144 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 162 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 25) (m := 137) rfl (by decide) (by decide) tot25 tot137 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 166 with r5 | l5
          · rcases Nat.lt_or_ge n 165 with r6 | l6
            · rcases Nat.lt_or_ge n 164 with r7 | l7
              · obtain rfl : n = 163 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 41) (m := 122) rfl (by decide) (by decide) tot41 tot122 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 164 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 128) (m := 36) rfl (by decide) (by decide) tot128 tot36 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 165 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 136) rfl (by decide) (by decide) tot29 tot136 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 168 with r6 | l6
            · rcases Nat.lt_or_ge n 167 with r7 | l7
              · obtain rfl : n = 166 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 13) (m := 153) rfl (by decide) (by decide) tot13 tot153 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 167 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 37) (m := 130) rfl (by decide) (by decide) tot37 tot130 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 168 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 11) (m := 157) rfl (by decide) (by decide) tot11 tot157 rfl pm89 pr_89 rfl pm373 rfl pm7549
      · rcases Nat.lt_or_ge n 175 with r4 | l4
        · rcases Nat.lt_or_ge n 172 with r5 | l5
          · rcases Nat.lt_or_ge n 171 with r6 | l6
            · rcases Nat.lt_or_ge n 170 with r7 | l7
              · obtain rfl : n = 169 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 8) (m := 161) rfl (by decide) (by decide) tot8 tot161 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 170 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 33) (m := 137) rfl (by decide) (by decide) tot33 tot137 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 171 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 10) (m := 161) rfl (by decide) (by decide) tot10 tot161 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 174 with r6 | l6
            · rcases Nat.lt_or_ge n 173 with r7 | l7
              · obtain rfl : n = 172 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 29) (m := 143) rfl (by decide) (by decide) tot29 tot143 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 173 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 160) (m := 13) rfl (by decide) (by decide) tot160 tot13 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 174 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 27) (m := 147) rfl (by decide) (by decide) tot27 tot147 rfl pm61 pr_61 rfl pm223 rfl pm3499
        · rcases Nat.lt_or_ge n 178 with r5 | l5
          · rcases Nat.lt_or_ge n 177 with r6 | l6
            · rcases Nat.lt_or_ge n 176 with r7 | l7
              · obtain rfl : n = 175 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 16) (m := 159) rfl (by decide) (by decide) tot16 tot159 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 176 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 3) (m := 173) rfl (by decide) (by decide) tot3 tot173 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 177 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 4) (m := 173) rfl (by decide) (by decide) tot4 tot173 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 179 with r6 | l6
            · obtain rfl : n = 178 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 7) (m := 171) rfl (by decide) (by decide) tot7 tot171 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 179 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 6) (m := 173) rfl (by decide) (by decide) tot6 tot173 rfl pm89 pr_89 rfl pm373 rfl pm7549

private lemma solve1 (n : ℕ) (l0 : 180 ≤ n) (r0 : n < 275) : 0 < a n := by
  rcases Nat.lt_or_ge n 228 with r1 | l1
  · rcases Nat.lt_or_ge n 204 with r2 | l2
    · rcases Nat.lt_or_ge n 192 with r3 | l3
      · rcases Nat.lt_or_ge n 186 with r4 | l4
        · rcases Nat.lt_or_ge n 183 with r5 | l5
          · rcases Nat.lt_or_ge n 182 with r6 | l6
            · rcases Nat.lt_or_ge n 181 with r7 | l7
              · obtain rfl : n = 180 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 11) (m := 169) rfl (by decide) (by decide) tot11 tot169 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 181 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 4) (m := 177) rfl (by decide) (by decide) tot4 tot177 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 182 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 82) (m := 100) rfl (by decide) (by decide) tot82 tot100 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 185 with r6 | l6
            · rcases Nat.lt_or_ge n 184 with r7 | l7
              · obtain rfl : n = 183 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 59) (m := 124) rfl (by decide) (by decide) tot59 tot124 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 184 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 161) rfl (by decide) (by decide) tot23 tot161 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 185 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 88) (m := 97) rfl (by decide) (by decide) tot88 tot97 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 189 with r5 | l5
          · rcases Nat.lt_or_ge n 188 with r6 | l6
            · rcases Nat.lt_or_ge n 187 with r7 | l7
              · obtain rfl : n = 186 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 58) (m := 128) rfl (by decide) (by decide) tot58 tot128 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 187 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 50) (m := 137) rfl (by decide) (by decide) tot50 tot137 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 188 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 17) (m := 171) rfl (by decide) (by decide) tot17 tot171 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 191 with r6 | l6
            · rcases Nat.lt_or_ge n 190 with r7 | l7
              · obtain rfl : n = 189 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 25) (m := 164) rfl (by decide) (by decide) tot25 tot164 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 190 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 13) (m := 177) rfl (by decide) (by decide) tot13 tot177 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 191 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 19) (m := 172) rfl (by decide) (by decide) tot19 tot172 rfl pm61 pr_61 rfl pm223 rfl pm3499
      · rcases Nat.lt_or_ge n 198 with r4 | l4
        · rcases Nat.lt_or_ge n 195 with r5 | l5
          · rcases Nat.lt_or_ge n 194 with r6 | l6
            · rcases Nat.lt_or_ge n 193 with r7 | l7
              · obtain rfl : n = 192 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 48) (m := 144) rfl (by decide) (by decide) tot48 tot144 rfl pm41 pr_41 rfl pm139 rfl pm1543
              · obtain rfl : n = 193 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 80) (m := 113) rfl (by decide) (by decide) tot80 tot113 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 194 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 183) rfl (by decide) (by decide) tot11 tot183 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 197 with r6 | l6
            · rcases Nat.lt_or_ge n 196 with r7 | l7
              · obtain rfl : n = 195 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 17) (m := 178) rfl (by decide) (by decide) tot17 tot178 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 196 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 189) rfl (by decide) (by decide) tot7 tot189 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 197 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 100) (m := 97) rfl (by decide) (by decide) tot100 tot97 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 201 with r5 | l5
          · rcases Nat.lt_or_ge n 200 with r6 | l6
            · rcases Nat.lt_or_ge n 199 with r7 | l7
              · obtain rfl : n = 198 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 9) (m := 189) rfl (by decide) (by decide) tot9 tot189 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 199 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 27) (m := 172) rfl (by decide) (by decide) tot27 tot172 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 200 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 32) (m := 168) rfl (by decide) (by decide) tot32 tot168 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 203 with r6 | l6
            · rcases Nat.lt_or_ge n 202 with r7 | l7
              · obtain rfl : n = 201 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 17) (m := 184) rfl (by decide) (by decide) tot17 tot184 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 202 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 185) rfl (by decide) (by decide) tot17 tot185 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 203 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 32) (m := 171) rfl (by decide) (by decide) tot32 tot171 rfl pm71 pr_71 rfl pm283 rfl pm4759
    · rcases Nat.lt_or_ge n 216 with r3 | l3
      · rcases Nat.lt_or_ge n 210 with r4 | l4
        · rcases Nat.lt_or_ge n 207 with r5 | l5
          · rcases Nat.lt_or_ge n 206 with r6 | l6
            · rcases Nat.lt_or_ge n 205 with r7 | l7
              · obtain rfl : n = 204 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 29) (m := 175) rfl (by decide) (by decide) tot29 tot175 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 205 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 192) (m := 13) rfl (by decide) (by decide) tot192 tot13 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 206 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 201) rfl (by decide) (by decide) tot5 tot201 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 209 with r6 | l6
            · rcases Nat.lt_or_ge n 208 with r7 | l7
              · obtain rfl : n = 207 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 13) (m := 194) rfl (by decide) (by decide) tot13 tot194 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 208 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 192) rfl (by decide) (by decide) tot16 tot192 rfl pm41 pr_41 rfl pm139 rfl pm1543
            · obtain rfl : n = 209 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 8) (m := 201) rfl (by decide) (by decide) tot8 tot201 rfl pm71 pr_71 rfl pm283 rfl pm4759
        · rcases Nat.lt_or_ge n 213 with r5 | l5
          · rcases Nat.lt_or_ge n 212 with r6 | l6
            · rcases Nat.lt_or_ge n 211 with r7 | l7
              · obtain rfl : n = 210 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 32) (m := 178) rfl (by decide) (by decide) tot32 tot178 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 211 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 203) rfl (by decide) (by decide) tot8 tot203 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 212 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 207) rfl (by decide) (by decide) tot5 tot207 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 215 with r6 | l6
            · rcases Nat.lt_or_ge n 214 with r7 | l7
              · obtain rfl : n = 213 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 202) rfl (by decide) (by decide) tot11 tot202 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 214 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 50) (m := 164) rfl (by decide) (by decide) tot50 tot164 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 215 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 19) (m := 196) rfl (by decide) (by decide) tot19 tot196 rfl pm61 pr_61 rfl pm223 rfl pm3499
      · rcases Nat.lt_or_ge n 222 with r4 | l4
        · rcases Nat.lt_or_ge n 219 with r5 | l5
          · rcases Nat.lt_or_ge n 218 with r6 | l6
            · rcases Nat.lt_or_ge n 217 with r7 | l7
              · obtain rfl : n = 216 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 32) (m := 184) rfl (by decide) (by decide) tot32 tot184 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 217 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 194) rfl (by decide) (by decide) tot23 tot194 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 218 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 34) (m := 184) rfl (by decide) (by decide) tot34 tot184 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 221 with r6 | l6
            · rcases Nat.lt_or_ge n 220 with r7 | l7
              · obtain rfl : n = 219 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 47) (m := 172) rfl (by decide) (by decide) tot47 tot172 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 220 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 5) (m := 215) rfl (by decide) (by decide) tot5 tot215 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 221 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 5) (m := 216) rfl (by decide) (by decide) tot5 tot216 rfl pm41 pr_41 rfl pm139 rfl pm1543
        · rcases Nat.lt_or_ge n 225 with r5 | l5
          · rcases Nat.lt_or_ge n 224 with r6 | l6
            · rcases Nat.lt_or_ge n 223 with r7 | l7
              · obtain rfl : n = 222 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 28) (m := 194) rfl (by decide) (by decide) tot28 tot194 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 223 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 27) (m := 196) rfl (by decide) (by decide) tot27 tot196 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 224 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 8) (m := 216) rfl (by decide) (by decide) tot8 tot216 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 227 with r6 | l6
            · rcases Nat.lt_or_ge n 226 with r7 | l7
              · obtain rfl : n = 225 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 7) (m := 218) rfl (by decide) (by decide) tot7 tot218 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 226 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 162) (m := 64) rfl (by decide) (by decide) tot162 tot64 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 227 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 9) (m := 218) rfl (by decide) (by decide) tot9 tot218 rfl pm61 pr_61 rfl pm223 rfl pm3499
  · rcases Nat.lt_or_ge n 252 with r2 | l2
    · rcases Nat.lt_or_ge n 240 with r3 | l3
      · rcases Nat.lt_or_ge n 234 with r4 | l4
        · rcases Nat.lt_or_ge n 231 with r5 | l5
          · rcases Nat.lt_or_ge n 230 with r6 | l6
            · rcases Nat.lt_or_ge n 229 with r7 | l7
              · obtain rfl : n = 228 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 16) (m := 212) rfl (by decide) (by decide) tot16 tot212 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 229 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 21) (m := 208) rfl (by decide) (by decide) tot21 tot208 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 230 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 23) (m := 207) rfl (by decide) (by decide) tot23 tot207 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 233 with r6 | l6
            · rcases Nat.lt_or_ge n 232 with r7 | l7
              · obtain rfl : n = 231 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 226) rfl (by decide) (by decide) tot5 tot226 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 232 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 19) (m := 213) rfl (by decide) (by decide) tot19 tot213 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 233 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 5) (m := 228) rfl (by decide) (by decide) tot5 tot228 rfl pm41 pr_41 rfl pm139 rfl pm1543
        · rcases Nat.lt_or_ge n 237 with r5 | l5
          · rcases Nat.lt_or_ge n 236 with r6 | l6
            · rcases Nat.lt_or_ge n 235 with r7 | l7
              · obtain rfl : n = 234 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 8) (m := 226) rfl (by decide) (by decide) tot8 tot226 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 235 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 218) rfl (by decide) (by decide) tot17 tot218 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 236 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 225) rfl (by decide) (by decide) tot11 tot225 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 239 with r6 | l6
            · rcases Nat.lt_or_ge n 238 with r7 | l7
              · obtain rfl : n = 237 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 232) rfl (by decide) (by decide) tot5 tot232 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 238 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 12) (m := 226) rfl (by decide) (by decide) tot12 tot226 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 239 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 3) (m := 236) rfl (by decide) (by decide) tot3 tot236 rfl pm61 pr_61 rfl pm223 rfl pm3499
      · rcases Nat.lt_or_ge n 246 with r4 | l4
        · rcases Nat.lt_or_ge n 243 with r5 | l5
          · rcases Nat.lt_or_ge n 242 with r6 | l6
            · rcases Nat.lt_or_ge n 241 with r7 | l7
              · obtain rfl : n = 240 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 4) (m := 236) rfl (by decide) (by decide) tot4 tot236 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 241 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 58) (m := 183) rfl (by decide) (by decide) tot58 tot183 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 242 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 8) (m := 234) rfl (by decide) (by decide) tot8 tot234 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 245 with r6 | l6
            · rcases Nat.lt_or_ge n 244 with r7 | l7
              · obtain rfl : n = 243 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 47) (m := 196) rfl (by decide) (by decide) tot47 tot196 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 244 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 116) (m := 128) rfl (by decide) (by decide) tot116 tot128 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 245 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 21) (m := 224) rfl (by decide) (by decide) tot21 tot224 rfl pm61 pr_61 rfl pm223 rfl pm3499
        · rcases Nat.lt_or_ge n 249 with r5 | l5
          · rcases Nat.lt_or_ge n 248 with r6 | l6
            · rcases Nat.lt_or_ge n 247 with r7 | l7
              · obtain rfl : n = 246 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 44) (m := 202) rfl (by decide) (by decide) tot44 tot202 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 247 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 224) rfl (by decide) (by decide) tot23 tot224 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 248 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 237) rfl (by decide) (by decide) tot11 tot237 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 251 with r6 | l6
            · rcases Nat.lt_or_ge n 250 with r7 | l7
              · obtain rfl : n = 249 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 13) (m := 236) rfl (by decide) (by decide) tot13 tot236 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 250 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 32) (m := 218) rfl (by decide) (by decide) tot32 tot218 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 251 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 32) (m := 219) rfl (by decide) (by decide) tot32 tot219 rfl pm89 pr_89 rfl pm373 rfl pm7549
    · rcases Nat.lt_or_ge n 264 with r3 | l3
      · rcases Nat.lt_or_ge n 258 with r4 | l4
        · rcases Nat.lt_or_ge n 255 with r5 | l5
          · rcases Nat.lt_or_ge n 254 with r6 | l6
            · rcases Nat.lt_or_ge n 253 with r7 | l7
              · obtain rfl : n = 252 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 28) (m := 224) rfl (by decide) (by decide) tot28 tot224 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 253 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 245) rfl (by decide) (by decide) tot8 tot245 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 254 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 225) rfl (by decide) (by decide) tot29 tot225 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 257 with r6 | l6
            · rcases Nat.lt_or_ge n 256 with r7 | l7
              · obtain rfl : n = 255 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 244) rfl (by decide) (by decide) tot11 tot244 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 256 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 249) rfl (by decide) (by decide) tot7 tot249 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 257 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 5) (m := 252) rfl (by decide) (by decide) tot5 tot252 rfl pm41 pr_41 rfl pm139 rfl pm1543
        · rcases Nat.lt_or_ge n 261 with r5 | l5
          · rcases Nat.lt_or_ge n 260 with r6 | l6
            · rcases Nat.lt_or_ge n 259 with r7 | l7
              · obtain rfl : n = 258 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 9) (m := 249) rfl (by decide) (by decide) tot9 tot249 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 259 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 11) (m := 248) rfl (by decide) (by decide) tot11 tot248 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 260 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 8) (m := 252) rfl (by decide) (by decide) tot8 tot252 rfl pm41 pr_41 rfl pm139 rfl pm1543
          · rcases Nat.lt_or_ge n 263 with r6 | l6
            · rcases Nat.lt_or_ge n 262 with r7 | l7
              · obtain rfl : n = 261 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 250) rfl (by decide) (by decide) tot11 tot250 rfl pm61 pr_61 rfl pm223 rfl pm3499
              · obtain rfl : n = 262 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 32) (m := 230) rfl (by decide) (by decide) tot32 tot230 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 263 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 7) (m := 256) rfl (by decide) (by decide) tot7 tot256 rfl pm71 pr_71 rfl pm283 rfl pm4759
      · rcases Nat.lt_or_ge n 270 with r4 | l4
        · rcases Nat.lt_or_ge n 267 with r5 | l5
          · rcases Nat.lt_or_ge n 266 with r6 | l6
            · rcases Nat.lt_or_ge n 265 with r7 | l7
              · obtain rfl : n = 264 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 9) (m := 255) rfl (by decide) (by decide) tot9 tot255 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 265 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 9) (m := 256) rfl (by decide) (by decide) tot9 tot256 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 266 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 261) rfl (by decide) (by decide) tot5 tot261 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 269 with r6 | l6
            · rcases Nat.lt_or_ge n 268 with r7 | l7
              · obtain rfl : n = 267 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 31) (m := 236) rfl (by decide) (by decide) tot31 tot236 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 268 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 52) (m := 216) rfl (by decide) (by decide) tot52 tot216 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 269 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 8) (m := 261) rfl (by decide) (by decide) tot8 tot261 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 273 with r5 | l5
          · rcases Nat.lt_or_ge n 272 with r6 | l6
            · rcases Nat.lt_or_ge n 271 with r7 | l7
              · obtain rfl : n = 270 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 14) (m := 256) rfl (by decide) (by decide) tot14 tot256 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 271 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 25) (m := 246) rfl (by decide) (by decide) tot25 tot246 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 272 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 128) (m := 144) rfl (by decide) (by decide) tot128 tot144 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 274 with r6 | l6
            · obtain rfl : n = 273 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 5) (m := 268) rfl (by decide) (by decide) tot5 tot268 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 274 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 269) (m := 5) rfl (by decide) (by decide) tot269 tot5 rfl pm271 pr_271 rfl pm1471 rfl pm71971

private lemma solve2 (n : ℕ) (l0 : 275 ≤ n) (r0 : n < 370) : 0 < a n := by
  rcases Nat.lt_or_ge n 323 with r1 | l1
  · rcases Nat.lt_or_ge n 299 with r2 | l2
    · rcases Nat.lt_or_ge n 287 with r3 | l3
      · rcases Nat.lt_or_ge n 281 with r4 | l4
        · rcases Nat.lt_or_ge n 278 with r5 | l5
          · rcases Nat.lt_or_ge n 277 with r6 | l6
            · rcases Nat.lt_or_ge n 276 with r7 | l7
              · obtain rfl : n = 275 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 25) (m := 250) rfl (by decide) (by decide) tot25 tot250 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 276 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 268) rfl (by decide) (by decide) tot8 tot268 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 277 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 269) (m := 8) rfl (by decide) (by decide) tot269 tot8 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 280 with r6 | l6
            · rcases Nat.lt_or_ge n 279 with r7 | l7
              · obtain rfl : n = 278 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 4) (m := 274) rfl (by decide) (by decide) tot4 tot274 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 279 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 1) (m := 278) rfl (by decide) (by decide) tot1 tot278 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 280 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 263) (m := 17) rfl (by decide) (by decide) tot263 tot17 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 284 with r5 | l5
          · rcases Nat.lt_or_ge n 283 with r6 | l6
            · rcases Nat.lt_or_ge n 282 with r7 | l7
              · obtain rfl : n = 281 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 9) (m := 272) rfl (by decide) (by decide) tot9 tot272 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 282 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 88) (m := 194) rfl (by decide) (by decide) tot88 tot194 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 283 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 17) (m := 266) rfl (by decide) (by decide) tot17 tot266 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 286 with r6 | l6
            · rcases Nat.lt_or_ge n 285 with r7 | l7
              · obtain rfl : n = 284 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 128) (m := 156) rfl (by decide) (by decide) tot128 tot156 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 285 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 27) (m := 258) rfl (by decide) (by decide) tot27 tot258 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 286 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 257) (m := 29) rfl (by decide) (by decide) tot257 tot29 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 293 with r4 | l4
        · rcases Nat.lt_or_ge n 290 with r5 | l5
          · rcases Nat.lt_or_ge n 289 with r6 | l6
            · rcases Nat.lt_or_ge n 288 with r7 | l7
              · obtain rfl : n = 287 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 29) (m := 258) rfl (by decide) (by decide) tot29 tot258 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 288 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 72) (m := 216) rfl (by decide) (by decide) tot72 tot216 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 289 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 25) (m := 264) rfl (by decide) (by decide) tot25 tot264 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 292 with r6 | l6
            · rcases Nat.lt_or_ge n 291 with r7 | l7
              · obtain rfl : n = 290 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 64) (m := 226) rfl (by decide) (by decide) tot64 tot226 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 291 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 268) rfl (by decide) (by decide) tot23 tot268 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 292 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 251) (m := 41) rfl (by decide) (by decide) tot251 tot41 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 296 with r5 | l5
          · rcases Nat.lt_or_ge n 295 with r6 | l6
            · rcases Nat.lt_or_ge n 294 with r7 | l7
              · obtain rfl : n = 293 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 277) (m := 16) rfl (by decide) (by decide) tot277 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 294 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 44) (m := 250) rfl (by decide) (by decide) tot44 tot250 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 295 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 263) (m := 32) rfl (by decide) (by decide) tot263 tot32 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 298 with r6 | l6
            · rcases Nat.lt_or_ge n 297 with r7 | l7
              · obtain rfl : n = 296 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 271) (m := 25) rfl (by decide) (by decide) tot271 tot25 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 297 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 263) (m := 34) rfl (by decide) (by decide) tot263 tot34 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 298 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 8) (m := 290) rfl (by decide) (by decide) tot8 tot290 rfl pm61 pr_61 rfl pm223 rfl pm3499
    · rcases Nat.lt_or_ge n 311 with r3 | l3
      · rcases Nat.lt_or_ge n 305 with r4 | l4
        · rcases Nat.lt_or_ge n 302 with r5 | l5
          · rcases Nat.lt_or_ge n 301 with r6 | l6
            · rcases Nat.lt_or_ge n 300 with r7 | l7
              · obtain rfl : n = 299 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 25) (m := 274) rfl (by decide) (by decide) tot25 tot274 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 300 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 263) (m := 37) rfl (by decide) (by decide) tot263 tot37 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 301 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 13) (m := 288) rfl (by decide) (by decide) tot13 tot288 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 304 with r6 | l6
            · rcases Nat.lt_or_ge n 303 with r7 | l7
              · obtain rfl : n = 302 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 241) (m := 61) rfl (by decide) (by decide) tot241 tot61 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 303 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 19) (m := 284) rfl (by decide) (by decide) tot19 tot284 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 304 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 269) (m := 35) rfl (by decide) (by decide) tot269 tot35 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 308 with r5 | l5
          · rcases Nat.lt_or_ge n 307 with r6 | l6
            · rcases Nat.lt_or_ge n 306 with r7 | l7
              · obtain rfl : n = 305 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 32) (m := 273) rfl (by decide) (by decide) tot32 tot273 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 306 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 289) (m := 17) rfl (by decide) (by decide) tot289 tot17 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 307 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 33) (m := 274) rfl (by decide) (by decide) tot33 tot274 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 310 with r6 | l6
            · rcases Nat.lt_or_ge n 309 with r7 | l7
              · obtain rfl : n = 308 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 283) (m := 25) rfl (by decide) (by decide) tot283 tot25 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 309 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 292) rfl (by decide) (by decide) tot17 tot292 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 310 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 294) (m := 16) rfl (by decide) (by decide) tot294 tot16 rfl pm89 pr_89 rfl pm373 rfl pm7549
      · rcases Nat.lt_or_ge n 317 with r4 | l4
        · rcases Nat.lt_or_ge n 314 with r5 | l5
          · rcases Nat.lt_or_ge n 313 with r6 | l6
            · rcases Nat.lt_or_ge n 312 with r7 | l7
              · obtain rfl : n = 311 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 23) (m := 288) rfl (by decide) (by decide) tot23 tot288 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 312 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 251) (m := 61) rfl (by decide) (by decide) tot251 tot61 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 313 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 17) (m := 296) rfl (by decide) (by decide) tot17 tot296 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 316 with r6 | l6
            · rcases Nat.lt_or_ge n 315 with r7 | l7
              · obtain rfl : n = 314 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 269) (m := 45) rfl (by decide) (by decide) tot269 tot45 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 315 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 257) (m := 58) rfl (by decide) (by decide) tot257 tot58 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 316 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 227) (m := 89) rfl (by decide) (by decide) tot227 tot89 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 320 with r5 | l5
          · rcases Nat.lt_or_ge n 319 with r6 | l6
            · rcases Nat.lt_or_ge n 318 with r7 | l7
              · obtain rfl : n = 317 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 32) (m := 285) rfl (by decide) (by decide) tot32 tot285 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 318 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 241) (m := 77) rfl (by decide) (by decide) tot241 tot77 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 319 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 13) (m := 306) rfl (by decide) (by decide) tot13 tot306 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 322 with r6 | l6
            · rcases Nat.lt_or_ge n 321 with r7 | l7
              · obtain rfl : n = 320 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 223) (m := 97) rfl (by decide) (by decide) tot223 tot97 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 321 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 289) (m := 32) rfl (by decide) (by decide) tot289 tot32 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 322 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 257) (m := 65) rfl (by decide) (by decide) tot257 tot65 rfl pm281 pr_281 rfl pm1543 rfl pm77419
  · rcases Nat.lt_or_ge n 347 with r2 | l2
    · rcases Nat.lt_or_ge n 335 with r3 | l3
      · rcases Nat.lt_or_ge n 329 with r4 | l4
        · rcases Nat.lt_or_ge n 326 with r5 | l5
          · rcases Nat.lt_or_ge n 325 with r6 | l6
            · rcases Nat.lt_or_ge n 324 with r7 | l7
              · obtain rfl : n = 323 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 289) (m := 34) rfl (by decide) (by decide) tot289 tot34 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 324 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 263) (m := 61) rfl (by decide) (by decide) tot263 tot61 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 325 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 314) rfl (by decide) (by decide) tot11 tot314 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 328 with r6 | l6
            · rcases Nat.lt_or_ge n 327 with r7 | l7
              · obtain rfl : n = 326 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 251) (m := 75) rfl (by decide) (by decide) tot251 tot75 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 327 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 320) rfl (by decide) (by decide) tot7 tot320 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 328 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 32) (m := 296) rfl (by decide) (by decide) tot32 tot296 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 332 with r5 | l5
          · rcases Nat.lt_or_ge n 331 with r6 | l6
            · rcases Nat.lt_or_ge n 330 with r7 | l7
              · obtain rfl : n = 329 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 9) (m := 320) rfl (by decide) (by decide) tot9 tot320 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 330 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 233) (m := 97) rfl (by decide) (by decide) tot233 tot97 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 331 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 7) (m := 324) rfl (by decide) (by decide) tot7 tot324 rfl pm61 pr_61 rfl pm223 rfl pm3499
          · rcases Nat.lt_or_ge n 334 with r6 | l6
            · rcases Nat.lt_or_ge n 333 with r7 | l7
              · obtain rfl : n = 332 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 17) (m := 315) rfl (by decide) (by decide) tot17 tot315 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 333 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 9) (m := 324) rfl (by decide) (by decide) tot9 tot324 rfl pm61 pr_61 rfl pm223 rfl pm3499
            · obtain rfl : n = 334 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 241) (m := 93) rfl (by decide) (by decide) tot241 tot93 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 341 with r4 | l4
        · rcases Nat.lt_or_ge n 338 with r5 | l5
          · rcases Nat.lt_or_ge n 337 with r6 | l6
            · rcases Nat.lt_or_ge n 336 with r7 | l7
              · obtain rfl : n = 335 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 23) (m := 312) rfl (by decide) (by decide) tot23 tot312 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 336 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 227) (m := 109) rfl (by decide) (by decide) tot227 tot109 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 337 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 263) (m := 74) rfl (by decide) (by decide) tot263 tot74 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 340 with r6 | l6
            · rcases Nat.lt_or_ge n 339 with r7 | l7
              · obtain rfl : n = 338 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 301) (m := 37) rfl (by decide) (by decide) tot301 tot37 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 339 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 332) rfl (by decide) (by decide) tot7 tot332 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 340 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 241) (m := 99) rfl (by decide) (by decide) tot241 tot99 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 344 with r5 | l5
          · rcases Nat.lt_or_ge n 343 with r6 | l6
            · rcases Nat.lt_or_ge n 342 with r7 | l7
              · obtain rfl : n = 341 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 277) (m := 64) rfl (by decide) (by decide) tot277 tot64 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 342 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 223) (m := 119) rfl (by decide) (by decide) tot223 tot119 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 343 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 15) (m := 328) rfl (by decide) (by decide) tot15 tot328 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 346 with r6 | l6
            · rcases Nat.lt_or_ge n 345 with r7 | l7
              · obtain rfl : n = 344 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 16) (m := 328) rfl (by decide) (by decide) tot16 tot328 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 345 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 329) (m := 16) rfl (by decide) (by decide) tot329 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 346 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 197) (m := 149) rfl (by decide) (by decide) tot197 tot149 rfl pm271 pr_271 rfl pm1471 rfl pm71971
    · rcases Nat.lt_or_ge n 359 with r3 | l3
      · rcases Nat.lt_or_ge n 353 with r4 | l4
        · rcases Nat.lt_or_ge n 350 with r5 | l5
          · rcases Nat.lt_or_ge n 349 with r6 | l6
            · rcases Nat.lt_or_ge n 348 with r7 | l7
              · obtain rfl : n = 347 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 7) (m := 340) rfl (by decide) (by decide) tot7 tot340 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 348 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 239) (m := 109) rfl (by decide) (by decide) tot239 tot109 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 349 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 3) (m := 346) rfl (by decide) (by decide) tot3 tot346 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 352 with r6 | l6
            · rcases Nat.lt_or_ge n 351 with r7 | l7
              · obtain rfl : n = 350 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 193) (m := 157) rfl (by decide) (by decide) tot193 tot157 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 351 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 251) (m := 100) rfl (by decide) (by decide) tot251 tot100 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 352 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 8) (m := 344) rfl (by decide) (by decide) tot8 tot344 rfl pm89 pr_89 rfl pm373 rfl pm7549
        · rcases Nat.lt_or_ge n 356 with r5 | l5
          · rcases Nat.lt_or_ge n 355 with r6 | l6
            · rcases Nat.lt_or_ge n 354 with r7 | l7
              · obtain rfl : n = 353 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 281) (m := 72) rfl (by decide) (by decide) tot281 tot72 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 354 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 211) (m := 143) rfl (by decide) (by decide) tot211 tot143 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 355 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 35) (m := 320) rfl (by decide) (by decide) tot35 tot320 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 358 with r6 | l6
            · rcases Nat.lt_or_ge n 357 with r7 | l7
              · obtain rfl : n = 356 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 32) (m := 324) rfl (by decide) (by decide) tot32 tot324 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 357 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 277) (m := 80) rfl (by decide) (by decide) tot277 tot80 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 358 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 229) (m := 129) rfl (by decide) (by decide) tot229 tot129 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 365 with r4 | l4
        · rcases Nat.lt_or_ge n 362 with r5 | l5
          · rcases Nat.lt_or_ge n 361 with r6 | l6
            · rcases Nat.lt_or_ge n 360 with r7 | l7
              · obtain rfl : n = 359 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 17) (m := 342) rfl (by decide) (by decide) tot17 tot342 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 360 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 227) (m := 133) rfl (by decide) (by decide) tot227 tot133 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 361 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 257) (m := 104) rfl (by decide) (by decide) tot257 tot104 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 364 with r6 | l6
            · rcases Nat.lt_or_ge n 363 with r7 | l7
              · obtain rfl : n = 362 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 181) (m := 181) rfl (by decide) (by decide) tot181 tot181 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 363 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 241) (m := 122) rfl (by decide) (by decide) tot241 tot122 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 364 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 241) (m := 123) rfl (by decide) (by decide) tot241 tot123 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 368 with r5 | l5
          · rcases Nat.lt_or_ge n 367 with r6 | l6
            · rcases Nat.lt_or_ge n 366 with r7 | l7
              · obtain rfl : n = 365 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 241) (m := 124) rfl (by decide) (by decide) tot241 tot124 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 366 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 211) (m := 155) rfl (by decide) (by decide) tot211 tot155 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 367 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 239) (m := 128) rfl (by decide) (by decide) tot239 tot128 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 369 with r6 | l6
            · obtain rfl : n = 368 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 16) (m := 352) rfl (by decide) (by decide) tot16 tot352 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 369 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 257) (m := 112) rfl (by decide) (by decide) tot257 tot112 rfl pm281 pr_281 rfl pm1543 rfl pm77419

private lemma solve3 (n : ℕ) (l0 : 370 ≤ n) (r0 : n < 465) : 0 < a n := by
  rcases Nat.lt_or_ge n 418 with r1 | l1
  · rcases Nat.lt_or_ge n 394 with r2 | l2
    · rcases Nat.lt_or_ge n 382 with r3 | l3
      · rcases Nat.lt_or_ge n 376 with r4 | l4
        · rcases Nat.lt_or_ge n 373 with r5 | l5
          · rcases Nat.lt_or_ge n 372 with r6 | l6
            · rcases Nat.lt_or_ge n 371 with r7 | l7
              · obtain rfl : n = 370 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 173) (m := 197) rfl (by decide) (by decide) tot173 tot197 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 371 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 263) (m := 108) rfl (by decide) (by decide) tot263 tot108 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 372 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 191) (m := 181) rfl (by decide) (by decide) tot191 tot181 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 375 with r6 | l6
            · rcases Nat.lt_or_ge n 374 with r7 | l7
              · obtain rfl : n = 373 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 251) (m := 122) rfl (by decide) (by decide) tot251 tot122 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 374 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 257) (m := 117) rfl (by decide) (by decide) tot257 tot117 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 375 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 239) (m := 136) rfl (by decide) (by decide) tot239 tot136 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 379 with r5 | l5
          · rcases Nat.lt_or_ge n 378 with r6 | l6
            · rcases Nat.lt_or_ge n 377 with r7 | l7
              · obtain rfl : n = 376 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 223) (m := 153) rfl (by decide) (by decide) tot223 tot153 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 377 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 289) (m := 88) rfl (by decide) (by decide) tot289 tot88 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 378 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 191) (m := 187) rfl (by decide) (by decide) tot191 tot187 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 381 with r6 | l6
            · rcases Nat.lt_or_ge n 380 with r7 | l7
              · obtain rfl : n = 379 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 29) (m := 350) rfl (by decide) (by decide) tot29 tot350 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 380 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 251) (m := 129) rfl (by decide) (by decide) tot251 tot129 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 381 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 269) (m := 112) rfl (by decide) (by decide) tot269 tot112 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 388 with r4 | l4
        · rcases Nat.lt_or_ge n 385 with r5 | l5
          · rcases Nat.lt_or_ge n 384 with r6 | l6
            · rcases Nat.lt_or_ge n 383 with r7 | l7
              · obtain rfl : n = 382 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 305) (m := 77) rfl (by decide) (by decide) tot305 tot77 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 383 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 11) (m := 372) rfl (by decide) (by decide) tot11 tot372 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 384 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 199) (m := 185) rfl (by decide) (by decide) tot199 tot185 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 387 with r6 | l6
            · rcases Nat.lt_or_ge n 386 with r7 | l7
              · obtain rfl : n = 385 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 263) (m := 122) rfl (by decide) (by decide) tot263 tot122 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 386 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 157) (m := 229) rfl (by decide) (by decide) tot157 tot229 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 387 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 263) (m := 124) rfl (by decide) (by decide) tot263 tot124 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 391 with r5 | l5
          · rcases Nat.lt_or_ge n 390 with r6 | l6
            · rcases Nat.lt_or_ge n 389 with r7 | l7
              · obtain rfl : n = 388 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 229) (m := 159) rfl (by decide) (by decide) tot229 tot159 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 389 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 289) (m := 100) rfl (by decide) (by decide) tot289 tot100 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 390 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 197) (m := 193) rfl (by decide) (by decide) tot197 tot193 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 393 with r6 | l6
            · rcases Nat.lt_or_ge n 392 with r7 | l7
              · obtain rfl : n = 391 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 7) (m := 384) rfl (by decide) (by decide) tot7 tot384 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 392 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 151) (m := 241) rfl (by decide) (by decide) tot151 tot241 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 393 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 9) (m := 384) rfl (by decide) (by decide) tot9 tot384 rfl pm71 pr_71 rfl pm283 rfl pm4759
    · rcases Nat.lt_or_ge n 406 with r3 | l3
      · rcases Nat.lt_or_ge n 400 with r4 | l4
        · rcases Nat.lt_or_ge n 397 with r5 | l5
          · rcases Nat.lt_or_ge n 396 with r6 | l6
            · rcases Nat.lt_or_ge n 395 with r7 | l7
              · obtain rfl : n = 394 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 211) (m := 183) rfl (by decide) (by decide) tot211 tot183 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 395 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 378) rfl (by decide) (by decide) tot17 tot378 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 396 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 167) (m := 229) rfl (by decide) (by decide) tot167 tot229 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 399 with r6 | l6
            · rcases Nat.lt_or_ge n 398 with r7 | l7
              · obtain rfl : n = 397 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 392) rfl (by decide) (by decide) tot5 tot392 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 398 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 169) (m := 229) rfl (by decide) (by decide) tot169 tot229 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 399 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 239) (m := 160) rfl (by decide) (by decide) tot239 tot160 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 403 with r5 | l5
          · rcases Nat.lt_or_ge n 402 with r6 | l6
            · rcases Nat.lt_or_ge n 401 with r7 | l7
              · obtain rfl : n = 400 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 8) (m := 392) rfl (by decide) (by decide) tot8 tot392 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 401 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 229) (m := 172) rfl (by decide) (by decide) tot229 tot172 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 402 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 18) (m := 384) rfl (by decide) (by decide) tot18 tot384 rfl pm71 pr_71 rfl pm283 rfl pm4759
          · rcases Nat.lt_or_ge n 405 with r6 | l6
            · rcases Nat.lt_or_ge n 404 with r7 | l7
              · obtain rfl : n = 403 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 257) (m := 146) rfl (by decide) (by decide) tot257 tot146 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 404 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 12) (m := 392) rfl (by decide) (by decide) tot12 tot392 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 405 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 227) (m := 178) rfl (by decide) (by decide) tot227 tot178 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 412 with r4 | l4
        · rcases Nat.lt_or_ge n 409 with r5 | l5
          · rcases Nat.lt_or_ge n 408 with r6 | l6
            · rcases Nat.lt_or_ge n 407 with r7 | l7
              · obtain rfl : n = 406 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 137) (m := 269) rfl (by decide) (by decide) tot137 tot269 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 407 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 5) (m := 402) rfl (by decide) (by decide) tot5 tot402 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 408 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 179) (m := 229) rfl (by decide) (by decide) tot179 tot229 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 411 with r6 | l6
            · rcases Nat.lt_or_ge n 410 with r7 | l7
              · obtain rfl : n = 409 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 257) (m := 152) rfl (by decide) (by decide) tot257 tot152 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 410 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 163) (m := 247) rfl (by decide) (by decide) tot163 tot247 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 411 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 227) (m := 184) rfl (by decide) (by decide) tot227 tot184 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 415 with r5 | l5
          · rcases Nat.lt_or_ge n 414 with r6 | l6
            · rcases Nat.lt_or_ge n 413 with r7 | l7
              · obtain rfl : n = 412 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 131) (m := 281) rfl (by decide) (by decide) tot131 tot281 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 413 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 269) (m := 144) rfl (by decide) (by decide) tot269 tot144 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 414 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 173) (m := 241) rfl (by decide) (by decide) tot173 tot241 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 417 with r6 | l6
            · rcases Nat.lt_or_ge n 416 with r7 | l7
              · obtain rfl : n = 415 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 7) (m := 408) rfl (by decide) (by decide) tot7 tot408 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 416 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 400) rfl (by decide) (by decide) tot16 tot400 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 417 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 223) (m := 194) rfl (by decide) (by decide) tot223 tot194 rfl pm271 pr_271 rfl pm1471 rfl pm71971
  · rcases Nat.lt_or_ge n 442 with r2 | l2
    · rcases Nat.lt_or_ge n 430 with r3 | l3
      · rcases Nat.lt_or_ge n 424 with r4 | l4
        · rcases Nat.lt_or_ge n 421 with r5 | l5
          · rcases Nat.lt_or_ge n 420 with r6 | l6
            · rcases Nat.lt_or_ge n 419 with r7 | l7
              · obtain rfl : n = 418 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 199) (m := 219) rfl (by decide) (by decide) tot199 tot219 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 419 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 5) (m := 414) rfl (by decide) (by decide) tot5 tot414 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 420 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 173) (m := 247) rfl (by decide) (by decide) tot173 tot247 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 423 with r6 | l6
            · rcases Nat.lt_or_ge n 422 with r7 | l7
              · obtain rfl : n = 421 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 289) (m := 132) rfl (by decide) (by decide) tot289 tot132 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 422 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 163) (m := 259) rfl (by decide) (by decide) tot163 tot259 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 423 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 251) (m := 172) rfl (by decide) (by decide) tot251 tot172 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 427 with r5 | l5
          · rcases Nat.lt_or_ge n 426 with r6 | l6
            · rcases Nat.lt_or_ge n 425 with r7 | l7
              · obtain rfl : n = 424 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 387) (m := 37) rfl (by decide) (by decide) tot387 tot37 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 425 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 229) (m := 196) rfl (by decide) (by decide) tot229 tot196 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 426 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 16) (m := 410) rfl (by decide) (by decide) tot16 tot410 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 429 with r6 | l6
            · rcases Nat.lt_or_ge n 428 with r7 | l7
              · obtain rfl : n = 427 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 233) (m := 194) rfl (by decide) (by decide) tot233 tot194 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 428 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 187) (m := 241) rfl (by decide) (by decide) tot187 tot241 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 429 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 45) (m := 384) rfl (by decide) (by decide) tot45 tot384 rfl pm89 pr_89 rfl pm373 rfl pm7549
      · rcases Nat.lt_or_ge n 436 with r4 | l4
        · rcases Nat.lt_or_ge n 433 with r5 | l5
          · rcases Nat.lt_or_ge n 432 with r6 | l6
            · rcases Nat.lt_or_ge n 431 with r7 | l7
              · obtain rfl : n = 430 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 113) (m := 317) rfl (by decide) (by decide) tot113 tot317 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 431 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 223) (m := 208) rfl (by decide) (by decide) tot223 tot208 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 432 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 167) (m := 265) rfl (by decide) (by decide) tot167 tot265 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 435 with r6 | l6
            · rcases Nat.lt_or_ge n 434 with r7 | l7
              · obtain rfl : n = 433 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 417) (m := 16) rfl (by decide) (by decide) tot417 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 434 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 393) (m := 41) rfl (by decide) (by decide) tot393 tot41 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 435 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 239) (m := 196) rfl (by decide) (by decide) tot239 tot196 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 439 with r5 | l5
          · rcases Nat.lt_or_ge n 438 with r6 | l6
            · rcases Nat.lt_or_ge n 437 with r7 | l7
              · obtain rfl : n = 436 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 211) (m := 225) rfl (by decide) (by decide) tot211 tot225 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 437 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 414) rfl (by decide) (by decide) tot23 tot414 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 438 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 139) (m := 299) rfl (by decide) (by decide) tot139 tot299 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 441 with r6 | l6
            · rcases Nat.lt_or_ge n 440 with r7 | l7
              · obtain rfl : n = 439 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 423) (m := 16) rfl (by decide) (by decide) tot423 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 440 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 103) (m := 337) rfl (by decide) (by decide) tot103 tot337 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 441 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 229) (m := 212) rfl (by decide) (by decide) tot229 tot212 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 454 with r3 | l3
      · rcases Nat.lt_or_ge n 448 with r4 | l4
        · rcases Nat.lt_or_ge n 445 with r5 | l5
          · rcases Nat.lt_or_ge n 444 with r6 | l6
            · rcases Nat.lt_or_ge n 443 with r7 | l7
              · obtain rfl : n = 442 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 333) (m := 109) rfl (by decide) (by decide) tot333 tot109 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 443 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 411) (m := 32) rfl (by decide) (by decide) tot411 tot32 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 444 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 381) (m := 63) rfl (by decide) (by decide) tot381 tot63 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 447 with r6 | l6
            · rcases Nat.lt_or_ge n 446 with r7 | l7
              · obtain rfl : n = 445 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 227) (m := 218) rfl (by decide) (by decide) tot227 tot218 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 446 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 97) (m := 349) rfl (by decide) (by decide) tot97 tot349 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 447 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 223) (m := 224) rfl (by decide) (by decide) tot223 tot224 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 451 with r5 | l5
          · rcases Nat.lt_or_ge n 450 with r6 | l6
            · rcases Nat.lt_or_ge n 449 with r7 | l7
              · obtain rfl : n = 448 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 291) (m := 157) rfl (by decide) (by decide) tot291 tot157 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 449 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 432) rfl (by decide) (by decide) tot17 tot432 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 450 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 113) (m := 337) rfl (by decide) (by decide) tot113 tot337 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 453 with r6 | l6
            · rcases Nat.lt_or_ge n 452 with r7 | l7
              · obtain rfl : n = 451 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 287) (m := 164) rfl (by decide) (by decide) tot287 tot164 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 452 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 339) (m := 113) rfl (by decide) (by decide) tot339 tot113 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 453 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 241) (m := 212) rfl (by decide) (by decide) tot241 tot212 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 460 with r4 | l4
        · rcases Nat.lt_or_ge n 457 with r5 | l5
          · rcases Nat.lt_or_ge n 456 with r6 | l6
            · rcases Nat.lt_or_ge n 455 with r7 | l7
              · obtain rfl : n = 454 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 58) (m := 396) rfl (by decide) (by decide) tot58 tot396 rfl pm89 pr_89 rfl pm373 rfl pm7549
              · obtain rfl : n = 455 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 211) (m := 244) rfl (by decide) (by decide) tot211 tot244 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 456 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 107) (m := 349) rfl (by decide) (by decide) tot107 tot349 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 459 with r6 | l6
            · rcases Nat.lt_or_ge n 458 with r7 | l7
              · obtain rfl : n = 457 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 233) (m := 224) rfl (by decide) (by decide) tot233 tot224 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 458 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 169) (m := 289) rfl (by decide) (by decide) tot169 tot289 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 459 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 211) (m := 248) rfl (by decide) (by decide) tot211 tot248 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 463 with r5 | l5
          · rcases Nat.lt_or_ge n 462 with r6 | l6
            · rcases Nat.lt_or_ge n 461 with r7 | l7
              · obtain rfl : n = 460 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 181) (m := 279) rfl (by decide) (by decide) tot181 tot279 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 461 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 11) (m := 450) rfl (by decide) (by decide) tot11 tot450 rfl pm71 pr_71 rfl pm283 rfl pm4759
            · obtain rfl : n = 462 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 145) (m := 317) rfl (by decide) (by decide) tot145 tot317 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 464 with r6 | l6
            · obtain rfl : n = 463 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 387) (m := 76) rfl (by decide) (by decide) tot387 tot76 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 464 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 32) (m := 432) rfl (by decide) (by decide) tot32 tot432 rfl pm89 pr_89 rfl pm373 rfl pm7549

private lemma solve4 (n : ℕ) (l0 : 465 ≤ n) (r0 : n < 560) : 0 < a n := by
  rcases Nat.lt_or_ge n 513 with r1 | l1
  · rcases Nat.lt_or_ge n 489 with r2 | l2
    · rcases Nat.lt_or_ge n 477 with r3 | l3
      · rcases Nat.lt_or_ge n 471 with r4 | l4
        · rcases Nat.lt_or_ge n 468 with r5 | l5
          · rcases Nat.lt_or_ge n 467 with r6 | l6
            · rcases Nat.lt_or_ge n 466 with r7 | l7
              · obtain rfl : n = 465 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 247) (m := 218) rfl (by decide) (by decide) tot247 tot218 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 466 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 237) (m := 229) rfl (by decide) (by decide) tot237 tot229 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 467 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 257) (m := 210) rfl (by decide) (by decide) tot257 tot210 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 470 with r6 | l6
            · rcases Nat.lt_or_ge n 469 with r7 | l7
              · obtain rfl : n = 468 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 119) (m := 349) rfl (by decide) (by decide) tot119 tot349 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 469 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 305) (m := 164) rfl (by decide) (by decide) tot305 tot164 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 470 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 73) (m := 397) rfl (by decide) (by decide) tot73 tot397 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 474 with r5 | l5
          · rcases Nat.lt_or_ge n 473 with r6 | l6
            · rcases Nat.lt_or_ge n 472 with r7 | l7
              · obtain rfl : n = 471 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 233) (m := 238) rfl (by decide) (by decide) tot233 tot238 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 472 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 401) rfl (by decide) (by decide) tot71 tot401 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 473 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 257) (m := 216) rfl (by decide) (by decide) tot257 tot216 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 476 with r6 | l6
            · rcases Nat.lt_or_ge n 475 with r7 | l7
              · obtain rfl : n = 474 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 139) (m := 335) rfl (by decide) (by decide) tot139 tot335 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 475 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 459) (m := 16) rfl (by decide) (by decide) tot459 tot16 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 476 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 67) (m := 409) rfl (by decide) (by decide) tot67 tot409 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 483 with r4 | l4
        · rcases Nat.lt_or_ge n 480 with r5 | l5
          · rcases Nat.lt_or_ge n 479 with r6 | l6
            · rcases Nat.lt_or_ge n 478 with r7 | l7
              · obtain rfl : n = 477 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 233) (m := 244) rfl (by decide) (by decide) tot233 tot244 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 478 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 181) (m := 297) rfl (by decide) (by decide) tot181 tot297 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 479 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 450) rfl (by decide) (by decide) tot29 tot450 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 482 with r6 | l6
            · rcases Nat.lt_or_ge n 481 with r7 | l7
              · obtain rfl : n = 480 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 83) (m := 397) rfl (by decide) (by decide) tot83 tot397 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 481 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 233) (m := 248) rfl (by decide) (by decide) tot233 tot248 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 482 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 61) (m := 421) rfl (by decide) (by decide) tot61 tot421 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 486 with r5 | l5
          · rcases Nat.lt_or_ge n 485 with r6 | l6
            · rcases Nat.lt_or_ge n 484 with r7 | l7
              · obtain rfl : n = 483 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 223) (m := 260) rfl (by decide) (by decide) tot223 tot260 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 484 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 207) (m := 277) rfl (by decide) (by decide) tot207 tot277 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 485 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 229) (m := 256) rfl (by decide) (by decide) tot229 tot256 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 488 with r6 | l6
            · rcases Nat.lt_or_ge n 487 with r7 | l7
              · obtain rfl : n = 486 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 131) (m := 355) rfl (by decide) (by decide) tot131 tot355 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 487 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 423) (m := 64) rfl (by decide) (by decide) tot423 tot64 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 488 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 91) (m := 397) rfl (by decide) (by decide) tot91 tot397 rfl pm271 pr_271 rfl pm1471 rfl pm71971
    · rcases Nat.lt_or_ge n 501 with r3 | l3
      · rcases Nat.lt_or_ge n 495 with r4 | l4
        · rcases Nat.lt_or_ge n 492 with r5 | l5
          · rcases Nat.lt_or_ge n 491 with r6 | l6
            · rcases Nat.lt_or_ge n 490 with r7 | l7
              · obtain rfl : n = 489 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 9) (m := 480) rfl (by decide) (by decide) tot9 tot480 rfl pm71 pr_71 rfl pm283 rfl pm4759
              · obtain rfl : n = 490 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 163) (m := 327) rfl (by decide) (by decide) tot163 tot327 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 491 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 199) (m := 292) rfl (by decide) (by decide) tot199 tot292 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 494 with r6 | l6
            · rcases Nat.lt_or_ge n 493 with r7 | l7
              · obtain rfl : n = 492 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 71) (m := 421) rfl (by decide) (by decide) tot71 tot421 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 493 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 369) (m := 124) rfl (by decide) (by decide) tot369 tot124 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 494 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 213) (m := 281) rfl (by decide) (by decide) tot213 tot281 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 498 with r5 | l5
          · rcases Nat.lt_or_ge n 497 with r6 | l6
            · rcases Nat.lt_or_ge n 496 with r7 | l7
              · obtain rfl : n = 495 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 197) (m := 298) rfl (by decide) (by decide) tot197 tot298 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 496 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 47) (m := 449) rfl (by decide) (by decide) tot47 tot449 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 497 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 211) (m := 286) rfl (by decide) (by decide) tot211 tot286 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 500 with r6 | l6
            · rcases Nat.lt_or_ge n 499 with r7 | l7
              · obtain rfl : n = 498 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 89) (m := 409) rfl (by decide) (by decide) tot89 tot409 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 499 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 287) (m := 212) rfl (by decide) (by decide) tot287 tot212 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 500 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 43) (m := 457) rfl (by decide) (by decide) tot43 tot457 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 507 with r4 | l4
        · rcases Nat.lt_or_ge n 504 with r5 | l5
          · rcases Nat.lt_or_ge n 503 with r6 | l6
            · rcases Nat.lt_or_ge n 502 with r7 | l7
              · obtain rfl : n = 501 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 229) (m := 272) rfl (by decide) (by decide) tot229 tot272 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 502 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 41) (m := 461) rfl (by decide) (by decide) tot41 tot461 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 503 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 199) (m := 304) rfl (by decide) (by decide) tot199 tot304 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 506 with r6 | l6
            · rcases Nat.lt_or_ge n 505 with r7 | l7
              · obtain rfl : n = 504 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 83) (m := 421) rfl (by decide) (by decide) tot83 tot421 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 505 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 498) rfl (by decide) (by decide) tot7 tot498 rfl pm89 pr_89 rfl pm373 rfl pm7549
            · obtain rfl : n = 506 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 49) (m := 457) rfl (by decide) (by decide) tot49 tot457 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 510 with r5 | l5
          · rcases Nat.lt_or_ge n 509 with r6 | l6
            · rcases Nat.lt_or_ge n 508 with r7 | l7
              · obtain rfl : n = 507 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 193) (m := 314) rfl (by decide) (by decide) tot193 tot314 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 508 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 111) (m := 397) rfl (by decide) (by decide) tot111 tot397 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 509 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 193) (m := 316) rfl (by decide) (by decide) tot193 tot316 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 512 with r6 | l6
            · rcases Nat.lt_or_ge n 511 with r7 | l7
              · obtain rfl : n = 510 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 53) (m := 457) rfl (by decide) (by decide) tot53 tot457 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 511 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 223) (m := 288) rfl (by decide) (by decide) tot223 tot288 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 512 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 159) (m := 353) rfl (by decide) (by decide) tot159 tot353 rfl pm281 pr_281 rfl pm1543 rfl pm77419
  · rcases Nat.lt_or_ge n 537 with r2 | l2
    · rcases Nat.lt_or_ge n 525 with r3 | l3
      · rcases Nat.lt_or_ge n 519 with r4 | l4
        · rcases Nat.lt_or_ge n 516 with r5 | l5
          · rcases Nat.lt_or_ge n 515 with r6 | l6
            · rcases Nat.lt_or_ge n 514 with r7 | l7
              · obtain rfl : n = 513 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 233) (m := 280) rfl (by decide) (by decide) tot233 tot280 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 514 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 81) (m := 433) rfl (by decide) (by decide) tot81 tot433 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 515 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 259) (m := 256) rfl (by decide) (by decide) tot259 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 518 with r6 | l6
            · rcases Nat.lt_or_ge n 517 with r7 | l7
              · obtain rfl : n = 516 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 55) (m := 461) rfl (by decide) (by decide) tot55 tot461 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 517 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 441) (m := 76) rfl (by decide) (by decide) tot441 tot76 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 518 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 85) (m := 433) rfl (by decide) (by decide) tot85 tot433 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 522 with r5 | l5
          · rcases Nat.lt_or_ge n 521 with r6 | l6
            · rcases Nat.lt_or_ge n 520 with r7 | l7
              · obtain rfl : n = 519 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 191) (m := 328) rfl (by decide) (by decide) tot191 tot328 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 520 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 99) (m := 421) rfl (by decide) (by decide) tot99 tot421 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 521 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 233) (m := 288) rfl (by decide) (by decide) tot233 tot288 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 524 with r6 | l6
            · rcases Nat.lt_or_ge n 523 with r7 | l7
              · obtain rfl : n = 522 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 71) (m := 451) rfl (by decide) (by decide) tot71 tot451 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 523 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 229) (m := 294) rfl (by decide) (by decide) tot229 tot294 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 524 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 123) (m := 401) rfl (by decide) (by decide) tot123 tot401 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 531 with r4 | l4
        · rcases Nat.lt_or_ge n 528 with r5 | l5
          · rcases Nat.lt_or_ge n 527 with r6 | l6
            · rcases Nat.lt_or_ge n 526 with r7 | l7
              · obtain rfl : n = 525 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 325) (m := 200) rfl (by decide) (by decide) tot325 tot200 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 526 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 17) (m := 509) rfl (by decide) (by decide) tot17 tot509 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 527 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 522) rfl (by decide) (by decide) tot5 tot522 rfl pm89 pr_89 rfl pm373 rfl pm7549
          · rcases Nat.lt_or_ge n 530 with r6 | l6
            · rcases Nat.lt_or_ge n 529 with r7 | l7
              · obtain rfl : n = 528 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 101) (m := 427) rfl (by decide) (by decide) tot101 tot427 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 529 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 223) (m := 306) rfl (by decide) (by decide) tot223 tot306 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 530 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 177) (m := 353) rfl (by decide) (by decide) tot177 tot353 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 534 with r5 | l5
          · rcases Nat.lt_or_ge n 533 with r6 | l6
            · rcases Nat.lt_or_ge n 532 with r7 | l7
              · obtain rfl : n = 531 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 193) (m := 338) rfl (by decide) (by decide) tot193 tot338 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 532 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 11) (m := 521) rfl (by decide) (by decide) tot11 tot521 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 533 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 239) (m := 294) rfl (by decide) (by decide) tot239 tot294 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 536 with r6 | l6
            · rcases Nat.lt_or_ge n 535 with r7 | l7
              · obtain rfl : n = 534 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 61) (m := 473) rfl (by decide) (by decide) tot61 tot473 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 535 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 221) (m := 314) rfl (by decide) (by decide) tot221 tot314 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 536 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 75) (m := 461) rfl (by decide) (by decide) tot75 tot461 rfl pm271 pr_271 rfl pm1471 rfl pm71971
    · rcases Nat.lt_or_ge n 549 with r3 | l3
      · rcases Nat.lt_or_ge n 543 with r4 | l4
        · rcases Nat.lt_or_ge n 540 with r5 | l5
          · rcases Nat.lt_or_ge n 539 with r6 | l6
            · rcases Nat.lt_or_ge n 538 with r7 | l7
              · obtain rfl : n = 537 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 221) (m := 316) rfl (by decide) (by decide) tot221 tot316 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 538 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 405) (m := 133) rfl (by decide) (by decide) tot405 tot133 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 539 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 233) (m := 306) rfl (by decide) (by decide) tot233 tot306 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 542 with r6 | l6
            · rcases Nat.lt_or_ge n 541 with r7 | l7
              · obtain rfl : n = 540 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 47) (m := 493) rfl (by decide) (by decide) tot47 tot493 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 541 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 32) (m := 509) rfl (by decide) (by decide) tot32 tot509 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 542 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 73) (m := 469) rfl (by decide) (by decide) tot73 tot469 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 546 with r5 | l5
          · rcases Nat.lt_or_ge n 545 with r6 | l6
            · rcases Nat.lt_or_ge n 544 with r7 | l7
              · obtain rfl : n = 543 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 22) (m := 521) rfl (by decide) (by decide) tot22 tot521 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 544 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 473) rfl (by decide) (by decide) tot71 tot473 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 545 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 124) (m := 421) rfl (by decide) (by decide) tot124 tot421 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 548 with r6 | l6
            · rcases Nat.lt_or_ge n 547 with r7 | l7
              · obtain rfl : n = 546 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 25) (m := 521) rfl (by decide) (by decide) tot25 tot521 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 547 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 229) (m := 318) rfl (by decide) (by decide) tot229 tot318 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 548 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 167) (m := 381) rfl (by decide) (by decide) tot167 tot381 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 555 with r4 | l4
        · rcases Nat.lt_or_ge n 552 with r5 | l5
          · rcases Nat.lt_or_ge n 551 with r6 | l6
            · rcases Nat.lt_or_ge n 550 with r7 | l7
              · obtain rfl : n = 549 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 40) (m := 509) rfl (by decide) (by decide) tot40 tot509 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 550 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 77) (m := 473) rfl (by decide) (by decide) tot77 tot473 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 551 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 227) (m := 324) rfl (by decide) (by decide) tot227 tot324 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 554 with r6 | l6
            · rcases Nat.lt_or_ge n 553 with r7 | l7
              · obtain rfl : n = 552 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 541) rfl (by decide) (by decide) tot11 tot541 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 553 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 191) (m := 362) rfl (by decide) (by decide) tot191 tot362 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 554 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 33) (m := 521) rfl (by decide) (by decide) tot33 tot521 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 558 with r5 | l5
          · rcases Nat.lt_or_ge n 557 with r6 | l6
            · rcases Nat.lt_or_ge n 556 with r7 | l7
              · obtain rfl : n = 555 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 98) (m := 457) rfl (by decide) (by decide) tot98 tot457 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 556 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 181) (m := 375) rfl (by decide) (by decide) tot181 tot375 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 557 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 48) (m := 509) rfl (by decide) (by decide) tot48 tot509 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 559 with r6 | l6
            · obtain rfl : n = 558 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 31) (m := 527) rfl (by decide) (by decide) tot31 tot527 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 559 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 221) (m := 338) rfl (by decide) (by decide) tot221 tot338 rfl pm271 pr_271 rfl pm1471 rfl pm71971

private lemma solve5 (n : ℕ) (l0 : 560 ≤ n) (r0 : n < 655) : 0 < a n := by
  rcases Nat.lt_or_ge n 608 with r1 | l1
  · rcases Nat.lt_or_ge n 584 with r2 | l2
    · rcases Nat.lt_or_ge n 572 with r3 | l3
      · rcases Nat.lt_or_ge n 566 with r4 | l4
        · rcases Nat.lt_or_ge n 563 with r5 | l5
          · rcases Nat.lt_or_ge n 562 with r6 | l6
            · rcases Nat.lt_or_ge n 561 with r7 | l7
              · obtain rfl : n = 560 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 3) (m := 557) rfl (by decide) (by decide) tot3 tot557 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 561 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 4) (m := 557) rfl (by decide) (by decide) tot4 tot557 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 562 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 81) (m := 481) rfl (by decide) (by decide) tot81 tot481 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 565 with r6 | l6
            · rcases Nat.lt_or_ge n 564 with r7 | l7
              · obtain rfl : n = 563 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 6) (m := 557) rfl (by decide) (by decide) tot6 tot557 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 564 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 23) (m := 541) rfl (by decide) (by decide) tot23 tot541 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 565 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 44) (m := 521) rfl (by decide) (by decide) tot44 tot521 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 569 with r5 | l5
          · rcases Nat.lt_or_ge n 568 with r6 | l6
            · rcases Nat.lt_or_ge n 567 with r7 | l7
              · obtain rfl : n = 566 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 93) (m := 473) rfl (by decide) (by decide) tot93 tot473 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 567 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 173) (m := 394) rfl (by decide) (by decide) tot173 tot394 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 568 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 163) (m := 405) rfl (by decide) (by decide) tot163 tot405 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 571 with r6 | l6
            · rcases Nat.lt_or_ge n 570 with r7 | l7
              · obtain rfl : n = 569 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 196) (m := 373) rfl (by decide) (by decide) tot196 tot373 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 570 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 19) (m := 551) rfl (by decide) (by decide) tot19 tot551 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 571 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 50) (m := 521) rfl (by decide) (by decide) tot50 tot521 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 578 with r4 | l4
        · rcases Nat.lt_or_ge n 575 with r5 | l5
          · rcases Nat.lt_or_ge n 574 with r6 | l6
            · rcases Nat.lt_or_ge n 573 with r7 | l7
              · obtain rfl : n = 572 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 556) (m := 16) rfl (by decide) (by decide) tot556 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 573 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 224) (m := 349) rfl (by decide) (by decide) tot224 tot349 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 574 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 41) (m := 533) rfl (by decide) (by decide) tot41 tot533 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 577 with r6 | l6
            · rcases Nat.lt_or_ge n 576 with r7 | l7
              · obtain rfl : n = 575 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 154) (m := 421) rfl (by decide) (by decide) tot154 tot421 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 576 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 505) rfl (by decide) (by decide) tot71 tot505 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 577 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 176) (m := 401) rfl (by decide) (by decide) tot176 tot401 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 581 with r5 | l5
          · rcases Nat.lt_or_ge n 580 with r6 | l6
            · rcases Nat.lt_or_ge n 579 with r7 | l7
              · obtain rfl : n = 578 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 19) (m := 559) rfl (by decide) (by decide) tot19 tot559 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 579 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 182) (m := 397) rfl (by decide) (by decide) tot182 tot397 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 580 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 551) rfl (by decide) (by decide) tot29 tot551 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 583 with r6 | l6
            · rcases Nat.lt_or_ge n 582 with r7 | l7
              · obtain rfl : n = 581 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 292) (m := 289) rfl (by decide) (by decide) tot292 tot289 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 582 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 5) (m := 577) rfl (by decide) (by decide) tot5 tot577 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 583 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 327) (m := 256) rfl (by decide) (by decide) tot327 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 596 with r3 | l3
      · rcases Nat.lt_or_ge n 590 with r4 | l4
        · rcases Nat.lt_or_ge n 587 with r5 | l5
          · rcases Nat.lt_or_ge n 586 with r6 | l6
            · rcases Nat.lt_or_ge n 585 with r7 | l7
              · obtain rfl : n = 584 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 131) (m := 453) rfl (by decide) (by decide) tot131 tot453 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 585 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 8) (m := 577) rfl (by decide) (by decide) tot8 tot577 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 586 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 27) (m := 559) rfl (by decide) (by decide) tot27 tot559 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 589 with r6 | l6
            · rcases Nat.lt_or_ge n 588 with r7 | l7
              · obtain rfl : n = 587 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 10) (m := 577) rfl (by decide) (by decide) tot10 tot577 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 588 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 29) (m := 559) rfl (by decide) (by decide) tot29 tot559 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 589 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 197) (m := 392) rfl (by decide) (by decide) tot197 tot392 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 593 with r5 | l5
          · rcases Nat.lt_or_ge n 592 with r6 | l6
            · rcases Nat.lt_or_ge n 591 with r7 | l7
              · obtain rfl : n = 590 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 37) (m := 553) rfl (by decide) (by decide) tot37 tot553 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 591 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 167) (m := 424) rfl (by decide) (by decide) tot167 tot424 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 592 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 81) (m := 511) rfl (by decide) (by decide) tot81 tot511 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 595 with r6 | l6
            · rcases Nat.lt_or_ge n 594 with r7 | l7
              · obtain rfl : n = 593 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 160) (m := 433) rfl (by decide) (by decide) tot160 tot433 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 594 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 11) (m := 583) rfl (by decide) (by decide) tot11 tot583 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 595 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 162) (m := 433) rfl (by decide) (by decide) tot162 tot433 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 602 with r4 | l4
        · rcases Nat.lt_or_ge n 599 with r5 | l5
          · rcases Nat.lt_or_ge n 598 with r6 | l6
            · rcases Nat.lt_or_ge n 597 with r7 | l7
              · obtain rfl : n = 596 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 137) (m := 459) rfl (by decide) (by decide) tot137 tot459 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 597 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 193) (m := 404) rfl (by decide) (by decide) tot193 tot404 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 598 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 109) (m := 489) rfl (by decide) (by decide) tot109 tot489 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 601 with r6 | l6
            · rcases Nat.lt_or_ge n 600 with r7 | l7
              · obtain rfl : n = 599 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 163) (m := 436) rfl (by decide) (by decide) tot163 tot436 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 600 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 61) (m := 539) rfl (by decide) (by decide) tot61 tot539 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 601 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 200) (m := 401) rfl (by decide) (by decide) tot200 tot401 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 605 with r5 | l5
          · rcases Nat.lt_or_ge n 604 with r6 | l6
            · rcases Nat.lt_or_ge n 603 with r7 | l7
              · obtain rfl : n = 602 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 502) (m := 100) rfl (by decide) (by decide) tot502 tot100 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 603 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 191) (m := 412) rfl (by decide) (by decide) tot191 tot412 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 604 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 89) (m := 515) rfl (by decide) (by decide) tot89 tot515 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 607 with r6 | l6
            · rcases Nat.lt_or_ge n 606 with r7 | l7
              · obtain rfl : n = 605 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 448) (m := 157) rfl (by decide) (by decide) tot448 tot157 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 606 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 478) (m := 128) rfl (by decide) (by decide) tot478 tot128 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 607 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 351) (m := 256) rfl (by decide) (by decide) tot351 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
  · rcases Nat.lt_or_ge n 632 with r2 | l2
    · rcases Nat.lt_or_ge n 620 with r3 | l3
      · rcases Nat.lt_or_ge n 614 with r4 | l4
        · rcases Nat.lt_or_ge n 611 with r5 | l5
          · rcases Nat.lt_or_ge n 610 with r6 | l6
            · rcases Nat.lt_or_ge n 609 with r7 | l7
              · obtain rfl : n = 608 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 25) (m := 583) rfl (by decide) (by decide) tot25 tot583 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 609 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 484) (m := 125) rfl (by decide) (by decide) tot484 tot125 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 610 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 71) (m := 539) rfl (by decide) (by decide) tot71 tot539 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 613 with r6 | l6
            · rcases Nat.lt_or_ge n 612 with r7 | l7
              · obtain rfl : n = 611 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 150) (m := 461) rfl (by decide) (by decide) tot150 tot461 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 612 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 47) (m := 565) rfl (by decide) (by decide) tot47 tot565 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 613 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 216) (m := 397) rfl (by decide) (by decide) tot216 tot397 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 617 with r5 | l5
          · rcases Nat.lt_or_ge n 616 with r6 | l6
            · rcases Nat.lt_or_ge n 615 with r7 | l7
              · obtain rfl : n = 614 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 137) (m := 477) rfl (by decide) (by decide) tot137 tot477 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 615 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 157) (m := 458) rfl (by decide) (by decide) tot157 tot458 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 616 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 611) rfl (by decide) (by decide) tot5 tot611 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 619 with r6 | l6
            · rcases Nat.lt_or_ge n 618 with r7 | l7
              · obtain rfl : n = 617 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 448) (m := 169) rfl (by decide) (by decide) tot448 tot169 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 618 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 554) (m := 64) rfl (by decide) (by decide) tot554 tot64 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 619 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 8) (m := 611) rfl (by decide) (by decide) tot8 tot611 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 626 with r4 | l4
        · rcases Nat.lt_or_ge n 623 with r5 | l5
          · rcases Nat.lt_or_ge n 622 with r6 | l6
            · rcases Nat.lt_or_ge n 621 with r7 | l7
              · obtain rfl : n = 620 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 131) (m := 489) rfl (by decide) (by decide) tot131 tot489 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 621 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 124) (m := 497) rfl (by decide) (by decide) tot124 tot497 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 622 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 109) (m := 513) rfl (by decide) (by decide) tot109 tot513 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 625 with r6 | l6
            · rcases Nat.lt_or_ge n 624 with r7 | l7
              · obtain rfl : n = 623 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 512) (m := 111) rfl (by decide) (by decide) tot512 tot111 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 624 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 512) (m := 112) rfl (by decide) (by decide) tot512 tot112 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 625 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 167) (m := 458) rfl (by decide) (by decide) tot167 tot458 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 629 with r5 | l5
          · rcases Nat.lt_or_ge n 628 with r6 | l6
            · rcases Nat.lt_or_ge n 627 with r7 | l7
              · obtain rfl : n = 626 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 81) (m := 545) rfl (by decide) (by decide) tot81 tot545 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 627 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 169) (m := 458) rfl (by decide) (by decide) tot169 tot458 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 628 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 97) (m := 531) rfl (by decide) (by decide) tot97 tot531 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 631 with r6 | l6
            · rcases Nat.lt_or_ge n 630 with r7 | l7
              · obtain rfl : n = 629 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 512) (m := 117) rfl (by decide) (by decide) tot512 tot117 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 630 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 623) rfl (by decide) (by decide) tot7 tot623 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 631 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 199) (m := 432) rfl (by decide) (by decide) tot199 tot432 rfl pm271 pr_271 rfl pm1471 rfl pm71971
    · rcases Nat.lt_or_ge n 644 with r3 | l3
      · rcases Nat.lt_or_ge n 638 with r4 | l4
        · rcases Nat.lt_or_ge n 635 with r5 | l5
          · rcases Nat.lt_or_ge n 634 with r6 | l6
            · rcases Nat.lt_or_ge n 633 with r7 | l7
              · obtain rfl : n = 632 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 9) (m := 623) rfl (by decide) (by decide) tot9 tot623 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 633 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 151) (m := 482) rfl (by decide) (by decide) tot151 tot482 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 634 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 629) rfl (by decide) (by decide) tot5 tot629 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 637 with r6 | l6
            · rcases Nat.lt_or_ge n 636 with r7 | l7
              · obtain rfl : n = 635 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 574) (m := 61) rfl (by decide) (by decide) tot574 tot61 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 636 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 61) (m := 575) rfl (by decide) (by decide) tot61 tot575 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 637 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 288) (m := 349) rfl (by decide) (by decide) tot288 tot349 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 641 with r5 | l5
          · rcases Nat.lt_or_ge n 640 with r6 | l6
            · rcases Nat.lt_or_ge n 639 with r7 | l7
              · obtain rfl : n = 638 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 107) (m := 531) rfl (by decide) (by decide) tot107 tot531 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 639 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 151) (m := 488) rfl (by decide) (by decide) tot151 tot488 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 640 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 17) (m := 623) rfl (by decide) (by decide) tot17 tot623 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 643 with r6 | l6
            · rcases Nat.lt_or_ge n 642 with r7 | l7
              · obtain rfl : n = 641 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 400) (m := 241) rfl (by decide) (by decide) tot400 tot241 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 642 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 243) (m := 399) rfl (by decide) (by decide) tot243 tot399 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 643 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 32) (m := 611) rfl (by decide) (by decide) tot32 tot611 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 650 with r4 | l4
        · rcases Nat.lt_or_ge n 647 with r5 | l5
          · rcases Nat.lt_or_ge n 646 with r6 | l6
            · rcases Nat.lt_or_ge n 645 with r7 | l7
              · obtain rfl : n = 644 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 101) (m := 543) rfl (by decide) (by decide) tot101 tot543 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 645 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 181) (m := 464) rfl (by decide) (by decide) tot181 tot464 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 646 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 133) (m := 513) rfl (by decide) (by decide) tot133 tot513 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 649 with r6 | l6
            · rcases Nat.lt_or_ge n 648 with r7 | l7
              · obtain rfl : n = 647 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 151) (m := 496) rfl (by decide) (by decide) tot151 tot496 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 648 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 243) (m := 405) rfl (by decide) (by decide) tot243 tot405 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 649 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 192) (m := 457) rfl (by decide) (by decide) tot192 tot457 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 653 with r5 | l5
          · rcases Nat.lt_or_ge n 652 with r6 | l6
            · rcases Nat.lt_or_ge n 651 with r7 | l7
              · obtain rfl : n = 650 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 25) (m := 625) rfl (by decide) (by decide) tot25 tot625 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 651 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 327) (m := 324) rfl (by decide) (by decide) tot327 tot324 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 652 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 3) (m := 649) rfl (by decide) (by decide) tot3 tot649 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 654 with r6 | l6
            · obtain rfl : n = 653 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 4) (m := 649) rfl (by decide) (by decide) tot4 tot649 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 654 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 19) (m := 635) rfl (by decide) (by decide) tot19 tot635 rfl pm271 pr_271 rfl pm1471 rfl pm71971

private lemma solve6 (n : ℕ) (l0 : 655 ≤ n) (r0 : n < 750) : 0 < a n := by
  rcases Nat.lt_or_ge n 703 with r1 | l1
  · rcases Nat.lt_or_ge n 679 with r2 | l2
    · rcases Nat.lt_or_ge n 667 with r3 | l3
      · rcases Nat.lt_or_ge n 661 with r4 | l4
        · rcases Nat.lt_or_ge n 658 with r5 | l5
          · rcases Nat.lt_or_ge n 657 with r6 | l6
            · rcases Nat.lt_or_ge n 656 with r7 | l7
              · obtain rfl : n = 655 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 32) (m := 623) rfl (by decide) (by decide) tot32 tot623 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 656 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 625) rfl (by decide) (by decide) tot31 tot625 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 657 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 163) (m := 494) rfl (by decide) (by decide) tot163 tot494 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 660 with r6 | l6
            · rcases Nat.lt_or_ge n 659 with r7 | l7
              · obtain rfl : n = 658 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 33) (m := 625) rfl (by decide) (by decide) tot33 tot625 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 659 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 94) (m := 565) rfl (by decide) (by decide) tot94 tot565 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 660 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 512) (m := 148) rfl (by decide) (by decide) tot512 tot148 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 664 with r5 | l5
          · rcases Nat.lt_or_ge n 663 with r6 | l6
            · rcases Nat.lt_or_ge n 662 with r7 | l7
              · obtain rfl : n = 661 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 405) (m := 256) rfl (by decide) (by decide) tot405 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 662 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 27) (m := 635) rfl (by decide) (by decide) tot27 tot635 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 663 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 124) (m := 539) rfl (by decide) (by decide) tot124 tot539 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 666 with r6 | l6
            · rcases Nat.lt_or_ge n 665 with r7 | l7
              · obtain rfl : n = 664 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 27) (m := 637) rfl (by decide) (by decide) tot27 tot637 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 665 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 348) (m := 317) rfl (by decide) (by decide) tot348 tot317 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 666 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 11) (m := 655) rfl (by decide) (by decide) tot11 tot655 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 673 with r4 | l4
        · rcases Nat.lt_or_ge n 670 with r5 | l5
          · rcases Nat.lt_or_ge n 669 with r6 | l6
            · rcases Nat.lt_or_ge n 668 with r7 | l7
              · obtain rfl : n = 667 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 193) (m := 474) rfl (by decide) (by decide) tot193 tot474 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 668 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 43) (m := 625) rfl (by decide) (by decide) tot43 tot625 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 669 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 44) (m := 625) rfl (by decide) (by decide) tot44 tot625 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 672 with r6 | l6
            · rcases Nat.lt_or_ge n 671 with r7 | l7
              · obtain rfl : n = 670 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 73) (m := 597) rfl (by decide) (by decide) tot73 tot597 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 671 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 256) (m := 415) rfl (by decide) (by decide) tot256 tot415 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 672 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 297) (m := 375) rfl (by decide) (by decide) tot297 tot375 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 676 with r5 | l5
          · rcases Nat.lt_or_ge n 675 with r6 | l6
            · rcases Nat.lt_or_ge n 674 with r7 | l7
              · obtain rfl : n = 673 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 128) (m := 545) rfl (by decide) (by decide) tot128 tot545 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 674 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 49) (m := 625) rfl (by decide) (by decide) tot49 tot625 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 675 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 50) (m := 625) rfl (by decide) (by decide) tot50 tot625 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 678 with r6 | l6
            · rcases Nat.lt_or_ge n 677 with r7 | l7
              · obtain rfl : n = 676 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 73) (m := 603) rfl (by decide) (by decide) tot73 tot603 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 677 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 22) (m := 655) rfl (by decide) (by decide) tot22 tot655 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 678 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 41) (m := 637) rfl (by decide) (by decide) tot41 tot637 rfl pm293 pr_293 rfl pm1621 rfl pm84229
    · rcases Nat.lt_or_ge n 691 with r3 | l3
      · rcases Nat.lt_or_ge n 685 with r4 | l4
        · rcases Nat.lt_or_ge n 682 with r5 | l5
          · rcases Nat.lt_or_ge n 681 with r6 | l6
            · rcases Nat.lt_or_ge n 680 with r7 | l7
              · obtain rfl : n = 679 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 243) (m := 436) rfl (by decide) (by decide) tot243 tot436 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 680 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 25) (m := 655) rfl (by decide) (by decide) tot25 tot655 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 681 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 181) (m := 500) rfl (by decide) (by decide) tot181 tot500 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 684 with r6 | l6
            · rcases Nat.lt_or_ge n 683 with r7 | l7
              · obtain rfl : n = 682 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 121) (m := 561) rfl (by decide) (by decide) tot121 tot561 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 683 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 191) (m := 492) rfl (by decide) (by decide) tot191 tot492 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 684 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 5) (m := 679) rfl (by decide) (by decide) tot5 tot679 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 688 with r5 | l5
          · rcases Nat.lt_or_ge n 687 with r6 | l6
            · rcases Nat.lt_or_ge n 686 with r7 | l7
              · obtain rfl : n = 685 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 149) (m := 536) rfl (by decide) (by decide) tot149 tot536 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 686 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 83) (m := 603) rfl (by decide) (by decide) tot83 tot603 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 687 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 62) (m := 625) rfl (by decide) (by decide) tot62 tot625 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 690 with r6 | l6
            · rcases Nat.lt_or_ge n 689 with r7 | l7
              · obtain rfl : n = 688 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 97) (m := 591) rfl (by decide) (by decide) tot97 tot591 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 689 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 54) (m := 635) rfl (by decide) (by decide) tot54 tot635 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 690 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 398) (m := 292) rfl (by decide) (by decide) tot398 tot292 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 697 with r4 | l4
        · rcases Nat.lt_or_ge n 694 with r5 | l5
          · rcases Nat.lt_or_ge n 693 with r6 | l6
            · rcases Nat.lt_or_ge n 692 with r7 | l7
              · obtain rfl : n = 691 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 54) (m := 637) rfl (by decide) (by decide) tot54 tot637 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 692 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 436) (m := 256) rfl (by decide) (by decide) tot436 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 693 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 131) (m := 562) rfl (by decide) (by decide) tot131 tot562 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 696 with r6 | l6
            · rcases Nat.lt_or_ge n 695 with r7 | l7
              · obtain rfl : n = 694 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 61) (m := 633) rfl (by decide) (by decide) tot61 tot633 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 695 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 163) (m := 532) rfl (by decide) (by decide) tot163 tot532 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 696 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 123) (m := 573) rfl (by decide) (by decide) tot123 tot573 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 700 with r5 | l5
          · rcases Nat.lt_or_ge n 699 with r6 | l6
            · rcases Nat.lt_or_ge n 698 with r7 | l7
              · obtain rfl : n = 697 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 167) (m := 530) rfl (by decide) (by decide) tot167 tot530 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 698 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 131) (m := 567) rfl (by decide) (by decide) tot131 tot567 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 699 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 131) (m := 568) rfl (by decide) (by decide) tot131 tot568 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 702 with r6 | l6
            · rcases Nat.lt_or_ge n 701 with r7 | l7
              · obtain rfl : n = 700 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 61) (m := 639) rfl (by decide) (by decide) tot61 tot639 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 701 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 685) rfl (by decide) (by decide) tot16 tot685 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 702 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 189) (m := 513) rfl (by decide) (by decide) tot189 tot513 rfl pm271 pr_271 rfl pm1471 rfl pm71971
  · rcases Nat.lt_or_ge n 727 with r2 | l2
    · rcases Nat.lt_or_ge n 715 with r3 | l3
      · rcases Nat.lt_or_ge n 709 with r4 | l4
        · rcases Nat.lt_or_ge n 706 with r5 | l5
          · rcases Nat.lt_or_ge n 705 with r6 | l6
            · rcases Nat.lt_or_ge n 704 with r7 | l7
              · obtain rfl : n = 703 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 8) (m := 695) rfl (by decide) (by decide) tot8 tot695 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 704 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 633) rfl (by decide) (by decide) tot71 tot633 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 705 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 157) (m := 548) rfl (by decide) (by decide) tot157 tot548 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 708 with r6 | l6
            · rcases Nat.lt_or_ge n 707 with r7 | l7
              · obtain rfl : n = 706 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 422) (m := 284) rfl (by decide) (by decide) tot422 tot284 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 707 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 162) (m := 545) rfl (by decide) (by decide) tot162 tot545 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 708 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 111) (m := 597) rfl (by decide) (by decide) tot111 tot597 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 712 with r5 | l5
          · rcases Nat.lt_or_ge n 711 with r6 | l6
            · rcases Nat.lt_or_ge n 710 with r7 | l7
              · obtain rfl : n = 709 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 360) (m := 349) rfl (by decide) (by decide) tot360 tot349 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 710 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 639) rfl (by decide) (by decide) tot71 tot639 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 711 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 127) (m := 584) rfl (by decide) (by decide) tot127 tot584 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 714 with r6 | l6
            · rcases Nat.lt_or_ge n 713 with r7 | l7
              · obtain rfl : n = 712 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 17) (m := 695) rfl (by decide) (by decide) tot17 tot695 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 713 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 640) (m := 73) rfl (by decide) (by decide) tot640 tot73 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 714 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 458) (m := 256) rfl (by decide) (by decide) tot458 tot256 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 721 with r4 | l4
        · rcases Nat.lt_or_ge n 718 with r5 | l5
          · rcases Nat.lt_or_ge n 717 with r6 | l6
            · rcases Nat.lt_or_ge n 716 with r7 | l7
              · obtain rfl : n = 715 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 161) (m := 554) rfl (by decide) (by decide) tot161 tot554 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 716 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 83) (m := 633) rfl (by decide) (by decide) tot83 tot633 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 717 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 169) (m := 548) rfl (by decide) (by decide) tot169 tot548 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 720 with r6 | l6
            · rcases Nat.lt_or_ge n 719 with r7 | l7
              · obtain rfl : n = 718 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 33) (m := 685) rfl (by decide) (by decide) tot33 tot685 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 719 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 127) (m := 592) rfl (by decide) (by decide) tot127 tot592 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 720 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 117) (m := 603) rfl (by decide) (by decide) tot117 tot603 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 724 with r5 | l5
          · rcases Nat.lt_or_ge n 723 with r6 | l6
            · rcases Nat.lt_or_ge n 722 with r7 | l7
              · obtain rfl : n = 721 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 137) (m := 584) rfl (by decide) (by decide) tot137 tot584 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 722 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 83) (m := 639) rfl (by decide) (by decide) tot83 tot639 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 723 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 98) (m := 625) rfl (by decide) (by decide) tot98 tot625 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 726 with r6 | l6
            · rcases Nat.lt_or_ge n 725 with r7 | l7
              · obtain rfl : n = 724 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 362) (m := 362) rfl (by decide) (by decide) tot362 tot362 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 725 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 151) (m := 574) rfl (by decide) (by decide) tot151 tot574 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 726 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 93) (m := 633) rfl (by decide) (by decide) tot93 tot633 rfl pm271 pr_271 rfl pm1471 rfl pm71971
    · rcases Nat.lt_or_ge n 739 with r3 | l3
      · rcases Nat.lt_or_ge n 733 with r4 | l4
        · rcases Nat.lt_or_ge n 730 with r5 | l5
          · rcases Nat.lt_or_ge n 729 with r6 | l6
            · rcases Nat.lt_or_ge n 728 with r7 | l7
              · obtain rfl : n = 727 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 32) (m := 695) rfl (by decide) (by decide) tot32 tot695 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 728 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 59) (m := 669) rfl (by decide) (by decide) tot59 tot669 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 729 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 137) (m := 592) rfl (by decide) (by decide) tot137 tot592 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 732 with r6 | l6
            · rcases Nat.lt_or_ge n 731 with r7 | l7
              · obtain rfl : n = 730 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 43) (m := 687) rfl (by decide) (by decide) tot43 tot687 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 731 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 218) (m := 513) rfl (by decide) (by decide) tot218 tot513 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 732 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 93) (m := 639) rfl (by decide) (by decide) tot93 tot639 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 736 with r5 | l5
          · rcases Nat.lt_or_ge n 735 with r6 | l6
            · rcases Nat.lt_or_ge n 734 with r7 | l7
              · obtain rfl : n = 733 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 576) (m := 157) rfl (by decide) (by decide) tot576 tot157 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 734 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 65) (m := 669) rfl (by decide) (by decide) tot65 tot669 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 735 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 127) (m := 608) rfl (by decide) (by decide) tot127 tot608 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 738 with r6 | l6
            · rcases Nat.lt_or_ge n 737 with r7 | l7
              · obtain rfl : n = 736 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 49) (m := 687) rfl (by decide) (by decide) tot49 tot687 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 737 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 139) (m := 598) rfl (by decide) (by decide) tot139 tot598 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 738 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 81) (m := 657) rfl (by decide) (by decide) tot81 tot657 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 745 with r4 | l4
        · rcases Nat.lt_or_ge n 742 with r5 | l5
          · rcases Nat.lt_or_ge n 741 with r6 | l6
            · rcases Nat.lt_or_ge n 740 with r7 | l7
              · obtain rfl : n = 739 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 181) (m := 558) rfl (by decide) (by decide) tot181 tot558 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 740 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 53) (m := 687) rfl (by decide) (by decide) tot53 tot687 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 741 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 149) (m := 592) rfl (by decide) (by decide) tot149 tot592 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 744 with r6 | l6
            · rcases Nat.lt_or_ge n 743 with r7 | l7
              · obtain rfl : n = 742 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 79) (m := 663) rfl (by decide) (by decide) tot79 tot663 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 743 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 146) (m := 597) rfl (by decide) (by decide) tot146 tot597 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 744 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 382) (m := 362) rfl (by decide) (by decide) tot382 tot362 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 748 with r5 | l5
          · rcases Nat.lt_or_ge n 747 with r6 | l6
            · rcases Nat.lt_or_ge n 746 with r7 | l7
              · obtain rfl : n = 745 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 576) (m := 169) rfl (by decide) (by decide) tot576 tot169 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 746 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 715) rfl (by decide) (by decide) tot31 tot715 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 747 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 113) (m := 634) rfl (by decide) (by decide) tot113 tot634 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 749 with r6 | l6
            · obtain rfl : n = 748 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 37) (m := 711) rfl (by decide) (by decide) tot37 tot711 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 749 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 146) (m := 603) rfl (by decide) (by decide) tot146 tot603 rfl pm271 pr_271 rfl pm1471 rfl pm71971

private lemma solve7 (n : ℕ) (l0 : 750 ≤ n) (r0 : n < 845) : 0 < a n := by
  rcases Nat.lt_or_ge n 798 with r1 | l1
  · rcases Nat.lt_or_ge n 774 with r2 | l2
    · rcases Nat.lt_or_ge n 762 with r3 | l3
      · rcases Nat.lt_or_ge n 756 with r4 | l4
        · rcases Nat.lt_or_ge n 753 with r5 | l5
          · rcases Nat.lt_or_ge n 752 with r6 | l6
            · rcases Nat.lt_or_ge n 751 with r7 | l7
              · obtain rfl : n = 750 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 69) (m := 681) rfl (by decide) (by decide) tot69 tot681 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 751 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 148) (m := 603) rfl (by decide) (by decide) tot148 tot603 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 752 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 89) (m := 663) rfl (by decide) (by decide) tot89 tot663 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 755 with r6 | l6
            · rcases Nat.lt_or_ge n 754 with r7 | l7
              · obtain rfl : n = 753 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 28) (m := 725) rfl (by decide) (by decide) tot28 tot725 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 754 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 723) rfl (by decide) (by decide) tot31 tot723 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 755 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 122) (m := 633) rfl (by decide) (by decide) tot122 tot633 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 759 with r5 | l5
          · rcases Nat.lt_or_ge n 758 with r6 | l6
            · rcases Nat.lt_or_ge n 757 with r7 | l7
              · obtain rfl : n = 756 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 135) (m := 621) rfl (by decide) (by decide) tot135 tot621 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 757 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 648) (m := 109) rfl (by decide) (by decide) tot648 tot109 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 758 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 47) (m := 711) rfl (by decide) (by decide) tot47 tot711 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 761 with r6 | l6
            · rcases Nat.lt_or_ge n 760 with r7 | l7
              · obtain rfl : n = 759 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 155) (m := 604) rfl (by decide) (by decide) tot155 tot604 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 760 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 43) (m := 717) rfl (by decide) (by decide) tot43 tot717 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 761 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 109) (m := 652) rfl (by decide) (by decide) tot109 tot652 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 768 with r4 | l4
        · rcases Nat.lt_or_ge n 765 with r5 | l5
          · rcases Nat.lt_or_ge n 764 with r6 | l6
            · rcases Nat.lt_or_ge n 763 with r7 | l7
              · obtain rfl : n = 762 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 81) (m := 681) rfl (by decide) (by decide) tot81 tot681 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 763 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 137) (m := 626) rfl (by decide) (by decide) tot137 tot626 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 764 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 41) (m := 723) rfl (by decide) (by decide) tot41 tot723 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 767 with r6 | l6
            · rcases Nat.lt_or_ge n 766 with r7 | l7
              · obtain rfl : n = 765 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 137) (m := 628) rfl (by decide) (by decide) tot137 tot628 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 766 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 49) (m := 717) rfl (by decide) (by decide) tot49 tot717 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 767 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 243) (m := 524) rfl (by decide) (by decide) tot243 tot524 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 771 with r5 | l5
          · rcases Nat.lt_or_ge n 770 with r6 | l6
            · rcases Nat.lt_or_ge n 769 with r7 | l7
              · obtain rfl : n = 768 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 51) (m := 717) rfl (by decide) (by decide) tot51 tot717 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 769 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 137) (m := 632) rfl (by decide) (by decide) tot137 tot632 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 770 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 59) (m := 711) rfl (by decide) (by decide) tot59 tot711 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 773 with r6 | l6
            · rcases Nat.lt_or_ge n 772 with r7 | l7
              · obtain rfl : n = 771 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 107) (m := 664) rfl (by decide) (by decide) tot107 tot664 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 772 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 314) (m := 458) rfl (by decide) (by decide) tot314 tot458 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 773 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 197) (m := 576) rfl (by decide) (by decide) tot197 tot576 rfl pm293 pr_293 rfl pm1621 rfl pm84229
    · rcases Nat.lt_or_ge n 786 with r3 | l3
      · rcases Nat.lt_or_ge n 780 with r4 | l4
        · rcases Nat.lt_or_ge n 777 with r5 | l5
          · rcases Nat.lt_or_ge n 776 with r6 | l6
            · rcases Nat.lt_or_ge n 775 with r7 | l7
              · obtain rfl : n = 774 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 63) (m := 711) rfl (by decide) (by decide) tot63 tot711 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 775 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 181) (m := 594) rfl (by decide) (by decide) tot181 tot594 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 776 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 101) (m := 675) rfl (by decide) (by decide) tot101 tot675 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 779 with r6 | l6
            · rcases Nat.lt_or_ge n 778 with r7 | l7
              · obtain rfl : n = 777 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 103) (m := 674) rfl (by decide) (by decide) tot103 tot674 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 778 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 25) (m := 753) rfl (by decide) (by decide) tot25 tot753 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 779 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 145) (m := 634) rfl (by decide) (by decide) tot145 tot634 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 783 with r5 | l5
          · rcases Nat.lt_or_ge n 782 with r6 | l6
            · rcases Nat.lt_or_ge n 781 with r7 | l7
              · obtain rfl : n = 780 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 356) (m := 424) rfl (by decide) (by decide) tot356 tot424 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 781 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 64) (m := 717) rfl (by decide) (by decide) tot64 tot717 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 782 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 35) (m := 747) rfl (by decide) (by decide) tot35 tot747 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 785 with r6 | l6
            · rcases Nat.lt_or_ge n 784 with r7 | l7
              · obtain rfl : n = 783 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 131) (m := 652) rfl (by decide) (by decide) tot131 tot652 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 784 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 31) (m := 753) rfl (by decide) (by decide) tot31 tot753 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 785 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 128) (m := 657) rfl (by decide) (by decide) tot128 tot657 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 792 with r4 | l4
        · rcases Nat.lt_or_ge n 789 with r5 | l5
          · rcases Nat.lt_or_ge n 788 with r6 | l6
            · rcases Nat.lt_or_ge n 787 with r7 | l7
              · obtain rfl : n = 786 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 33) (m := 753) rfl (by decide) (by decide) tot33 tot753 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 787 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 113) (m := 674) rfl (by decide) (by decide) tot113 tot674 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 788 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 113) (m := 675) rfl (by decide) (by decide) tot113 tot675 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 791 with r6 | l6
            · rcases Nat.lt_or_ge n 790 with r7 | l7
              · obtain rfl : n = 789 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 405) (m := 384) rfl (by decide) (by decide) tot405 tot384 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 790 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 302) (m := 488) rfl (by decide) (by decide) tot302 tot488 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 791 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 103) (m := 688) rfl (by decide) (by decide) tot103 tot688 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 795 with r5 | l5
          · rcases Nat.lt_or_ge n 794 with r6 | l6
            · rcases Nat.lt_or_ge n 793 with r7 | l7
              · obtain rfl : n = 792 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 45) (m := 747) rfl (by decide) (by decide) tot45 tot747 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 793 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 624) (m := 169) rfl (by decide) (by decide) tot624 tot169 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 794 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 47) (m := 747) rfl (by decide) (by decide) tot47 tot747 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 797 with r6 | l6
            · rcases Nat.lt_or_ge n 796 with r7 | l7
              · obtain rfl : n = 795 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 97) (m := 698) rfl (by decide) (by decide) tot97 tot698 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 796 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 43) (m := 753) rfl (by decide) (by decide) tot43 tot753 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 797 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 768) (m := 29) rfl (by decide) (by decide) tot768 tot29 rfl pm271 pr_271 rfl pm1471 rfl pm71971
  · rcases Nat.lt_or_ge n 822 with r2 | l2
    · rcases Nat.lt_or_ge n 810 with r3 | l3
      · rcases Nat.lt_or_ge n 804 with r4 | l4
        · rcases Nat.lt_or_ge n 801 with r5 | l5
          · rcases Nat.lt_or_ge n 800 with r6 | l6
            · rcases Nat.lt_or_ge n 799 with r7 | l7
              · obtain rfl : n = 798 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 81) (m := 717) rfl (by decide) (by decide) tot81 tot717 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 799 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 52) (m := 747) rfl (by decide) (by decide) tot52 tot747 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 800 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 125) (m := 675) rfl (by decide) (by decide) tot125 tot675 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 803 with r6 | l6
            · rcases Nat.lt_or_ge n 802 with r7 | l7
              · obtain rfl : n = 801 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 109) (m := 692) rfl (by decide) (by decide) tot109 tot692 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 802 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 19) (m := 783) rfl (by decide) (by decide) tot19 tot783 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 803 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 50) (m := 753) rfl (by decide) (by decide) tot50 tot753 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 807 with r5 | l5
          · rcases Nat.lt_or_ge n 806 with r6 | l6
            · rcases Nat.lt_or_ge n 805 with r7 | l7
              · obtain rfl : n = 804 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 15) (m := 789) rfl (by decide) (by decide) tot15 tot789 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 805 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 16) (m := 789) rfl (by decide) (by decide) tot16 tot789 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 806 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 35) (m := 771) rfl (by decide) (by decide) tot35 tot771 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 809 with r6 | l6
            · rcases Nat.lt_or_ge n 808 with r7 | l7
              · obtain rfl : n = 807 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 187) (m := 620) rfl (by decide) (by decide) tot187 tot620 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 808 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 7) (m := 801) rfl (by decide) (by decide) tot7 tot801 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 809 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 20) (m := 789) rfl (by decide) (by decide) tot20 tot789 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 816 with r4 | l4
        · rcases Nat.lt_or_ge n 813 with r5 | l5
          · rcases Nat.lt_or_ge n 812 with r6 | l6
            · rcases Nat.lt_or_ge n 811 with r7 | l7
              · obtain rfl : n = 810 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 3) (m := 807) rfl (by decide) (by decide) tot3 tot807 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 811 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 4) (m := 807) rfl (by decide) (by decide) tot4 tot807 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 812 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 783) rfl (by decide) (by decide) tot29 tot783 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 815 with r6 | l6
            · rcases Nat.lt_or_ge n 814 with r7 | l7
              · obtain rfl : n = 813 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 137) (m := 676) rfl (by decide) (by decide) tot137 tot676 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 814 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 9) (m := 805) rfl (by decide) (by decide) tot9 tot805 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 815 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 128) (m := 687) rfl (by decide) (by decide) tot128 tot687 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 819 with r5 | l5
          · rcases Nat.lt_or_ge n 818 with r6 | l6
            · rcases Nat.lt_or_ge n 817 with r7 | l7
              · obtain rfl : n = 816 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 27) (m := 789) rfl (by decide) (by decide) tot27 tot789 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 817 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 119) (m := 698) rfl (by decide) (by decide) tot119 tot698 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 818 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 17) (m := 801) rfl (by decide) (by decide) tot17 tot801 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 821 with r6 | l6
            · rcases Nat.lt_or_ge n 820 with r7 | l7
              · obtain rfl : n = 819 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 103) (m := 716) rfl (by decide) (by decide) tot103 tot716 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 820 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 13) (m := 807) rfl (by decide) (by decide) tot13 tot807 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 821 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 173) (m := 648) rfl (by decide) (by decide) tot173 tot648 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 834 with r3 | l3
      · rcases Nat.lt_or_ge n 828 with r4 | l4
        · rcases Nat.lt_or_ge n 825 with r5 | l5
          · rcases Nat.lt_or_ge n 824 with r6 | l6
            · rcases Nat.lt_or_ge n 823 with r7 | l7
              · obtain rfl : n = 822 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 81) (m := 741) rfl (by decide) (by decide) tot81 tot741 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 823 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 171) (m := 652) rfl (by decide) (by decide) tot171 tot652 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 824 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 11) (m := 813) rfl (by decide) (by decide) tot11 tot813 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 827 with r6 | l6
            · rcases Nat.lt_or_ge n 826 with r7 | l7
              · obtain rfl : n = 825 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 121) (m := 704) rfl (by decide) (by decide) tot121 tot704 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 826 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 768) (m := 58) rfl (by decide) (by decide) tot768 tot58 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 827 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 159) (m := 668) rfl (by decide) (by decide) tot159 tot668 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 831 with r5 | l5
          · rcases Nat.lt_or_ge n 830 with r6 | l6
            · rcases Nat.lt_or_ge n 829 with r7 | l7
              · obtain rfl : n = 828 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 21) (m := 807) rfl (by decide) (by decide) tot21 tot807 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 829 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 163) (m := 666) rfl (by decide) (by decide) tot163 tot666 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 830 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 29) (m := 801) rfl (by decide) (by decide) tot29 tot801 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 833 with r6 | l6
            · rcases Nat.lt_or_ge n 832 with r7 | l7
              · obtain rfl : n = 831 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 175) (m := 656) rfl (by decide) (by decide) tot175 tot656 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 832 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 73) (m := 759) rfl (by decide) (by decide) tot73 tot759 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 833 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 32) (m := 801) rfl (by decide) (by decide) tot32 tot801 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 840 with r4 | l4
        · rcases Nat.lt_or_ge n 837 with r5 | l5
          · rcases Nat.lt_or_ge n 836 with r6 | l6
            · rcases Nat.lt_or_ge n 835 with r7 | l7
              · obtain rfl : n = 834 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 298) (m := 536) rfl (by decide) (by decide) tot298 tot536 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 835 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 22) (m := 813) rfl (by decide) (by decide) tot22 tot813 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 836 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 5) (m := 831) rfl (by decide) (by decide) tot5 tot831 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 839 with r6 | l6
            · rcases Nat.lt_or_ge n 838 with r7 | l7
              · obtain rfl : n = 837 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 113) (m := 724) rfl (by decide) (by decide) tot113 tot724 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 838 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 103) (m := 735) rfl (by decide) (by decide) tot103 tot735 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 839 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 8) (m := 831) rfl (by decide) (by decide) tot8 tot831 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 843 with r5 | l5
          · rcases Nat.lt_or_ge n 842 with r6 | l6
            · rcases Nat.lt_or_ge n 841 with r7 | l7
              · obtain rfl : n = 840 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 292) (m := 548) rfl (by decide) (by decide) tot292 tot548 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 841 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 768) (m := 73) rfl (by decide) (by decide) tot768 tot73 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 842 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 35) (m := 807) rfl (by decide) (by decide) tot35 tot807 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 844 with r6 | l6
            · obtain rfl : n = 843 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 12) (m := 831) rfl (by decide) (by decide) tot12 tot831 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 844 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 332) (m := 512) rfl (by decide) (by decide) tot332 tot512 rfl pm293 pr_293 rfl pm1621 rfl pm84229

private lemma solve8 (n : ℕ) (l0 : 845 ≤ n) (r0 : n < 940) : 0 < a n := by
  rcases Nat.lt_or_ge n 893 with r1 | l1
  · rcases Nat.lt_or_ge n 869 with r2 | l2
    · rcases Nat.lt_or_ge n 857 with r3 | l3
      · rcases Nat.lt_or_ge n 851 with r4 | l4
        · rcases Nat.lt_or_ge n 848 with r5 | l5
          · rcases Nat.lt_or_ge n 847 with r6 | l6
            · rcases Nat.lt_or_ge n 846 with r7 | l7
              · obtain rfl : n = 845 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0
                exact wit_ok (k := 816) (m := 29) rfl (by decide) (by decide) tot816 tot29 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 846 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 254) (m := 592) rfl (by decide) (by decide) tot254 tot592 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 847 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 163) (m := 684) rfl (by decide) (by decide) tot163 tot684 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 850 with r6 | l6
            · rcases Nat.lt_or_ge n 849 with r7 | l7
              · obtain rfl : n = 848 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 837) rfl (by decide) (by decide) tot11 tot837 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 849 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 97) (m := 752) rfl (by decide) (by decide) tot97 tot752 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 850 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 834) (m := 16) rfl (by decide) (by decide) tot834 tot16 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 854 with r5 | l5
          · rcases Nat.lt_or_ge n 853 with r6 | l6
            · rcases Nat.lt_or_ge n 852 with r7 | l7
              · obtain rfl : n = 851 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 79) (m := 772) rfl (by decide) (by decide) tot79 tot772 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 852 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 248) (m := 604) rfl (by decide) (by decide) tot248 tot604 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 853 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 107) (m := 746) rfl (by decide) (by decide) tot107 tot746 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 856 with r6 | l6
            · rcases Nat.lt_or_ge n 855 with r7 | l7
              · obtain rfl : n = 854 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 89) (m := 765) rfl (by decide) (by decide) tot89 tot765 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 855 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 79) (m := 776) rfl (by decide) (by decide) tot79 tot776 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 856 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 13) (m := 843) rfl (by decide) (by decide) tot13 tot843 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 863 with r4 | l4
        · rcases Nat.lt_or_ge n 860 with r5 | l5
          · rcases Nat.lt_or_ge n 859 with r6 | l6
            · rcases Nat.lt_or_ge n 858 with r7 | l7
              · obtain rfl : n = 857 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 103) (m := 754) rfl (by decide) (by decide) tot103 tot754 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 858 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 81) (m := 777) rfl (by decide) (by decide) tot81 tot777 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 859 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 22) (m := 837) rfl (by decide) (by decide) tot22 tot837 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 862 with r6 | l6
            · rcases Nat.lt_or_ge n 861 with r7 | l7
              · obtain rfl : n = 860 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 849) rfl (by decide) (by decide) tot11 tot849 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 861 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 89) (m := 772) rfl (by decide) (by decide) tot89 tot772 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 862 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 254) (m := 608) rfl (by decide) (by decide) tot254 tot608 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 866 with r5 | l5
          · rcases Nat.lt_or_ge n 865 with r6 | l6
            · rcases Nat.lt_or_ge n 864 with r7 | l7
              · obtain rfl : n = 863 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 32) (m := 831) rfl (by decide) (by decide) tot32 tot831 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 864 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 268) (m := 596) rfl (by decide) (by decide) tot268 tot596 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 865 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 89) (m := 776) rfl (by decide) (by decide) tot89 tot776 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 868 with r6 | l6
            · rcases Nat.lt_or_ge n 867 with r7 | l7
              · obtain rfl : n = 866 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 232) (m := 634) rfl (by decide) (by decide) tot232 tot634 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 867 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 73) (m := 794) rfl (by decide) (by decide) tot73 tot794 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 868 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 73) (m := 795) rfl (by decide) (by decide) tot73 tot795 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 881 with r3 | l3
      · rcases Nat.lt_or_ge n 875 with r4 | l4
        · rcases Nat.lt_or_ge n 872 with r5 | l5
          · rcases Nat.lt_or_ge n 871 with r6 | l6
            · rcases Nat.lt_or_ge n 870 with r7 | l7
              · obtain rfl : n = 869 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 73) (m := 796) rfl (by decide) (by decide) tot73 tot796 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 870 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 218) (m := 652) rfl (by decide) (by decide) tot218 tot652 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 871 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 119) (m := 752) rfl (by decide) (by decide) tot119 tot752 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 874 with r6 | l6
            · rcases Nat.lt_or_ge n 873 with r7 | l7
              · obtain rfl : n = 872 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 768) (m := 104) rfl (by decide) (by decide) tot768 tot104 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 873 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 802) rfl (by decide) (by decide) tot71 tot802 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 874 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 296) (m := 578) rfl (by decide) (by decide) tot296 tot578 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 878 with r5 | l5
          · rcases Nat.lt_or_ge n 877 with r6 | l6
            · rcases Nat.lt_or_ge n 876 with r7 | l7
              · obtain rfl : n = 875 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 129) (m := 746) rfl (by decide) (by decide) tot129 tot746 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 876 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 332) (m := 544) rfl (by decide) (by decide) tot332 tot544 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 877 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 83) (m := 794) rfl (by decide) (by decide) tot83 tot794 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 880 with r6 | l6
            · rcases Nat.lt_or_ge n 879 with r7 | l7
              · obtain rfl : n = 878 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 5) (m := 873) rfl (by decide) (by decide) tot5 tot873 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 879 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 71) (m := 808) rfl (by decide) (by decide) tot71 tot808 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 880 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 864) (m := 16) rfl (by decide) (by decide) tot864 tot16 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 887 with r4 | l4
        · rcases Nat.lt_or_ge n 884 with r5 | l5
          · rcases Nat.lt_or_ge n 883 with r6 | l6
            · rcases Nat.lt_or_ge n 882 with r7 | l7
              · obtain rfl : n = 881 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 8) (m := 873) rfl (by decide) (by decide) tot8 tot873 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 882 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 15) (m := 867) rfl (by decide) (by decide) tot15 tot867 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 883 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 16) (m := 867) rfl (by decide) (by decide) tot16 tot867 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 886 with r6 | l6
            · rcases Nat.lt_or_ge n 885 with r7 | l7
              · obtain rfl : n = 884 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 400) (m := 484) rfl (by decide) (by decide) tot400 tot484 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 885 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 67) (m := 818) rfl (by decide) (by decide) tot67 tot818 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 886 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 338) (m := 548) rfl (by decide) (by decide) tot338 tot548 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 890 with r5 | l5
          · rcases Nat.lt_or_ge n 889 with r6 | l6
            · rcases Nat.lt_or_ge n 888 with r7 | l7
              · obtain rfl : n = 887 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 103) (m := 784) rfl (by decide) (by decide) tot103 tot784 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 888 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 400) (m := 488) rfl (by decide) (by decide) tot400 tot488 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 889 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 95) (m := 794) rfl (by decide) (by decide) tot95 tot794 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 892 with r6 | l6
            · rcases Nat.lt_or_ge n 891 with r7 | l7
              · obtain rfl : n = 890 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 576) (m := 314) rfl (by decide) (by decide) tot576 tot314 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 891 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 67) (m := 824) rfl (by decide) (by decide) tot67 tot824 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 892 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6
              exact wit_ok (k := 25) (m := 867) rfl (by decide) (by decide) tot25 tot867 rfl pm293 pr_293 rfl pm1621 rfl pm84229
  · rcases Nat.lt_or_ge n 917 with r2 | l2
    · rcases Nat.lt_or_ge n 905 with r3 | l3
      · rcases Nat.lt_or_ge n 899 with r4 | l4
        · rcases Nat.lt_or_ge n 896 with r5 | l5
          · rcases Nat.lt_or_ge n 895 with r6 | l6
            · rcases Nat.lt_or_ge n 894 with r7 | l7
              · obtain rfl : n = 893 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1
                exact wit_ok (k := 147) (m := 746) rfl (by decide) (by decide) tot147 tot746 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 894 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 206) (m := 688) rfl (by decide) (by decide) tot206 tot688 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 895 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 151) (m := 744) rfl (by decide) (by decide) tot151 tot744 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 898 with r6 | l6
            · rcases Nat.lt_or_ge n 897 with r7 | l7
              · obtain rfl : n = 896 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 71) (m := 825) rfl (by decide) (by decide) tot71 tot825 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 897 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 113) (m := 784) rfl (by decide) (by decide) tot113 tot784 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 898 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 242) (m := 656) rfl (by decide) (by decide) tot242 tot656 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 902 with r5 | l5
          · rcases Nat.lt_or_ge n 901 with r6 | l6
            · rcases Nat.lt_or_ge n 900 with r7 | l7
              · obtain rfl : n = 899 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 145) (m := 754) rfl (by decide) (by decide) tot145 tot754 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 900 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 81) (m := 819) rfl (by decide) (by decide) tot81 tot819 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 901 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 125) (m := 776) rfl (by decide) (by decide) tot125 tot776 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 904 with r6 | l6
            · rcases Nat.lt_or_ge n 903 with r7 | l7
              · obtain rfl : n = 902 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 11) (m := 891) rfl (by decide) (by decide) tot11 tot891 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 903 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 61) (m := 842) rfl (by decide) (by decide) tot61 tot842 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 904 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 648) (m := 256) rfl (by decide) (by decide) tot648 tot256 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 911 with r4 | l4
        · rcases Nat.lt_or_ge n 908 with r5 | l5
          · rcases Nat.lt_or_ge n 907 with r6 | l6
            · rcases Nat.lt_or_ge n 906 with r7 | l7
              · obtain rfl : n = 905 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 61) (m := 844) rfl (by decide) (by decide) tot61 tot844 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 906 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 9) (m := 897) rfl (by decide) (by decide) tot9 tot897 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 907 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 89) (m := 818) rfl (by decide) (by decide) tot89 tot818 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 910 with r6 | l6
            · rcases Nat.lt_or_ge n 909 with r7 | l7
              · obtain rfl : n = 908 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 448) (m := 460) rfl (by decide) (by decide) tot448 tot460 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 909 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 243) (m := 666) rfl (by decide) (by decide) tot243 tot666 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 910 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 218) (m := 692) rfl (by decide) (by decide) tot218 tot692 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 914 with r5 | l5
          · rcases Nat.lt_or_ge n 913 with r6 | l6
            · rcases Nat.lt_or_ge n 912 with r7 | l7
              · obtain rfl : n = 911 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 79) (m := 832) rfl (by decide) (by decide) tot79 tot832 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 912 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 214) (m := 698) rfl (by decide) (by decide) tot214 tot698 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 913 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 71) (m := 842) rfl (by decide) (by decide) tot71 tot842 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 916 with r6 | l6
            · rcases Nat.lt_or_ge n 915 with r7 | l7
              · obtain rfl : n = 914 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 23) (m := 891) rfl (by decide) (by decide) tot23 tot891 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 915 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 59) (m := 856) rfl (by decide) (by decide) tot59 tot856 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 916 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 338) (m := 578) rfl (by decide) (by decide) tot338 tot578 rfl pm293 pr_293 rfl pm1621 rfl pm84229
    · rcases Nat.lt_or_ge n 929 with r3 | l3
      · rcases Nat.lt_or_ge n 923 with r4 | l4
        · rcases Nat.lt_or_ge n 920 with r5 | l5
          · rcases Nat.lt_or_ge n 919 with r6 | l6
            · rcases Nat.lt_or_ge n 918 with r7 | l7
              · obtain rfl : n = 917 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2
                exact wit_ok (k := 129) (m := 788) rfl (by decide) (by decide) tot129 tot788 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 918 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 172) (m := 746) rfl (by decide) (by decide) tot172 tot746 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 919 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 77) (m := 842) rfl (by decide) (by decide) tot77 tot842 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 922 with r6 | l6
            · rcases Nat.lt_or_ge n 921 with r7 | l7
              · obtain rfl : n = 920 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 256) (m := 664) rfl (by decide) (by decide) tot256 tot664 rfl pm293 pr_293 rfl pm1621 rfl pm84229
              · obtain rfl : n = 921 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 121) (m := 800) rfl (by decide) (by decide) tot121 tot800 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 922 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 19) (m := 903) rfl (by decide) (by decide) tot19 tot903 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 926 with r5 | l5
          · rcases Nat.lt_or_ge n 925 with r6 | l6
            · rcases Nat.lt_or_ge n 924 with r7 | l7
              · obtain rfl : n = 923 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 97) (m := 826) rfl (by decide) (by decide) tot97 tot826 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 924 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 212) (m := 712) rfl (by decide) (by decide) tot212 tot712 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 925 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 83) (m := 842) rfl (by decide) (by decide) tot83 tot842 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 928 with r6 | l6
            · rcases Nat.lt_or_ge n 927 with r7 | l7
              · obtain rfl : n = 926 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 202) (m := 724) rfl (by decide) (by decide) tot202 tot724 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 927 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 83) (m := 844) rfl (by decide) (by decide) tot83 tot844 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 928 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 164) (m := 764) rfl (by decide) (by decide) tot164 tot764 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 935 with r4 | l4
        · rcases Nat.lt_or_ge n 932 with r5 | l5
          · rcases Nat.lt_or_ge n 931 with r6 | l6
            · rcases Nat.lt_or_ge n 930 with r7 | l7
              · obtain rfl : n = 929 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3
                exact wit_ok (k := 135) (m := 794) rfl (by decide) (by decide) tot135 tot794 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 930 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 27) (m := 903) rfl (by decide) (by decide) tot27 tot903 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 931 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 135) (m := 796) rfl (by decide) (by decide) tot135 tot796 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 934 with r6 | l6
            · rcases Nat.lt_or_ge n 933 with r7 | l7
              · obtain rfl : n = 932 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5
                exact wit_ok (k := 29) (m := 903) rfl (by decide) (by decide) tot29 tot903 rfl pm281 pr_281 rfl pm1543 rfl pm77419
              · obtain rfl : n = 933 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 101) (m := 832) rfl (by decide) (by decide) tot101 tot832 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 934 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 158) (m := 776) rfl (by decide) (by decide) tot158 tot776 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 938 with r5 | l5
          · rcases Nat.lt_or_ge n 937 with r6 | l6
            · rcases Nat.lt_or_ge n 936 with r7 | l7
              · obtain rfl : n = 935 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4
                exact wit_ok (k := 93) (m := 842) rfl (by decide) (by decide) tot93 tot842 rfl pm271 pr_271 rfl pm1471 rfl pm71971
              · obtain rfl : n = 936 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7
                exact wit_ok (k := 81) (m := 855) rfl (by decide) (by decide) tot81 tot855 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 937 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 93) (m := 844) rfl (by decide) (by decide) tot93 tot844 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 939 with r6 | l6
            · obtain rfl : n = 938 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 398) (m := 540) rfl (by decide) (by decide) tot398 tot540 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 939 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6
              exact wit_ok (k := 91) (m := 848) rfl (by decide) (by decide) tot91 tot848 rfl pm281 pr_281 rfl pm1543 rfl pm77419

private lemma solve9 (n : ℕ) (l0 : 940 ≤ n) (r0 : n < 1001) : 0 < a n := by
  rcases Nat.lt_or_ge n 971 with r1 | l1
  · rcases Nat.lt_or_ge n 956 with r2 | l2
    · rcases Nat.lt_or_ge n 948 with r3 | l3
      · rcases Nat.lt_or_ge n 944 with r4 | l4
        · rcases Nat.lt_or_ge n 942 with r5 | l5
          · rcases Nat.lt_or_ge n 941 with r6 | l6
            · obtain rfl : n = 940 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
              exact wit_ok (k := 146) (m := 794) rfl (by decide) (by decide) tot146 tot794 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 941 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 99) (m := 842) rfl (by decide) (by decide) tot99 tot842 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 943 with r6 | l6
            · obtain rfl : n = 942 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 146) (m := 796) rfl (by decide) (by decide) tot146 tot796 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 943 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 99) (m := 844) rfl (by decide) (by decide) tot99 tot844 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 946 with r5 | l5
          · rcases Nat.lt_or_ge n 945 with r6 | l6
            · obtain rfl : n = 944 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 142) (m := 802) rfl (by decide) (by decide) tot142 tot802 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 945 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 47) (m := 898) rfl (by decide) (by decide) tot47 tot898 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 947 with r6 | l6
            · obtain rfl : n = 946 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 31) (m := 915) rfl (by decide) (by decide) tot31 tot915 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 947 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 81) (m := 866) rfl (by decide) (by decide) tot81 tot866 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 952 with r4 | l4
        · rcases Nat.lt_or_ge n 950 with r5 | l5
          · rcases Nat.lt_or_ge n 949 with r6 | l6
            · obtain rfl : n = 948 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
              exact wit_ok (k := 152) (m := 796) rfl (by decide) (by decide) tot152 tot796 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 949 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 113) (m := 836) rfl (by decide) (by decide) tot113 tot836 rfl pm293 pr_293 rfl pm1621 rfl pm84229
          · rcases Nat.lt_or_ge n 951 with r6 | l6
            · obtain rfl : n = 950 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 142) (m := 808) rfl (by decide) (by decide) tot142 tot808 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 951 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 47) (m := 904) rfl (by decide) (by decide) tot47 tot904 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 954 with r5 | l5
          · rcases Nat.lt_or_ge n 953 with r6 | l6
            · obtain rfl : n = 952 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 134) (m := 818) rfl (by decide) (by decide) tot134 tot818 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 953 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 81) (m := 872) rfl (by decide) (by decide) tot81 tot872 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 955 with r6 | l6
            · obtain rfl : n = 954 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 178) (m := 776) rfl (by decide) (by decide) tot178 tot776 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 955 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6
              exact wit_ok (k := 101) (m := 854) rfl (by decide) (by decide) tot101 tot854 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 964 with r3 | l3
      · rcases Nat.lt_or_ge n 960 with r4 | l4
        · rcases Nat.lt_or_ge n 958 with r5 | l5
          · rcases Nat.lt_or_ge n 957 with r6 | l6
            · obtain rfl : n = 956 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
              exact wit_ok (k := 41) (m := 915) rfl (by decide) (by decide) tot41 tot915 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 957 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 43) (m := 914) rfl (by decide) (by decide) tot43 tot914 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 959 with r6 | l6
            · obtain rfl : n = 958 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 134) (m := 824) rfl (by decide) (by decide) tot134 tot824 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 959 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 43) (m := 916) rfl (by decide) (by decide) tot43 tot916 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 962 with r5 | l5
          · rcases Nat.lt_or_ge n 961 with r6 | l6
            · obtain rfl : n = 960 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 166) (m := 794) rfl (by decide) (by decide) tot166 tot794 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 961 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 900) (m := 61) rfl (by decide) (by decide) tot900 tot61 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 963 with r6 | l6
            · obtain rfl : n = 962 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 166) (m := 796) rfl (by decide) (by decide) tot166 tot796 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 963 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 41) (m := 922) rfl (by decide) (by decide) tot41 tot922 rfl pm271 pr_271 rfl pm1471 rfl pm71971
      · rcases Nat.lt_or_ge n 968 with r4 | l4
        · rcases Nat.lt_or_ge n 966 with r5 | l5
          · rcases Nat.lt_or_ge n 965 with r6 | l6
            · obtain rfl : n = 964 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
              exact wit_ok (k := 122) (m := 842) rfl (by decide) (by decide) tot122 tot842 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 965 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 49) (m := 916) rfl (by decide) (by decide) tot49 tot916 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 967 with r6 | l6
            · obtain rfl : n = 966 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 122) (m := 844) rfl (by decide) (by decide) tot122 tot844 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 967 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 53) (m := 914) rfl (by decide) (by decide) tot53 tot914 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 970 with r5 | l5
          · rcases Nat.lt_or_ge n 969 with r6 | l6
            · obtain rfl : n = 968 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 124) (m := 844) rfl (by decide) (by decide) tot124 tot844 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 969 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 53) (m := 916) rfl (by decide) (by decide) tot53 tot916 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · obtain rfl : n = 970 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l5
            exact wit_ok (k := 13) (m := 957) rfl (by decide) (by decide) tot13 tot957 rfl pm293 pr_293 rfl pm1621 rfl pm84229
  · rcases Nat.lt_or_ge n 986 with r2 | l2
    · rcases Nat.lt_or_ge n 979 with r3 | l3
      · rcases Nat.lt_or_ge n 975 with r4 | l4
        · rcases Nat.lt_or_ge n 973 with r5 | l5
          · rcases Nat.lt_or_ge n 972 with r6 | l6
            · obtain rfl : n = 971 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
              exact wit_ok (k := 121) (m := 850) rfl (by decide) (by decide) tot121 tot850 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 972 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 648) (m := 324) rfl (by decide) (by decide) tot648 tot324 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 974 with r6 | l6
            · obtain rfl : n = 973 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 71) (m := 902) rfl (by decide) (by decide) tot71 tot902 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 974 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 118) (m := 856) rfl (by decide) (by decide) tot118 tot856 rfl pm271 pr_271 rfl pm1471 rfl pm71971
        · rcases Nat.lt_or_ge n 977 with r5 | l5
          · rcases Nat.lt_or_ge n 976 with r6 | l6
            · obtain rfl : n = 975 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 47) (m := 928) rfl (by decide) (by decide) tot47 tot928 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 976 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 324) (m := 652) rfl (by decide) (by decide) tot324 tot652 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 978 with r6 | l6
            · obtain rfl : n = 977 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 55) (m := 922) rfl (by decide) (by decide) tot55 tot922 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 978 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 176) (m := 802) rfl (by decide) (by decide) tot176 tot802 rfl pm281 pr_281 rfl pm1543 rfl pm77419
      · rcases Nat.lt_or_ge n 983 with r4 | l4
        · rcases Nat.lt_or_ge n 981 with r5 | l5
          · rcases Nat.lt_or_ge n 980 with r6 | l6
            · obtain rfl : n = 979 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
              exact wit_ok (k := 125) (m := 854) rfl (by decide) (by decide) tot125 tot854 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 980 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 432) (m := 548) rfl (by decide) (by decide) tot432 tot548 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 982 with r6 | l6
            · obtain rfl : n = 981 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 113) (m := 868) rfl (by decide) (by decide) tot113 tot868 rfl pm293 pr_293 rfl pm1621 rfl pm84229
            · obtain rfl : n = 982 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 194) (m := 788) rfl (by decide) (by decide) tot194 tot788 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 985 with r5 | l5
          · rcases Nat.lt_or_ge n 984 with r6 | l6
            · obtain rfl : n = 983 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 131) (m := 852) rfl (by decide) (by decide) tot131 tot852 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 984 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 142) (m := 842) rfl (by decide) (by decide) tot142 tot842 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · obtain rfl : n = 985 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l5
            exact wit_ok (k := 89) (m := 896) rfl (by decide) (by decide) tot89 tot896 rfl pm281 pr_281 rfl pm1543 rfl pm77419
    · rcases Nat.lt_or_ge n 994 with r3 | l3
      · rcases Nat.lt_or_ge n 990 with r4 | l4
        · rcases Nat.lt_or_ge n 988 with r5 | l5
          · rcases Nat.lt_or_ge n 987 with r6 | l6
            · obtain rfl : n = 986 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
              exact wit_ok (k := 288) (m := 698) rfl (by decide) (by decide) tot288 tot698 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 987 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 720) (m := 267) rfl (by decide) (by decide) tot720 tot267 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · rcases Nat.lt_or_ge n 989 with r6 | l6
            · obtain rfl : n = 988 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 672) (m := 316) rfl (by decide) (by decide) tot672 tot316 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 989 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 81) (m := 908) rfl (by decide) (by decide) tot81 tot908 rfl pm281 pr_281 rfl pm1543 rfl pm77419
        · rcases Nat.lt_or_ge n 992 with r5 | l5
          · rcases Nat.lt_or_ge n 991 with r6 | l6
            · obtain rfl : n = 990 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 158) (m := 832) rfl (by decide) (by decide) tot158 tot832 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 991 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 127) (m := 864) rfl (by decide) (by decide) tot127 tot864 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 993 with r6 | l6
            · obtain rfl : n = 992 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 94) (m := 898) rfl (by decide) (by decide) tot94 tot898 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 993 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6
              exact wit_ok (k := 61) (m := 932) rfl (by decide) (by decide) tot61 tot932 rfl pm293 pr_293 rfl pm1621 rfl pm84229
      · rcases Nat.lt_or_ge n 998 with r4 | l4
        · rcases Nat.lt_or_ge n 996 with r5 | l5
          · rcases Nat.lt_or_ge n 995 with r6 | l6
            · obtain rfl : n = 994 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
              exact wit_ok (k := 128) (m := 866) rfl (by decide) (by decide) tot128 tot866 rfl pm281 pr_281 rfl pm1543 rfl pm77419
            · obtain rfl : n = 995 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 31) (m := 964) rfl (by decide) (by decide) tot31 tot964 rfl pm271 pr_271 rfl pm1471 rfl pm71971
          · rcases Nat.lt_or_ge n 997 with r6 | l6
            · obtain rfl : n = 996 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
              exact wit_ok (k := 104) (m := 892) rfl (by decide) (by decide) tot104 tot892 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 997 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6
              exact wit_ok (k := 101) (m := 896) rfl (by decide) (by decide) tot101 tot896 rfl pm293 pr_293 rfl pm1621 rfl pm84229
        · rcases Nat.lt_or_ge n 1000 with r5 | l5
          · rcases Nat.lt_or_ge n 999 with r6 | l6
            · obtain rfl : n = 998 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
              exact wit_ok (k := 94) (m := 904) rfl (by decide) (by decide) tot94 tot904 rfl pm271 pr_271 rfl pm1471 rfl pm71971
            · obtain rfl : n = 999 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
              exact wit_ok (k := 43) (m := 956) rfl (by decide) (by decide) tot43 tot956 rfl pm281 pr_281 rfl pm1543 rfl pm77419
          · obtain rfl : n = 1000 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l5
            exact wit_ok (k := 128) (m := 872) rfl (by decide) (by decide) tot128 tot872 rfl pm281 pr_281 rfl pm1543 rfl pm77419

theorem OMA.solution : OMA.R_oeis_a235682_R1.H1 := by
  intro n hn1 hn2
  have l0 : 85 ≤ n := hn1
  have r0 : n < 1001 := Nat.lt_succ_of_le hn2
  rcases Nat.lt_or_ge n 560 with r1 | l1
  · rcases Nat.lt_or_ge n 370 with r2 | l2
    · rcases Nat.lt_or_ge n 275 with r3 | l3
      · rcases Nat.lt_or_ge n 180 with r4 | l4
        · exact solve0 n l0 r4
        · exact solve1 n l4 r3
      · exact solve2 n l3 r2
    · rcases Nat.lt_or_ge n 465 with r3 | l3
      · exact solve3 n l2 r3
      · exact solve4 n l3 r1
  · rcases Nat.lt_or_ge n 845 with r2 | l2
    · rcases Nat.lt_or_ge n 750 with r3 | l3
      · rcases Nat.lt_or_ge n 655 with r4 | l4
        · exact solve5 n l1 r4
        · exact solve6 n l4 r3
      · exact solve7 n l3 r2
    · rcases Nat.lt_or_ge n 940 with r3 | l3
      · exact solve8 n l2 r3
      · exact solve9 n l3 r0
