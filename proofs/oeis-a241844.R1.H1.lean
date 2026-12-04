import OMAReductions.R_oeis_a241844_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
A witness k for each n yields a member of the finite set defining a n.
Small primes use norm_num. The larger primes use Pratt certificates via
Mathlib's Lucas primality theorem. Each certificate has the factorization of
p - 1 and a base whose proper powers are checked by modular exponentiation.
-/

namespace OMA.OeisA241844Finite

open OMA.S_oeis_a241844

private theorem ofWitness (n k l p : ℕ) (hk : 0 < k) (hkn : k < n)
    (hl : L k = l) (hp : p.Prime) (he : l + (n - k) = p) : 0 < a n := by
  let s : Set ℕ := {k : ℕ | 0 < k ∧ k < n ∧ (L k + (n - k)).Prime}
  have hs : s.Finite := (Set.finite_lt_nat n).subset (fun _ hx => hx.2.1)
  change 0 < s.ncard
  refine (Set.ncard_pos hs).mpr ⟨k, hk, hkn, ?_⟩
  rw [hl, he]
  exact hp

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | f :: fs => f.1 ^ f.2 * factorProduct fs

private def certifiedFactors (p : ℕ) (b : ZMod p) : List (ℕ × ℕ) → Prop
  | [] => True
  | f :: fs => (f.1.Prime ∧ b ^ ((p - 1) / f.1) ≠ 1) ∧ certifiedFactors p b fs

private theorem prattProperPowers (p : ℕ) (b : ZMod p) (fs : List (ℕ × ℕ))
    (hf : certifiedFactors p b fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ factorProduct fs) : b ^ ((p - 1) / q) ≠ 1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change (f.1.Prime ∧ b ^ ((p - 1) / f.1) ≠ 1) ∧ certifiedFactors p b fs at hf
    change q ∣ f.1 ^ f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqf : q = f.1 :=
        (Nat.prime_dvd_prime_iff_eq hq hf.1.1).mp (hq.dvd_of_dvd_pow h)
      rw [hqf]
      exact hf.1.2
    · exact ih hf.2 h

private theorem primeFromFactors {p : ℕ} (b : ZMod p) (fs : List (ℕ × ℕ))
    (hprod : factorProduct fs = p - 1) (hbase : b ^ (p - 1) = 1)
    (hfs : certifiedFactors p b fs) : p.Prime := by
  apply lucas_primality p b hbase
  intro q hq hd
  apply prattProperPowers p b fs hfs q hq
  rwa [hprod]

private theorem properPower {p : ℕ} {b : ZMod p} {e : ℕ} (d : ℕ) (he : e = d)
    (r : ZMod p) (hr : b ^ d = r) (hne : r ≠ 1) : b ^ e ≠ 1 := by
  rw [he, hr]
  exact hne

private theorem nextLucas (n : ℕ) {l r : ℕ} (hl : L n = l) (hr : L (n + 1) = r) :
    L (n + 2) = l + r := by
  change L n + L (n + 1) = l + r
  rw [hl, hr]

private structure Witness where
  k : ℕ
  lucas : ℕ
  prime : ℕ

private def validRows (n : ℕ) : List Witness → Bool
  | [] => true
  | row :: rows =>
    decide (0 < row.k ∧ row.k < n ∧ row.lucas + (n - row.k) = row.prime) &&
      validRows (n + 1) rows

private def certifiedRows : List Witness → Prop
  | [] => True
  | row :: rows => (L row.k = row.lucas ∧ row.prime.Prime) ∧ certifiedRows rows

private theorem ofRows (rows : List Witness) (hc : certifiedRows rows)
    (lo : ℕ) (hv : validRows lo rows = true) (n : ℕ)
    (hlo : lo ≤ n) (hhi : n < lo + rows.length) : 0 < a n := by
  induction rows generalizing lo with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons row rows ih =>
    change (L row.k = row.lucas ∧ row.prime.Prime) ∧ certifiedRows rows at hc
    change (decide (0 < row.k ∧ row.k < lo ∧ row.lucas + (lo - row.k) = row.prime) &&
      validRows (lo + 1) rows) = true at hv
    obtain ⟨hrow, hrest⟩ := Bool.and_eq_true_iff.mp hv
    have hr := of_decide_eq_true hrow
    by_cases h : n = lo
    · subst n
      exact ofWitness lo row.k row.lucas row.prime hr.1 hr.2.1 hc.1.1 hc.1.2 hr.2.2
    · apply ih hc.2 (lo + 1) hrest
      · omega
      · simp only [List.length_cons] at hhi
        omega

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_977 : Nat.Prime 977 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1051 : Nat.Prime 1051 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1063 : Nat.Prime 1063 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1091 : Nat.Prime 1091 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1103 : Nat.Prime 1103 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
private theorem prime_1123 : Nat.Prime 1123 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1151 : Nat.Prime 1151 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1163 : Nat.Prime 1163 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1181 : Nat.Prime 1181 := by norm_num
private theorem prime_1187 : Nat.Prime 1187 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1217 : Nat.Prime 1217 := by norm_num
private theorem prime_1223 : Nat.Prime 1223 := by norm_num
private theorem prime_1229 : Nat.Prime 1229 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1259 : Nat.Prime 1259 := by norm_num
private theorem prime_1277 : Nat.Prime 1277 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
private theorem prime_1291 : Nat.Prime 1291 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_1301 : Nat.Prime 1301 := by norm_num
private theorem prime_1303 : Nat.Prime 1303 := by norm_num
private theorem prime_1307 : Nat.Prime 1307 := by norm_num
private theorem prime_1319 : Nat.Prime 1319 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1373 : Nat.Prime 1373 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1399 : Nat.Prime 1399 := by norm_num
private theorem prime_1409 : Nat.Prime 1409 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1427 : Nat.Prime 1427 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1433 : Nat.Prime 1433 := by norm_num
private theorem prime_1439 : Nat.Prime 1439 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1453 : Nat.Prime 1453 := by norm_num
private theorem prime_1459 : Nat.Prime 1459 := by norm_num
private theorem prime_1471 : Nat.Prime 1471 := by norm_num
private theorem prime_1481 : Nat.Prime 1481 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1487 : Nat.Prime 1487 := by norm_num
private theorem prime_1489 : Nat.Prime 1489 := by norm_num
private theorem prime_1493 : Nat.Prime 1493 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1511 : Nat.Prime 1511 := by norm_num
private theorem prime_1523 : Nat.Prime 1523 := by norm_num
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
private theorem prime_1553 : Nat.Prime 1553 := by norm_num
private theorem prime_1559 : Nat.Prime 1559 := by norm_num
private theorem prime_1567 : Nat.Prime 1567 := by norm_num
private theorem prime_1571 : Nat.Prime 1571 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1583 : Nat.Prime 1583 := by norm_num
private theorem prime_1597 : Nat.Prime 1597 := by norm_num
private theorem prime_1601 : Nat.Prime 1601 := by norm_num
private theorem prime_1607 : Nat.Prime 1607 := by norm_num
private theorem prime_1609 : Nat.Prime 1609 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1619 : Nat.Prime 1619 := by norm_num
private theorem prime_1621 : Nat.Prime 1621 := by norm_num
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
private theorem prime_1637 : Nat.Prime 1637 := by norm_num
private theorem prime_1657 : Nat.Prime 1657 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1667 : Nat.Prime 1667 := by norm_num
private theorem prime_1669 : Nat.Prime 1669 := by norm_num
private theorem prime_1693 : Nat.Prime 1693 := by norm_num
private theorem prime_1697 : Nat.Prime 1697 := by norm_num
private theorem prime_1699 : Nat.Prime 1699 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_1721 : Nat.Prime 1721 := by norm_num
private theorem prime_1723 : Nat.Prime 1723 := by norm_num
private theorem prime_1733 : Nat.Prime 1733 := by norm_num
private theorem prime_1741 : Nat.Prime 1741 := by norm_num
private theorem prime_1747 : Nat.Prime 1747 := by norm_num
private theorem prime_1753 : Nat.Prime 1753 := by norm_num
private theorem prime_1759 : Nat.Prime 1759 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1783 : Nat.Prime 1783 := by norm_num
private theorem prime_1787 : Nat.Prime 1787 := by norm_num
private theorem prime_1789 : Nat.Prime 1789 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_1811 : Nat.Prime 1811 := by norm_num
private theorem prime_1823 : Nat.Prime 1823 := by norm_num
private theorem prime_1831 : Nat.Prime 1831 := by norm_num
private theorem prime_1847 : Nat.Prime 1847 := by norm_num
private theorem prime_1861 : Nat.Prime 1861 := by norm_num
private theorem prime_1867 : Nat.Prime 1867 := by norm_num
private theorem prime_1871 : Nat.Prime 1871 := by norm_num
private theorem prime_1873 : Nat.Prime 1873 := by norm_num
private theorem prime_1877 : Nat.Prime 1877 := by norm_num
private theorem prime_1879 : Nat.Prime 1879 := by norm_num
private theorem prime_1889 : Nat.Prime 1889 := by norm_num
private theorem prime_1901 : Nat.Prime 1901 := by norm_num
private theorem prime_1907 : Nat.Prime 1907 := by norm_num
private theorem prime_1913 : Nat.Prime 1913 := by norm_num
private theorem prime_1931 : Nat.Prime 1931 := by norm_num
private theorem prime_1933 : Nat.Prime 1933 := by norm_num
private theorem prime_1949 : Nat.Prime 1949 := by norm_num
private theorem prime_1951 : Nat.Prime 1951 := by norm_num
private theorem prime_1973 : Nat.Prime 1973 := by norm_num
private theorem prime_1979 : Nat.Prime 1979 := by norm_num
private theorem prime_1987 : Nat.Prime 1987 := by norm_num
private theorem prime_1993 : Nat.Prime 1993 := by norm_num
private theorem prime_1997 : Nat.Prime 1997 := by norm_num
private theorem prime_1999 : Nat.Prime 1999 := by norm_num
private theorem prime_2003 : Nat.Prime 2003 := by norm_num
private theorem prime_2011 : Nat.Prime 2011 := by norm_num
private theorem prime_2017 : Nat.Prime 2017 := by norm_num
private theorem prime_2027 : Nat.Prime 2027 := by norm_num
private theorem prime_2029 : Nat.Prime 2029 := by norm_num
private theorem prime_2039 : Nat.Prime 2039 := by norm_num
private theorem prime_2053 : Nat.Prime 2053 := by norm_num
private theorem prime_2063 : Nat.Prime 2063 := by norm_num
private theorem prime_2069 : Nat.Prime 2069 := by norm_num
private theorem prime_2081 : Nat.Prime 2081 := by norm_num
private theorem prime_2083 : Nat.Prime 2083 := by norm_num
private theorem prime_2087 : Nat.Prime 2087 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2099 : Nat.Prime 2099 := by norm_num
private theorem prime_2111 : Nat.Prime 2111 := by norm_num
private theorem prime_2113 : Nat.Prime 2113 := by norm_num
private theorem prime_2129 : Nat.Prime 2129 := by norm_num
private theorem prime_2131 : Nat.Prime 2131 := by norm_num
private theorem prime_2137 : Nat.Prime 2137 := by norm_num
private theorem prime_2141 : Nat.Prime 2141 := by norm_num
private theorem prime_2143 : Nat.Prime 2143 := by norm_num
private theorem prime_2153 : Nat.Prime 2153 := by norm_num
private theorem prime_2161 : Nat.Prime 2161 := by norm_num
private theorem prime_2179 : Nat.Prime 2179 := by norm_num
private theorem prime_2203 : Nat.Prime 2203 := by norm_num
private theorem prime_2207 : Nat.Prime 2207 := by norm_num
private theorem prime_2213 : Nat.Prime 2213 := by norm_num
private theorem prime_2221 : Nat.Prime 2221 := by norm_num
private theorem prime_2237 : Nat.Prime 2237 := by norm_num
private theorem prime_2239 : Nat.Prime 2239 := by norm_num
private theorem prime_2243 : Nat.Prime 2243 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2267 : Nat.Prime 2267 := by norm_num
private theorem prime_2269 : Nat.Prime 2269 := by norm_num
private theorem prime_2273 : Nat.Prime 2273 := by norm_num
private theorem prime_2281 : Nat.Prime 2281 := by norm_num
private theorem prime_2287 : Nat.Prime 2287 := by norm_num
private theorem prime_2293 : Nat.Prime 2293 := by norm_num
private theorem prime_2297 : Nat.Prime 2297 := by norm_num
private theorem prime_2309 : Nat.Prime 2309 := by norm_num
private theorem prime_2311 : Nat.Prime 2311 := by norm_num
private theorem prime_2333 : Nat.Prime 2333 := by norm_num
private theorem prime_2339 : Nat.Prime 2339 := by norm_num
private theorem prime_2341 : Nat.Prime 2341 := by norm_num
private theorem prime_2347 : Nat.Prime 2347 := by norm_num
private theorem prime_2351 : Nat.Prime 2351 := by norm_num
private theorem prime_2357 : Nat.Prime 2357 := by norm_num
private theorem prime_2371 : Nat.Prime 2371 := by norm_num
private theorem prime_2377 : Nat.Prime 2377 := by norm_num
private theorem prime_2381 : Nat.Prime 2381 := by norm_num
private theorem prime_2383 : Nat.Prime 2383 := by norm_num
private theorem prime_2389 : Nat.Prime 2389 := by norm_num
private theorem prime_2393 : Nat.Prime 2393 := by norm_num
private theorem prime_2399 : Nat.Prime 2399 := by norm_num
private theorem prime_2411 : Nat.Prime 2411 := by norm_num
private theorem prime_2417 : Nat.Prime 2417 := by norm_num
private theorem prime_2423 : Nat.Prime 2423 := by norm_num
private theorem prime_2437 : Nat.Prime 2437 := by norm_num
private theorem prime_2441 : Nat.Prime 2441 := by norm_num
private theorem prime_2447 : Nat.Prime 2447 := by norm_num
private theorem prime_2459 : Nat.Prime 2459 := by norm_num
private theorem prime_2467 : Nat.Prime 2467 := by norm_num
private theorem prime_2473 : Nat.Prime 2473 := by norm_num
private theorem prime_2477 : Nat.Prime 2477 := by norm_num
private theorem prime_2503 : Nat.Prime 2503 := by norm_num
private theorem prime_2521 : Nat.Prime 2521 := by norm_num
private theorem prime_2531 : Nat.Prime 2531 := by norm_num
private theorem prime_2539 : Nat.Prime 2539 := by norm_num
private theorem prime_2543 : Nat.Prime 2543 := by norm_num
private theorem prime_2549 : Nat.Prime 2549 := by norm_num
private theorem prime_2551 : Nat.Prime 2551 := by norm_num
private theorem prime_2557 : Nat.Prime 2557 := by norm_num
private theorem prime_2579 : Nat.Prime 2579 := by norm_num
private theorem prime_2591 : Nat.Prime 2591 := by norm_num
private theorem prime_2593 : Nat.Prime 2593 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_2617 : Nat.Prime 2617 := by norm_num
private theorem prime_2621 : Nat.Prime 2621 := by norm_num
private theorem prime_2633 : Nat.Prime 2633 := by norm_num
private theorem prime_2647 : Nat.Prime 2647 := by norm_num
private theorem prime_2657 : Nat.Prime 2657 := by norm_num
private theorem prime_2659 : Nat.Prime 2659 := by norm_num
private theorem prime_2663 : Nat.Prime 2663 := by norm_num
private theorem prime_2671 : Nat.Prime 2671 := by norm_num
private theorem prime_2677 : Nat.Prime 2677 := by norm_num
private theorem prime_2683 : Nat.Prime 2683 := by norm_num
private theorem prime_2687 : Nat.Prime 2687 := by norm_num
private theorem prime_2689 : Nat.Prime 2689 := by norm_num
private theorem prime_2693 : Nat.Prime 2693 := by norm_num
private theorem prime_2699 : Nat.Prime 2699 := by norm_num
private theorem prime_2707 : Nat.Prime 2707 := by norm_num
private theorem prime_2711 : Nat.Prime 2711 := by norm_num
private theorem prime_2713 : Nat.Prime 2713 := by norm_num
private theorem prime_2719 : Nat.Prime 2719 := by norm_num
private theorem prime_2729 : Nat.Prime 2729 := by norm_num
private theorem prime_2731 : Nat.Prime 2731 := by norm_num
private theorem prime_2741 : Nat.Prime 2741 := by norm_num
private theorem prime_2749 : Nat.Prime 2749 := by norm_num
private theorem prime_2753 : Nat.Prime 2753 := by norm_num
private theorem prime_2767 : Nat.Prime 2767 := by norm_num
private theorem prime_2777 : Nat.Prime 2777 := by norm_num
private theorem prime_2789 : Nat.Prime 2789 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2797 : Nat.Prime 2797 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2803 : Nat.Prime 2803 := by norm_num
private theorem prime_2819 : Nat.Prime 2819 := by norm_num
private theorem prime_2833 : Nat.Prime 2833 := by norm_num
private theorem prime_2837 : Nat.Prime 2837 := by norm_num
private theorem prime_2843 : Nat.Prime 2843 := by norm_num
private theorem prime_2851 : Nat.Prime 2851 := by norm_num
private theorem prime_2857 : Nat.Prime 2857 := by norm_num
private theorem prime_2861 : Nat.Prime 2861 := by norm_num
private theorem prime_2879 : Nat.Prime 2879 := by norm_num
private theorem prime_2887 : Nat.Prime 2887 := by norm_num
private theorem prime_2897 : Nat.Prime 2897 := by norm_num
private theorem prime_2903 : Nat.Prime 2903 := by norm_num
private theorem prime_2909 : Nat.Prime 2909 := by norm_num
private theorem prime_2917 : Nat.Prime 2917 := by norm_num
private theorem prime_2927 : Nat.Prime 2927 := by norm_num
private theorem prime_2939 : Nat.Prime 2939 := by norm_num
private theorem prime_2953 : Nat.Prime 2953 := by norm_num
private theorem prime_2957 : Nat.Prime 2957 := by norm_num
private theorem prime_2963 : Nat.Prime 2963 := by norm_num
private theorem prime_2969 : Nat.Prime 2969 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_2999 : Nat.Prime 2999 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_3011 : Nat.Prime 3011 := by norm_num
private theorem prime_3019 : Nat.Prime 3019 := by norm_num
private theorem prime_3023 : Nat.Prime 3023 := by norm_num
private theorem prime_3037 : Nat.Prime 3037 := by norm_num
private theorem prime_3041 : Nat.Prime 3041 := by norm_num
private theorem prime_3049 : Nat.Prime 3049 := by norm_num
private theorem prime_3061 : Nat.Prime 3061 := by norm_num
private theorem prime_3067 : Nat.Prime 3067 := by norm_num
private theorem prime_3083 : Nat.Prime 3083 := by norm_num
private theorem prime_3089 : Nat.Prime 3089 := by norm_num
private theorem prime_3109 : Nat.Prime 3109 := by norm_num
private theorem prime_3119 : Nat.Prime 3119 := by norm_num
private theorem prime_3163 : Nat.Prime 3163 := by norm_num
private theorem prime_3169 : Nat.Prime 3169 := by norm_num
private theorem prime_3181 : Nat.Prime 3181 := by norm_num
private theorem prime_3187 : Nat.Prime 3187 := by norm_num
private theorem prime_3191 : Nat.Prime 3191 := by norm_num
private theorem prime_3203 : Nat.Prime 3203 := by norm_num
private theorem prime_3209 : Nat.Prime 3209 := by norm_num
private theorem prime_3217 : Nat.Prime 3217 := by norm_num
private theorem prime_3229 : Nat.Prime 3229 := by norm_num
private theorem prime_3253 : Nat.Prime 3253 := by norm_num
private theorem prime_3257 : Nat.Prime 3257 := by norm_num
private theorem prime_3271 : Nat.Prime 3271 := by norm_num
private theorem prime_3301 : Nat.Prime 3301 := by norm_num
private theorem prime_3313 : Nat.Prime 3313 := by norm_num
private theorem prime_3323 : Nat.Prime 3323 := by norm_num
private theorem prime_3329 : Nat.Prime 3329 := by norm_num
private theorem prime_3331 : Nat.Prime 3331 := by norm_num
private theorem prime_3343 : Nat.Prime 3343 := by norm_num
private theorem prime_3361 : Nat.Prime 3361 := by norm_num
private theorem prime_3371 : Nat.Prime 3371 := by norm_num
private theorem prime_3389 : Nat.Prime 3389 := by norm_num
private theorem prime_3391 : Nat.Prime 3391 := by norm_num
private theorem prime_3413 : Nat.Prime 3413 := by norm_num
private theorem prime_3433 : Nat.Prime 3433 := by norm_num
private theorem prime_3457 : Nat.Prime 3457 := by norm_num
private theorem prime_3463 : Nat.Prime 3463 := by norm_num
private theorem prime_3467 : Nat.Prime 3467 := by norm_num
private theorem prime_3469 : Nat.Prime 3469 := by norm_num
private theorem prime_3491 : Nat.Prime 3491 := by norm_num
private theorem prime_3511 : Nat.Prime 3511 := by norm_num
private theorem prime_3527 : Nat.Prime 3527 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num
private theorem prime_3539 : Nat.Prime 3539 := by norm_num
private theorem prime_3541 : Nat.Prime 3541 := by norm_num
private theorem prime_3571 : Nat.Prime 3571 := by norm_num
private theorem prime_3583 : Nat.Prime 3583 := by norm_num
private theorem prime_3593 : Nat.Prime 3593 := by norm_num
private theorem prime_3607 : Nat.Prime 3607 := by norm_num
private theorem prime_3631 : Nat.Prime 3631 := by norm_num
private theorem prime_3637 : Nat.Prime 3637 := by norm_num
private theorem prime_3691 : Nat.Prime 3691 := by norm_num
private theorem prime_3697 : Nat.Prime 3697 := by norm_num
private theorem prime_3709 : Nat.Prime 3709 := by norm_num
private theorem prime_3727 : Nat.Prime 3727 := by norm_num
private theorem prime_3761 : Nat.Prime 3761 := by norm_num
private theorem prime_3769 : Nat.Prime 3769 := by norm_num
private theorem prime_3793 : Nat.Prime 3793 := by norm_num
private theorem prime_3797 : Nat.Prime 3797 := by norm_num
private theorem prime_3821 : Nat.Prime 3821 := by norm_num
private theorem prime_3833 : Nat.Prime 3833 := by norm_num
private theorem prime_3847 : Nat.Prime 3847 := by norm_num
private theorem prime_3863 : Nat.Prime 3863 := by norm_num
private theorem prime_3877 : Nat.Prime 3877 := by norm_num
private theorem prime_3917 : Nat.Prime 3917 := by norm_num
private theorem prime_3919 : Nat.Prime 3919 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_3989 : Nat.Prime 3989 := by norm_num
private theorem prime_4007 : Nat.Prime 4007 := by norm_num
private theorem prime_4091 : Nat.Prime 4091 := by norm_num
private theorem prime_4133 : Nat.Prime 4133 := by norm_num
private theorem prime_4157 : Nat.Prime 4157 := by norm_num
private theorem prime_4159 : Nat.Prime 4159 := by norm_num
private theorem prime_4177 : Nat.Prime 4177 := by norm_num
private theorem prime_4201 : Nat.Prime 4201 := by norm_num
private theorem prime_4231 : Nat.Prime 4231 := by norm_num
private theorem prime_4241 : Nat.Prime 4241 := by norm_num
private theorem prime_4243 : Nat.Prime 4243 := by norm_num
private theorem prime_4261 : Nat.Prime 4261 := by norm_num
private theorem prime_4271 : Nat.Prime 4271 := by norm_num
private theorem prime_4273 : Nat.Prime 4273 := by norm_num
private theorem prime_4297 : Nat.Prime 4297 := by norm_num
private theorem prime_4327 : Nat.Prime 4327 := by norm_num
private theorem prime_4337 : Nat.Prime 4337 := by norm_num
private theorem prime_4339 : Nat.Prime 4339 := by norm_num
private theorem prime_4357 : Nat.Prime 4357 := by norm_num
private theorem prime_4421 : Nat.Prime 4421 := by norm_num
private theorem prime_4447 : Nat.Prime 4447 := by norm_num
private theorem prime_4549 : Nat.Prime 4549 := by norm_num
private theorem prime_4591 : Nat.Prime 4591 := by norm_num
private theorem prime_4621 : Nat.Prime 4621 := by norm_num
private theorem prime_4637 : Nat.Prime 4637 := by norm_num
private theorem prime_4643 : Nat.Prime 4643 := by norm_num
private theorem prime_4651 : Nat.Prime 4651 := by norm_num
private theorem prime_4679 : Nat.Prime 4679 := by norm_num
private theorem prime_4721 : Nat.Prime 4721 := by norm_num
private theorem prime_4729 : Nat.Prime 4729 := by norm_num
private theorem prime_4751 : Nat.Prime 4751 := by norm_num
private theorem prime_4793 : Nat.Prime 4793 := by norm_num
private theorem prime_4951 : Nat.Prime 4951 := by norm_num
private theorem prime_4973 : Nat.Prime 4973 := by norm_num
private theorem prime_5009 : Nat.Prime 5009 := by norm_num
private theorem prime_5011 : Nat.Prime 5011 := by norm_num
private theorem prime_5051 : Nat.Prime 5051 := by norm_num
private theorem prime_5119 : Nat.Prime 5119 := by norm_num
private theorem prime_5147 : Nat.Prime 5147 := by norm_num
private theorem prime_5171 : Nat.Prime 5171 := by norm_num
private theorem prime_5303 : Nat.Prime 5303 := by norm_num
private theorem prime_5323 : Nat.Prime 5323 := by norm_num
private theorem prime_5333 : Nat.Prime 5333 := by norm_num
private theorem prime_5347 : Nat.Prime 5347 := by norm_num
private theorem prime_5351 : Nat.Prime 5351 := by norm_num
private theorem prime_5407 : Nat.Prime 5407 := by norm_num
private theorem prime_5441 : Nat.Prime 5441 := by norm_num
private theorem prime_5471 : Nat.Prime 5471 := by norm_num
private theorem prime_5501 : Nat.Prime 5501 := by norm_num
private theorem prime_5563 : Nat.Prime 5563 := by norm_num
private theorem prime_5651 : Nat.Prime 5651 := by norm_num
private theorem prime_5657 : Nat.Prime 5657 := by norm_num
private theorem prime_5741 : Nat.Prime 5741 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_5867 : Nat.Prime 5867 := by norm_num
private theorem prime_5939 : Nat.Prime 5939 := by norm_num
private theorem prime_5981 : Nat.Prime 5981 := by norm_num
private theorem prime_6067 : Nat.Prime 6067 := by norm_num
private theorem prime_6089 : Nat.Prime 6089 := by norm_num
private theorem prime_6173 : Nat.Prime 6173 := by norm_num
private theorem prime_6197 : Nat.Prime 6197 := by norm_num
private theorem prime_6257 : Nat.Prime 6257 := by norm_num
private theorem prime_6287 : Nat.Prime 6287 := by norm_num
private theorem prime_6343 : Nat.Prime 6343 := by norm_num
private theorem prime_6367 : Nat.Prime 6367 := by norm_num
private theorem prime_6491 : Nat.Prime 6491 := by norm_num
private theorem prime_6521 : Nat.Prime 6521 := by norm_num
private theorem prime_6679 : Nat.Prime 6679 := by norm_num
private theorem prime_6701 : Nat.Prime 6701 := by norm_num
private theorem prime_6719 : Nat.Prime 6719 := by norm_num
private theorem prime_6833 : Nat.Prime 6833 := by norm_num
private theorem prime_6841 : Nat.Prime 6841 := by norm_num
private theorem prime_6883 : Nat.Prime 6883 := by norm_num
private theorem prime_6959 : Nat.Prime 6959 := by norm_num
private theorem prime_6971 : Nat.Prime 6971 := by norm_num
private theorem prime_7109 : Nat.Prime 7109 := by norm_num
private theorem prime_7499 : Nat.Prime 7499 := by norm_num
private theorem prime_7517 : Nat.Prime 7517 := by norm_num
private theorem prime_7523 : Nat.Prime 7523 := by norm_num
private theorem prime_7529 : Nat.Prime 7529 := by norm_num
private theorem prime_7573 : Nat.Prime 7573 := by norm_num
private theorem prime_7583 : Nat.Prime 7583 := by norm_num
private theorem prime_7937 : Nat.Prime 7937 := by norm_num
private theorem prime_8161 : Nat.Prime 8161 := by norm_num
private theorem prime_8167 : Nat.Prime 8167 := by norm_num
private theorem prime_8423 : Nat.Prime 8423 := by norm_num
private theorem prime_8629 : Nat.Prime 8629 := by norm_num
private theorem prime_8689 : Nat.Prime 8689 := by norm_num
private theorem prime_8819 : Nat.Prime 8819 := by norm_num
private theorem prime_8821 : Nat.Prime 8821 := by norm_num
private theorem prime_9059 : Nat.Prime 9059 := by norm_num
private theorem prime_9067 : Nat.Prime 9067 := by norm_num
private theorem prime_9461 : Nat.Prime 9461 := by norm_num
private theorem prime_9533 : Nat.Prime 9533 := by norm_num

private theorem prime_10247 :
    Nat.Prime 10247 := by
  refine primeFromFactors (5 : ZMod 10247)
    [(2, 1), (47, 1), (109, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 10247) ^
      10246 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5123 rfl
          10246 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_47, by
          exact properPower 218 rfl
            1081 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_109, by
            exact properPower 94 rfl
              9154 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_10457 :
    Nat.Prime 10457 := by
  refine primeFromFactors (3 : ZMod 10457)
    [(2, 3), (1307, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 10457) ^
      10456 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5228 rfl
          10456 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_1307, by
          exact properPower 8 rfl
            6561 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_10657 :
    Nat.Prime 10657 := by
  refine primeFromFactors (7 : ZMod 10657)
    [(2, 5), (3, 2), (37, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 10657) ^
      10656 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5328 rfl
          10656 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3552 rfl
            6673 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 288 rfl
              8209 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_10663 :
    Nat.Prime 10663 := by
  refine primeFromFactors (3 : ZMod 10663)
    [(2, 1), (3, 1), (1777, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 10663) ^
      10662 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5331 rfl
          10662 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3554 rfl
            9856 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1777, by
            exact properPower 6 rfl
              729 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_10667 :
    Nat.Prime 10667 := by
  refine primeFromFactors (2 : ZMod 10667)
    [(2, 1), (5333, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 10667) ^
      10666 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5333 rfl
          10666 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5333, by
          exact properPower 2 rfl
            4 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_10837 :
    Nat.Prime 10837 := by
  refine primeFromFactors (2 : ZMod 10837)
    [(2, 2), (3, 2), (7, 1), (43, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 10837) ^
      10836 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5418 rfl
          10836 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3612 rfl
            6713 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 1548 rfl
              9229 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_43, by
              exact properPower 252 rfl
                4834 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_10859 :
    Nat.Prime 10859 := by
  refine primeFromFactors (2 : ZMod 10859)
    [(2, 1), (61, 1), (89, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 10859) ^
      10858 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5429 rfl
          10858 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_61, by
          exact properPower 178 rfl
            2950 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_89, by
            exact properPower 122 rfl
              9137 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_10979 :
    Nat.Prime 10979 := by
  refine primeFromFactors (2 : ZMod 10979)
    [(2, 1), (11, 1), (499, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 10979) ^
      10978 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5489 rfl
          10978 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_11, by
          exact properPower 998 rfl
            5271 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_499, by
            exact properPower 22 rfl
              326 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_11093 :
    Nat.Prime 11093 := by
  refine primeFromFactors (2 : ZMod 11093)
    [(2, 2), (47, 1), (59, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 11093) ^
      11092 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5546 rfl
          11092 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_47, by
          exact properPower 236 rfl
            8733 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_59, by
            exact properPower 188 rfl
              6741 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_11549 :
    Nat.Prime 11549 := by
  refine primeFromFactors (2 : ZMod 11549)
    [(2, 2), (2887, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 11549) ^
      11548 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5774 rfl
          11548 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_2887, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_11743 :
    Nat.Prime 11743 := by
  refine primeFromFactors (3 : ZMod 11743)
    [(2, 1), (3, 1), (19, 1), (103, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 11743) ^
      11742 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5871 rfl
          11742 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3914 rfl
            3157 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 618 rfl
              692 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_103, by
              exact properPower 114 rfl
                9724 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_11953 :
    Nat.Prime 11953 := by
  refine primeFromFactors (5 : ZMod 11953)
    [(2, 4), (3, 2), (83, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 11953) ^
      11952 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5976 rfl
          11952 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3984 rfl
            8839 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_83, by
            exact properPower 144 rfl
              130 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_11969 :
    Nat.Prime 11969 := by
  refine primeFromFactors (3 : ZMod 11969)
    [(2, 6), (11, 1), (17, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 11969) ^
      11968 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5984 rfl
          11968 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_11, by
          exact properPower 1088 rfl
            3402 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 704 rfl
              8236 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_12253 :
    Nat.Prime 12253 := by
  refine primeFromFactors (2 : ZMod 12253)
    [(2, 2), (3, 1), (1021, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 12253) ^
      12252 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6126 rfl
          12252 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4084 rfl
            482 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1021, by
            exact properPower 12 rfl
              4096 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_13337 :
    Nat.Prime 13337 := by
  refine primeFromFactors (3 : ZMod 13337)
    [(2, 3), (1667, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 13337) ^
      13336 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6668 rfl
          13336 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_1667, by
          exact properPower 8 rfl
            6561 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_13537 :
    Nat.Prime 13537 := by
  refine primeFromFactors (7 : ZMod 13537)
    [(2, 5), (3, 2), (47, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 13537) ^
      13536 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6768 rfl
          13536 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4512 rfl
            419 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_47, by
            exact properPower 288 rfl
              6168 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_13691 :
    Nat.Prime 13691 := by
  refine primeFromFactors (2 : ZMod 13691)
    [(2, 1), (5, 1), (37, 2)] (by rfl) ?_ ?_
  · change (2 : ZMod 13691) ^
      13690 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6845 rfl
          13690 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 2738 rfl
            13603 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 370 rfl
              10164 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_15313 :
    Nat.Prime 15313 := by
  refine primeFromFactors (5 : ZMod 15313)
    [(2, 4), (3, 1), (11, 1), (29, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 15313) ^
      15312 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7656 rfl
          15312 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5104 rfl
            6819 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1392 rfl
              2829 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_29, by
              exact properPower 528 rfl
                3003 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_15439 :
    Nat.Prime 15439 := by
  refine primeFromFactors (3 : ZMod 15439)
    [(2, 1), (3, 1), (31, 1), (83, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 15439) ^
      15438 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7719 rfl
          15438 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5146 rfl
            7495 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_31, by
            exact properPower 498 rfl
              15299 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_83, by
              exact properPower 186 rfl
                13682 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_15643 :
    Nat.Prime 15643 := by
  refine primeFromFactors (5 : ZMod 15643)
    [(2, 1), (3, 2), (11, 1), (79, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 15643) ^
      15642 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7821 rfl
          15642 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5214 rfl
            10720 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1422 rfl
              3502 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_79, by
              exact properPower 198 rfl
                9922 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_15649 :
    Nat.Prime 15649 := by
  refine primeFromFactors (11 : ZMod 15649)
    [(2, 5), (3, 1), (163, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 15649) ^
      15648 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7824 rfl
          15648 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5216 rfl
            5448 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_163, by
            exact properPower 96 rfl
              10955 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_15679 :
    Nat.Prime 15679 := by
  refine primeFromFactors (11 : ZMod 15679)
    [(2, 1), (3, 2), (13, 1), (67, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 15679) ^
      15678 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7839 rfl
          15678 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5226 rfl
            2960 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 1206 rfl
              9815 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_67, by
              exact properPower 234 rfl
                8956 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_15739 :
    Nat.Prime 15739 := by
  refine primeFromFactors (2 : ZMod 15739)
    [(2, 1), (3, 1), (43, 1), (61, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 15739) ^
      15738 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7869 rfl
          15738 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5246 rfl
            5013 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_43, by
            exact properPower 366 rfl
              6478 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_61, by
              exact properPower 258 rfl
                13733 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_15859 :
    Nat.Prime 15859 := by
  refine primeFromFactors (2 : ZMod 15859)
    [(2, 1), (3, 2), (881, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 15859) ^
      15858 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7929 rfl
          15858 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5286 rfl
            13343 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_881, by
            exact properPower 18 rfl
              8400 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_15973 :
    Nat.Prime 15973 := by
  refine primeFromFactors (7 : ZMod 15973)
    [(2, 2), (3, 1), (11, 3)] (by rfl) ?_ ?_
  · change (7 : ZMod 15973) ^
      15972 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7986 rfl
          15972 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5324 rfl
            1034 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1452 rfl
              3602 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_16183 :
    Nat.Prime 16183 := by
  refine primeFromFactors (3 : ZMod 16183)
    [(2, 1), (3, 2), (29, 1), (31, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 16183) ^
      16182 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8091 rfl
          16182 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5394 rfl
            10973 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_29, by
            exact properPower 558 rfl
              8775 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_31, by
              exact properPower 522 rfl
                12109 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16189 :
    Nat.Prime 16189 := by
  refine primeFromFactors (2 : ZMod 16189)
    [(2, 2), (3, 1), (19, 1), (71, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 16189) ^
      16188 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8094 rfl
          16188 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5396 rfl
            10271 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 852 rfl
              13838 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_71, by
              exact properPower 228 rfl
                654 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16339 :
    Nat.Prime 16339 := by
  refine primeFromFactors (2 : ZMod 16339)
    [(2, 1), (3, 1), (7, 1), (389, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 16339) ^
      16338 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8169 rfl
          16338 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5446 rfl
            9225 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 2334 rfl
              15016 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_389, by
              exact properPower 42 rfl
                9430 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16633 :
    Nat.Prime 16633 := by
  refine primeFromFactors (15 : ZMod 16633)
    [(2, 3), (3, 3), (7, 1), (11, 1)] (by rfl) ?_ ?_
  · change (15 : ZMod 16633) ^
      16632 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8316 rfl
          16632 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5544 rfl
            4010 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 2376 rfl
              1803 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 1512 rfl
                667 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16699 :
    Nat.Prime 16699 := by
  refine primeFromFactors (3 : ZMod 16699)
    [(2, 1), (3, 1), (11, 2), (23, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 16699) ^
      16698 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8349 rfl
          16698 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5566 rfl
            4376 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1518 rfl
              3130 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_23, by
              exact properPower 726 rfl
                7706 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16811 :
    Nat.Prime 16811 := by
  refine primeFromFactors (7 : ZMod 16811)
    [(2, 1), (5, 1), (41, 2)] (by rfl) ?_ ?_
  · change (7 : ZMod 16811) ^
      16810 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8405 rfl
          16810 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 3362 rfl
            2954 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_41, by
            exact properPower 410 rfl
              11826 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_16831 :
    Nat.Prime 16831 := by
  refine primeFromFactors (6 : ZMod 16831)
    [(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 16831) ^
      16830 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8415 rfl
          16830 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5610 rfl
            14946 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 3366 rfl
              6836 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 1530 rfl
                5676 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_17, by
                exact properPower 990 rfl
                  15828 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_16843 :
    Nat.Prime 16843 := by
  refine primeFromFactors (2 : ZMod 16843)
    [(2, 1), (3, 1), (7, 1), (401, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 16843) ^
      16842 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8421 rfl
          16842 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5614 rfl
            6422 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 2406 rfl
              4466 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_401, by
              exact properPower 42 rfl
                9927 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16903 :
    Nat.Prime 16903 := by
  refine primeFromFactors (3 : ZMod 16903)
    [(2, 1), (3, 3), (313, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 16903) ^
      16902 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8451 rfl
          16902 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5634 rfl
            8386 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_313, by
            exact properPower 54 rfl
              5680 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_16931 :
    Nat.Prime 16931 := by
  refine primeFromFactors (2 : ZMod 16931)
    [(2, 1), (5, 1), (1693, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 16931) ^
      16930 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8465 rfl
          16930 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 3386 rfl
            14538 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1693, by
            exact properPower 10 rfl
              1024 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_16963 :
    Nat.Prime 16963 := by
  refine primeFromFactors (2 : ZMod 16963)
    [(2, 1), (3, 1), (11, 1), (257, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 16963) ^
      16962 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8481 rfl
          16962 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5654 rfl
            1846 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1542 rfl
              15883 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_257, by
              exact properPower 66 rfl
                7032 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17239 :
    Nat.Prime 17239 := by
  refine primeFromFactors (6 : ZMod 17239)
    [(2, 1), (3, 1), (13, 2), (17, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 17239) ^
      17238 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8619 rfl
          17238 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5746 rfl
            15175 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 1326 rfl
              12123 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_17, by
              exact properPower 1014 rfl
                13662 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17293 :
    Nat.Prime 17293 := by
  refine primeFromFactors (7 : ZMod 17293)
    [(2, 2), (3, 1), (11, 1), (131, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 17293) ^
      17292 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8646 rfl
          17292 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5764 rfl
            17161 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1572 rfl
              5693 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_131, by
              exact properPower 132 rfl
                5870 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17317 :
    Nat.Prime 17317 := by
  refine primeFromFactors (2 : ZMod 17317)
    [(2, 2), (3, 2), (13, 1), (37, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 17317) ^
      17316 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8658 rfl
          17316 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5772 rfl
            6418 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 1332 rfl
              3578 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_37, by
              exact properPower 468 rfl
                11220 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17359 :
    Nat.Prime 17359 := by
  refine primeFromFactors (3 : ZMod 17359)
    [(2, 1), (3, 1), (11, 1), (263, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 17359) ^
      17358 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8679 rfl
          17358 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5786 rfl
            1967 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1578 rfl
              6307 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_263, by
              exact properPower 66 rfl
                14146 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17539 :
    Nat.Prime 17539 := by
  refine primeFromFactors (3 : ZMod 17539)
    [(2, 1), (3, 1), (37, 1), (79, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 17539) ^
      17538 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8769 rfl
          17538 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5846 rfl
            477 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 474 rfl
              1473 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_79, by
              exact properPower 222 rfl
                4080 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17569 :
    Nat.Prime 17569 := by
  refine primeFromFactors (11 : ZMod 17569)
    [(2, 5), (3, 2), (61, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 17569) ^
      17568 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8784 rfl
          17568 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5856 rfl
            12516 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_61, by
            exact properPower 288 rfl
              1567 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_17623 :
    Nat.Prime 17623 := by
  refine primeFromFactors (3 : ZMod 17623)
    [(2, 1), (3, 2), (11, 1), (89, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 17623) ^
      17622 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8811 rfl
          17622 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5874 rfl
            3350 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 1602 rfl
              3579 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_89, by
              exact properPower 198 rfl
                10558 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17749 :
    Nat.Prime 17749 := by
  refine primeFromFactors (2 : ZMod 17749)
    [(2, 2), (3, 2), (17, 1), (29, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 17749) ^
      17748 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8874 rfl
          17748 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5916 rfl
            10771 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 1044 rfl
              2932 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_29, by
              exact properPower 612 rfl
                3917 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17839 :
    Nat.Prime 17839 := by
  refine primeFromFactors (6 : ZMod 17839)
    [(2, 1), (3, 2), (991, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 17839) ^
      17838 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8919 rfl
          17838 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5946 rfl
            5290 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_991, by
            exact properPower 18 rfl
              9021 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_17863 :
    Nat.Prime 17863 := by
  refine primeFromFactors (6 : ZMod 17863)
    [(2, 1), (3, 1), (13, 1), (229, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 17863) ^
      17862 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8931 rfl
          17862 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5954 rfl
            8172 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 1374 rfl
              13283 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_229, by
              exact properPower 78 rfl
                11056 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_17981 :
    Nat.Prime 17981 := by
  refine primeFromFactors (2 : ZMod 17981)
    [(2, 2), (5, 1), (29, 1), (31, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 17981) ^
      17980 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8990 rfl
          17980 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 3596 rfl
            12795 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_29, by
            exact properPower 620 rfl
              15904 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_31, by
              exact properPower 580 rfl
                17195 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_18049 :
    Nat.Prime 18049 := by
  refine primeFromFactors (13 : ZMod 18049)
    [(2, 7), (3, 1), (47, 1)] (by rfl) ?_ ?_
  · change (13 : ZMod 18049) ^
      18048 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 9024 rfl
          18048 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 6016 rfl
            14788 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_47, by
            exact properPower 384 rfl
              15403 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_20023 :
    Nat.Prime 20023 := by
  refine primeFromFactors (3 : ZMod 20023)
    [(2, 1), (3, 1), (47, 1), (71, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 20023) ^
      20022 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 10011 rfl
          20022 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 6674 rfl
            19881 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_47, by
            exact properPower 426 rfl
              709 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_71, by
              exact properPower 282 rfl
                18923 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_20921 :
    Nat.Prime 20921 := by
  refine primeFromFactors (3 : ZMod 20921)
    [(2, 3), (5, 1), (523, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 20921) ^
      20920 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 10460 rfl
          20920 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 4184 rfl
            5152 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_523, by
            exact properPower 40 rfl
              8962 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_22303 :
    Nat.Prime 22303 := by
  refine primeFromFactors (6 : ZMod 22303)
    [(2, 1), (3, 3), (7, 1), (59, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 22303) ^
      22302 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 11151 rfl
          22302 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 7434 rfl
            831 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 3186 rfl
              7738 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_59, by
              exact properPower 378 rfl
                11711 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_23773 :
    Nat.Prime 23773 := by
  refine primeFromFactors (5 : ZMod 23773)
    [(2, 2), (3, 1), (7, 1), (283, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 23773) ^
      23772 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 11886 rfl
          23772 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 7924 rfl
            8580 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 3396 rfl
              22590 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_283, by
              exact properPower 84 rfl
                15552 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_24413 :
    Nat.Prime 24413 := by
  refine primeFromFactors (2 : ZMod 24413)
    [(2, 2), (17, 1), (359, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 24413) ^
      24412 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12206 rfl
          24412 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_17, by
          exact properPower 1436 rfl
            6720 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_359, by
            exact properPower 68 rfl
              12657 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_24793 :
    Nat.Prime 24793 := by
  refine primeFromFactors (5 : ZMod 24793)
    [(2, 3), (3, 1), (1033, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 24793) ^
      24792 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12396 rfl
          24792 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8264 rfl
            2319 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1033, by
            exact properPower 24 rfl
              14526 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_24841 :
    Nat.Prime 24841 := by
  refine primeFromFactors (14 : ZMod 24841)
    [(2, 3), (3, 3), (5, 1), (23, 1)] (by rfl) ?_ ?_
  · change (14 : ZMod 24841) ^
      24840 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12420 rfl
          24840 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8280 rfl
            4667 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 4968 rfl
              2613 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_23, by
              exact properPower 1080 rfl
                9421 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_25147 :
    Nat.Prime 25147 := by
  refine primeFromFactors (2 : ZMod 25147)
    [(2, 1), (3, 2), (11, 1), (127, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 25147) ^
      25146 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12573 rfl
          25146 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8382 rfl
            11405 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 2286 rfl
              1462 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_127, by
              exact properPower 198 rfl
                5685 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_25183 :
    Nat.Prime 25183 := by
  refine primeFromFactors (5 : ZMod 25183)
    [(2, 1), (3, 2), (1399, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 25183) ^
      25182 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12591 rfl
          25182 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8394 rfl
            22402 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1399, by
            exact properPower 18 rfl
              22096 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_25373 :
    Nat.Prime 25373 := by
  refine primeFromFactors (2 : ZMod 25373)
    [(2, 2), (6343, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 25373) ^
      25372 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12686 rfl
          25372 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_6343, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_25469 :
    Nat.Prime 25469 := by
  refine primeFromFactors (2 : ZMod 25469)
    [(2, 2), (6367, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 25469) ^
      25468 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12734 rfl
          25468 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_6367, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_25601 :
    Nat.Prime 25601 := by
  refine primeFromFactors (3 : ZMod 25601)
    [(2, 10), (5, 2)] (by rfl) ?_ ?_
  · change (3 : ZMod 25601) ^
      25600 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12800 rfl
          25600 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 5120 rfl
            18991 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_25673 :
    Nat.Prime 25673 := by
  refine primeFromFactors (3 : ZMod 25673)
    [(2, 3), (3209, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 25673) ^
      25672 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12836 rfl
          25672 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3209, by
          exact properPower 8 rfl
            6561 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_25747 :
    Nat.Prime 25747 := by
  refine primeFromFactors (2 : ZMod 25747)
    [(2, 1), (3, 1), (7, 1), (613, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 25747) ^
      25746 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12873 rfl
          25746 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8582 rfl
            23896 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 3678 rfl
              21984 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_613, by
              exact properPower 42 rfl
                22323 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_25889 :
    Nat.Prime 25889 := by
  refine primeFromFactors (3 : ZMod 25889)
    [(2, 5), (809, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 25889) ^
      25888 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12944 rfl
          25888 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_809, by
          exact properPower 32 rfl
            18182 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_25999 :
    Nat.Prime 25999 := by
  refine primeFromFactors (7 : ZMod 25999)
    [(2, 1), (3, 1), (7, 1), (619, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 25999) ^
      25998 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12999 rfl
          25998 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8666 rfl
            11856 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 3714 rfl
              13002 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_619, by
              exact properPower 42 rfl
                391 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26293 :
    Nat.Prime 26293 := by
  refine primeFromFactors (6 : ZMod 26293)
    [(2, 2), (3, 1), (7, 1), (313, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 26293) ^
      26292 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13146 rfl
          26292 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8764 rfl
            6972 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 3756 rfl
              3126 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_313, by
              exact properPower 84 rfl
                6273 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26317 :
    Nat.Prime 26317 := by
  refine primeFromFactors (6 : ZMod 26317)
    [(2, 2), (3, 2), (17, 1), (43, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 26317) ^
      26316 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13158 rfl
          26316 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8772 rfl
            9710 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 1548 rfl
              16416 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_43, by
              exact properPower 612 rfl
                20346 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26489 :
    Nat.Prime 26489 := by
  refine primeFromFactors (3 : ZMod 26489)
    [(2, 3), (7, 1), (11, 1), (43, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 26489) ^
      26488 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13244 rfl
          26488 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 3784 rfl
            20047 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 2408 rfl
              7190 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_43, by
              exact properPower 616 rfl
                22571 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26701 :
    Nat.Prime 26701 := by
  refine primeFromFactors (22 : ZMod 26701)
    [(2, 2), (3, 1), (5, 2), (89, 1)] (by rfl) ?_ ?_
  · change (22 : ZMod 26701) ^
      26700 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13350 rfl
          26700 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8900 rfl
            14982 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 5340 rfl
              21134 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_89, by
              exact properPower 300 rfl
                686 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26717 :
    Nat.Prime 26717 := by
  refine primeFromFactors (2 : ZMod 26717)
    [(2, 2), (6679, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 26717) ^
      26716 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13358 rfl
          26716 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_6679, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_26821 :
    Nat.Prime 26821 := by
  refine primeFromFactors (2 : ZMod 26821)
    [(2, 2), (3, 2), (5, 1), (149, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 26821) ^
      26820 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13410 rfl
          26820 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8940 rfl
            24408 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 5364 rfl
              26240 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_149, by
              exact properPower 180 rfl
                15757 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_26849 :
    Nat.Prime 26849 := by
  refine primeFromFactors (3 : ZMod 26849)
    [(2, 5), (839, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 26849) ^
      26848 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13424 rfl
          26848 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_839, by
          exact properPower 32 rfl
            24826 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_27061 :
    Nat.Prime 27061 := by
  refine primeFromFactors (2 : ZMod 27061)
    [(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 27061) ^
      27060 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13530 rfl
          27060 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9020 rfl
            26896 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 5412 rfl
              1083 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 2460 rfl
                5146 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_41, by
                exact properPower 660 rfl
                  16997 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_27067 :
    Nat.Prime 27067 := by
  refine primeFromFactors (2 : ZMod 27067)
    [(2, 1), (3, 1), (13, 1), (347, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 27067) ^
      27066 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13533 rfl
          27066 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9022 rfl
            8967 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 2082 rfl
              19888 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_347, by
              exact properPower 78 rfl
                16314 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_27277 :
    Nat.Prime 27277 := by
  refine primeFromFactors (6 : ZMod 27277)
    [(2, 2), (3, 1), (2273, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 27277) ^
      27276 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13638 rfl
          27276 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9092 rfl
            9617 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2273, by
            exact properPower 12 rfl
              23182 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_27631 :
    Nat.Prime 27631 := by
  refine primeFromFactors (6 : ZMod 27631)
    [(2, 1), (3, 2), (5, 1), (307, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 27631) ^
      27630 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13815 rfl
          27630 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9210 rfl
            24884 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 5526 rfl
              9076 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_307, by
              exact properPower 90 rfl
                9543 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_29287 :
    Nat.Prime 29287 := by
  refine primeFromFactors (5 : ZMod 29287)
    [(2, 1), (3, 2), (1627, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 29287) ^
      29286 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 14643 rfl
          29286 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9762 rfl
            3435 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1627, by
            exact properPower 18 rfl
              606 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_29917 :
    Nat.Prime 29917 := by
  refine primeFromFactors (2 : ZMod 29917)
    [(2, 2), (3, 3), (277, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 29917) ^
      29916 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 14958 rfl
          29916 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 9972 rfl
            25886 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_277, by
            exact properPower 108 rfl
              24218 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_31481 :
    Nat.Prime 31481 := by
  refine primeFromFactors (6 : ZMod 31481)
    [(2, 3), (5, 1), (787, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 31481) ^
      31480 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 15740 rfl
          31480 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 6296 rfl
            22244 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_787, by
            exact properPower 40 rfl
              17001 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_37811 :
    Nat.Prime 37811 := by
  refine primeFromFactors (6 : ZMod 37811)
    [(2, 1), (5, 1), (19, 1), (199, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 37811) ^
      37810 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 18905 rfl
          37810 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 7562 rfl
            6559 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 1990 rfl
              19432 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_199, by
              exact properPower 190 rfl
                5260 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_39883 :
    Nat.Prime 39883 := by
  refine primeFromFactors (3 : ZMod 39883)
    [(2, 1), (3, 1), (17, 2), (23, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 39883) ^
      39882 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 19941 rfl
          39882 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 13294 rfl
            26298 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 2346 rfl
              28829 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_23, by
              exact properPower 1734 rfl
                14099 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_40357 :
    Nat.Prime 40357 := by
  refine primeFromFactors (5 : ZMod 40357)
    [(2, 2), (3, 2), (19, 1), (59, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 40357) ^
      40356 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 20178 rfl
          40356 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 13452 rfl
            13629 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 2124 rfl
              31111 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_59, by
              exact properPower 684 rfl
                18293 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_40483 :
    Nat.Prime 40483 := by
  refine primeFromFactors (2 : ZMod 40483)
    [(2, 1), (3, 2), (13, 1), (173, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 40483) ^
      40482 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 20241 rfl
          40482 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 13494 rfl
            25411 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 3114 rfl
              13399 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_173, by
              exact properPower 234 rfl
                23250 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_40933 :
    Nat.Prime 40933 := by
  refine primeFromFactors (2 : ZMod 40933)
    [(2, 2), (3, 3), (379, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 40933) ^
      40932 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 20466 rfl
          40932 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 13644 rfl
            21431 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_379, by
            exact properPower 108 rfl
              16627 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_41299 :
    Nat.Prime 41299 := by
  refine primeFromFactors (2 : ZMod 41299)
    [(2, 1), (3, 1), (6883, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 41299) ^
      41298 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 20649 rfl
          41298 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 13766 rfl
            39297 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_6883, by
            exact properPower 6 rfl
              64 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_42349 :
    Nat.Prime 42349 := by
  refine primeFromFactors (2 : ZMod 42349)
    [(2, 2), (3, 1), (3529, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 42349) ^
      42348 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 21174 rfl
          42348 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 14116 rfl
            37483 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_3529, by
            exact properPower 12 rfl
              4096 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_42373 :
    Nat.Prime 42373 := by
  refine primeFromFactors (5 : ZMod 42373)
    [(2, 2), (3, 2), (11, 1), (107, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 42373) ^
      42372 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 21186 rfl
          42372 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 14124 rfl
            24029 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 3852 rfl
              34467 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_107, by
              exact properPower 396 rfl
                23964 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_44389 :
    Nat.Prime 44389 := by
  refine primeFromFactors (2 : ZMod 44389)
    [(2, 2), (3, 4), (137, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 44389) ^
      44388 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 22194 rfl
          44388 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 14796 rfl
            18322 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_137, by
            exact properPower 324 rfl
              16289 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_52511 :
    Nat.Prime 52511 := by
  refine primeFromFactors (7 : ZMod 52511)
    [(2, 1), (5, 1), (59, 1), (89, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 52511) ^
      52510 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 26255 rfl
          52510 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 10502 rfl
            4693 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_59, by
            exact properPower 890 rfl
              27236 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_89, by
              exact properPower 590 rfl
                49500 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_62081 :
    Nat.Prime 62081 := by
  refine primeFromFactors (6 : ZMod 62081)
    [(2, 7), (5, 1), (97, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 62081) ^
      62080 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 31040 rfl
          62080 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 12416 rfl
            8857 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_97, by
            exact properPower 640 rfl
              14420 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_64781 :
    Nat.Prime 64781 := by
  refine primeFromFactors (2 : ZMod 64781)
    [(2, 2), (5, 1), (41, 1), (79, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 64781) ^
      64780 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 32390 rfl
          64780 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 12956 rfl
            55853 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_41, by
            exact properPower 1580 rfl
              56799 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_79, by
              exact properPower 820 rfl
                35251 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_65381 :
    Nat.Prime 65381 := by
  refine primeFromFactors (3 : ZMod 65381)
    [(2, 2), (5, 1), (7, 1), (467, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 65381) ^
      65380 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 32690 rfl
          65380 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 13076 rfl
            62910 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 9340 rfl
              56897 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_467, by
              exact properPower 140 rfl
                48446 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_65519 :
    Nat.Prime 65519 := by
  refine primeFromFactors (11 : ZMod 65519)
    [(2, 1), (17, 1), (41, 1), (47, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 65519) ^
      65518 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 32759 rfl
          65518 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_17, by
          exact properPower 3854 rfl
            57068 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_41, by
            exact properPower 1598 rfl
              9675 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_47, by
              exact properPower 1394 rfl
                16604 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_66221 :
    Nat.Prime 66221 := by
  refine primeFromFactors (2 : ZMod 66221)
    [(2, 2), (5, 1), (7, 1), (11, 1), (43, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 66221) ^
      66220 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 33110 rfl
          66220 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 13244 rfl
            29386 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 9460 rfl
              55846 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 6020 rfl
                3522 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_43, by
                exact properPower 1540 rfl
                  43201 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_66541 :
    Nat.Prime 66541 := by
  refine primeFromFactors (6 : ZMod 66541)
    [(2, 2), (3, 1), (5, 1), (1109, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 66541) ^
      66540 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 33270 rfl
          66540 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 22180 rfl
            24350 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 13308 rfl
              57956 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1109, by
              exact properPower 60 rfl
                55615 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_75997 :
    Nat.Prime 75997 := by
  refine primeFromFactors (2 : ZMod 75997)
    [(2, 2), (3, 2), (2111, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 75997) ^
      75996 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 37998 rfl
          75996 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 25332 rfl
            26084 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2111, by
            exact properPower 36 rfl
              25453 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_78167 :
    Nat.Prime 78167 := by
  refine primeFromFactors (5 : ZMod 78167)
    [(2, 1), (11, 2), (17, 1), (19, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 78167) ^
      78166 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 39083 rfl
          78166 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_11, by
          exact properPower 7106 rfl
            5975 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 4598 rfl
              40625 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 4114 rfl
                39793 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_84533 :
    Nat.Prime 84533 := by
  refine primeFromFactors (2 : ZMod 84533)
    [(2, 2), (7, 1), (3019, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 84533) ^
      84532 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 42266 rfl
          84532 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 12076 rfl
            39282 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_3019, by
            exact properPower 28 rfl
              43181 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_85121 :
    Nat.Prime 85121 := by
  refine primeFromFactors (6 : ZMod 85121)
    [(2, 7), (5, 1), (7, 1), (19, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 85121) ^
      85120 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 42560 rfl
          85120 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 17024 rfl
            47495 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 12160 rfl
              50128 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 4480 rfl
                49082 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_87011 :
    Nat.Prime 87011 := by
  refine primeFromFactors (2 : ZMod 87011)
    [(2, 1), (5, 1), (7, 1), (11, 1), (113, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 87011) ^
      87010 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 43505 rfl
          87010 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 17402 rfl
            83562 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 12430 rfl
              28467 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 7910 rfl
                58767 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_113, by
                exact properPower 770 rfl
                  63624 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_89051 :
    Nat.Prime 89051 := by
  refine primeFromFactors (2 : ZMod 89051)
    [(2, 1), (5, 2), (13, 1), (137, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 89051) ^
      89050 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 44525 rfl
          89050 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 17810 rfl
            37603 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 6850 rfl
              79870 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_137, by
              exact properPower 650 rfl
                45422 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_103997 :
    Nat.Prime 103997 := by
  refine primeFromFactors (2 : ZMod 103997)
    [(2, 2), (25999, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 103997) ^
      103996 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 51998 rfl
          103996 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_25999, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_104537 :
    Nat.Prime 104537 := by
  refine primeFromFactors (3 : ZMod 104537)
    [(2, 3), (73, 1), (179, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 104537) ^
      104536 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52268 rfl
          104536 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_73, by
          exact properPower 1432 rfl
            15163 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_179, by
            exact properPower 584 rfl
              25461 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_104711 :
    Nat.Prime 104711 := by
  refine primeFromFactors (43 : ZMod 104711)
    [(2, 1), (5, 1), (37, 1), (283, 1)] (by rfl) ?_ ?_
  · change (43 : ZMod 104711) ^
      104710 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52355 rfl
          104710 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 20942 rfl
            16196 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 2830 rfl
              99579 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_283, by
              exact properPower 370 rfl
                103928 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_104779 :
    Nat.Prime 104779 := by
  refine primeFromFactors (3 : ZMod 104779)
    [(2, 1), (3, 2), (5821, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 104779) ^
      104778 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52389 rfl
          104778 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 34926 rfl
            64454 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5821, by
            exact properPower 18 rfl
              52526 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_104987 :
    Nat.Prime 104987 := by
  refine primeFromFactors (2 : ZMod 104987)
    [(2, 1), (7, 1), (7499, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 104987) ^
      104986 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52493 rfl
          104986 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 14998 rfl
            30626 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7499, by
            exact properPower 14 rfl
              16384 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_104999 :
    Nat.Prime 104999 := by
  refine primeFromFactors (11 : ZMod 104999)
    [(2, 1), (47, 1), (1117, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 104999) ^
      104998 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52499 rfl
          104998 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_47, by
          exact properPower 2234 rfl
            1277 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1117, by
            exact properPower 94 rfl
              68466 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_105173 :
    Nat.Prime 105173 := by
  refine primeFromFactors (2 : ZMod 105173)
    [(2, 2), (26293, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 105173) ^
      105172 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52586 rfl
          105172 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_26293, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_105269 :
    Nat.Prime 105269 := by
  refine primeFromFactors (2 : ZMod 105269)
    [(2, 2), (26317, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 105269) ^
      105268 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52634 rfl
          105268 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_26317, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_105323 :
    Nat.Prime 105323 := by
  refine primeFromFactors (2 : ZMod 105323)
    [(2, 1), (7, 1), (7523, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 105323) ^
      105322 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52661 rfl
          105322 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 15046 rfl
            55457 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7523, by
            exact properPower 14 rfl
              16384 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_105563 :
    Nat.Prime 105563 := by
  refine primeFromFactors (2 : ZMod 105563)
    [(2, 1), (47, 1), (1123, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 105563) ^
      105562 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52781 rfl
          105562 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_47, by
          exact properPower 2246 rfl
            39637 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1123, by
            exact properPower 94 rfl
              66173 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_105829 :
    Nat.Prime 105829 := by
  refine primeFromFactors (2 : ZMod 105829)
    [(2, 2), (3, 1), (8819, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 105829) ^
      105828 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 52914 rfl
          105828 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 35276 rfl
            17874 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_8819, by
            exact properPower 12 rfl
              4096 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_106213 :
    Nat.Prime 106213 := by
  refine primeFromFactors (2 : ZMod 106213)
    [(2, 2), (3, 1), (53, 1), (167, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 106213) ^
      106212 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 53106 rfl
          106212 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 35404 rfl
            34151 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_53, by
            exact properPower 2004 rfl
              37975 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_167, by
              exact properPower 636 rfl
                13689 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_106417 :
    Nat.Prime 106417 := by
  refine primeFromFactors (7 : ZMod 106417)
    [(2, 4), (3, 2), (739, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 106417) ^
      106416 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 53208 rfl
          106416 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 35472 rfl
            23394 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_739, by
            exact properPower 144 rfl
              70829 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_118801 :
    Nat.Prime 118801 := by
  refine primeFromFactors (17 : ZMod 118801)
    [(2, 4), (3, 3), (5, 2), (11, 1)] (by rfl) ?_ ?_
  · change (17 : ZMod 118801) ^
      118800 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 59400 rfl
          118800 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 39600 rfl
            1579 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 23760 rfl
              67579 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 10800 rfl
                96800 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_125527 :
    Nat.Prime 125527 := by
  refine primeFromFactors (5 : ZMod 125527)
    [(2, 1), (3, 1), (20921, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 125527) ^
      125526 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 62763 rfl
          125526 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 41842 rfl
            5361 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_20921, by
            exact properPower 6 rfl
              15625 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_137201 :
    Nat.Prime 137201 := by
  refine primeFromFactors (3 : ZMod 137201)
    [(2, 4), (5, 2), (7, 3)] (by rfl) ?_ ?_
  · change (3 : ZMod 137201) ^
      137200 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 68600 rfl
          137200 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 27440 rfl
            78609 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 19600 rfl
              112437 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_168269 :
    Nat.Prime 168269 := by
  refine primeFromFactors (2 : ZMod 168269)
    [(2, 2), (23, 1), (31, 1), (59, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 168269) ^
      168268 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 84134 rfl
          168268 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_23, by
          exact properPower 7316 rfl
            60020 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_31, by
            exact properPower 5428 rfl
              196 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_59, by
              exact properPower 2852 rfl
                13831 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_169067 :
    Nat.Prime 169067 := by
  refine primeFromFactors (2 : ZMod 169067)
    [(2, 1), (84533, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 169067) ^
      169066 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 84533 rfl
          169066 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_84533, by
          exact properPower 2 rfl
            4 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_169831 :
    Nat.Prime 169831 := by
  refine primeFromFactors (7 : ZMod 169831)
    [(2, 1), (3, 3), (5, 1), (17, 1), (37, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 169831) ^
      169830 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 84915 rfl
          169830 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 56610 rfl
            136242 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 33966 rfl
              84984 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_17, by
              exact properPower 9990 rfl
                135741 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_37, by
                exact properPower 4590 rfl
                  52313 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_170243 :
    Nat.Prime 170243 := by
  refine primeFromFactors (2 : ZMod 170243)
    [(2, 1), (85121, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 170243) ^
      170242 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 85121 rfl
          170242 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_85121, by
          exact properPower 2 rfl
            4 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_170299 :
    Nat.Prime 170299 := by
  refine primeFromFactors (2 : ZMod 170299)
    [(2, 1), (3, 2), (9461, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 170299) ^
      170298 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 85149 rfl
          170298 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 56766 rfl
            98918 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_9461, by
            exact properPower 18 rfl
              91845 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_272053 :
    Nat.Prime 272053 := by
  refine primeFromFactors (5 : ZMod 272053)
    [(2, 2), (3, 3), (11, 1), (229, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 272053) ^
      272052 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136026 rfl
          272052 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 90684 rfl
            247273 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 24732 rfl
              231596 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_229, by
              exact properPower 1188 rfl
                178101 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_272621 :
    Nat.Prime 272621 := by
  refine primeFromFactors (2 : ZMod 272621)
    [(2, 2), (5, 1), (43, 1), (317, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 272621) ^
      272620 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136310 rfl
          272620 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 54524 rfl
            126363 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_43, by
            exact properPower 6340 rfl
              109252 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_317, by
              exact properPower 860 rfl
                128337 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_272771 :
    Nat.Prime 272771 := by
  refine primeFromFactors (2 : ZMod 272771)
    [(2, 1), (5, 1), (27277, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 272771) ^
      272770 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136385 rfl
          272770 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 54554 rfl
            156177 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_27277, by
            exact properPower 10 rfl
              1024 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_272879 :
    Nat.Prime 272879 := by
  refine primeFromFactors (17 : ZMod 272879)
    [(2, 1), (19, 1), (43, 1), (167, 1)] (by rfl) ?_ ?_
  · change (17 : ZMod 272879) ^
      272878 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136439 rfl
          272878 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_19, by
          exact properPower 14362 rfl
            78371 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_43, by
            exact properPower 6346 rfl
              234351 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_167, by
              exact properPower 1634 rfl
                181341 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_272989 :
    Nat.Prime 272989 := by
  refine primeFromFactors (7 : ZMod 272989)
    [(2, 2), (3, 2), (7583, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 272989) ^
      272988 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136494 rfl
          272988 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 90996 rfl
            36904 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7583, by
            exact properPower 36 rfl
              255228 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_273269 :
    Nat.Prime 273269 := by
  refine primeFromFactors (2 : ZMod 273269)
    [(2, 2), (53, 1), (1289, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 273269) ^
      273268 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136634 rfl
          273268 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_53, by
          exact properPower 5156 rfl
            193079 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1289, by
            exact properPower 212 rfl
              30016 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_273313 :
    Nat.Prime 273313 := by
  refine primeFromFactors (7 : ZMod 273313)
    [(2, 5), (3, 2), (13, 1), (73, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 273313) ^
      273312 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136656 rfl
          273312 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 91104 rfl
            178088 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13, by
            exact properPower 21024 rfl
              1127 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_73, by
              exact properPower 3744 rfl
                193183 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_273473 :
    Nat.Prime 273473 := by
  refine primeFromFactors (3 : ZMod 273473)
    [(2, 6), (4273, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 273473) ^
      273472 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136736 rfl
          273472 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_4273, by
          exact properPower 64 rfl
            24336 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_273641 :
    Nat.Prime 273641 := by
  refine primeFromFactors (3 : ZMod 273641)
    [(2, 3), (5, 1), (6841, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 273641) ^
      273640 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136820 rfl
          273640 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 54728 rfl
            230277 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_6841, by
            exact properPower 40 rfl
              261339 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_273821 :
    Nat.Prime 273821 := by
  refine primeFromFactors (2 : ZMod 273821)
    [(2, 2), (5, 1), (13691, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 273821) ^
      273820 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 136910 rfl
          273820 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 54764 rfl
            98278 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13691, by
            exact properPower 20 rfl
              227113 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_274223 :
    Nat.Prime 274223 := by
  refine primeFromFactors (5 : ZMod 274223)
    [(2, 1), (13, 1), (53, 1), (199, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 274223) ^
      274222 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 137111 rfl
          274222 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_13, by
          exact properPower 21094 rfl
            273054 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_53, by
            exact properPower 5174 rfl
              68486 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_199, by
              exact properPower 1378 rfl
                185614 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_274283 :
    Nat.Prime 274283 := by
  refine primeFromFactors (2 : ZMod 274283)
    [(2, 1), (29, 1), (4729, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 274283) ^
      274282 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 137141 rfl
          274282 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_29, by
          exact properPower 9458 rfl
            107759 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_4729, by
            exact properPower 58 rfl
              181708 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_274403 :
    Nat.Prime 274403 := by
  refine primeFromFactors (2 : ZMod 274403)
    [(2, 1), (137201, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 274403) ^
      274402 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 137201 rfl
          274402 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_137201, by
          exact properPower 2 rfl
            4 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_375407 :
    Nat.Prime 375407 := by
  refine primeFromFactors (5 : ZMod 375407)
    [(2, 1), (23, 1), (8161, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 375407) ^
      375406 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 187703 rfl
          375406 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_23, by
          exact properPower 16322 rfl
            131143 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_8161, by
            exact properPower 46 rfl
              1615 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_440497 :
    Nat.Prime 440497 := by
  refine primeFromFactors (20 : ZMod 440497)
    [(2, 4), (3, 2), (7, 1), (19, 1), (23, 1)] (by rfl) ?_ ?_
  · change (20 : ZMod 440497) ^
      440496 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 220248 rfl
          440496 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 146832 rfl
            110722 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 62928 rfl
              156600 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 23184 rfl
                6557 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_23, by
                exact properPower 19152 rfl
                  23977 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_440507 :
    Nat.Prime 440507 := by
  refine primeFromFactors (2 : ZMod 440507)
    [(2, 1), (11, 1), (20023, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 440507) ^
      440506 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 220253 rfl
          440506 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_11, by
          exact properPower 40046 rfl
            400132 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_20023, by
            exact properPower 22 rfl
              229741 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_440651 :
    Nat.Prime 440651 := by
  refine primeFromFactors (6 : ZMod 440651)
    [(2, 1), (5, 2), (7, 1), (1259, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 440651) ^
      440650 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 220325 rfl
          440650 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 88130 rfl
            221059 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 62950 rfl
              119336 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1259, by
              exact properPower 350 rfl
                372798 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_442097 :
    Nat.Prime 442097 := by
  refine primeFromFactors (3 : ZMod 442097)
    [(2, 4), (27631, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 442097) ^
      442096 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 221048 rfl
          442096 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_27631, by
          exact properPower 16 rfl
            163312 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_487303 :
    Nat.Prime 487303 := by
  refine primeFromFactors (3 : ZMod 487303)
    [(2, 1), (3, 1), (241, 1), (337, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 487303) ^
      487302 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 243651 rfl
          487302 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 162434 rfl
            38279 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_241, by
            exact properPower 2022 rfl
              72987 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_337, by
              exact properPower 1446 rfl
                80212 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_532669 :
    Nat.Prime 532669 := by
  refine primeFromFactors (13 : ZMod 532669)
    [(2, 2), (3, 1), (44389, 1)] (by rfl) ?_ ?_
  · change (13 : ZMod 532669) ^
      532668 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 266334 rfl
          532668 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 177556 rfl
            38474 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_44389, by
            exact properPower 12 rfl
              126902 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_710987 :
    Nat.Prime 710987 := by
  refine primeFromFactors (2 : ZMod 710987)
    [(2, 1), (433, 1), (821, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 710987) ^
      710986 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 355493 rfl
          710986 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_433, by
          exact properPower 1642 rfl
            610198 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_821, by
            exact properPower 866 rfl
              520730 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_711133 :
    Nat.Prime 711133 := by
  refine primeFromFactors (2 : ZMod 711133)
    [(2, 2), (3, 1), (19, 1), (3119, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 711133) ^
      711132 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 355566 rfl
          711132 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 237044 rfl
            295813 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 37428 rfl
              126126 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3119, by
              exact properPower 228 rfl
                371428 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_711749 :
    Nat.Prime 711749 := by
  refine primeFromFactors (2 : ZMod 711749)
    [(2, 2), (61, 1), (2917, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 711749) ^
      711748 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 355874 rfl
          711748 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_61, by
          exact properPower 11668 rfl
            704010 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2917, by
            exact properPower 244 rfl
              322539 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_712409 :
    Nat.Prime 712409 := by
  refine primeFromFactors (3 : ZMod 712409)
    [(2, 3), (89051, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 712409) ^
      712408 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 356204 rfl
          712408 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_89051, by
          exact properPower 8 rfl
            6561 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_712807 :
    Nat.Prime 712807 := by
  refine primeFromFactors (3 : ZMod 712807)
    [(2, 1), (3, 1), (118801, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 712807) ^
      712806 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 356403 rfl
          712806 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 237602 rfl
            629257 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_118801, by
            exact properPower 6 rfl
              729 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_712939 :
    Nat.Prime 712939 := by
  refine primeFromFactors (2 : ZMod 712939)
    [(2, 1), (3, 1), (31, 1), (3833, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 712939) ^
      712938 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 356469 rfl
          712938 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 237646 rfl
            707028 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_31, by
            exact properPower 22998 rfl
              168280 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3833, by
              exact properPower 186 rfl
                588608 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_713191 :
    Nat.Prime 713191 := by
  refine primeFromFactors (3 : ZMod 713191)
    [(2, 1), (3, 1), (5, 1), (23773, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 713191) ^
      713190 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 356595 rfl
          713190 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 237730 rfl
            621933 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 142638 rfl
              556178 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_23773, by
              exact properPower 30 rfl
                195728 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_1112941 :
    Nat.Prime 1112941 := by
  refine primeFromFactors (2 : ZMod 1112941)
    [(2, 2), (3, 5), (5, 1), (229, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1112941) ^
      1112940 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 556470 rfl
          1112940 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 370980 rfl
            924687 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 222588 rfl
              591297 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_229, by
              exact properPower 4860 rfl
                960098 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_1150957 :
    Nat.Prime 1150957 := by
  refine primeFromFactors (2 : ZMod 1150957)
    [(2, 2), (3, 3), (10657, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1150957) ^
      1150956 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 575478 rfl
          1150956 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 383652 rfl
            190011 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_10657, by
            exact properPower 108 rfl
              192896 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_1151629 :
    Nat.Prime 1151629 := by
  refine primeFromFactors (2 : ZMod 1151629)
    [(2, 2), (3, 1), (19, 1), (5051, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1151629) ^
      1151628 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 575814 rfl
          1151628 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 383876 rfl
            748612 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 60612 rfl
              790708 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_5051, by
              exact properPower 228 rfl
                730973 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_1151659 :
    Nat.Prime 1151659 := by
  refine primeFromFactors (2 : ZMod 1151659)
    [(2, 1), (3, 4), (7109, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1151659) ^
      1151658 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 575829 rfl
          1151658 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 383886 rfl
            906803 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7109, by
            exact properPower 162 rfl
              922874 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_1409753 :
    Nat.Prime 1409753 := by
  refine primeFromFactors (3 : ZMod 1409753)
    [(2, 3), (313, 1), (563, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 1409753) ^
      1409752 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 704876 rfl
          1409752 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_313, by
          exact properPower 4504 rfl
            311173 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_563, by
            exact properPower 2504 rfl
              20919 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_1528823 :
    Nat.Prime 1528823 := by
  refine primeFromFactors (5 : ZMod 1528823)
    [(2, 1), (29, 1), (43, 1), (613, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 1528823) ^
      1528822 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 764411 rfl
          1528822 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_29, by
          exact properPower 52718 rfl
            863242 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_43, by
            exact properPower 35554 rfl
              818262 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_613, by
              exact properPower 2494 rfl
                227930 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_1800709 :
    Nat.Prime 1800709 := by
  refine primeFromFactors (10 : ZMod 1800709)
    [(2, 2), (3, 1), (7, 1), (13, 1), (17, 1), (97, 1)] (by rfl) ?_ ?_
  · change (10 : ZMod 1800709) ^
      1800708 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 900354 rfl
          1800708 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 600236 rfl
            1541304 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 257244 rfl
              21807 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_13, by
              exact properPower 138516 rfl
                1693588 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_17, by
                exact properPower 105924 rfl
                  31561 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_97, by
                  exact properPower 18564 rfl
                    846670 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_1862219 :
    Nat.Prime 1862219 := by
  refine primeFromFactors (2 : ZMod 1862219)
    [(2, 1), (23, 1), (40483, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1862219) ^
      1862218 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 931109 rfl
          1862218 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_23, by
          exact properPower 80966 rfl
            1219423 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_40483, by
            exact properPower 46 rfl
              324301 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_2117041 :
    Nat.Prime 2117041 := by
  refine primeFromFactors (7 : ZMod 2117041)
    [(2, 4), (3, 1), (5, 1), (8821, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 2117041) ^
      2117040 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1058520 rfl
          2117040 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 705680 rfl
            1166786 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 423408 rfl
              1500661 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_8821, by
              exact properPower 240 rfl
                358061 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_2607403 :
    Nat.Prime 2607403 := by
  refine primeFromFactors (3 : ZMod 2607403)
    [(2, 1), (3, 1), (7, 1), (62081, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 2607403) ^
      2607402 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1303701 rfl
          2607402 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 869134 rfl
            2254179 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 372486 rfl
              2558281 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_62081, by
              exact properPower 42 rfl
                1017032 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_2782193 :
    Nat.Prime 2782193 := by
  refine primeFromFactors (3 : ZMod 2782193)
    [(2, 4), (7, 1), (24841, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 2782193) ^
      2782192 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1391096 rfl
          2782192 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 397456 rfl
            760959 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_24841, by
            exact properPower 112 rfl
              1635653 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_3011167 :
    Nat.Prime 3011167 := by
  refine primeFromFactors (3 : ZMod 3011167)
    [(2, 1), (3, 2), (131, 1), (1277, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 3011167) ^
      3011166 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1505583 rfl
          3011166 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1003722 rfl
            1099829 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_131, by
            exact properPower 22986 rfl
              2008365 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1277, by
              exact properPower 2358 rfl
                2987875 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_3011251 :
    Nat.Prime 3011251 := by
  refine primeFromFactors (3 : ZMod 3011251)
    [(2, 1), (3, 1), (5, 4), (11, 1), (73, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 3011251) ^
      3011250 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1505625 rfl
          3011250 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1003750 rfl
            1335493 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 602250 rfl
              877468 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 273750 rfl
                1219543 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_73, by
                exact properPower 41250 rfl
                  2208977 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_3011857 :
    Nat.Prime 3011857 := by
  refine primeFromFactors (10 : ZMod 3011857)
    [(2, 4), (3, 1), (17, 1), (3691, 1)] (by rfl) ?_ ?_
  · change (10 : ZMod 3011857) ^
      3011856 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1505928 rfl
          3011856 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1003952 rfl
            809181 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 177168 rfl
              2199009 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3691, by
              exact properPower 816 rfl
                2932321 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_3012619 :
    Nat.Prime 3012619 := by
  refine primeFromFactors (7 : ZMod 3012619)
    [(2, 1), (3, 1), (7, 2), (10247, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 3012619) ^
      3012618 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1506309 rfl
          3012618 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1004206 rfl
            1433281 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 430374 rfl
              1438153 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_10247, by
              exact properPower 294 rfl
                977573 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_3012649 :
    Nat.Prime 3012649 := by
  refine primeFromFactors (7 : ZMod 3012649)
    [(2, 3), (3, 1), (125527, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 3012649) ^
      3012648 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1506324 rfl
          3012648 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1004216 rfl
            58320 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_125527, by
            exact properPower 24 rfl
              2166405 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_3012901 :
    Nat.Prime 3012901 := by
  refine primeFromFactors (2 : ZMod 3012901)
    [(2, 2), (3, 1), (5, 2), (11, 2), (83, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 3012901) ^
      3012900 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1506450 rfl
          3012900 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1004300 rfl
            545062 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 602580 rfl
              1026285 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 273900 rfl
                296166 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_83, by
                exact properPower 36300 rfl
                  1448317 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_3013159 :
    Nat.Prime 3013159 := by
  refine primeFromFactors (13 : ZMod 3013159)
    [(2, 1), (3, 1), (29, 1), (17317, 1)] (by rfl) ?_ ?_
  · change (13 : ZMod 3013159) ^
      3013158 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1506579 rfl
          3013158 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1004386 rfl
            164209 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_29, by
            exact properPower 103902 rfl
              2814148 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_17317, by
              exact properPower 174 rfl
                393001 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_3312761 :
    Nat.Prime 3312761 := by
  refine primeFromFactors (6 : ZMod 3312761)
    [(2, 3), (5, 1), (11, 1), (7529, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 3312761) ^
      3312760 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1656380 rfl
          3312760 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 662552 rfl
            2006816 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 301160 rfl
              2997807 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_7529, by
              exact properPower 440 rfl
                1205562 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_3845033 :
    Nat.Prime 3845033 := by
  refine primeFromFactors (3 : ZMod 3845033)
    [(2, 3), (239, 1), (2011, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 3845033) ^
      3845032 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1922516 rfl
          3845032 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_239, by
          exact properPower 16088 rfl
            700828 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2011, by
            exact properPower 1912 rfl
              1753111 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4462867 :
    Nat.Prime 4462867 := by
  refine primeFromFactors (2 : ZMod 4462867)
    [(2, 1), (3, 2), (37, 1), (6701, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 4462867) ^
      4462866 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2231433 rfl
          4462866 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1487622 rfl
            4255675 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 120618 rfl
              789528 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_6701, by
              exact properPower 666 rfl
                4406320 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_4871617 :
    Nat.Prime 4871617 := by
  refine primeFromFactors (5 : ZMod 4871617)
    [(2, 6), (3, 1), (25373, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 4871617) ^
      4871616 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2435808 rfl
          4871616 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1623872 rfl
            2588115 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_25373, by
            exact properPower 192 rfl
              1693303 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4872583 :
    Nat.Prime 4872583 := by
  refine primeFromFactors (3 : ZMod 4872583)
    [(2, 1), (3, 3), (11, 1), (13, 1), (631, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 4872583) ^
      4872582 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436291 rfl
          4872582 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1624194 rfl
            2161010 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 442962 rfl
              2082286 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_13, by
              exact properPower 374814 rfl
                1896184 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_631, by
                exact properPower 7722 rfl
                  2638032 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_4872617 :
    Nat.Prime 4872617 := by
  refine primeFromFactors (3 : ZMod 4872617)
    [(2, 3), (7, 1), (87011, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 4872617) ^
      4872616 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436308 rfl
          4872616 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 696088 rfl
            3573607 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_87011, by
            exact properPower 56 rfl
              1142472 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4872733 :
    Nat.Prime 4872733 := by
  refine primeFromFactors (2 : ZMod 4872733)
    [(2, 2), (3, 1), (239, 1), (1699, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 4872733) ^
      4872732 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436366 rfl
          4872732 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1624244 rfl
            212773 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_239, by
            exact properPower 20388 rfl
              326583 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1699, by
              exact properPower 2868 rfl
                2025436 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_4873031 :
    Nat.Prime 4873031 := by
  refine primeFromFactors (11 : ZMod 4873031)
    [(2, 1), (5, 1), (487303, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 4873031) ^
      4873030 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436515 rfl
          4873030 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 974606 rfl
            1690 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_487303, by
            exact properPower 10 rfl
              3153619 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4873283 :
    Nat.Prime 4873283 := by
  refine primeFromFactors (2 : ZMod 4873283)
    [(2, 1), (59, 1), (41299, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 4873283) ^
      4873282 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436641 rfl
          4873282 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_59, by
          exact properPower 82598 rfl
            2795293 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_41299, by
            exact properPower 118 rfl
              602746 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4873321 :
    Nat.Prime 4873321 := by
  refine primeFromFactors (7 : ZMod 4873321)
    [(2, 3), (3, 2), (5, 1), (13537, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 4873321) ^
      4873320 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436660 rfl
          4873320 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1624440 rfl
            2800551 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 974664 rfl
              2574251 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_13537, by
              exact properPower 360 rfl
                482823 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_4873639 :
    Nat.Prime 4873639 := by
  refine primeFromFactors (3 : ZMod 4873639)
    [(2, 1), (3, 1), (7, 2), (11, 2), (137, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 4873639) ^
      4873638 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2436819 rfl
          4873638 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1624546 rfl
            4823930 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 696234 rfl
              596898 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_11, by
              exact properPower 443058 rfl
                216022 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_137, by
                exact properPower 35574 rfl
                  4803158 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_5159023 :
    Nat.Prime 5159023 := by
  refine primeFromFactors (6 : ZMod 5159023)
    [(2, 1), (3, 1), (11, 1), (78167, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 5159023) ^
      5159022 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2579511 rfl
          5159022 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1719674 rfl
            3759789 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 469002 rfl
              2811450 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_78167, by
              exact properPower 66 rfl
                402276 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_5291393 :
    Nat.Prime 5291393 := by
  refine primeFromFactors (3 : ZMod 5291393)
    [(2, 7), (67, 1), (617, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 5291393) ^
      5291392 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2645696 rfl
          5291392 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_67, by
          exact properPower 78976 rfl
            2529270 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_617, by
            exact properPower 8576 rfl
              54951 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_5564387 :
    Nat.Prime 5564387 := by
  refine primeFromFactors (2 : ZMod 5564387)
    [(2, 1), (2782193, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 5564387) ^
      5564386 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2782193 rfl
          5564386 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_2782193, by
          exact properPower 2 rfl
            4 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_5564563 :
    Nat.Prime 5564563 := by
  refine primeFromFactors (5 : ZMod 5564563)
    [(2, 1), (3, 1), (31, 1), (29917, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 5564563) ^
      5564562 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2782281 rfl
          5564562 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 1854854 rfl
            5109949 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_31, by
            exact properPower 179502 rfl
              1344106 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_29917, by
              exact properPower 186 rfl
                1819239 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_7882841 :
    Nat.Prime 7882841 := by
  refine primeFromFactors (3 : ZMod 7882841)
    [(2, 3), (5, 1), (7, 1), (47, 1), (599, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 7882841) ^
      7882840 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 3941420 rfl
          7882840 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 1576568 rfl
            7624739 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 1126120 rfl
              1776527 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_47, by
              exact properPower 167720 rfl
                1790911 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_599, by
                exact properPower 13160 rfl
                  1785400 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_11105377 :
    Nat.Prime 11105377 := by
  refine primeFromFactors (5 : ZMod 11105377)
    [(2, 5), (3, 1), (29, 1), (3989, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 11105377) ^
      11105376 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5552688 rfl
          11105376 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3701792 rfl
            793653 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_29, by
            exact properPower 382944 rfl
              4044468 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3989, by
              exact properPower 2784 rfl
                4769882 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_12352979 :
    Nat.Prime 12352979 := by
  refine primeFromFactors (2 : ZMod 12352979)
    [(2, 1), (11, 1), (23, 1), (24413, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 12352979) ^
      12352978 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6176489 rfl
          12352978 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_11, by
          exact properPower 1122998 rfl
            9590617 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_23, by
            exact properPower 537086 rfl
              3931844 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_24413, by
              exact properPower 506 rfl
                10279185 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_12752423 :
    Nat.Prime 12752423 := by
  refine primeFromFactors (5 : ZMod 12752423)
    [(2, 1), (757, 1), (8423, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 12752423) ^
      12752422 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6376211 rfl
          12752422 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_757, by
          exact properPower 16846 rfl
            9090676 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_8423, by
            exact properPower 1514 rfl
              9727560 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_12753751 :
    Nat.Prime 12753751 := by
  refine primeFromFactors (3 : ZMod 12753751)
    [(2, 1), (3, 1), (5, 4), (19, 1), (179, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 12753751) ^
      12753750 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6376875 rfl
          12753750 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4251250 rfl
            8321969 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 2550750 rfl
              3684803 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 671250 rfl
                3007357 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_179, by
                exact properPower 71250 rfl
                  7065796 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_12754153 :
    Nat.Prime 12754153 := by
  refine primeFromFactors (7 : ZMod 12754153)
    [(2, 3), (3, 3), (137, 1), (431, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 12754153) ^
      12754152 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6377076 rfl
          12754152 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4251384 rfl
            1118374 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_137, by
            exact properPower 93096 rfl
              4655983 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_431, by
              exact properPower 29592 rfl
                7267749 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_12754459 :
    Nat.Prime 12754459 := by
  refine primeFromFactors (2 : ZMod 12754459)
    [(2, 1), (3, 2), (167, 1), (4243, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 12754459) ^
      12754458 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 6377229 rfl
          12754458 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4251486 rfl
            1070347 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_167, by
            exact properPower 76374 rfl
              1282874 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_4243, by
              exact properPower 3006 rfl
                2711079 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_20634161 :
    Nat.Prime 20634161 := by
  refine primeFromFactors (3 : ZMod 20634161)
    [(2, 4), (5, 1), (37, 1), (6971, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 20634161) ^
      20634160 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 10317080 rfl
          20634160 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 4126832 rfl
            20131821 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_37, by
            exact properPower 557680 rfl
              8975284 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_6971, by
              exact properPower 2960 rfl
                2830337 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_20634407 :
    Nat.Prime 20634407 := by
  refine primeFromFactors (5 : ZMod 20634407)
    [(2, 1), (13, 1), (31, 1), (25601, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 20634407) ^
      20634406 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 10317203 rfl
          20634406 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_13, by
          exact properPower 1587262 rfl
            9976329 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_31, by
            exact properPower 665626 rfl
              13348716 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_25601, by
              exact properPower 806 rfl
                18163477 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_20636093 :
    Nat.Prime 20636093 := by
  refine primeFromFactors (2 : ZMod 20636093)
    [(2, 2), (5159023, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 20636093) ^
      20636092 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 10318046 rfl
          20636092 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5159023, by
          exact properPower 4 rfl
            16 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_24705959 :
    Nat.Prime 24705959 := by
  refine primeFromFactors (11 : ZMod 24705959)
    [(2, 1), (12352979, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 24705959) ^
      24705958 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12352979 rfl
          24705958 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_12352979, by
          exact properPower 2 rfl
            121 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_26139989 :
    Nat.Prime 26139989 := by
  refine primeFromFactors (2 : ZMod 26139989)
    [(2, 2), (7, 1), (479, 1), (1949, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 26139989) ^
      26139988 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 13069994 rfl
          26139988 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 3734284 rfl
            18424681 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_479, by
            exact properPower 54572 rfl
              11877249 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1949, by
              exact properPower 13412 rfl
                7012358 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_33385753 :
    Nat.Prime 33385753 := by
  refine primeFromFactors (5 : ZMod 33385753)
    [(2, 3), (3, 2), (101, 1), (4591, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 33385753) ^
      33385752 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16692876 rfl
          33385752 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11128584 rfl
            1415926 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_101, by
            exact properPower 330552 rfl
              29938556 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_4591, by
              exact properPower 7272 rfl
                24355675 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_33386323 :
    Nat.Prime 33386323 := by
  refine primeFromFactors (2 : ZMod 33386323)
    [(2, 1), (3, 1), (5564387, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 33386323) ^
      33386322 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16693161 rfl
          33386322 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11128774 rfl
            14006329 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5564387, by
            exact properPower 6 rfl
              64 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_33387181 :
    Nat.Prime 33387181 := by
  refine primeFromFactors (2 : ZMod 33387181)
    [(2, 2), (3, 1), (5, 1), (19, 1), (29287, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 33387181) ^
      33387180 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16693590 rfl
          33387180 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11129060 rfl
            28859846 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 6677436 rfl
              31317654 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 1757220 rfl
                6972964 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_29287, by
                exact properPower 1140 rfl
                  19105580 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_33387379 :
    Nat.Prime 33387379 := by
  refine primeFromFactors (2 : ZMod 33387379)
    [(2, 1), (3, 1), (5564563, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 33387379) ^
      33387378 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16693689 rfl
          33387378 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11129126 rfl
            5030765 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5564563, by
            exact properPower 6 rfl
              64 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_33388093 :
    Nat.Prime 33388093 := by
  refine primeFromFactors (5 : ZMod 33388093)
    [(2, 2), (3, 3), (19, 1), (53, 1), (307, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 33388093) ^
      33388092 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16694046 rfl
          33388092 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11129364 rfl
            624130 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 1757268 rfl
              12619338 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_53, by
              exact properPower 629964 rfl
                19001240 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_307, by
                exact properPower 108756 rfl
                  9729095 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_33388231 :
    Nat.Prime 33388231 := by
  refine primeFromFactors (3 : ZMod 33388231)
    [(2, 1), (3, 1), (5, 1), (1112941, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 33388231) ^
      33388230 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16694115 rfl
          33388230 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 11129410 rfl
            8515589 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 6677646 rfl
              11055262 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1112941, by
              exact properPower 30 rfl
                1351131 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_54020761 :
    Nat.Prime 54020761 := by
  refine primeFromFactors (13 : ZMod 54020761)
    [(2, 3), (3, 1), (5, 1), (67, 1), (6719, 1)] (by rfl) ?_ ?_
  · change (13 : ZMod 54020761) ^
      54020760 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 27010380 rfl
          54020760 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 18006920 rfl
            2151482 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 10804152 rfl
              13540072 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_67, by
              exact properPower 806280 rfl
                43319770 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_6719, by
                exact properPower 8040 rfl
                  22061353 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_54021271 :
    Nat.Prime 54021271 := by
  refine primeFromFactors (3 : ZMod 54021271)
    [(2, 1), (3, 1), (5, 1), (1800709, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 54021271) ^
      54021270 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 27010635 rfl
          54021270 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 18007090 rfl
            1691774 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 10804254 rfl
              1737505 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1800709, by
              exact properPower 30 rfl
                23996162 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_54021397 :
    Nat.Prime 54021397 := by
  refine primeFromFactors (2 : ZMod 54021397)
    [(2, 2), (3, 1), (11, 1), (13, 1), (31481, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 54021397) ^
      54021396 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 27010698 rfl
          54021396 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 18007132 rfl
            11976952 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 4911036 rfl
              349193 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_13, by
              exact properPower 4155492 rfl
                31877638 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_31481, by
                exact properPower 1716 rfl
                  32385425 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_78259273 :
    Nat.Prime 78259273 := by
  refine primeFromFactors (5 : ZMod 78259273)
    [(2, 3), (3, 1), (7, 2), (13, 1), (5119, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 78259273) ^
      78259272 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 39129636 rfl
          78259272 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 26086424 rfl
            16050132 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 11179896 rfl
              48938094 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_13, by
              exact properPower 6019944 rfl
                53320522 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_5119, by
                exact properPower 15288 rfl
                  798508 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_87404687 :
    Nat.Prime 87404687 := by
  refine primeFromFactors (5 : ZMod 87404687)
    [(2, 1), (31, 1), (1409753, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 87404687) ^
      87404686 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 43702343 rfl
          87404686 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_31, by
          exact properPower 2819506 rfl
            49585895 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1409753, by
            exact properPower 62 rfl
              49358690 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_87405881 :
    Nat.Prime 87405881 := by
  refine primeFromFactors (3 : ZMod 87405881)
    [(2, 3), (5, 1), (241, 1), (9067, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 87405881) ^
      87405880 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 43702940 rfl
          87405880 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 17481176 rfl
            43095320 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_241, by
            exact properPower 362680 rfl
              3311961 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_9067, by
              exact properPower 9640 rfl
                12068268 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_96932503 :
    Nat.Prime 96932503 := by
  refine primeFromFactors (5 : ZMod 96932503)
    [(2, 1), (3, 2), (199, 1), (27061, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 96932503) ^
      96932502 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 48466251 rfl
          96932502 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 32310834 rfl
            55176562 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_199, by
            exact properPower 487098 rfl
              29391765 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_27061, by
              exact properPower 3582 rfl
                87106640 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_141424951 :
    Nat.Prime 141424951 := by
  refine primeFromFactors (3 : ZMod 141424951)
    [(2, 1), (3, 1), (5, 2), (569, 1), (1657, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 141424951) ^
      141424950 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 70712475 rfl
          141424950 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 47141650 rfl
            39478787 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 28284990 rfl
              111664040 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_569, by
              exact properPower 248550 rfl
                43368590 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_1657, by
                exact properPower 85350 rfl
                  121496535 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_141425243 :
    Nat.Prime 141425243 := by
  refine primeFromFactors (5 : ZMod 141425243)
    [(2, 1), (7, 1), (59, 1), (131, 1), (1307, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 141425243) ^
      141425242 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 70712621 rfl
          141425242 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 20203606 rfl
            84234175 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_59, by
            exact properPower 2397038 rfl
              96740567 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_131, by
              exact properPower 1079582 rfl
                65856080 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_1307, by
                exact properPower 108206 rfl
                  2350867 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_211476953 :
    Nat.Prime 211476953 := by
  refine primeFromFactors (3 : ZMod 211476953)
    [(2, 3), (2383, 1), (11093, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 211476953) ^
      211476952 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 105738476 rfl
          211476952 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_2383, by
          exact properPower 88744 rfl
            188900438 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11093, by
            exact properPower 19064 rfl
              209927040 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_228828781 :
    Nat.Prime 228828781 := by
  refine primeFromFactors (2 : ZMod 228828781)
    [(2, 2), (3, 3), (5, 1), (19, 1), (22303, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 228828781) ^
      228828780 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 114414390 rfl
          228828780 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 76276260 rfl
            18130412 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 45765756 rfl
              69613606 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 12043620 rfl
                227811647 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_22303, by
                exact properPower 10260 rfl
                  143154703 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_228829033 :
    Nat.Prime 228829033 := by
  refine primeFromFactors (7 : ZMod 228829033)
    [(2, 3), (3, 2), (977, 1), (3253, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 228829033) ^
      228829032 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 114414516 rfl
          228829032 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 76276344 rfl
            121933455 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_977, by
            exact properPower 234216 rfl
              135090497 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3253, by
              exact properPower 70344 rfl
                221590586 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_370251227 :
    Nat.Prime 370251227 := by
  refine primeFromFactors (2 : ZMod 370251227)
    [(2, 1), (71, 1), (2607403, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 370251227) ^
      370251226 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 185125613 rfl
          370251226 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_71, by
          exact properPower 5214806 rfl
            264387122 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2607403, by
            exact properPower 142 rfl
              203919142 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_422953631 :
    Nat.Prime 422953631 := by
  refine primeFromFactors (7 : ZMod 422953631)
    [(2, 1), (5, 1), (11, 1), (3845033, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 422953631) ^
      422953630 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 211476815 rfl
          422953630 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 84590726 rfl
            314826819 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11, by
            exact properPower 38450330 rfl
              293346943 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_3845033, by
              exact properPower 110 rfl
                112404370 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_599075921 :
    Nat.Prime 599075921 := by
  refine primeFromFactors (6 : ZMod 599075921)
    [(2, 4), (5, 1), (17, 1), (440497, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 599075921) ^
      599075920 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 299537960 rfl
          599075920 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 119815184 rfl
            148579294 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 35239760 rfl
              212865565 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_440497, by
              exact properPower 1360 rfl
                334147648 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_969325031 :
    Nat.Prime 969325031 := by
  refine primeFromFactors (11 : ZMod 969325031)
    [(2, 1), (5, 1), (96932503, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 969325031) ^
      969325030 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 484662515 rfl
          969325030 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_5, by
          exact properPower 193865006 rfl
            390041255 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_96932503, by
            exact properPower 10 rfl
              734973795 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_1568398549 :
    Nat.Prime 1568398549 := by
  refine primeFromFactors (2 : ZMod 1568398549)
    [(2, 2), (3, 1), (19, 1), (131, 1), (52511, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1568398549) ^
      1568398548 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 784199274 rfl
          1568398548 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 522799516 rfl
            600922552 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_19, by
            exact properPower 82547292 rfl
              492731147 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_131, by
              exact properPower 11972508 rfl
                1546920815 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_52511, by
                exact properPower 29868 rfl
                  1375073341 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_1568399341 :
    Nat.Prime 1568399341 := by
  refine primeFromFactors (10 : ZMod 1568399341)
    [(2, 2), (3, 1), (5, 1), (26139989, 1)] (by rfl) ?_ ?_
  · change (10 : ZMod 1568399341) ^
      1568399340 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 784199670 rfl
          1568399340 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 522799780 rfl
            407981810 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 313679868 rfl
              1005225513 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_26139989, by
              exact properPower 60 rfl
                1505894115 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_2537721787 :
    Nat.Prime 2537721787 := by
  refine primeFromFactors (2 : ZMod 2537721787)
    [(2, 1), (3, 1), (422953631, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 2537721787) ^
      2537721786 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1268860893 rfl
          2537721786 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 845907262 rfl
            602627532 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_422953631, by
            exact properPower 6 rfl
              64 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_2537723077 :
    Nat.Prime 2537723077 := by
  refine primeFromFactors (2 : ZMod 2537723077)
    [(2, 2), (3, 1), (7, 1), (17, 1), (47, 1), (37811, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 2537723077) ^
      2537723076 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1268861538 rfl
          2537723076 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 845907692 rfl
            1144342320 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 362531868 rfl
              1605835692 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_17, by
              exact properPower 149277828 rfl
                1009434249 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_47, by
                exact properPower 53994108 rfl
                  1054363332 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_37811, by
                  exact properPower 67116 rfl
                    256985445 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_2537723437 :
    Nat.Prime 2537723437 := by
  refine primeFromFactors (6 : ZMod 2537723437)
    [(2, 2), (3, 1), (211476953, 1)] (by rfl) ?_ ?_
  · change (6 : ZMod 2537723437) ^
      2537723436 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1268861718 rfl
          2537723436 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 845907812 rfl
            1707579912 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_211476953, by
            exact properPower 12 rfl
              2176782336 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_4106120969 :
    Nat.Prime 4106120969 := by
  refine primeFromFactors (3 : ZMod 4106120969)
    [(2, 3), (97, 1), (5291393, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 4106120969) ^
      4106120968 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2053060484 rfl
          4106120968 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_97, by
          exact properPower 42331144 rfl
            1186232439 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5291393, by
            exact properPower 776 rfl
              925679329 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_5914756577 :
    Nat.Prime 5914756577 := by
  refine primeFromFactors (3 : ZMod 5914756577)
    [(2, 5), (347, 1), (532669, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 5914756577) ^
      5914756576 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 2957378288 rfl
          5914756576 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_347, by
          exact properPower 17045408 rfl
            4783201233 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_532669, by
            exact properPower 11104 rfl
              5603754130 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_14132571923 :
    Nat.Prime 14132571923 := by
  refine primeFromFactors (2 : ZMod 14132571923)
    [(2, 1), (7, 1), (2689, 1), (375407, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 14132571923) ^
      14132571922 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7066285961 rfl
          14132571922 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 2018938846 rfl
            6649546484 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_2689, by
            exact properPower 5255698 rfl
              7619213009 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_375407, by
              exact properPower 37646 rfl
                11530857860 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_28265143847 :
    Nat.Prime 28265143847 := by
  refine primeFromFactors (5 : ZMod 28265143847)
    [(2, 1), (14132571923, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 28265143847) ^
      28265143846 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 14132571923 rfl
          28265143846 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_14132571923, by
          exact properPower 2 rfl
            25 (by reduce_mod_char) (by decide)⟩,
          True.intro⟩⟩


private theorem prime_36359004299 :
    Nat.Prime 36359004299 := by
  refine primeFromFactors (2 : ZMod 36359004299)
    [(2, 1), (1637, 1), (11105377, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 36359004299) ^
      36359004298 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 18179502149 rfl
          36359004298 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_1637, by
          exact properPower 22210754 rfl
            8223384438 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_11105377, by
            exact properPower 3274 rfl
              11537299207 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_45537551911 :
    Nat.Prime 45537551911 := by
  refine primeFromFactors (3 : ZMod 45537551911)
    [(2, 1), (3, 2), (5, 1), (239, 1), (2117041, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 45537551911) ^
      45537551910 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 22768775955 rfl
          45537551910 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 15179183970 rfl
            44088828541 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 9107510382 rfl
              22636400012 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_239, by
              exact properPower 190533690 rfl
                23480313495 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_2117041, by
                exact properPower 21510 rfl
                  43799288388 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_135062124193 :
    Nat.Prime 135062124193 := by
  refine primeFromFactors (5 : ZMod 135062124193)
    [(2, 5), (3, 4), (277, 1), (313, 1), (601, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 135062124193) ^
      135062124192 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 67531062096 rfl
          135062124192 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 45020708064 rfl
            40062126340 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_277, by
            exact properPower 487588896 rfl
              12393038427 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_313, by
              exact properPower 431508384 rfl
                93826601471 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_601, by
                exact properPower 224728992 rfl
                  38457823790 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_505019159237 :
    Nat.Prime 505019159237 := by
  refine primeFromFactors (2 : ZMod 505019159237)
    [(2, 2), (269, 1), (307, 1), (1528823, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 505019159237) ^
      505019159236 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 252509579618 rfl
          505019159236 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_269, by
          exact properPower 1877394644 rfl
            233792186101 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_307, by
            exact properPower 1645013548 rfl
              322756724336 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1528823, by
              exact properPower 330332 rfl
                324683579052 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_902016826573 :
    Nat.Prime 902016826573 := by
  refine primeFromFactors (2 : ZMod 902016826573)
    [(2, 2), (3, 1), (16843, 1), (4462867, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 902016826573) ^
      902016826572 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 451008413286 rfl
          902016826572 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 300672275524 rfl
            755415883537 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_16843, by
            exact properPower 53554404 rfl
              668168562761 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_4462867, by
              exact properPower 202116 rfl
                496073032885 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_1800975892129 :
    Nat.Prime 1800975892129 := by
  refine primeFromFactors (26 : ZMod 1800975892129)
    [(2, 5), (3, 1), (7, 1), (809, 1), (3312761, 1)] (by rfl) ?_ ?_
  · change (26 : ZMod 1800975892129) ^
      1800975892128 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 900487946064 rfl
          1800975892128 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 600325297376 rfl
            185902666894 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 257282270304 rfl
              1308124307828 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_809, by
              exact properPower 2226175392 rfl
                1372010226004 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_3312761, by
                exact properPower 543648 rfl
                  1168791596789 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_2139295486729 :
    Nat.Prime 2139295486729 := by
  refine primeFromFactors (19 : ZMod 2139295486729)
    [(2, 3), (3, 1), (17, 1), (67, 1), (78259273, 1)] (by rfl) ?_ ?_
  · change (19 : ZMod 2139295486729) ^
      2139295486728 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 1069647743364 rfl
          2139295486728 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 713098495576 rfl
            714131986461 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_17, by
            exact properPower 125840910984 rfl
              157530935784 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_67, by
              exact properPower 31929783384 rfl
                1601000416572 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_78259273, by
                exact properPower 27336 rfl
                  1355935471095 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_32417566058323 :
    Nat.Prime 32417566058323 := by
  refine primeFromFactors (2 : ZMod 32417566058323)
    [(2, 1), (3, 2), (1800975892129, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 32417566058323) ^
      32417566058322 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 16208783029161 rfl
          32417566058322 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 10805855352774 rfl
            22242997201527 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_1800975892129, by
            exact properPower 18 rfl
              262144 (by reduce_mod_char) (by decide)⟩,
            True.intro⟩⟩⟩


private theorem prime_88295088040469 :
    Nat.Prime 88295088040469 := by
  refine primeFromFactors (2 : ZMod 88295088040469)
    [(2, 2), (29, 1), (43, 1), (1249, 1), (2287, 1), (6197, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 88295088040469) ^
      88295088040468 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 44147544020234 rfl
          88295088040468 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_29, by
          exact properPower 3044658208292 rfl
            82900322390258 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_43, by
            exact properPower 2053374140476 rfl
              78183823251698 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1249, by
              exact properPower 70692624532 rfl
                13176251480080 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_2287, by
                exact properPower 38607384364 rfl
                  79462262963062 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_6197, by
                  exact properPower 14248037444 rfl
                    46883700614037 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_148789288586761 :
    Nat.Prime 148789288586761 := by
  refine primeFromFactors (29 : ZMod 148789288586761)
    [(2, 3), (3, 1), (5, 1), (1801, 1), (9059, 1), (75997, 1)] (by rfl) ?_ ?_
  · change (29 : ZMod 148789288586761) ^
      148789288586760 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 74394644293380 rfl
          148789288586760 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 49596429528920 rfl
            3250869094990 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 29757857717352 rfl
              20405432856501 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_1801, by
              exact properPower 82614818760 rfl
                85297519613168 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_9059, by
                exact properPower 16424471640 rfl
                  80408390043614 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_75997, by
                  exact properPower 1957831080 rfl
                    140879672754341 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_10595410564856281 :
    Nat.Prime 10595410564856281 := by
  refine primeFromFactors (7 : ZMod 10595410564856281)
    [(2, 3), (3, 1), (5, 1), (88295088040469, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 10595410564856281) ^
      10595410564856280 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 5297705282428140 rfl
          10595410564856280 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 3531803521618760 rfl
            3863232666426511 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 2119082112971256 rfl
              4191720371705309 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_88295088040469, by
              exact properPower 120 rfl
                2560716358699632 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_16580777964738331 :
    Nat.Prime 16580777964738331 := by
  refine primeFromFactors (7 : ZMod 16580777964738331)
    [(2, 1), (3, 1), (5, 1), (7, 2), (1907, 1), (5914756577, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 16580777964738331) ^
      16580777964738330 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8290388982369165 rfl
          16580777964738330 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5526925988246110 rfl
            6681179015295876 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 3316155592947666 rfl
              770928190429113 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_7, by
              exact properPower 2368682566391190 rfl
                12743837606800730 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_1907, by
                exact properPower 8694692168190 rfl
                  15867580523830347 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_5914756577, by
                  exact properPower 2803290 rfl
                    1419919051020768 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_24610209897703303 :
    Nat.Prime 24610209897703303 := by
  refine primeFromFactors (3 : ZMod 24610209897703303)
    [(2, 1), (3, 2), (53, 1), (191, 1), (135062124193, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 24610209897703303) ^
      24610209897703302 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 12305104948851651 rfl
          24610209897703302 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 8203403299234434 rfl
            1224750455899717 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_53, by
            exact properPower 464343582975534 rfl
              15849034201031810 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_191, by
              exact properPower 128849266480122 rfl
                24272215747626233 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_135062124193, by
                exact properPower 182214 rfl
                  3212466169566646 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_580696784543859649 :
    Nat.Prime 580696784543859649 := by
  refine primeFromFactors (11 : ZMod 580696784543859649)
    [(2, 6), (3, 1), (7, 1), (479, 1), (902016826573, 1)] (by rfl) ?_ ?_
  · change (11 : ZMod 580696784543859649) ^
      580696784543859648 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 290348392271929824 rfl
          580696784543859648 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 193565594847953216 rfl
            199365373227907480 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 82956683506265664 rfl
              186949981471886146 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_479, by
              exact properPower 1212310614914112 rfl
                473628775303787030 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_902016826573, by
                exact properPower 643776 rfl
                  404255998627030932 (by reduce_mod_char) (by decide)⟩,
                True.intro⟩⟩⟩⟩⟩


private theorem prime_16860207025497409477 :
    Nat.Prime 16860207025497409477 := by
  refine primeFromFactors (5 : ZMod 16860207025497409477)
    [(2, 2), (3, 1), (7, 1), (19, 1), (71, 1), (148789288586761, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 16860207025497409477) ^
      16860207025497409476 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 8430103512748704738 rfl
          16860207025497409476 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 5620069008499136492 rfl
            10017032060540108346 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_7, by
            exact properPower 2408601003642487068 rfl
              14548715430318067916 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_19, by
              exact properPower 887379317131442604 rfl
                10209887012770305426 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_71, by
                exact properPower 237467704584470556 rfl
                  3936026079652116374 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_148789288586761, by
                  exact properPower 113316 rfl
                    9054024563035161290 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_792070839848372255033 :
    Nat.Prime 792070839848372255033 := by
  refine primeFromFactors (3 : ZMod 792070839848372255033)
    [(2, 3), (229, 1), (13337, 1), (32417566058323, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 792070839848372255033) ^
      792070839848372255032 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 396035419924186127516 rfl
          792070839848372255032 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_229, by
          exact properPower 3458824628158830808 rfl
            75930844825559137818 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_13337, by
            exact properPower 59388981018847736 rfl
              272997116099783206075 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_32417566058323, by
              exact properPower 24433384 rfl
                671962664475120474676 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_14213134522220588581591 :
    Nat.Prime 14213134522220588581591 := by
  refine primeFromFactors (3 : ZMod 14213134522220588581591)
    [(2, 1), (3, 4), (5, 1), (23, 1), (31, 1), (24610209897703303, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 14213134522220588581591) ^
      14213134522220588581590 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 7106567261110294290795 rfl
          14213134522220588581590 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 4737711507406862860530 rfl
            7653783512833872868259 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_5, by
            exact properPower 2842626904444117716318 rfl
              12682756754541346793471 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_23, by
              exact properPower 617962370531329938330 rfl
                13317136612451272229778 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_31, by
                exact properPower 458488210394212534890 rfl
                  1075657987819899649272 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_24610209897703303, by
                  exact properPower 577530 rfl
                    780172118949876510724 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_60862431605602331545123 :
    Nat.Prime 60862431605602331545123 := by
  refine primeFromFactors (2 : ZMod 60862431605602331545123)
    [(2, 1), (3, 1), (23, 1), (67, 1), (397, 1), (16580777964738331, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 60862431605602331545123) ^
      60862431605602331545122 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 30431215802801165772561 rfl
          60862431605602331545122 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 20287477201867443848374 rfl
            45511673552544825164486 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_23, by
            exact properPower 2646192678504449197614 rfl
              40022266815987170156413 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_67, by
              exact properPower 908394501576154202166 rfl
                38282577377667505012125 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_397, by
                exact properPower 153305873061970608426 rfl
                  20272004796874721920512 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_16580777964738331, by
                  exact properPower 3670662 rfl
                    11825400436866334937649 (by reduce_mod_char) (by decide)⟩,
                  True.intro⟩⟩⟩⟩⟩⟩


private theorem prime_718296273585620791300146377 :
    Nat.Prime 718296273585620791300146377 := by
  refine primeFromFactors (3 : ZMod 718296273585620791300146377)
    [(2, 3), (7, 3), (24705959, 1), (10595410564856281, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 718296273585620791300146377) ^
      718296273585620791300146376 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 359148136792810395650073188 rfl
          718296273585620791300146376 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_7, by
          exact properPower 102613753369374398757163768 rfl
            525421038741554441810400784 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_24705959, by
            exact properPower 29073806589965635064 rfl
              585179813582150578570527945 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_10595410564856281, by
              exact properPower 67793151496 rfl
                336603457030915508583834292 (by reduce_mod_char) (by decide)⟩,
              True.intro⟩⟩⟩⟩


private theorem prime_211556752854385743383003075047566523005919716545143554721844130148679940547579 :
    Nat.Prime 211556752854385743383003075047566523005919716545143554721844130148679940547579 := by
  refine primeFromFactors (2 : ZMod 211556752854385743383003075047566523005919716545143554721844130148679940547579)
    [(2, 1), (3, 1), (331, 1), (2371, 1), (28265143847, 1), (36359004299, 1), (60862431605602331545123, 1), (718296273585620791300146377, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 211556752854385743383003075047566523005919716545143554721844130148679940547579) ^
      211556752854385743383003075047566523005919716545143554721844130148679940547578 = 1
    reduce_mod_char
  · exact
      ⟨⟨prime_2, by
        exact properPower 105778376427192871691501537523783261502959858272571777360922065074339970273789 rfl
          211556752854385743383003075047566523005919716545143554721844130148679940547578 (by reduce_mod_char) (by decide)⟩,
        ⟨⟨prime_3, by
          exact properPower 70518917618128581127667691682522174335306572181714518240614710049559980182526 rfl
            136156142393119537194943906930579867649017846923737911439967529950426787024681 (by reduce_mod_char) (by decide)⟩,
          ⟨⟨prime_331, by
            exact properPower 639144268442253001157108988059113362555648690468711645685329698334380485038 rfl
              74783929706469649504589707666956011305645844030058912943776991635126436714684 (by reduce_mod_char) (by decide)⟩,
            ⟨⟨prime_2371, by
              exact properPower 89226804240567584725011841015422405316710129289389942944683310902016001918 rfl
                103295407647633043196586222292673079655289987356071963140388973884379844375262 (by reduce_mod_char) (by decide)⟩,
              ⟨⟨prime_28265143847, by
                exact properPower 7484722313799224139607580573710374544124276239178467278148295430774 rfl
                  61013339699341268338570506170565525939781323807719741914580955551938469569129 (by reduce_mod_char) (by decide)⟩,
                ⟨⟨prime_36359004299, by
                  exact properPower 5818551880976682721313679037378925199095692555701786566183439647022 rfl
                    174004691790320364445086461953144005511795793888489353630456352758777261373321 (by reduce_mod_char) (by decide)⟩,
                  ⟨⟨prime_60862431605602331545123, by
                    exact properPower 3475982593421590083981771861658997333258442829171729086 rfl
                      146628045304276961389482762389575434374610025342159123973028874282408901752283 (by reduce_mod_char) (by decide)⟩,
                    ⟨⟨prime_718296273585620791300146377, by
                      exact properPower 294525755783651876504595478708074957626527243567914 rfl
                        74478257745278538303163102655194204944462624367803751514934095407280389627388 (by reduce_mod_char) (by decide)⟩,
                      True.intro⟩⟩⟩⟩⟩⟩⟩⟩


private theorem number_0 : L 0 = 2 := rfl
private theorem number_1 : L 1 = 1 := rfl
private theorem number_2 : L 2 = 3 :=
  nextLucas 0 number_0 number_1
private theorem number_3 : L 3 = 4 :=
  nextLucas 1 number_1 number_2
private theorem number_4 : L 4 = 7 :=
  nextLucas 2 number_2 number_3
private theorem number_5 : L 5 = 11 :=
  nextLucas 3 number_3 number_4
private theorem number_6 : L 6 = 18 :=
  nextLucas 4 number_4 number_5
private theorem number_7 : L 7 = 29 :=
  nextLucas 5 number_5 number_6
private theorem number_8 : L 8 = 47 :=
  nextLucas 6 number_6 number_7
private theorem number_9 : L 9 = 76 :=
  nextLucas 7 number_7 number_8
private theorem number_10 : L 10 = 123 :=
  nextLucas 8 number_8 number_9
private theorem number_11 : L 11 = 199 :=
  nextLucas 9 number_9 number_10
private theorem number_12 : L 12 = 322 :=
  nextLucas 10 number_10 number_11
private theorem number_13 : L 13 = 521 :=
  nextLucas 11 number_11 number_12
private theorem number_14 : L 14 = 843 :=
  nextLucas 12 number_12 number_13
private theorem number_15 : L 15 = 1364 :=
  nextLucas 13 number_13 number_14
private theorem number_16 : L 16 = 2207 :=
  nextLucas 14 number_14 number_15
private theorem number_17 : L 17 = 3571 :=
  nextLucas 15 number_15 number_16
private theorem number_18 : L 18 = 5778 :=
  nextLucas 16 number_16 number_17
private theorem number_19 : L 19 = 9349 :=
  nextLucas 17 number_17 number_18
private theorem number_20 : L 20 = 15127 :=
  nextLucas 18 number_18 number_19
private theorem number_21 : L 21 = 24476 :=
  nextLucas 19 number_19 number_20
private theorem number_22 : L 22 = 39603 :=
  nextLucas 20 number_20 number_21
private theorem number_23 : L 23 = 64079 :=
  nextLucas 21 number_21 number_22
private theorem number_24 : L 24 = 103682 :=
  nextLucas 22 number_22 number_23
private theorem number_25 : L 25 = 167761 :=
  nextLucas 23 number_23 number_24
private theorem number_26 : L 26 = 271443 :=
  nextLucas 24 number_24 number_25
private theorem number_27 : L 27 = 439204 :=
  nextLucas 25 number_25 number_26
private theorem number_28 : L 28 = 710647 :=
  nextLucas 26 number_26 number_27
private theorem number_29 : L 29 = 1149851 :=
  nextLucas 27 number_27 number_28
private theorem number_30 : L 30 = 1860498 :=
  nextLucas 28 number_28 number_29
private theorem number_31 : L 31 = 3010349 :=
  nextLucas 29 number_29 number_30
private theorem number_32 : L 32 = 4870847 :=
  nextLucas 30 number_30 number_31
private theorem number_33 : L 33 = 7881196 :=
  nextLucas 31 number_31 number_32
private theorem number_34 : L 34 = 12752043 :=
  nextLucas 32 number_32 number_33
private theorem number_35 : L 35 = 20633239 :=
  nextLucas 33 number_33 number_34
private theorem number_36 : L 36 = 33385282 :=
  nextLucas 34 number_34 number_35
private theorem number_37 : L 37 = 54018521 :=
  nextLucas 35 number_35 number_36
private theorem number_38 : L 38 = 87403803 :=
  nextLucas 36 number_36 number_37
private theorem number_39 : L 39 = 141422324 :=
  nextLucas 37 number_37 number_38
private theorem number_40 : L 40 = 228826127 :=
  nextLucas 38 number_38 number_39
private theorem number_41 : L 41 = 370248451 :=
  nextLucas 39 number_39 number_40
private theorem number_42 : L 42 = 599074578 :=
  nextLucas 40 number_40 number_41
private theorem number_43 : L 43 = 969323029 :=
  nextLucas 41 number_41 number_42
private theorem number_44 : L 44 = 1568397607 :=
  nextLucas 42 number_42 number_43
private theorem number_45 : L 45 = 2537720636 :=
  nextLucas 43 number_43 number_44
private theorem number_46 : L 46 = 4106118243 :=
  nextLucas 44 number_44 number_45
private theorem number_47 : L 47 = 6643838879 :=
  nextLucas 45 number_45 number_46
private theorem number_48 : L 48 = 10749957122 :=
  nextLucas 46 number_46 number_47
private theorem number_49 : L 49 = 17393796001 :=
  nextLucas 47 number_47 number_48
private theorem number_50 : L 50 = 28143753123 :=
  nextLucas 48 number_48 number_49
private theorem number_51 : L 51 = 45537549124 :=
  nextLucas 49 number_49 number_50
private theorem number_52 : L 52 = 73681302247 :=
  nextLucas 50 number_50 number_51
private theorem number_53 : L 53 = 119218851371 :=
  nextLucas 51 number_51 number_52
private theorem number_54 : L 54 = 192900153618 :=
  nextLucas 52 number_52 number_53
private theorem number_55 : L 55 = 312119004989 :=
  nextLucas 53 number_53 number_54
private theorem number_56 : L 56 = 505019158607 :=
  nextLucas 54 number_54 number_55
private theorem number_57 : L 57 = 817138163596 :=
  nextLucas 55 number_55 number_56
private theorem number_58 : L 58 = 1322157322203 :=
  nextLucas 56 number_56 number_57
private theorem number_59 : L 59 = 2139295485799 :=
  nextLucas 57 number_57 number_58
private theorem number_60 : L 60 = 3461452808002 :=
  nextLucas 58 number_58 number_59
private theorem number_61 : L 61 = 5600748293801 :=
  nextLucas 59 number_59 number_60
private theorem number_62 : L 62 = 9062201101803 :=
  nextLucas 60 number_60 number_61
private theorem number_63 : L 63 = 14662949395604 :=
  nextLucas 61 number_61 number_62
private theorem number_64 : L 64 = 23725150497407 :=
  nextLucas 62 number_62 number_63
private theorem number_65 : L 65 = 38388099893011 :=
  nextLucas 63 number_63 number_64
private theorem number_66 : L 66 = 62113250390418 :=
  nextLucas 64 number_64 number_65
private theorem number_67 : L 67 = 100501350283429 :=
  nextLucas 65 number_65 number_66
private theorem number_68 : L 68 = 162614600673847 :=
  nextLucas 66 number_66 number_67
private theorem number_69 : L 69 = 263115950957276 :=
  nextLucas 67 number_67 number_68
private theorem number_70 : L 70 = 425730551631123 :=
  nextLucas 68 number_68 number_69
private theorem number_71 : L 71 = 688846502588399 :=
  nextLucas 69 number_69 number_70
private theorem number_72 : L 72 = 1114577054219522 :=
  nextLucas 70 number_70 number_71
private theorem number_73 : L 73 = 1803423556807921 :=
  nextLucas 71 number_71 number_72
private theorem number_74 : L 74 = 2918000611027443 :=
  nextLucas 72 number_72 number_73
private theorem number_75 : L 75 = 4721424167835364 :=
  nextLucas 73 number_73 number_74
private theorem number_76 : L 76 = 7639424778862807 :=
  nextLucas 74 number_74 number_75
private theorem number_77 : L 77 = 12360848946698171 :=
  nextLucas 75 number_75 number_76
private theorem number_78 : L 78 = 20000273725560978 :=
  nextLucas 76 number_76 number_77
private theorem number_79 : L 79 = 32361122672259149 :=
  nextLucas 77 number_77 number_78
private theorem number_80 : L 80 = 52361396397820127 :=
  nextLucas 78 number_78 number_79
private theorem number_81 : L 81 = 84722519070079276 :=
  nextLucas 79 number_79 number_80
private theorem number_82 : L 82 = 137083915467899403 :=
  nextLucas 80 number_80 number_81
private theorem number_83 : L 83 = 221806434537978679 :=
  nextLucas 81 number_81 number_82
private theorem number_84 : L 84 = 358890350005878082 :=
  nextLucas 82 number_82 number_83
private theorem number_85 : L 85 = 580696784543856761 :=
  nextLucas 83 number_83 number_84
private theorem number_86 : L 86 = 939587134549734843 :=
  nextLucas 84 number_84 number_85
private theorem number_87 : L 87 = 1520283919093591604 :=
  nextLucas 85 number_85 number_86
private theorem number_88 : L 88 = 2459871053643326447 :=
  nextLucas 86 number_86 number_87
private theorem number_89 : L 89 = 3980154972736918051 :=
  nextLucas 87 number_87 number_88
private theorem number_90 : L 90 = 6440026026380244498 :=
  nextLucas 88 number_88 number_89
private theorem number_91 : L 91 = 10420180999117162549 :=
  nextLucas 89 number_89 number_90
private theorem number_92 : L 92 = 16860207025497407047 :=
  nextLucas 90 number_90 number_91
private theorem number_93 : L 93 = 27280388024614569596 :=
  nextLucas 91 number_91 number_92
private theorem number_94 : L 94 = 44140595050111976643 :=
  nextLucas 92 number_92 number_93
private theorem number_95 : L 95 = 71420983074726546239 :=
  nextLucas 93 number_93 number_94
private theorem number_96 : L 96 = 115561578124838522882 :=
  nextLucas 94 number_94 number_95
private theorem number_97 : L 97 = 186982561199565069121 :=
  nextLucas 95 number_95 number_96
private theorem number_98 : L 98 = 302544139324403592003 :=
  nextLucas 96 number_96 number_97
private theorem number_99 : L 99 = 489526700523968661124 :=
  nextLucas 97 number_97 number_98
private theorem number_100 : L 100 = 792070839848372253127 :=
  nextLucas 98 number_98 number_99
private theorem number_101 : L 101 = 1281597540372340914251 :=
  nextLucas 99 number_99 number_100
private theorem number_102 : L 102 = 2073668380220713167378 :=
  nextLucas 100 number_100 number_101
private theorem number_103 : L 103 = 3355265920593054081629 :=
  nextLucas 101 number_101 number_102
private theorem number_104 : L 104 = 5428934300813767249007 :=
  nextLucas 102 number_102 number_103
private theorem number_105 : L 105 = 8784200221406821330636 :=
  nextLucas 103 number_103 number_104
private theorem number_106 : L 106 = 14213134522220588579643 :=
  nextLucas 104 number_104 number_105
private theorem number_107 : L 107 = 22997334743627409910279 :=
  nextLucas 105 number_105 number_106
private theorem number_108 : L 108 = 37210469265847998489922 :=
  nextLucas 106 number_106 number_107
private theorem number_109 : L 109 = 60207804009475408400201 :=
  nextLucas 107 number_107 number_108
private theorem number_110 : L 110 = 97418273275323406890123 :=
  nextLucas 108 number_108 number_109
private theorem number_111 : L 111 = 157626077284798815290324 :=
  nextLucas 109 number_109 number_110
private theorem number_112 : L 112 = 255044350560122222180447 :=
  nextLucas 110 number_110 number_111
private theorem number_113 : L 113 = 412670427844921037470771 :=
  nextLucas 111 number_111 number_112
private theorem number_114 : L 114 = 667714778405043259651218 :=
  nextLucas 112 number_112 number_113
private theorem number_115 : L 115 = 1080385206249964297121989 :=
  nextLucas 113 number_113 number_114
private theorem number_116 : L 116 = 1748099984655007556773207 :=
  nextLucas 114 number_114 number_115
private theorem number_117 : L 117 = 2828485190904971853895196 :=
  nextLucas 115 number_115 number_116
private theorem number_118 : L 118 = 4576585175559979410668403 :=
  nextLucas 116 number_116 number_117
private theorem number_119 : L 119 = 7405070366464951264563599 :=
  nextLucas 117 number_117 number_118
private theorem number_120 : L 120 = 11981655542024930675232002 :=
  nextLucas 118 number_118 number_119
private theorem number_121 : L 121 = 19386725908489881939795601 :=
  nextLucas 119 number_119 number_120
private theorem number_122 : L 122 = 31368381450514812615027603 :=
  nextLucas 120 number_120 number_121
private theorem number_123 : L 123 = 50755107359004694554823204 :=
  nextLucas 121 number_121 number_122
private theorem number_124 : L 124 = 82123488809519507169850807 :=
  nextLucas 122 number_122 number_123
private theorem number_125 : L 125 = 132878596168524201724674011 :=
  nextLucas 123 number_123 number_124
private theorem number_126 : L 126 = 215002084978043708894524818 :=
  nextLucas 124 number_124 number_125
private theorem number_127 : L 127 = 347880681146567910619198829 :=
  nextLucas 125 number_125 number_126
private theorem number_128 : L 128 = 562882766124611619513723647 :=
  nextLucas 126 number_126 number_127
private theorem number_129 : L 129 = 910763447271179530132922476 :=
  nextLucas 127 number_127 number_128
private theorem number_130 : L 130 = 1473646213395791149646646123 :=
  nextLucas 128 number_128 number_129
private theorem number_131 : L 131 = 2384409660666970679779568599 :=
  nextLucas 129 number_129 number_130
private theorem number_132 : L 132 = 3858055874062761829426214722 :=
  nextLucas 130 number_130 number_131
private theorem number_133 : L 133 = 6242465534729732509205783321 :=
  nextLucas 131 number_131 number_132
private theorem number_134 : L 134 = 10100521408792494338631998043 :=
  nextLucas 132 number_132 number_133
private theorem number_135 : L 135 = 16342986943522226847837781364 :=
  nextLucas 133 number_133 number_134
private theorem number_136 : L 136 = 26443508352314721186469779407 :=
  nextLucas 134 number_134 number_135
private theorem number_137 : L 137 = 42786495295836948034307560771 :=
  nextLucas 135 number_135 number_136
private theorem number_138 : L 138 = 69230003648151669220777340178 :=
  nextLucas 136 number_136 number_137
private theorem number_139 : L 139 = 112016498943988617255084900949 :=
  nextLucas 137 number_137 number_138
private theorem number_140 : L 140 = 181246502592140286475862241127 :=
  nextLucas 138 number_138 number_139
private theorem number_141 : L 141 = 293263001536128903730947142076 :=
  nextLucas 139 number_139 number_140
private theorem number_142 : L 142 = 474509504128269190206809383203 :=
  nextLucas 140 number_140 number_141
private theorem number_143 : L 143 = 767772505664398093937756525279 :=
  nextLucas 141 number_141 number_142
private theorem number_144 : L 144 = 1242282009792667284144565908482 :=
  nextLucas 142 number_142 number_143
private theorem number_145 : L 145 = 2010054515457065378082322433761 :=
  nextLucas 143 number_143 number_144
private theorem number_146 : L 146 = 3252336525249732662226888342243 :=
  nextLucas 144 number_144 number_145
private theorem number_147 : L 147 = 5262391040706798040309210776004 :=
  nextLucas 145 number_145 number_146
private theorem number_148 : L 148 = 8514727565956530702536099118247 :=
  nextLucas 146 number_146 number_147
private theorem number_149 : L 149 = 13777118606663328742845309894251 :=
  nextLucas 147 number_147 number_148
private theorem number_150 : L 150 = 22291846172619859445381409012498 :=
  nextLucas 148 number_148 number_149
private theorem number_151 : L 151 = 36068964779283188188226718906749 :=
  nextLucas 149 number_149 number_150
private theorem number_152 : L 152 = 58360810951903047633608127919247 :=
  nextLucas 150 number_150 number_151
private theorem number_153 : L 153 = 94429775731186235821834846825996 :=
  nextLucas 151 number_151 number_152
private theorem number_154 : L 154 = 152790586683089283455442974745243 :=
  nextLucas 152 number_152 number_153
private theorem number_155 : L 155 = 247220362414275519277277821571239 :=
  nextLucas 153 number_153 number_154
private theorem number_156 : L 156 = 400010949097364802732720796316482 :=
  nextLucas 154 number_154 number_155
private theorem number_157 : L 157 = 647231311511640322009998617887721 :=
  nextLucas 155 number_155 number_156
private theorem number_158 : L 158 = 1047242260609005124742719414204203 :=
  nextLucas 156 number_156 number_157
private theorem number_159 : L 159 = 1694473572120645446752718032091924 :=
  nextLucas 157 number_157 number_158
private theorem number_160 : L 160 = 2741715832729650571495437446296127 :=
  nextLucas 158 number_158 number_159
private theorem number_161 : L 161 = 4436189404850296018248155478388051 :=
  nextLucas 159 number_159 number_160
private theorem number_162 : L 162 = 7177905237579946589743592924684178 :=
  nextLucas 160 number_160 number_161
private theorem number_163 : L 163 = 11614094642430242607991748403072229 :=
  nextLucas 161 number_161 number_162
private theorem number_164 : L 164 = 18791999880010189197735341327756407 :=
  nextLucas 162 number_162 number_163
private theorem number_165 : L 165 = 30406094522440431805727089730828636 :=
  nextLucas 163 number_163 number_164
private theorem number_166 : L 166 = 49198094402450621003462431058585043 :=
  nextLucas 164 number_164 number_165
private theorem number_167 : L 167 = 79604188924891052809189520789413679 :=
  nextLucas 165 number_165 number_166
private theorem number_168 : L 168 = 128802283327341673812651951847998722 :=
  nextLucas 166 number_166 number_167
private theorem number_169 : L 169 = 208406472252232726621841472637412401 :=
  nextLucas 167 number_167 number_168
private theorem number_170 : L 170 = 337208755579574400434493424485411123 :=
  nextLucas 168 number_168 number_169
private theorem number_171 : L 171 = 545615227831807127056334897122823524 :=
  nextLucas 169 number_169 number_170
private theorem number_172 : L 172 = 882823983411381527490828321608234647 :=
  nextLucas 170 number_170 number_171
private theorem number_173 : L 173 = 1428439211243188654547163218731058171 :=
  nextLucas 171 number_171 number_172
private theorem number_174 : L 174 = 2311263194654570182037991540339292818 :=
  nextLucas 172 number_172 number_173
private theorem number_175 : L 175 = 3739702405897758836585154759070350989 :=
  nextLucas 173 number_173 number_174
private theorem number_176 : L 176 = 6050965600552329018623146299409643807 :=
  nextLucas 174 number_174 number_175
private theorem number_177 : L 177 = 9790668006450087855208301058479994796 :=
  nextLucas 175 number_175 number_176
private theorem number_178 : L 178 = 15841633607002416873831447357889638603 :=
  nextLucas 176 number_176 number_177
private theorem number_179 : L 179 = 25632301613452504729039748416369633399 :=
  nextLucas 177 number_177 number_178
private theorem number_180 : L 180 = 41473935220454921602871195774259272002 :=
  nextLucas 178 number_178 number_179
private theorem number_181 : L 181 = 67106236833907426331910944190628905401 :=
  nextLucas 179 number_179 number_180
private theorem number_182 : L 182 = 108580172054362347934782139964888177403 :=
  nextLucas 180 number_180 number_181
private theorem number_183 : L 183 = 175686408888269774266693084155517082804 :=
  nextLucas 181 number_181 number_182
private theorem number_184 : L 184 = 284266580942632122201475224120405260207 :=
  nextLucas 182 number_182 number_183
private theorem number_185 : L 185 = 459952989830901896468168308275922343011 :=
  nextLucas 183 number_183 number_184
private theorem number_186 : L 186 = 744219570773534018669643532396327603218 :=
  nextLucas 184 number_184 number_185
private theorem number_187 : L 187 = 1204172560604435915137811840672249946229 :=
  nextLucas 185 number_185 number_186
private theorem number_188 : L 188 = 1948392131377969933807455373068577549447 :=
  nextLucas 186 number_186 number_187
private theorem number_189 : L 189 = 3152564691982405848945267213740827495676 :=
  nextLucas 187 number_187 number_188
private theorem number_190 : L 190 = 5100956823360375782752722586809405045123 :=
  nextLucas 188 number_188 number_189
private theorem number_191 : L 191 = 8253521515342781631697989800550232540799 :=
  nextLucas 189 number_189 number_190
private theorem number_192 : L 192 = 13354478338703157414450712387359637585922 :=
  nextLucas 190 number_190 number_191
private theorem number_193 : L 193 = 21607999854045939046148702187909870126721 :=
  nextLucas 191 number_191 number_192
private theorem number_194 : L 194 = 34962478192749096460599414575269507712643 :=
  nextLucas 192 number_192 number_193
private theorem number_195 : L 195 = 56570478046795035506748116763179377839364 :=
  nextLucas 193 number_193 number_194
private theorem number_196 : L 196 = 91532956239544131967347531338448885552007 :=
  nextLucas 194 number_194 number_195
private theorem number_197 : L 197 = 148103434286339167474095648101628263391371 :=
  nextLucas 195 number_195 number_196
private theorem number_198 : L 198 = 239636390525883299441443179440077148943378 :=
  nextLucas 196 number_196 number_197
private theorem number_199 : L 199 = 387739824812222466915538827541705412334749 :=
  nextLucas 197 number_197 number_198
private theorem number_200 : L 200 = 627376215338105766356982006981782561278127 :=
  nextLucas 198 number_198 number_199
private theorem number_201 : L 201 = 1015116040150328233272520834523487973612876 :=
  nextLucas 199 number_199 number_200
private theorem number_202 : L 202 = 1642492255488433999629502841505270534891003 :=
  nextLucas 200 number_200 number_201
private theorem number_203 : L 203 = 2657608295638762232902023676028758508503879 :=
  nextLucas 201 number_201 number_202
private theorem number_204 : L 204 = 4300100551127196232531526517534029043394882 :=
  nextLucas 202 number_202 number_203
private theorem number_205 : L 205 = 6957708846765958465433550193562787551898761 :=
  nextLucas 203 number_203 number_204
private theorem number_206 : L 206 = 11257809397893154697965076711096816595293643 :=
  nextLucas 204 number_204 number_205
private theorem number_207 : L 207 = 18215518244659113163398626904659604147192404 :=
  nextLucas 205 number_205 number_206
private theorem number_208 : L 208 = 29473327642552267861363703615756420742486047 :=
  nextLucas 206 number_206 number_207
private theorem number_209 : L 209 = 47688845887211381024762330520416024889678451 :=
  nextLucas 207 number_207 number_208
private theorem number_210 : L 210 = 77162173529763648886126034136172445632164498 :=
  nextLucas 208 number_208 number_209
private theorem number_211 : L 211 = 124851019416975029910888364656588470521842949 :=
  nextLucas 209 number_209 number_210
private theorem number_212 : L 212 = 202013192946738678797014398792760916154007447 :=
  nextLucas 210 number_210 number_211
private theorem number_213 : L 213 = 326864212363713708707902763449349386675850396 :=
  nextLucas 211 number_211 number_212
private theorem number_214 : L 214 = 528877405310452387504917162242110302829857843 :=
  nextLucas 212 number_212 number_213
private theorem number_215 : L 215 = 855741617674166096212819925691459689505708239 :=
  nextLucas 213 number_213 number_214
private theorem number_216 : L 216 = 1384619022984618483717737087933569992335566082 :=
  nextLucas 214 number_214 number_215
private theorem number_217 : L 217 = 2240360640658784579930557013625029681841274321 :=
  nextLucas 215 number_215 number_216
private theorem number_218 : L 218 = 3624979663643403063648294101558599674176840403 :=
  nextLucas 216 number_216 number_217
private theorem number_219 : L 219 = 5865340304302187643578851115183629356018114724 :=
  nextLucas 217 number_217 number_218
private theorem number_220 : L 220 = 9490319967945590707227145216742229030194955127 :=
  nextLucas 218 number_218 number_219
private theorem number_221 : L 221 = 15355660272247778350805996331925858386213069851 :=
  nextLucas 219 number_219 number_220
private theorem number_222 : L 222 = 24845980240193369058033141548668087416408024978 :=
  nextLucas 220 number_220 number_221
private theorem number_223 : L 223 = 40201640512441147408839137880593945802621094829 :=
  nextLucas 221 number_221 number_222
private theorem number_224 : L 224 = 65047620752634516466872279429262033219029119807 :=
  nextLucas 222 number_222 number_223
private theorem number_225 : L 225 = 105249261265075663875711417309855979021650214636 :=
  nextLucas 223 number_223 number_224
private theorem number_226 : L 226 = 170296882017710180342583696739118012240679334443 :=
  nextLucas 224 number_224 number_225
private theorem number_227 : L 227 = 275546143282785844218295114048973991262329549079 :=
  nextLucas 225 number_225 number_226
private theorem number_228 : L 228 = 445843025300496024560878810788092003503008883522 :=
  nextLucas 226 number_226 number_227
private theorem number_229 : L 229 = 721389168583281868779173924837065994765338432601 :=
  nextLucas 227 number_227 number_228
private theorem number_230 : L 230 = 1167232193883777893340052735625157998268347316123 :=
  nextLucas 228 number_228 number_229
private theorem number_231 : L 231 = 1888621362467059762119226660462223993033685748724 :=
  nextLucas 229 number_229 number_230
private theorem number_232 : L 232 = 3055853556350837655459279396087381991302033064847 :=
  nextLucas 230 number_230 number_231
private theorem number_233 : L 233 = 4944474918817897417578506056549605984335718813571 :=
  nextLucas 231 number_231 number_232
private theorem number_234 : L 234 = 8000328475168735073037785452636987975637751878418 :=
  nextLucas 232 number_232 number_233
private theorem number_235 : L 235 = 12944803393986632490616291509186593959973470691989 :=
  nextLucas 233 number_233 number_234
private theorem number_236 : L 236 = 20945131869155367563654076961823581935611222570407 :=
  nextLucas 234 number_234 number_235
private theorem number_237 : L 237 = 33889935263142000054270368471010175895584693262396 :=
  nextLucas 235 number_235 number_236
private theorem number_238 : L 238 = 54835067132297367617924445432833757831195915832803 :=
  nextLucas 236 number_236 number_237
private theorem number_239 : L 239 = 88725002395439367672194813903843933726780609095199 :=
  nextLucas 237 number_237 number_238
private theorem number_240 : L 240 = 143560069527736735290119259336677691557976524928002 :=
  nextLucas 238 number_238 number_239
private theorem number_241 : L 241 = 232285071923176102962314073240521625284757134023201 :=
  nextLucas 239 number_239 number_240
private theorem number_242 : L 242 = 375845141450912838252433332577199316842733658951203 :=
  nextLucas 240 number_240 number_241
private theorem number_243 : L 243 = 608130213374088941214747405817720942127490792974404 :=
  nextLucas 241 number_241 number_242
private theorem number_244 : L 244 = 983975354825001779467180738394920258970224451925607 :=
  nextLucas 242 number_242 number_243
private theorem number_245 : L 245 = 1592105568199090720681928144212641201097715244900011 :=
  nextLucas 243 number_243 number_244
private theorem number_246 : L 246 = 2576080923024092500149108882607561460067939696825618 :=
  nextLucas 244 number_244 number_245
private theorem number_247 : L 247 = 4168186491223183220831037026820202661165654941725629 :=
  nextLucas 245 number_245 number_246
private theorem number_248 : L 248 = 6744267414247275720980145909427764121233594638551247 :=
  nextLucas 246 number_246 number_247
private theorem number_249 : L 249 = 10912453905470458941811182936247966782399249580276876 :=
  nextLucas 247 number_247 number_248
private theorem number_250 : L 250 = 17656721319717734662791328845675730903632844218828123 :=
  nextLucas 248 number_248 number_249
private theorem number_251 : L 251 = 28569175225188193604602511781923697686032093799104999 :=
  nextLucas 249 number_249 number_250
private theorem number_252 : L 252 = 46225896544905928267393840627599428589664938017933122 :=
  nextLucas 250 number_250 number_251
private theorem number_253 : L 253 = 74795071770094121871996352409523126275697031817038121 :=
  nextLucas 251 number_251 number_252
private theorem number_254 : L 254 = 121020968315000050139390193037122554865361969834971243 :=
  nextLucas 252 number_252 number_253
private theorem number_255 : L 255 = 195816040085094172011386545446645681141059001652009364 :=
  nextLucas 253 number_253 number_254
private theorem number_256 : L 256 = 316837008400094222150776738483768236006420971486980607 :=
  nextLucas 254 number_254 number_255
private theorem number_257 : L 257 = 512653048485188394162163283930413917147479973138989971 :=
  nextLucas 255 number_255 number_256
private theorem number_258 : L 258 = 829490056885282616312940022414182153153900944625970578 :=
  nextLucas 256 number_256 number_257
private theorem number_259 : L 259 = 1342143105370471010475103306344596070301380917764960549 :=
  nextLucas 257 number_257 number_258
private theorem number_260 : L 260 = 2171633162255753626788043328758778223455281862390931127 :=
  nextLucas 258 number_258 number_259
private theorem number_261 : L 261 = 3513776267626224637263146635103374293756662780155891676 :=
  nextLucas 259 number_259 number_260
private theorem number_262 : L 262 = 5685409429881978264051189963862152517211944642546822803 :=
  nextLucas 260 number_260 number_261
private theorem number_263 : L 263 = 9199185697508202901314336598965526810968607422702714479 :=
  nextLucas 261 number_261 number_262
private theorem number_264 : L 264 = 14884595127390181165365526562827679328180552065249537282 :=
  nextLucas 262 number_262 number_263
private theorem number_265 : L 265 = 24083780824898384066679863161793206139149159487952251761 :=
  nextLucas 263 number_263 number_264
private theorem number_266 : L 266 = 38968375952288565232045389724620885467329711553201789043 :=
  nextLucas 264 number_264 number_265
private theorem number_267 : L 267 = 63052156777186949298725252886414091606478871041154040804 :=
  nextLucas 265 number_265 number_266
private theorem number_268 : L 268 = 102020532729475514530770642611034977073808582594355829847 :=
  nextLucas 266 number_266 number_267
private theorem number_269 : L 269 = 165072689506662463829495895497449068680287453635509870651 :=
  nextLucas 267 number_267 number_268
private theorem number_270 : L 270 = 267093222236137978360266538108484045754096036229865700498 :=
  nextLucas 268 number_268 number_269
private theorem number_271 : L 271 = 432165911742800442189762433605933114434383489865375571149 :=
  nextLucas 269 number_269 number_270
private theorem number_272 : L 272 = 699259133978938420550028971714417160188479526095241271647 :=
  nextLucas 270 number_270 number_271
private theorem number_273 : L 273 = 1131425045721738862739791405320350274622863015960616842796 :=
  nextLucas 271 number_271 number_272
private theorem number_274 : L 274 = 1830684179700677283289820377034767434811342542055858114443 :=
  nextLucas 272 number_272 number_273
private theorem number_275 : L 275 = 2962109225422416146029611782355117709434205558016474957239 :=
  nextLucas 273 number_273 number_274
private theorem number_276 : L 276 = 4792793405123093429319432159389885144245548100072333071682 :=
  nextLucas 274 number_274 number_275
private theorem number_277 : L 277 = 7754902630545509575349043941745002853679753658088808028921 :=
  nextLucas 275 number_275 number_276
private theorem number_278 : L 278 = 12547696035668603004668476101134887997925301758161141100603 :=
  nextLucas 276 number_276 number_277
private theorem number_279 : L 279 = 20302598666214112580017520042879890851605055416249949129524 :=
  nextLucas 277 number_277 number_278
private theorem number_280 : L 280 = 32850294701882715584685996144014778849530357174411090230127 :=
  nextLucas 278 number_278 number_279
private theorem number_281 : L 281 = 53152893368096828164703516186894669701135412590661039359651 :=
  nextLucas 279 number_279 number_280
private theorem number_282 : L 282 = 86003188069979543749389512330909448550665769765072129589778 :=
  nextLucas 280 number_280 number_281
private theorem number_283 : L 283 = 139156081438076371914093028517804118251801182355733168949429 :=
  nextLucas 281 number_281 number_282
private theorem number_284 : L 284 = 225159269508055915663482540848713566802466952120805298539207 :=
  nextLucas 282 number_282 number_283
private theorem number_285 : L 285 = 364315350946132287577575569366517685054268134476538467488636 :=
  nextLucas 283 number_283 number_284
private theorem number_286 : L 286 = 589474620454188203241058110215231251856735086597343766027843 :=
  nextLucas 284 number_284 number_285
private theorem number_287 : L 287 = 953789971400320490818633679581748936911003221073882233516479 :=
  nextLucas 285 number_285 number_286
private theorem number_288 : L 288 = 1543264591854508694059691789796980188767738307671225999544322 :=
  nextLucas 286 number_286 number_287
private theorem number_289 : L 289 = 2497054563254829184878325469378729125678741528745108233060801 :=
  nextLucas 287 number_287 number_288
private theorem number_290 : L 290 = 4040319155109337878938017259175709314446479836416334232605123 :=
  nextLucas 288 number_288 number_289
private theorem number_291 : L 291 = 6537373718364167063816342728554438440125221365161442465665924 :=
  nextLucas 289 number_289 number_290
private theorem number_292 : L 292 = 10577692873473504942754359987730147754571701201577776698271047 :=
  nextLucas 290 number_290 number_291
private theorem number_293 : L 293 = 17115066591837672006570702716284586194696922566739219163936971 :=
  nextLucas 291 number_291 number_292
private theorem number_294 : L 294 = 27692759465311176949325062704014733949268623768316995862208018 :=
  nextLucas 292 number_292 number_293
private theorem number_295 : L 295 = 44807826057148848955895765420299320143965546335056215026144989 :=
  nextLucas 293 number_293 number_294
private theorem number_296 : L 296 = 72500585522460025905220828124314054093234170103373210888353007 :=
  nextLucas 294 number_294 number_295
private theorem number_297 : L 297 = 117308411579608874861116593544613374237199716438429425914497996 :=
  nextLucas 295 number_295 number_296
private theorem number_298 : L 298 = 189808997102068900766337421668927428330433886541802636802851003 :=
  nextLucas 296 number_296 number_297
private theorem number_299 : L 299 = 307117408681677775627454015213540802567633602980232062717348999 :=
  nextLucas 297 number_297 number_298
private theorem number_300 : L 300 = 496926405783746676393791436882468230898067489522034699520200002 :=
  nextLucas 298 number_298 number_299
private theorem number_301 : L 301 = 804043814465424452021245452096009033465701092502266762237549001 :=
  nextLucas 299 number_299 number_300
private theorem number_302 : L 302 = 1300970220249171128415036888978477264363768582024301461757749003 :=
  nextLucas 300 number_300 number_301
private theorem number_303 : L 303 = 2105014034714595580436282341074486297829469674526568223995298004 :=
  nextLucas 301 number_301 number_302
private theorem number_304 : L 304 = 3405984254963766708851319230052963562193238256550869685753047007 :=
  nextLucas 302 number_302 number_303
private theorem number_305 : L 305 = 5510998289678362289287601571127449860022707931077437909748345011 :=
  nextLucas 303 number_303 number_304
private theorem number_306 : L 306 = 8916982544642128998138920801180413422215946187628307595501392018 :=
  nextLucas 304 number_304 number_305
private theorem number_307 : L 307 = 14427980834320491287426522372307863282238654118705745505249737029 :=
  nextLucas 305 number_305 number_306
private theorem number_308 : L 308 = 23344963378962620285565443173488276704454600306334053100751129047 :=
  nextLucas 306 number_306 number_307
private theorem number_309 : L 309 = 37772944213283111572991965545796139986693254425039798606000866076 :=
  nextLucas 307 number_307 number_308
private theorem number_310 : L 310 = 61117907592245731858557408719284416691147854731373851706751995123 :=
  nextLucas 308 number_308 number_309
private theorem number_311 : L 311 = 98890851805528843431549374265080556677841109156413650312752861199 :=
  nextLucas 309 number_309 number_310
private theorem number_312 : L 312 = 160008759397774575290106782984364973368988963887787502019504856322 :=
  nextLucas 310 number_310 number_311
private theorem number_313 : L 313 = 258899611203303418721656157249445530046830073044201152332257717521 :=
  nextLucas 311 number_311 number_312
private theorem number_314 : L 314 = 418908370601077994011762940233810503415819036931988654351762573843 :=
  nextLucas 312 number_312 number_313
private theorem number_315 : L 315 = 677807981804381412733419097483256033462649109976189806684020291364 :=
  nextLucas 313 number_313 number_314
private theorem number_316 : L 316 = 1096716352405459406745182037717066536878468146908178461035782865207 :=
  nextLucas 314 number_314 number_315
private theorem number_317 : L 317 = 1774524334209840819478601135200322570341117256884368267719803156571 :=
  nextLucas 315 number_315 number_316
private theorem number_318 : L 318 = 2871240686615300226223783172917389107219585403792546728755586021778 :=
  nextLucas 316 number_316 number_317
private theorem number_319 : L 319 = 4645765020825141045702384308117711677560702660676914996475389178349 :=
  nextLucas 317 number_317 number_318
private theorem number_320 : L 320 = 7517005707440441271926167481035100784780288064469461725230975200127 :=
  nextLucas 318 number_318 number_319
private theorem number_321 : L 321 = 12162770728265582317628551789152812462340990725146376721706364378476 :=
  nextLucas 319 number_319 number_320
private theorem number_322 : L 322 = 19679776435706023589554719270187913247121278789615838446937339578603 :=
  nextLucas 320 number_320 number_321
private theorem number_323 : L 323 = 31842547163971605907183271059340725709462269514762215168643703957079 :=
  nextLucas 321 number_321 number_322
private theorem number_324 : L 324 = 51522323599677629496737990329528638956583548304378053615581043535682 :=
  nextLucas 322 number_322 number_323
private theorem number_325 : L 325 = 83364870763649235403921261388869364666045817819140268784224747492761 :=
  nextLucas 323 number_323 number_324
private theorem number_326 : L 326 = 134887194363326864900659251718398003622629366123518322399805791028443 :=
  nextLucas 324 number_324 number_325
private theorem number_327 : L 327 = 218252065126976100304580513107267368288675183942658591184030538521204 :=
  nextLucas 325 number_325 number_326
private theorem number_328 : L 328 = 353139259490302965205239764825665371911304550066176913583836329549647 :=
  nextLucas 326 number_326 number_327
private theorem number_329 : L 329 = 571391324617279065509820277932932740199979734008835504767866868070851 :=
  nextLucas 327 number_327 number_328
private theorem number_330 : L 330 = 924530584107582030715060042758598112111284284075012418351703197620498 :=
  nextLucas 328 number_328 number_329
private theorem number_331 : L 331 = 1495921908724861096224880320691530852311264018083847923119570065691349 :=
  nextLucas 329 number_329 number_330
private theorem number_332 : L 332 = 2420452492832443126939940363450128964422548302158860341471273263311847 :=
  nextLucas 330 number_330 number_331
private theorem number_333 : L 333 = 3916374401557304223164820684141659816733812320242708264590843329003196 :=
  nextLucas 331 number_331 number_332
private theorem number_334 : L 334 = 6336826894389747350104761047591788781156360622401568606062116592315043 :=
  nextLucas 332 number_332 number_333
private theorem number_335 : L 335 = 10253201295947051573269581731733448597890172942644276870652959921318239 :=
  nextLucas 333 number_333 number_334
private theorem number_336 : L 336 = 16590028190336798923374342779325237379046533565045845476715076513633282 :=
  nextLucas 334 number_334 number_335
private theorem number_337 : L 337 = 26843229486283850496643924511058685976936706507690122347368036434951521 :=
  nextLucas 335 number_335 number_336
private theorem number_338 : L 338 = 43433257676620649420018267290383923355983240072735967824083112948584803 :=
  nextLucas 336 number_336 number_337
private theorem number_339 : L 339 = 70276487162904499916662191801442609332919946580426090171451149383536324 :=
  nextLucas 337 number_337 number_338
private theorem number_340 : L 340 = 113709744839525149336680459091826532688903186653162057995534262332121127 :=
  nextLucas 338 number_338 number_339
private theorem number_341 : L 341 = 183986232002429649253342650893269142021823133233588148166985411715657451 :=
  nextLucas 339 number_339 number_340
private theorem number_342 : L 342 = 297695976841954798590023109985095674710726319886750206162519674047778578 :=
  nextLucas 340 number_340 number_341
private theorem number_343 : L 343 = 481682208844384447843365760878364816732549453120338354329505085763436029 :=
  nextLucas 341 number_341 number_342
private theorem number_344 : L 344 = 779378185686339246433388870863460491443275773007088560492024759811214607 :=
  nextLucas 342 number_342 number_343
private theorem number_345 : L 345 = 1261060394530723694276754631741825308175825226127426914821529845574650636 :=
  nextLucas 343 number_343 number_344
private theorem number_346 : L 346 = 2040438580217062940710143502605285799619100999134515475313554605385865243 :=
  nextLucas 344 number_344 number_345
private theorem number_347 : L 347 = 3301498974747786634986898134347111107794926225261942390135084450960515879 :=
  nextLucas 345 number_345 number_346
private theorem number_348 : L 348 = 5341937554964849575697041636952396907414027224396457865448639056346381122 :=
  nextLucas 346 number_346 number_347
private theorem number_349 : L 349 = 8643436529712636210683939771299508015208953449658400255583723507306897001 :=
  nextLucas 347 number_347 number_348
private theorem number_350 : L 350 = 13985374084677485786380981408251904922622980674054858121032362563653278123 :=
  nextLucas 348 number_348 number_349
private theorem number_351 : L 351 = 22628810614390121997064921179551412937831934123713258376616086070960175124 :=
  nextLucas 349 number_349 number_350
private theorem number_352 : L 352 = 36614184699067607783445902587803317860454914797768116497648448634613453247 :=
  nextLucas 350 number_350 number_351
private theorem number_353 : L 353 = 59242995313457729780510823767354730798286848921481374874264534705573628371 :=
  nextLucas 351 number_351 number_352
private theorem number_354 : L 354 = 95857180012525337563956726355158048658741763719249491371912983340187081618 :=
  nextLucas 352 number_352 number_353
private theorem number_355 : L 355 = 155100175325983067344467550122512779457028612640730866246177518045760709989 :=
  nextLucas 353 number_353 number_354
private theorem number_356 : L 356 = 250957355338508404908424276477670828115770376359980357618090501385947791607 :=
  nextLucas 354 number_354 number_355
private theorem number_357 : L 357 = 406057530664491472252891826600183607572798989000711223864268019431708501596 :=
  nextLucas 355 number_355 number_356
private theorem number_358 : L 358 = 657014886002999877161316103077854435688569365360691581482358520817656293203 :=
  nextLucas 356 number_356 number_357
private theorem number_359 : L 359 = 1063072416667491349414207929678038043261368354361402805346626540249364794799 :=
  nextLucas 357 number_357 number_358
private theorem number_360 : L 360 = 1720087302670491226575524032755892478949937719722094386828985061067021088002 :=
  nextLucas 358 number_358 number_359
private theorem number_361 : L 361 = 2783159719337982575989731962433930522211306074083497192175611601316385882801 :=
  nextLucas 359 number_359 number_360
private theorem number_362 : L 362 = 4503247022008473802565255995189823001161243793805591579004596662383406970803 :=
  nextLucas 360 number_360 number_361
private theorem number_363 : L 363 = 7286406741346456378554987957623753523372549867889088771180208263699792853604 :=
  nextLucas 361 number_361 number_362
private theorem number_364 : L 364 = 11789653763354930181120243952813576524533793661694680350184804926083199824407 :=
  nextLucas 362 number_362 number_363
private theorem number_365 : L 365 = 19076060504701386559675231910437330047906343529583769121365013189782992678011 :=
  nextLucas 363 number_363 number_364
private theorem number_366 : L 366 = 30865714268056316740795475863250906572440137191278449471549818115866192502418 :=
  nextLucas 364 number_364 number_365
private theorem number_367 : L 367 = 49941774772757703300470707773688236620346480720862218592914831305649185180429 :=
  nextLucas 365 number_365 number_366
private theorem number_368 : L 368 = 80807489040814020041266183636939143192786617912140668064464649421515377682847 :=
  nextLucas 366 number_366 number_367
private theorem number_369 : L 369 = 130749263813571723341736891410627379813133098633002886657379480727164562863276 :=
  nextLucas 367 number_367 number_368
private theorem number_370 : L 370 = 211556752854385743383003075047566523005919716545143554721844130148679940546123 :=
  nextLucas 368 number_368 number_369

-- Witnesses for 2 through 49, in order.
private def rows_01 : List Witness := [
    ⟨1, 1, 2⟩,
    ⟨1, 1, 3⟩,
    ⟨2, 3, 5⟩,
    ⟨1, 1, 5⟩,
    ⟨2, 3, 7⟩,
    ⟨1, 1, 7⟩,
    ⟨4, 7, 11⟩,
    ⟨7, 29, 31⟩,
    ⟨2, 3, 11⟩,
    ⟨1, 1, 11⟩,
    ⟨2, 3, 13⟩,
    ⟨1, 1, 13⟩,
    ⟨4, 7, 17⟩,
    ⟨7, 29, 37⟩,
    ⟨2, 3, 17⟩,
    ⟨1, 1, 17⟩,
    ⟨2, 3, 19⟩,
    ⟨1, 1, 19⟩,
    ⟨4, 7, 23⟩,
    ⟨7, 29, 43⟩,
    ⟨2, 3, 23⟩,
    ⟨1, 1, 23⟩,
    ⟨10, 123, 137⟩,
    ⟨5, 11, 31⟩,
    ⟨4, 7, 29⟩,
    ⟨12, 322, 337⟩,
    ⟨2, 3, 29⟩,
    ⟨1, 1, 29⟩,
    ⟨2, 3, 31⟩,
    ⟨1, 1, 31⟩,
    ⟨8, 47, 71⟩,
    ⟨13, 521, 541⟩,
    ⟨4, 7, 37⟩,
    ⟨5, 11, 41⟩,
    ⟨2, 3, 37⟩,
    ⟨1, 1, 37⟩,
    ⟨4, 7, 41⟩,
    ⟨7, 29, 61⟩,
    ⟨2, 3, 41⟩,
    ⟨1, 1, 41⟩,
    ⟨2, 3, 43⟩,
    ⟨1, 1, 43⟩,
    ⟨4, 7, 47⟩,
    ⟨7, 29, 67⟩,
    ⟨2, 3, 47⟩,
    ⟨1, 1, 47⟩,
    ⟨14, 843, 877⟩,
    ⟨6, 18, 61⟩]

private theorem cert_01 : certifiedRows rows_01 :=
    ⟨⟨number_1, prime_2⟩,
    ⟨⟨number_1, prime_3⟩,
    ⟨⟨number_2, prime_5⟩,
    ⟨⟨number_1, prime_5⟩,
    ⟨⟨number_2, prime_7⟩,
    ⟨⟨number_1, prime_7⟩,
    ⟨⟨number_4, prime_11⟩,
    ⟨⟨number_7, prime_31⟩,
    ⟨⟨number_2, prime_11⟩,
    ⟨⟨number_1, prime_11⟩,
    ⟨⟨number_2, prime_13⟩,
    ⟨⟨number_1, prime_13⟩,
    ⟨⟨number_4, prime_17⟩,
    ⟨⟨number_7, prime_37⟩,
    ⟨⟨number_2, prime_17⟩,
    ⟨⟨number_1, prime_17⟩,
    ⟨⟨number_2, prime_19⟩,
    ⟨⟨number_1, prime_19⟩,
    ⟨⟨number_4, prime_23⟩,
    ⟨⟨number_7, prime_43⟩,
    ⟨⟨number_2, prime_23⟩,
    ⟨⟨number_1, prime_23⟩,
    ⟨⟨number_10, prime_137⟩,
    ⟨⟨number_5, prime_31⟩,
    ⟨⟨number_4, prime_29⟩,
    ⟨⟨number_12, prime_337⟩,
    ⟨⟨number_2, prime_29⟩,
    ⟨⟨number_1, prime_29⟩,
    ⟨⟨number_2, prime_31⟩,
    ⟨⟨number_1, prime_31⟩,
    ⟨⟨number_8, prime_71⟩,
    ⟨⟨number_13, prime_541⟩,
    ⟨⟨number_4, prime_37⟩,
    ⟨⟨number_5, prime_41⟩,
    ⟨⟨number_2, prime_37⟩,
    ⟨⟨number_1, prime_37⟩,
    ⟨⟨number_4, prime_41⟩,
    ⟨⟨number_7, prime_61⟩,
    ⟨⟨number_2, prime_41⟩,
    ⟨⟨number_1, prime_41⟩,
    ⟨⟨number_2, prime_43⟩,
    ⟨⟨number_1, prime_43⟩,
    ⟨⟨number_4, prime_47⟩,
    ⟨⟨number_7, prime_67⟩,
    ⟨⟨number_2, prime_47⟩,
    ⟨⟨number_1, prime_47⟩,
    ⟨⟨number_14, prime_877⟩,
    ⟨⟨number_6, prime_61⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_01 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 49) :
    0 < a n := by
  apply ofRows rows_01 cert_01 2 (by decide) n hlo
  change n < 50
  omega


-- Witnesses for 50 through 97, in order.
private def rows_02 : List Witness := [
    ⟨4, 7, 53⟩,
    ⟨7, 29, 73⟩,
    ⟨2, 3, 53⟩,
    ⟨1, 1, 53⟩,
    ⟨10, 123, 167⟩,
    ⟨5, 11, 61⟩,
    ⟨4, 7, 59⟩,
    ⟨7, 29, 79⟩,
    ⟨2, 3, 59⟩,
    ⟨1, 1, 59⟩,
    ⟨2, 3, 61⟩,
    ⟨1, 1, 61⟩,
    ⟨8, 47, 101⟩,
    ⟨11, 199, 251⟩,
    ⟨4, 7, 67⟩,
    ⟨5, 11, 71⟩,
    ⟨2, 3, 67⟩,
    ⟨1, 1, 67⟩,
    ⟨4, 7, 71⟩,
    ⟨11, 199, 257⟩,
    ⟨2, 3, 71⟩,
    ⟨1, 1, 71⟩,
    ⟨2, 3, 73⟩,
    ⟨1, 1, 73⟩,
    ⟨8, 47, 113⟩,
    ⟨7, 29, 97⟩,
    ⟨4, 7, 79⟩,
    ⟨5, 11, 83⟩,
    ⟨2, 3, 79⟩,
    ⟨1, 1, 79⟩,
    ⟨4, 7, 83⟩,
    ⟨7, 29, 103⟩,
    ⟨2, 3, 83⟩,
    ⟨1, 1, 83⟩,
    ⟨9, 76, 151⟩,
    ⟨6, 18, 97⟩,
    ⟨4, 7, 89⟩,
    ⟨7, 29, 109⟩,
    ⟨2, 3, 89⟩,
    ⟨1, 1, 89⟩,
    ⟨9, 76, 157⟩,
    ⟨5, 11, 97⟩,
    ⟨8, 47, 131⟩,
    ⟨11, 199, 281⟩,
    ⟨4, 7, 97⟩,
    ⟨5, 11, 101⟩,
    ⟨2, 3, 97⟩,
    ⟨1, 1, 97⟩]

private theorem cert_02 : certifiedRows rows_02 :=
    ⟨⟨number_4, prime_53⟩,
    ⟨⟨number_7, prime_73⟩,
    ⟨⟨number_2, prime_53⟩,
    ⟨⟨number_1, prime_53⟩,
    ⟨⟨number_10, prime_167⟩,
    ⟨⟨number_5, prime_61⟩,
    ⟨⟨number_4, prime_59⟩,
    ⟨⟨number_7, prime_79⟩,
    ⟨⟨number_2, prime_59⟩,
    ⟨⟨number_1, prime_59⟩,
    ⟨⟨number_2, prime_61⟩,
    ⟨⟨number_1, prime_61⟩,
    ⟨⟨number_8, prime_101⟩,
    ⟨⟨number_11, prime_251⟩,
    ⟨⟨number_4, prime_67⟩,
    ⟨⟨number_5, prime_71⟩,
    ⟨⟨number_2, prime_67⟩,
    ⟨⟨number_1, prime_67⟩,
    ⟨⟨number_4, prime_71⟩,
    ⟨⟨number_11, prime_257⟩,
    ⟨⟨number_2, prime_71⟩,
    ⟨⟨number_1, prime_71⟩,
    ⟨⟨number_2, prime_73⟩,
    ⟨⟨number_1, prime_73⟩,
    ⟨⟨number_8, prime_113⟩,
    ⟨⟨number_7, prime_97⟩,
    ⟨⟨number_4, prime_79⟩,
    ⟨⟨number_5, prime_83⟩,
    ⟨⟨number_2, prime_79⟩,
    ⟨⟨number_1, prime_79⟩,
    ⟨⟨number_4, prime_83⟩,
    ⟨⟨number_7, prime_103⟩,
    ⟨⟨number_2, prime_83⟩,
    ⟨⟨number_1, prime_83⟩,
    ⟨⟨number_9, prime_151⟩,
    ⟨⟨number_6, prime_97⟩,
    ⟨⟨number_4, prime_89⟩,
    ⟨⟨number_7, prime_109⟩,
    ⟨⟨number_2, prime_89⟩,
    ⟨⟨number_1, prime_89⟩,
    ⟨⟨number_9, prime_157⟩,
    ⟨⟨number_5, prime_97⟩,
    ⟨⟨number_8, prime_131⟩,
    ⟨⟨number_11, prime_281⟩,
    ⟨⟨number_4, prime_97⟩,
    ⟨⟨number_5, prime_101⟩,
    ⟨⟨number_2, prime_97⟩,
    ⟨⟨number_1, prime_97⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_02 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 97) :
    0 < a n := by
  apply ofRows rows_02 cert_02 50 (by decide) n hlo
  change n < 98
  omega


-- Witnesses for 98 through 145, in order.
private def rows_03 : List Witness := [
    ⟨4, 7, 101⟩,
    ⟨12, 322, 409⟩,
    ⟨2, 3, 101⟩,
    ⟨1, 1, 101⟩,
    ⟨2, 3, 103⟩,
    ⟨1, 1, 103⟩,
    ⟨4, 7, 107⟩,
    ⟨7, 29, 127⟩,
    ⟨2, 3, 107⟩,
    ⟨1, 1, 107⟩,
    ⟨2, 3, 109⟩,
    ⟨1, 1, 109⟩,
    ⟨4, 7, 113⟩,
    ⟨12, 322, 421⟩,
    ⟨2, 3, 113⟩,
    ⟨1, 1, 113⟩,
    ⟨9, 76, 181⟩,
    ⟨6, 18, 127⟩,
    ⟨10, 123, 229⟩,
    ⟨7, 29, 139⟩,
    ⟨8, 47, 157⟩,
    ⟨6, 18, 131⟩,
    ⟨10, 123, 233⟩,
    ⟨5, 11, 127⟩,
    ⟨15, 1364, 1471⟩,
    ⟨11, 199, 311⟩,
    ⟨4, 7, 127⟩,
    ⟨5, 11, 131⟩,
    ⟨2, 3, 127⟩,
    ⟨1, 1, 127⟩,
    ⟨4, 7, 131⟩,
    ⟨7, 29, 151⟩,
    ⟨2, 3, 131⟩,
    ⟨1, 1, 131⟩,
    ⟨9, 76, 199⟩,
    ⟨5, 11, 139⟩,
    ⟨4, 7, 137⟩,
    ⟨7, 29, 157⟩,
    ⟨2, 3, 137⟩,
    ⟨1, 1, 137⟩,
    ⟨2, 3, 139⟩,
    ⟨1, 1, 139⟩,
    ⟨8, 47, 179⟩,
    ⟨7, 29, 163⟩,
    ⟨8, 47, 181⟩,
    ⟨5, 11, 149⟩,
    ⟨9, 76, 211⟩,
    ⟨5, 11, 151⟩]

private theorem cert_03 : certifiedRows rows_03 :=
    ⟨⟨number_4, prime_101⟩,
    ⟨⟨number_12, prime_409⟩,
    ⟨⟨number_2, prime_101⟩,
    ⟨⟨number_1, prime_101⟩,
    ⟨⟨number_2, prime_103⟩,
    ⟨⟨number_1, prime_103⟩,
    ⟨⟨number_4, prime_107⟩,
    ⟨⟨number_7, prime_127⟩,
    ⟨⟨number_2, prime_107⟩,
    ⟨⟨number_1, prime_107⟩,
    ⟨⟨number_2, prime_109⟩,
    ⟨⟨number_1, prime_109⟩,
    ⟨⟨number_4, prime_113⟩,
    ⟨⟨number_12, prime_421⟩,
    ⟨⟨number_2, prime_113⟩,
    ⟨⟨number_1, prime_113⟩,
    ⟨⟨number_9, prime_181⟩,
    ⟨⟨number_6, prime_127⟩,
    ⟨⟨number_10, prime_229⟩,
    ⟨⟨number_7, prime_139⟩,
    ⟨⟨number_8, prime_157⟩,
    ⟨⟨number_6, prime_131⟩,
    ⟨⟨number_10, prime_233⟩,
    ⟨⟨number_5, prime_127⟩,
    ⟨⟨number_15, prime_1471⟩,
    ⟨⟨number_11, prime_311⟩,
    ⟨⟨number_4, prime_127⟩,
    ⟨⟨number_5, prime_131⟩,
    ⟨⟨number_2, prime_127⟩,
    ⟨⟨number_1, prime_127⟩,
    ⟨⟨number_4, prime_131⟩,
    ⟨⟨number_7, prime_151⟩,
    ⟨⟨number_2, prime_131⟩,
    ⟨⟨number_1, prime_131⟩,
    ⟨⟨number_9, prime_199⟩,
    ⟨⟨number_5, prime_139⟩,
    ⟨⟨number_4, prime_137⟩,
    ⟨⟨number_7, prime_157⟩,
    ⟨⟨number_2, prime_137⟩,
    ⟨⟨number_1, prime_137⟩,
    ⟨⟨number_2, prime_139⟩,
    ⟨⟨number_1, prime_139⟩,
    ⟨⟨number_8, prime_179⟩,
    ⟨⟨number_7, prime_163⟩,
    ⟨⟨number_8, prime_181⟩,
    ⟨⟨number_5, prime_149⟩,
    ⟨⟨number_9, prime_211⟩,
    ⟨⟨number_5, prime_151⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_03 (n : ℕ) (hlo : 98 ≤ n) (hhi : n ≤ 145) :
    0 < a n := by
  apply ofRows rows_03 cert_03 98 (by decide) n hlo
  change n < 146
  omega


-- Witnesses for 146 through 193, in order.
private def rows_04 : List Witness := [
    ⟨4, 7, 149⟩,
    ⟨12, 322, 457⟩,
    ⟨2, 3, 149⟩,
    ⟨1, 1, 149⟩,
    ⟨2, 3, 151⟩,
    ⟨1, 1, 151⟩,
    ⟨8, 47, 191⟩,
    ⟨12, 322, 463⟩,
    ⟨4, 7, 157⟩,
    ⟨6, 18, 167⟩,
    ⟨2, 3, 157⟩,
    ⟨1, 1, 157⟩,
    ⟨8, 47, 197⟩,
    ⟨7, 29, 181⟩,
    ⟨4, 7, 163⟩,
    ⟨5, 11, 167⟩,
    ⟨2, 3, 163⟩,
    ⟨1, 1, 163⟩,
    ⟨4, 7, 167⟩,
    ⟨11, 199, 353⟩,
    ⟨2, 3, 167⟩,
    ⟨1, 1, 167⟩,
    ⟨10, 123, 281⟩,
    ⟨6, 18, 181⟩,
    ⟨4, 7, 173⟩,
    ⟨7, 29, 193⟩,
    ⟨2, 3, 173⟩,
    ⟨1, 1, 173⟩,
    ⟨9, 76, 241⟩,
    ⟨5, 11, 181⟩,
    ⟨4, 7, 179⟩,
    ⟨7, 29, 199⟩,
    ⟨2, 3, 179⟩,
    ⟨1, 1, 179⟩,
    ⟨2, 3, 181⟩,
    ⟨1, 1, 181⟩,
    ⟨15, 1364, 1531⟩,
    ⟨13, 521, 691⟩,
    ⟨8, 47, 223⟩,
    ⟨5, 11, 191⟩,
    ⟨16, 2207, 2377⟩,
    ⟨5, 11, 193⟩,
    ⟨4, 7, 191⟩,
    ⟨7, 29, 211⟩,
    ⟨2, 3, 191⟩,
    ⟨1, 1, 191⟩,
    ⟨2, 3, 193⟩,
    ⟨1, 1, 193⟩]

private theorem cert_04 : certifiedRows rows_04 :=
    ⟨⟨number_4, prime_149⟩,
    ⟨⟨number_12, prime_457⟩,
    ⟨⟨number_2, prime_149⟩,
    ⟨⟨number_1, prime_149⟩,
    ⟨⟨number_2, prime_151⟩,
    ⟨⟨number_1, prime_151⟩,
    ⟨⟨number_8, prime_191⟩,
    ⟨⟨number_12, prime_463⟩,
    ⟨⟨number_4, prime_157⟩,
    ⟨⟨number_6, prime_167⟩,
    ⟨⟨number_2, prime_157⟩,
    ⟨⟨number_1, prime_157⟩,
    ⟨⟨number_8, prime_197⟩,
    ⟨⟨number_7, prime_181⟩,
    ⟨⟨number_4, prime_163⟩,
    ⟨⟨number_5, prime_167⟩,
    ⟨⟨number_2, prime_163⟩,
    ⟨⟨number_1, prime_163⟩,
    ⟨⟨number_4, prime_167⟩,
    ⟨⟨number_11, prime_353⟩,
    ⟨⟨number_2, prime_167⟩,
    ⟨⟨number_1, prime_167⟩,
    ⟨⟨number_10, prime_281⟩,
    ⟨⟨number_6, prime_181⟩,
    ⟨⟨number_4, prime_173⟩,
    ⟨⟨number_7, prime_193⟩,
    ⟨⟨number_2, prime_173⟩,
    ⟨⟨number_1, prime_173⟩,
    ⟨⟨number_9, prime_241⟩,
    ⟨⟨number_5, prime_181⟩,
    ⟨⟨number_4, prime_179⟩,
    ⟨⟨number_7, prime_199⟩,
    ⟨⟨number_2, prime_179⟩,
    ⟨⟨number_1, prime_179⟩,
    ⟨⟨number_2, prime_181⟩,
    ⟨⟨number_1, prime_181⟩,
    ⟨⟨number_15, prime_1531⟩,
    ⟨⟨number_13, prime_691⟩,
    ⟨⟨number_8, prime_223⟩,
    ⟨⟨number_5, prime_191⟩,
    ⟨⟨number_16, prime_2377⟩,
    ⟨⟨number_5, prime_193⟩,
    ⟨⟨number_4, prime_191⟩,
    ⟨⟨number_7, prime_211⟩,
    ⟨⟨number_2, prime_191⟩,
    ⟨⟨number_1, prime_191⟩,
    ⟨⟨number_2, prime_193⟩,
    ⟨⟨number_1, prime_193⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_04 (n : ℕ) (hlo : 146 ≤ n) (hhi : n ≤ 193) :
    0 < a n := by
  apply ofRows rows_04 cert_04 146 (by decide) n hlo
  change n < 194
  omega


-- Witnesses for 194 through 241, in order.
private def rows_05 : List Witness := [
    ⟨4, 7, 197⟩,
    ⟨11, 199, 383⟩,
    ⟨2, 3, 197⟩,
    ⟨1, 1, 197⟩,
    ⟨2, 3, 199⟩,
    ⟨1, 1, 199⟩,
    ⟨8, 47, 239⟩,
    ⟨7, 29, 223⟩,
    ⟨8, 47, 241⟩,
    ⟨19, 9349, 9533⟩,
    ⟨9, 76, 271⟩,
    ⟨5, 11, 211⟩,
    ⟨20, 15127, 15313⟩,
    ⟨7, 29, 229⟩,
    ⟨4, 7, 211⟩,
    ⟨11, 199, 397⟩,
    ⟨2, 3, 211⟩,
    ⟨1, 1, 211⟩,
    ⟨8, 47, 251⟩,
    ⟨11, 199, 401⟩,
    ⟨9, 76, 281⟩,
    ⟨6, 18, 227⟩,
    ⟨9, 76, 283⟩,
    ⟨5, 11, 223⟩,
    ⟨8, 47, 257⟩,
    ⟨7, 29, 241⟩,
    ⟨4, 7, 223⟩,
    ⟨5, 11, 227⟩,
    ⟨2, 3, 223⟩,
    ⟨1, 1, 223⟩,
    ⟨4, 7, 227⟩,
    ⟨13, 521, 733⟩,
    ⟨2, 3, 227⟩,
    ⟨1, 1, 227⟩,
    ⟨2, 3, 229⟩,
    ⟨1, 1, 229⟩,
    ⟨4, 7, 233⟩,
    ⟨11, 199, 419⟩,
    ⟨2, 3, 233⟩,
    ⟨1, 1, 233⟩,
    ⟨10, 123, 347⟩,
    ⟨5, 11, 241⟩,
    ⟨4, 7, 239⟩,
    ⟨12, 322, 547⟩,
    ⟨2, 3, 239⟩,
    ⟨1, 1, 239⟩,
    ⟨2, 3, 241⟩,
    ⟨1, 1, 241⟩]

private theorem cert_05 : certifiedRows rows_05 :=
    ⟨⟨number_4, prime_197⟩,
    ⟨⟨number_11, prime_383⟩,
    ⟨⟨number_2, prime_197⟩,
    ⟨⟨number_1, prime_197⟩,
    ⟨⟨number_2, prime_199⟩,
    ⟨⟨number_1, prime_199⟩,
    ⟨⟨number_8, prime_239⟩,
    ⟨⟨number_7, prime_223⟩,
    ⟨⟨number_8, prime_241⟩,
    ⟨⟨number_19, prime_9533⟩,
    ⟨⟨number_9, prime_271⟩,
    ⟨⟨number_5, prime_211⟩,
    ⟨⟨number_20, prime_15313⟩,
    ⟨⟨number_7, prime_229⟩,
    ⟨⟨number_4, prime_211⟩,
    ⟨⟨number_11, prime_397⟩,
    ⟨⟨number_2, prime_211⟩,
    ⟨⟨number_1, prime_211⟩,
    ⟨⟨number_8, prime_251⟩,
    ⟨⟨number_11, prime_401⟩,
    ⟨⟨number_9, prime_281⟩,
    ⟨⟨number_6, prime_227⟩,
    ⟨⟨number_9, prime_283⟩,
    ⟨⟨number_5, prime_223⟩,
    ⟨⟨number_8, prime_257⟩,
    ⟨⟨number_7, prime_241⟩,
    ⟨⟨number_4, prime_223⟩,
    ⟨⟨number_5, prime_227⟩,
    ⟨⟨number_2, prime_223⟩,
    ⟨⟨number_1, prime_223⟩,
    ⟨⟨number_4, prime_227⟩,
    ⟨⟨number_13, prime_733⟩,
    ⟨⟨number_2, prime_227⟩,
    ⟨⟨number_1, prime_227⟩,
    ⟨⟨number_2, prime_229⟩,
    ⟨⟨number_1, prime_229⟩,
    ⟨⟨number_4, prime_233⟩,
    ⟨⟨number_11, prime_419⟩,
    ⟨⟨number_2, prime_233⟩,
    ⟨⟨number_1, prime_233⟩,
    ⟨⟨number_10, prime_347⟩,
    ⟨⟨number_5, prime_241⟩,
    ⟨⟨number_4, prime_239⟩,
    ⟨⟨number_12, prime_547⟩,
    ⟨⟨number_2, prime_239⟩,
    ⟨⟨number_1, prime_239⟩,
    ⟨⟨number_2, prime_241⟩,
    ⟨⟨number_1, prime_241⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_05 (n : ℕ) (hlo : 194 ≤ n) (hhi : n ≤ 241) :
    0 < a n := by
  apply ofRows rows_05 cert_05 194 (by decide) n hlo
  change n < 242
  omega


-- Witnesses for 242 through 289, in order.
private def rows_06 : List Witness := [
    ⟨8, 47, 281⟩,
    ⟨11, 199, 431⟩,
    ⟨8, 47, 283⟩,
    ⟨5, 11, 251⟩,
    ⟨9, 76, 313⟩,
    ⟨7, 29, 269⟩,
    ⟨4, 7, 251⟩,
    ⟨7, 29, 271⟩,
    ⟨2, 3, 251⟩,
    ⟨1, 1, 251⟩,
    ⟨15, 1364, 1601⟩,
    ⟨12, 322, 563⟩,
    ⟨4, 7, 257⟩,
    ⟨7, 29, 277⟩,
    ⟨2, 3, 257⟩,
    ⟨1, 1, 257⟩,
    ⟨14, 843, 1087⟩,
    ⟨6, 18, 271⟩,
    ⟨4, 7, 263⟩,
    ⟨7, 29, 283⟩,
    ⟨2, 3, 263⟩,
    ⟨1, 1, 263⟩,
    ⟨9, 76, 331⟩,
    ⟨5, 11, 271⟩,
    ⟨4, 7, 269⟩,
    ⟨12, 322, 577⟩,
    ⟨2, 3, 269⟩,
    ⟨1, 1, 269⟩,
    ⟨2, 3, 271⟩,
    ⟨1, 1, 271⟩,
    ⟨8, 47, 311⟩,
    ⟨11, 199, 461⟩,
    ⟨4, 7, 277⟩,
    ⟨5, 11, 281⟩,
    ⟨2, 3, 277⟩,
    ⟨1, 1, 277⟩,
    ⟨4, 7, 281⟩,
    ⟨11, 199, 467⟩,
    ⟨2, 3, 281⟩,
    ⟨1, 1, 281⟩,
    ⟨2, 3, 283⟩,
    ⟨1, 1, 283⟩,
    ⟨10, 123, 397⟩,
    ⟨7, 29, 307⟩,
    ⟨9, 76, 353⟩,
    ⟨5, 11, 293⟩,
    ⟨10, 123, 401⟩,
    ⟨7, 29, 311⟩]

private theorem cert_06 : certifiedRows rows_06 :=
    ⟨⟨number_8, prime_281⟩,
    ⟨⟨number_11, prime_431⟩,
    ⟨⟨number_8, prime_283⟩,
    ⟨⟨number_5, prime_251⟩,
    ⟨⟨number_9, prime_313⟩,
    ⟨⟨number_7, prime_269⟩,
    ⟨⟨number_4, prime_251⟩,
    ⟨⟨number_7, prime_271⟩,
    ⟨⟨number_2, prime_251⟩,
    ⟨⟨number_1, prime_251⟩,
    ⟨⟨number_15, prime_1601⟩,
    ⟨⟨number_12, prime_563⟩,
    ⟨⟨number_4, prime_257⟩,
    ⟨⟨number_7, prime_277⟩,
    ⟨⟨number_2, prime_257⟩,
    ⟨⟨number_1, prime_257⟩,
    ⟨⟨number_14, prime_1087⟩,
    ⟨⟨number_6, prime_271⟩,
    ⟨⟨number_4, prime_263⟩,
    ⟨⟨number_7, prime_283⟩,
    ⟨⟨number_2, prime_263⟩,
    ⟨⟨number_1, prime_263⟩,
    ⟨⟨number_9, prime_331⟩,
    ⟨⟨number_5, prime_271⟩,
    ⟨⟨number_4, prime_269⟩,
    ⟨⟨number_12, prime_577⟩,
    ⟨⟨number_2, prime_269⟩,
    ⟨⟨number_1, prime_269⟩,
    ⟨⟨number_2, prime_271⟩,
    ⟨⟨number_1, prime_271⟩,
    ⟨⟨number_8, prime_311⟩,
    ⟨⟨number_11, prime_461⟩,
    ⟨⟨number_4, prime_277⟩,
    ⟨⟨number_5, prime_281⟩,
    ⟨⟨number_2, prime_277⟩,
    ⟨⟨number_1, prime_277⟩,
    ⟨⟨number_4, prime_281⟩,
    ⟨⟨number_11, prime_467⟩,
    ⟨⟨number_2, prime_281⟩,
    ⟨⟨number_1, prime_281⟩,
    ⟨⟨number_2, prime_283⟩,
    ⟨⟨number_1, prime_283⟩,
    ⟨⟨number_10, prime_397⟩,
    ⟨⟨number_7, prime_307⟩,
    ⟨⟨number_9, prime_353⟩,
    ⟨⟨number_5, prime_293⟩,
    ⟨⟨number_10, prime_401⟩,
    ⟨⟨number_7, prime_311⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_06 (n : ℕ) (hlo : 242 ≤ n) (hhi : n ≤ 289) :
    0 < a n := by
  apply ofRows rows_06 cert_06 242 (by decide) n hlo
  change n < 290
  omega


-- Witnesses for 290 through 337, in order.
private def rows_07 : List Witness := [
    ⟨4, 7, 293⟩,
    ⟨7, 29, 313⟩,
    ⟨2, 3, 293⟩,
    ⟨1, 1, 293⟩,
    ⟨14, 843, 1123⟩,
    ⟨6, 18, 307⟩,
    ⟨10, 123, 409⟩,
    ⟨12, 322, 607⟩,
    ⟨8, 47, 337⟩,
    ⟨6, 18, 311⟩,
    ⟨9, 76, 367⟩,
    ⟨5, 11, 307⟩,
    ⟨22, 39603, 39883⟩,
    ⟨11, 199, 491⟩,
    ⟨4, 7, 307⟩,
    ⟨5, 11, 311⟩,
    ⟨2, 3, 307⟩,
    ⟨1, 1, 307⟩,
    ⟨4, 7, 311⟩,
    ⟨7, 29, 331⟩,
    ⟨2, 3, 311⟩,
    ⟨1, 1, 311⟩,
    ⟨2, 3, 313⟩,
    ⟨1, 1, 313⟩,
    ⟨4, 7, 317⟩,
    ⟨7, 29, 337⟩,
    ⟨2, 3, 317⟩,
    ⟨1, 1, 317⟩,
    ⟨10, 123, 431⟩,
    ⟨6, 18, 331⟩,
    ⟨8, 47, 359⟩,
    ⟨11, 199, 509⟩,
    ⟨9, 76, 389⟩,
    ⟨17, 3571, 3877⟩,
    ⟨14, 843, 1153⟩,
    ⟨5, 11, 331⟩,
    ⟨10, 123, 439⟩,
    ⟨7, 29, 349⟩,
    ⟨4, 7, 331⟩,
    ⟨18, 5778, 6089⟩,
    ⟨2, 3, 331⟩,
    ⟨1, 1, 331⟩,
    ⟨20, 15127, 15439⟩,
    ⟨11, 199, 521⟩,
    ⟨4, 7, 337⟩,
    ⟨6, 18, 347⟩,
    ⟨2, 3, 337⟩,
    ⟨1, 1, 337⟩]

private theorem cert_07 : certifiedRows rows_07 :=
    ⟨⟨number_4, prime_293⟩,
    ⟨⟨number_7, prime_313⟩,
    ⟨⟨number_2, prime_293⟩,
    ⟨⟨number_1, prime_293⟩,
    ⟨⟨number_14, prime_1123⟩,
    ⟨⟨number_6, prime_307⟩,
    ⟨⟨number_10, prime_409⟩,
    ⟨⟨number_12, prime_607⟩,
    ⟨⟨number_8, prime_337⟩,
    ⟨⟨number_6, prime_311⟩,
    ⟨⟨number_9, prime_367⟩,
    ⟨⟨number_5, prime_307⟩,
    ⟨⟨number_22, prime_39883⟩,
    ⟨⟨number_11, prime_491⟩,
    ⟨⟨number_4, prime_307⟩,
    ⟨⟨number_5, prime_311⟩,
    ⟨⟨number_2, prime_307⟩,
    ⟨⟨number_1, prime_307⟩,
    ⟨⟨number_4, prime_311⟩,
    ⟨⟨number_7, prime_331⟩,
    ⟨⟨number_2, prime_311⟩,
    ⟨⟨number_1, prime_311⟩,
    ⟨⟨number_2, prime_313⟩,
    ⟨⟨number_1, prime_313⟩,
    ⟨⟨number_4, prime_317⟩,
    ⟨⟨number_7, prime_337⟩,
    ⟨⟨number_2, prime_317⟩,
    ⟨⟨number_1, prime_317⟩,
    ⟨⟨number_10, prime_431⟩,
    ⟨⟨number_6, prime_331⟩,
    ⟨⟨number_8, prime_359⟩,
    ⟨⟨number_11, prime_509⟩,
    ⟨⟨number_9, prime_389⟩,
    ⟨⟨number_17, prime_3877⟩,
    ⟨⟨number_14, prime_1153⟩,
    ⟨⟨number_5, prime_331⟩,
    ⟨⟨number_10, prime_439⟩,
    ⟨⟨number_7, prime_349⟩,
    ⟨⟨number_4, prime_331⟩,
    ⟨⟨number_18, prime_6089⟩,
    ⟨⟨number_2, prime_331⟩,
    ⟨⟨number_1, prime_331⟩,
    ⟨⟨number_20, prime_15439⟩,
    ⟨⟨number_11, prime_521⟩,
    ⟨⟨number_4, prime_337⟩,
    ⟨⟨number_6, prime_347⟩,
    ⟨⟨number_2, prime_337⟩,
    ⟨⟨number_1, prime_337⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_07 (n : ℕ) (hlo : 290 ≤ n) (hhi : n ≤ 337) :
    0 < a n := by
  apply ofRows rows_07 cert_07 290 (by decide) n hlo
  change n < 338
  omega


-- Witnesses for 338 through 385, in order.
private def rows_08 : List Witness := [
    ⟨21, 24476, 24793⟩,
    ⟨24, 103682, 103997⟩,
    ⟨8, 47, 379⟩,
    ⟨5, 11, 347⟩,
    ⟨9, 76, 409⟩,
    ⟨5, 11, 349⟩,
    ⟨4, 7, 347⟩,
    ⟨7, 29, 367⟩,
    ⟨2, 3, 347⟩,
    ⟨1, 1, 347⟩,
    ⟨2, 3, 349⟩,
    ⟨1, 1, 349⟩,
    ⟨4, 7, 353⟩,
    ⟨7, 29, 373⟩,
    ⟨2, 3, 353⟩,
    ⟨1, 1, 353⟩,
    ⟨9, 76, 421⟩,
    ⟨6, 18, 367⟩,
    ⟨4, 7, 359⟩,
    ⟨7, 29, 379⟩,
    ⟨2, 3, 359⟩,
    ⟨1, 1, 359⟩,
    ⟨15, 1364, 1709⟩,
    ⟨5, 11, 367⟩,
    ⟨8, 47, 401⟩,
    ⟨12, 322, 673⟩,
    ⟨4, 7, 367⟩,
    ⟨17, 3571, 3919⟩,
    ⟨2, 3, 367⟩,
    ⟨1, 1, 367⟩,
    ⟨28, 710647, 710987⟩,
    ⟨11, 199, 557⟩,
    ⟨4, 7, 373⟩,
    ⟨6, 18, 383⟩,
    ⟨2, 3, 373⟩,
    ⟨1, 1, 373⟩,
    ⟨10, 123, 487⟩,
    ⟨7, 29, 397⟩,
    ⟨4, 7, 379⟩,
    ⟨5, 11, 383⟩,
    ⟨2, 3, 379⟩,
    ⟨1, 1, 379⟩,
    ⟨4, 7, 383⟩,
    ⟨11, 199, 569⟩,
    ⟨2, 3, 383⟩,
    ⟨1, 1, 383⟩,
    ⟨14, 843, 1213⟩,
    ⟨6, 18, 397⟩]

private theorem cert_08 : certifiedRows rows_08 :=
    ⟨⟨number_21, prime_24793⟩,
    ⟨⟨number_24, prime_103997⟩,
    ⟨⟨number_8, prime_379⟩,
    ⟨⟨number_5, prime_347⟩,
    ⟨⟨number_9, prime_409⟩,
    ⟨⟨number_5, prime_349⟩,
    ⟨⟨number_4, prime_347⟩,
    ⟨⟨number_7, prime_367⟩,
    ⟨⟨number_2, prime_347⟩,
    ⟨⟨number_1, prime_347⟩,
    ⟨⟨number_2, prime_349⟩,
    ⟨⟨number_1, prime_349⟩,
    ⟨⟨number_4, prime_353⟩,
    ⟨⟨number_7, prime_373⟩,
    ⟨⟨number_2, prime_353⟩,
    ⟨⟨number_1, prime_353⟩,
    ⟨⟨number_9, prime_421⟩,
    ⟨⟨number_6, prime_367⟩,
    ⟨⟨number_4, prime_359⟩,
    ⟨⟨number_7, prime_379⟩,
    ⟨⟨number_2, prime_359⟩,
    ⟨⟨number_1, prime_359⟩,
    ⟨⟨number_15, prime_1709⟩,
    ⟨⟨number_5, prime_367⟩,
    ⟨⟨number_8, prime_401⟩,
    ⟨⟨number_12, prime_673⟩,
    ⟨⟨number_4, prime_367⟩,
    ⟨⟨number_17, prime_3919⟩,
    ⟨⟨number_2, prime_367⟩,
    ⟨⟨number_1, prime_367⟩,
    ⟨⟨number_28, prime_710987⟩,
    ⟨⟨number_11, prime_557⟩,
    ⟨⟨number_4, prime_373⟩,
    ⟨⟨number_6, prime_383⟩,
    ⟨⟨number_2, prime_373⟩,
    ⟨⟨number_1, prime_373⟩,
    ⟨⟨number_10, prime_487⟩,
    ⟨⟨number_7, prime_397⟩,
    ⟨⟨number_4, prime_379⟩,
    ⟨⟨number_5, prime_383⟩,
    ⟨⟨number_2, prime_379⟩,
    ⟨⟨number_1, prime_379⟩,
    ⟨⟨number_4, prime_383⟩,
    ⟨⟨number_11, prime_569⟩,
    ⟨⟨number_2, prime_383⟩,
    ⟨⟨number_1, prime_383⟩,
    ⟨⟨number_14, prime_1213⟩,
    ⟨⟨number_6, prime_397⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_08 (n : ℕ) (hlo : 338 ≤ n) (hhi : n ≤ 385) :
    0 < a n := by
  apply ofRows rows_08 cert_08 338 (by decide) n hlo
  change n < 386
  omega


-- Witnesses for 386 through 433, in order.
private def rows_09 : List Witness := [
    ⟨4, 7, 389⟩,
    ⟨7, 29, 409⟩,
    ⟨2, 3, 389⟩,
    ⟨1, 1, 389⟩,
    ⟨9, 76, 457⟩,
    ⟨5, 11, 397⟩,
    ⟨8, 47, 431⟩,
    ⟨17, 3571, 3947⟩,
    ⟨4, 7, 397⟩,
    ⟨5, 11, 401⟩,
    ⟨2, 3, 397⟩,
    ⟨1, 1, 397⟩,
    ⟨4, 7, 401⟩,
    ⟨7, 29, 421⟩,
    ⟨2, 3, 401⟩,
    ⟨1, 1, 401⟩,
    ⟨14, 843, 1231⟩,
    ⟨5, 11, 409⟩,
    ⟨8, 47, 443⟩,
    ⟨11, 199, 593⟩,
    ⟨4, 7, 409⟩,
    ⟨6, 18, 419⟩,
    ⟨2, 3, 409⟩,
    ⟨1, 1, 409⟩,
    ⟨8, 47, 449⟩,
    ⟨7, 29, 433⟩,
    ⟨9, 76, 479⟩,
    ⟨5, 11, 419⟩,
    ⟨34, 12752043, 12752423⟩,
    ⟨5, 11, 421⟩,
    ⟨4, 7, 419⟩,
    ⟨7, 29, 439⟩,
    ⟨2, 3, 419⟩,
    ⟨1, 1, 419⟩,
    ⟨2, 3, 421⟩,
    ⟨1, 1, 421⟩,
    ⟨8, 47, 461⟩,
    ⟨12, 322, 733⟩,
    ⟨8, 47, 463⟩,
    ⟨5, 11, 431⟩,
    ⟨16, 2207, 2617⟩,
    ⟨5, 11, 433⟩,
    ⟨4, 7, 431⟩,
    ⟨11, 199, 617⟩,
    ⟨2, 3, 431⟩,
    ⟨1, 1, 431⟩,
    ⟨2, 3, 433⟩,
    ⟨1, 1, 433⟩]

private theorem cert_09 : certifiedRows rows_09 :=
    ⟨⟨number_4, prime_389⟩,
    ⟨⟨number_7, prime_409⟩,
    ⟨⟨number_2, prime_389⟩,
    ⟨⟨number_1, prime_389⟩,
    ⟨⟨number_9, prime_457⟩,
    ⟨⟨number_5, prime_397⟩,
    ⟨⟨number_8, prime_431⟩,
    ⟨⟨number_17, prime_3947⟩,
    ⟨⟨number_4, prime_397⟩,
    ⟨⟨number_5, prime_401⟩,
    ⟨⟨number_2, prime_397⟩,
    ⟨⟨number_1, prime_397⟩,
    ⟨⟨number_4, prime_401⟩,
    ⟨⟨number_7, prime_421⟩,
    ⟨⟨number_2, prime_401⟩,
    ⟨⟨number_1, prime_401⟩,
    ⟨⟨number_14, prime_1231⟩,
    ⟨⟨number_5, prime_409⟩,
    ⟨⟨number_8, prime_443⟩,
    ⟨⟨number_11, prime_593⟩,
    ⟨⟨number_4, prime_409⟩,
    ⟨⟨number_6, prime_419⟩,
    ⟨⟨number_2, prime_409⟩,
    ⟨⟨number_1, prime_409⟩,
    ⟨⟨number_8, prime_449⟩,
    ⟨⟨number_7, prime_433⟩,
    ⟨⟨number_9, prime_479⟩,
    ⟨⟨number_5, prime_419⟩,
    ⟨⟨number_34, prime_12752423⟩,
    ⟨⟨number_5, prime_421⟩,
    ⟨⟨number_4, prime_419⟩,
    ⟨⟨number_7, prime_439⟩,
    ⟨⟨number_2, prime_419⟩,
    ⟨⟨number_1, prime_419⟩,
    ⟨⟨number_2, prime_421⟩,
    ⟨⟨number_1, prime_421⟩,
    ⟨⟨number_8, prime_461⟩,
    ⟨⟨number_12, prime_733⟩,
    ⟨⟨number_8, prime_463⟩,
    ⟨⟨number_5, prime_431⟩,
    ⟨⟨number_16, prime_2617⟩,
    ⟨⟨number_5, prime_433⟩,
    ⟨⟨number_4, prime_431⟩,
    ⟨⟨number_11, prime_617⟩,
    ⟨⟨number_2, prime_431⟩,
    ⟨⟨number_1, prime_431⟩,
    ⟨⟨number_2, prime_433⟩,
    ⟨⟨number_1, prime_433⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_09 (n : ℕ) (hlo : 386 ≤ n) (hhi : n ≤ 433) :
    0 < a n := by
  apply ofRows rows_09 cert_09 386 (by decide) n hlo
  change n < 434
  omega


-- Witnesses for 434 through 481, in order.
private def rows_10 : List Witness := [
    ⟨10, 123, 547⟩,
    ⟨7, 29, 457⟩,
    ⟨4, 7, 439⟩,
    ⟨5, 11, 443⟩,
    ⟨2, 3, 439⟩,
    ⟨1, 1, 439⟩,
    ⟨4, 7, 443⟩,
    ⟨7, 29, 463⟩,
    ⟨2, 3, 443⟩,
    ⟨1, 1, 443⟩,
    ⟨10, 123, 557⟩,
    ⟨6, 18, 457⟩,
    ⟨4, 7, 449⟩,
    ⟨12, 322, 757⟩,
    ⟨2, 3, 449⟩,
    ⟨1, 1, 449⟩,
    ⟨10, 123, 563⟩,
    ⟨5, 11, 457⟩,
    ⟨8, 47, 491⟩,
    ⟨11, 199, 641⟩,
    ⟨4, 7, 457⟩,
    ⟨5, 11, 461⟩,
    ⟨2, 3, 457⟩,
    ⟨1, 1, 457⟩,
    ⟨4, 7, 461⟩,
    ⟨11, 199, 647⟩,
    ⟨2, 3, 461⟩,
    ⟨1, 1, 461⟩,
    ⟨2, 3, 463⟩,
    ⟨1, 1, 463⟩,
    ⟨4, 7, 467⟩,
    ⟨7, 29, 487⟩,
    ⟨2, 3, 467⟩,
    ⟨1, 1, 467⟩,
    ⟨14, 843, 1297⟩,
    ⟨7, 29, 491⟩,
    ⟨8, 47, 509⟩,
    ⟨11, 199, 659⟩,
    ⟨14, 843, 1301⟩,
    ⟨5, 11, 479⟩,
    ⟨9, 76, 541⟩,
    ⟨6, 18, 487⟩,
    ⟨4, 7, 479⟩,
    ⟨7, 29, 499⟩,
    ⟨2, 3, 479⟩,
    ⟨1, 1, 479⟩,
    ⟨9, 76, 547⟩,
    ⟨5, 11, 487⟩]

private theorem cert_10 : certifiedRows rows_10 :=
    ⟨⟨number_10, prime_547⟩,
    ⟨⟨number_7, prime_457⟩,
    ⟨⟨number_4, prime_439⟩,
    ⟨⟨number_5, prime_443⟩,
    ⟨⟨number_2, prime_439⟩,
    ⟨⟨number_1, prime_439⟩,
    ⟨⟨number_4, prime_443⟩,
    ⟨⟨number_7, prime_463⟩,
    ⟨⟨number_2, prime_443⟩,
    ⟨⟨number_1, prime_443⟩,
    ⟨⟨number_10, prime_557⟩,
    ⟨⟨number_6, prime_457⟩,
    ⟨⟨number_4, prime_449⟩,
    ⟨⟨number_12, prime_757⟩,
    ⟨⟨number_2, prime_449⟩,
    ⟨⟨number_1, prime_449⟩,
    ⟨⟨number_10, prime_563⟩,
    ⟨⟨number_5, prime_457⟩,
    ⟨⟨number_8, prime_491⟩,
    ⟨⟨number_11, prime_641⟩,
    ⟨⟨number_4, prime_457⟩,
    ⟨⟨number_5, prime_461⟩,
    ⟨⟨number_2, prime_457⟩,
    ⟨⟨number_1, prime_457⟩,
    ⟨⟨number_4, prime_461⟩,
    ⟨⟨number_11, prime_647⟩,
    ⟨⟨number_2, prime_461⟩,
    ⟨⟨number_1, prime_461⟩,
    ⟨⟨number_2, prime_463⟩,
    ⟨⟨number_1, prime_463⟩,
    ⟨⟨number_4, prime_467⟩,
    ⟨⟨number_7, prime_487⟩,
    ⟨⟨number_2, prime_467⟩,
    ⟨⟨number_1, prime_467⟩,
    ⟨⟨number_14, prime_1297⟩,
    ⟨⟨number_7, prime_491⟩,
    ⟨⟨number_8, prime_509⟩,
    ⟨⟨number_11, prime_659⟩,
    ⟨⟨number_14, prime_1301⟩,
    ⟨⟨number_5, prime_479⟩,
    ⟨⟨number_9, prime_541⟩,
    ⟨⟨number_6, prime_487⟩,
    ⟨⟨number_4, prime_479⟩,
    ⟨⟨number_7, prime_499⟩,
    ⟨⟨number_2, prime_479⟩,
    ⟨⟨number_1, prime_479⟩,
    ⟨⟨number_9, prime_547⟩,
    ⟨⟨number_5, prime_487⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_10 (n : ℕ) (hlo : 434 ≤ n) (hhi : n ≤ 481) :
    0 < a n := by
  apply ofRows rows_10 cert_10 434 (by decide) n hlo
  change n < 482
  omega


-- Witnesses for 482 through 529, in order.
private def rows_11 : List Witness := [
    ⟨8, 47, 521⟩,
    ⟨13, 521, 991⟩,
    ⟨4, 7, 487⟩,
    ⟨5, 11, 491⟩,
    ⟨2, 3, 487⟩,
    ⟨1, 1, 487⟩,
    ⟨4, 7, 491⟩,
    ⟨11, 199, 677⟩,
    ⟨2, 3, 491⟩,
    ⟨1, 1, 491⟩,
    ⟨14, 843, 1321⟩,
    ⟨5, 11, 499⟩,
    ⟨10, 123, 607⟩,
    ⟨11, 199, 683⟩,
    ⟨4, 7, 499⟩,
    ⟨5, 11, 503⟩,
    ⟨2, 3, 499⟩,
    ⟨1, 1, 499⟩,
    ⟨4, 7, 503⟩,
    ⟨7, 29, 523⟩,
    ⟨2, 3, 503⟩,
    ⟨1, 1, 503⟩,
    ⟨9, 76, 571⟩,
    ⟨13, 521, 1013⟩,
    ⟨4, 7, 509⟩,
    ⟨36, 33385282, 33385753⟩,
    ⟨2, 3, 509⟩,
    ⟨1, 1, 509⟩,
    ⟨9, 76, 577⟩,
    ⟨6, 18, 523⟩,
    ⟨15, 1364, 1861⟩,
    ⟨11, 199, 701⟩,
    ⟨28, 710647, 711133⟩,
    ⟨5, 11, 521⟩,
    ⟨16, 2207, 2707⟩,
    ⟨5, 11, 523⟩,
    ⟨4, 7, 521⟩,
    ⟨7, 29, 541⟩,
    ⟨2, 3, 521⟩,
    ⟨1, 1, 521⟩,
    ⟨2, 3, 523⟩,
    ⟨1, 1, 523⟩,
    ⟨8, 47, 563⟩,
    ⟨7, 29, 547⟩,
    ⟨9, 76, 593⟩,
    ⟨18, 5778, 6287⟩,
    ⟨10, 123, 641⟩,
    ⟨6, 18, 541⟩]

private theorem cert_11 : certifiedRows rows_11 :=
    ⟨⟨number_8, prime_521⟩,
    ⟨⟨number_13, prime_991⟩,
    ⟨⟨number_4, prime_487⟩,
    ⟨⟨number_5, prime_491⟩,
    ⟨⟨number_2, prime_487⟩,
    ⟨⟨number_1, prime_487⟩,
    ⟨⟨number_4, prime_491⟩,
    ⟨⟨number_11, prime_677⟩,
    ⟨⟨number_2, prime_491⟩,
    ⟨⟨number_1, prime_491⟩,
    ⟨⟨number_14, prime_1321⟩,
    ⟨⟨number_5, prime_499⟩,
    ⟨⟨number_10, prime_607⟩,
    ⟨⟨number_11, prime_683⟩,
    ⟨⟨number_4, prime_499⟩,
    ⟨⟨number_5, prime_503⟩,
    ⟨⟨number_2, prime_499⟩,
    ⟨⟨number_1, prime_499⟩,
    ⟨⟨number_4, prime_503⟩,
    ⟨⟨number_7, prime_523⟩,
    ⟨⟨number_2, prime_503⟩,
    ⟨⟨number_1, prime_503⟩,
    ⟨⟨number_9, prime_571⟩,
    ⟨⟨number_13, prime_1013⟩,
    ⟨⟨number_4, prime_509⟩,
    ⟨⟨number_36, prime_33385753⟩,
    ⟨⟨number_2, prime_509⟩,
    ⟨⟨number_1, prime_509⟩,
    ⟨⟨number_9, prime_577⟩,
    ⟨⟨number_6, prime_523⟩,
    ⟨⟨number_15, prime_1861⟩,
    ⟨⟨number_11, prime_701⟩,
    ⟨⟨number_28, prime_711133⟩,
    ⟨⟨number_5, prime_521⟩,
    ⟨⟨number_16, prime_2707⟩,
    ⟨⟨number_5, prime_523⟩,
    ⟨⟨number_4, prime_521⟩,
    ⟨⟨number_7, prime_541⟩,
    ⟨⟨number_2, prime_521⟩,
    ⟨⟨number_1, prime_521⟩,
    ⟨⟨number_2, prime_523⟩,
    ⟨⟨number_1, prime_523⟩,
    ⟨⟨number_8, prime_563⟩,
    ⟨⟨number_7, prime_547⟩,
    ⟨⟨number_9, prime_593⟩,
    ⟨⟨number_18, prime_6287⟩,
    ⟨⟨number_10, prime_641⟩,
    ⟨⟨number_6, prime_541⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_11 (n : ℕ) (hlo : 482 ≤ n) (hhi : n ≤ 529) :
    0 < a n := by
  apply ofRows rows_11 cert_11 482 (by decide) n hlo
  change n < 530
  omega


-- Witnesses for 530 through 577, in order.
private def rows_12 : List Witness := [
    ⟨8, 47, 569⟩,
    ⟨11, 199, 719⟩,
    ⟨8, 47, 571⟩,
    ⟨25, 167761, 168269⟩,
    ⟨9, 76, 601⟩,
    ⟨5, 11, 541⟩,
    ⟨20, 15127, 15643⟩,
    ⟨17, 3571, 4091⟩,
    ⟨4, 7, 541⟩,
    ⟨11, 199, 727⟩,
    ⟨2, 3, 541⟩,
    ⟨1, 1, 541⟩,
    ⟨20, 15127, 15649⟩,
    ⟨12, 322, 853⟩,
    ⟨4, 7, 547⟩,
    ⟨6, 18, 557⟩,
    ⟨2, 3, 547⟩,
    ⟨1, 1, 547⟩,
    ⟨8, 47, 587⟩,
    ⟨7, 29, 571⟩,
    ⟨9, 76, 617⟩,
    ⟨5, 11, 557⟩,
    ⟨9, 76, 619⟩,
    ⟨12, 322, 863⟩,
    ⟨4, 7, 557⟩,
    ⟨7, 29, 577⟩,
    ⟨2, 3, 557⟩,
    ⟨1, 1, 557⟩,
    ⟨15, 1364, 1907⟩,
    ⟨6, 18, 571⟩,
    ⟨4, 7, 563⟩,
    ⟨13, 521, 1069⟩,
    ⟨2, 3, 563⟩,
    ⟨1, 1, 563⟩,
    ⟨9, 76, 631⟩,
    ⟨5, 11, 571⟩,
    ⟨4, 7, 569⟩,
    ⟨12, 322, 877⟩,
    ⟨2, 3, 569⟩,
    ⟨1, 1, 569⟩,
    ⟨2, 3, 571⟩,
    ⟨1, 1, 571⟩,
    ⟨20, 15127, 15679⟩,
    ⟨11, 199, 761⟩,
    ⟨4, 7, 577⟩,
    ⟨6, 18, 587⟩,
    ⟨2, 3, 577⟩,
    ⟨1, 1, 577⟩]

private theorem cert_12 : certifiedRows rows_12 :=
    ⟨⟨number_8, prime_569⟩,
    ⟨⟨number_11, prime_719⟩,
    ⟨⟨number_8, prime_571⟩,
    ⟨⟨number_25, prime_168269⟩,
    ⟨⟨number_9, prime_601⟩,
    ⟨⟨number_5, prime_541⟩,
    ⟨⟨number_20, prime_15643⟩,
    ⟨⟨number_17, prime_4091⟩,
    ⟨⟨number_4, prime_541⟩,
    ⟨⟨number_11, prime_727⟩,
    ⟨⟨number_2, prime_541⟩,
    ⟨⟨number_1, prime_541⟩,
    ⟨⟨number_20, prime_15649⟩,
    ⟨⟨number_12, prime_853⟩,
    ⟨⟨number_4, prime_547⟩,
    ⟨⟨number_6, prime_557⟩,
    ⟨⟨number_2, prime_547⟩,
    ⟨⟨number_1, prime_547⟩,
    ⟨⟨number_8, prime_587⟩,
    ⟨⟨number_7, prime_571⟩,
    ⟨⟨number_9, prime_617⟩,
    ⟨⟨number_5, prime_557⟩,
    ⟨⟨number_9, prime_619⟩,
    ⟨⟨number_12, prime_863⟩,
    ⟨⟨number_4, prime_557⟩,
    ⟨⟨number_7, prime_577⟩,
    ⟨⟨number_2, prime_557⟩,
    ⟨⟨number_1, prime_557⟩,
    ⟨⟨number_15, prime_1907⟩,
    ⟨⟨number_6, prime_571⟩,
    ⟨⟨number_4, prime_563⟩,
    ⟨⟨number_13, prime_1069⟩,
    ⟨⟨number_2, prime_563⟩,
    ⟨⟨number_1, prime_563⟩,
    ⟨⟨number_9, prime_631⟩,
    ⟨⟨number_5, prime_571⟩,
    ⟨⟨number_4, prime_569⟩,
    ⟨⟨number_12, prime_877⟩,
    ⟨⟨number_2, prime_569⟩,
    ⟨⟨number_1, prime_569⟩,
    ⟨⟨number_2, prime_571⟩,
    ⟨⟨number_1, prime_571⟩,
    ⟨⟨number_20, prime_15679⟩,
    ⟨⟨number_11, prime_761⟩,
    ⟨⟨number_4, prime_577⟩,
    ⟨⟨number_6, prime_587⟩,
    ⟨⟨number_2, prime_577⟩,
    ⟨⟨number_1, prime_577⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_12 (n : ℕ) (hlo : 530 ≤ n) (hhi : n ≤ 577) :
    0 < a n := by
  apply ofRows rows_12 cert_12 530 (by decide) n hlo
  change n < 578
  omega


-- Witnesses for 578 through 625, in order.
private def rows_13 : List Witness := [
    ⟨8, 47, 617⟩,
    ⟨7, 29, 601⟩,
    ⟨8, 47, 619⟩,
    ⟨5, 11, 587⟩,
    ⟨15, 1364, 1931⟩,
    ⟨13, 521, 1091⟩,
    ⟨4, 7, 587⟩,
    ⟨7, 29, 607⟩,
    ⟨2, 3, 587⟩,
    ⟨1, 1, 587⟩,
    ⟨10, 123, 701⟩,
    ⟨6, 18, 601⟩,
    ⟨4, 7, 593⟩,
    ⟨7, 29, 613⟩,
    ⟨2, 3, 593⟩,
    ⟨1, 1, 593⟩,
    ⟨9, 76, 661⟩,
    ⟨5, 11, 601⟩,
    ⟨4, 7, 599⟩,
    ⟨7, 29, 619⟩,
    ⟨2, 3, 599⟩,
    ⟨1, 1, 599⟩,
    ⟨2, 3, 601⟩,
    ⟨1, 1, 601⟩,
    ⟨8, 47, 641⟩,
    ⟨17, 3571, 4157⟩,
    ⟨4, 7, 607⟩,
    ⟨6, 18, 617⟩,
    ⟨2, 3, 607⟩,
    ⟨1, 1, 607⟩,
    ⟨8, 47, 647⟩,
    ⟨7, 29, 631⟩,
    ⟨4, 7, 613⟩,
    ⟨5, 11, 617⟩,
    ⟨2, 3, 613⟩,
    ⟨1, 1, 613⟩,
    ⟨4, 7, 617⟩,
    ⟨13, 521, 1123⟩,
    ⟨2, 3, 617⟩,
    ⟨1, 1, 617⟩,
    ⟨2, 3, 619⟩,
    ⟨1, 1, 619⟩,
    ⟨8, 47, 659⟩,
    ⟨7, 29, 643⟩,
    ⟨8, 47, 661⟩,
    ⟨11, 199, 811⟩,
    ⟨9, 76, 691⟩,
    ⟨5, 11, 631⟩]

private theorem cert_13 : certifiedRows rows_13 :=
    ⟨⟨number_8, prime_617⟩,
    ⟨⟨number_7, prime_601⟩,
    ⟨⟨number_8, prime_619⟩,
    ⟨⟨number_5, prime_587⟩,
    ⟨⟨number_15, prime_1931⟩,
    ⟨⟨number_13, prime_1091⟩,
    ⟨⟨number_4, prime_587⟩,
    ⟨⟨number_7, prime_607⟩,
    ⟨⟨number_2, prime_587⟩,
    ⟨⟨number_1, prime_587⟩,
    ⟨⟨number_10, prime_701⟩,
    ⟨⟨number_6, prime_601⟩,
    ⟨⟨number_4, prime_593⟩,
    ⟨⟨number_7, prime_613⟩,
    ⟨⟨number_2, prime_593⟩,
    ⟨⟨number_1, prime_593⟩,
    ⟨⟨number_9, prime_661⟩,
    ⟨⟨number_5, prime_601⟩,
    ⟨⟨number_4, prime_599⟩,
    ⟨⟨number_7, prime_619⟩,
    ⟨⟨number_2, prime_599⟩,
    ⟨⟨number_1, prime_599⟩,
    ⟨⟨number_2, prime_601⟩,
    ⟨⟨number_1, prime_601⟩,
    ⟨⟨number_8, prime_641⟩,
    ⟨⟨number_17, prime_4157⟩,
    ⟨⟨number_4, prime_607⟩,
    ⟨⟨number_6, prime_617⟩,
    ⟨⟨number_2, prime_607⟩,
    ⟨⟨number_1, prime_607⟩,
    ⟨⟨number_8, prime_647⟩,
    ⟨⟨number_7, prime_631⟩,
    ⟨⟨number_4, prime_613⟩,
    ⟨⟨number_5, prime_617⟩,
    ⟨⟨number_2, prime_613⟩,
    ⟨⟨number_1, prime_613⟩,
    ⟨⟨number_4, prime_617⟩,
    ⟨⟨number_13, prime_1123⟩,
    ⟨⟨number_2, prime_617⟩,
    ⟨⟨number_1, prime_617⟩,
    ⟨⟨number_2, prime_619⟩,
    ⟨⟨number_1, prime_619⟩,
    ⟨⟨number_8, prime_659⟩,
    ⟨⟨number_7, prime_643⟩,
    ⟨⟨number_8, prime_661⟩,
    ⟨⟨number_11, prime_811⟩,
    ⟨⟨number_9, prime_691⟩,
    ⟨⟨number_5, prime_631⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_13 (n : ℕ) (hlo : 578 ≤ n) (hhi : n ≤ 625) :
    0 < a n := by
  apply ofRows rows_13 cert_13 578 (by decide) n hlo
  change n < 626
  omega


-- Witnesses for 626 through 673, in order.
private def rows_14 : List Witness := [
    ⟨10, 123, 739⟩,
    ⟨12, 322, 937⟩,
    ⟨4, 7, 631⟩,
    ⟨6, 18, 641⟩,
    ⟨2, 3, 631⟩,
    ⟨1, 1, 631⟩,
    ⟨20, 15127, 15739⟩,
    ⟨11, 199, 821⟩,
    ⟨8, 47, 673⟩,
    ⟨5, 11, 641⟩,
    ⟨26, 271443, 272053⟩,
    ⟨5, 11, 643⟩,
    ⟨4, 7, 641⟩,
    ⟨7, 29, 661⟩,
    ⟨2, 3, 641⟩,
    ⟨1, 1, 641⟩,
    ⟨2, 3, 643⟩,
    ⟨1, 1, 643⟩,
    ⟨4, 7, 647⟩,
    ⟨13, 521, 1153⟩,
    ⟨2, 3, 647⟩,
    ⟨1, 1, 647⟩,
    ⟨10, 123, 761⟩,
    ⟨6, 18, 661⟩,
    ⟨4, 7, 653⟩,
    ⟨7, 29, 673⟩,
    ⟨2, 3, 653⟩,
    ⟨1, 1, 653⟩,
    ⟨14, 843, 1483⟩,
    ⟨5, 11, 661⟩,
    ⟨4, 7, 659⟩,
    ⟨12, 322, 967⟩,
    ⟨2, 3, 659⟩,
    ⟨1, 1, 659⟩,
    ⟨2, 3, 661⟩,
    ⟨1, 1, 661⟩,
    ⟨8, 47, 701⟩,
    ⟨13, 521, 1171⟩,
    ⟨14, 843, 1493⟩,
    ⟨6, 18, 677⟩,
    ⟨9, 76, 733⟩,
    ⟨5, 11, 673⟩,
    ⟨15, 1364, 2017⟩,
    ⟨7, 29, 691⟩,
    ⟨4, 7, 673⟩,
    ⟨5, 11, 677⟩,
    ⟨2, 3, 673⟩,
    ⟨1, 1, 673⟩]

private theorem cert_14 : certifiedRows rows_14 :=
    ⟨⟨number_10, prime_739⟩,
    ⟨⟨number_12, prime_937⟩,
    ⟨⟨number_4, prime_631⟩,
    ⟨⟨number_6, prime_641⟩,
    ⟨⟨number_2, prime_631⟩,
    ⟨⟨number_1, prime_631⟩,
    ⟨⟨number_20, prime_15739⟩,
    ⟨⟨number_11, prime_821⟩,
    ⟨⟨number_8, prime_673⟩,
    ⟨⟨number_5, prime_641⟩,
    ⟨⟨number_26, prime_272053⟩,
    ⟨⟨number_5, prime_643⟩,
    ⟨⟨number_4, prime_641⟩,
    ⟨⟨number_7, prime_661⟩,
    ⟨⟨number_2, prime_641⟩,
    ⟨⟨number_1, prime_641⟩,
    ⟨⟨number_2, prime_643⟩,
    ⟨⟨number_1, prime_643⟩,
    ⟨⟨number_4, prime_647⟩,
    ⟨⟨number_13, prime_1153⟩,
    ⟨⟨number_2, prime_647⟩,
    ⟨⟨number_1, prime_647⟩,
    ⟨⟨number_10, prime_761⟩,
    ⟨⟨number_6, prime_661⟩,
    ⟨⟨number_4, prime_653⟩,
    ⟨⟨number_7, prime_673⟩,
    ⟨⟨number_2, prime_653⟩,
    ⟨⟨number_1, prime_653⟩,
    ⟨⟨number_14, prime_1483⟩,
    ⟨⟨number_5, prime_661⟩,
    ⟨⟨number_4, prime_659⟩,
    ⟨⟨number_12, prime_967⟩,
    ⟨⟨number_2, prime_659⟩,
    ⟨⟨number_1, prime_659⟩,
    ⟨⟨number_2, prime_661⟩,
    ⟨⟨number_1, prime_661⟩,
    ⟨⟨number_8, prime_701⟩,
    ⟨⟨number_13, prime_1171⟩,
    ⟨⟨number_14, prime_1493⟩,
    ⟨⟨number_6, prime_677⟩,
    ⟨⟨number_9, prime_733⟩,
    ⟨⟨number_5, prime_673⟩,
    ⟨⟨number_15, prime_2017⟩,
    ⟨⟨number_7, prime_691⟩,
    ⟨⟨number_4, prime_673⟩,
    ⟨⟨number_5, prime_677⟩,
    ⟨⟨number_2, prime_673⟩,
    ⟨⟨number_1, prime_673⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_14 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 673) :
    0 < a n := by
  apply ofRows rows_14 cert_14 626 (by decide) n hlo
  change n < 674
  omega


-- Witnesses for 674 through 721, in order.
private def rows_15 : List Witness := [
    ⟨4, 7, 677⟩,
    ⟨11, 199, 863⟩,
    ⟨2, 3, 677⟩,
    ⟨1, 1, 677⟩,
    ⟨15, 1364, 2027⟩,
    ⟨6, 18, 691⟩,
    ⟨4, 7, 683⟩,
    ⟨12, 322, 991⟩,
    ⟨2, 3, 683⟩,
    ⟨1, 1, 683⟩,
    ⟨9, 76, 751⟩,
    ⟨5, 11, 691⟩,
    ⟨56, 505019158607, 505019159237⟩,
    ⟨7, 29, 709⟩,
    ⟨4, 7, 691⟩,
    ⟨6, 18, 701⟩,
    ⟨2, 3, 691⟩,
    ⟨1, 1, 691⟩,
    ⟨21, 24476, 25147⟩,
    ⟨11, 199, 881⟩,
    ⟨8, 47, 733⟩,
    ⟨5, 11, 701⟩,
    ⟨10, 123, 809⟩,
    ⟨6, 18, 709⟩,
    ⟨4, 7, 701⟩,
    ⟨11, 199, 887⟩,
    ⟨2, 3, 701⟩,
    ⟨1, 1, 701⟩,
    ⟨9, 76, 769⟩,
    ⟨5, 11, 709⟩,
    ⟨8, 47, 743⟩,
    ⟨7, 29, 727⟩,
    ⟨4, 7, 709⟩,
    ⟨6, 18, 719⟩,
    ⟨2, 3, 709⟩,
    ⟨1, 1, 709⟩,
    ⟨10, 123, 823⟩,
    ⟨7, 29, 733⟩,
    ⟨8, 47, 751⟩,
    ⟨5, 11, 719⟩,
    ⟨10, 123, 827⟩,
    ⟨6, 18, 727⟩,
    ⟨4, 7, 719⟩,
    ⟨7, 29, 739⟩,
    ⟨2, 3, 719⟩,
    ⟨1, 1, 719⟩,
    ⟨9, 76, 787⟩,
    ⟨5, 11, 727⟩]

private theorem cert_15 : certifiedRows rows_15 :=
    ⟨⟨number_4, prime_677⟩,
    ⟨⟨number_11, prime_863⟩,
    ⟨⟨number_2, prime_677⟩,
    ⟨⟨number_1, prime_677⟩,
    ⟨⟨number_15, prime_2027⟩,
    ⟨⟨number_6, prime_691⟩,
    ⟨⟨number_4, prime_683⟩,
    ⟨⟨number_12, prime_991⟩,
    ⟨⟨number_2, prime_683⟩,
    ⟨⟨number_1, prime_683⟩,
    ⟨⟨number_9, prime_751⟩,
    ⟨⟨number_5, prime_691⟩,
    ⟨⟨number_56, prime_505019159237⟩,
    ⟨⟨number_7, prime_709⟩,
    ⟨⟨number_4, prime_691⟩,
    ⟨⟨number_6, prime_701⟩,
    ⟨⟨number_2, prime_691⟩,
    ⟨⟨number_1, prime_691⟩,
    ⟨⟨number_21, prime_25147⟩,
    ⟨⟨number_11, prime_881⟩,
    ⟨⟨number_8, prime_733⟩,
    ⟨⟨number_5, prime_701⟩,
    ⟨⟨number_10, prime_809⟩,
    ⟨⟨number_6, prime_709⟩,
    ⟨⟨number_4, prime_701⟩,
    ⟨⟨number_11, prime_887⟩,
    ⟨⟨number_2, prime_701⟩,
    ⟨⟨number_1, prime_701⟩,
    ⟨⟨number_9, prime_769⟩,
    ⟨⟨number_5, prime_709⟩,
    ⟨⟨number_8, prime_743⟩,
    ⟨⟨number_7, prime_727⟩,
    ⟨⟨number_4, prime_709⟩,
    ⟨⟨number_6, prime_719⟩,
    ⟨⟨number_2, prime_709⟩,
    ⟨⟨number_1, prime_709⟩,
    ⟨⟨number_10, prime_823⟩,
    ⟨⟨number_7, prime_733⟩,
    ⟨⟨number_8, prime_751⟩,
    ⟨⟨number_5, prime_719⟩,
    ⟨⟨number_10, prime_827⟩,
    ⟨⟨number_6, prime_727⟩,
    ⟨⟨number_4, prime_719⟩,
    ⟨⟨number_7, prime_739⟩,
    ⟨⟨number_2, prime_719⟩,
    ⟨⟨number_1, prime_719⟩,
    ⟨⟨number_9, prime_787⟩,
    ⟨⟨number_5, prime_727⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_15 (n : ℕ) (hlo : 674 ≤ n) (hhi : n ≤ 721) :
    0 < a n := by
  apply ofRows rows_15 cert_15 674 (by decide) n hlo
  change n < 722
  omega


-- Witnesses for 722 through 769, in order.
private def rows_16 : List Witness := [
    ⟨8, 47, 761⟩,
    ⟨11, 199, 911⟩,
    ⟨4, 7, 727⟩,
    ⟨23, 64079, 64781⟩,
    ⟨2, 3, 727⟩,
    ⟨1, 1, 727⟩,
    ⟨21, 24476, 25183⟩,
    ⟨7, 29, 751⟩,
    ⟨4, 7, 733⟩,
    ⟨6, 18, 743⟩,
    ⟨2, 3, 733⟩,
    ⟨1, 1, 733⟩,
    ⟨8, 47, 773⟩,
    ⟨7, 29, 757⟩,
    ⟨4, 7, 739⟩,
    ⟨5, 11, 743⟩,
    ⟨2, 3, 739⟩,
    ⟨1, 1, 739⟩,
    ⟨4, 7, 743⟩,
    ⟨11, 199, 929⟩,
    ⟨2, 3, 743⟩,
    ⟨1, 1, 743⟩,
    ⟨9, 76, 811⟩,
    ⟨5, 11, 751⟩,
    ⟨10, 123, 859⟩,
    ⟨7, 29, 769⟩,
    ⟨4, 7, 751⟩,
    ⟨6, 18, 761⟩,
    ⟨2, 3, 751⟩,
    ⟨1, 1, 751⟩,
    ⟨20, 15127, 15859⟩,
    ⟨11, 199, 941⟩,
    ⟨4, 7, 757⟩,
    ⟨5, 11, 761⟩,
    ⟨2, 3, 757⟩,
    ⟨1, 1, 757⟩,
    ⟨4, 7, 761⟩,
    ⟨11, 199, 947⟩,
    ⟨2, 3, 761⟩,
    ⟨1, 1, 761⟩,
    ⟨9, 76, 829⟩,
    ⟨5, 11, 769⟩,
    ⟨10, 123, 877⟩,
    ⟨7, 29, 787⟩,
    ⟨4, 7, 769⟩,
    ⟨5, 11, 773⟩,
    ⟨2, 3, 769⟩,
    ⟨1, 1, 769⟩]

private theorem cert_16 : certifiedRows rows_16 :=
    ⟨⟨number_8, prime_761⟩,
    ⟨⟨number_11, prime_911⟩,
    ⟨⟨number_4, prime_727⟩,
    ⟨⟨number_23, prime_64781⟩,
    ⟨⟨number_2, prime_727⟩,
    ⟨⟨number_1, prime_727⟩,
    ⟨⟨number_21, prime_25183⟩,
    ⟨⟨number_7, prime_751⟩,
    ⟨⟨number_4, prime_733⟩,
    ⟨⟨number_6, prime_743⟩,
    ⟨⟨number_2, prime_733⟩,
    ⟨⟨number_1, prime_733⟩,
    ⟨⟨number_8, prime_773⟩,
    ⟨⟨number_7, prime_757⟩,
    ⟨⟨number_4, prime_739⟩,
    ⟨⟨number_5, prime_743⟩,
    ⟨⟨number_2, prime_739⟩,
    ⟨⟨number_1, prime_739⟩,
    ⟨⟨number_4, prime_743⟩,
    ⟨⟨number_11, prime_929⟩,
    ⟨⟨number_2, prime_743⟩,
    ⟨⟨number_1, prime_743⟩,
    ⟨⟨number_9, prime_811⟩,
    ⟨⟨number_5, prime_751⟩,
    ⟨⟨number_10, prime_859⟩,
    ⟨⟨number_7, prime_769⟩,
    ⟨⟨number_4, prime_751⟩,
    ⟨⟨number_6, prime_761⟩,
    ⟨⟨number_2, prime_751⟩,
    ⟨⟨number_1, prime_751⟩,
    ⟨⟨number_20, prime_15859⟩,
    ⟨⟨number_11, prime_941⟩,
    ⟨⟨number_4, prime_757⟩,
    ⟨⟨number_5, prime_761⟩,
    ⟨⟨number_2, prime_757⟩,
    ⟨⟨number_1, prime_757⟩,
    ⟨⟨number_4, prime_761⟩,
    ⟨⟨number_11, prime_947⟩,
    ⟨⟨number_2, prime_761⟩,
    ⟨⟨number_1, prime_761⟩,
    ⟨⟨number_9, prime_829⟩,
    ⟨⟨number_5, prime_769⟩,
    ⟨⟨number_10, prime_877⟩,
    ⟨⟨number_7, prime_787⟩,
    ⟨⟨number_4, prime_769⟩,
    ⟨⟨number_5, prime_773⟩,
    ⟨⟨number_2, prime_769⟩,
    ⟨⟨number_1, prime_769⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_16 (n : ℕ) (hlo : 722 ≤ n) (hhi : n ≤ 769) :
    0 < a n := by
  apply ofRows rows_16 cert_16 722 (by decide) n hlo
  change n < 770
  omega


-- Witnesses for 770 through 817, in order.
private def rows_17 : List Witness := [
    ⟨4, 7, 773⟩,
    ⟨13, 521, 1279⟩,
    ⟨2, 3, 773⟩,
    ⟨1, 1, 773⟩,
    ⟨10, 123, 887⟩,
    ⟨6, 18, 787⟩,
    ⟨22, 39603, 40357⟩,
    ⟨12, 322, 1087⟩,
    ⟨14, 843, 1607⟩,
    ⟨11, 199, 967⟩,
    ⟨14, 843, 1609⟩,
    ⟨5, 11, 787⟩,
    ⟨8, 47, 821⟩,
    ⟨11, 199, 971⟩,
    ⟨4, 7, 787⟩,
    ⟨6, 18, 797⟩,
    ⟨2, 3, 787⟩,
    ⟨1, 1, 787⟩,
    ⟨8, 47, 827⟩,
    ⟨7, 29, 811⟩,
    ⟨8, 47, 829⟩,
    ⟨5, 11, 797⟩,
    ⟨9, 76, 859⟩,
    ⟨12, 322, 1103⟩,
    ⟨4, 7, 797⟩,
    ⟨11, 199, 983⟩,
    ⟨2, 3, 797⟩,
    ⟨1, 1, 797⟩,
    ⟨10, 123, 911⟩,
    ⟨6, 18, 811⟩,
    ⟨8, 47, 839⟩,
    ⟨7, 29, 823⟩,
    ⟨32, 4870847, 4871617⟩,
    ⟨5, 11, 809⟩,
    ⟨15, 1364, 2153⟩,
    ⟨5, 11, 811⟩,
    ⟨4, 7, 809⟩,
    ⟨7, 29, 829⟩,
    ⟨2, 3, 809⟩,
    ⟨1, 1, 809⟩,
    ⟨2, 3, 811⟩,
    ⟨1, 1, 811⟩,
    ⟨15, 1364, 2161⟩,
    ⟨12, 322, 1123⟩,
    ⟨8, 47, 853⟩,
    ⟨5, 11, 821⟩,
    ⟨9, 76, 883⟩,
    ⟨5, 11, 823⟩]

private theorem cert_17 : certifiedRows rows_17 :=
    ⟨⟨number_4, prime_773⟩,
    ⟨⟨number_13, prime_1279⟩,
    ⟨⟨number_2, prime_773⟩,
    ⟨⟨number_1, prime_773⟩,
    ⟨⟨number_10, prime_887⟩,
    ⟨⟨number_6, prime_787⟩,
    ⟨⟨number_22, prime_40357⟩,
    ⟨⟨number_12, prime_1087⟩,
    ⟨⟨number_14, prime_1607⟩,
    ⟨⟨number_11, prime_967⟩,
    ⟨⟨number_14, prime_1609⟩,
    ⟨⟨number_5, prime_787⟩,
    ⟨⟨number_8, prime_821⟩,
    ⟨⟨number_11, prime_971⟩,
    ⟨⟨number_4, prime_787⟩,
    ⟨⟨number_6, prime_797⟩,
    ⟨⟨number_2, prime_787⟩,
    ⟨⟨number_1, prime_787⟩,
    ⟨⟨number_8, prime_827⟩,
    ⟨⟨number_7, prime_811⟩,
    ⟨⟨number_8, prime_829⟩,
    ⟨⟨number_5, prime_797⟩,
    ⟨⟨number_9, prime_859⟩,
    ⟨⟨number_12, prime_1103⟩,
    ⟨⟨number_4, prime_797⟩,
    ⟨⟨number_11, prime_983⟩,
    ⟨⟨number_2, prime_797⟩,
    ⟨⟨number_1, prime_797⟩,
    ⟨⟨number_10, prime_911⟩,
    ⟨⟨number_6, prime_811⟩,
    ⟨⟨number_8, prime_839⟩,
    ⟨⟨number_7, prime_823⟩,
    ⟨⟨number_32, prime_4871617⟩,
    ⟨⟨number_5, prime_809⟩,
    ⟨⟨number_15, prime_2153⟩,
    ⟨⟨number_5, prime_811⟩,
    ⟨⟨number_4, prime_809⟩,
    ⟨⟨number_7, prime_829⟩,
    ⟨⟨number_2, prime_809⟩,
    ⟨⟨number_1, prime_809⟩,
    ⟨⟨number_2, prime_811⟩,
    ⟨⟨number_1, prime_811⟩,
    ⟨⟨number_15, prime_2161⟩,
    ⟨⟨number_12, prime_1123⟩,
    ⟨⟨number_8, prime_853⟩,
    ⟨⟨number_5, prime_821⟩,
    ⟨⟨number_9, prime_883⟩,
    ⟨⟨number_5, prime_823⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_17 (n : ℕ) (hlo : 770 ≤ n) (hhi : n ≤ 817) :
    0 < a n := by
  apply ofRows rows_17 cert_17 770 (by decide) n hlo
  change n < 818
  omega


-- Witnesses for 818 through 865, in order.
private def rows_18 : List Witness := [
    ⟨4, 7, 821⟩,
    ⟨12, 322, 1129⟩,
    ⟨2, 3, 821⟩,
    ⟨1, 1, 821⟩,
    ⟨2, 3, 823⟩,
    ⟨1, 1, 823⟩,
    ⟨4, 7, 827⟩,
    ⟨11, 199, 1013⟩,
    ⟨2, 3, 827⟩,
    ⟨1, 1, 827⟩,
    ⟨2, 3, 829⟩,
    ⟨1, 1, 829⟩,
    ⟨15, 1364, 2179⟩,
    ⟨7, 29, 853⟩,
    ⟨16, 2207, 3023⟩,
    ⟨5, 11, 839⟩,
    ⟨10, 123, 947⟩,
    ⟨7, 29, 857⟩,
    ⟨4, 7, 839⟩,
    ⟨7, 29, 859⟩,
    ⟨2, 3, 839⟩,
    ⟨1, 1, 839⟩,
    ⟨9, 76, 907⟩,
    ⟨6, 18, 853⟩,
    ⟨8, 47, 881⟩,
    ⟨11, 199, 1031⟩,
    ⟨8, 47, 883⟩,
    ⟨6, 18, 857⟩,
    ⟨16, 2207, 3037⟩,
    ⟨5, 11, 853⟩,
    ⟨8, 47, 887⟩,
    ⟨31, 3010349, 3011167⟩,
    ⟨4, 7, 853⟩,
    ⟨5, 11, 857⟩,
    ⟨2, 3, 853⟩,
    ⟨1, 1, 853⟩,
    ⟨4, 7, 857⟩,
    ⟨7, 29, 877⟩,
    ⟨2, 3, 857⟩,
    ⟨1, 1, 857⟩,
    ⟨2, 3, 859⟩,
    ⟨1, 1, 859⟩,
    ⟨4, 7, 863⟩,
    ⟨7, 29, 883⟩,
    ⟨2, 3, 863⟩,
    ⟨1, 1, 863⟩,
    ⟨10, 123, 977⟩,
    ⟨6, 18, 877⟩]

private theorem cert_18 : certifiedRows rows_18 :=
    ⟨⟨number_4, prime_821⟩,
    ⟨⟨number_12, prime_1129⟩,
    ⟨⟨number_2, prime_821⟩,
    ⟨⟨number_1, prime_821⟩,
    ⟨⟨number_2, prime_823⟩,
    ⟨⟨number_1, prime_823⟩,
    ⟨⟨number_4, prime_827⟩,
    ⟨⟨number_11, prime_1013⟩,
    ⟨⟨number_2, prime_827⟩,
    ⟨⟨number_1, prime_827⟩,
    ⟨⟨number_2, prime_829⟩,
    ⟨⟨number_1, prime_829⟩,
    ⟨⟨number_15, prime_2179⟩,
    ⟨⟨number_7, prime_853⟩,
    ⟨⟨number_16, prime_3023⟩,
    ⟨⟨number_5, prime_839⟩,
    ⟨⟨number_10, prime_947⟩,
    ⟨⟨number_7, prime_857⟩,
    ⟨⟨number_4, prime_839⟩,
    ⟨⟨number_7, prime_859⟩,
    ⟨⟨number_2, prime_839⟩,
    ⟨⟨number_1, prime_839⟩,
    ⟨⟨number_9, prime_907⟩,
    ⟨⟨number_6, prime_853⟩,
    ⟨⟨number_8, prime_881⟩,
    ⟨⟨number_11, prime_1031⟩,
    ⟨⟨number_8, prime_883⟩,
    ⟨⟨number_6, prime_857⟩,
    ⟨⟨number_16, prime_3037⟩,
    ⟨⟨number_5, prime_853⟩,
    ⟨⟨number_8, prime_887⟩,
    ⟨⟨number_31, prime_3011167⟩,
    ⟨⟨number_4, prime_853⟩,
    ⟨⟨number_5, prime_857⟩,
    ⟨⟨number_2, prime_853⟩,
    ⟨⟨number_1, prime_853⟩,
    ⟨⟨number_4, prime_857⟩,
    ⟨⟨number_7, prime_877⟩,
    ⟨⟨number_2, prime_857⟩,
    ⟨⟨number_1, prime_857⟩,
    ⟨⟨number_2, prime_859⟩,
    ⟨⟨number_1, prime_859⟩,
    ⟨⟨number_4, prime_863⟩,
    ⟨⟨number_7, prime_883⟩,
    ⟨⟨number_2, prime_863⟩,
    ⟨⟨number_1, prime_863⟩,
    ⟨⟨number_10, prime_977⟩,
    ⟨⟨number_6, prime_877⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_18 (n : ℕ) (hlo : 818 ≤ n) (hhi : n ≤ 865) :
    0 < a n := by
  apply ofRows rows_18 cert_18 818 (by decide) n hlo
  change n < 866
  omega


-- Witnesses for 866 through 913, in order.
private def rows_19 : List Witness := [
    ⟨20, 15127, 15973⟩,
    ⟨17, 3571, 4421⟩,
    ⟨8, 47, 907⟩,
    ⟨6, 18, 881⟩,
    ⟨9, 76, 937⟩,
    ⟨5, 11, 877⟩,
    ⟨8, 47, 911⟩,
    ⟨11, 199, 1061⟩,
    ⟨4, 7, 877⟩,
    ⟨5, 11, 881⟩,
    ⟨2, 3, 877⟩,
    ⟨1, 1, 877⟩,
    ⟨4, 7, 881⟩,
    ⟨24, 103682, 104537⟩,
    ⟨2, 3, 881⟩,
    ⟨1, 1, 881⟩,
    ⟨2, 3, 883⟩,
    ⟨1, 1, 883⟩,
    ⟨4, 7, 887⟩,
    ⟨7, 29, 907⟩,
    ⟨2, 3, 887⟩,
    ⟨1, 1, 887⟩,
    ⟨15, 1364, 2237⟩,
    ⟨7, 29, 911⟩,
    ⟨8, 47, 929⟩,
    ⟨12, 322, 1201⟩,
    ⟨14, 843, 1721⟩,
    ⟨17, 3571, 4447⟩,
    ⟨14, 843, 1723⟩,
    ⟨6, 18, 907⟩,
    ⟨10, 123, 1009⟩,
    ⟨7, 29, 919⟩,
    ⟨8, 47, 937⟩,
    ⟨6, 18, 911⟩,
    ⟨9, 76, 967⟩,
    ⟨5, 11, 907⟩,
    ⟨8, 47, 941⟩,
    ⟨11, 199, 1091⟩,
    ⟨4, 7, 907⟩,
    ⟨5, 11, 911⟩,
    ⟨2, 3, 907⟩,
    ⟨1, 1, 907⟩,
    ⟨4, 7, 911⟩,
    ⟨11, 199, 1097⟩,
    ⟨2, 3, 911⟩,
    ⟨1, 1, 911⟩,
    ⟨14, 843, 1741⟩,
    ⟨5, 11, 919⟩]

private theorem cert_19 : certifiedRows rows_19 :=
    ⟨⟨number_20, prime_15973⟩,
    ⟨⟨number_17, prime_4421⟩,
    ⟨⟨number_8, prime_907⟩,
    ⟨⟨number_6, prime_881⟩,
    ⟨⟨number_9, prime_937⟩,
    ⟨⟨number_5, prime_877⟩,
    ⟨⟨number_8, prime_911⟩,
    ⟨⟨number_11, prime_1061⟩,
    ⟨⟨number_4, prime_877⟩,
    ⟨⟨number_5, prime_881⟩,
    ⟨⟨number_2, prime_877⟩,
    ⟨⟨number_1, prime_877⟩,
    ⟨⟨number_4, prime_881⟩,
    ⟨⟨number_24, prime_104537⟩,
    ⟨⟨number_2, prime_881⟩,
    ⟨⟨number_1, prime_881⟩,
    ⟨⟨number_2, prime_883⟩,
    ⟨⟨number_1, prime_883⟩,
    ⟨⟨number_4, prime_887⟩,
    ⟨⟨number_7, prime_907⟩,
    ⟨⟨number_2, prime_887⟩,
    ⟨⟨number_1, prime_887⟩,
    ⟨⟨number_15, prime_2237⟩,
    ⟨⟨number_7, prime_911⟩,
    ⟨⟨number_8, prime_929⟩,
    ⟨⟨number_12, prime_1201⟩,
    ⟨⟨number_14, prime_1721⟩,
    ⟨⟨number_17, prime_4447⟩,
    ⟨⟨number_14, prime_1723⟩,
    ⟨⟨number_6, prime_907⟩,
    ⟨⟨number_10, prime_1009⟩,
    ⟨⟨number_7, prime_919⟩,
    ⟨⟨number_8, prime_937⟩,
    ⟨⟨number_6, prime_911⟩,
    ⟨⟨number_9, prime_967⟩,
    ⟨⟨number_5, prime_907⟩,
    ⟨⟨number_8, prime_941⟩,
    ⟨⟨number_11, prime_1091⟩,
    ⟨⟨number_4, prime_907⟩,
    ⟨⟨number_5, prime_911⟩,
    ⟨⟨number_2, prime_907⟩,
    ⟨⟨number_1, prime_907⟩,
    ⟨⟨number_4, prime_911⟩,
    ⟨⟨number_11, prime_1097⟩,
    ⟨⟨number_2, prime_911⟩,
    ⟨⟨number_1, prime_911⟩,
    ⟨⟨number_14, prime_1741⟩,
    ⟨⟨number_5, prime_919⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_19 (n : ℕ) (hlo : 866 ≤ n) (hhi : n ≤ 913) :
    0 < a n := by
  apply ofRows rows_19 cert_19 866 (by decide) n hlo
  change n < 914
  omega


-- Witnesses for 914 through 961, in order.
private def rows_20 : List Witness := [
    ⟨8, 47, 953⟩,
    ⟨7, 29, 937⟩,
    ⟨4, 7, 919⟩,
    ⟨6, 18, 929⟩,
    ⟨2, 3, 919⟩,
    ⟨1, 1, 919⟩,
    ⟨10, 123, 1033⟩,
    ⟨11, 199, 1109⟩,
    ⟨38, 87403803, 87404687⟩,
    ⟨5, 11, 929⟩,
    ⟨9, 76, 991⟩,
    ⟨6, 18, 937⟩,
    ⟨4, 7, 929⟩,
    ⟨12, 322, 1237⟩,
    ⟨2, 3, 929⟩,
    ⟨1, 1, 929⟩,
    ⟨9, 76, 997⟩,
    ⟨5, 11, 937⟩,
    ⟨8, 47, 971⟩,
    ⟨31, 3010349, 3011251⟩,
    ⟨4, 7, 937⟩,
    ⟨5, 11, 941⟩,
    ⟨2, 3, 937⟩,
    ⟨1, 1, 937⟩,
    ⟨4, 7, 941⟩,
    ⟨12, 322, 1249⟩,
    ⟨2, 3, 941⟩,
    ⟨1, 1, 941⟩,
    ⟨9, 76, 1009⟩,
    ⟨13, 521, 1451⟩,
    ⟨4, 7, 947⟩,
    ⟨7, 29, 967⟩,
    ⟨2, 3, 947⟩,
    ⟨1, 1, 947⟩,
    ⟨10, 123, 1061⟩,
    ⟨7, 29, 971⟩,
    ⟨4, 7, 953⟩,
    ⟨13, 521, 1459⟩,
    ⟨2, 3, 953⟩,
    ⟨1, 1, 953⟩,
    ⟨9, 76, 1021⟩,
    ⟨6, 18, 967⟩,
    ⟨10, 123, 1069⟩,
    ⟨35, 20633239, 20634161⟩,
    ⟨8, 47, 997⟩,
    ⟨6, 18, 971⟩,
    ⟨14, 843, 1789⟩,
    ⟨5, 11, 967⟩]

private theorem cert_20 : certifiedRows rows_20 :=
    ⟨⟨number_8, prime_953⟩,
    ⟨⟨number_7, prime_937⟩,
    ⟨⟨number_4, prime_919⟩,
    ⟨⟨number_6, prime_929⟩,
    ⟨⟨number_2, prime_919⟩,
    ⟨⟨number_1, prime_919⟩,
    ⟨⟨number_10, prime_1033⟩,
    ⟨⟨number_11, prime_1109⟩,
    ⟨⟨number_38, prime_87404687⟩,
    ⟨⟨number_5, prime_929⟩,
    ⟨⟨number_9, prime_991⟩,
    ⟨⟨number_6, prime_937⟩,
    ⟨⟨number_4, prime_929⟩,
    ⟨⟨number_12, prime_1237⟩,
    ⟨⟨number_2, prime_929⟩,
    ⟨⟨number_1, prime_929⟩,
    ⟨⟨number_9, prime_997⟩,
    ⟨⟨number_5, prime_937⟩,
    ⟨⟨number_8, prime_971⟩,
    ⟨⟨number_31, prime_3011251⟩,
    ⟨⟨number_4, prime_937⟩,
    ⟨⟨number_5, prime_941⟩,
    ⟨⟨number_2, prime_937⟩,
    ⟨⟨number_1, prime_937⟩,
    ⟨⟨number_4, prime_941⟩,
    ⟨⟨number_12, prime_1249⟩,
    ⟨⟨number_2, prime_941⟩,
    ⟨⟨number_1, prime_941⟩,
    ⟨⟨number_9, prime_1009⟩,
    ⟨⟨number_13, prime_1451⟩,
    ⟨⟨number_4, prime_947⟩,
    ⟨⟨number_7, prime_967⟩,
    ⟨⟨number_2, prime_947⟩,
    ⟨⟨number_1, prime_947⟩,
    ⟨⟨number_10, prime_1061⟩,
    ⟨⟨number_7, prime_971⟩,
    ⟨⟨number_4, prime_953⟩,
    ⟨⟨number_13, prime_1459⟩,
    ⟨⟨number_2, prime_953⟩,
    ⟨⟨number_1, prime_953⟩,
    ⟨⟨number_9, prime_1021⟩,
    ⟨⟨number_6, prime_967⟩,
    ⟨⟨number_10, prime_1069⟩,
    ⟨⟨number_35, prime_20634161⟩,
    ⟨⟨number_8, prime_997⟩,
    ⟨⟨number_6, prime_971⟩,
    ⟨⟨number_14, prime_1789⟩,
    ⟨⟨number_5, prime_967⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_20 (n : ℕ) (hlo : 914 ≤ n) (hhi : n ≤ 961) :
    0 < a n := by
  apply ofRows rows_20 cert_20 914 (by decide) n hlo
  change n < 962
  omega


-- Witnesses for 962 through 1009, in order.
private def rows_21 : List Witness := [
    ⟨15, 1364, 2311⟩,
    ⟨11, 199, 1151⟩,
    ⟨4, 7, 967⟩,
    ⟨5, 11, 971⟩,
    ⟨2, 3, 967⟩,
    ⟨1, 1, 967⟩,
    ⟨4, 7, 971⟩,
    ⟨7, 29, 991⟩,
    ⟨2, 3, 971⟩,
    ⟨1, 1, 971⟩,
    ⟨9, 76, 1039⟩,
    ⟨12, 322, 1283⟩,
    ⟨4, 7, 977⟩,
    ⟨7, 29, 997⟩,
    ⟨2, 3, 977⟩,
    ⟨1, 1, 977⟩,
    ⟨10, 123, 1091⟩,
    ⟨6, 18, 991⟩,
    ⟨4, 7, 983⟩,
    ⟨12, 322, 1291⟩,
    ⟨2, 3, 983⟩,
    ⟨1, 1, 983⟩,
    ⟨9, 76, 1051⟩,
    ⟨5, 11, 991⟩,
    ⟨44, 1568397607, 1568398549⟩,
    ⟨7, 29, 1009⟩,
    ⟨4, 7, 991⟩,
    ⟨59, 2139295485799, 2139295486729⟩,
    ⟨2, 3, 991⟩,
    ⟨1, 1, 991⟩,
    ⟨8, 47, 1031⟩,
    ⟨11, 199, 1181⟩,
    ⟨4, 7, 997⟩,
    ⟨17, 3571, 4549⟩,
    ⟨2, 3, 997⟩,
    ⟨1, 1, 997⟩,
    ⟨15, 1364, 2347⟩,
    ⟨7, 29, 1021⟩,
    ⟨8, 47, 1039⟩,
    ⟨6, 18, 1013⟩,
    ⟨9, 76, 1069⟩,
    ⟨5, 11, 1009⟩,
    ⟨10, 123, 1117⟩,
    ⟨11, 199, 1193⟩,
    ⟨4, 7, 1009⟩,
    ⟨5, 11, 1013⟩,
    ⟨2, 3, 1009⟩,
    ⟨1, 1, 1009⟩]

private theorem cert_21 : certifiedRows rows_21 :=
    ⟨⟨number_15, prime_2311⟩,
    ⟨⟨number_11, prime_1151⟩,
    ⟨⟨number_4, prime_967⟩,
    ⟨⟨number_5, prime_971⟩,
    ⟨⟨number_2, prime_967⟩,
    ⟨⟨number_1, prime_967⟩,
    ⟨⟨number_4, prime_971⟩,
    ⟨⟨number_7, prime_991⟩,
    ⟨⟨number_2, prime_971⟩,
    ⟨⟨number_1, prime_971⟩,
    ⟨⟨number_9, prime_1039⟩,
    ⟨⟨number_12, prime_1283⟩,
    ⟨⟨number_4, prime_977⟩,
    ⟨⟨number_7, prime_997⟩,
    ⟨⟨number_2, prime_977⟩,
    ⟨⟨number_1, prime_977⟩,
    ⟨⟨number_10, prime_1091⟩,
    ⟨⟨number_6, prime_991⟩,
    ⟨⟨number_4, prime_983⟩,
    ⟨⟨number_12, prime_1291⟩,
    ⟨⟨number_2, prime_983⟩,
    ⟨⟨number_1, prime_983⟩,
    ⟨⟨number_9, prime_1051⟩,
    ⟨⟨number_5, prime_991⟩,
    ⟨⟨number_44, prime_1568398549⟩,
    ⟨⟨number_7, prime_1009⟩,
    ⟨⟨number_4, prime_991⟩,
    ⟨⟨number_59, prime_2139295486729⟩,
    ⟨⟨number_2, prime_991⟩,
    ⟨⟨number_1, prime_991⟩,
    ⟨⟨number_8, prime_1031⟩,
    ⟨⟨number_11, prime_1181⟩,
    ⟨⟨number_4, prime_997⟩,
    ⟨⟨number_17, prime_4549⟩,
    ⟨⟨number_2, prime_997⟩,
    ⟨⟨number_1, prime_997⟩,
    ⟨⟨number_15, prime_2347⟩,
    ⟨⟨number_7, prime_1021⟩,
    ⟨⟨number_8, prime_1039⟩,
    ⟨⟨number_6, prime_1013⟩,
    ⟨⟨number_9, prime_1069⟩,
    ⟨⟨number_5, prime_1009⟩,
    ⟨⟨number_10, prime_1117⟩,
    ⟨⟨number_11, prime_1193⟩,
    ⟨⟨number_4, prime_1009⟩,
    ⟨⟨number_5, prime_1013⟩,
    ⟨⟨number_2, prime_1009⟩,
    ⟨⟨number_1, prime_1009⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_21 (n : ℕ) (hlo : 962 ≤ n) (hhi : n ≤ 1009) :
    0 < a n := by
  apply ofRows rows_21 cert_21 962 (by decide) n hlo
  change n < 1010
  omega


-- Witnesses for 1010 through 1057, in order.
private def rows_22 : List Witness := [
    ⟨4, 7, 1013⟩,
    ⟨7, 29, 1033⟩,
    ⟨2, 3, 1013⟩,
    ⟨1, 1, 1013⟩,
    ⟨21, 24476, 25469⟩,
    ⟨5, 11, 1021⟩,
    ⟨4, 7, 1019⟩,
    ⟨7, 29, 1039⟩,
    ⟨2, 3, 1019⟩,
    ⟨1, 1, 1019⟩,
    ⟨2, 3, 1021⟩,
    ⟨1, 1, 1021⟩,
    ⟨8, 47, 1061⟩,
    ⟨13, 521, 1531⟩,
    ⟨8, 47, 1063⟩,
    ⟨5, 11, 1031⟩,
    ⟨9, 76, 1093⟩,
    ⟨5, 11, 1033⟩,
    ⟨4, 7, 1031⟩,
    ⟨7, 29, 1051⟩,
    ⟨2, 3, 1031⟩,
    ⟨1, 1, 1031⟩,
    ⟨2, 3, 1033⟩,
    ⟨1, 1, 1033⟩,
    ⟨15, 1364, 2383⟩,
    ⟨11, 199, 1223⟩,
    ⟨4, 7, 1039⟩,
    ⟨6, 18, 1049⟩,
    ⟨2, 3, 1039⟩,
    ⟨1, 1, 1039⟩,
    ⟨10, 123, 1153⟩,
    ⟨7, 29, 1063⟩,
    ⟨9, 76, 1109⟩,
    ⟨5, 11, 1049⟩,
    ⟨14, 843, 1873⟩,
    ⟨5, 11, 1051⟩,
    ⟨4, 7, 1049⟩,
    ⟨7, 29, 1069⟩,
    ⟨2, 3, 1049⟩,
    ⟨1, 1, 1049⟩,
    ⟨2, 3, 1051⟩,
    ⟨1, 1, 1051⟩,
    ⟨8, 47, 1091⟩,
    ⟨24, 103682, 104711⟩,
    ⟨8, 47, 1093⟩,
    ⟨5, 11, 1061⟩,
    ⟨9, 76, 1123⟩,
    ⟨5, 11, 1063⟩]

private theorem cert_22 : certifiedRows rows_22 :=
    ⟨⟨number_4, prime_1013⟩,
    ⟨⟨number_7, prime_1033⟩,
    ⟨⟨number_2, prime_1013⟩,
    ⟨⟨number_1, prime_1013⟩,
    ⟨⟨number_21, prime_25469⟩,
    ⟨⟨number_5, prime_1021⟩,
    ⟨⟨number_4, prime_1019⟩,
    ⟨⟨number_7, prime_1039⟩,
    ⟨⟨number_2, prime_1019⟩,
    ⟨⟨number_1, prime_1019⟩,
    ⟨⟨number_2, prime_1021⟩,
    ⟨⟨number_1, prime_1021⟩,
    ⟨⟨number_8, prime_1061⟩,
    ⟨⟨number_13, prime_1531⟩,
    ⟨⟨number_8, prime_1063⟩,
    ⟨⟨number_5, prime_1031⟩,
    ⟨⟨number_9, prime_1093⟩,
    ⟨⟨number_5, prime_1033⟩,
    ⟨⟨number_4, prime_1031⟩,
    ⟨⟨number_7, prime_1051⟩,
    ⟨⟨number_2, prime_1031⟩,
    ⟨⟨number_1, prime_1031⟩,
    ⟨⟨number_2, prime_1033⟩,
    ⟨⟨number_1, prime_1033⟩,
    ⟨⟨number_15, prime_2383⟩,
    ⟨⟨number_11, prime_1223⟩,
    ⟨⟨number_4, prime_1039⟩,
    ⟨⟨number_6, prime_1049⟩,
    ⟨⟨number_2, prime_1039⟩,
    ⟨⟨number_1, prime_1039⟩,
    ⟨⟨number_10, prime_1153⟩,
    ⟨⟨number_7, prime_1063⟩,
    ⟨⟨number_9, prime_1109⟩,
    ⟨⟨number_5, prime_1049⟩,
    ⟨⟨number_14, prime_1873⟩,
    ⟨⟨number_5, prime_1051⟩,
    ⟨⟨number_4, prime_1049⟩,
    ⟨⟨number_7, prime_1069⟩,
    ⟨⟨number_2, prime_1049⟩,
    ⟨⟨number_1, prime_1049⟩,
    ⟨⟨number_2, prime_1051⟩,
    ⟨⟨number_1, prime_1051⟩,
    ⟨⟨number_8, prime_1091⟩,
    ⟨⟨number_24, prime_104711⟩,
    ⟨⟨number_8, prime_1093⟩,
    ⟨⟨number_5, prime_1061⟩,
    ⟨⟨number_9, prime_1123⟩,
    ⟨⟨number_5, prime_1063⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_22 (n : ℕ) (hlo : 1010 ≤ n) (hhi : n ≤ 1057) :
    0 < a n := by
  apply ofRows rows_22 cert_22 1010 (by decide) n hlo
  change n < 1058
  omega


-- Witnesses for 1058 through 1105, in order.
private def rows_23 : List Witness := [
    ⟨4, 7, 1061⟩,
    ⟨13, 521, 1567⟩,
    ⟨2, 3, 1061⟩,
    ⟨1, 1, 1061⟩,
    ⟨2, 3, 1063⟩,
    ⟨1, 1, 1063⟩,
    ⟨8, 47, 1103⟩,
    ⟨7, 29, 1087⟩,
    ⟨4, 7, 1069⟩,
    ⟨17, 3571, 4621⟩,
    ⟨2, 3, 1069⟩,
    ⟨1, 1, 1069⟩,
    ⟨8, 47, 1109⟩,
    ⟨7, 29, 1093⟩,
    ⟨14, 843, 1901⟩,
    ⟨18, 5778, 6833⟩,
    ⟨10, 123, 1187⟩,
    ⟨6, 18, 1087⟩,
    ⟨20, 15127, 16183⟩,
    ⟨36, 33385282, 33386323⟩,
    ⟨8, 47, 1117⟩,
    ⟨6, 18, 1091⟩,
    ⟨10, 123, 1193⟩,
    ⟨5, 11, 1087⟩,
    ⟨20, 15127, 16189⟩,
    ⟨17, 3571, 4637⟩,
    ⟨4, 7, 1087⟩,
    ⟨5, 11, 1091⟩,
    ⟨2, 3, 1087⟩,
    ⟨1, 1, 1087⟩,
    ⟨4, 7, 1091⟩,
    ⟨11, 199, 1277⟩,
    ⟨2, 3, 1091⟩,
    ⟨1, 1, 1091⟩,
    ⟨2, 3, 1093⟩,
    ⟨1, 1, 1093⟩,
    ⟨4, 7, 1097⟩,
    ⟨7, 29, 1117⟩,
    ⟨2, 3, 1097⟩,
    ⟨1, 1, 1097⟩,
    ⟨15, 1364, 2447⟩,
    ⟨12, 322, 1409⟩,
    ⟨4, 7, 1103⟩,
    ⟨7, 29, 1123⟩,
    ⟨2, 3, 1103⟩,
    ⟨1, 1, 1103⟩,
    ⟨9, 76, 1171⟩,
    ⟨6, 18, 1117⟩]

private theorem cert_23 : certifiedRows rows_23 :=
    ⟨⟨number_4, prime_1061⟩,
    ⟨⟨number_13, prime_1567⟩,
    ⟨⟨number_2, prime_1061⟩,
    ⟨⟨number_1, prime_1061⟩,
    ⟨⟨number_2, prime_1063⟩,
    ⟨⟨number_1, prime_1063⟩,
    ⟨⟨number_8, prime_1103⟩,
    ⟨⟨number_7, prime_1087⟩,
    ⟨⟨number_4, prime_1069⟩,
    ⟨⟨number_17, prime_4621⟩,
    ⟨⟨number_2, prime_1069⟩,
    ⟨⟨number_1, prime_1069⟩,
    ⟨⟨number_8, prime_1109⟩,
    ⟨⟨number_7, prime_1093⟩,
    ⟨⟨number_14, prime_1901⟩,
    ⟨⟨number_18, prime_6833⟩,
    ⟨⟨number_10, prime_1187⟩,
    ⟨⟨number_6, prime_1087⟩,
    ⟨⟨number_20, prime_16183⟩,
    ⟨⟨number_36, prime_33386323⟩,
    ⟨⟨number_8, prime_1117⟩,
    ⟨⟨number_6, prime_1091⟩,
    ⟨⟨number_10, prime_1193⟩,
    ⟨⟨number_5, prime_1087⟩,
    ⟨⟨number_20, prime_16189⟩,
    ⟨⟨number_17, prime_4637⟩,
    ⟨⟨number_4, prime_1087⟩,
    ⟨⟨number_5, prime_1091⟩,
    ⟨⟨number_2, prime_1087⟩,
    ⟨⟨number_1, prime_1087⟩,
    ⟨⟨number_4, prime_1091⟩,
    ⟨⟨number_11, prime_1277⟩,
    ⟨⟨number_2, prime_1091⟩,
    ⟨⟨number_1, prime_1091⟩,
    ⟨⟨number_2, prime_1093⟩,
    ⟨⟨number_1, prime_1093⟩,
    ⟨⟨number_4, prime_1097⟩,
    ⟨⟨number_7, prime_1117⟩,
    ⟨⟨number_2, prime_1097⟩,
    ⟨⟨number_1, prime_1097⟩,
    ⟨⟨number_15, prime_2447⟩,
    ⟨⟨number_12, prime_1409⟩,
    ⟨⟨number_4, prime_1103⟩,
    ⟨⟨number_7, prime_1123⟩,
    ⟨⟨number_2, prime_1103⟩,
    ⟨⟨number_1, prime_1103⟩,
    ⟨⟨number_9, prime_1171⟩,
    ⟨⟨number_6, prime_1117⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_23 (n : ℕ) (hlo : 1058 ≤ n) (hhi : n ≤ 1105) :
    0 < a n := by
  apply ofRows rows_23 cert_23 1058 (by decide) n hlo
  change n < 1106
  omega


-- Witnesses for 1106 through 1153, in order.
private def rows_24 : List Witness := [
    ⟨4, 7, 1109⟩,
    ⟨7, 29, 1129⟩,
    ⟨2, 3, 1109⟩,
    ⟨1, 1, 1109⟩,
    ⟨10, 123, 1223⟩,
    ⟨5, 11, 1117⟩,
    ⟨8, 47, 1151⟩,
    ⟨11, 199, 1301⟩,
    ⟨4, 7, 1117⟩,
    ⟨11, 199, 1303⟩,
    ⟨2, 3, 1117⟩,
    ⟨1, 1, 1117⟩,
    ⟨10, 123, 1231⟩,
    ⟨11, 199, 1307⟩,
    ⟨4, 7, 1123⟩,
    ⟨24, 103682, 104779⟩,
    ⟨2, 3, 1123⟩,
    ⟨1, 1, 1123⟩,
    ⟨8, 47, 1163⟩,
    ⟨17, 3571, 4679⟩,
    ⟨4, 7, 1129⟩,
    ⟨19, 9349, 10457⟩,
    ⟨2, 3, 1129⟩,
    ⟨1, 1, 1129⟩,
    ⟨28, 710647, 711749⟩,
    ⟨7, 29, 1153⟩,
    ⟨8, 47, 1171⟩,
    ⟨11, 199, 1321⟩,
    ⟨9, 76, 1201⟩,
    ⟨29, 1149851, 1150957⟩,
    ⟨10, 123, 1249⟩,
    ⟨12, 322, 1447⟩,
    ⟨16, 2207, 3329⟩,
    ⟨6, 18, 1151⟩,
    ⟨16, 2207, 3331⟩,
    ⟨6, 18, 1153⟩,
    ⟨8, 47, 1181⟩,
    ⟨12, 322, 1453⟩,
    ⟨14, 843, 1973⟩,
    ⟨5, 11, 1151⟩,
    ⟨9, 76, 1213⟩,
    ⟨5, 11, 1153⟩,
    ⟨4, 7, 1151⟩,
    ⟨7, 29, 1171⟩,
    ⟨2, 3, 1151⟩,
    ⟨1, 1, 1151⟩,
    ⟨2, 3, 1153⟩,
    ⟨1, 1, 1153⟩]

private theorem cert_24 : certifiedRows rows_24 :=
    ⟨⟨number_4, prime_1109⟩,
    ⟨⟨number_7, prime_1129⟩,
    ⟨⟨number_2, prime_1109⟩,
    ⟨⟨number_1, prime_1109⟩,
    ⟨⟨number_10, prime_1223⟩,
    ⟨⟨number_5, prime_1117⟩,
    ⟨⟨number_8, prime_1151⟩,
    ⟨⟨number_11, prime_1301⟩,
    ⟨⟨number_4, prime_1117⟩,
    ⟨⟨number_11, prime_1303⟩,
    ⟨⟨number_2, prime_1117⟩,
    ⟨⟨number_1, prime_1117⟩,
    ⟨⟨number_10, prime_1231⟩,
    ⟨⟨number_11, prime_1307⟩,
    ⟨⟨number_4, prime_1123⟩,
    ⟨⟨number_24, prime_104779⟩,
    ⟨⟨number_2, prime_1123⟩,
    ⟨⟨number_1, prime_1123⟩,
    ⟨⟨number_8, prime_1163⟩,
    ⟨⟨number_17, prime_4679⟩,
    ⟨⟨number_4, prime_1129⟩,
    ⟨⟨number_19, prime_10457⟩,
    ⟨⟨number_2, prime_1129⟩,
    ⟨⟨number_1, prime_1129⟩,
    ⟨⟨number_28, prime_711749⟩,
    ⟨⟨number_7, prime_1153⟩,
    ⟨⟨number_8, prime_1171⟩,
    ⟨⟨number_11, prime_1321⟩,
    ⟨⟨number_9, prime_1201⟩,
    ⟨⟨number_29, prime_1150957⟩,
    ⟨⟨number_10, prime_1249⟩,
    ⟨⟨number_12, prime_1447⟩,
    ⟨⟨number_16, prime_3329⟩,
    ⟨⟨number_6, prime_1151⟩,
    ⟨⟨number_16, prime_3331⟩,
    ⟨⟨number_6, prime_1153⟩,
    ⟨⟨number_8, prime_1181⟩,
    ⟨⟨number_12, prime_1453⟩,
    ⟨⟨number_14, prime_1973⟩,
    ⟨⟨number_5, prime_1151⟩,
    ⟨⟨number_9, prime_1213⟩,
    ⟨⟨number_5, prime_1153⟩,
    ⟨⟨number_4, prime_1151⟩,
    ⟨⟨number_7, prime_1171⟩,
    ⟨⟨number_2, prime_1151⟩,
    ⟨⟨number_1, prime_1151⟩,
    ⟨⟨number_2, prime_1153⟩,
    ⟨⟨number_1, prime_1153⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_24 (n : ℕ) (hlo : 1106 ≤ n) (hhi : n ≤ 1153) :
    0 < a n := by
  apply ofRows rows_24 cert_24 1106 (by decide) n hlo
  change n < 1154
  omega


-- Witnesses for 1154 through 1201, in order.
private def rows_25 : List Witness := [
    ⟨8, 47, 1193⟩,
    ⟨13, 521, 1663⟩,
    ⟨9, 76, 1223⟩,
    ⟨5, 11, 1163⟩,
    ⟨14, 843, 1987⟩,
    ⟨6, 18, 1171⟩,
    ⟨4, 7, 1163⟩,
    ⟨12, 322, 1471⟩,
    ⟨2, 3, 1163⟩,
    ⟨1, 1, 1163⟩,
    ⟨9, 76, 1231⟩,
    ⟨5, 11, 1171⟩,
    ⟨10, 123, 1279⟩,
    ⟨17, 3571, 4721⟩,
    ⟨4, 7, 1171⟩,
    ⟨6, 18, 1181⟩,
    ⟨2, 3, 1171⟩,
    ⟨1, 1, 1171⟩,
    ⟨15, 1364, 2521⟩,
    ⟨11, 199, 1361⟩,
    ⟨8, 47, 1213⟩,
    ⟨5, 11, 1181⟩,
    ⟨10, 123, 1289⟩,
    ⟨12, 322, 1487⟩,
    ⟨4, 7, 1181⟩,
    ⟨7, 29, 1201⟩,
    ⟨2, 3, 1181⟩,
    ⟨1, 1, 1181⟩,
    ⟨9, 76, 1249⟩,
    ⟨12, 322, 1493⟩,
    ⟨4, 7, 1187⟩,
    ⟨11, 199, 1373⟩,
    ⟨2, 3, 1187⟩,
    ⟨1, 1, 1187⟩,
    ⟨10, 123, 1301⟩,
    ⟨6, 18, 1201⟩,
    ⟨4, 7, 1193⟩,
    ⟨7, 29, 1213⟩,
    ⟨2, 3, 1193⟩,
    ⟨1, 1, 1193⟩,
    ⟨10, 123, 1307⟩,
    ⟨5, 11, 1201⟩,
    ⟨45, 2537720636, 2537721787⟩,
    ⟨17, 3571, 4751⟩,
    ⟨4, 7, 1201⟩,
    ⟨18, 5778, 6959⟩,
    ⟨2, 3, 1201⟩,
    ⟨1, 1, 1201⟩]

private theorem cert_25 : certifiedRows rows_25 :=
    ⟨⟨number_8, prime_1193⟩,
    ⟨⟨number_13, prime_1663⟩,
    ⟨⟨number_9, prime_1223⟩,
    ⟨⟨number_5, prime_1163⟩,
    ⟨⟨number_14, prime_1987⟩,
    ⟨⟨number_6, prime_1171⟩,
    ⟨⟨number_4, prime_1163⟩,
    ⟨⟨number_12, prime_1471⟩,
    ⟨⟨number_2, prime_1163⟩,
    ⟨⟨number_1, prime_1163⟩,
    ⟨⟨number_9, prime_1231⟩,
    ⟨⟨number_5, prime_1171⟩,
    ⟨⟨number_10, prime_1279⟩,
    ⟨⟨number_17, prime_4721⟩,
    ⟨⟨number_4, prime_1171⟩,
    ⟨⟨number_6, prime_1181⟩,
    ⟨⟨number_2, prime_1171⟩,
    ⟨⟨number_1, prime_1171⟩,
    ⟨⟨number_15, prime_2521⟩,
    ⟨⟨number_11, prime_1361⟩,
    ⟨⟨number_8, prime_1213⟩,
    ⟨⟨number_5, prime_1181⟩,
    ⟨⟨number_10, prime_1289⟩,
    ⟨⟨number_12, prime_1487⟩,
    ⟨⟨number_4, prime_1181⟩,
    ⟨⟨number_7, prime_1201⟩,
    ⟨⟨number_2, prime_1181⟩,
    ⟨⟨number_1, prime_1181⟩,
    ⟨⟨number_9, prime_1249⟩,
    ⟨⟨number_12, prime_1493⟩,
    ⟨⟨number_4, prime_1187⟩,
    ⟨⟨number_11, prime_1373⟩,
    ⟨⟨number_2, prime_1187⟩,
    ⟨⟨number_1, prime_1187⟩,
    ⟨⟨number_10, prime_1301⟩,
    ⟨⟨number_6, prime_1201⟩,
    ⟨⟨number_4, prime_1193⟩,
    ⟨⟨number_7, prime_1213⟩,
    ⟨⟨number_2, prime_1193⟩,
    ⟨⟨number_1, prime_1193⟩,
    ⟨⟨number_10, prime_1307⟩,
    ⟨⟨number_5, prime_1201⟩,
    ⟨⟨number_45, prime_2537721787⟩,
    ⟨⟨number_17, prime_4751⟩,
    ⟨⟨number_4, prime_1201⟩,
    ⟨⟨number_18, prime_6959⟩,
    ⟨⟨number_2, prime_1201⟩,
    ⟨⟨number_1, prime_1201⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_25 (n : ℕ) (hlo : 1154 ≤ n) (hhi : n ≤ 1201) :
    0 < a n := by
  apply ofRows rows_25 cert_25 1154 (by decide) n hlo
  change n < 1202
  omega


-- Witnesses for 1202 through 1249, in order.
private def rows_26 : List Witness := [
    ⟨15, 1364, 2551⟩,
    ⟨35, 20633239, 20634407⟩,
    ⟨26, 271443, 272621⟩,
    ⟨6, 18, 1217⟩,
    ⟨10, 123, 1319⟩,
    ⟨5, 11, 1213⟩,
    ⟨10, 123, 1321⟩,
    ⟨7, 29, 1231⟩,
    ⟨4, 7, 1213⟩,
    ⟨5, 11, 1217⟩,
    ⟨2, 3, 1213⟩,
    ⟨1, 1, 1213⟩,
    ⟨4, 7, 1217⟩,
    ⟨7, 29, 1237⟩,
    ⟨2, 3, 1217⟩,
    ⟨1, 1, 1217⟩,
    ⟨21, 24476, 25673⟩,
    ⟨6, 18, 1231⟩,
    ⟨4, 7, 1223⟩,
    ⟨11, 199, 1409⟩,
    ⟨2, 3, 1223⟩,
    ⟨1, 1, 1223⟩,
    ⟨9, 76, 1291⟩,
    ⟨5, 11, 1231⟩,
    ⟨4, 7, 1229⟩,
    ⟨7, 29, 1249⟩,
    ⟨2, 3, 1229⟩,
    ⟨1, 1, 1229⟩,
    ⟨2, 3, 1231⟩,
    ⟨1, 1, 1231⟩,
    ⟨20, 15127, 16339⟩,
    ⟨12, 322, 1543⟩,
    ⟨4, 7, 1237⟩,
    ⟨11, 199, 1423⟩,
    ⟨2, 3, 1237⟩,
    ⟨1, 1, 1237⟩,
    ⟨8, 47, 1277⟩,
    ⟨11, 199, 1427⟩,
    ⟨8, 47, 1279⟩,
    ⟨11, 199, 1429⟩,
    ⟨15, 1364, 2591⟩,
    ⟨5, 11, 1249⟩,
    ⟨8, 47, 1283⟩,
    ⟨11, 199, 1433⟩,
    ⟨4, 7, 1249⟩,
    ⟨6, 18, 1259⟩,
    ⟨2, 3, 1249⟩,
    ⟨1, 1, 1249⟩]

private theorem cert_26 : certifiedRows rows_26 :=
    ⟨⟨number_15, prime_2551⟩,
    ⟨⟨number_35, prime_20634407⟩,
    ⟨⟨number_26, prime_272621⟩,
    ⟨⟨number_6, prime_1217⟩,
    ⟨⟨number_10, prime_1319⟩,
    ⟨⟨number_5, prime_1213⟩,
    ⟨⟨number_10, prime_1321⟩,
    ⟨⟨number_7, prime_1231⟩,
    ⟨⟨number_4, prime_1213⟩,
    ⟨⟨number_5, prime_1217⟩,
    ⟨⟨number_2, prime_1213⟩,
    ⟨⟨number_1, prime_1213⟩,
    ⟨⟨number_4, prime_1217⟩,
    ⟨⟨number_7, prime_1237⟩,
    ⟨⟨number_2, prime_1217⟩,
    ⟨⟨number_1, prime_1217⟩,
    ⟨⟨number_21, prime_25673⟩,
    ⟨⟨number_6, prime_1231⟩,
    ⟨⟨number_4, prime_1223⟩,
    ⟨⟨number_11, prime_1409⟩,
    ⟨⟨number_2, prime_1223⟩,
    ⟨⟨number_1, prime_1223⟩,
    ⟨⟨number_9, prime_1291⟩,
    ⟨⟨number_5, prime_1231⟩,
    ⟨⟨number_4, prime_1229⟩,
    ⟨⟨number_7, prime_1249⟩,
    ⟨⟨number_2, prime_1229⟩,
    ⟨⟨number_1, prime_1229⟩,
    ⟨⟨number_2, prime_1231⟩,
    ⟨⟨number_1, prime_1231⟩,
    ⟨⟨number_20, prime_16339⟩,
    ⟨⟨number_12, prime_1543⟩,
    ⟨⟨number_4, prime_1237⟩,
    ⟨⟨number_11, prime_1423⟩,
    ⟨⟨number_2, prime_1237⟩,
    ⟨⟨number_1, prime_1237⟩,
    ⟨⟨number_8, prime_1277⟩,
    ⟨⟨number_11, prime_1427⟩,
    ⟨⟨number_8, prime_1279⟩,
    ⟨⟨number_11, prime_1429⟩,
    ⟨⟨number_15, prime_2591⟩,
    ⟨⟨number_5, prime_1249⟩,
    ⟨⟨number_8, prime_1283⟩,
    ⟨⟨number_11, prime_1433⟩,
    ⟨⟨number_4, prime_1249⟩,
    ⟨⟨number_6, prime_1259⟩,
    ⟨⟨number_2, prime_1249⟩,
    ⟨⟨number_1, prime_1249⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_26 (n : ℕ) (hlo : 1202 ≤ n) (hhi : n ≤ 1249) :
    0 < a n := by
  apply ofRows rows_26 cert_26 1202 (by decide) n hlo
  change n < 1250
  omega


-- Witnesses for 1250 through 1297, in order.
private def rows_27 : List Witness := [
    ⟨8, 47, 1289⟩,
    ⟨11, 199, 1439⟩,
    ⟨8, 47, 1291⟩,
    ⟨5, 11, 1259⟩,
    ⟨9, 76, 1321⟩,
    ⟨7, 29, 1277⟩,
    ⟨4, 7, 1259⟩,
    ⟨7, 29, 1279⟩,
    ⟨2, 3, 1259⟩,
    ⟨1, 1, 1259⟩,
    ⟨9, 76, 1327⟩,
    ⟨7, 29, 1283⟩,
    ⟨8, 47, 1301⟩,
    ⟨11, 199, 1451⟩,
    ⟨8, 47, 1303⟩,
    ⟨6, 18, 1277⟩,
    ⟨16, 2207, 3457⟩,
    ⟨6, 18, 1279⟩,
    ⟨8, 47, 1307⟩,
    ⟨7, 29, 1291⟩,
    ⟨14, 843, 2099⟩,
    ⟨5, 11, 1277⟩,
    ⟨15, 1364, 2621⟩,
    ⟨5, 11, 1279⟩,
    ⟨4, 7, 1277⟩,
    ⟨7, 29, 1297⟩,
    ⟨2, 3, 1277⟩,
    ⟨1, 1, 1277⟩,
    ⟨2, 3, 1279⟩,
    ⟨1, 1, 1279⟩,
    ⟨4, 7, 1283⟩,
    ⟨7, 29, 1303⟩,
    ⟨2, 3, 1283⟩,
    ⟨1, 1, 1283⟩,
    ⟨14, 843, 2113⟩,
    ⟨5, 11, 1291⟩,
    ⟨4, 7, 1289⟩,
    ⟨12, 322, 1597⟩,
    ⟨2, 3, 1289⟩,
    ⟨1, 1, 1289⟩,
    ⟨2, 3, 1291⟩,
    ⟨1, 1, 1291⟩,
    ⟨21, 24476, 25747⟩,
    ⟨11, 199, 1481⟩,
    ⟨4, 7, 1297⟩,
    ⟨5, 11, 1301⟩,
    ⟨2, 3, 1297⟩,
    ⟨1, 1, 1297⟩]

private theorem cert_27 : certifiedRows rows_27 :=
    ⟨⟨number_8, prime_1289⟩,
    ⟨⟨number_11, prime_1439⟩,
    ⟨⟨number_8, prime_1291⟩,
    ⟨⟨number_5, prime_1259⟩,
    ⟨⟨number_9, prime_1321⟩,
    ⟨⟨number_7, prime_1277⟩,
    ⟨⟨number_4, prime_1259⟩,
    ⟨⟨number_7, prime_1279⟩,
    ⟨⟨number_2, prime_1259⟩,
    ⟨⟨number_1, prime_1259⟩,
    ⟨⟨number_9, prime_1327⟩,
    ⟨⟨number_7, prime_1283⟩,
    ⟨⟨number_8, prime_1301⟩,
    ⟨⟨number_11, prime_1451⟩,
    ⟨⟨number_8, prime_1303⟩,
    ⟨⟨number_6, prime_1277⟩,
    ⟨⟨number_16, prime_3457⟩,
    ⟨⟨number_6, prime_1279⟩,
    ⟨⟨number_8, prime_1307⟩,
    ⟨⟨number_7, prime_1291⟩,
    ⟨⟨number_14, prime_2099⟩,
    ⟨⟨number_5, prime_1277⟩,
    ⟨⟨number_15, prime_2621⟩,
    ⟨⟨number_5, prime_1279⟩,
    ⟨⟨number_4, prime_1277⟩,
    ⟨⟨number_7, prime_1297⟩,
    ⟨⟨number_2, prime_1277⟩,
    ⟨⟨number_1, prime_1277⟩,
    ⟨⟨number_2, prime_1279⟩,
    ⟨⟨number_1, prime_1279⟩,
    ⟨⟨number_4, prime_1283⟩,
    ⟨⟨number_7, prime_1303⟩,
    ⟨⟨number_2, prime_1283⟩,
    ⟨⟨number_1, prime_1283⟩,
    ⟨⟨number_14, prime_2113⟩,
    ⟨⟨number_5, prime_1291⟩,
    ⟨⟨number_4, prime_1289⟩,
    ⟨⟨number_12, prime_1597⟩,
    ⟨⟨number_2, prime_1289⟩,
    ⟨⟨number_1, prime_1289⟩,
    ⟨⟨number_2, prime_1291⟩,
    ⟨⟨number_1, prime_1291⟩,
    ⟨⟨number_21, prime_25747⟩,
    ⟨⟨number_11, prime_1481⟩,
    ⟨⟨number_4, prime_1297⟩,
    ⟨⟨number_5, prime_1301⟩,
    ⟨⟨number_2, prime_1297⟩,
    ⟨⟨number_1, prime_1297⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_27 (n : ℕ) (hlo : 1250 ≤ n) (hhi : n ≤ 1297) :
    0 < a n := by
  apply ofRows rows_27 cert_27 1250 (by decide) n hlo
  change n < 1298
  omega


-- Witnesses for 1298 through 1345, in order.
private def rows_28 : List Witness := [
    ⟨4, 7, 1301⟩,
    ⟨7, 29, 1321⟩,
    ⟨2, 3, 1301⟩,
    ⟨1, 1, 1301⟩,
    ⟨2, 3, 1303⟩,
    ⟨1, 1, 1303⟩,
    ⟨4, 7, 1307⟩,
    ⟨7, 29, 1327⟩,
    ⟨2, 3, 1307⟩,
    ⟨1, 1, 1307⟩,
    ⟨14, 843, 2137⟩,
    ⟨6, 18, 1321⟩,
    ⟨10, 123, 1423⟩,
    ⟨11, 199, 1499⟩,
    ⟨14, 843, 2141⟩,
    ⟨5, 11, 1319⟩,
    ⟨9, 76, 1381⟩,
    ⟨5, 11, 1321⟩,
    ⟨4, 7, 1319⟩,
    ⟨12, 322, 1627⟩,
    ⟨2, 3, 1319⟩,
    ⟨1, 1, 1319⟩,
    ⟨2, 3, 1321⟩,
    ⟨1, 1, 1321⟩,
    ⟨8, 47, 1361⟩,
    ⟨11, 199, 1511⟩,
    ⟨4, 7, 1327⟩,
    ⟨23, 64079, 65381⟩,
    ⟨2, 3, 1327⟩,
    ⟨1, 1, 1327⟩,
    ⟨8, 47, 1367⟩,
    ⟨24, 103682, 104987⟩,
    ⟨27, 439204, 440507⟩,
    ⟨25, 167761, 169067⟩,
    ⟨9, 76, 1399⟩,
    ⟨19, 9349, 10663⟩,
    ⟨8, 47, 1373⟩,
    ⟨11, 199, 1523⟩,
    ⟨16, 2207, 3527⟩,
    ⟨19, 9349, 10667⟩,
    ⟨10, 123, 1451⟩,
    ⟨7, 29, 1361⟩,
    ⟨10, 123, 1453⟩,
    ⟨24, 103682, 104999⟩,
    ⟨8, 47, 1381⟩,
    ⟨11, 199, 1531⟩,
    ⟨15, 1364, 2693⟩,
    ⟨7, 29, 1367⟩]

private theorem cert_28 : certifiedRows rows_28 :=
    ⟨⟨number_4, prime_1301⟩,
    ⟨⟨number_7, prime_1321⟩,
    ⟨⟨number_2, prime_1301⟩,
    ⟨⟨number_1, prime_1301⟩,
    ⟨⟨number_2, prime_1303⟩,
    ⟨⟨number_1, prime_1303⟩,
    ⟨⟨number_4, prime_1307⟩,
    ⟨⟨number_7, prime_1327⟩,
    ⟨⟨number_2, prime_1307⟩,
    ⟨⟨number_1, prime_1307⟩,
    ⟨⟨number_14, prime_2137⟩,
    ⟨⟨number_6, prime_1321⟩,
    ⟨⟨number_10, prime_1423⟩,
    ⟨⟨number_11, prime_1499⟩,
    ⟨⟨number_14, prime_2141⟩,
    ⟨⟨number_5, prime_1319⟩,
    ⟨⟨number_9, prime_1381⟩,
    ⟨⟨number_5, prime_1321⟩,
    ⟨⟨number_4, prime_1319⟩,
    ⟨⟨number_12, prime_1627⟩,
    ⟨⟨number_2, prime_1319⟩,
    ⟨⟨number_1, prime_1319⟩,
    ⟨⟨number_2, prime_1321⟩,
    ⟨⟨number_1, prime_1321⟩,
    ⟨⟨number_8, prime_1361⟩,
    ⟨⟨number_11, prime_1511⟩,
    ⟨⟨number_4, prime_1327⟩,
    ⟨⟨number_23, prime_65381⟩,
    ⟨⟨number_2, prime_1327⟩,
    ⟨⟨number_1, prime_1327⟩,
    ⟨⟨number_8, prime_1367⟩,
    ⟨⟨number_24, prime_104987⟩,
    ⟨⟨number_27, prime_440507⟩,
    ⟨⟨number_25, prime_169067⟩,
    ⟨⟨number_9, prime_1399⟩,
    ⟨⟨number_19, prime_10663⟩,
    ⟨⟨number_8, prime_1373⟩,
    ⟨⟨number_11, prime_1523⟩,
    ⟨⟨number_16, prime_3527⟩,
    ⟨⟨number_19, prime_10667⟩,
    ⟨⟨number_10, prime_1451⟩,
    ⟨⟨number_7, prime_1361⟩,
    ⟨⟨number_10, prime_1453⟩,
    ⟨⟨number_24, prime_104999⟩,
    ⟨⟨number_8, prime_1381⟩,
    ⟨⟨number_11, prime_1531⟩,
    ⟨⟨number_15, prime_2693⟩,
    ⟨⟨number_7, prime_1367⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_28 (n : ℕ) (hlo : 1298 ≤ n) (hhi : n ≤ 1345) :
    0 < a n := by
  apply ofRows rows_28 cert_28 1298 (by decide) n hlo
  change n < 1346
  omega


-- Witnesses for 1346 through 1393, in order.
private def rows_29 : List Witness := [
    ⟨10, 123, 1459⟩,
    ⟨12, 322, 1657⟩,
    ⟨16, 2207, 3539⟩,
    ⟨6, 18, 1361⟩,
    ⟨14, 843, 2179⟩,
    ⟨7, 29, 1373⟩,
    ⟨22, 39603, 40933⟩,
    ⟨12, 322, 1663⟩,
    ⟨26, 271443, 272771⟩,
    ⟨5, 11, 1361⟩,
    ⟨9, 76, 1423⟩,
    ⟨12, 322, 1667⟩,
    ⟨4, 7, 1361⟩,
    ⟨7, 29, 1381⟩,
    ⟨2, 3, 1361⟩,
    ⟨1, 1, 1361⟩,
    ⟨9, 76, 1429⟩,
    ⟨13, 521, 1871⟩,
    ⟨4, 7, 1367⟩,
    ⟨11, 199, 1553⟩,
    ⟨2, 3, 1367⟩,
    ⟨1, 1, 1367⟩,
    ⟨10, 123, 1481⟩,
    ⟨6, 18, 1381⟩,
    ⟨4, 7, 1373⟩,
    ⟨11, 199, 1559⟩,
    ⟨2, 3, 1373⟩,
    ⟨1, 1, 1373⟩,
    ⟨10, 123, 1487⟩,
    ⟨5, 11, 1381⟩,
    ⟨10, 123, 1489⟩,
    ⟨7, 29, 1399⟩,
    ⟨4, 7, 1381⟩,
    ⟨11, 199, 1567⟩,
    ⟨2, 3, 1381⟩,
    ⟨1, 1, 1381⟩,
    ⟨15, 1364, 2731⟩,
    ⟨11, 199, 1571⟩,
    ⟨8, 47, 1423⟩,
    ⟨42, 599074578, 599075921⟩,
    ⟨9, 76, 1453⟩,
    ⟨6, 18, 1399⟩,
    ⟨8, 47, 1427⟩,
    ⟨12, 322, 1699⟩,
    ⟨8, 47, 1429⟩,
    ⟨11, 199, 1579⟩,
    ⟨9, 76, 1459⟩,
    ⟨5, 11, 1399⟩]

private theorem cert_29 : certifiedRows rows_29 :=
    ⟨⟨number_10, prime_1459⟩,
    ⟨⟨number_12, prime_1657⟩,
    ⟨⟨number_16, prime_3539⟩,
    ⟨⟨number_6, prime_1361⟩,
    ⟨⟨number_14, prime_2179⟩,
    ⟨⟨number_7, prime_1373⟩,
    ⟨⟨number_22, prime_40933⟩,
    ⟨⟨number_12, prime_1663⟩,
    ⟨⟨number_26, prime_272771⟩,
    ⟨⟨number_5, prime_1361⟩,
    ⟨⟨number_9, prime_1423⟩,
    ⟨⟨number_12, prime_1667⟩,
    ⟨⟨number_4, prime_1361⟩,
    ⟨⟨number_7, prime_1381⟩,
    ⟨⟨number_2, prime_1361⟩,
    ⟨⟨number_1, prime_1361⟩,
    ⟨⟨number_9, prime_1429⟩,
    ⟨⟨number_13, prime_1871⟩,
    ⟨⟨number_4, prime_1367⟩,
    ⟨⟨number_11, prime_1553⟩,
    ⟨⟨number_2, prime_1367⟩,
    ⟨⟨number_1, prime_1367⟩,
    ⟨⟨number_10, prime_1481⟩,
    ⟨⟨number_6, prime_1381⟩,
    ⟨⟨number_4, prime_1373⟩,
    ⟨⟨number_11, prime_1559⟩,
    ⟨⟨number_2, prime_1373⟩,
    ⟨⟨number_1, prime_1373⟩,
    ⟨⟨number_10, prime_1487⟩,
    ⟨⟨number_5, prime_1381⟩,
    ⟨⟨number_10, prime_1489⟩,
    ⟨⟨number_7, prime_1399⟩,
    ⟨⟨number_4, prime_1381⟩,
    ⟨⟨number_11, prime_1567⟩,
    ⟨⟨number_2, prime_1381⟩,
    ⟨⟨number_1, prime_1381⟩,
    ⟨⟨number_15, prime_2731⟩,
    ⟨⟨number_11, prime_1571⟩,
    ⟨⟨number_8, prime_1423⟩,
    ⟨⟨number_42, prime_599075921⟩,
    ⟨⟨number_9, prime_1453⟩,
    ⟨⟨number_6, prime_1399⟩,
    ⟨⟨number_8, prime_1427⟩,
    ⟨⟨number_12, prime_1699⟩,
    ⟨⟨number_8, prime_1429⟩,
    ⟨⟨number_11, prime_1579⟩,
    ⟨⟨number_9, prime_1459⟩,
    ⟨⟨number_5, prime_1399⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_29 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1393) :
    0 < a n := by
  apply ofRows rows_29 cert_29 1346 (by decide) n hlo
  change n < 1394
  omega


-- Witnesses for 1394 through 1441, in order.
private def rows_30 : List Witness := [
    ⟨8, 47, 1433⟩,
    ⟨11, 199, 1583⟩,
    ⟨4, 7, 1399⟩,
    ⟨6, 18, 1409⟩,
    ⟨2, 3, 1399⟩,
    ⟨1, 1, 1399⟩,
    ⟨8, 47, 1439⟩,
    ⟨7, 29, 1423⟩,
    ⟨16, 2207, 3593⟩,
    ⟨5, 11, 1409⟩,
    ⟨9, 76, 1471⟩,
    ⟨7, 29, 1427⟩,
    ⟨4, 7, 1409⟩,
    ⟨7, 29, 1429⟩,
    ⟨2, 3, 1409⟩,
    ⟨1, 1, 1409⟩,
    ⟨10, 123, 1523⟩,
    ⟨6, 18, 1423⟩,
    ⟨8, 47, 1451⟩,
    ⟨11, 199, 1601⟩,
    ⟨8, 47, 1453⟩,
    ⟨6, 18, 1427⟩,
    ⟨9, 76, 1483⟩,
    ⟨5, 11, 1423⟩,
    ⟨10, 123, 1531⟩,
    ⟨11, 199, 1607⟩,
    ⟨4, 7, 1423⟩,
    ⟨5, 11, 1427⟩,
    ⟨2, 3, 1423⟩,
    ⟨1, 1, 1423⟩,
    ⟨4, 7, 1427⟩,
    ⟨7, 29, 1447⟩,
    ⟨2, 3, 1427⟩,
    ⟨1, 1, 1427⟩,
    ⟨2, 3, 1429⟩,
    ⟨1, 1, 1429⟩,
    ⟨4, 7, 1433⟩,
    ⟨7, 29, 1453⟩,
    ⟨2, 3, 1433⟩,
    ⟨1, 1, 1433⟩,
    ⟨21, 24476, 25889⟩,
    ⟨6, 18, 1447⟩,
    ⟨4, 7, 1439⟩,
    ⟨7, 29, 1459⟩,
    ⟨2, 3, 1439⟩,
    ⟨1, 1, 1439⟩,
    ⟨10, 123, 1553⟩,
    ⟨5, 11, 1447⟩]

private theorem cert_30 : certifiedRows rows_30 :=
    ⟨⟨number_8, prime_1433⟩,
    ⟨⟨number_11, prime_1583⟩,
    ⟨⟨number_4, prime_1399⟩,
    ⟨⟨number_6, prime_1409⟩,
    ⟨⟨number_2, prime_1399⟩,
    ⟨⟨number_1, prime_1399⟩,
    ⟨⟨number_8, prime_1439⟩,
    ⟨⟨number_7, prime_1423⟩,
    ⟨⟨number_16, prime_3593⟩,
    ⟨⟨number_5, prime_1409⟩,
    ⟨⟨number_9, prime_1471⟩,
    ⟨⟨number_7, prime_1427⟩,
    ⟨⟨number_4, prime_1409⟩,
    ⟨⟨number_7, prime_1429⟩,
    ⟨⟨number_2, prime_1409⟩,
    ⟨⟨number_1, prime_1409⟩,
    ⟨⟨number_10, prime_1523⟩,
    ⟨⟨number_6, prime_1423⟩,
    ⟨⟨number_8, prime_1451⟩,
    ⟨⟨number_11, prime_1601⟩,
    ⟨⟨number_8, prime_1453⟩,
    ⟨⟨number_6, prime_1427⟩,
    ⟨⟨number_9, prime_1483⟩,
    ⟨⟨number_5, prime_1423⟩,
    ⟨⟨number_10, prime_1531⟩,
    ⟨⟨number_11, prime_1607⟩,
    ⟨⟨number_4, prime_1423⟩,
    ⟨⟨number_5, prime_1427⟩,
    ⟨⟨number_2, prime_1423⟩,
    ⟨⟨number_1, prime_1423⟩,
    ⟨⟨number_4, prime_1427⟩,
    ⟨⟨number_7, prime_1447⟩,
    ⟨⟨number_2, prime_1427⟩,
    ⟨⟨number_1, prime_1427⟩,
    ⟨⟨number_2, prime_1429⟩,
    ⟨⟨number_1, prime_1429⟩,
    ⟨⟨number_4, prime_1433⟩,
    ⟨⟨number_7, prime_1453⟩,
    ⟨⟨number_2, prime_1433⟩,
    ⟨⟨number_1, prime_1433⟩,
    ⟨⟨number_21, prime_25889⟩,
    ⟨⟨number_6, prime_1447⟩,
    ⟨⟨number_4, prime_1439⟩,
    ⟨⟨number_7, prime_1459⟩,
    ⟨⟨number_2, prime_1439⟩,
    ⟨⟨number_1, prime_1439⟩,
    ⟨⟨number_10, prime_1553⟩,
    ⟨⟨number_5, prime_1447⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_30 (n : ℕ) (hlo : 1394 ≤ n) (hhi : n ≤ 1441) :
    0 < a n := by
  apply ofRows rows_30 cert_30 1394 (by decide) n hlo
  change n < 1442
  omega


-- Witnesses for 1442 through 1489, in order.
private def rows_31 : List Witness := [
    ⟨8, 47, 1481⟩,
    ⟨12, 322, 1753⟩,
    ⟨4, 7, 1447⟩,
    ⟨5, 11, 1451⟩,
    ⟨2, 3, 1447⟩,
    ⟨1, 1, 1447⟩,
    ⟨4, 7, 1451⟩,
    ⟨7, 29, 1471⟩,
    ⟨2, 3, 1451⟩,
    ⟨1, 1, 1451⟩,
    ⟨2, 3, 1453⟩,
    ⟨1, 1, 1453⟩,
    ⟨8, 47, 1493⟩,
    ⟨17, 3571, 5009⟩,
    ⟨4, 7, 1459⟩,
    ⟨17, 3571, 5011⟩,
    ⟨2, 3, 1459⟩,
    ⟨1, 1, 1459⟩,
    ⟨8, 47, 1499⟩,
    ⟨7, 29, 1483⟩,
    ⟨26, 271443, 272879⟩,
    ⟨23, 64079, 65519⟩,
    ⟨9, 76, 1531⟩,
    ⟨5, 11, 1471⟩,
    ⟨10, 123, 1579⟩,
    ⟨7, 29, 1489⟩,
    ⟨4, 7, 1471⟩,
    ⟨6, 18, 1481⟩,
    ⟨2, 3, 1471⟩,
    ⟨1, 1, 1471⟩,
    ⟨8, 47, 1511⟩,
    ⟨12, 322, 1783⟩,
    ⟨27, 439204, 440651⟩,
    ⟨5, 11, 1481⟩,
    ⟨9, 76, 1543⟩,
    ⟨5, 11, 1483⟩,
    ⟨4, 7, 1481⟩,
    ⟨11, 199, 1667⟩,
    ⟨2, 3, 1481⟩,
    ⟨1, 1, 1481⟩,
    ⟨2, 3, 1483⟩,
    ⟨1, 1, 1483⟩,
    ⟨4, 7, 1487⟩,
    ⟨13, 521, 1993⟩,
    ⟨2, 3, 1487⟩,
    ⟨1, 1, 1487⟩,
    ⟨2, 3, 1489⟩,
    ⟨1, 1, 1489⟩]

private theorem cert_31 : certifiedRows rows_31 :=
    ⟨⟨number_8, prime_1481⟩,
    ⟨⟨number_12, prime_1753⟩,
    ⟨⟨number_4, prime_1447⟩,
    ⟨⟨number_5, prime_1451⟩,
    ⟨⟨number_2, prime_1447⟩,
    ⟨⟨number_1, prime_1447⟩,
    ⟨⟨number_4, prime_1451⟩,
    ⟨⟨number_7, prime_1471⟩,
    ⟨⟨number_2, prime_1451⟩,
    ⟨⟨number_1, prime_1451⟩,
    ⟨⟨number_2, prime_1453⟩,
    ⟨⟨number_1, prime_1453⟩,
    ⟨⟨number_8, prime_1493⟩,
    ⟨⟨number_17, prime_5009⟩,
    ⟨⟨number_4, prime_1459⟩,
    ⟨⟨number_17, prime_5011⟩,
    ⟨⟨number_2, prime_1459⟩,
    ⟨⟨number_1, prime_1459⟩,
    ⟨⟨number_8, prime_1499⟩,
    ⟨⟨number_7, prime_1483⟩,
    ⟨⟨number_26, prime_272879⟩,
    ⟨⟨number_23, prime_65519⟩,
    ⟨⟨number_9, prime_1531⟩,
    ⟨⟨number_5, prime_1471⟩,
    ⟨⟨number_10, prime_1579⟩,
    ⟨⟨number_7, prime_1489⟩,
    ⟨⟨number_4, prime_1471⟩,
    ⟨⟨number_6, prime_1481⟩,
    ⟨⟨number_2, prime_1471⟩,
    ⟨⟨number_1, prime_1471⟩,
    ⟨⟨number_8, prime_1511⟩,
    ⟨⟨number_12, prime_1783⟩,
    ⟨⟨number_27, prime_440651⟩,
    ⟨⟨number_5, prime_1481⟩,
    ⟨⟨number_9, prime_1543⟩,
    ⟨⟨number_5, prime_1483⟩,
    ⟨⟨number_4, prime_1481⟩,
    ⟨⟨number_11, prime_1667⟩,
    ⟨⟨number_2, prime_1481⟩,
    ⟨⟨number_1, prime_1481⟩,
    ⟨⟨number_2, prime_1483⟩,
    ⟨⟨number_1, prime_1483⟩,
    ⟨⟨number_4, prime_1487⟩,
    ⟨⟨number_13, prime_1993⟩,
    ⟨⟨number_2, prime_1487⟩,
    ⟨⟨number_1, prime_1487⟩,
    ⟨⟨number_2, prime_1489⟩,
    ⟨⟨number_1, prime_1489⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_31 (n : ℕ) (hlo : 1442 ≤ n) (hhi : n ≤ 1489) :
    0 < a n := by
  apply ofRows rows_31 cert_31 1442 (by decide) n hlo
  change n < 1490
  omega


-- Witnesses for 1490 through 1537, in order.
private def rows_32 : List Witness := [
    ⟨4, 7, 1493⟩,
    ⟨12, 322, 1801⟩,
    ⟨2, 3, 1493⟩,
    ⟨1, 1, 1493⟩,
    ⟨10, 123, 1607⟩,
    ⟨13, 521, 2003⟩,
    ⟨4, 7, 1499⟩,
    ⟨17, 3571, 5051⟩,
    ⟨2, 3, 1499⟩,
    ⟨1, 1, 1499⟩,
    ⟨9, 76, 1567⟩,
    ⟨7, 29, 1523⟩,
    ⟨15, 1364, 2851⟩,
    ⟨13, 521, 2011⟩,
    ⟨8, 47, 1543⟩,
    ⟨5, 11, 1511⟩,
    ⟨10, 123, 1619⟩,
    ⟨19, 9349, 10837⟩,
    ⟨4, 7, 1511⟩,
    ⟨7, 29, 1531⟩,
    ⟨2, 3, 1511⟩,
    ⟨1, 1, 1511⟩,
    ⟨9, 76, 1579⟩,
    ⟨12, 322, 1823⟩,
    ⟨8, 47, 1553⟩,
    ⟨24, 103682, 105173⟩,
    ⟨9, 76, 1583⟩,
    ⟨5, 11, 1523⟩,
    ⟨14, 843, 2347⟩,
    ⟨6, 18, 1531⟩,
    ⟨4, 7, 1523⟩,
    ⟨7, 29, 1543⟩,
    ⟨2, 3, 1523⟩,
    ⟨1, 1, 1523⟩,
    ⟨10, 123, 1637⟩,
    ⟨5, 11, 1531⟩,
    ⟨20, 15127, 16633⟩,
    ⟨7, 29, 1549⟩,
    ⟨4, 7, 1531⟩,
    ⟨19, 9349, 10859⟩,
    ⟨2, 3, 1531⟩,
    ⟨1, 1, 1531⟩,
    ⟨8, 47, 1571⟩,
    ⟨11, 199, 1721⟩,
    ⟨9, 76, 1601⟩,
    ⟨11, 199, 1723⟩,
    ⟨16, 2207, 3727⟩,
    ⟨5, 11, 1543⟩]

private theorem cert_32 : certifiedRows rows_32 :=
    ⟨⟨number_4, prime_1493⟩,
    ⟨⟨number_12, prime_1801⟩,
    ⟨⟨number_2, prime_1493⟩,
    ⟨⟨number_1, prime_1493⟩,
    ⟨⟨number_10, prime_1607⟩,
    ⟨⟨number_13, prime_2003⟩,
    ⟨⟨number_4, prime_1499⟩,
    ⟨⟨number_17, prime_5051⟩,
    ⟨⟨number_2, prime_1499⟩,
    ⟨⟨number_1, prime_1499⟩,
    ⟨⟨number_9, prime_1567⟩,
    ⟨⟨number_7, prime_1523⟩,
    ⟨⟨number_15, prime_2851⟩,
    ⟨⟨number_13, prime_2011⟩,
    ⟨⟨number_8, prime_1543⟩,
    ⟨⟨number_5, prime_1511⟩,
    ⟨⟨number_10, prime_1619⟩,
    ⟨⟨number_19, prime_10837⟩,
    ⟨⟨number_4, prime_1511⟩,
    ⟨⟨number_7, prime_1531⟩,
    ⟨⟨number_2, prime_1511⟩,
    ⟨⟨number_1, prime_1511⟩,
    ⟨⟨number_9, prime_1579⟩,
    ⟨⟨number_12, prime_1823⟩,
    ⟨⟨number_8, prime_1553⟩,
    ⟨⟨number_24, prime_105173⟩,
    ⟨⟨number_9, prime_1583⟩,
    ⟨⟨number_5, prime_1523⟩,
    ⟨⟨number_14, prime_2347⟩,
    ⟨⟨number_6, prime_1531⟩,
    ⟨⟨number_4, prime_1523⟩,
    ⟨⟨number_7, prime_1543⟩,
    ⟨⟨number_2, prime_1523⟩,
    ⟨⟨number_1, prime_1523⟩,
    ⟨⟨number_10, prime_1637⟩,
    ⟨⟨number_5, prime_1531⟩,
    ⟨⟨number_20, prime_16633⟩,
    ⟨⟨number_7, prime_1549⟩,
    ⟨⟨number_4, prime_1531⟩,
    ⟨⟨number_19, prime_10859⟩,
    ⟨⟨number_2, prime_1531⟩,
    ⟨⟨number_1, prime_1531⟩,
    ⟨⟨number_8, prime_1571⟩,
    ⟨⟨number_11, prime_1721⟩,
    ⟨⟨number_9, prime_1601⟩,
    ⟨⟨number_11, prime_1723⟩,
    ⟨⟨number_16, prime_3727⟩,
    ⟨⟨number_5, prime_1543⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_32 (n : ℕ) (hlo : 1490 ≤ n) (hhi : n ≤ 1537) :
    0 < a n := by
  apply ofRows rows_32 cert_32 1490 (by decide) n hlo
  change n < 1538
  omega


-- Witnesses for 1538 through 1585, in order.
private def rows_33 : List Witness := [
    ⟨15, 1364, 2887⟩,
    ⟨31, 3010349, 3011857⟩,
    ⟨4, 7, 1543⟩,
    ⟨6, 18, 1553⟩,
    ⟨2, 3, 1543⟩,
    ⟨1, 1, 1543⟩,
    ⟨8, 47, 1583⟩,
    ⟨7, 29, 1567⟩,
    ⟨4, 7, 1549⟩,
    ⟨5, 11, 1553⟩,
    ⟨2, 3, 1549⟩,
    ⟨1, 1, 1549⟩,
    ⟨4, 7, 1553⟩,
    ⟨12, 322, 1861⟩,
    ⟨2, 3, 1553⟩,
    ⟨1, 1, 1553⟩,
    ⟨9, 76, 1621⟩,
    ⟨6, 18, 1567⟩,
    ⟨4, 7, 1559⟩,
    ⟨7, 29, 1579⟩,
    ⟨2, 3, 1559⟩,
    ⟨1, 1, 1559⟩,
    ⟨9, 76, 1627⟩,
    ⟨5, 11, 1567⟩,
    ⟨8, 47, 1601⟩,
    ⟨12, 322, 1873⟩,
    ⟨4, 7, 1567⟩,
    ⟨5, 11, 1571⟩,
    ⟨2, 3, 1567⟩,
    ⟨1, 1, 1567⟩,
    ⟨4, 7, 1571⟩,
    ⟨12, 322, 1879⟩,
    ⟨2, 3, 1571⟩,
    ⟨1, 1, 1571⟩,
    ⟨26, 271443, 272989⟩,
    ⟨5, 11, 1579⟩,
    ⟨8, 47, 1613⟩,
    ⟨7, 29, 1597⟩,
    ⟨4, 7, 1579⟩,
    ⟨5, 11, 1583⟩,
    ⟨2, 3, 1579⟩,
    ⟨1, 1, 1579⟩,
    ⟨4, 7, 1583⟩,
    ⟨13, 521, 2089⟩,
    ⟨2, 3, 1583⟩,
    ⟨1, 1, 1583⟩,
    ⟨10, 123, 1697⟩,
    ⟨6, 18, 1597⟩]

private theorem cert_33 : certifiedRows rows_33 :=
    ⟨⟨number_15, prime_2887⟩,
    ⟨⟨number_31, prime_3011857⟩,
    ⟨⟨number_4, prime_1543⟩,
    ⟨⟨number_6, prime_1553⟩,
    ⟨⟨number_2, prime_1543⟩,
    ⟨⟨number_1, prime_1543⟩,
    ⟨⟨number_8, prime_1583⟩,
    ⟨⟨number_7, prime_1567⟩,
    ⟨⟨number_4, prime_1549⟩,
    ⟨⟨number_5, prime_1553⟩,
    ⟨⟨number_2, prime_1549⟩,
    ⟨⟨number_1, prime_1549⟩,
    ⟨⟨number_4, prime_1553⟩,
    ⟨⟨number_12, prime_1861⟩,
    ⟨⟨number_2, prime_1553⟩,
    ⟨⟨number_1, prime_1553⟩,
    ⟨⟨number_9, prime_1621⟩,
    ⟨⟨number_6, prime_1567⟩,
    ⟨⟨number_4, prime_1559⟩,
    ⟨⟨number_7, prime_1579⟩,
    ⟨⟨number_2, prime_1559⟩,
    ⟨⟨number_1, prime_1559⟩,
    ⟨⟨number_9, prime_1627⟩,
    ⟨⟨number_5, prime_1567⟩,
    ⟨⟨number_8, prime_1601⟩,
    ⟨⟨number_12, prime_1873⟩,
    ⟨⟨number_4, prime_1567⟩,
    ⟨⟨number_5, prime_1571⟩,
    ⟨⟨number_2, prime_1567⟩,
    ⟨⟨number_1, prime_1567⟩,
    ⟨⟨number_4, prime_1571⟩,
    ⟨⟨number_12, prime_1879⟩,
    ⟨⟨number_2, prime_1571⟩,
    ⟨⟨number_1, prime_1571⟩,
    ⟨⟨number_26, prime_272989⟩,
    ⟨⟨number_5, prime_1579⟩,
    ⟨⟨number_8, prime_1613⟩,
    ⟨⟨number_7, prime_1597⟩,
    ⟨⟨number_4, prime_1579⟩,
    ⟨⟨number_5, prime_1583⟩,
    ⟨⟨number_2, prime_1579⟩,
    ⟨⟨number_1, prime_1579⟩,
    ⟨⟨number_4, prime_1583⟩,
    ⟨⟨number_13, prime_2089⟩,
    ⟨⟨number_2, prime_1583⟩,
    ⟨⟨number_1, prime_1583⟩,
    ⟨⟨number_10, prime_1697⟩,
    ⟨⟨number_6, prime_1597⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_33 (n : ℕ) (hlo : 1538 ≤ n) (hhi : n ≤ 1585) :
    0 < a n := by
  apply ofRows rows_33 cert_33 1538 (by decide) n hlo
  change n < 1586
  omega


-- Witnesses for 1586 through 1633, in order.
private def rows_34 : List Witness := [
    ⟨10, 123, 1699⟩,
    ⟨7, 29, 1609⟩,
    ⟨8, 47, 1627⟩,
    ⟨6, 18, 1601⟩,
    ⟨9, 76, 1657⟩,
    ⟨5, 11, 1597⟩,
    ⟨20, 15127, 16699⟩,
    ⟨17, 3571, 5147⟩,
    ⟨4, 7, 1597⟩,
    ⟨5, 11, 1601⟩,
    ⟨2, 3, 1597⟩,
    ⟨1, 1, 1597⟩,
    ⟨4, 7, 1601⟩,
    ⟨7, 29, 1621⟩,
    ⟨2, 3, 1601⟩,
    ⟨1, 1, 1601⟩,
    ⟨9, 76, 1669⟩,
    ⟨5, 11, 1609⟩,
    ⟨4, 7, 1607⟩,
    ⟨7, 29, 1627⟩,
    ⟨2, 3, 1607⟩,
    ⟨1, 1, 1607⟩,
    ⟨2, 3, 1609⟩,
    ⟨1, 1, 1609⟩,
    ⟨4, 7, 1613⟩,
    ⟨24, 103682, 105269⟩,
    ⟨2, 3, 1613⟩,
    ⟨1, 1, 1613⟩,
    ⟨15, 1364, 2963⟩,
    ⟨5, 11, 1621⟩,
    ⟨4, 7, 1619⟩,
    ⟨17, 3571, 5171⟩,
    ⟨2, 3, 1619⟩,
    ⟨1, 1, 1619⟩,
    ⟨2, 3, 1621⟩,
    ⟨1, 1, 1621⟩,
    ⟨15, 1364, 2971⟩,
    ⟨11, 199, 1811⟩,
    ⟨4, 7, 1627⟩,
    ⟨6, 18, 1637⟩,
    ⟨2, 3, 1627⟩,
    ⟨1, 1, 1627⟩,
    ⟨8, 47, 1667⟩,
    ⟨13, 521, 2137⟩,
    ⟨8, 47, 1669⟩,
    ⟨5, 11, 1637⟩,
    ⟨9, 76, 1699⟩,
    ⟨13, 521, 2141⟩]

private theorem cert_34 : certifiedRows rows_34 :=
    ⟨⟨number_10, prime_1699⟩,
    ⟨⟨number_7, prime_1609⟩,
    ⟨⟨number_8, prime_1627⟩,
    ⟨⟨number_6, prime_1601⟩,
    ⟨⟨number_9, prime_1657⟩,
    ⟨⟨number_5, prime_1597⟩,
    ⟨⟨number_20, prime_16699⟩,
    ⟨⟨number_17, prime_5147⟩,
    ⟨⟨number_4, prime_1597⟩,
    ⟨⟨number_5, prime_1601⟩,
    ⟨⟨number_2, prime_1597⟩,
    ⟨⟨number_1, prime_1597⟩,
    ⟨⟨number_4, prime_1601⟩,
    ⟨⟨number_7, prime_1621⟩,
    ⟨⟨number_2, prime_1601⟩,
    ⟨⟨number_1, prime_1601⟩,
    ⟨⟨number_9, prime_1669⟩,
    ⟨⟨number_5, prime_1609⟩,
    ⟨⟨number_4, prime_1607⟩,
    ⟨⟨number_7, prime_1627⟩,
    ⟨⟨number_2, prime_1607⟩,
    ⟨⟨number_1, prime_1607⟩,
    ⟨⟨number_2, prime_1609⟩,
    ⟨⟨number_1, prime_1609⟩,
    ⟨⟨number_4, prime_1613⟩,
    ⟨⟨number_24, prime_105269⟩,
    ⟨⟨number_2, prime_1613⟩,
    ⟨⟨number_1, prime_1613⟩,
    ⟨⟨number_15, prime_2963⟩,
    ⟨⟨number_5, prime_1621⟩,
    ⟨⟨number_4, prime_1619⟩,
    ⟨⟨number_17, prime_5171⟩,
    ⟨⟨number_2, prime_1619⟩,
    ⟨⟨number_1, prime_1619⟩,
    ⟨⟨number_2, prime_1621⟩,
    ⟨⟨number_1, prime_1621⟩,
    ⟨⟨number_15, prime_2971⟩,
    ⟨⟨number_11, prime_1811⟩,
    ⟨⟨number_4, prime_1627⟩,
    ⟨⟨number_6, prime_1637⟩,
    ⟨⟨number_2, prime_1627⟩,
    ⟨⟨number_1, prime_1627⟩,
    ⟨⟨number_8, prime_1667⟩,
    ⟨⟨number_13, prime_2137⟩,
    ⟨⟨number_8, prime_1669⟩,
    ⟨⟨number_5, prime_1637⟩,
    ⟨⟨number_9, prime_1699⟩,
    ⟨⟨number_13, prime_2141⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_34 (n : ℕ) (hlo : 1586 ≤ n) (hhi : n ≤ 1633) :
    0 < a n := by
  apply ofRows rows_34 cert_34 1586 (by decide) n hlo
  change n < 1634
  omega


-- Witnesses for 1634 through 1681, in order.
private def rows_35 : List Witness := [
    ⟨4, 7, 1637⟩,
    ⟨7, 29, 1657⟩,
    ⟨2, 3, 1637⟩,
    ⟨1, 1, 1637⟩,
    ⟨14, 843, 2467⟩,
    ⟨12, 322, 1949⟩,
    ⟨10, 123, 1753⟩,
    ⟨7, 29, 1663⟩,
    ⟨9, 76, 1709⟩,
    ⟨11, 199, 1831⟩,
    ⟨14, 843, 2473⟩,
    ⟨6, 18, 1657⟩,
    ⟨10, 123, 1759⟩,
    ⟨7, 29, 1669⟩,
    ⟨14, 843, 2477⟩,
    ⟨19, 9349, 10979⟩,
    ⟨15, 1364, 2999⟩,
    ⟨5, 11, 1657⟩,
    ⟨15, 1364, 3001⟩,
    ⟨13, 521, 2161⟩,
    ⟨4, 7, 1657⟩,
    ⟨6, 18, 1667⟩,
    ⟨2, 3, 1657⟩,
    ⟨1, 1, 1657⟩,
    ⟨8, 47, 1697⟩,
    ⟨11, 199, 1847⟩,
    ⟨4, 7, 1663⟩,
    ⟨5, 11, 1667⟩,
    ⟨2, 3, 1663⟩,
    ⟨1, 1, 1663⟩,
    ⟨4, 7, 1667⟩,
    ⟨24, 103682, 105323⟩,
    ⟨2, 3, 1667⟩,
    ⟨1, 1, 1667⟩,
    ⟨2, 3, 1669⟩,
    ⟨1, 1, 1669⟩,
    ⟨8, 47, 1709⟩,
    ⟨7, 29, 1693⟩,
    ⟨16, 2207, 3863⟩,
    ⟨11, 199, 1861⟩,
    ⟨9, 76, 1741⟩,
    ⟨7, 29, 1697⟩,
    ⟨10, 123, 1789⟩,
    ⟨7, 29, 1699⟩,
    ⟨33, 7881196, 7882841⟩,
    ⟨11, 199, 1867⟩,
    ⟨9, 76, 1747⟩,
    ⟨6, 18, 1693⟩]

private theorem cert_35 : certifiedRows rows_35 :=
    ⟨⟨number_4, prime_1637⟩,
    ⟨⟨number_7, prime_1657⟩,
    ⟨⟨number_2, prime_1637⟩,
    ⟨⟨number_1, prime_1637⟩,
    ⟨⟨number_14, prime_2467⟩,
    ⟨⟨number_12, prime_1949⟩,
    ⟨⟨number_10, prime_1753⟩,
    ⟨⟨number_7, prime_1663⟩,
    ⟨⟨number_9, prime_1709⟩,
    ⟨⟨number_11, prime_1831⟩,
    ⟨⟨number_14, prime_2473⟩,
    ⟨⟨number_6, prime_1657⟩,
    ⟨⟨number_10, prime_1759⟩,
    ⟨⟨number_7, prime_1669⟩,
    ⟨⟨number_14, prime_2477⟩,
    ⟨⟨number_19, prime_10979⟩,
    ⟨⟨number_15, prime_2999⟩,
    ⟨⟨number_5, prime_1657⟩,
    ⟨⟨number_15, prime_3001⟩,
    ⟨⟨number_13, prime_2161⟩,
    ⟨⟨number_4, prime_1657⟩,
    ⟨⟨number_6, prime_1667⟩,
    ⟨⟨number_2, prime_1657⟩,
    ⟨⟨number_1, prime_1657⟩,
    ⟨⟨number_8, prime_1697⟩,
    ⟨⟨number_11, prime_1847⟩,
    ⟨⟨number_4, prime_1663⟩,
    ⟨⟨number_5, prime_1667⟩,
    ⟨⟨number_2, prime_1663⟩,
    ⟨⟨number_1, prime_1663⟩,
    ⟨⟨number_4, prime_1667⟩,
    ⟨⟨number_24, prime_105323⟩,
    ⟨⟨number_2, prime_1667⟩,
    ⟨⟨number_1, prime_1667⟩,
    ⟨⟨number_2, prime_1669⟩,
    ⟨⟨number_1, prime_1669⟩,
    ⟨⟨number_8, prime_1709⟩,
    ⟨⟨number_7, prime_1693⟩,
    ⟨⟨number_16, prime_3863⟩,
    ⟨⟨number_11, prime_1861⟩,
    ⟨⟨number_9, prime_1741⟩,
    ⟨⟨number_7, prime_1697⟩,
    ⟨⟨number_10, prime_1789⟩,
    ⟨⟨number_7, prime_1699⟩,
    ⟨⟨number_33, prime_7882841⟩,
    ⟨⟨number_11, prime_1867⟩,
    ⟨⟨number_9, prime_1747⟩,
    ⟨⟨number_6, prime_1693⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_35 (n : ℕ) (hlo : 1634 ≤ n) (hhi : n ≤ 1681) :
    0 < a n := by
  apply ofRows rows_35 cert_35 1634 (by decide) n hlo
  change n < 1682
  omega


-- Witnesses for 1682 through 1729, in order.
private def rows_36 : List Witness := [
    ⟨8, 47, 1721⟩,
    ⟨11, 199, 1871⟩,
    ⟨8, 47, 1723⟩,
    ⟨6, 18, 1697⟩,
    ⟨9, 76, 1753⟩,
    ⟨5, 11, 1693⟩,
    ⟨10, 123, 1801⟩,
    ⟨11, 199, 1877⟩,
    ⟨4, 7, 1693⟩,
    ⟨5, 11, 1697⟩,
    ⟨2, 3, 1693⟩,
    ⟨1, 1, 1693⟩,
    ⟨4, 7, 1697⟩,
    ⟨13, 521, 2203⟩,
    ⟨2, 3, 1697⟩,
    ⟨1, 1, 1697⟩,
    ⟨2, 3, 1699⟩,
    ⟨1, 1, 1699⟩,
    ⟨15, 1364, 3049⟩,
    ⟨7, 29, 1723⟩,
    ⟨8, 47, 1741⟩,
    ⟨5, 11, 1709⟩,
    ⟨20, 15127, 16811⟩,
    ⟨13, 521, 2213⟩,
    ⟨4, 7, 1709⟩,
    ⟨12, 322, 2017⟩,
    ⟨2, 3, 1709⟩,
    ⟨1, 1, 1709⟩,
    ⟨9, 76, 1777⟩,
    ⟨6, 18, 1723⟩,
    ⟨15, 1364, 3061⟩,
    ⟨11, 199, 1901⟩,
    ⟨8, 47, 1753⟩,
    ⟨5, 11, 1721⟩,
    ⟨9, 76, 1783⟩,
    ⟨5, 11, 1723⟩,
    ⟨4, 7, 1721⟩,
    ⟨7, 29, 1741⟩,
    ⟨2, 3, 1721⟩,
    ⟨1, 1, 1721⟩,
    ⟨2, 3, 1723⟩,
    ⟨1, 1, 1723⟩,
    ⟨20, 15127, 16831⟩,
    ⟨7, 29, 1747⟩,
    ⟨16, 2207, 3917⟩,
    ⟨5, 11, 1733⟩,
    ⟨14, 843, 2557⟩,
    ⟨6, 18, 1741⟩]

private theorem cert_36 : certifiedRows rows_36 :=
    ⟨⟨number_8, prime_1721⟩,
    ⟨⟨number_11, prime_1871⟩,
    ⟨⟨number_8, prime_1723⟩,
    ⟨⟨number_6, prime_1697⟩,
    ⟨⟨number_9, prime_1753⟩,
    ⟨⟨number_5, prime_1693⟩,
    ⟨⟨number_10, prime_1801⟩,
    ⟨⟨number_11, prime_1877⟩,
    ⟨⟨number_4, prime_1693⟩,
    ⟨⟨number_5, prime_1697⟩,
    ⟨⟨number_2, prime_1693⟩,
    ⟨⟨number_1, prime_1693⟩,
    ⟨⟨number_4, prime_1697⟩,
    ⟨⟨number_13, prime_2203⟩,
    ⟨⟨number_2, prime_1697⟩,
    ⟨⟨number_1, prime_1697⟩,
    ⟨⟨number_2, prime_1699⟩,
    ⟨⟨number_1, prime_1699⟩,
    ⟨⟨number_15, prime_3049⟩,
    ⟨⟨number_7, prime_1723⟩,
    ⟨⟨number_8, prime_1741⟩,
    ⟨⟨number_5, prime_1709⟩,
    ⟨⟨number_20, prime_16811⟩,
    ⟨⟨number_13, prime_2213⟩,
    ⟨⟨number_4, prime_1709⟩,
    ⟨⟨number_12, prime_2017⟩,
    ⟨⟨number_2, prime_1709⟩,
    ⟨⟨number_1, prime_1709⟩,
    ⟨⟨number_9, prime_1777⟩,
    ⟨⟨number_6, prime_1723⟩,
    ⟨⟨number_15, prime_3061⟩,
    ⟨⟨number_11, prime_1901⟩,
    ⟨⟨number_8, prime_1753⟩,
    ⟨⟨number_5, prime_1721⟩,
    ⟨⟨number_9, prime_1783⟩,
    ⟨⟨number_5, prime_1723⟩,
    ⟨⟨number_4, prime_1721⟩,
    ⟨⟨number_7, prime_1741⟩,
    ⟨⟨number_2, prime_1721⟩,
    ⟨⟨number_1, prime_1721⟩,
    ⟨⟨number_2, prime_1723⟩,
    ⟨⟨number_1, prime_1723⟩,
    ⟨⟨number_20, prime_16831⟩,
    ⟨⟨number_7, prime_1747⟩,
    ⟨⟨number_16, prime_3917⟩,
    ⟨⟨number_5, prime_1733⟩,
    ⟨⟨number_14, prime_2557⟩,
    ⟨⟨number_6, prime_1741⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_36 (n : ℕ) (hlo : 1682 ≤ n) (hhi : n ≤ 1729) :
    0 < a n := by
  apply ofRows rows_36 cert_36 1682 (by decide) n hlo
  change n < 1730
  omega


-- Witnesses for 1730 through 1777, in order.
private def rows_37 : List Witness := [
    ⟨4, 7, 1733⟩,
    ⟨7, 29, 1753⟩,
    ⟨2, 3, 1733⟩,
    ⟨1, 1, 1733⟩,
    ⟨9, 76, 1801⟩,
    ⟨5, 11, 1741⟩,
    ⟨20, 15127, 16843⟩,
    ⟨7, 29, 1759⟩,
    ⟨4, 7, 1741⟩,
    ⟨18, 5778, 7499⟩,
    ⟨2, 3, 1741⟩,
    ⟨1, 1, 1741⟩,
    ⟨34, 12752043, 12753751⟩,
    ⟨11, 199, 1931⟩,
    ⟨4, 7, 1747⟩,
    ⟨11, 199, 1933⟩,
    ⟨2, 3, 1747⟩,
    ⟨1, 1, 1747⟩,
    ⟨8, 47, 1787⟩,
    ⟨17, 3571, 5303⟩,
    ⟨4, 7, 1753⟩,
    ⟨30, 1860498, 1862219⟩,
    ⟨2, 3, 1753⟩,
    ⟨1, 1, 1753⟩,
    ⟨10, 123, 1867⟩,
    ⟨7, 29, 1777⟩,
    ⟨4, 7, 1759⟩,
    ⟨18, 5778, 7517⟩,
    ⟨2, 3, 1759⟩,
    ⟨1, 1, 1759⟩,
    ⟨10, 123, 1873⟩,
    ⟨7, 29, 1783⟩,
    ⟨8, 47, 1801⟩,
    ⟨11, 199, 1951⟩,
    ⟨9, 76, 1831⟩,
    ⟨6, 18, 1777⟩,
    ⟨10, 123, 1879⟩,
    ⟨7, 29, 1789⟩,
    ⟨32, 4870847, 4872583⟩,
    ⟨17, 3571, 5323⟩,
    ⟨15, 1364, 3119⟩,
    ⟨5, 11, 1777⟩,
    ⟨8, 47, 1811⟩,
    ⟨12, 322, 2083⟩,
    ⟨4, 7, 1777⟩,
    ⟨6, 18, 1787⟩,
    ⟨2, 3, 1777⟩,
    ⟨1, 1, 1777⟩]

private theorem cert_37 : certifiedRows rows_37 :=
    ⟨⟨number_4, prime_1733⟩,
    ⟨⟨number_7, prime_1753⟩,
    ⟨⟨number_2, prime_1733⟩,
    ⟨⟨number_1, prime_1733⟩,
    ⟨⟨number_9, prime_1801⟩,
    ⟨⟨number_5, prime_1741⟩,
    ⟨⟨number_20, prime_16843⟩,
    ⟨⟨number_7, prime_1759⟩,
    ⟨⟨number_4, prime_1741⟩,
    ⟨⟨number_18, prime_7499⟩,
    ⟨⟨number_2, prime_1741⟩,
    ⟨⟨number_1, prime_1741⟩,
    ⟨⟨number_34, prime_12753751⟩,
    ⟨⟨number_11, prime_1931⟩,
    ⟨⟨number_4, prime_1747⟩,
    ⟨⟨number_11, prime_1933⟩,
    ⟨⟨number_2, prime_1747⟩,
    ⟨⟨number_1, prime_1747⟩,
    ⟨⟨number_8, prime_1787⟩,
    ⟨⟨number_17, prime_5303⟩,
    ⟨⟨number_4, prime_1753⟩,
    ⟨⟨number_30, prime_1862219⟩,
    ⟨⟨number_2, prime_1753⟩,
    ⟨⟨number_1, prime_1753⟩,
    ⟨⟨number_10, prime_1867⟩,
    ⟨⟨number_7, prime_1777⟩,
    ⟨⟨number_4, prime_1759⟩,
    ⟨⟨number_18, prime_7517⟩,
    ⟨⟨number_2, prime_1759⟩,
    ⟨⟨number_1, prime_1759⟩,
    ⟨⟨number_10, prime_1873⟩,
    ⟨⟨number_7, prime_1783⟩,
    ⟨⟨number_8, prime_1801⟩,
    ⟨⟨number_11, prime_1951⟩,
    ⟨⟨number_9, prime_1831⟩,
    ⟨⟨number_6, prime_1777⟩,
    ⟨⟨number_10, prime_1879⟩,
    ⟨⟨number_7, prime_1789⟩,
    ⟨⟨number_32, prime_4872583⟩,
    ⟨⟨number_17, prime_5323⟩,
    ⟨⟨number_15, prime_3119⟩,
    ⟨⟨number_5, prime_1777⟩,
    ⟨⟨number_8, prime_1811⟩,
    ⟨⟨number_12, prime_2083⟩,
    ⟨⟨number_4, prime_1777⟩,
    ⟨⟨number_6, prime_1787⟩,
    ⟨⟨number_2, prime_1777⟩,
    ⟨⟨number_1, prime_1777⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_37 (n : ℕ) (hlo : 1730 ≤ n) (hhi : n ≤ 1777) :
    0 < a n := by
  apply ofRows rows_37 cert_37 1730 (by decide) n hlo
  change n < 1778
  omega


-- Witnesses for 1778 through 1825, in order.
private def rows_38 : List Witness := [
    ⟨44, 1568397607, 1568399341⟩,
    ⟨7, 29, 1801⟩,
    ⟨4, 7, 1783⟩,
    ⟨5, 11, 1787⟩,
    ⟨2, 3, 1783⟩,
    ⟨1, 1, 1783⟩,
    ⟨4, 7, 1787⟩,
    ⟨11, 199, 1973⟩,
    ⟨2, 3, 1787⟩,
    ⟨1, 1, 1787⟩,
    ⟨2, 3, 1789⟩,
    ⟨1, 1, 1789⟩,
    ⟨28, 710647, 712409⟩,
    ⟨11, 199, 1979⟩,
    ⟨8, 47, 1831⟩,
    ⟨17, 3571, 5347⟩,
    ⟨9, 76, 1861⟩,
    ⟨5, 11, 1801⟩,
    ⟨20, 15127, 16903⟩,
    ⟨17, 3571, 5351⟩,
    ⟨4, 7, 1801⟩,
    ⟨6, 18, 1811⟩,
    ⟨2, 3, 1801⟩,
    ⟨1, 1, 1801⟩,
    ⟨32, 4870847, 4872617⟩,
    ⟨12, 322, 2113⟩,
    ⟨9, 76, 1871⟩,
    ⟨5, 11, 1811⟩,
    ⟨9, 76, 1873⟩,
    ⟨29, 1149851, 1151629⟩,
    ⟨4, 7, 1811⟩,
    ⟨7, 29, 1831⟩,
    ⟨2, 3, 1811⟩,
    ⟨1, 1, 1811⟩,
    ⟨9, 76, 1879⟩,
    ⟨18, 5778, 7573⟩,
    ⟨15, 1364, 3163⟩,
    ⟨11, 199, 2003⟩,
    ⟨16, 2207, 4007⟩,
    ⟨5, 11, 1823⟩,
    ⟨10, 123, 1931⟩,
    ⟨6, 18, 1831⟩,
    ⟨4, 7, 1823⟩,
    ⟨12, 322, 2131⟩,
    ⟨2, 3, 1823⟩,
    ⟨1, 1, 1823⟩,
    ⟨20, 15127, 16931⟩,
    ⟨5, 11, 1831⟩]

private theorem cert_38 : certifiedRows rows_38 :=
    ⟨⟨number_44, prime_1568399341⟩,
    ⟨⟨number_7, prime_1801⟩,
    ⟨⟨number_4, prime_1783⟩,
    ⟨⟨number_5, prime_1787⟩,
    ⟨⟨number_2, prime_1783⟩,
    ⟨⟨number_1, prime_1783⟩,
    ⟨⟨number_4, prime_1787⟩,
    ⟨⟨number_11, prime_1973⟩,
    ⟨⟨number_2, prime_1787⟩,
    ⟨⟨number_1, prime_1787⟩,
    ⟨⟨number_2, prime_1789⟩,
    ⟨⟨number_1, prime_1789⟩,
    ⟨⟨number_28, prime_712409⟩,
    ⟨⟨number_11, prime_1979⟩,
    ⟨⟨number_8, prime_1831⟩,
    ⟨⟨number_17, prime_5347⟩,
    ⟨⟨number_9, prime_1861⟩,
    ⟨⟨number_5, prime_1801⟩,
    ⟨⟨number_20, prime_16903⟩,
    ⟨⟨number_17, prime_5351⟩,
    ⟨⟨number_4, prime_1801⟩,
    ⟨⟨number_6, prime_1811⟩,
    ⟨⟨number_2, prime_1801⟩,
    ⟨⟨number_1, prime_1801⟩,
    ⟨⟨number_32, prime_4872617⟩,
    ⟨⟨number_12, prime_2113⟩,
    ⟨⟨number_9, prime_1871⟩,
    ⟨⟨number_5, prime_1811⟩,
    ⟨⟨number_9, prime_1873⟩,
    ⟨⟨number_29, prime_1151629⟩,
    ⟨⟨number_4, prime_1811⟩,
    ⟨⟨number_7, prime_1831⟩,
    ⟨⟨number_2, prime_1811⟩,
    ⟨⟨number_1, prime_1811⟩,
    ⟨⟨number_9, prime_1879⟩,
    ⟨⟨number_18, prime_7573⟩,
    ⟨⟨number_15, prime_3163⟩,
    ⟨⟨number_11, prime_2003⟩,
    ⟨⟨number_16, prime_4007⟩,
    ⟨⟨number_5, prime_1823⟩,
    ⟨⟨number_10, prime_1931⟩,
    ⟨⟨number_6, prime_1831⟩,
    ⟨⟨number_4, prime_1823⟩,
    ⟨⟨number_12, prime_2131⟩,
    ⟨⟨number_2, prime_1823⟩,
    ⟨⟨number_1, prime_1823⟩,
    ⟨⟨number_20, prime_16931⟩,
    ⟨⟨number_5, prime_1831⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_38 (n : ℕ) (hlo : 1778 ≤ n) (hhi : n ≤ 1825) :
    0 < a n := by
  apply ofRows rows_38 cert_38 1778 (by decide) n hlo
  change n < 1826
  omega


-- Witnesses for 1826 through 1873, in order.
private def rows_39 : List Witness := [
    ⟨370, 211556752854385743383003075047566523005919716545143554721844130148679940546123, 211556752854385743383003075047566523005919716545143554721844130148679940547579⟩,
    ⟨12, 322, 2137⟩,
    ⟨4, 7, 1831⟩,
    ⟨11, 199, 2017⟩,
    ⟨2, 3, 1831⟩,
    ⟨1, 1, 1831⟩,
    ⟨8, 47, 1871⟩,
    ⟨12, 322, 2143⟩,
    ⟨8, 47, 1873⟩,
    ⟨6, 18, 1847⟩,
    ⟨10, 123, 1949⟩,
    ⟨29, 1149851, 1151659⟩,
    ⟨8, 47, 1877⟩,
    ⟨7, 29, 1861⟩,
    ⟨8, 47, 1879⟩,
    ⟨5, 11, 1847⟩,
    ⟨14, 843, 2671⟩,
    ⟨12, 322, 2153⟩,
    ⟨4, 7, 1847⟩,
    ⟨7, 29, 1867⟩,
    ⟨2, 3, 1847⟩,
    ⟨1, 1, 1847⟩,
    ⟨14, 843, 2677⟩,
    ⟨6, 18, 1861⟩,
    ⟨8, 47, 1889⟩,
    ⟨7, 29, 1873⟩,
    ⟨26, 271443, 273269⟩,
    ⟨17, 3571, 5407⟩,
    ⟨14, 843, 2683⟩,
    ⟨5, 11, 1861⟩,
    ⟨20, 15127, 16963⟩,
    ⟨7, 29, 1879⟩,
    ⟨4, 7, 1861⟩,
    ⟨6, 18, 1871⟩,
    ⟨2, 3, 1861⟩,
    ⟨1, 1, 1861⟩,
    ⟨8, 47, 1901⟩,
    ⟨13, 521, 2371⟩,
    ⟨4, 7, 1867⟩,
    ⟨5, 11, 1871⟩,
    ⟨2, 3, 1867⟩,
    ⟨1, 1, 1867⟩,
    ⟨4, 7, 1871⟩,
    ⟨12, 322, 2179⟩,
    ⟨2, 3, 1871⟩,
    ⟨1, 1, 1871⟩,
    ⟨2, 3, 1873⟩,
    ⟨1, 1, 1873⟩]

private theorem cert_39 : certifiedRows rows_39 :=
    ⟨⟨number_370, prime_211556752854385743383003075047566523005919716545143554721844130148679940547579⟩,
    ⟨⟨number_12, prime_2137⟩,
    ⟨⟨number_4, prime_1831⟩,
    ⟨⟨number_11, prime_2017⟩,
    ⟨⟨number_2, prime_1831⟩,
    ⟨⟨number_1, prime_1831⟩,
    ⟨⟨number_8, prime_1871⟩,
    ⟨⟨number_12, prime_2143⟩,
    ⟨⟨number_8, prime_1873⟩,
    ⟨⟨number_6, prime_1847⟩,
    ⟨⟨number_10, prime_1949⟩,
    ⟨⟨number_29, prime_1151659⟩,
    ⟨⟨number_8, prime_1877⟩,
    ⟨⟨number_7, prime_1861⟩,
    ⟨⟨number_8, prime_1879⟩,
    ⟨⟨number_5, prime_1847⟩,
    ⟨⟨number_14, prime_2671⟩,
    ⟨⟨number_12, prime_2153⟩,
    ⟨⟨number_4, prime_1847⟩,
    ⟨⟨number_7, prime_1867⟩,
    ⟨⟨number_2, prime_1847⟩,
    ⟨⟨number_1, prime_1847⟩,
    ⟨⟨number_14, prime_2677⟩,
    ⟨⟨number_6, prime_1861⟩,
    ⟨⟨number_8, prime_1889⟩,
    ⟨⟨number_7, prime_1873⟩,
    ⟨⟨number_26, prime_273269⟩,
    ⟨⟨number_17, prime_5407⟩,
    ⟨⟨number_14, prime_2683⟩,
    ⟨⟨number_5, prime_1861⟩,
    ⟨⟨number_20, prime_16963⟩,
    ⟨⟨number_7, prime_1879⟩,
    ⟨⟨number_4, prime_1861⟩,
    ⟨⟨number_6, prime_1871⟩,
    ⟨⟨number_2, prime_1861⟩,
    ⟨⟨number_1, prime_1861⟩,
    ⟨⟨number_8, prime_1901⟩,
    ⟨⟨number_13, prime_2371⟩,
    ⟨⟨number_4, prime_1867⟩,
    ⟨⟨number_5, prime_1871⟩,
    ⟨⟨number_2, prime_1867⟩,
    ⟨⟨number_1, prime_1867⟩,
    ⟨⟨number_4, prime_1871⟩,
    ⟨⟨number_12, prime_2179⟩,
    ⟨⟨number_2, prime_1871⟩,
    ⟨⟨number_1, prime_1871⟩,
    ⟨⟨number_2, prime_1873⟩,
    ⟨⟨number_1, prime_1873⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_39 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1873) :
    0 < a n := by
  apply ofRows rows_39 cert_39 1826 (by decide) n hlo
  change n < 1874
  omega


-- Witnesses for 1874 through 1921, in order.
private def rows_40 : List Witness := [
    ⟨4, 7, 1877⟩,
    ⟨11, 199, 2063⟩,
    ⟨2, 3, 1877⟩,
    ⟨1, 1, 1877⟩,
    ⟨2, 3, 1879⟩,
    ⟨1, 1, 1879⟩,
    ⟨10, 123, 1993⟩,
    ⟨11, 199, 2069⟩,
    ⟨9, 76, 1949⟩,
    ⟨5, 11, 1889⟩,
    ⟨9, 76, 1951⟩,
    ⟨7, 29, 1907⟩,
    ⟨4, 7, 1889⟩,
    ⟨17, 3571, 5441⟩,
    ⟨2, 3, 1889⟩,
    ⟨1, 1, 1889⟩,
    ⟨10, 123, 2003⟩,
    ⟨7, 29, 1913⟩,
    ⟨8, 47, 1931⟩,
    ⟨11, 199, 2081⟩,
    ⟨8, 47, 1933⟩,
    ⟨5, 11, 1901⟩,
    ⟨26, 271443, 273313⟩,
    ⟨12, 322, 2207⟩,
    ⟨4, 7, 1901⟩,
    ⟨11, 199, 2087⟩,
    ⟨2, 3, 1901⟩,
    ⟨1, 1, 1901⟩,
    ⟨14, 843, 2731⟩,
    ⟨12, 322, 2213⟩,
    ⟨4, 7, 1907⟩,
    ⟨24, 103682, 105563⟩,
    ⟨2, 3, 1907⟩,
    ⟨1, 1, 1907⟩,
    ⟨15, 1364, 3257⟩,
    ⟨7, 29, 1931⟩,
    ⟨4, 7, 1913⟩,
    ⟨7, 29, 1933⟩,
    ⟨2, 3, 1913⟩,
    ⟨1, 1, 1913⟩,
    ⟨10, 123, 2027⟩,
    ⟨13, 521, 2423⟩,
    ⟨10, 123, 2029⟩,
    ⟨17, 3571, 5471⟩,
    ⟨32, 4870847, 4872733⟩,
    ⟨6, 18, 1931⟩,
    ⟨9, 76, 1987⟩,
    ⟨6, 18, 1933⟩]

private theorem cert_40 : certifiedRows rows_40 :=
    ⟨⟨number_4, prime_1877⟩,
    ⟨⟨number_11, prime_2063⟩,
    ⟨⟨number_2, prime_1877⟩,
    ⟨⟨number_1, prime_1877⟩,
    ⟨⟨number_2, prime_1879⟩,
    ⟨⟨number_1, prime_1879⟩,
    ⟨⟨number_10, prime_1993⟩,
    ⟨⟨number_11, prime_2069⟩,
    ⟨⟨number_9, prime_1949⟩,
    ⟨⟨number_5, prime_1889⟩,
    ⟨⟨number_9, prime_1951⟩,
    ⟨⟨number_7, prime_1907⟩,
    ⟨⟨number_4, prime_1889⟩,
    ⟨⟨number_17, prime_5441⟩,
    ⟨⟨number_2, prime_1889⟩,
    ⟨⟨number_1, prime_1889⟩,
    ⟨⟨number_10, prime_2003⟩,
    ⟨⟨number_7, prime_1913⟩,
    ⟨⟨number_8, prime_1931⟩,
    ⟨⟨number_11, prime_2081⟩,
    ⟨⟨number_8, prime_1933⟩,
    ⟨⟨number_5, prime_1901⟩,
    ⟨⟨number_26, prime_273313⟩,
    ⟨⟨number_12, prime_2207⟩,
    ⟨⟨number_4, prime_1901⟩,
    ⟨⟨number_11, prime_2087⟩,
    ⟨⟨number_2, prime_1901⟩,
    ⟨⟨number_1, prime_1901⟩,
    ⟨⟨number_14, prime_2731⟩,
    ⟨⟨number_12, prime_2213⟩,
    ⟨⟨number_4, prime_1907⟩,
    ⟨⟨number_24, prime_105563⟩,
    ⟨⟨number_2, prime_1907⟩,
    ⟨⟨number_1, prime_1907⟩,
    ⟨⟨number_15, prime_3257⟩,
    ⟨⟨number_7, prime_1931⟩,
    ⟨⟨number_4, prime_1913⟩,
    ⟨⟨number_7, prime_1933⟩,
    ⟨⟨number_2, prime_1913⟩,
    ⟨⟨number_1, prime_1913⟩,
    ⟨⟨number_10, prime_2027⟩,
    ⟨⟨number_13, prime_2423⟩,
    ⟨⟨number_10, prime_2029⟩,
    ⟨⟨number_17, prime_5471⟩,
    ⟨⟨number_32, prime_4872733⟩,
    ⟨⟨number_6, prime_1931⟩,
    ⟨⟨number_9, prime_1987⟩,
    ⟨⟨number_6, prime_1933⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_40 (n : ℕ) (hlo : 1874 ≤ n) (hhi : n ≤ 1921) :
    0 < a n := by
  apply ofRows rows_40 cert_40 1874 (by decide) n hlo
  change n < 1922
  omega


-- Witnesses for 1922 through 1969, in order.
private def rows_41 : List Witness := [
    ⟨15, 1364, 3271⟩,
    ⟨11, 199, 2111⟩,
    ⟨14, 843, 2753⟩,
    ⟨5, 11, 1931⟩,
    ⟨9, 76, 1993⟩,
    ⟨5, 11, 1933⟩,
    ⟨4, 7, 1931⟩,
    ⟨7, 29, 1951⟩,
    ⟨2, 3, 1931⟩,
    ⟨1, 1, 1931⟩,
    ⟨2, 3, 1933⟩,
    ⟨1, 1, 1933⟩,
    ⟨8, 47, 1973⟩,
    ⟨36, 33385282, 33387181⟩,
    ⟨9, 76, 2003⟩,
    ⟨6, 18, 1949⟩,
    ⟨14, 843, 2767⟩,
    ⟨6, 18, 1951⟩,
    ⟨8, 47, 1979⟩,
    ⟨11, 199, 2129⟩,
    ⟨16, 2207, 4133⟩,
    ⟨5, 11, 1949⟩,
    ⟨9, 76, 2011⟩,
    ⟨5, 11, 1951⟩,
    ⟨4, 7, 1949⟩,
    ⟨17, 3571, 5501⟩,
    ⟨2, 3, 1949⟩,
    ⟨1, 1, 1949⟩,
    ⟨2, 3, 1951⟩,
    ⟨1, 1, 1951⟩,
    ⟨15, 1364, 3301⟩,
    ⟨11, 199, 2141⟩,
    ⟨8, 47, 1993⟩,
    ⟨11, 199, 2143⟩,
    ⟨10, 123, 2069⟩,
    ⟨7, 29, 1979⟩,
    ⟨8, 47, 1997⟩,
    ⟨12, 322, 2269⟩,
    ⟨8, 47, 1999⟩,
    ⟨6, 18, 1973⟩,
    ⟨9, 76, 2029⟩,
    ⟨12, 322, 2273⟩,
    ⟨8, 47, 2003⟩,
    ⟨7, 29, 1987⟩,
    ⟨16, 2207, 4157⟩,
    ⟨5, 11, 1973⟩,
    ⟨10, 123, 2081⟩,
    ⟨13, 521, 2477⟩]

private theorem cert_41 : certifiedRows rows_41 :=
    ⟨⟨number_15, prime_3271⟩,
    ⟨⟨number_11, prime_2111⟩,
    ⟨⟨number_14, prime_2753⟩,
    ⟨⟨number_5, prime_1931⟩,
    ⟨⟨number_9, prime_1993⟩,
    ⟨⟨number_5, prime_1933⟩,
    ⟨⟨number_4, prime_1931⟩,
    ⟨⟨number_7, prime_1951⟩,
    ⟨⟨number_2, prime_1931⟩,
    ⟨⟨number_1, prime_1931⟩,
    ⟨⟨number_2, prime_1933⟩,
    ⟨⟨number_1, prime_1933⟩,
    ⟨⟨number_8, prime_1973⟩,
    ⟨⟨number_36, prime_33387181⟩,
    ⟨⟨number_9, prime_2003⟩,
    ⟨⟨number_6, prime_1949⟩,
    ⟨⟨number_14, prime_2767⟩,
    ⟨⟨number_6, prime_1951⟩,
    ⟨⟨number_8, prime_1979⟩,
    ⟨⟨number_11, prime_2129⟩,
    ⟨⟨number_16, prime_4133⟩,
    ⟨⟨number_5, prime_1949⟩,
    ⟨⟨number_9, prime_2011⟩,
    ⟨⟨number_5, prime_1951⟩,
    ⟨⟨number_4, prime_1949⟩,
    ⟨⟨number_17, prime_5501⟩,
    ⟨⟨number_2, prime_1949⟩,
    ⟨⟨number_1, prime_1949⟩,
    ⟨⟨number_2, prime_1951⟩,
    ⟨⟨number_1, prime_1951⟩,
    ⟨⟨number_15, prime_3301⟩,
    ⟨⟨number_11, prime_2141⟩,
    ⟨⟨number_8, prime_1993⟩,
    ⟨⟨number_11, prime_2143⟩,
    ⟨⟨number_10, prime_2069⟩,
    ⟨⟨number_7, prime_1979⟩,
    ⟨⟨number_8, prime_1997⟩,
    ⟨⟨number_12, prime_2269⟩,
    ⟨⟨number_8, prime_1999⟩,
    ⟨⟨number_6, prime_1973⟩,
    ⟨⟨number_9, prime_2029⟩,
    ⟨⟨number_12, prime_2273⟩,
    ⟨⟨number_8, prime_2003⟩,
    ⟨⟨number_7, prime_1987⟩,
    ⟨⟨number_16, prime_4157⟩,
    ⟨⟨number_5, prime_1973⟩,
    ⟨⟨number_10, prime_2081⟩,
    ⟨⟨number_13, prime_2477⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_41 (n : ℕ) (hlo : 1922 ≤ n) (hhi : n ≤ 1969) :
    0 < a n := by
  apply ofRows rows_41 cert_41 1922 (by decide) n hlo
  change n < 1970
  omega


-- Witnesses for 1970 through 2017, in order.
private def rows_42 : List Witness := [
    ⟨4, 7, 1973⟩,
    ⟨7, 29, 1993⟩,
    ⟨2, 3, 1973⟩,
    ⟨1, 1, 1973⟩,
    ⟨10, 123, 2087⟩,
    ⟨6, 18, 1987⟩,
    ⟨4, 7, 1979⟩,
    ⟨7, 29, 1999⟩,
    ⟨2, 3, 1979⟩,
    ⟨1, 1, 1979⟩,
    ⟨15, 1364, 3329⟩,
    ⟨5, 11, 1987⟩,
    ⟨15, 1364, 3331⟩,
    ⟨12, 322, 2293⟩,
    ⟨4, 7, 1987⟩,
    ⟨6, 18, 1997⟩,
    ⟨2, 3, 1987⟩,
    ⟨1, 1, 1987⟩,
    ⟨8, 47, 2027⟩,
    ⟨7, 29, 2011⟩,
    ⟨4, 7, 1993⟩,
    ⟨5, 11, 1997⟩,
    ⟨2, 3, 1993⟩,
    ⟨1, 1, 1993⟩,
    ⟨4, 7, 1997⟩,
    ⟨7, 29, 2017⟩,
    ⟨2, 3, 1997⟩,
    ⟨1, 1, 1997⟩,
    ⟨2, 3, 1999⟩,
    ⟨1, 1, 1999⟩,
    ⟨4, 7, 2003⟩,
    ⟨12, 322, 2311⟩,
    ⟨2, 3, 2003⟩,
    ⟨1, 1, 2003⟩,
    ⟨14, 843, 2833⟩,
    ⟨5, 11, 2011⟩,
    ⟨100, 792070839848372253127, 792070839848372255033⟩,
    ⟨7, 29, 2029⟩,
    ⟨4, 7, 2011⟩,
    ⟨17, 3571, 5563⟩,
    ⟨2, 3, 2011⟩,
    ⟨1, 1, 2011⟩,
    ⟨15, 1364, 3361⟩,
    ⟨13, 521, 2521⟩,
    ⟨4, 7, 2017⟩,
    ⟨6, 18, 2027⟩,
    ⟨2, 3, 2017⟩,
    ⟨1, 1, 2017⟩]

private theorem cert_42 : certifiedRows rows_42 :=
    ⟨⟨number_4, prime_1973⟩,
    ⟨⟨number_7, prime_1993⟩,
    ⟨⟨number_2, prime_1973⟩,
    ⟨⟨number_1, prime_1973⟩,
    ⟨⟨number_10, prime_2087⟩,
    ⟨⟨number_6, prime_1987⟩,
    ⟨⟨number_4, prime_1979⟩,
    ⟨⟨number_7, prime_1999⟩,
    ⟨⟨number_2, prime_1979⟩,
    ⟨⟨number_1, prime_1979⟩,
    ⟨⟨number_15, prime_3329⟩,
    ⟨⟨number_5, prime_1987⟩,
    ⟨⟨number_15, prime_3331⟩,
    ⟨⟨number_12, prime_2293⟩,
    ⟨⟨number_4, prime_1987⟩,
    ⟨⟨number_6, prime_1997⟩,
    ⟨⟨number_2, prime_1987⟩,
    ⟨⟨number_1, prime_1987⟩,
    ⟨⟨number_8, prime_2027⟩,
    ⟨⟨number_7, prime_2011⟩,
    ⟨⟨number_4, prime_1993⟩,
    ⟨⟨number_5, prime_1997⟩,
    ⟨⟨number_2, prime_1993⟩,
    ⟨⟨number_1, prime_1993⟩,
    ⟨⟨number_4, prime_1997⟩,
    ⟨⟨number_7, prime_2017⟩,
    ⟨⟨number_2, prime_1997⟩,
    ⟨⟨number_1, prime_1997⟩,
    ⟨⟨number_2, prime_1999⟩,
    ⟨⟨number_1, prime_1999⟩,
    ⟨⟨number_4, prime_2003⟩,
    ⟨⟨number_12, prime_2311⟩,
    ⟨⟨number_2, prime_2003⟩,
    ⟨⟨number_1, prime_2003⟩,
    ⟨⟨number_14, prime_2833⟩,
    ⟨⟨number_5, prime_2011⟩,
    ⟨⟨number_100, prime_792070839848372255033⟩,
    ⟨⟨number_7, prime_2029⟩,
    ⟨⟨number_4, prime_2011⟩,
    ⟨⟨number_17, prime_5563⟩,
    ⟨⟨number_2, prime_2011⟩,
    ⟨⟨number_1, prime_2011⟩,
    ⟨⟨number_15, prime_3361⟩,
    ⟨⟨number_13, prime_2521⟩,
    ⟨⟨number_4, prime_2017⟩,
    ⟨⟨number_6, prime_2027⟩,
    ⟨⟨number_2, prime_2017⟩,
    ⟨⟨number_1, prime_2017⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_42 (n : ℕ) (hlo : 1970 ≤ n) (hhi : n ≤ 2017) :
    0 < a n := by
  apply ofRows rows_42 cert_42 1970 (by decide) n hlo
  change n < 2018
  omega


-- Witnesses for 2018 through 2065, in order.
private def rows_43 : List Witness := [
    ⟨10, 123, 2131⟩,
    ⟨11, 199, 2207⟩,
    ⟨9, 76, 2087⟩,
    ⟨5, 11, 2027⟩,
    ⟨9, 76, 2089⟩,
    ⟨5, 11, 2029⟩,
    ⟨4, 7, 2027⟩,
    ⟨11, 199, 2213⟩,
    ⟨2, 3, 2027⟩,
    ⟨1, 1, 2027⟩,
    ⟨2, 3, 2029⟩,
    ⟨1, 1, 2029⟩,
    ⟨8, 47, 2069⟩,
    ⟨7, 29, 2053⟩,
    ⟨9, 76, 2099⟩,
    ⟨5, 11, 2039⟩,
    ⟨21, 24476, 26489⟩,
    ⟨13, 521, 2543⟩,
    ⟨4, 7, 2039⟩,
    ⟨12, 322, 2347⟩,
    ⟨2, 3, 2039⟩,
    ⟨1, 1, 2039⟩,
    ⟨10, 123, 2153⟩,
    ⟨6, 18, 2053⟩,
    ⟨8, 47, 2081⟩,
    ⟨13, 521, 2551⟩,
    ⟨8, 47, 2083⟩,
    ⟨43, 969323029, 969325031⟩,
    ⟨9, 76, 2113⟩,
    ⟨5, 11, 2053⟩,
    ⟨8, 47, 2087⟩,
    ⟨11, 199, 2237⟩,
    ⟨4, 7, 2053⟩,
    ⟨6, 18, 2063⟩,
    ⟨2, 3, 2053⟩,
    ⟨1, 1, 2053⟩,
    ⟨106, 14213134522220588579643, 14213134522220588581591⟩,
    ⟨11, 199, 2243⟩,
    ⟨26, 271443, 273473⟩,
    ⟨5, 11, 2063⟩,
    ⟨14, 843, 2887⟩,
    ⟨7, 29, 2081⟩,
    ⟨4, 7, 2063⟩,
    ⟨7, 29, 2083⟩,
    ⟨2, 3, 2063⟩,
    ⟨1, 1, 2063⟩,
    ⟨9, 76, 2131⟩,
    ⟨7, 29, 2087⟩]

private theorem cert_43 : certifiedRows rows_43 :=
    ⟨⟨number_10, prime_2131⟩,
    ⟨⟨number_11, prime_2207⟩,
    ⟨⟨number_9, prime_2087⟩,
    ⟨⟨number_5, prime_2027⟩,
    ⟨⟨number_9, prime_2089⟩,
    ⟨⟨number_5, prime_2029⟩,
    ⟨⟨number_4, prime_2027⟩,
    ⟨⟨number_11, prime_2213⟩,
    ⟨⟨number_2, prime_2027⟩,
    ⟨⟨number_1, prime_2027⟩,
    ⟨⟨number_2, prime_2029⟩,
    ⟨⟨number_1, prime_2029⟩,
    ⟨⟨number_8, prime_2069⟩,
    ⟨⟨number_7, prime_2053⟩,
    ⟨⟨number_9, prime_2099⟩,
    ⟨⟨number_5, prime_2039⟩,
    ⟨⟨number_21, prime_26489⟩,
    ⟨⟨number_13, prime_2543⟩,
    ⟨⟨number_4, prime_2039⟩,
    ⟨⟨number_12, prime_2347⟩,
    ⟨⟨number_2, prime_2039⟩,
    ⟨⟨number_1, prime_2039⟩,
    ⟨⟨number_10, prime_2153⟩,
    ⟨⟨number_6, prime_2053⟩,
    ⟨⟨number_8, prime_2081⟩,
    ⟨⟨number_13, prime_2551⟩,
    ⟨⟨number_8, prime_2083⟩,
    ⟨⟨number_43, prime_969325031⟩,
    ⟨⟨number_9, prime_2113⟩,
    ⟨⟨number_5, prime_2053⟩,
    ⟨⟨number_8, prime_2087⟩,
    ⟨⟨number_11, prime_2237⟩,
    ⟨⟨number_4, prime_2053⟩,
    ⟨⟨number_6, prime_2063⟩,
    ⟨⟨number_2, prime_2053⟩,
    ⟨⟨number_1, prime_2053⟩,
    ⟨⟨number_106, prime_14213134522220588581591⟩,
    ⟨⟨number_11, prime_2243⟩,
    ⟨⟨number_26, prime_273473⟩,
    ⟨⟨number_5, prime_2063⟩,
    ⟨⟨number_14, prime_2887⟩,
    ⟨⟨number_7, prime_2081⟩,
    ⟨⟨number_4, prime_2063⟩,
    ⟨⟨number_7, prime_2083⟩,
    ⟨⟨number_2, prime_2063⟩,
    ⟨⟨number_1, prime_2063⟩,
    ⟨⟨number_9, prime_2131⟩,
    ⟨⟨number_7, prime_2087⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_43 (n : ℕ) (hlo : 2018 ≤ n) (hhi : n ≤ 2065) :
    0 < a n := by
  apply ofRows rows_43 cert_43 2018 (by decide) n hlo
  change n < 2066
  omega


-- Witnesses for 2066 through 2113, in order.
private def rows_44 : List Witness := [
    ⟨4, 7, 2069⟩,
    ⟨7, 29, 2089⟩,
    ⟨2, 3, 2069⟩,
    ⟨1, 1, 2069⟩,
    ⟨9, 76, 2137⟩,
    ⟨6, 18, 2083⟩,
    ⟨8, 47, 2111⟩,
    ⟨12, 322, 2383⟩,
    ⟨8, 47, 2113⟩,
    ⟨5, 11, 2081⟩,
    ⟨9, 76, 2143⟩,
    ⟨5, 11, 2083⟩,
    ⟨4, 7, 2081⟩,
    ⟨11, 199, 2267⟩,
    ⟨2, 3, 2081⟩,
    ⟨1, 1, 2081⟩,
    ⟨2, 3, 2083⟩,
    ⟨1, 1, 2083⟩,
    ⟨4, 7, 2087⟩,
    ⟨11, 199, 2273⟩,
    ⟨2, 3, 2087⟩,
    ⟨1, 1, 2087⟩,
    ⟨2, 3, 2089⟩,
    ⟨1, 1, 2089⟩,
    ⟨8, 47, 2129⟩,
    ⟨7, 29, 2113⟩,
    ⟨8, 47, 2131⟩,
    ⟨5, 11, 2099⟩,
    ⟨9, 76, 2161⟩,
    ⟨25, 167761, 169831⟩,
    ⟨4, 7, 2099⟩,
    ⟨17, 3571, 5651⟩,
    ⟨2, 3, 2099⟩,
    ⟨1, 1, 2099⟩,
    ⟨10, 123, 2213⟩,
    ⟨6, 18, 2113⟩,
    ⟨8, 47, 2141⟩,
    ⟨17, 3571, 5657⟩,
    ⟨8, 47, 2143⟩,
    ⟨5, 11, 2111⟩,
    ⟨16, 2207, 4297⟩,
    ⟨5, 11, 2113⟩,
    ⟨4, 7, 2111⟩,
    ⟨7, 29, 2131⟩,
    ⟨2, 3, 2111⟩,
    ⟨1, 1, 2111⟩,
    ⟨2, 3, 2113⟩,
    ⟨1, 1, 2113⟩]

private theorem cert_44 : certifiedRows rows_44 :=
    ⟨⟨number_4, prime_2069⟩,
    ⟨⟨number_7, prime_2089⟩,
    ⟨⟨number_2, prime_2069⟩,
    ⟨⟨number_1, prime_2069⟩,
    ⟨⟨number_9, prime_2137⟩,
    ⟨⟨number_6, prime_2083⟩,
    ⟨⟨number_8, prime_2111⟩,
    ⟨⟨number_12, prime_2383⟩,
    ⟨⟨number_8, prime_2113⟩,
    ⟨⟨number_5, prime_2081⟩,
    ⟨⟨number_9, prime_2143⟩,
    ⟨⟨number_5, prime_2083⟩,
    ⟨⟨number_4, prime_2081⟩,
    ⟨⟨number_11, prime_2267⟩,
    ⟨⟨number_2, prime_2081⟩,
    ⟨⟨number_1, prime_2081⟩,
    ⟨⟨number_2, prime_2083⟩,
    ⟨⟨number_1, prime_2083⟩,
    ⟨⟨number_4, prime_2087⟩,
    ⟨⟨number_11, prime_2273⟩,
    ⟨⟨number_2, prime_2087⟩,
    ⟨⟨number_1, prime_2087⟩,
    ⟨⟨number_2, prime_2089⟩,
    ⟨⟨number_1, prime_2089⟩,
    ⟨⟨number_8, prime_2129⟩,
    ⟨⟨number_7, prime_2113⟩,
    ⟨⟨number_8, prime_2131⟩,
    ⟨⟨number_5, prime_2099⟩,
    ⟨⟨number_9, prime_2161⟩,
    ⟨⟨number_25, prime_169831⟩,
    ⟨⟨number_4, prime_2099⟩,
    ⟨⟨number_17, prime_5651⟩,
    ⟨⟨number_2, prime_2099⟩,
    ⟨⟨number_1, prime_2099⟩,
    ⟨⟨number_10, prime_2213⟩,
    ⟨⟨number_6, prime_2113⟩,
    ⟨⟨number_8, prime_2141⟩,
    ⟨⟨number_17, prime_5657⟩,
    ⟨⟨number_8, prime_2143⟩,
    ⟨⟨number_5, prime_2111⟩,
    ⟨⟨number_16, prime_4297⟩,
    ⟨⟨number_5, prime_2113⟩,
    ⟨⟨number_4, prime_2111⟩,
    ⟨⟨number_7, prime_2131⟩,
    ⟨⟨number_2, prime_2111⟩,
    ⟨⟨number_1, prime_2111⟩,
    ⟨⟨number_2, prime_2113⟩,
    ⟨⟨number_1, prime_2113⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_44 (n : ℕ) (hlo : 2066 ≤ n) (hhi : n ≤ 2113) :
    0 < a n := by
  apply ofRows rows_44 cert_44 2066 (by decide) n hlo
  change n < 2114
  omega


-- Witnesses for 2114 through 2161, in order.
private def rows_45 : List Witness := [
    ⟨8, 47, 2153⟩,
    ⟨7, 29, 2137⟩,
    ⟨38, 87403803, 87405881⟩,
    ⟨6, 18, 2129⟩,
    ⟨15, 1364, 3467⟩,
    ⟨6, 18, 2131⟩,
    ⟨15, 1364, 3469⟩,
    ⟨7, 29, 2143⟩,
    ⟨8, 47, 2161⟩,
    ⟨5, 11, 2129⟩,
    ⟨10, 123, 2237⟩,
    ⟨5, 11, 2131⟩,
    ⟨4, 7, 2129⟩,
    ⟨12, 322, 2437⟩,
    ⟨2, 3, 2129⟩,
    ⟨1, 1, 2129⟩,
    ⟨2, 3, 2131⟩,
    ⟨1, 1, 2131⟩,
    ⟨20, 15127, 17239⟩,
    ⟨36, 33385282, 33387379⟩,
    ⟨4, 7, 2137⟩,
    ⟨5, 11, 2141⟩,
    ⟨2, 3, 2137⟩,
    ⟨1, 1, 2137⟩,
    ⟨4, 7, 2141⟩,
    ⟨7, 29, 2161⟩,
    ⟨2, 3, 2141⟩,
    ⟨1, 1, 2141⟩,
    ⟨2, 3, 2143⟩,
    ⟨1, 1, 2143⟩,
    ⟨34, 12752043, 12754153⟩,
    ⟨11, 199, 2333⟩,
    ⟨9, 76, 2213⟩,
    ⟨5, 11, 2153⟩,
    ⟨16, 2207, 4339⟩,
    ⟨6, 18, 2161⟩,
    ⟨4, 7, 2153⟩,
    ⟨11, 199, 2339⟩,
    ⟨2, 3, 2153⟩,
    ⟨1, 1, 2153⟩,
    ⟨9, 76, 2221⟩,
    ⟨5, 11, 2161⟩,
    ⟨10, 123, 2269⟩,
    ⟨7, 29, 2179⟩,
    ⟨4, 7, 2161⟩,
    ⟨11, 199, 2347⟩,
    ⟨2, 3, 2161⟩,
    ⟨1, 1, 2161⟩]

private theorem cert_45 : certifiedRows rows_45 :=
    ⟨⟨number_8, prime_2153⟩,
    ⟨⟨number_7, prime_2137⟩,
    ⟨⟨number_38, prime_87405881⟩,
    ⟨⟨number_6, prime_2129⟩,
    ⟨⟨number_15, prime_3467⟩,
    ⟨⟨number_6, prime_2131⟩,
    ⟨⟨number_15, prime_3469⟩,
    ⟨⟨number_7, prime_2143⟩,
    ⟨⟨number_8, prime_2161⟩,
    ⟨⟨number_5, prime_2129⟩,
    ⟨⟨number_10, prime_2237⟩,
    ⟨⟨number_5, prime_2131⟩,
    ⟨⟨number_4, prime_2129⟩,
    ⟨⟨number_12, prime_2437⟩,
    ⟨⟨number_2, prime_2129⟩,
    ⟨⟨number_1, prime_2129⟩,
    ⟨⟨number_2, prime_2131⟩,
    ⟨⟨number_1, prime_2131⟩,
    ⟨⟨number_20, prime_17239⟩,
    ⟨⟨number_36, prime_33387379⟩,
    ⟨⟨number_4, prime_2137⟩,
    ⟨⟨number_5, prime_2141⟩,
    ⟨⟨number_2, prime_2137⟩,
    ⟨⟨number_1, prime_2137⟩,
    ⟨⟨number_4, prime_2141⟩,
    ⟨⟨number_7, prime_2161⟩,
    ⟨⟨number_2, prime_2141⟩,
    ⟨⟨number_1, prime_2141⟩,
    ⟨⟨number_2, prime_2143⟩,
    ⟨⟨number_1, prime_2143⟩,
    ⟨⟨number_34, prime_12754153⟩,
    ⟨⟨number_11, prime_2333⟩,
    ⟨⟨number_9, prime_2213⟩,
    ⟨⟨number_5, prime_2153⟩,
    ⟨⟨number_16, prime_4339⟩,
    ⟨⟨number_6, prime_2161⟩,
    ⟨⟨number_4, prime_2153⟩,
    ⟨⟨number_11, prime_2339⟩,
    ⟨⟨number_2, prime_2153⟩,
    ⟨⟨number_1, prime_2153⟩,
    ⟨⟨number_9, prime_2221⟩,
    ⟨⟨number_5, prime_2161⟩,
    ⟨⟨number_10, prime_2269⟩,
    ⟨⟨number_7, prime_2179⟩,
    ⟨⟨number_4, prime_2161⟩,
    ⟨⟨number_11, prime_2347⟩,
    ⟨⟨number_2, prime_2161⟩,
    ⟨⟨number_1, prime_2161⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_45 (n : ℕ) (hlo : 2114 ≤ n) (hhi : n ≤ 2161) :
    0 < a n := by
  apply ofRows rows_45 cert_45 2114 (by decide) n hlo
  change n < 2162
  omega


-- Witnesses for 2162 through 2209, in order.
private def rows_46 : List Witness := [
    ⟨15, 1364, 3511⟩,
    ⟨11, 199, 2351⟩,
    ⟨8, 47, 2203⟩,
    ⟨23, 64079, 66221⟩,
    ⟨16, 2207, 4357⟩,
    ⟨6, 18, 2179⟩,
    ⟨8, 47, 2207⟩,
    ⟨11, 199, 2357⟩,
    ⟨9, 76, 2237⟩,
    ⟨24, 103682, 105829⟩,
    ⟨9, 76, 2239⟩,
    ⟨5, 11, 2179⟩,
    ⟨8, 47, 2213⟩,
    ⟨13, 521, 2683⟩,
    ⟨4, 7, 2179⟩,
    ⟨18, 5778, 7937⟩,
    ⟨2, 3, 2179⟩,
    ⟨1, 1, 2179⟩,
    ⟨10, 123, 2293⟩,
    ⟨7, 29, 2203⟩,
    ⟨8, 47, 2221⟩,
    ⟨11, 199, 2371⟩,
    ⟨9, 76, 2251⟩,
    ⟨7, 29, 2207⟩,
    ⟨20, 15127, 17293⟩,
    ⟨17, 3571, 5741⟩,
    ⟨28, 710647, 712807⟩,
    ⟨11, 199, 2377⟩,
    ⟨14, 843, 3019⟩,
    ⟨6, 18, 2203⟩,
    ⟨15, 1364, 3541⟩,
    ⟨11, 199, 2381⟩,
    ⟨14, 843, 3023⟩,
    ⟨6, 18, 2207⟩,
    ⟨10, 123, 2309⟩,
    ⟨5, 11, 2203⟩,
    ⟨8, 47, 2237⟩,
    ⟨7, 29, 2221⟩,
    ⟨4, 7, 2203⟩,
    ⟨5, 11, 2207⟩,
    ⟨2, 3, 2203⟩,
    ⟨1, 1, 2203⟩,
    ⟨4, 7, 2207⟩,
    ⟨11, 199, 2393⟩,
    ⟨2, 3, 2207⟩,
    ⟨1, 1, 2207⟩,
    ⟨14, 843, 3037⟩,
    ⟨6, 18, 2221⟩]

private theorem cert_46 : certifiedRows rows_46 :=
    ⟨⟨number_15, prime_3511⟩,
    ⟨⟨number_11, prime_2351⟩,
    ⟨⟨number_8, prime_2203⟩,
    ⟨⟨number_23, prime_66221⟩,
    ⟨⟨number_16, prime_4357⟩,
    ⟨⟨number_6, prime_2179⟩,
    ⟨⟨number_8, prime_2207⟩,
    ⟨⟨number_11, prime_2357⟩,
    ⟨⟨number_9, prime_2237⟩,
    ⟨⟨number_24, prime_105829⟩,
    ⟨⟨number_9, prime_2239⟩,
    ⟨⟨number_5, prime_2179⟩,
    ⟨⟨number_8, prime_2213⟩,
    ⟨⟨number_13, prime_2683⟩,
    ⟨⟨number_4, prime_2179⟩,
    ⟨⟨number_18, prime_7937⟩,
    ⟨⟨number_2, prime_2179⟩,
    ⟨⟨number_1, prime_2179⟩,
    ⟨⟨number_10, prime_2293⟩,
    ⟨⟨number_7, prime_2203⟩,
    ⟨⟨number_8, prime_2221⟩,
    ⟨⟨number_11, prime_2371⟩,
    ⟨⟨number_9, prime_2251⟩,
    ⟨⟨number_7, prime_2207⟩,
    ⟨⟨number_20, prime_17293⟩,
    ⟨⟨number_17, prime_5741⟩,
    ⟨⟨number_28, prime_712807⟩,
    ⟨⟨number_11, prime_2377⟩,
    ⟨⟨number_14, prime_3019⟩,
    ⟨⟨number_6, prime_2203⟩,
    ⟨⟨number_15, prime_3541⟩,
    ⟨⟨number_11, prime_2381⟩,
    ⟨⟨number_14, prime_3023⟩,
    ⟨⟨number_6, prime_2207⟩,
    ⟨⟨number_10, prime_2309⟩,
    ⟨⟨number_5, prime_2203⟩,
    ⟨⟨number_8, prime_2237⟩,
    ⟨⟨number_7, prime_2221⟩,
    ⟨⟨number_4, prime_2203⟩,
    ⟨⟨number_5, prime_2207⟩,
    ⟨⟨number_2, prime_2203⟩,
    ⟨⟨number_1, prime_2203⟩,
    ⟨⟨number_4, prime_2207⟩,
    ⟨⟨number_11, prime_2393⟩,
    ⟨⟨number_2, prime_2207⟩,
    ⟨⟨number_1, prime_2207⟩,
    ⟨⟨number_14, prime_3037⟩,
    ⟨⟨number_6, prime_2221⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_46 (n : ℕ) (hlo : 2162 ≤ n) (hhi : n ≤ 2209) :
    0 < a n := by
  apply ofRows rows_46 cert_46 2162 (by decide) n hlo
  change n < 2210
  omega


-- Witnesses for 2210 through 2257, in order.
private def rows_47 : List Witness := [
    ⟨4, 7, 2213⟩,
    ⟨11, 199, 2399⟩,
    ⟨2, 3, 2213⟩,
    ⟨1, 1, 2213⟩,
    ⟨9, 76, 2281⟩,
    ⟨5, 11, 2221⟩,
    ⟨32, 4870847, 4873031⟩,
    ⟨7, 29, 2239⟩,
    ⟨4, 7, 2221⟩,
    ⟨19, 9349, 11549⟩,
    ⟨2, 3, 2221⟩,
    ⟨1, 1, 2221⟩,
    ⟨15, 1364, 3571⟩,
    ⟨11, 199, 2411⟩,
    ⟨26, 271443, 273641⟩,
    ⟨6, 18, 2237⟩,
    ⟨9, 76, 2293⟩,
    ⟨6, 18, 2239⟩,
    ⟨8, 47, 2267⟩,
    ⟨7, 29, 2251⟩,
    ⟨8, 47, 2269⟩,
    ⟨5, 11, 2237⟩,
    ⟨14, 843, 3061⟩,
    ⟨5, 11, 2239⟩,
    ⟨4, 7, 2237⟩,
    ⟨11, 199, 2423⟩,
    ⟨2, 3, 2237⟩,
    ⟨1, 1, 2237⟩,
    ⟨2, 3, 2239⟩,
    ⟨1, 1, 2239⟩,
    ⟨4, 7, 2243⟩,
    ⟨12, 322, 2551⟩,
    ⟨2, 3, 2243⟩,
    ⟨1, 1, 2243⟩,
    ⟨9, 76, 2311⟩,
    ⟨5, 11, 2251⟩,
    ⟨21, 24476, 26701⟩,
    ⟨7, 29, 2269⟩,
    ⟨4, 7, 2251⟩,
    ⟨11, 199, 2437⟩,
    ⟨2, 3, 2251⟩,
    ⟨1, 1, 2251⟩,
    ⟨20, 15127, 17359⟩,
    ⟨11, 199, 2441⟩,
    ⟨8, 47, 2293⟩,
    ⟨6, 18, 2267⟩,
    ⟨16, 2207, 4447⟩,
    ⟨6, 18, 2269⟩]

private theorem cert_47 : certifiedRows rows_47 :=
    ⟨⟨number_4, prime_2213⟩,
    ⟨⟨number_11, prime_2399⟩,
    ⟨⟨number_2, prime_2213⟩,
    ⟨⟨number_1, prime_2213⟩,
    ⟨⟨number_9, prime_2281⟩,
    ⟨⟨number_5, prime_2221⟩,
    ⟨⟨number_32, prime_4873031⟩,
    ⟨⟨number_7, prime_2239⟩,
    ⟨⟨number_4, prime_2221⟩,
    ⟨⟨number_19, prime_11549⟩,
    ⟨⟨number_2, prime_2221⟩,
    ⟨⟨number_1, prime_2221⟩,
    ⟨⟨number_15, prime_3571⟩,
    ⟨⟨number_11, prime_2411⟩,
    ⟨⟨number_26, prime_273641⟩,
    ⟨⟨number_6, prime_2237⟩,
    ⟨⟨number_9, prime_2293⟩,
    ⟨⟨number_6, prime_2239⟩,
    ⟨⟨number_8, prime_2267⟩,
    ⟨⟨number_7, prime_2251⟩,
    ⟨⟨number_8, prime_2269⟩,
    ⟨⟨number_5, prime_2237⟩,
    ⟨⟨number_14, prime_3061⟩,
    ⟨⟨number_5, prime_2239⟩,
    ⟨⟨number_4, prime_2237⟩,
    ⟨⟨number_11, prime_2423⟩,
    ⟨⟨number_2, prime_2237⟩,
    ⟨⟨number_1, prime_2237⟩,
    ⟨⟨number_2, prime_2239⟩,
    ⟨⟨number_1, prime_2239⟩,
    ⟨⟨number_4, prime_2243⟩,
    ⟨⟨number_12, prime_2551⟩,
    ⟨⟨number_2, prime_2243⟩,
    ⟨⟨number_1, prime_2243⟩,
    ⟨⟨number_9, prime_2311⟩,
    ⟨⟨number_5, prime_2251⟩,
    ⟨⟨number_21, prime_26701⟩,
    ⟨⟨number_7, prime_2269⟩,
    ⟨⟨number_4, prime_2251⟩,
    ⟨⟨number_11, prime_2437⟩,
    ⟨⟨number_2, prime_2251⟩,
    ⟨⟨number_1, prime_2251⟩,
    ⟨⟨number_20, prime_17359⟩,
    ⟨⟨number_11, prime_2441⟩,
    ⟨⟨number_8, prime_2293⟩,
    ⟨⟨number_6, prime_2267⟩,
    ⟨⟨number_16, prime_4447⟩,
    ⟨⟨number_6, prime_2269⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_47 (n : ℕ) (hlo : 2210 ≤ n) (hhi : n ≤ 2257) :
    0 < a n := by
  apply ofRows rows_47 cert_47 2210 (by decide) n hlo
  change n < 2258
  omega


-- Witnesses for 2258 through 2305, in order.
private def rows_48 : List Witness := [
    ⟨8, 47, 2297⟩,
    ⟨7, 29, 2281⟩,
    ⟨14, 843, 3089⟩,
    ⟨5, 11, 2267⟩,
    ⟨21, 24476, 26717⟩,
    ⟨5, 11, 2269⟩,
    ⟨4, 7, 2267⟩,
    ⟨7, 29, 2287⟩,
    ⟨2, 3, 2267⟩,
    ⟨1, 1, 2267⟩,
    ⟨2, 3, 2269⟩,
    ⟨1, 1, 2269⟩,
    ⟨4, 7, 2273⟩,
    ⟨7, 29, 2293⟩,
    ⟨2, 3, 2273⟩,
    ⟨1, 1, 2273⟩,
    ⟨9, 76, 2341⟩,
    ⟨5, 11, 2281⟩,
    ⟨10, 123, 2389⟩,
    ⟨37, 54018521, 54020761⟩,
    ⟨4, 7, 2281⟩,
    ⟨11, 199, 2467⟩,
    ⟨2, 3, 2281⟩,
    ⟨1, 1, 2281⟩,
    ⟨15, 1364, 3631⟩,
    ⟨12, 322, 2593⟩,
    ⟨4, 7, 2287⟩,
    ⟨6, 18, 2297⟩,
    ⟨2, 3, 2287⟩,
    ⟨1, 1, 2287⟩,
    ⟨15, 1364, 3637⟩,
    ⟨7, 29, 2311⟩,
    ⟨4, 7, 2293⟩,
    ⟨5, 11, 2297⟩,
    ⟨2, 3, 2293⟩,
    ⟨1, 1, 2293⟩,
    ⟨4, 7, 2297⟩,
    ⟨13, 521, 2803⟩,
    ⟨2, 3, 2297⟩,
    ⟨1, 1, 2297⟩,
    ⟨10, 123, 2411⟩,
    ⟨6, 18, 2311⟩,
    ⟨8, 47, 2339⟩,
    ⟨31, 3010349, 3012619⟩,
    ⟨8, 47, 2341⟩,
    ⟨5, 11, 2309⟩,
    ⟨9, 76, 2371⟩,
    ⟨5, 11, 2311⟩]

private theorem cert_48 : certifiedRows rows_48 :=
    ⟨⟨number_8, prime_2297⟩,
    ⟨⟨number_7, prime_2281⟩,
    ⟨⟨number_14, prime_3089⟩,
    ⟨⟨number_5, prime_2267⟩,
    ⟨⟨number_21, prime_26717⟩,
    ⟨⟨number_5, prime_2269⟩,
    ⟨⟨number_4, prime_2267⟩,
    ⟨⟨number_7, prime_2287⟩,
    ⟨⟨number_2, prime_2267⟩,
    ⟨⟨number_1, prime_2267⟩,
    ⟨⟨number_2, prime_2269⟩,
    ⟨⟨number_1, prime_2269⟩,
    ⟨⟨number_4, prime_2273⟩,
    ⟨⟨number_7, prime_2293⟩,
    ⟨⟨number_2, prime_2273⟩,
    ⟨⟨number_1, prime_2273⟩,
    ⟨⟨number_9, prime_2341⟩,
    ⟨⟨number_5, prime_2281⟩,
    ⟨⟨number_10, prime_2389⟩,
    ⟨⟨number_37, prime_54020761⟩,
    ⟨⟨number_4, prime_2281⟩,
    ⟨⟨number_11, prime_2467⟩,
    ⟨⟨number_2, prime_2281⟩,
    ⟨⟨number_1, prime_2281⟩,
    ⟨⟨number_15, prime_3631⟩,
    ⟨⟨number_12, prime_2593⟩,
    ⟨⟨number_4, prime_2287⟩,
    ⟨⟨number_6, prime_2297⟩,
    ⟨⟨number_2, prime_2287⟩,
    ⟨⟨number_1, prime_2287⟩,
    ⟨⟨number_15, prime_3637⟩,
    ⟨⟨number_7, prime_2311⟩,
    ⟨⟨number_4, prime_2293⟩,
    ⟨⟨number_5, prime_2297⟩,
    ⟨⟨number_2, prime_2293⟩,
    ⟨⟨number_1, prime_2293⟩,
    ⟨⟨number_4, prime_2297⟩,
    ⟨⟨number_13, prime_2803⟩,
    ⟨⟨number_2, prime_2297⟩,
    ⟨⟨number_1, prime_2297⟩,
    ⟨⟨number_10, prime_2411⟩,
    ⟨⟨number_6, prime_2311⟩,
    ⟨⟨number_8, prime_2339⟩,
    ⟨⟨number_31, prime_3012619⟩,
    ⟨⟨number_8, prime_2341⟩,
    ⟨⟨number_5, prime_2309⟩,
    ⟨⟨number_9, prime_2371⟩,
    ⟨⟨number_5, prime_2311⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_48 (n : ℕ) (hlo : 2258 ≤ n) (hhi : n ≤ 2305) :
    0 < a n := by
  apply ofRows rows_48 cert_48 2258 (by decide) n hlo
  change n < 2306
  omega


-- Witnesses for 2306 through 2353, in order.
private def rows_49 : List Witness := [
    ⟨4, 7, 2309⟩,
    ⟨12, 322, 2617⟩,
    ⟨2, 3, 2309⟩,
    ⟨1, 1, 2309⟩,
    ⟨2, 3, 2311⟩,
    ⟨1, 1, 2311⟩,
    ⟨8, 47, 2351⟩,
    ⟨17, 3571, 5867⟩,
    ⟨9, 76, 2381⟩,
    ⟨11, 199, 2503⟩,
    ⟨9, 76, 2383⟩,
    ⟨7, 29, 2339⟩,
    ⟨8, 47, 2357⟩,
    ⟨7, 29, 2341⟩,
    ⟨28, 710647, 712939⟩,
    ⟨6, 18, 2333⟩,
    ⟨9, 76, 2389⟩,
    ⟨12, 322, 2633⟩,
    ⟨10, 123, 2437⟩,
    ⟨7, 29, 2347⟩,
    ⟨9, 76, 2393⟩,
    ⟨5, 11, 2333⟩,
    ⟨10, 123, 2441⟩,
    ⟨6, 18, 2341⟩,
    ⟨4, 7, 2333⟩,
    ⟨31, 3010349, 3012649⟩,
    ⟨2, 3, 2333⟩,
    ⟨1, 1, 2333⟩,
    ⟨10, 123, 2447⟩,
    ⟨5, 11, 2341⟩,
    ⟨4, 7, 2339⟩,
    ⟨12, 322, 2647⟩,
    ⟨2, 3, 2339⟩,
    ⟨1, 1, 2339⟩,
    ⟨2, 3, 2341⟩,
    ⟨1, 1, 2341⟩,
    ⟨8, 47, 2381⟩,
    ⟨11, 199, 2531⟩,
    ⟨4, 7, 2347⟩,
    ⟨5, 11, 2351⟩,
    ⟨2, 3, 2347⟩,
    ⟨1, 1, 2347⟩,
    ⟨4, 7, 2351⟩,
    ⟨7, 29, 2371⟩,
    ⟨2, 3, 2351⟩,
    ⟨1, 1, 2351⟩,
    ⟨14, 843, 3181⟩,
    ⟨12, 322, 2663⟩]

private theorem cert_49 : certifiedRows rows_49 :=
    ⟨⟨number_4, prime_2309⟩,
    ⟨⟨number_12, prime_2617⟩,
    ⟨⟨number_2, prime_2309⟩,
    ⟨⟨number_1, prime_2309⟩,
    ⟨⟨number_2, prime_2311⟩,
    ⟨⟨number_1, prime_2311⟩,
    ⟨⟨number_8, prime_2351⟩,
    ⟨⟨number_17, prime_5867⟩,
    ⟨⟨number_9, prime_2381⟩,
    ⟨⟨number_11, prime_2503⟩,
    ⟨⟨number_9, prime_2383⟩,
    ⟨⟨number_7, prime_2339⟩,
    ⟨⟨number_8, prime_2357⟩,
    ⟨⟨number_7, prime_2341⟩,
    ⟨⟨number_28, prime_712939⟩,
    ⟨⟨number_6, prime_2333⟩,
    ⟨⟨number_9, prime_2389⟩,
    ⟨⟨number_12, prime_2633⟩,
    ⟨⟨number_10, prime_2437⟩,
    ⟨⟨number_7, prime_2347⟩,
    ⟨⟨number_9, prime_2393⟩,
    ⟨⟨number_5, prime_2333⟩,
    ⟨⟨number_10, prime_2441⟩,
    ⟨⟨number_6, prime_2341⟩,
    ⟨⟨number_4, prime_2333⟩,
    ⟨⟨number_31, prime_3012649⟩,
    ⟨⟨number_2, prime_2333⟩,
    ⟨⟨number_1, prime_2333⟩,
    ⟨⟨number_10, prime_2447⟩,
    ⟨⟨number_5, prime_2341⟩,
    ⟨⟨number_4, prime_2339⟩,
    ⟨⟨number_12, prime_2647⟩,
    ⟨⟨number_2, prime_2339⟩,
    ⟨⟨number_1, prime_2339⟩,
    ⟨⟨number_2, prime_2341⟩,
    ⟨⟨number_1, prime_2341⟩,
    ⟨⟨number_8, prime_2381⟩,
    ⟨⟨number_11, prime_2531⟩,
    ⟨⟨number_4, prime_2347⟩,
    ⟨⟨number_5, prime_2351⟩,
    ⟨⟨number_2, prime_2347⟩,
    ⟨⟨number_1, prime_2347⟩,
    ⟨⟨number_4, prime_2351⟩,
    ⟨⟨number_7, prime_2371⟩,
    ⟨⟨number_2, prime_2351⟩,
    ⟨⟨number_1, prime_2351⟩,
    ⟨⟨number_14, prime_3181⟩,
    ⟨⟨number_12, prime_2663⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_49 (n : ℕ) (hlo : 2306 ≤ n) (hhi : n ≤ 2353) :
    0 < a n := by
  apply ofRows rows_49 cert_49 2306 (by decide) n hlo
  change n < 2354
  omega


-- Witnesses for 2354 through 2401, in order.
private def rows_50 : List Witness := [
    ⟨4, 7, 2357⟩,
    ⟨7, 29, 2377⟩,
    ⟨2, 3, 2357⟩,
    ⟨1, 1, 2357⟩,
    ⟨14, 843, 3187⟩,
    ⟨6, 18, 2371⟩,
    ⟨8, 47, 2399⟩,
    ⟨7, 29, 2383⟩,
    ⟨14, 843, 3191⟩,
    ⟨11, 199, 2551⟩,
    ⟨10, 123, 2477⟩,
    ⟨5, 11, 2371⟩,
    ⟨21, 24476, 26821⟩,
    ⟨7, 29, 2389⟩,
    ⟨4, 7, 2371⟩,
    ⟨6, 18, 2381⟩,
    ⟨2, 3, 2371⟩,
    ⟨1, 1, 2371⟩,
    ⟨8, 47, 2411⟩,
    ⟨12, 322, 2683⟩,
    ⟨4, 7, 2377⟩,
    ⟨5, 11, 2381⟩,
    ⟨2, 3, 2377⟩,
    ⟨1, 1, 2377⟩,
    ⟨4, 7, 2381⟩,
    ⟨12, 322, 2689⟩,
    ⟨2, 3, 2381⟩,
    ⟨1, 1, 2381⟩,
    ⟨2, 3, 2383⟩,
    ⟨1, 1, 2383⟩,
    ⟨8, 47, 2423⟩,
    ⟨17, 3571, 5939⟩,
    ⟨4, 7, 2389⟩,
    ⟨5, 11, 2393⟩,
    ⟨2, 3, 2389⟩,
    ⟨1, 1, 2389⟩,
    ⟨4, 7, 2393⟩,
    ⟨11, 199, 2579⟩,
    ⟨2, 3, 2393⟩,
    ⟨1, 1, 2393⟩,
    ⟨21, 24476, 26849⟩,
    ⟨7, 29, 2417⟩,
    ⟨4, 7, 2399⟩,
    ⟨12, 322, 2707⟩,
    ⟨2, 3, 2399⟩,
    ⟨1, 1, 2399⟩,
    ⟨9, 76, 2467⟩,
    ⟨7, 29, 2423⟩]

private theorem cert_50 : certifiedRows rows_50 :=
    ⟨⟨number_4, prime_2357⟩,
    ⟨⟨number_7, prime_2377⟩,
    ⟨⟨number_2, prime_2357⟩,
    ⟨⟨number_1, prime_2357⟩,
    ⟨⟨number_14, prime_3187⟩,
    ⟨⟨number_6, prime_2371⟩,
    ⟨⟨number_8, prime_2399⟩,
    ⟨⟨number_7, prime_2383⟩,
    ⟨⟨number_14, prime_3191⟩,
    ⟨⟨number_11, prime_2551⟩,
    ⟨⟨number_10, prime_2477⟩,
    ⟨⟨number_5, prime_2371⟩,
    ⟨⟨number_21, prime_26821⟩,
    ⟨⟨number_7, prime_2389⟩,
    ⟨⟨number_4, prime_2371⟩,
    ⟨⟨number_6, prime_2381⟩,
    ⟨⟨number_2, prime_2371⟩,
    ⟨⟨number_1, prime_2371⟩,
    ⟨⟨number_8, prime_2411⟩,
    ⟨⟨number_12, prime_2683⟩,
    ⟨⟨number_4, prime_2377⟩,
    ⟨⟨number_5, prime_2381⟩,
    ⟨⟨number_2, prime_2377⟩,
    ⟨⟨number_1, prime_2377⟩,
    ⟨⟨number_4, prime_2381⟩,
    ⟨⟨number_12, prime_2689⟩,
    ⟨⟨number_2, prime_2381⟩,
    ⟨⟨number_1, prime_2381⟩,
    ⟨⟨number_2, prime_2383⟩,
    ⟨⟨number_1, prime_2383⟩,
    ⟨⟨number_8, prime_2423⟩,
    ⟨⟨number_17, prime_5939⟩,
    ⟨⟨number_4, prime_2389⟩,
    ⟨⟨number_5, prime_2393⟩,
    ⟨⟨number_2, prime_2389⟩,
    ⟨⟨number_1, prime_2389⟩,
    ⟨⟨number_4, prime_2393⟩,
    ⟨⟨number_11, prime_2579⟩,
    ⟨⟨number_2, prime_2393⟩,
    ⟨⟨number_1, prime_2393⟩,
    ⟨⟨number_21, prime_26849⟩,
    ⟨⟨number_7, prime_2417⟩,
    ⟨⟨number_4, prime_2399⟩,
    ⟨⟨number_12, prime_2707⟩,
    ⟨⟨number_2, prime_2399⟩,
    ⟨⟨number_1, prime_2399⟩,
    ⟨⟨number_9, prime_2467⟩,
    ⟨⟨number_7, prime_2423⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_50 (n : ℕ) (hlo : 2354 ≤ n) (hhi : n ≤ 2401) :
    0 < a n := by
  apply ofRows rows_50 cert_50 2354 (by decide) n hlo
  change n < 2402
  omega


-- Witnesses for 2402 through 2449, in order.
private def rows_51 : List Witness := [
    ⟨8, 47, 2441⟩,
    ⟨11, 199, 2591⟩,
    ⟨26, 271443, 273821⟩,
    ⟨5, 11, 2411⟩,
    ⟨9, 76, 2473⟩,
    ⟨18, 5778, 8167⟩,
    ⟨4, 7, 2411⟩,
    ⟨12, 322, 2719⟩,
    ⟨2, 3, 2411⟩,
    ⟨1, 1, 2411⟩,
    ⟨15, 1364, 3761⟩,
    ⟨19, 9349, 11743⟩,
    ⟨4, 7, 2417⟩,
    ⟨7, 29, 2437⟩,
    ⟨2, 3, 2417⟩,
    ⟨1, 1, 2417⟩,
    ⟨10, 123, 2531⟩,
    ⟨7, 29, 2441⟩,
    ⟨4, 7, 2423⟩,
    ⟨11, 199, 2609⟩,
    ⟨2, 3, 2423⟩,
    ⟨1, 1, 2423⟩,
    ⟨14, 843, 3253⟩,
    ⟨6, 18, 2437⟩,
    ⟨10, 123, 2539⟩,
    ⟨17, 3571, 5981⟩,
    ⟨8, 47, 2467⟩,
    ⟨6, 18, 2441⟩,
    ⟨10, 123, 2543⟩,
    ⟨5, 11, 2437⟩,
    ⟨20, 15127, 17539⟩,
    ⟨11, 199, 2621⟩,
    ⟨4, 7, 2437⟩,
    ⟨5, 11, 2441⟩,
    ⟨2, 3, 2437⟩,
    ⟨1, 1, 2437⟩,
    ⟨4, 7, 2441⟩,
    ⟨12, 322, 2749⟩,
    ⟨2, 3, 2441⟩,
    ⟨1, 1, 2441⟩,
    ⟨14, 843, 3271⟩,
    ⟨12, 322, 2753⟩,
    ⟨4, 7, 2447⟩,
    ⟨7, 29, 2467⟩,
    ⟨2, 3, 2447⟩,
    ⟨1, 1, 2447⟩,
    ⟨15, 1364, 3797⟩,
    ⟨13, 521, 2957⟩]

private theorem cert_51 : certifiedRows rows_51 :=
    ⟨⟨number_8, prime_2441⟩,
    ⟨⟨number_11, prime_2591⟩,
    ⟨⟨number_26, prime_273821⟩,
    ⟨⟨number_5, prime_2411⟩,
    ⟨⟨number_9, prime_2473⟩,
    ⟨⟨number_18, prime_8167⟩,
    ⟨⟨number_4, prime_2411⟩,
    ⟨⟨number_12, prime_2719⟩,
    ⟨⟨number_2, prime_2411⟩,
    ⟨⟨number_1, prime_2411⟩,
    ⟨⟨number_15, prime_3761⟩,
    ⟨⟨number_19, prime_11743⟩,
    ⟨⟨number_4, prime_2417⟩,
    ⟨⟨number_7, prime_2437⟩,
    ⟨⟨number_2, prime_2417⟩,
    ⟨⟨number_1, prime_2417⟩,
    ⟨⟨number_10, prime_2531⟩,
    ⟨⟨number_7, prime_2441⟩,
    ⟨⟨number_4, prime_2423⟩,
    ⟨⟨number_11, prime_2609⟩,
    ⟨⟨number_2, prime_2423⟩,
    ⟨⟨number_1, prime_2423⟩,
    ⟨⟨number_14, prime_3253⟩,
    ⟨⟨number_6, prime_2437⟩,
    ⟨⟨number_10, prime_2539⟩,
    ⟨⟨number_17, prime_5981⟩,
    ⟨⟨number_8, prime_2467⟩,
    ⟨⟨number_6, prime_2441⟩,
    ⟨⟨number_10, prime_2543⟩,
    ⟨⟨number_5, prime_2437⟩,
    ⟨⟨number_20, prime_17539⟩,
    ⟨⟨number_11, prime_2621⟩,
    ⟨⟨number_4, prime_2437⟩,
    ⟨⟨number_5, prime_2441⟩,
    ⟨⟨number_2, prime_2437⟩,
    ⟨⟨number_1, prime_2437⟩,
    ⟨⟨number_4, prime_2441⟩,
    ⟨⟨number_12, prime_2749⟩,
    ⟨⟨number_2, prime_2441⟩,
    ⟨⟨number_1, prime_2441⟩,
    ⟨⟨number_14, prime_3271⟩,
    ⟨⟨number_12, prime_2753⟩,
    ⟨⟨number_4, prime_2447⟩,
    ⟨⟨number_7, prime_2467⟩,
    ⟨⟨number_2, prime_2447⟩,
    ⟨⟨number_1, prime_2447⟩,
    ⟨⟨number_15, prime_3797⟩,
    ⟨⟨number_13, prime_2957⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_51 (n : ℕ) (hlo : 2402 ≤ n) (hhi : n ≤ 2449) :
    0 < a n := by
  apply ofRows rows_51 cert_51 2402 (by decide) n hlo
  change n < 2450
  omega


-- Witnesses for 2450 through 2497, in order.
private def rows_52 : List Witness := [
    ⟨34, 12752043, 12754459⟩,
    ⟨7, 29, 2473⟩,
    ⟨16, 2207, 4643⟩,
    ⟨5, 11, 2459⟩,
    ⟨9, 76, 2521⟩,
    ⟨6, 18, 2467⟩,
    ⟨4, 7, 2459⟩,
    ⟨12, 322, 2767⟩,
    ⟨2, 3, 2459⟩,
    ⟨1, 1, 2459⟩,
    ⟨16, 2207, 4651⟩,
    ⟨5, 11, 2467⟩,
    ⟨20, 15127, 17569⟩,
    ⟨13, 521, 2971⟩,
    ⟨4, 7, 2467⟩,
    ⟨6, 18, 2477⟩,
    ⟨2, 3, 2467⟩,
    ⟨1, 1, 2467⟩,
    ⟨32, 4870847, 4873283⟩,
    ⟨11, 199, 2657⟩,
    ⟨4, 7, 2473⟩,
    ⟨5, 11, 2477⟩,
    ⟨2, 3, 2473⟩,
    ⟨1, 1, 2473⟩,
    ⟨4, 7, 2477⟩,
    ⟨11, 199, 2663⟩,
    ⟨2, 3, 2477⟩,
    ⟨1, 1, 2477⟩,
    ⟨10, 123, 2591⟩,
    ⟨12, 322, 2789⟩,
    ⟨10, 123, 2593⟩,
    ⟨7, 29, 2503⟩,
    ⟨8, 47, 2521⟩,
    ⟨11, 199, 2671⟩,
    ⟨9, 76, 2551⟩,
    ⟨23, 64079, 66541⟩,
    ⟨45, 2537720636, 2537723077⟩,
    ⟨12, 322, 2797⟩,
    ⟨16, 2207, 4679⟩,
    ⟨11, 199, 2677⟩,
    ⟨9, 76, 2557⟩,
    ⟨6, 18, 2503⟩,
    ⟨8, 47, 2531⟩,
    ⟨12, 322, 2803⟩,
    ⟨14, 843, 3323⟩,
    ⟨11, 199, 2683⟩,
    ⟨10, 123, 2609⟩,
    ⟨5, 11, 2503⟩]

private theorem cert_52 : certifiedRows rows_52 :=
    ⟨⟨number_34, prime_12754459⟩,
    ⟨⟨number_7, prime_2473⟩,
    ⟨⟨number_16, prime_4643⟩,
    ⟨⟨number_5, prime_2459⟩,
    ⟨⟨number_9, prime_2521⟩,
    ⟨⟨number_6, prime_2467⟩,
    ⟨⟨number_4, prime_2459⟩,
    ⟨⟨number_12, prime_2767⟩,
    ⟨⟨number_2, prime_2459⟩,
    ⟨⟨number_1, prime_2459⟩,
    ⟨⟨number_16, prime_4651⟩,
    ⟨⟨number_5, prime_2467⟩,
    ⟨⟨number_20, prime_17569⟩,
    ⟨⟨number_13, prime_2971⟩,
    ⟨⟨number_4, prime_2467⟩,
    ⟨⟨number_6, prime_2477⟩,
    ⟨⟨number_2, prime_2467⟩,
    ⟨⟨number_1, prime_2467⟩,
    ⟨⟨number_32, prime_4873283⟩,
    ⟨⟨number_11, prime_2657⟩,
    ⟨⟨number_4, prime_2473⟩,
    ⟨⟨number_5, prime_2477⟩,
    ⟨⟨number_2, prime_2473⟩,
    ⟨⟨number_1, prime_2473⟩,
    ⟨⟨number_4, prime_2477⟩,
    ⟨⟨number_11, prime_2663⟩,
    ⟨⟨number_2, prime_2477⟩,
    ⟨⟨number_1, prime_2477⟩,
    ⟨⟨number_10, prime_2591⟩,
    ⟨⟨number_12, prime_2789⟩,
    ⟨⟨number_10, prime_2593⟩,
    ⟨⟨number_7, prime_2503⟩,
    ⟨⟨number_8, prime_2521⟩,
    ⟨⟨number_11, prime_2671⟩,
    ⟨⟨number_9, prime_2551⟩,
    ⟨⟨number_23, prime_66541⟩,
    ⟨⟨number_45, prime_2537723077⟩,
    ⟨⟨number_12, prime_2797⟩,
    ⟨⟨number_16, prime_4679⟩,
    ⟨⟨number_11, prime_2677⟩,
    ⟨⟨number_9, prime_2557⟩,
    ⟨⟨number_6, prime_2503⟩,
    ⟨⟨number_8, prime_2531⟩,
    ⟨⟨number_12, prime_2803⟩,
    ⟨⟨number_14, prime_3323⟩,
    ⟨⟨number_11, prime_2683⟩,
    ⟨⟨number_10, prime_2609⟩,
    ⟨⟨number_5, prime_2503⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_52 (n : ℕ) (hlo : 2450 ≤ n) (hhi : n ≤ 2497) :
    0 < a n := by
  apply ofRows rows_52 cert_52 2450 (by decide) n hlo
  change n < 2498
  omega


-- Witnesses for 2498 through 2545, in order.
private def rows_53 : List Witness := [
    ⟨15, 1364, 3847⟩,
    ⟨7, 29, 2521⟩,
    ⟨4, 7, 2503⟩,
    ⟨11, 199, 2689⟩,
    ⟨2, 3, 2503⟩,
    ⟨1, 1, 2503⟩,
    ⟨8, 47, 2543⟩,
    ⟨11, 199, 2693⟩,
    ⟨32, 4870847, 4873321⟩,
    ⟨25, 167761, 170243⟩,
    ⟨10, 123, 2621⟩,
    ⟨6, 18, 2521⟩,
    ⟨8, 47, 2549⟩,
    ⟨11, 199, 2699⟩,
    ⟨8, 47, 2551⟩,
    ⟨17, 3571, 6067⟩,
    ⟨14, 843, 3343⟩,
    ⟨5, 11, 2521⟩,
    ⟨20, 15127, 17623⟩,
    ⟨7, 29, 2539⟩,
    ⟨4, 7, 2521⟩,
    ⟨6, 18, 2531⟩,
    ⟨2, 3, 2521⟩,
    ⟨1, 1, 2521⟩,
    ⟨92, 16860207025497407047, 16860207025497409477⟩,
    ⟨11, 199, 2711⟩,
    ⟨9, 76, 2591⟩,
    ⟨5, 11, 2531⟩,
    ⟨9, 76, 2593⟩,
    ⟨6, 18, 2539⟩,
    ⟨4, 7, 2531⟩,
    ⟨7, 29, 2551⟩,
    ⟨2, 3, 2531⟩,
    ⟨1, 1, 2531⟩,
    ⟨14, 843, 3361⟩,
    ⟨5, 11, 2539⟩,
    ⟨10, 123, 2647⟩,
    ⟨7, 29, 2557⟩,
    ⟨4, 7, 2539⟩,
    ⟨5, 11, 2543⟩,
    ⟨2, 3, 2539⟩,
    ⟨1, 1, 2539⟩,
    ⟨4, 7, 2543⟩,
    ⟨11, 199, 2729⟩,
    ⟨2, 3, 2543⟩,
    ⟨1, 1, 2543⟩,
    ⟨10, 123, 2657⟩,
    ⟨5, 11, 2551⟩]

private theorem cert_53 : certifiedRows rows_53 :=
    ⟨⟨number_15, prime_3847⟩,
    ⟨⟨number_7, prime_2521⟩,
    ⟨⟨number_4, prime_2503⟩,
    ⟨⟨number_11, prime_2689⟩,
    ⟨⟨number_2, prime_2503⟩,
    ⟨⟨number_1, prime_2503⟩,
    ⟨⟨number_8, prime_2543⟩,
    ⟨⟨number_11, prime_2693⟩,
    ⟨⟨number_32, prime_4873321⟩,
    ⟨⟨number_25, prime_170243⟩,
    ⟨⟨number_10, prime_2621⟩,
    ⟨⟨number_6, prime_2521⟩,
    ⟨⟨number_8, prime_2549⟩,
    ⟨⟨number_11, prime_2699⟩,
    ⟨⟨number_8, prime_2551⟩,
    ⟨⟨number_17, prime_6067⟩,
    ⟨⟨number_14, prime_3343⟩,
    ⟨⟨number_5, prime_2521⟩,
    ⟨⟨number_20, prime_17623⟩,
    ⟨⟨number_7, prime_2539⟩,
    ⟨⟨number_4, prime_2521⟩,
    ⟨⟨number_6, prime_2531⟩,
    ⟨⟨number_2, prime_2521⟩,
    ⟨⟨number_1, prime_2521⟩,
    ⟨⟨number_92, prime_16860207025497409477⟩,
    ⟨⟨number_11, prime_2711⟩,
    ⟨⟨number_9, prime_2591⟩,
    ⟨⟨number_5, prime_2531⟩,
    ⟨⟨number_9, prime_2593⟩,
    ⟨⟨number_6, prime_2539⟩,
    ⟨⟨number_4, prime_2531⟩,
    ⟨⟨number_7, prime_2551⟩,
    ⟨⟨number_2, prime_2531⟩,
    ⟨⟨number_1, prime_2531⟩,
    ⟨⟨number_14, prime_3361⟩,
    ⟨⟨number_5, prime_2539⟩,
    ⟨⟨number_10, prime_2647⟩,
    ⟨⟨number_7, prime_2557⟩,
    ⟨⟨number_4, prime_2539⟩,
    ⟨⟨number_5, prime_2543⟩,
    ⟨⟨number_2, prime_2539⟩,
    ⟨⟨number_1, prime_2539⟩,
    ⟨⟨number_4, prime_2543⟩,
    ⟨⟨number_11, prime_2729⟩,
    ⟨⟨number_2, prime_2543⟩,
    ⟨⟨number_1, prime_2543⟩,
    ⟨⟨number_10, prime_2657⟩,
    ⟨⟨number_5, prime_2551⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_53 (n : ℕ) (hlo : 2498 ≤ n) (hhi : n ≤ 2545) :
    0 < a n := by
  apply ofRows rows_53 cert_53 2498 (by decide) n hlo
  change n < 2546
  omega


-- Witnesses for 2546 through 2593, in order.
private def rows_54 : List Witness := [
    ⟨4, 7, 2549⟩,
    ⟨12, 322, 2857⟩,
    ⟨2, 3, 2549⟩,
    ⟨1, 1, 2549⟩,
    ⟨2, 3, 2551⟩,
    ⟨1, 1, 2551⟩,
    ⟨8, 47, 2591⟩,
    ⟨11, 199, 2741⟩,
    ⟨4, 7, 2557⟩,
    ⟨24, 103682, 106213⟩,
    ⟨2, 3, 2557⟩,
    ⟨1, 1, 2557⟩,
    ⟨10, 123, 2671⟩,
    ⟨13, 521, 3067⟩,
    ⟨14, 843, 3389⟩,
    ⟨11, 199, 2749⟩,
    ⟨14, 843, 3391⟩,
    ⟨25, 167761, 170299⟩,
    ⟨10, 123, 2677⟩,
    ⟨11, 199, 2753⟩,
    ⟨9, 76, 2633⟩,
    ⟨6, 18, 2579⟩,
    ⟨15, 1364, 3917⟩,
    ⟨7, 29, 2591⟩,
    ⟨8, 47, 2609⟩,
    ⟨7, 29, 2593⟩,
    ⟨28, 710647, 713191⟩,
    ⟨5, 11, 2579⟩,
    ⟨10, 123, 2687⟩,
    ⟨13, 521, 3083⟩,
    ⟨4, 7, 2579⟩,
    ⟨12, 322, 2887⟩,
    ⟨2, 3, 2579⟩,
    ⟨1, 1, 2579⟩,
    ⟨9, 76, 2647⟩,
    ⟨6, 18, 2593⟩,
    ⟨8, 47, 2621⟩,
    ⟨31, 3010349, 3012901⟩,
    ⟨14, 843, 3413⟩,
    ⟨5, 11, 2591⟩,
    ⟨10, 123, 2699⟩,
    ⟨5, 11, 2593⟩,
    ⟨4, 7, 2591⟩,
    ⟨11, 199, 2777⟩,
    ⟨2, 3, 2591⟩,
    ⟨1, 1, 2591⟩,
    ⟨2, 3, 2593⟩,
    ⟨1, 1, 2593⟩]

private theorem cert_54 : certifiedRows rows_54 :=
    ⟨⟨number_4, prime_2549⟩,
    ⟨⟨number_12, prime_2857⟩,
    ⟨⟨number_2, prime_2549⟩,
    ⟨⟨number_1, prime_2549⟩,
    ⟨⟨number_2, prime_2551⟩,
    ⟨⟨number_1, prime_2551⟩,
    ⟨⟨number_8, prime_2591⟩,
    ⟨⟨number_11, prime_2741⟩,
    ⟨⟨number_4, prime_2557⟩,
    ⟨⟨number_24, prime_106213⟩,
    ⟨⟨number_2, prime_2557⟩,
    ⟨⟨number_1, prime_2557⟩,
    ⟨⟨number_10, prime_2671⟩,
    ⟨⟨number_13, prime_3067⟩,
    ⟨⟨number_14, prime_3389⟩,
    ⟨⟨number_11, prime_2749⟩,
    ⟨⟨number_14, prime_3391⟩,
    ⟨⟨number_25, prime_170299⟩,
    ⟨⟨number_10, prime_2677⟩,
    ⟨⟨number_11, prime_2753⟩,
    ⟨⟨number_9, prime_2633⟩,
    ⟨⟨number_6, prime_2579⟩,
    ⟨⟨number_15, prime_3917⟩,
    ⟨⟨number_7, prime_2591⟩,
    ⟨⟨number_8, prime_2609⟩,
    ⟨⟨number_7, prime_2593⟩,
    ⟨⟨number_28, prime_713191⟩,
    ⟨⟨number_5, prime_2579⟩,
    ⟨⟨number_10, prime_2687⟩,
    ⟨⟨number_13, prime_3083⟩,
    ⟨⟨number_4, prime_2579⟩,
    ⟨⟨number_12, prime_2887⟩,
    ⟨⟨number_2, prime_2579⟩,
    ⟨⟨number_1, prime_2579⟩,
    ⟨⟨number_9, prime_2647⟩,
    ⟨⟨number_6, prime_2593⟩,
    ⟨⟨number_8, prime_2621⟩,
    ⟨⟨number_31, prime_3012901⟩,
    ⟨⟨number_14, prime_3413⟩,
    ⟨⟨number_5, prime_2591⟩,
    ⟨⟨number_10, prime_2699⟩,
    ⟨⟨number_5, prime_2593⟩,
    ⟨⟨number_4, prime_2591⟩,
    ⟨⟨number_11, prime_2777⟩,
    ⟨⟨number_2, prime_2591⟩,
    ⟨⟨number_1, prime_2591⟩,
    ⟨⟨number_2, prime_2593⟩,
    ⟨⟨number_1, prime_2593⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_54 (n : ℕ) (hlo : 2546 ≤ n) (hhi : n ≤ 2593) :
    0 < a n := by
  apply ofRows rows_54 cert_54 2546 (by decide) n hlo
  change n < 2594
  omega


-- Witnesses for 2594 through 2641, in order.
private def rows_55 : List Witness := [
    ⟨8, 47, 2633⟩,
    ⟨7, 29, 2617⟩,
    ⟨9, 76, 2663⟩,
    ⟨6, 18, 2609⟩,
    ⟨10, 123, 2711⟩,
    ⟨7, 29, 2621⟩,
    ⟨10, 123, 2713⟩,
    ⟨11, 199, 2789⟩,
    ⟨16, 2207, 4793⟩,
    ⟨5, 11, 2609⟩,
    ⟨9, 76, 2671⟩,
    ⟨6, 18, 2617⟩,
    ⟨4, 7, 2609⟩,
    ⟨12, 322, 2917⟩,
    ⟨2, 3, 2609⟩,
    ⟨1, 1, 2609⟩,
    ⟨9, 76, 2677⟩,
    ⟨5, 11, 2617⟩,
    ⟨21, 24476, 27067⟩,
    ⟨11, 199, 2801⟩,
    ⟨4, 7, 2617⟩,
    ⟨5, 11, 2621⟩,
    ⟨2, 3, 2617⟩,
    ⟨1, 1, 2617⟩,
    ⟨4, 7, 2621⟩,
    ⟨17, 3571, 6173⟩,
    ⟨2, 3, 2621⟩,
    ⟨1, 1, 2621⟩,
    ⟨9, 76, 2689⟩,
    ⟨19, 9349, 11953⟩,
    ⟨8, 47, 2663⟩,
    ⟨7, 29, 2647⟩,
    ⟨9, 76, 2693⟩,
    ⟨5, 11, 2633⟩,
    ⟨10, 123, 2741⟩,
    ⟨12, 322, 2939⟩,
    ⟨4, 7, 2633⟩,
    ⟨11, 199, 2819⟩,
    ⟨2, 3, 2633⟩,
    ⟨1, 1, 2633⟩,
    ⟨14, 843, 3463⟩,
    ⟨6, 18, 2647⟩,
    ⟨10, 123, 2749⟩,
    ⟨7, 29, 2659⟩,
    ⟨8, 47, 2677⟩,
    ⟨19, 9349, 11969⟩,
    ⟨9, 76, 2707⟩,
    ⟨5, 11, 2647⟩]

private theorem cert_55 : certifiedRows rows_55 :=
    ⟨⟨number_8, prime_2633⟩,
    ⟨⟨number_7, prime_2617⟩,
    ⟨⟨number_9, prime_2663⟩,
    ⟨⟨number_6, prime_2609⟩,
    ⟨⟨number_10, prime_2711⟩,
    ⟨⟨number_7, prime_2621⟩,
    ⟨⟨number_10, prime_2713⟩,
    ⟨⟨number_11, prime_2789⟩,
    ⟨⟨number_16, prime_4793⟩,
    ⟨⟨number_5, prime_2609⟩,
    ⟨⟨number_9, prime_2671⟩,
    ⟨⟨number_6, prime_2617⟩,
    ⟨⟨number_4, prime_2609⟩,
    ⟨⟨number_12, prime_2917⟩,
    ⟨⟨number_2, prime_2609⟩,
    ⟨⟨number_1, prime_2609⟩,
    ⟨⟨number_9, prime_2677⟩,
    ⟨⟨number_5, prime_2617⟩,
    ⟨⟨number_21, prime_27067⟩,
    ⟨⟨number_11, prime_2801⟩,
    ⟨⟨number_4, prime_2617⟩,
    ⟨⟨number_5, prime_2621⟩,
    ⟨⟨number_2, prime_2617⟩,
    ⟨⟨number_1, prime_2617⟩,
    ⟨⟨number_4, prime_2621⟩,
    ⟨⟨number_17, prime_6173⟩,
    ⟨⟨number_2, prime_2621⟩,
    ⟨⟨number_1, prime_2621⟩,
    ⟨⟨number_9, prime_2689⟩,
    ⟨⟨number_19, prime_11953⟩,
    ⟨⟨number_8, prime_2663⟩,
    ⟨⟨number_7, prime_2647⟩,
    ⟨⟨number_9, prime_2693⟩,
    ⟨⟨number_5, prime_2633⟩,
    ⟨⟨number_10, prime_2741⟩,
    ⟨⟨number_12, prime_2939⟩,
    ⟨⟨number_4, prime_2633⟩,
    ⟨⟨number_11, prime_2819⟩,
    ⟨⟨number_2, prime_2633⟩,
    ⟨⟨number_1, prime_2633⟩,
    ⟨⟨number_14, prime_3463⟩,
    ⟨⟨number_6, prime_2647⟩,
    ⟨⟨number_10, prime_2749⟩,
    ⟨⟨number_7, prime_2659⟩,
    ⟨⟨number_8, prime_2677⟩,
    ⟨⟨number_19, prime_11969⟩,
    ⟨⟨number_9, prime_2707⟩,
    ⟨⟨number_5, prime_2647⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_55 (n : ℕ) (hlo : 2594 ≤ n) (hhi : n ≤ 2641) :
    0 < a n := by
  apply ofRows rows_55 cert_55 2594 (by decide) n hlo
  change n < 2642
  omega


-- Witnesses for 2642 through 2689, in order.
private def rows_56 : List Witness := [
    ⟨20, 15127, 17749⟩,
    ⟨12, 322, 2953⟩,
    ⟨4, 7, 2647⟩,
    ⟨6, 18, 2657⟩,
    ⟨2, 3, 2647⟩,
    ⟨1, 1, 2647⟩,
    ⟨8, 47, 2687⟩,
    ⟨7, 29, 2671⟩,
    ⟨8, 47, 2689⟩,
    ⟨5, 11, 2657⟩,
    ⟨9, 76, 2719⟩,
    ⟨5, 11, 2659⟩,
    ⟨4, 7, 2657⟩,
    ⟨7, 29, 2677⟩,
    ⟨2, 3, 2657⟩,
    ⟨1, 1, 2657⟩,
    ⟨2, 3, 2659⟩,
    ⟨1, 1, 2659⟩,
    ⟨4, 7, 2663⟩,
    ⟨7, 29, 2683⟩,
    ⟨2, 3, 2663⟩,
    ⟨1, 1, 2663⟩,
    ⟨9, 76, 2731⟩,
    ⟨5, 11, 2671⟩,
    ⟨39, 141422324, 141424951⟩,
    ⟨7, 29, 2689⟩,
    ⟨4, 7, 2671⟩,
    ⟨11, 199, 2857⟩,
    ⟨2, 3, 2671⟩,
    ⟨1, 1, 2671⟩,
    ⟨8, 47, 2711⟩,
    ⟨11, 199, 2861⟩,
    ⟨4, 7, 2677⟩,
    ⟨6, 18, 2687⟩,
    ⟨2, 3, 2677⟩,
    ⟨1, 1, 2677⟩,
    ⟨10, 123, 2791⟩,
    ⟨13, 521, 3187⟩,
    ⟨4, 7, 2683⟩,
    ⟨5, 11, 2687⟩,
    ⟨2, 3, 2683⟩,
    ⟨1, 1, 2683⟩,
    ⟨4, 7, 2687⟩,
    ⟨7, 29, 2707⟩,
    ⟨2, 3, 2687⟩,
    ⟨1, 1, 2687⟩,
    ⟨2, 3, 2689⟩,
    ⟨1, 1, 2689⟩]

private theorem cert_56 : certifiedRows rows_56 :=
    ⟨⟨number_20, prime_17749⟩,
    ⟨⟨number_12, prime_2953⟩,
    ⟨⟨number_4, prime_2647⟩,
    ⟨⟨number_6, prime_2657⟩,
    ⟨⟨number_2, prime_2647⟩,
    ⟨⟨number_1, prime_2647⟩,
    ⟨⟨number_8, prime_2687⟩,
    ⟨⟨number_7, prime_2671⟩,
    ⟨⟨number_8, prime_2689⟩,
    ⟨⟨number_5, prime_2657⟩,
    ⟨⟨number_9, prime_2719⟩,
    ⟨⟨number_5, prime_2659⟩,
    ⟨⟨number_4, prime_2657⟩,
    ⟨⟨number_7, prime_2677⟩,
    ⟨⟨number_2, prime_2657⟩,
    ⟨⟨number_1, prime_2657⟩,
    ⟨⟨number_2, prime_2659⟩,
    ⟨⟨number_1, prime_2659⟩,
    ⟨⟨number_4, prime_2663⟩,
    ⟨⟨number_7, prime_2683⟩,
    ⟨⟨number_2, prime_2663⟩,
    ⟨⟨number_1, prime_2663⟩,
    ⟨⟨number_9, prime_2731⟩,
    ⟨⟨number_5, prime_2671⟩,
    ⟨⟨number_39, prime_141424951⟩,
    ⟨⟨number_7, prime_2689⟩,
    ⟨⟨number_4, prime_2671⟩,
    ⟨⟨number_11, prime_2857⟩,
    ⟨⟨number_2, prime_2671⟩,
    ⟨⟨number_1, prime_2671⟩,
    ⟨⟨number_8, prime_2711⟩,
    ⟨⟨number_11, prime_2861⟩,
    ⟨⟨number_4, prime_2677⟩,
    ⟨⟨number_6, prime_2687⟩,
    ⟨⟨number_2, prime_2677⟩,
    ⟨⟨number_1, prime_2677⟩,
    ⟨⟨number_10, prime_2791⟩,
    ⟨⟨number_13, prime_3187⟩,
    ⟨⟨number_4, prime_2683⟩,
    ⟨⟨number_5, prime_2687⟩,
    ⟨⟨number_2, prime_2683⟩,
    ⟨⟨number_1, prime_2683⟩,
    ⟨⟨number_4, prime_2687⟩,
    ⟨⟨number_7, prime_2707⟩,
    ⟨⟨number_2, prime_2687⟩,
    ⟨⟨number_1, prime_2687⟩,
    ⟨⟨number_2, prime_2689⟩,
    ⟨⟨number_1, prime_2689⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_56 (n : ℕ) (hlo : 2642 ≤ n) (hhi : n ≤ 2689) :
    0 < a n := by
  apply ofRows rows_56 cert_56 2642 (by decide) n hlo
  change n < 2690
  omega


-- Witnesses for 2690 through 2737, in order.
private def rows_57 : List Witness := [
    ⟨4, 7, 2693⟩,
    ⟨7, 29, 2713⟩,
    ⟨2, 3, 2693⟩,
    ⟨1, 1, 2693⟩,
    ⟨40, 228826127, 228828781⟩,
    ⟨6, 18, 2707⟩,
    ⟨4, 7, 2699⟩,
    ⟨7, 29, 2719⟩,
    ⟨2, 3, 2699⟩,
    ⟨1, 1, 2699⟩,
    ⟨9, 76, 2767⟩,
    ⟨5, 11, 2707⟩,
    ⟨8, 47, 2741⟩,
    ⟨17, 3571, 6257⟩,
    ⟨4, 7, 2707⟩,
    ⟨5, 11, 2711⟩,
    ⟨2, 3, 2707⟩,
    ⟨1, 1, 2707⟩,
    ⟨4, 7, 2711⟩,
    ⟨7, 29, 2731⟩,
    ⟨2, 3, 2711⟩,
    ⟨1, 1, 2711⟩,
    ⟨2, 3, 2713⟩,
    ⟨1, 1, 2713⟩,
    ⟨8, 47, 2753⟩,
    ⟨11, 199, 2903⟩,
    ⟨4, 7, 2719⟩,
    ⟨6, 18, 2729⟩,
    ⟨2, 3, 2719⟩,
    ⟨1, 1, 2719⟩,
    ⟨10, 123, 2833⟩,
    ⟨11, 199, 2909⟩,
    ⟨9, 76, 2789⟩,
    ⟨5, 11, 2729⟩,
    ⟨9, 76, 2791⟩,
    ⟨5, 11, 2731⟩,
    ⟨4, 7, 2729⟩,
    ⟨7, 29, 2749⟩,
    ⟨2, 3, 2729⟩,
    ⟨1, 1, 2729⟩,
    ⟨2, 3, 2731⟩,
    ⟨1, 1, 2731⟩,
    ⟨20, 15127, 17839⟩,
    ⟨17, 3571, 6287⟩,
    ⟨9, 76, 2801⟩,
    ⟨5, 11, 2741⟩,
    ⟨9, 76, 2803⟩,
    ⟨6, 18, 2749⟩]

private theorem cert_57 : certifiedRows rows_57 :=
    ⟨⟨number_4, prime_2693⟩,
    ⟨⟨number_7, prime_2713⟩,
    ⟨⟨number_2, prime_2693⟩,
    ⟨⟨number_1, prime_2693⟩,
    ⟨⟨number_40, prime_228828781⟩,
    ⟨⟨number_6, prime_2707⟩,
    ⟨⟨number_4, prime_2699⟩,
    ⟨⟨number_7, prime_2719⟩,
    ⟨⟨number_2, prime_2699⟩,
    ⟨⟨number_1, prime_2699⟩,
    ⟨⟨number_9, prime_2767⟩,
    ⟨⟨number_5, prime_2707⟩,
    ⟨⟨number_8, prime_2741⟩,
    ⟨⟨number_17, prime_6257⟩,
    ⟨⟨number_4, prime_2707⟩,
    ⟨⟨number_5, prime_2711⟩,
    ⟨⟨number_2, prime_2707⟩,
    ⟨⟨number_1, prime_2707⟩,
    ⟨⟨number_4, prime_2711⟩,
    ⟨⟨number_7, prime_2731⟩,
    ⟨⟨number_2, prime_2711⟩,
    ⟨⟨number_1, prime_2711⟩,
    ⟨⟨number_2, prime_2713⟩,
    ⟨⟨number_1, prime_2713⟩,
    ⟨⟨number_8, prime_2753⟩,
    ⟨⟨number_11, prime_2903⟩,
    ⟨⟨number_4, prime_2719⟩,
    ⟨⟨number_6, prime_2729⟩,
    ⟨⟨number_2, prime_2719⟩,
    ⟨⟨number_1, prime_2719⟩,
    ⟨⟨number_10, prime_2833⟩,
    ⟨⟨number_11, prime_2909⟩,
    ⟨⟨number_9, prime_2789⟩,
    ⟨⟨number_5, prime_2729⟩,
    ⟨⟨number_9, prime_2791⟩,
    ⟨⟨number_5, prime_2731⟩,
    ⟨⟨number_4, prime_2729⟩,
    ⟨⟨number_7, prime_2749⟩,
    ⟨⟨number_2, prime_2729⟩,
    ⟨⟨number_1, prime_2729⟩,
    ⟨⟨number_2, prime_2731⟩,
    ⟨⟨number_1, prime_2731⟩,
    ⟨⟨number_20, prime_17839⟩,
    ⟨⟨number_17, prime_6287⟩,
    ⟨⟨number_9, prime_2801⟩,
    ⟨⟨number_5, prime_2741⟩,
    ⟨⟨number_9, prime_2803⟩,
    ⟨⟨number_6, prime_2749⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_57 (n : ℕ) (hlo : 2690 ≤ n) (hhi : n ≤ 2737) :
    0 < a n := by
  apply ofRows rows_57 cert_57 2690 (by decide) n hlo
  change n < 2738
  omega


-- Witnesses for 2738 through 2785, in order.
private def rows_58 : List Witness := [
    ⟨4, 7, 2741⟩,
    ⟨11, 199, 2927⟩,
    ⟨2, 3, 2741⟩,
    ⟨1, 1, 2741⟩,
    ⟨14, 843, 3571⟩,
    ⟨5, 11, 2749⟩,
    ⟨10, 123, 2857⟩,
    ⟨7, 29, 2767⟩,
    ⟨4, 7, 2749⟩,
    ⟨5, 11, 2753⟩,
    ⟨2, 3, 2749⟩,
    ⟨1, 1, 2749⟩,
    ⟨4, 7, 2753⟩,
    ⟨11, 199, 2939⟩,
    ⟨2, 3, 2753⟩,
    ⟨1, 1, 2753⟩,
    ⟨14, 843, 3583⟩,
    ⟨6, 18, 2767⟩,
    ⟨20, 15127, 17863⟩,
    ⟨12, 322, 3067⟩,
    ⟨8, 47, 2797⟩,
    ⟨24, 103682, 106417⟩,
    ⟨16, 2207, 4951⟩,
    ⟨5, 11, 2767⟩,
    ⟨8, 47, 2801⟩,
    ⟨13, 521, 3271⟩,
    ⟨4, 7, 2767⟩,
    ⟨6, 18, 2777⟩,
    ⟨2, 3, 2767⟩,
    ⟨1, 1, 2767⟩,
    ⟨22, 39603, 42349⟩,
    ⟨7, 29, 2791⟩,
    ⟨9, 76, 2837⟩,
    ⟨5, 11, 2777⟩,
    ⟨46, 4106118243, 4106120969⟩,
    ⟨12, 322, 3083⟩,
    ⟨4, 7, 2777⟩,
    ⟨7, 29, 2797⟩,
    ⟨2, 3, 2777⟩,
    ⟨1, 1, 2777⟩,
    ⟨14, 843, 3607⟩,
    ⟨6, 18, 2791⟩,
    ⟨8, 47, 2819⟩,
    ⟨7, 29, 2803⟩,
    ⟨16, 2207, 4973⟩,
    ⟨5, 11, 2789⟩,
    ⟨9, 76, 2851⟩,
    ⟨5, 11, 2791⟩]

private theorem cert_58 : certifiedRows rows_58 :=
    ⟨⟨number_4, prime_2741⟩,
    ⟨⟨number_11, prime_2927⟩,
    ⟨⟨number_2, prime_2741⟩,
    ⟨⟨number_1, prime_2741⟩,
    ⟨⟨number_14, prime_3571⟩,
    ⟨⟨number_5, prime_2749⟩,
    ⟨⟨number_10, prime_2857⟩,
    ⟨⟨number_7, prime_2767⟩,
    ⟨⟨number_4, prime_2749⟩,
    ⟨⟨number_5, prime_2753⟩,
    ⟨⟨number_2, prime_2749⟩,
    ⟨⟨number_1, prime_2749⟩,
    ⟨⟨number_4, prime_2753⟩,
    ⟨⟨number_11, prime_2939⟩,
    ⟨⟨number_2, prime_2753⟩,
    ⟨⟨number_1, prime_2753⟩,
    ⟨⟨number_14, prime_3583⟩,
    ⟨⟨number_6, prime_2767⟩,
    ⟨⟨number_20, prime_17863⟩,
    ⟨⟨number_12, prime_3067⟩,
    ⟨⟨number_8, prime_2797⟩,
    ⟨⟨number_24, prime_106417⟩,
    ⟨⟨number_16, prime_4951⟩,
    ⟨⟨number_5, prime_2767⟩,
    ⟨⟨number_8, prime_2801⟩,
    ⟨⟨number_13, prime_3271⟩,
    ⟨⟨number_4, prime_2767⟩,
    ⟨⟨number_6, prime_2777⟩,
    ⟨⟨number_2, prime_2767⟩,
    ⟨⟨number_1, prime_2767⟩,
    ⟨⟨number_22, prime_42349⟩,
    ⟨⟨number_7, prime_2791⟩,
    ⟨⟨number_9, prime_2837⟩,
    ⟨⟨number_5, prime_2777⟩,
    ⟨⟨number_46, prime_4106120969⟩,
    ⟨⟨number_12, prime_3083⟩,
    ⟨⟨number_4, prime_2777⟩,
    ⟨⟨number_7, prime_2797⟩,
    ⟨⟨number_2, prime_2777⟩,
    ⟨⟨number_1, prime_2777⟩,
    ⟨⟨number_14, prime_3607⟩,
    ⟨⟨number_6, prime_2791⟩,
    ⟨⟨number_8, prime_2819⟩,
    ⟨⟨number_7, prime_2803⟩,
    ⟨⟨number_16, prime_4973⟩,
    ⟨⟨number_5, prime_2789⟩,
    ⟨⟨number_9, prime_2851⟩,
    ⟨⟨number_5, prime_2791⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_58 (n : ℕ) (hlo : 2738 ≤ n) (hhi : n ≤ 2785) :
    0 < a n := by
  apply ofRows rows_58 cert_58 2738 (by decide) n hlo
  change n < 2786
  omega


-- Witnesses for 2786 through 2833, in order.
private def rows_59 : List Witness := [
    ⟨4, 7, 2789⟩,
    ⟨37, 54018521, 54021271⟩,
    ⟨2, 3, 2789⟩,
    ⟨1, 1, 2789⟩,
    ⟨2, 3, 2791⟩,
    ⟨1, 1, 2791⟩,
    ⟨22, 39603, 42373⟩,
    ⟨13, 521, 3301⟩,
    ⟨4, 7, 2797⟩,
    ⟨5, 11, 2801⟩,
    ⟨2, 3, 2797⟩,
    ⟨1, 1, 2797⟩,
    ⟨4, 7, 2801⟩,
    ⟨12, 322, 3109⟩,
    ⟨2, 3, 2801⟩,
    ⟨1, 1, 2801⟩,
    ⟨2, 3, 2803⟩,
    ⟨1, 1, 2803⟩,
    ⟨8, 47, 2843⟩,
    ⟨13, 521, 3313⟩,
    ⟨26, 271443, 274223⟩,
    ⟨6, 18, 2819⟩,
    ⟨14, 843, 3637⟩,
    ⟨12, 322, 3119⟩,
    ⟨15, 1364, 4159⟩,
    ⟨7, 29, 2833⟩,
    ⟨8, 47, 2851⟩,
    ⟨5, 11, 2819⟩,
    ⟨10, 123, 2927⟩,
    ⟨7, 29, 2837⟩,
    ⟨4, 7, 2819⟩,
    ⟨41, 370248451, 370251227⟩,
    ⟨2, 3, 2819⟩,
    ⟨1, 1, 2819⟩,
    ⟨9, 76, 2887⟩,
    ⟨6, 18, 2833⟩,
    ⟨8, 47, 2861⟩,
    ⟨11, 199, 3011⟩,
    ⟨32, 4870847, 4873639⟩,
    ⟨6, 18, 2837⟩,
    ⟨10, 123, 2939⟩,
    ⟨5, 11, 2833⟩,
    ⟨15, 1364, 4177⟩,
    ⟨7, 29, 2851⟩,
    ⟨4, 7, 2833⟩,
    ⟨5, 11, 2837⟩,
    ⟨2, 3, 2833⟩,
    ⟨1, 1, 2833⟩]

private theorem cert_59 : certifiedRows rows_59 :=
    ⟨⟨number_4, prime_2789⟩,
    ⟨⟨number_37, prime_54021271⟩,
    ⟨⟨number_2, prime_2789⟩,
    ⟨⟨number_1, prime_2789⟩,
    ⟨⟨number_2, prime_2791⟩,
    ⟨⟨number_1, prime_2791⟩,
    ⟨⟨number_22, prime_42373⟩,
    ⟨⟨number_13, prime_3301⟩,
    ⟨⟨number_4, prime_2797⟩,
    ⟨⟨number_5, prime_2801⟩,
    ⟨⟨number_2, prime_2797⟩,
    ⟨⟨number_1, prime_2797⟩,
    ⟨⟨number_4, prime_2801⟩,
    ⟨⟨number_12, prime_3109⟩,
    ⟨⟨number_2, prime_2801⟩,
    ⟨⟨number_1, prime_2801⟩,
    ⟨⟨number_2, prime_2803⟩,
    ⟨⟨number_1, prime_2803⟩,
    ⟨⟨number_8, prime_2843⟩,
    ⟨⟨number_13, prime_3313⟩,
    ⟨⟨number_26, prime_274223⟩,
    ⟨⟨number_6, prime_2819⟩,
    ⟨⟨number_14, prime_3637⟩,
    ⟨⟨number_12, prime_3119⟩,
    ⟨⟨number_15, prime_4159⟩,
    ⟨⟨number_7, prime_2833⟩,
    ⟨⟨number_8, prime_2851⟩,
    ⟨⟨number_5, prime_2819⟩,
    ⟨⟨number_10, prime_2927⟩,
    ⟨⟨number_7, prime_2837⟩,
    ⟨⟨number_4, prime_2819⟩,
    ⟨⟨number_41, prime_370251227⟩,
    ⟨⟨number_2, prime_2819⟩,
    ⟨⟨number_1, prime_2819⟩,
    ⟨⟨number_9, prime_2887⟩,
    ⟨⟨number_6, prime_2833⟩,
    ⟨⟨number_8, prime_2861⟩,
    ⟨⟨number_11, prime_3011⟩,
    ⟨⟨number_32, prime_4873639⟩,
    ⟨⟨number_6, prime_2837⟩,
    ⟨⟨number_10, prime_2939⟩,
    ⟨⟨number_5, prime_2833⟩,
    ⟨⟨number_15, prime_4177⟩,
    ⟨⟨number_7, prime_2851⟩,
    ⟨⟨number_4, prime_2833⟩,
    ⟨⟨number_5, prime_2837⟩,
    ⟨⟨number_2, prime_2833⟩,
    ⟨⟨number_1, prime_2833⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_59 (n : ℕ) (hlo : 2786 ≤ n) (hhi : n ≤ 2833) :
    0 < a n := by
  apply ofRows rows_59 cert_59 2786 (by decide) n hlo
  change n < 2834
  omega


-- Witnesses for 2834 through 2881, in order.
private def rows_60 : List Witness := [
    ⟨4, 7, 2837⟩,
    ⟨7, 29, 2857⟩,
    ⟨2, 3, 2837⟩,
    ⟨1, 1, 2837⟩,
    ⟨51, 45537549124, 45537551911⟩,
    ⟨6, 18, 2851⟩,
    ⟨4, 7, 2843⟩,
    ⟨31, 3010349, 3013159⟩,
    ⟨2, 3, 2843⟩,
    ⟨1, 1, 2843⟩,
    ⟨10, 123, 2957⟩,
    ⟨5, 11, 2851⟩,
    ⟨45, 2537720636, 2537723437⟩,
    ⟨36, 33385282, 33388093⟩,
    ⟨4, 7, 2851⟩,
    ⟨6, 18, 2861⟩,
    ⟨2, 3, 2851⟩,
    ⟨1, 1, 2851⟩,
    ⟨15, 1364, 4201⟩,
    ⟨11, 199, 3041⟩,
    ⟨4, 7, 2857⟩,
    ⟨5, 11, 2861⟩,
    ⟨2, 3, 2857⟩,
    ⟨1, 1, 2857⟩,
    ⟨4, 7, 2861⟩,
    ⟨12, 322, 3169⟩,
    ⟨2, 3, 2861⟩,
    ⟨1, 1, 2861⟩,
    ⟨14, 843, 3691⟩,
    ⟨13, 521, 3371⟩,
    ⟨8, 47, 2903⟩,
    ⟨7, 29, 2887⟩,
    ⟨26, 271443, 274283⟩,
    ⟨6, 18, 2879⟩,
    ⟨14, 843, 3697⟩,
    ⟨18, 5778, 8629⟩,
    ⟨8, 47, 2909⟩,
    ⟨12, 322, 3181⟩,
    ⟨9, 76, 2939⟩,
    ⟨5, 11, 2879⟩,
    ⟨20, 15127, 17981⟩,
    ⟨6, 18, 2887⟩,
    ⟨4, 7, 2879⟩,
    ⟨12, 322, 3187⟩,
    ⟨2, 3, 2879⟩,
    ⟨1, 1, 2879⟩,
    ⟨14, 843, 3709⟩,
    ⟨5, 11, 2887⟩]

private theorem cert_60 : certifiedRows rows_60 :=
    ⟨⟨number_4, prime_2837⟩,
    ⟨⟨number_7, prime_2857⟩,
    ⟨⟨number_2, prime_2837⟩,
    ⟨⟨number_1, prime_2837⟩,
    ⟨⟨number_51, prime_45537551911⟩,
    ⟨⟨number_6, prime_2851⟩,
    ⟨⟨number_4, prime_2843⟩,
    ⟨⟨number_31, prime_3013159⟩,
    ⟨⟨number_2, prime_2843⟩,
    ⟨⟨number_1, prime_2843⟩,
    ⟨⟨number_10, prime_2957⟩,
    ⟨⟨number_5, prime_2851⟩,
    ⟨⟨number_45, prime_2537723437⟩,
    ⟨⟨number_36, prime_33388093⟩,
    ⟨⟨number_4, prime_2851⟩,
    ⟨⟨number_6, prime_2861⟩,
    ⟨⟨number_2, prime_2851⟩,
    ⟨⟨number_1, prime_2851⟩,
    ⟨⟨number_15, prime_4201⟩,
    ⟨⟨number_11, prime_3041⟩,
    ⟨⟨number_4, prime_2857⟩,
    ⟨⟨number_5, prime_2861⟩,
    ⟨⟨number_2, prime_2857⟩,
    ⟨⟨number_1, prime_2857⟩,
    ⟨⟨number_4, prime_2861⟩,
    ⟨⟨number_12, prime_3169⟩,
    ⟨⟨number_2, prime_2861⟩,
    ⟨⟨number_1, prime_2861⟩,
    ⟨⟨number_14, prime_3691⟩,
    ⟨⟨number_13, prime_3371⟩,
    ⟨⟨number_8, prime_2903⟩,
    ⟨⟨number_7, prime_2887⟩,
    ⟨⟨number_26, prime_274283⟩,
    ⟨⟨number_6, prime_2879⟩,
    ⟨⟨number_14, prime_3697⟩,
    ⟨⟨number_18, prime_8629⟩,
    ⟨⟨number_8, prime_2909⟩,
    ⟨⟨number_12, prime_3181⟩,
    ⟨⟨number_9, prime_2939⟩,
    ⟨⟨number_5, prime_2879⟩,
    ⟨⟨number_20, prime_17981⟩,
    ⟨⟨number_6, prime_2887⟩,
    ⟨⟨number_4, prime_2879⟩,
    ⟨⟨number_12, prime_3187⟩,
    ⟨⟨number_2, prime_2879⟩,
    ⟨⟨number_1, prime_2879⟩,
    ⟨⟨number_14, prime_3709⟩,
    ⟨⟨number_5, prime_2887⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_60 (n : ℕ) (hlo : 2834 ≤ n) (hhi : n ≤ 2881) :
    0 < a n := by
  apply ofRows rows_60 cert_60 2834 (by decide) n hlo
  change n < 2882
  omega


-- Witnesses for 2882 through 2929, in order.
private def rows_61 : List Witness := [
    ⟨15, 1364, 4231⟩,
    ⟨13, 521, 3391⟩,
    ⟨4, 7, 2887⟩,
    ⟨6, 18, 2897⟩,
    ⟨2, 3, 2887⟩,
    ⟨1, 1, 2887⟩,
    ⟨8, 47, 2927⟩,
    ⟨35, 20633239, 20636093⟩,
    ⟨9, 76, 2957⟩,
    ⟨5, 11, 2897⟩,
    ⟨15, 1364, 4241⟩,
    ⟨12, 322, 3203⟩,
    ⟨4, 7, 2897⟩,
    ⟨7, 29, 2917⟩,
    ⟨2, 3, 2897⟩,
    ⟨1, 1, 2897⟩,
    ⟨10, 123, 3011⟩,
    ⟨12, 322, 3209⟩,
    ⟨4, 7, 2903⟩,
    ⟨11, 199, 3089⟩,
    ⟨2, 3, 2903⟩,
    ⟨1, 1, 2903⟩,
    ⟨9, 76, 2971⟩,
    ⟨6, 18, 2917⟩,
    ⟨4, 7, 2909⟩,
    ⟨12, 322, 3217⟩,
    ⟨2, 3, 2909⟩,
    ⟨1, 1, 2909⟩,
    ⟨10, 123, 3023⟩,
    ⟨5, 11, 2917⟩,
    ⟨15, 1364, 4261⟩,
    ⟨37, 54018521, 54021397⟩,
    ⟨4, 7, 2917⟩,
    ⟨6, 18, 2927⟩,
    ⟨2, 3, 2917⟩,
    ⟨1, 1, 2917⟩,
    ⟨8, 47, 2957⟩,
    ⟨12, 322, 3229⟩,
    ⟨27, 439204, 442097⟩,
    ⟨5, 11, 2927⟩,
    ⟨15, 1364, 4271⟩,
    ⟨19, 9349, 12253⟩,
    ⟨4, 7, 2927⟩,
    ⟨13, 521, 3433⟩,
    ⟨2, 3, 2927⟩,
    ⟨1, 1, 2927⟩,
    ⟨10, 123, 3041⟩,
    ⟨18, 5778, 8689⟩]

private theorem cert_61 : certifiedRows rows_61 :=
    ⟨⟨number_15, prime_4231⟩,
    ⟨⟨number_13, prime_3391⟩,
    ⟨⟨number_4, prime_2887⟩,
    ⟨⟨number_6, prime_2897⟩,
    ⟨⟨number_2, prime_2887⟩,
    ⟨⟨number_1, prime_2887⟩,
    ⟨⟨number_8, prime_2927⟩,
    ⟨⟨number_35, prime_20636093⟩,
    ⟨⟨number_9, prime_2957⟩,
    ⟨⟨number_5, prime_2897⟩,
    ⟨⟨number_15, prime_4241⟩,
    ⟨⟨number_12, prime_3203⟩,
    ⟨⟨number_4, prime_2897⟩,
    ⟨⟨number_7, prime_2917⟩,
    ⟨⟨number_2, prime_2897⟩,
    ⟨⟨number_1, prime_2897⟩,
    ⟨⟨number_10, prime_3011⟩,
    ⟨⟨number_12, prime_3209⟩,
    ⟨⟨number_4, prime_2903⟩,
    ⟨⟨number_11, prime_3089⟩,
    ⟨⟨number_2, prime_2903⟩,
    ⟨⟨number_1, prime_2903⟩,
    ⟨⟨number_9, prime_2971⟩,
    ⟨⟨number_6, prime_2917⟩,
    ⟨⟨number_4, prime_2909⟩,
    ⟨⟨number_12, prime_3217⟩,
    ⟨⟨number_2, prime_2909⟩,
    ⟨⟨number_1, prime_2909⟩,
    ⟨⟨number_10, prime_3023⟩,
    ⟨⟨number_5, prime_2917⟩,
    ⟨⟨number_15, prime_4261⟩,
    ⟨⟨number_37, prime_54021397⟩,
    ⟨⟨number_4, prime_2917⟩,
    ⟨⟨number_6, prime_2927⟩,
    ⟨⟨number_2, prime_2917⟩,
    ⟨⟨number_1, prime_2917⟩,
    ⟨⟨number_8, prime_2957⟩,
    ⟨⟨number_12, prime_3229⟩,
    ⟨⟨number_27, prime_442097⟩,
    ⟨⟨number_5, prime_2927⟩,
    ⟨⟨number_15, prime_4271⟩,
    ⟨⟨number_19, prime_12253⟩,
    ⟨⟨number_4, prime_2927⟩,
    ⟨⟨number_13, prime_3433⟩,
    ⟨⟨number_2, prime_2927⟩,
    ⟨⟨number_1, prime_2927⟩,
    ⟨⟨number_10, prime_3041⟩,
    ⟨⟨number_18, prime_8689⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_61 (n : ℕ) (hlo : 2882 ≤ n) (hhi : n ≤ 2929) :
    0 < a n := by
  apply ofRows rows_61 cert_61 2882 (by decide) n hlo
  change n < 2930
  omega


-- Witnesses for 2930 through 2977, in order.
private def rows_62 : List Witness := [
    ⟨8, 47, 2969⟩,
    ⟨7, 29, 2953⟩,
    ⟨8, 47, 2971⟩,
    ⟨5, 11, 2939⟩,
    ⟨9, 76, 3001⟩,
    ⟨7, 29, 2957⟩,
    ⟨4, 7, 2939⟩,
    ⟨17, 3571, 6491⟩,
    ⟨2, 3, 2939⟩,
    ⟨1, 1, 2939⟩,
    ⟨14, 843, 3769⟩,
    ⟨6, 18, 2953⟩,
    ⟨20, 15127, 18049⟩,
    ⟨12, 322, 3253⟩,
    ⟨9, 76, 3011⟩,
    ⟨6, 18, 2957⟩,
    ⟨40, 228826127, 228829033⟩,
    ⟨5, 11, 2953⟩,
    ⟨10, 123, 3061⟩,
    ⟨7, 29, 2971⟩,
    ⟨4, 7, 2953⟩,
    ⟨5, 11, 2957⟩,
    ⟨2, 3, 2953⟩,
    ⟨1, 1, 2953⟩,
    ⟨4, 7, 2957⟩,
    ⟨13, 521, 3463⟩,
    ⟨2, 3, 2957⟩,
    ⟨1, 1, 2957⟩,
    ⟨39, 141422324, 141425243⟩,
    ⟨6, 18, 2971⟩,
    ⟨4, 7, 2963⟩,
    ⟨12, 322, 3271⟩,
    ⟨2, 3, 2963⟩,
    ⟨1, 1, 2963⟩,
    ⟨14, 843, 3793⟩,
    ⟨5, 11, 2971⟩,
    ⟨4, 7, 2969⟩,
    ⟨17, 3571, 6521⟩,
    ⟨2, 3, 2969⟩,
    ⟨1, 1, 2969⟩,
    ⟨2, 3, 2971⟩,
    ⟨1, 1, 2971⟩,
    ⟨8, 47, 3011⟩,
    ⟨85, 580696784543856761, 580696784543859649⟩,
    ⟨9, 76, 3041⟩,
    ⟨11, 199, 3163⟩,
    ⟨10, 123, 3089⟩,
    ⟨7, 29, 2999⟩]

private theorem cert_62 : certifiedRows rows_62 :=
    ⟨⟨number_8, prime_2969⟩,
    ⟨⟨number_7, prime_2953⟩,
    ⟨⟨number_8, prime_2971⟩,
    ⟨⟨number_5, prime_2939⟩,
    ⟨⟨number_9, prime_3001⟩,
    ⟨⟨number_7, prime_2957⟩,
    ⟨⟨number_4, prime_2939⟩,
    ⟨⟨number_17, prime_6491⟩,
    ⟨⟨number_2, prime_2939⟩,
    ⟨⟨number_1, prime_2939⟩,
    ⟨⟨number_14, prime_3769⟩,
    ⟨⟨number_6, prime_2953⟩,
    ⟨⟨number_20, prime_18049⟩,
    ⟨⟨number_12, prime_3253⟩,
    ⟨⟨number_9, prime_3011⟩,
    ⟨⟨number_6, prime_2957⟩,
    ⟨⟨number_40, prime_228829033⟩,
    ⟨⟨number_5, prime_2953⟩,
    ⟨⟨number_10, prime_3061⟩,
    ⟨⟨number_7, prime_2971⟩,
    ⟨⟨number_4, prime_2953⟩,
    ⟨⟨number_5, prime_2957⟩,
    ⟨⟨number_2, prime_2953⟩,
    ⟨⟨number_1, prime_2953⟩,
    ⟨⟨number_4, prime_2957⟩,
    ⟨⟨number_13, prime_3463⟩,
    ⟨⟨number_2, prime_2957⟩,
    ⟨⟨number_1, prime_2957⟩,
    ⟨⟨number_39, prime_141425243⟩,
    ⟨⟨number_6, prime_2971⟩,
    ⟨⟨number_4, prime_2963⟩,
    ⟨⟨number_12, prime_3271⟩,
    ⟨⟨number_2, prime_2963⟩,
    ⟨⟨number_1, prime_2963⟩,
    ⟨⟨number_14, prime_3793⟩,
    ⟨⟨number_5, prime_2971⟩,
    ⟨⟨number_4, prime_2969⟩,
    ⟨⟨number_17, prime_6521⟩,
    ⟨⟨number_2, prime_2969⟩,
    ⟨⟨number_1, prime_2969⟩,
    ⟨⟨number_2, prime_2971⟩,
    ⟨⟨number_1, prime_2971⟩,
    ⟨⟨number_8, prime_3011⟩,
    ⟨⟨number_85, prime_580696784543859649⟩,
    ⟨⟨number_9, prime_3041⟩,
    ⟨⟨number_11, prime_3163⟩,
    ⟨⟨number_10, prime_3089⟩,
    ⟨⟨number_7, prime_2999⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_62 (n : ℕ) (hlo : 2930 ≤ n) (hhi : n ≤ 2977) :
    0 < a n := by
  apply ofRows rows_62 cert_62 2930 (by decide) n hlo
  change n < 2978
  omega


-- Witnesses for 2978 through 3000, in order.
private def rows_63 : List Witness := [
    ⟨15, 1364, 4327⟩,
    ⟨7, 29, 3001⟩,
    ⟨8, 47, 3019⟩,
    ⟨11, 199, 3169⟩,
    ⟨9, 76, 3049⟩,
    ⟨13, 521, 3491⟩,
    ⟨8, 47, 3023⟩,
    ⟨36, 33385282, 33388231⟩,
    ⟨26, 271443, 274403⟩,
    ⟨6, 18, 2999⟩,
    ⟨15, 1364, 4337⟩,
    ⟨6, 18, 3001⟩,
    ⟨15, 1364, 4339⟩,
    ⟨12, 322, 3301⟩,
    ⟨14, 843, 3821⟩,
    ⟨5, 11, 2999⟩,
    ⟨9, 76, 3061⟩,
    ⟨5, 11, 3001⟩,
    ⟨4, 7, 2999⟩,
    ⟨7, 29, 3019⟩,
    ⟨2, 3, 2999⟩,
    ⟨1, 1, 2999⟩,
    ⟨2, 3, 3001⟩]

private theorem cert_63 : certifiedRows rows_63 :=
    ⟨⟨number_15, prime_4327⟩,
    ⟨⟨number_7, prime_3001⟩,
    ⟨⟨number_8, prime_3019⟩,
    ⟨⟨number_11, prime_3169⟩,
    ⟨⟨number_9, prime_3049⟩,
    ⟨⟨number_13, prime_3491⟩,
    ⟨⟨number_8, prime_3023⟩,
    ⟨⟨number_36, prime_33388231⟩,
    ⟨⟨number_26, prime_274403⟩,
    ⟨⟨number_6, prime_2999⟩,
    ⟨⟨number_15, prime_4337⟩,
    ⟨⟨number_6, prime_3001⟩,
    ⟨⟨number_15, prime_4339⟩,
    ⟨⟨number_12, prime_3301⟩,
    ⟨⟨number_14, prime_3821⟩,
    ⟨⟨number_5, prime_2999⟩,
    ⟨⟨number_9, prime_3061⟩,
    ⟨⟨number_5, prime_3001⟩,
    ⟨⟨number_4, prime_2999⟩,
    ⟨⟨number_7, prime_3019⟩,
    ⟨⟨number_2, prime_2999⟩,
    ⟨⟨number_1, prime_2999⟩,
    ⟨⟨number_2, prime_3001⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem block_63 (n : ℕ) (hlo : 2978 ≤ n) (hhi : n ≤ 3000) :
    0 < a n := by
  apply ofRows rows_63 cert_63 2978 (by decide) n hlo
  change n < 3001
  omega


theorem positiveThrough3000 (n : ℕ) (hlo : 1 < n) (hhi : n ≤ 3000) : 0 < a n := by
  by_cases h_1490 : n < 1490
  · by_cases h_722 : n < 722
    · by_cases h_338 : n < 338
      · by_cases h_146 : n < 146
        · by_cases h_50 : n < 50
          · exact block_01 n (by omega) (by omega)
          · by_cases h_98 : n < 98
            · exact block_02 n (by omega) (by omega)
            · exact block_03 n (by omega) (by omega)
        · by_cases h_242 : n < 242
          · by_cases h_194 : n < 194
            · exact block_04 n (by omega) (by omega)
            · exact block_05 n (by omega) (by omega)
          · by_cases h_290 : n < 290
            · exact block_06 n (by omega) (by omega)
            · exact block_07 n (by omega) (by omega)
      · by_cases h_530 : n < 530
        · by_cases h_434 : n < 434
          · by_cases h_386 : n < 386
            · exact block_08 n (by omega) (by omega)
            · exact block_09 n (by omega) (by omega)
          · by_cases h_482 : n < 482
            · exact block_10 n (by omega) (by omega)
            · exact block_11 n (by omega) (by omega)
        · by_cases h_626 : n < 626
          · by_cases h_578 : n < 578
            · exact block_12 n (by omega) (by omega)
            · exact block_13 n (by omega) (by omega)
          · by_cases h_674 : n < 674
            · exact block_14 n (by omega) (by omega)
            · exact block_15 n (by omega) (by omega)
    · by_cases h_1106 : n < 1106
      · by_cases h_914 : n < 914
        · by_cases h_818 : n < 818
          · by_cases h_770 : n < 770
            · exact block_16 n (by omega) (by omega)
            · exact block_17 n (by omega) (by omega)
          · by_cases h_866 : n < 866
            · exact block_18 n (by omega) (by omega)
            · exact block_19 n (by omega) (by omega)
        · by_cases h_1010 : n < 1010
          · by_cases h_962 : n < 962
            · exact block_20 n (by omega) (by omega)
            · exact block_21 n (by omega) (by omega)
          · by_cases h_1058 : n < 1058
            · exact block_22 n (by omega) (by omega)
            · exact block_23 n (by omega) (by omega)
      · by_cases h_1298 : n < 1298
        · by_cases h_1202 : n < 1202
          · by_cases h_1154 : n < 1154
            · exact block_24 n (by omega) (by omega)
            · exact block_25 n (by omega) (by omega)
          · by_cases h_1250 : n < 1250
            · exact block_26 n (by omega) (by omega)
            · exact block_27 n (by omega) (by omega)
        · by_cases h_1394 : n < 1394
          · by_cases h_1346 : n < 1346
            · exact block_28 n (by omega) (by omega)
            · exact block_29 n (by omega) (by omega)
          · by_cases h_1442 : n < 1442
            · exact block_30 n (by omega) (by omega)
            · exact block_31 n (by omega) (by omega)
  · by_cases h_2258 : n < 2258
    · by_cases h_1874 : n < 1874
      · by_cases h_1682 : n < 1682
        · by_cases h_1586 : n < 1586
          · by_cases h_1538 : n < 1538
            · exact block_32 n (by omega) (by omega)
            · exact block_33 n (by omega) (by omega)
          · by_cases h_1634 : n < 1634
            · exact block_34 n (by omega) (by omega)
            · exact block_35 n (by omega) (by omega)
        · by_cases h_1778 : n < 1778
          · by_cases h_1730 : n < 1730
            · exact block_36 n (by omega) (by omega)
            · exact block_37 n (by omega) (by omega)
          · by_cases h_1826 : n < 1826
            · exact block_38 n (by omega) (by omega)
            · exact block_39 n (by omega) (by omega)
      · by_cases h_2066 : n < 2066
        · by_cases h_1970 : n < 1970
          · by_cases h_1922 : n < 1922
            · exact block_40 n (by omega) (by omega)
            · exact block_41 n (by omega) (by omega)
          · by_cases h_2018 : n < 2018
            · exact block_42 n (by omega) (by omega)
            · exact block_43 n (by omega) (by omega)
        · by_cases h_2162 : n < 2162
          · by_cases h_2114 : n < 2114
            · exact block_44 n (by omega) (by omega)
            · exact block_45 n (by omega) (by omega)
          · by_cases h_2210 : n < 2210
            · exact block_46 n (by omega) (by omega)
            · exact block_47 n (by omega) (by omega)
    · by_cases h_2642 : n < 2642
      · by_cases h_2450 : n < 2450
        · by_cases h_2354 : n < 2354
          · by_cases h_2306 : n < 2306
            · exact block_48 n (by omega) (by omega)
            · exact block_49 n (by omega) (by omega)
          · by_cases h_2402 : n < 2402
            · exact block_50 n (by omega) (by omega)
            · exact block_51 n (by omega) (by omega)
        · by_cases h_2546 : n < 2546
          · by_cases h_2498 : n < 2498
            · exact block_52 n (by omega) (by omega)
            · exact block_53 n (by omega) (by omega)
          · by_cases h_2594 : n < 2594
            · exact block_54 n (by omega) (by omega)
            · exact block_55 n (by omega) (by omega)
      · by_cases h_2834 : n < 2834
        · by_cases h_2738 : n < 2738
          · by_cases h_2690 : n < 2690
            · exact block_56 n (by omega) (by omega)
            · exact block_57 n (by omega) (by omega)
          · by_cases h_2786 : n < 2786
            · exact block_58 n (by omega) (by omega)
            · exact block_59 n (by omega) (by omega)
        · by_cases h_2930 : n < 2930
          · by_cases h_2882 : n < 2882
            · exact block_60 n (by omega) (by omega)
            · exact block_61 n (by omega) (by omega)
          · by_cases h_2978 : n < 2978
            · exact block_62 n (by omega) (by omega)
            · exact block_63 n (by omega) (by omega)

end OMA.OeisA241844Finite

theorem OMA.solution : OMA.R_oeis_a241844_R1.H1 := by
  exact OMA.OeisA241844Finite.positiveThrough3000
