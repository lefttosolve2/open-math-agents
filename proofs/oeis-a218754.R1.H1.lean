import OMAReductions.R_oeis_a218754_R1

-- Step oeis-a218754.R1.H1: hypothesis H1 of reduction oeis-a218754.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 1188 ≤ n → n ≤ 3000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime



-- Finite range of Zhi-Wei Sun's prime-representation conjecture.
-- @eltociear supplied the statement and its parity convention. @goldjoshua81-dev supplied the reduction and earlier computation.
namespace OMA.S_oeis_a218754


private theorem prime_from_factorial {x B : ℕ} (hx : 2 ≤ x) (hb : x.sqrt ≤ B)
    (hg : Nat.gcd (Nat.factorial B) x = 1) : Nat.Prime x := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hx, ?_⟩
  intro d hd hdx hdiv
  have ha : d ∣ Nat.factorial B := Nat.dvd_factorial (by omega) (hdx.trans hb)
  have h := Nat.dvd_gcd ha hdiv
  rw [hg, Nat.dvd_one] at h
  omega

private def checkPrime (B F x : ℕ) : Bool :=
  decide (2 ≤ x) && decide (x.sqrt ≤ B) && decide (Nat.gcd F x = 1)

private theorem checkedPrime (B F x : ℕ) (hF : F = B.factorial) (h : checkPrime B F x = true) : Nat.Prime x := by
  have hc : (2 ≤ x ∧ x.sqrt ≤ B) ∧ Nat.gcd F x = 1 := by simpa [checkPrime] using h
  exact prime_from_factorial hc.1.1 hc.1.2 (hF ▸ hc.2)



private def smallCheck (x : ℕ) : Bool := checkPrime x.sqrt x.sqrt.factorial x

private def rowTest (B F n p q : ℕ) : Bool :=
  smallCheck p && smallCheck q && decide (n = p + c n * q) &&
    decide (2*q ≤ n) && checkPrime B F (p^2 + 3*p*q + q^2)

private def target (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2*q ≤ n ∧ (p^2 + 3*p*q + q^2).Prime

private theorem row_ok (B F n p q : ℕ) (hF : F = B.factorial) (h : rowTest B F n p q = true) : target n := by
  have ht : (((smallCheck p = true ∧ smallCheck q = true) ∧ n = p + c n*q) ∧ 2*q ≤ n) ∧
      checkPrime B F (p^2 + 3*p*q + q^2) = true := by simpa [rowTest] using h
  exact ⟨p,q,checkedPrime _ _ _ rfl ht.1.1.1.1,checkedPrime _ _ _ rfl ht.1.1.1.2,
    ht.1.1.2,ht.1.2,checkedPrime _ _ _ hF ht.2⟩

private def blockTest (B F n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,q) :: xs => rowTest B F n p q && blockTest B F (n+1) xs

private theorem block_ok (B F : ℕ) (hF : F = B.factorial) (xs : List (ℕ × ℕ)) (n : ℕ)
    (h : blockTest B F n xs = true) (j : ℕ) (hj : j < xs.length) : target (n+j) := by
  induction xs generalizing n j with
  | nil => simp at hj
  | cons a xs ih =>
    obtain ⟨p,q⟩ := a
    have ht : rowTest B F n p q = true ∧ blockTest B F (n+1) xs = true := by
      simpa only [blockTest,Bool.and_eq_true] using h
    cases j with
    | zero => simpa using row_ok B F n p q hF ht.1
    | succ j =>
      have h' := ih (n+1) ht.2 j (by simpa using hj)
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h'


set_option maxRecDepth 32768 in
private theorem span_1188 (n : ℕ) (hl : 1188 ≤ n) (hh : n ≤ 1219) : target n := by
  let xs : List (ℕ × ℕ) := [(1181,7),(887,151),(1129,61),(1153,19),(1163,29),(919,137),(1153,41),(1181,7),(1129,67),(1163,17),(1061,137),(661,269),(1187,13),(839,181),(853,349),(1009,97),(1193,11),(1201,2),(1187,19),(1061,73),(1171,37),(1031,89),(1187,23),(709,251),(1123,89),(1187,13),(1201,13),(1193,11),(947,269),(1051,83),(1213,5),(821,199)]
  have h : blockTest 3156 (Nat.factorial 3156) 1188 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1188 < xs.length := by change n-1188 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1188 h (n-1188) hj
  rwa [show 1188+(n-1188) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1220 (n : ℕ) (hl : 1220 ≤ n) (hh : n ≤ 1251) : target n := by
  let xs : List (ℕ × ℕ) := [(1153,67),(1163,29),(1217,5),(1213,5),(1171,53),(1187,19),(1117,109),(1217,5),(1223,5),(1171,29),(1193,37),(353,439),(1213,19),(1229,2),(1231,3),(1201,17),(1217,19),(1231,3),(907,331),(1217,11),(1217,23),(1063,89),(1229,13),(1049,97),(1231,13),(1171,37),(1217,29),(1153,47),(1201,47),(1091,79),(1237,13),(1213,19)]
  have h : blockTest 3156 (Nat.factorial 3156) 1220 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1220 < xs.length := by change n-1220 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1220 h (n-1220) hj
  rwa [show 1220+(n-1220) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1252 (n : ℕ) (hl : 1252 ≤ n) (hh : n ≤ 1283) : target n := by
  let xs : List (ℕ × ℕ) := [(1229,23),(1249,2),(1223,31),(1229,13),(1117,139),(1231,13),(1151,107),(757,251),(1231,29),(719,271),(1039,223),(1259,2),(1193,71),(1123,71),(1249,17),(1193,37),(1237,31),(1231,19),(1259,11),(1129,71),(1229,43),(887,193),(1063,211),(1229,23),(1097,179),(1171,53),(1231,47),(977,151),(1277,3),(1259,11),(1279,3),(1277,3)]
  have h : blockTest 3156 (Nat.factorial 3156) 1252 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1252 < xs.length := by change n-1252 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1252 h (n-1252) hj
  rwa [show 1252+(n-1252) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1284 (n : ℕ) (hl : 1284 ≤ n) (hh : n ≤ 1315) : target n := by
  let xs : List (ℕ × ℕ) := [(1279,5),(1279,3),(1009,277),(1283,2),(1217,71),(1279,5),(1283,7),(1229,31),(1289,3),(1289,2),(1289,5),(1289,3),(1291,5),(1283,7),(1291,7),(1289,5),(1297,3),(1291,5),(1289,13),(1297,3),(1231,73),(1291,7),(1301,5),(1213,47),(1303,5),(1091,109),(1303,7),(1301,5),(1163,149),(1303,5),(1213,101),(1289,13)]
  have h : blockTest 3156 (Nat.factorial 3156) 1284 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1284 < xs.length := by change n-1284 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1284 h (n-1284) hj
  rwa [show 1284+(n-1284) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1316 (n : ℕ) (hl : 1316 ≤ n) (hh : n ≤ 1347) : target n := by
  let xs : List (ℕ × ℕ) := [(1297,19),(1303,7),(1277,41),(1117,101),(1249,71),(1163,79),(1213,109),(1297,13),(1321,3),(1291,17),(1321,5),(1321,3),(1171,157),(971,179),(1319,11),(1321,5),(1319,13),(1319,7),(1171,163),(1297,19),(1187,149),(1063,137),(1327,11),(1217,61),(1327,13),(1319,11),(1229,113),(1129,107),(1301,43),(1319,13),(1327,19),(1033,157)]
  have h : blockTest 3156 (Nat.factorial 3156) 1316 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1316 < xs.length := by change n-1316 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1316 h (n-1316) hj
  rwa [show 1316+(n-1316) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1348 (n : ℕ) (hl : 1348 ≤ n) (hh : n ≤ 1379) : target n := by
  let xs : List (ℕ × ℕ) := [(1151,197),(1327,11),(1277,73),(1193,79),(1039,313),(1327,13),(1301,53),(1297,29),(1319,37),(1151,103),(1297,61),(1321,19),(1301,59),(883,239),(1303,59),(1229,67),(1093,271),(1327,19),(1307,59),(1201,83),(1361,7),(1091,139),(1129,241),(1289,41),(1367,5),(787,293),(1223,151),(1361,7),(1249,127),(1373,2),(1307,71),(1297,41)]
  have h : blockTest 3156 (Nat.factorial 3156) 1348 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1348 < xs.length := by change n-1348 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1348 h (n-1348) hj
  rwa [show 1348+(n-1348) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1380 (n : ℕ) (hl : 1380 ≤ n) (hh : n ≤ 1411) : target n := by
  let xs : List (ℕ × ℕ) := [(1361,19),(719,331),(1279,103),(1297,43),(1193,191),(1381,2),(1381,5),(1301,43),(1327,61),(967,211),(1289,101),(1381,5),(1373,19),(1319,37),(1291,103),(1237,79),(1289,107),(1291,53),(1367,31),(1361,19),(1291,109),(919,241),(1399,3),(937,233),(1373,31),(1399,3),(1399,7),(1301,53),(1361,47),(631,389),(1367,43),(1373,19)]
  have h : blockTest 3156 (Nat.factorial 3156) 1380 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1380 < xs.length := by change n-1380 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1380 h (n-1380) hj
  rwa [show 1380+(n-1380) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1412 (n : ℕ) (hl : 1412 ≤ n) (hh : n ≤ 1443) : target n := by
  let xs : List (ℕ × ℕ) := [(739,673),(1399,7),(1409,5),(1321,47),(1409,7),(1031,193),(1321,97),(1409,5),(1319,101),(1303,59),(1259,163),(1409,7),(1213,211),(1307,59),(1319,107),(1033,197),(1423,5),(1367,31),(1423,7),(1229,101),(773,659),(1423,5),(1381,53),(1373,31),(1297,139),(1433,2),(1367,71),(601,419),(1399,41),(1319,61),(1439,3),(1249,97)]
  have h : blockTest 3156 (Nat.factorial 3156) 1412 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1412 < xs.length := by change n-1412 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1412 h (n-1412) hj
  rwa [show 1412+(n-1412) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1444 (n : ℕ) (hl : 1444 ≤ n) (hh : n ≤ 1475) : target n := by
  let xs : List (ℕ × ℕ) := [(1433,11),(1439,3),(1427,19),(1193,127),(1291,157),(1327,61),(1319,131),(1249,101),(1447,5),(1367,43),(1381,73),(1433,11),(1439,17),(1447,5),(1453,5),(1181,139),(1447,13),(1399,31),(1229,233),(1453,5),(1301,163),(1451,7),(1429,37),(1193,137),(1427,41),(1447,11),(1459,11),(1013,229),(1453,19),(1447,13),(1433,41),(1213,131)]
  have h : blockTest 3156 (Nat.factorial 3156) 1444 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1444 < xs.length := by change n-1444 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1444 h (n-1444) hj
  rwa [show 1444+(n-1444) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1476 (n : ℕ) (hl : 1476 ≤ n) (hh : n ≤ 1507) : target n := by
  let xs : List (ℕ × ℕ) := [(1447,29),(1223,127),(1321,157),(1117,181),(1439,41),(1459,11),(1289,193),(1289,97),(1471,13),(1427,29),(1019,467),(1381,53),(1451,37),(491,499),(1447,43),(1453,19),(1489,3),(1399,47),(1483,11),(1489,3),(1489,7),(1493,2),(1481,17),(1381,59),(1493,7),(1019,241),(1499,3),(1499,2),(1481,23),(1499,3),(1439,67),(1493,7)]
  have h : blockTest 3156 (Nat.factorial 3156) 1476 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1476 < xs.length := by change n-1476 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1476 h (n-1476) hj
  rwa [show 1476+(n-1476) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1508 (n : ℕ) (hl : 1508 ≤ n) (hh : n ≤ 1539) : target n := by
  let xs : List (ℕ × ℕ) := [(1447,61),(1427,41),(1493,17),(1429,41),(1489,23),(1487,13),(1511,3),(1481,17),(1487,29),(1511,3),(1451,67),(1481,19),(1483,37),(1483,19),(1439,83),(1429,47),(1493,31),(1451,37),(919,607),(1493,17),(1523,5),(1447,41),(1483,47),(1229,151),(1459,73),(1523,5),(1531,3),(1489,23),(1489,47),(1531,3),(1531,7),(1381,79)]
  have h : blockTest 3156 (Nat.factorial 3156) 1508 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1508 < xs.length := by change n-1508 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1508 h (n-1508) hj
  rwa [show 1508+(n-1508) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1540 (n : ℕ) (hl : 1540 ≤ n) (hh : n ≤ 1571) : target n := by
  let xs : List (ℕ × ℕ) := [(1523,17),(1399,71),(1439,103),(1229,157),(1321,223),(1531,7),(1307,239),(1543,2),(1381,167),(887,331),(1531,19),(1249,151),(1289,263),(619,467),(1549,5),(1493,31),(1399,157),(1523,17),(1511,47),(1549,5),(1553,7),(1163,199),(1543,19),(1559,2),(1451,113),(1423,71),(1559,7),(1553,7),(1471,97),(1531,19),(1559,11),(1453,59)]
  have h : blockTest 3156 (Nat.factorial 3156) 1540 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1540 < xs.length := by change n-1540 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1540 h (n-1540) hj
  rwa [show 1540+(n-1540) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1572 (n : ℕ) (hl : 1572 ≤ n) (hh : n ≤ 1603) : target n := by
  let xs : List (ℕ × ℕ) := [(1567,5),(1559,7),(1531,43),(1571,2),(1559,17),(1567,5),(1471,107),(761,409),(1567,13),(1559,11),(1553,29),(1579,2),(1553,31),(1451,67),(1279,307),(1373,107),(1487,101),(1327,131),(1583,7),(1049,271),(1579,13),(1567,13),(1583,11),(1453,71),(1579,17),(1583,7),(1471,127),(1381,109),(1583,17),(1303,149),(1583,19),(1277,163)]
  have h : blockTest 3156 (Nat.factorial 3156) 1572 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1572 < xs.length := by change n-1572 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1572 h (n-1572) hj
  rwa [show 1572+(n-1572) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1604 (n : ℕ) (hl : 1604 ≤ n) (hh : n ≤ 1635) : target n := by
  let xs : List (ℕ × ℕ) := [(1453,151),(1601,2),(1439,167),(1213,197),(1601,7),(1451,79),(1531,79),(1553,29),(1609,3),(1579,17),(1609,5),(1609,3),(1597,19),(1607,5),(1601,17),(1609,5),(1613,7),(1583,19),(1429,193),(1619,2),(1621,3),(1123,251),(1619,7),(1621,3),(1621,7),(1511,59),(1627,3),(1549,41),(1619,13),(1627,3),(1303,331),(1621,7)]
  have h : blockTest 3156 (Nat.factorial 3156) 1604 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1604 < xs.length := by change n-1604 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1604 h (n-1604) hj
  rwa [show 1604+(n-1604) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1636 (n : ℕ) (hl : 1636 ≤ n) (hh : n ≤ 1667) : target n := by
  let xs : List (ℕ × ℕ) := [(1619,17),(1303,167),(1571,67),(1361,139),(1637,3),(1583,29),(1637,5),(1637,3),(1601,43),(1619,13),(1489,157),(1637,5),(1511,137),(1471,89),(1609,41),(1493,79),(1549,103),(1619,17),(1571,83),(1609,23),(1637,19),(1451,103),(1381,277),(1381,139),(1619,41),(1459,101),(1619,43),(1109,277),(1483,181),(1471,97),(1427,239),(1663,2)]
  have h : blockTest 3156 (Nat.factorial 3156) 1636 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1636 < xs.length := by change n-1636 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1636 h (n-1636) hj
  rwa [show 1636+(n-1636) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1668 (n : ℕ) (hl : 1668 ≤ n) (hh : n ≤ 1699) : target n := by
  let xs : List (ℕ × ℕ) := [(1657,11),(1367,151),(1663,7),(1609,31),(1619,53),(1279,197),(1621,53),(1637,19),(1657,19),(1663,7),(1637,41),(1657,11),(1669,11),(1283,199),(1663,19),(1229,227),(1571,113),(1579,53),(1669,17),(1601,43),(1117,571),(1571,59),(1559,131),(1669,11),(1663,29),(1667,13),(1663,31),(1657,19),(1307,389),(1693,2),(1667,31),(1301,199)]
  have h : blockTest 3156 (Nat.factorial 3156) 1668 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1668 < xs.length := by change n-1668 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1668 h (n-1668) hj
  rwa [show 1668+(n-1668) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1700 (n : ℕ) (hl : 1700 ≤ n) (hh : n ≤ 1731) : target n := by
  let xs : List (ℕ × ℕ) := [(1697,3),(1663,19),(1699,3),(1699,2),(1523,181),(1699,3),(1627,79),(1433,137),(1667,41),(1567,71),(1693,17),(1289,211),(1709,3),(1607,53),(1709,5),(1709,3),(1699,17),(1523,97),(1447,271),(1709,5),(1607,113),(1663,29),(1699,23),(797,463),(1303,421),(1721,2),(1667,59),(1693,17),(1721,7),(1667,31),(1723,7),(1453,139)]
  have h : blockTest 3156 (Nat.factorial 3156) 1700 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1700 < xs.length := by change n-1700 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1700 h (n-1700) hj
  rwa [show 1700+(n-1700) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1732 (n : ℕ) (hl : 1732 ≤ n) (hh : n ≤ 1763) : target n := by
  let xs : List (ℕ × ℕ) := [(1709,23),(1699,17),(1723,11),(1721,7),(1699,37),(1733,2),(1733,5),(601,569),(1693,47),(1319,211),(1669,73),(1733,5),(1721,23),(1741,2),(1667,79),(1601,73),(1621,127),(1667,41),(1733,17),(1609,71),(1733,19),(1667,43),(1693,61),(1709,23),(1499,257),(1531,113),(1747,11),(1097,331),(1747,13),(1499,131),(1759,3),(1429,167)]
  have h : blockTest 3156 (Nat.factorial 3156) 1732 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1732 < xs.length := by change n-1732 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1732 h (n-1732) hj
  rwa [show 1732+(n-1732) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1764 (n : ℕ) (hl : 1764 ≤ n) (hh : n ≤ 1795) : target n := by
  let xs : List (ℕ × ℕ) := [(1753,11),(1759,3),(1699,67),(1733,17),(1721,47),(1747,11),(1759,11),(1733,19),(1699,73),(1747,13),(1601,173),(1753,11),(1759,17),(1571,103),(1627,151),(1741,19),(1709,71),(1759,11),(1777,5),(557,613),(1741,43),(1667,59),(1607,179),(1777,5),(1783,5),(1367,211),(1783,7),(1669,61),(1709,83),(1783,5),(1783,11),(1721,37)]
  have h : blockTest 3156 (Nat.factorial 3156) 1764 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1764 < xs.length := by change n-1764 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1764 h (n-1764) hj
  rwa [show 1764+(n-1764) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1796 (n : ℕ) (hl : 1796 ≤ n) (hh : n ≤ 1827) : target n := by
  let xs : List (ℕ × ℕ) := [(1777,19),(1783,7),(1697,101),(937,431),(1789,11),(1523,139),(1789,13),(1777,13),(1613,191),(1783,11),(1789,17),(941,433),(1747,61),(1451,179),(1787,23),(1789,11),(1789,23),(1619,97),(1801,13),(1789,13),(1811,5),(1543,137),(1777,41),(1361,229),(1741,79),(1811,5),(1439,383),(1789,17),(1811,13),(1667,79),(1789,37),(1823,2)]
  have h : blockTest 3156 (Nat.factorial 3156) 1796 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1796 < xs.length := by change n-1796 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1796 h (n-1796) hj
  rwa [show 1796+(n-1796) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1828 (n : ℕ) (hl : 1828 ≤ n) (hh : n ≤ 1859) : target n := by
  let xs : List (ℕ × ℕ) := [(1811,17),(1747,41),(1823,7),(593,619),(1723,109),(1787,23),(1733,101),(1789,23),(1777,59),(1823,7),(1831,7),(1637,101),(1709,131),(1723,59),(1609,233),(1637,103),(1663,181),(1831,7),(1787,59),(1453,197),(1831,17),(1427,211),(1747,103),(1709,71),(1409,443),(1747,53),(1831,23),(1301,277),(1657,199),(1723,67),(1721,137),(1801,29)]
  have h : blockTest 3156 (Nat.factorial 3156) 1828 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1828 < xs.length := by change n-1828 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1828 h (n-1828) hj
  rwa [show 1828+(n-1828) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1860 (n : ℕ) (hl : 1860 ≤ n) (hh : n ≤ 1891) : target n := by
  let xs : List (ℕ × ℕ) := [(1847,13),(1583,139),(1699,163),(1789,37),(1583,281),(1831,17),(1861,5),(1301,283),(1657,211),(1747,61),(1721,149),(1861,5),(1789,83),(1847,13),(1663,211),(1741,67),(1847,29),(1831,23),(1873,5),(1721,79),(1867,13),(1723,79),(1499,383),(1879,2),(1733,151),(1823,31),(1759,127),(1361,263),(1571,317),(1867,11),(1871,19),(1733,79)]
  have h : blockTest 3156 (Nat.factorial 3156) 1860 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1860 < xs.length := by change n-1860 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1860 h (n-1860) hj
  rwa [show 1860+(n-1860) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1892 (n : ℕ) (hl : 1892 ≤ n) (hh : n ≤ 1923) : target n := by
  let xs : List (ℕ × ℕ) := [(1889,3),(1867,13),(1871,23),(1889,3),(1889,7),(1811,43),(1867,31),(1861,19),(1889,11),(1699,101),(1669,233),(1889,7),(1873,31),(1901,2),(1901,5),(1801,53),(1871,37),(1871,19),(1907,3),(1901,5),(1907,5),(1907,3),(1873,41),(1721,97),(1879,37),(1907,5),(1907,11),(1777,71),(1901,19),(1499,211),(1723,199),(1877,23)]
  have h : blockTest 3156 (Nat.factorial 3156) 1892 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1892 < xs.length := by change n-1892 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1892 h (n-1892) hj
  rwa [show 1892+(n-1892) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1924 (n : ℕ) (hl : 1924 ≤ n) (hh : n ≤ 1955) : target n := by
  let xs : List (ℕ × ℕ) := [(1913,11),(1783,71),(1747,179),(1721,103),(1777,151),(1907,11),(1823,107),(1789,71),(1913,19),(1787,73),(1753,181),(1913,11),(1877,59),(1663,137),(1931,7),(1901,19),(1933,7),(1723,109),(1889,53),(1777,83),(1871,73),(1931,7),(1879,67),(1933,7),(1901,47),(1867,41),(1933,17),(1913,19),(1669,283),(1949,2),(1901,53),(1873,41)]
  have h : blockTest 3156 (Nat.factorial 3156) 1924 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1924 < xs.length := by change n-1924 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1924 h (n-1924) hj
  rwa [show 1924+(n-1924) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1956 (n : ℕ) (hl : 1956 ≤ n) (hh : n ≤ 1987) : target n := by
  let xs : List (ℕ × ℕ) := [(1951,5),(1823,67),(1951,7),(1201,379),(1901,59),(1951,5),(1933,29),(1949,7),(1801,163),(1951,7),(1787,179),(1933,17),(1907,61),(1907,31),(1861,109),(1709,131),(1613,359),(1759,107),(1913,61),(1553,211),(1627,349),(1831,73),(1973,5),(1801,89),(1951,29),(1559,211),(1979,3),(1979,2),(1973,11),(1979,3),(1787,199),(1913,37)]
  have h : blockTest 3156 (Nat.factorial 3156) 1956 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1956 < xs.length := by change n-1956 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1956 h (n-1956) hj
  rwa [show 1956+(n-1956) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_1988 (n : ℕ) (hl : 1988 ≤ n) (hh : n ≤ 2019) : target n := by
  let xs : List (ℕ × ℕ) := [(1861,127),(1811,89),(1979,11),(1933,29),(1987,5),(1847,73),(1831,163),(1973,11),(1979,17),(1987,5),(1951,47),(1721,139),(1993,7),(1979,11),(1999,3),(1999,2),(1993,11),(1999,3),(1777,229),(1997,5),(1997,11),(1951,29),(1999,11),(1949,31),(1993,19),(1979,17),(1931,83),(1993,11),(1907,109),(1871,73),(1951,67),(1997,11)]
  have h : blockTest 3156 (Nat.factorial 3156) 1988 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-1988 < xs.length := by change n-1988 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 1988 h (n-1988) hj
  rwa [show 1988+(n-1988) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2020 (n : ℕ) (hl : 2020 ≤ n) (hh : n ≤ 2051) : target n := by
  let xs : List (ℕ × ℕ) := [(1979,41),(1999,11),(2017,5),(1877,73),(1951,73),(1699,163),(1709,317),(2017,5),(2017,11),(1907,61),(1873,157),(1993,19),(2027,5),(1699,167),(1993,41),(1913,61),(1627,409),(2027,5),(1997,41),(2017,11),(2027,13),(1823,109),(2039,3),(1657,193),(1871,173),(2039,3),(2029,17),(1721,163),(2017,31),(1747,151),(1997,53),(1873,89)]
  have h : blockTest 3156 (Nat.factorial 3156) 2020 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2020 < xs.length := by change n-2020 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2020 h (n-2020) hj
  rwa [show 2020+(n-2020) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2052 (n : ℕ) (hl : 2052 ≤ n) (hh : n ≤ 2083) : target n := by
  let xs : List (ℕ × ℕ) := [(2029,23),(2027,13),(1951,103),(1861,97),(1997,59),(1951,53),(2011,47),(1997,31),(2017,43),(2003,29),(1979,83),(2029,17),(1951,113),(2027,19),(2029,37),(1753,157),(1877,191),(1567,251),(2039,31),(1949,61),(2069,3),(1847,113),(2003,71),(2069,3),(2069,7),(1823,127),(1951,127),(2017,31),(2063,17),(1879,101),(2039,43),(2069,7)]
  have h : blockTest 3156 (Nat.factorial 3156) 2052 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2052 < xs.length := by change n-2052 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2052 h (n-2052) hj
  rwa [show 2052+(n-2052) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2084 (n : ℕ) (hl : 2084 ≤ n) (hh : n ≤ 2115) : target n := by
  let xs : List (ℕ × ℕ) := [(2081,3),(1951,67),(2027,59),(2081,3),(2083,5),(1667,211),(2087,3),(2053,19),(2089,3),(2087,3),(1823,271),(2089,3),(2089,7),(2063,17),(2087,11),(1237,431),(2089,11),(2039,31),(2089,13),(2089,7),(2099,5),(2011,47),(2017,89),(1901,103),(1621,487),(2099,5),(2099,11),(2089,11),(2069,43),(2087,13),(2111,3),(2089,13)]
  have h : blockTest 3156 (Nat.factorial 3156) 2084 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2084 < xs.length := by change n-2084 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2084 h (n-2084) hj
  rwa [show 2084+(n-2084) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2116 (n : ℕ) (hl : 2116 ≤ n) (hh : n ≤ 2147) : target n := by
  let xs : List (ℕ × ℕ) := [(1949,167),(2111,3),(1877,241),(2081,19),(2113,7),(2099,11),(2039,83),(1777,173),(2113,11),(2039,43),(2089,37),(2113,7),(2111,17),(1747,191),(2099,31),(1913,109),(1993,139),(1987,73),(2129,5),(2131,2),(2099,37),(2003,67),(1987,151),(2129,5),(2069,71),(1579,281),(2039,103),(1949,97),(2131,13),(2141,2),(2129,17),(2143,2)]
  have h : blockTest 3156 (Nat.factorial 3156) 2116 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2116 < xs.length := by change n-2116 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2116 h (n-2116) hj
  rwa [show 2116+(n-2116) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2148 (n : ℕ) (hl : 2148 ≤ n) (hh : n ≤ 2179) : target n := by
  let xs : List (ℕ × ℕ) := [(2141,7),(1667,241),(2137,13),(2069,41),(2099,53),(1987,83),(2143,11),(2141,7),(1789,367),(2131,13),(2111,47),(2137,11),(2141,19),(2099,31),(2143,19),(2137,13),(2153,11),(2143,11),(2161,5),(1973,97),(1861,307),(2027,71),(2063,107),(2161,5),(2113,59),(2099,37),(2011,163),(2153,11),(2087,89),(2083,47),(2081,97),(2141,19)]
  have h : blockTest 3156 (Nat.factorial 3156) 2148 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2148 < xs.length := by change n-2148 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2148 h (n-2148) hj
  rwa [show 2148+(n-2148) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2180 (n : ℕ) (hl : 2180 ≤ n) (hh : n ≤ 2211) : target n := by
  let xs : List (ℕ × ℕ) := [(1873,307),(2143,19),(2179,3),(2017,83),(2179,5),(2179,3),(1579,607),(2141,23),(2087,101),(2179,5),(2179,11),(2129,31),(2089,103),(2099,47),(2153,41),(2017,89),(2089,107),(2003,97),(2161,37),(1741,229),(2129,71),(2179,11),(2143,59),(2129,37),(2143,61),(2111,47),(2027,179),(2113,47),(2081,127),(1787,211),(2179,31),(2069,71)]
  have h : blockTest 3156 (Nat.factorial 3156) 2180 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2180 < xs.length := by change n-2180 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2180 h (n-2180) hj
  rwa [show 2180+(n-2180) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2212 (n : ℕ) (hl : 2212 ≤ n) (hh : n ≤ 2243) : target n := by
  let xs : List (ℕ × ℕ) := [(2207,5),(1867,173),(2143,71),(1997,109),(1867,349),(2213,2),(2213,5),(1861,179),(2207,13),(2099,61),(2203,19),(2213,5),(2213,11),(2143,41),(2137,89),(1901,163),(2221,7),(1951,139),(1949,281),(2113,59),(2213,19),(2207,13),(1861,373),(2221,7),(2207,29),(2143,47),(2221,17),(2081,79),(2237,3),(2203,19),(2237,5),(2237,3)]
  have h : blockTest 3156 (Nat.factorial 3156) 2212 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2212 < xs.length := by change n-2212 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2212 h (n-2212) hj
  rwa [show 2212+(n-2212) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2244 (n : ℕ) (hl : 2244 ≤ n) (hh : n ≤ 2275) : target n := by
  let xs : List (ℕ × ℕ) := [(2221,23),(2039,103),(1747,499),(2243,2),(1997,251),(1951,149),(2239,11),(2213,19),(2239,13),(1787,233),(2063,191),(2221,17),(2251,5),(2063,97),(2251,7),(2221,19),(2111,149),(2251,5),(2243,19),(1949,157),(2221,43),(2251,7),(2237,29),(2221,23),(2251,17),(2111,79),(2267,3),(2213,29),(2269,3),(2267,3),(2213,61),(2269,3)]
  have h : blockTest 3156 (Nat.factorial 3156) 2244 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2244 < xs.length := by change n-2244 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2244 h (n-2244) hj
  rwa [show 2244+(n-2244) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2276 (n : ℕ) (hl : 2276 ≤ n) (hh : n ≤ 2307) : target n := by
  let xs : List (ℕ × ℕ) := [(2179,97),(2273,2),(2267,11),(2221,29),(2251,29),(2243,19),(2203,79),(1949,167),(1973,311),(2251,17),(2017,269),(2141,73),(2137,151),(2267,11),(2287,3),(1933,179),(2273,19),(2287,3),(2221,73),(2237,29),(2267,29),(1531,383),(2287,11),(2237,31),(2297,3),(2239,31),(2273,29),(2297,3),(2281,23),(1439,433),(2029,277),(2293,7)]
  have h : blockTest 3156 (Nat.factorial 3156) 2276 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2276 < xs.length := by change n-2276 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2276 h (n-2276) hj
  rwa [show 2276+(n-2276) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2308 (n : ℕ) (hl : 2308 ≤ n) (hh : n ≤ 2339) : target n := by
  let xs : List (ℕ × ℕ) := [(2297,11),(2287,11),(2269,41),(2273,19),(2309,3),(1979,167),(2273,41),(2309,3),(2087,229),(2111,103),(1987,331),(2297,11),(2297,23),(2239,41),(2293,29),(2237,43),(2293,31),(2267,29),(2309,17),(2281,23),(2287,41),(2207,61),(2311,19),(2273,29),(2273,59),(1999,167),(2203,131),(2213,61),(2137,199),(2243,47),(2297,41),(2137,101)]
  have h : blockTest 3156 (Nat.factorial 3156) 2308 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2308 < xs.length := by change n-2308 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2308 h (n-2308) hj
  rwa [show 2308+(n-2308) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2340 (n : ℕ) (hl : 2340 ≤ n) (hh : n ≤ 2371) : target n := by
  let xs : List (ℕ × ℕ) := [(2311,29),(1103,619),(1993,349),(2309,17),(2341,3),(2203,71),(2341,5),(2341,3),(2311,37),(2311,19),(2347,3),(2341,5),(2213,139),(2347,3),(2351,3),(2351,2),(2309,47),(2351,3),(2341,17),(2141,109),(2341,19),(2239,61),(2339,23),(1657,353),(2311,53),(2243,61),(2287,79),(2221,73),(2297,71),(2311,29),(2333,37),(2153,109)]
  have h : blockTest 3156 (Nat.factorial 3156) 2340 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2340 < xs.length := by change n-2340 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2340 h (n-2340) hj
  rwa [show 2340+(n-2340) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2372 (n : ℕ) (hl : 2372 ≤ n) (hh : n ≤ 2403) : target n := by
  let xs : List (ℕ × ℕ) := [(2269,103),(2287,43),(2111,263),(2371,2),(2357,19),(2243,67),(2311,67),(2341,19),(2333,47),(2239,71),(2377,5),(2309,37),(2381,3),(2339,23),(2237,149),(2381,3),(2381,7),(1571,409),(2383,7),(2273,59),(2333,59),(2389,2),(2383,11),(2381,7),(2389,7),(2383,7),(2351,47),(2377,11),(2371,29),(2099,151),(2389,13),(2389,7)]
  have h : blockTest 3156 (Nat.factorial 3156) 2372 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2372 < xs.length := by change n-2372 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2372 h (n-2372) hj
  rwa [show 2372+(n-2372) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2404 (n : ℕ) (hl : 2404 ≤ n) (hh : n ≤ 2435) : target n := by
  let xs : List (ℕ × ℕ) := [(2399,5),(2383,11),(2399,7),(2333,37),(2377,31),(2399,5),(2393,17),(1693,359),(2393,19),(2399,7),(2411,3),(2389,13),(2099,317),(2411,3),(2411,7),(2141,139),(2417,3),(1723,349),(2393,29),(2417,3),(2371,53),(2411,7),(2287,139),(2393,17),(2423,5),(2371,29),(2417,13),(2393,19),(2269,163),(2423,5),(2153,281),(2341,47)]
  have h : blockTest 3156 (Nat.factorial 3156) 2404 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2404 < xs.length := by change n-2404 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2404 h (n-2404) hj
  rwa [show 2404+(n-2404) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2436 (n : ℕ) (hl : 2436 ≤ n) (hh : n ≤ 2467) : target n := by
  let xs : List (ℕ × ℕ) := [(2287,149),(2351,43),(2341,97),(2381,29),(2399,41),(2383,29),(2423,19),(2417,13),(2383,61),(2441,2),(2297,149),(2341,53),(2441,7),(2411,19),(2447,3),(2393,29),(2393,59),(2447,3),(2411,43),(2441,7),(1999,457),(2311,73),(1871,587),(2437,11),(2447,13),(2423,19),(2383,79),(2459,2),(2423,41),(2203,131),(2357,109),(2333,67)]
  have h : blockTest 3156 (Nat.factorial 3156) 2436 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2436 < xs.length := by change n-2436 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2436 h (n-2436) hj
  rwa [show 2436+(n-2436) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2468 (n : ℕ) (hl : 2468 ≤ n) (hh : n ≤ 2499) : target n := by
  let xs : List (ℕ × ℕ) := [(2437,31),(2207,131),(2459,11),(2389,41),(2399,73),(2447,13),(2311,163),(2381,47),(2447,29),(2371,53),(2467,11),(1997,241),(2377,103),(2459,11),(2477,5),(1789,347),(2473,11),(2399,43),(2467,19),(2477,5),(2141,347),(2467,11),(2423,67),(2273,109),(2383,109),(2287,103),(2213,281),(2473,11),(2459,37),(2411,43),(2221,277),(2437,31)]
  have h : blockTest 3156 (Nat.factorial 3156) 2468 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2468 < xs.length := by change n-2468 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2468 h (n-2468) hj
  rwa [show 2468+(n-2468) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2500 (n : ℕ) (hl : 2500 ≤ n) (hh : n ≤ 2531) : target n := by
  let xs : List (ℕ × ℕ) := [(2447,53),(2383,59),(2129,373),(2417,43),(2083,421),(2467,19),(2399,107),(2503,2),(2447,61),(2447,31),(2473,37),(2393,59),(2459,53),(2347,83),(2473,41),(2393,61),(2437,79),(2131,193),(2267,251),(2437,41),(2503,17),(2039,241),(2239,283),(2069,227),(2521,3),(2521,2),(2521,5),(2521,3),(2287,241),(1987,271),(2423,107),(2521,5)]
  have h : blockTest 3156 (Nat.factorial 3156) 2500 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2500 < xs.length := by change n-2500 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2500 h (n-2500) hj
  rwa [show 2500+(n-2500) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2532 (n : ℕ) (hl : 2532 ≤ n) (hh : n ≤ 2563) : target n := by
  let xs : List (ℕ × ℕ) := [(2503,29),(2459,37),(2521,13),(2341,97),(2357,179),(2503,17),(2467,71),(2417,61),(2389,151),(2423,59),(2539,3),(2539,2),(2503,41),(2539,3),(2389,157),(2521,13),(2477,71),(1627,461),(2441,109),(2393,79),(2539,13),(2549,2),(2273,281),(2551,2),(2389,167),(2423,67),(2011,547),(2281,139),(2531,29),(2503,29),(2549,13),(2417,73)]
  have h : blockTest 3156 (Nat.factorial 3156) 2532 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2532 < xs.length := by change n-2532 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2532 h (n-2532) hj
  rwa [show 2532+(n-2532) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2564 (n : ℕ) (hl : 2564 ≤ n) (hh : n ≤ 2595) : target n := by
  let xs : List (ℕ × ℕ) := [(2383,181),(2539,13),(2417,149),(2293,137),(2441,127),(2447,61),(2557,13),(2089,241),(2153,419),(2347,113),(2543,31),(2549,13),(2539,37),(2131,223),(2477,101),(2281,149),(2539,41),(2543,19),(2579,3),(2579,2),(2543,41),(2579,3),(2579,7),(1433,577),(2557,31),(2531,29),(2531,59),(2389,101),(2579,13),(2579,7),(2551,43),(2437,79)]
  have h : blockTest 3156 (Nat.factorial 3156) 2564 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2564 < xs.length := by change n-2564 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2564 h (n-2564) hj
  rwa [show 2564+(n-2564) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2596 (n : ℕ) (hl : 2596 ≤ n) (hh : n ≤ 2627) : target n := by
  let xs : List (ℕ × ℕ) := [(2459,137),(2203,197),(2591,7),(2297,151),(2503,97),(2539,31),(2333,269),(2437,83),(2521,83),(2591,7),(2377,229),(2441,83),(2441,167),(2467,71),(2593,17),(2309,151),(2503,109),(2539,37),(2543,71),(2473,71),(2557,59),(2531,43),(2287,331),(2557,31),(2617,3),(2539,41),(2609,13),(2617,3),(2621,3),(2621,2),(2579,47),(2621,3)]
  have h : blockTest 3156 (Nat.factorial 3156) 2596 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2596 < xs.length := by change n-2596 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2596 h (n-2596) hj
  rwa [show 2596+(n-2596) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2628 (n : ℕ) (hl : 2628 ≤ n) (hh : n ≤ 2659) : target n := by
  let xs : List (ℕ × ℕ) := [(2531,97),(2591,19),(2557,73),(2473,79),(2579,53),(2539,47),(2621,13),(2609,13),(2557,79),(2551,43),(2447,191),(2341,149),(2593,47),(2423,109),(1789,853),(2477,83),(2621,23),(2539,53),(2579,67),(2621,13),(2437,211),(2531,59),(2609,41),(2593,29),(2647,5),(2099,277),(2131,523),(2593,31),(2459,197),(2647,5),(2417,241),(2441,109)]
  have h : blockTest 3156 (Nat.factorial 3156) 2628 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2628 < xs.length := by change n-2628 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2628 h (n-2628) hj
  rwa [show 2628+(n-2628) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2660 (n : ℕ) (hl : 2660 ≤ n) (hh : n ≤ 2691) : target n := by
  let xs : List (ℕ × ℕ) := [(2593,67),(2503,79),(2609,53),(2659,2),(2621,43),(2531,67),(2647,19),(2621,23),(2657,11),(2371,149),(2663,7),(2549,61),(2293,379),(2579,47),(2423,251),(2557,59),(2671,5),(2663,7),(2521,157),(2657,11),(2633,47),(2671,5),(2677,5),(809,937),(2671,13),(2647,19),(2459,227),(2677,5),(2671,17),(2207,241),(2687,3),(2609,41)]
  have h : blockTest 3156 (Nat.factorial 3156) 2660 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2660 < xs.length := by change n-2660 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2660 h (n-2660) hj
  rwa [show 2660+(n-2660) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2692 (n : ℕ) (hl : 2692 ≤ n) (hh : n ≤ 2723) : target n := by
  let xs : List (ℕ × ℕ) := [(2543,149),(2687,3),(2593,101),(2609,43),(2617,79),(2693,2),(2693,5),(2161,269),(2687,13),(2663,19),(2539,163),(2693,5),(2531,173),(2671,17),(2689,17),(2633,37),(2551,157),(2671,19),(2699,11),(2089,311),(2693,19),(2687,13),(2521,193),(2711,2),(2699,17),(2713,2),(2687,31),(2357,181),(2689,31),(2699,11),(2699,23),(2689,17)]
  have h : blockTest 3156 (Nat.factorial 3156) 2692 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2692 < xs.length := by change n-2692 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2692 h (n-2692) hj
  rwa [show 2692+(n-2692) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2724 (n : ℕ) (hl : 2724 ≤ n) (hh : n ≤ 2755) : target n := by
  let xs : List (ℕ × ℕ) := [(2693,31),(2687,19),(2689,37),(2633,47),(2621,107),(2551,89),(2707,23),(2693,19),(2729,3),(2699,17),(2731,3),(2729,3),(2729,7),(2731,3),(2707,31),(2729,5),(2711,29),(2683,29),(2689,53),(2729,7),(2503,241),(2719,13),(2579,167),(2293,227),(2521,227),(2687,31),(2719,31),(2689,31),(2693,59),(2719,17),(2713,41),(2693,31)]
  have h : blockTest 3156 (Nat.factorial 3156) 2724 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2724 < xs.length := by change n-2724 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2724 h (n-2724) hj
  rwa [show 2724+(n-2724) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2756 (n : ℕ) (hl : 2756 ≤ n) (hh : n ≤ 2787) : target n := by
  let xs : List (ℕ × ℕ) := [(2647,109),(2711,23),(2753,5),(2377,191),(2749,11),(2459,151),(2719,43),(2753,5),(2753,11),(2539,113),(2719,47),(2693,37),(2617,151),(2711,29),(2741,29),(2749,11),(2767,5),(1979,397),(2251,523),(2753,11),(2687,89),(2767,5),(2731,47),(2657,61),(2767,13),(2719,31),(2777,5),(2689,47),(2713,71),(2243,271),(2749,37),(2777,5)]
  have h : blockTest 3156 (Nat.factorial 3156) 2756 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2756 < xs.length := by change n-2756 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2756 h (n-2756) hj
  rwa [show 2756+(n-2756) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2788 (n : ℕ) (hl : 2788 ≤ n) (hh : n ≤ 2819) : target n := by
  let xs : List (ℕ × ℕ) := [(2777,11),(2647,71),(2753,37),(2729,31),(2713,79),(2767,13),(2791,3),(2791,2),(2707,89),(2791,3),(2767,31),(2777,11),(2797,3),(2719,41),(2713,89),(2797,3),(2131,673),(2719,43),(2609,197),(2803,2),(2803,5),(1931,439),(2797,13),(2789,11),(2579,233),(2803,5),(2801,13),(2801,7),(2797,19),(2711,53),(2801,17),(2797,11)]
  have h : blockTest 3156 (Nat.factorial 3156) 2788 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2788 < xs.length := by change n-2788 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2788 h (n-2788) hj
  rwa [show 2788+(n-2788) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2820 (n : ℕ) (hl : 2820 ≤ n) (hh : n ≤ 2851) : target n := by
  let xs : List (ℕ × ℕ) := [(2803,17),(2063,379),(2819,3),(2797,13),(2819,5),(2819,3),(2729,97),(2801,13),(2731,97),(2819,5),(2777,53),(2749,41),(2749,83),(2579,127),(2791,43),(2801,17),(2729,107),(2803,17),(2797,41),(2777,31),(2837,3),(2663,89),(2819,23),(2837,3),(2833,11),(2711,67),(2719,127),(2753,47),(2843,5),(2791,29),(2843,7),(2693,79)]
  have h : blockTest 3156 (Nat.factorial 3156) 2820 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2820 < xs.length := by change n-2820 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2820 h (n-2820) hj
  rwa [show 2820+(n-2820) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2852 (n : ℕ) (hl : 2852 ≤ n) (hh : n ≤ 2883) : target n := by
  let xs : List (ℕ × ℕ) := [(2749,103),(2843,5),(2621,233),(2833,11),(2851,5),(2843,7),(2551,307),(2837,11),(2819,41),(2851,5),(2803,59),(2657,103),(2833,31),(2819,23),(2819,47),(2521,173),(2861,7),(2711,79),(2857,13),(2749,61),(2579,293),(2659,107),(2833,41),(2861,7),(2749,127),(2791,43),(2711,167),(2797,41),(2861,19),(2663,109),(2803,79),(2857,13)]
  have h : blockTest 3156 (Nat.factorial 3156) 2852 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2852 < xs.length := by change n-2852 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2852 h (n-2852) hj
  rwa [show 2852+(n-2852) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2884 (n : ℕ) (hl : 2884 ≤ n) (hh : n ≤ 2915) : target n := by
  let xs : List (ℕ × ℕ) := [(2111,773),(2791,47),(2857,29),(2693,97),(2647,241),(2851,19),(2843,47),(2713,89),(2833,59),(2687,103),(2683,211),(2833,31),(2879,17),(2791,53),(2857,41),(2861,19),(2689,211),(2819,41),(2879,23),(2437,233),(2833,71),(2699,103),(2767,139),(2903,2),(2477,431),(2647,131),(2843,67),(2789,61),(2833,79),(2879,17),(2909,5),(2857,29)]
  have h : blockTest 3156 (Nat.factorial 3156) 2884 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2884 < xs.length := by change n-2884 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2884 h (n-2884) hj
  rwa [show 2884+(n-2884) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2916 (n : ℕ) (hl : 2916 ≤ n) (hh : n ≤ 2947) : target n := by
  let xs : List (ℕ × ℕ) := [(2837,79),(2711,103),(2887,31),(2909,5),(2909,11),(2803,59),(2909,13),(2837,43),(2311,613),(2903,11),(2879,47),(1753,587),(2897,31),(2267,331),(2857,73),(2909,11),(2903,29),(2767,83),(2861,73),(2909,13),(2707,229),(2903,17),(2801,137),(2857,41),(2897,43),(2579,181),(2939,3),(2729,107),(2939,5),(2939,3),(2939,7),(2753,97)]
  have h : blockTest 3156 (Nat.factorial 3156) 2916 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2916 < xs.length := by change n-2916 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2916 h (n-2916) hj
  rwa [show 2916+(n-2916) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2948 (n : ℕ) (hl : 2948 ≤ n) (hh : n ≤ 2979) : target n := by
  let xs : List (ℕ × ℕ) := [(2917,31),(2939,5),(2927,23),(2833,59),(2939,13),(2939,7),(2683,271),(2749,103),(2909,47),(523,1217),(2917,41),(2897,31),(2917,43),(2903,29),(2879,83),(2689,137),(2953,11),(2939,13),(2857,109),(2713,127),(2963,5),(2767,101),(2953,17),(2753,109),(2749,223),(2969,2),(2971,3),(2953,11),(2879,97),(2971,3),(2767,211),(2917,31)]
  have h : blockTest 3156 (Nat.factorial 3156) 2948 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2948 < xs.length := by change n-2948 < 32; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2948 h (n-2948) hj
  rwa [show 2948+(n-2948) = n by omega] at he

set_option maxRecDepth 32768 in
private theorem span_2980 (n : ℕ) (hl : 2980 ≤ n) (hh : n ≤ 3000) : target n := by
  let xs : List (ℕ × ℕ) := [(2939,41),(2719,131),(2953,29),(2897,43),(2953,31),(2683,151),(2969,17),(2953,17),(2857,131),(2711,139),(2971,19),(2833,79),(2963,29),(2887,53),(2963,31),(2837,79),(2917,79),(2411,293),(2927,71),(2917,41),(2917,83)]
  have h : blockTest 3156 (Nat.factorial 3156) 2980 xs = true := by
    dsimp only [xs]
    decide +kernel
  have hj : n-2980 < xs.length := by change n-2980 < 21; omega
  have he := block_ok 3156 (Nat.factorial 3156) rfl xs 2980 h (n-2980) hj
  rwa [show 2980+(n-2980) = n by omega] at he

private theorem group_1188 (n : ℕ) (hl : 1188 ≤ n) (hh : n ≤ 1507) : target n := by
  by_cases h1219 : n ≤ 1219
  · exact span_1188 n (by omega) h1219
  by_cases h1251 : n ≤ 1251
  · exact span_1220 n (by omega) h1251
  by_cases h1283 : n ≤ 1283
  · exact span_1252 n (by omega) h1283
  by_cases h1315 : n ≤ 1315
  · exact span_1284 n (by omega) h1315
  by_cases h1347 : n ≤ 1347
  · exact span_1316 n (by omega) h1347
  by_cases h1379 : n ≤ 1379
  · exact span_1348 n (by omega) h1379
  by_cases h1411 : n ≤ 1411
  · exact span_1380 n (by omega) h1411
  by_cases h1443 : n ≤ 1443
  · exact span_1412 n (by omega) h1443
  by_cases h1475 : n ≤ 1475
  · exact span_1444 n (by omega) h1475
  exact span_1476 n (by omega) hh

private theorem group_1508 (n : ℕ) (hl : 1508 ≤ n) (hh : n ≤ 1827) : target n := by
  by_cases h1539 : n ≤ 1539
  · exact span_1508 n (by omega) h1539
  by_cases h1571 : n ≤ 1571
  · exact span_1540 n (by omega) h1571
  by_cases h1603 : n ≤ 1603
  · exact span_1572 n (by omega) h1603
  by_cases h1635 : n ≤ 1635
  · exact span_1604 n (by omega) h1635
  by_cases h1667 : n ≤ 1667
  · exact span_1636 n (by omega) h1667
  by_cases h1699 : n ≤ 1699
  · exact span_1668 n (by omega) h1699
  by_cases h1731 : n ≤ 1731
  · exact span_1700 n (by omega) h1731
  by_cases h1763 : n ≤ 1763
  · exact span_1732 n (by omega) h1763
  by_cases h1795 : n ≤ 1795
  · exact span_1764 n (by omega) h1795
  exact span_1796 n (by omega) hh

private theorem group_1828 (n : ℕ) (hl : 1828 ≤ n) (hh : n ≤ 2147) : target n := by
  by_cases h1859 : n ≤ 1859
  · exact span_1828 n (by omega) h1859
  by_cases h1891 : n ≤ 1891
  · exact span_1860 n (by omega) h1891
  by_cases h1923 : n ≤ 1923
  · exact span_1892 n (by omega) h1923
  by_cases h1955 : n ≤ 1955
  · exact span_1924 n (by omega) h1955
  by_cases h1987 : n ≤ 1987
  · exact span_1956 n (by omega) h1987
  by_cases h2019 : n ≤ 2019
  · exact span_1988 n (by omega) h2019
  by_cases h2051 : n ≤ 2051
  · exact span_2020 n (by omega) h2051
  by_cases h2083 : n ≤ 2083
  · exact span_2052 n (by omega) h2083
  by_cases h2115 : n ≤ 2115
  · exact span_2084 n (by omega) h2115
  exact span_2116 n (by omega) hh

private theorem group_2148 (n : ℕ) (hl : 2148 ≤ n) (hh : n ≤ 2467) : target n := by
  by_cases h2179 : n ≤ 2179
  · exact span_2148 n (by omega) h2179
  by_cases h2211 : n ≤ 2211
  · exact span_2180 n (by omega) h2211
  by_cases h2243 : n ≤ 2243
  · exact span_2212 n (by omega) h2243
  by_cases h2275 : n ≤ 2275
  · exact span_2244 n (by omega) h2275
  by_cases h2307 : n ≤ 2307
  · exact span_2276 n (by omega) h2307
  by_cases h2339 : n ≤ 2339
  · exact span_2308 n (by omega) h2339
  by_cases h2371 : n ≤ 2371
  · exact span_2340 n (by omega) h2371
  by_cases h2403 : n ≤ 2403
  · exact span_2372 n (by omega) h2403
  by_cases h2435 : n ≤ 2435
  · exact span_2404 n (by omega) h2435
  exact span_2436 n (by omega) hh

private theorem group_2468 (n : ℕ) (hl : 2468 ≤ n) (hh : n ≤ 2787) : target n := by
  by_cases h2499 : n ≤ 2499
  · exact span_2468 n (by omega) h2499
  by_cases h2531 : n ≤ 2531
  · exact span_2500 n (by omega) h2531
  by_cases h2563 : n ≤ 2563
  · exact span_2532 n (by omega) h2563
  by_cases h2595 : n ≤ 2595
  · exact span_2564 n (by omega) h2595
  by_cases h2627 : n ≤ 2627
  · exact span_2596 n (by omega) h2627
  by_cases h2659 : n ≤ 2659
  · exact span_2628 n (by omega) h2659
  by_cases h2691 : n ≤ 2691
  · exact span_2660 n (by omega) h2691
  by_cases h2723 : n ≤ 2723
  · exact span_2692 n (by omega) h2723
  by_cases h2755 : n ≤ 2755
  · exact span_2724 n (by omega) h2755
  exact span_2756 n (by omega) hh

private theorem group_2788 (n : ℕ) (hl : 2788 ≤ n) (hh : n ≤ 3000) : target n := by
  by_cases h2819 : n ≤ 2819
  · exact span_2788 n (by omega) h2819
  by_cases h2851 : n ≤ 2851
  · exact span_2820 n (by omega) h2851
  by_cases h2883 : n ≤ 2883
  · exact span_2852 n (by omega) h2883
  by_cases h2915 : n ≤ 2915
  · exact span_2884 n (by omega) h2915
  by_cases h2947 : n ≤ 2947
  · exact span_2916 n (by omega) h2947
  by_cases h2979 : n ≤ 2979
  · exact span_2948 n (by omega) h2979
  exact span_2980 n (by omega) hh

private theorem all_1188 (n : ℕ) (hl : 1188 ≤ n) (hh : n ≤ 3000) : target n := by
  by_cases h1507 : n ≤ 1507
  · exact group_1188 n (by omega) h1507
  by_cases h1827 : n ≤ 1827
  · exact group_1508 n (by omega) h1827
  by_cases h2147 : n ≤ 2147
  · exact group_1828 n (by omega) h2147
  by_cases h2467 : n ≤ 2467
  · exact group_2148 n (by omega) h2467
  by_cases h2787 : n ≤ 2787
  · exact group_2468 n (by omega) h2787
  exact group_2788 n (by omega) hh

end OMA.S_oeis_a218754

theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := OMA.S_oeis_a218754.all_1188
