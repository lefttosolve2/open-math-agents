import OMAReductions.R_OeisA229969_conjecture_3a_R1_H2_R1

namespace OMA.A229969_3AWindow

-- The product excludes every possible least prime factor of a composite.
private def smallDivisorProduct : ℕ := 0x669291f9b85a644787881272612a99160f0a04377eed1a9c3b1cee137b0739f0a3c53b4aa4466104ea9ab1eff8151a6a45f114e82f1d69950a3dc0c8328207462db4805d505c137e2ad84e1e91c1c1ace911a28975e6a814e9e2c0e981ba440affc62fdaad51413b32f9a7833bcd6150365dc9a966ffe7032618e83eab6712be8e719299becbacb98c6e672eaf4d0b8e0e98316794638a2bfd68bc36e66f89d9291bfd92908892fb64911fee3619f0ad6474126ed9685e3fba898b8b1db6158e951eda66a0e1f4032aff7f5775ae7c3fd83281a79372e61a209fa6308981b205c40eaad59266f71f2a4cca7e57860710adcefee6161cbd1367d74445c315417a3e5121e644d27c3694aa4117509775b1477a26b27b9ac38d958e9a8fea8bb23bd25d707e1e872de873beb7ac25159b47a27a5948859652af068078391673a7a2

private def checkDivisors (start size : ℕ) : Bool :=
  (List.range' start size).all (fun n => decide (1 < n.gcd smallDivisorProduct))

private theorem useDivisors {start size n : ℕ}
    (h : checkDivisors start size = true) (hl : start ≤ n) (hu : n < start + size) :
    1 < n.gcd smallDivisorProduct := by
  apply of_decide_eq_true
  exact List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hl, hu⟩)

private def covered2 : PLift (checkDivisors 2 64 = true) :=
  ⟨by decide +kernel⟩

private def covered66 : PLift (checkDivisors 66 64 = true) :=
  ⟨by decide +kernel⟩

private def covered130 : PLift (checkDivisors 130 64 = true) :=
  ⟨by decide +kernel⟩

private def covered194 : PLift (checkDivisors 194 64 = true) :=
  ⟨by decide +kernel⟩

private def covered258 : PLift (checkDivisors 258 64 = true) :=
  ⟨by decide +kernel⟩

private def covered322 : PLift (checkDivisors 322 64 = true) :=
  ⟨by decide +kernel⟩

private def covered386 : PLift (checkDivisors 386 64 = true) :=
  ⟨by decide +kernel⟩

private def covered450 : PLift (checkDivisors 450 64 = true) :=
  ⟨by decide +kernel⟩

private def covered514 : PLift (checkDivisors 514 64 = true) :=
  ⟨by decide +kernel⟩

private def covered578 : PLift (checkDivisors 578 64 = true) :=
  ⟨by decide +kernel⟩

private def covered642 : PLift (checkDivisors 642 64 = true) :=
  ⟨by decide +kernel⟩

private def covered706 : PLift (checkDivisors 706 64 = true) :=
  ⟨by decide +kernel⟩

private def covered770 : PLift (checkDivisors 770 64 = true) :=
  ⟨by decide +kernel⟩

private def covered834 : PLift (checkDivisors 834 64 = true) :=
  ⟨by decide +kernel⟩

private def covered898 : PLift (checkDivisors 898 64 = true) :=
  ⟨by decide +kernel⟩

private def covered962 : PLift (checkDivisors 962 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1026 : PLift (checkDivisors 1026 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1090 : PLift (checkDivisors 1090 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1154 : PLift (checkDivisors 1154 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1218 : PLift (checkDivisors 1218 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1282 : PLift (checkDivisors 1282 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1346 : PLift (checkDivisors 1346 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1410 : PLift (checkDivisors 1410 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1474 : PLift (checkDivisors 1474 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1538 : PLift (checkDivisors 1538 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1602 : PLift (checkDivisors 1602 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1666 : PLift (checkDivisors 1666 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1730 : PLift (checkDivisors 1730 64 = true) :=
  ⟨by decide +kernel⟩

private def covered1794 : PLift (checkDivisors 1794 30 = true) :=
  ⟨by decide +kernel⟩

private theorem cover {n : ℕ} (hlo : 1 < n) (hhi : n ≤ 1823) :
    1 < n.gcd smallDivisorProduct := by
  by_cases h2 : n < 66
  · exact useDivisors covered2.down (by omega) h2
  by_cases h66 : n < 130
  · exact useDivisors covered66.down (by omega) h66
  by_cases h130 : n < 194
  · exact useDivisors covered130.down (by omega) h130
  by_cases h194 : n < 258
  · exact useDivisors covered194.down (by omega) h194
  by_cases h258 : n < 322
  · exact useDivisors covered258.down (by omega) h258
  by_cases h322 : n < 386
  · exact useDivisors covered322.down (by omega) h322
  by_cases h386 : n < 450
  · exact useDivisors covered386.down (by omega) h386
  by_cases h450 : n < 514
  · exact useDivisors covered450.down (by omega) h450
  by_cases h514 : n < 578
  · exact useDivisors covered514.down (by omega) h514
  by_cases h578 : n < 642
  · exact useDivisors covered578.down (by omega) h578
  by_cases h642 : n < 706
  · exact useDivisors covered642.down (by omega) h642
  by_cases h706 : n < 770
  · exact useDivisors covered706.down (by omega) h706
  by_cases h770 : n < 834
  · exact useDivisors covered770.down (by omega) h770
  by_cases h834 : n < 898
  · exact useDivisors covered834.down (by omega) h834
  by_cases h898 : n < 962
  · exact useDivisors covered898.down (by omega) h898
  by_cases h962 : n < 1026
  · exact useDivisors covered962.down (by omega) h962
  by_cases h1026 : n < 1090
  · exact useDivisors covered1026.down (by omega) h1026
  by_cases h1090 : n < 1154
  · exact useDivisors covered1090.down (by omega) h1090
  by_cases h1154 : n < 1218
  · exact useDivisors covered1154.down (by omega) h1154
  by_cases h1218 : n < 1282
  · exact useDivisors covered1218.down (by omega) h1218
  by_cases h1282 : n < 1346
  · exact useDivisors covered1282.down (by omega) h1282
  by_cases h1346 : n < 1410
  · exact useDivisors covered1346.down (by omega) h1346
  by_cases h1410 : n < 1474
  · exact useDivisors covered1410.down (by omega) h1410
  by_cases h1474 : n < 1538
  · exact useDivisors covered1474.down (by omega) h1474
  by_cases h1538 : n < 1602
  · exact useDivisors covered1538.down (by omega) h1538
  by_cases h1602 : n < 1666
  · exact useDivisors covered1602.down (by omega) h1602
  by_cases h1666 : n < 1730
  · exact useDivisors covered1666.down (by omega) h1666
  by_cases h1730 : n < 1794
  · exact useDivisors covered1730.down (by omega) h1730
  exact useDivisors covered1794.down (by omega) (by omega)

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 1823 then decide p.Prime else decide (p ≤ 3325687 ∧ p.gcd smallDivisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hle : p.minFac ≤ 1823 := by
      by_contra! hh
      have hhpow : 1824 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at hhpow
      omega
    have hfac : 1 < p.minFac := (Nat.minFac_prime (show p ≠ 1 by omega)).one_lt
    have hc := cover hfac hle
    have hd : p.minFac.gcd smallDivisorProduct ∣ p.gcd smallDivisorProduct :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd _)) (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hd
    exact (ne_of_gt hc) (Nat.dvd_one.mp hd)

private def Claim (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧
    (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime

private def check (n q : ℕ) : Bool :=
  let x := q / 4096
  let y := q % 4096
  let z := n - (x + y)
  decide (0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ x ∈ ({2, 3, 4} : Finset ℕ)) &&
    primeCheck (2 * x - 1) && primeCheck (2 * y - 1) &&
    primeCheck (2 * z - 1) && primeCheck (2 * x * y * z - 1)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, hy, hz, hsum, hxmem⟩, hxp⟩, hyp⟩, hzp⟩, hxyz⟩ := h
  exact ⟨_, _, _, hx, hy, hz, hsum, hxmem, primeSound hxp, primeSound hyp,
    primeSound hzp, primeSound hxyz⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records one witness. Keeping the certificates in definitions checks them serially.

private def block1007 : PLift (checkBlock 1007 [
    8207, 12294, 12294, 16388, 8195, 12295, 8204, 8195, 12300, 16439, 8207, 8194, 16393, 8196, 12291, 12292,
    8198, 12300, 8195, 8196, 12310, 12298, 8199, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block1031 : PLift (checkBlock 1031 [
    16391, 8195, 12309, 12310, 8223, 16396, 12295, 8213, 12292, 8198, 8232, 12300, 16388, 8199, 12310, 8195,
    8195, 12298, 8195, 8195, 12294, 8207, 8199, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block1055 : PLift (checkBlock 1055 [
    12295, 12291, 12298, 16388, 8199, 8194, 8195, 8202, 12292, 8198, 8198, 12295, 12307, 8202, 12297, 8194,
    8195, 12300, 12292, 8198, 12295, 12295, 8222, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block1079 : PLift (checkBlock 1079 [
    8198, 16388, 16390, 8195, 8196, 12292, 8194, 16400, 12291, 12292, 8198, 16393, 12304, 12300, 16396, 8194,
    8208, 12304, 8237, 8216, 12294, 12295, 8201, 12342] = true) :=
  ⟨by decide +kernel⟩

private def block1103 : PLift (checkBlock 1103 [
    16393, 8213, 12300, 16396, 8247, 8194, 12304, 8219, 12294, 16388, 8199, 12309, 8194, 8195, 12291, 16391,
    8202, 16396, 16390, 8262, 8194, 12307, 8196, 12330] = true) :=
  ⟨by decide +kernel⟩

private def block1127 : PLift (checkBlock 1127 [
    8195, 8198, 12292, 8194, 8331, 12295, 16394, 8202, 16393, 8207, 12300, 12303, 12298, 8195, 12300, 12292,
    8196, 12325, 8194, 8195, 16393, 8194, 12300, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1151 : PLift (checkBlock 1151 [
    16390, 8195, 12294, 12292, 12291, 12370, 16388, 16391, 8194, 8195, 12291, 12291, 12292, 8198, 16390, 8201,
    8202, 12297, 8204, 8204, 12300, 16408, 8196, 12304] = true) :=
  ⟨by decide +kernel⟩

private def block1175 : PLift (checkBlock 1175 [
    8243, 8195, 12315, 8194, 8195, 12295, 16390, 16388, 8194, 12295, 12291, 12295, 8207, 12294, 16390, 8201,
    8207, 12291, 8194, 8198, 12291, 12295, 8195, 16441] = true) :=
  ⟨by decide +kernel⟩

private def block1199 : PLift (checkBlock 1199 [
    12292, 8198, 12295, 12298, 16388, 12294, 16388, 12291, 12295, 12298, 8199, 16393, 16405, 8207, 12298, 8213,
    8199, 12295, 8195, 8196, 12295, 16388, 8211, 12310] = true) :=
  ⟨by decide +kernel⟩

private def block1223 : PLift (checkBlock 1223 [
    8204, 8195, 8194, 16394, 12291, 8194, 8198, 8196, 12304, 16393, 8204, 8194, 8195, 12300, 12378, 8194,
    8199, 12295, 8201, 8195, 12304, 8195, 8216, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block1247 : PLift (checkBlock 1247 [
    16418, 8201, 16390, 16391, 8202, 16408, 8204, 8207, 12310, 12304, 12303, 12319, 12292, 8198, 12309, 12295,
    16391, 12297, 16421, 8195, 12291, 8219, 16388, 12318] = true) :=
  ⟨by decide +kernel⟩

private def block1271 : PLift (checkBlock 1271 [
    16390, 12291, 12319, 8194, 8199, 12291, 8195, 16388, 16393, 8195, 8196, 12315, 8243, 12297, 12291, 12295,
    16388, 12297, 12295, 16394, 16396, 12307, 8211, 12304] = true) :=
  ⟨by decide +kernel⟩

private def block1295 : PLift (checkBlock 1295 [
    8219, 8196, 12307, 8213, 12294, 16414, 8195, 12291, 16411, 8219, 8229, 12294, 16448, 8201, 16399, 8204,
    8196, 12292, 8198, 12303, 8194, 8195, 16388, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block1319 : PLift (checkBlock 1319 [
    8204, 8201, 12295, 8195, 12297, 12292, 8198, 8207, 12295, 16391, 8195, 12291, 16394, 12300, 8194, 8194,
    8195, 16426, 16393, 12294, 12295, 8194, 12294, 12303] = true) :=
  ⟨by decide +kernel⟩

private def block1343 : PLift (checkBlock 1343 [
    8194, 8195, 16396, 16396, 8195, 12303, 8195, 8195, 12294, 16408, 8201, 8194, 8198, 8196, 12312, 8194,
    8199, 8194, 12304, 12291, 12304, 16388, 8195, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block1367 : PLift (checkBlock 1367 [
    12295, 16391, 12297, 12295, 8196, 12312, 12292, 8198, 12295, 8195, 12291, 12298, 8204, 16394, 12291, 12292,
    8196, 12294, 12310, 8201, 12307, 8194, 8195, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1391 : PLift (checkBlock 1391 [
    12310, 8207, 12294, 16390, 8201, 16405, 12307, 8199, 8194, 16391, 12309, 12291, 8198, 8195, 16390, 8195,
    8195, 12292, 8198, 8198, 16390, 12298, 8202, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block1415 : PLift (checkBlock 1415 [
    8204, 8207, 12300, 16388, 8234, 12295, 8216, 8247, 8194, 8195, 12291, 12309, 12295, 8196, 12292, 8198,
    16394, 12291, 8204, 16388, 8194, 16390, 12303, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block1439 : PLift (checkBlock 1439 [
    12295, 8204, 12295, 8222, 16394, 8194, 8204, 8196, 12315, 8194, 8195, 16390, 8201, 16403, 12298, 8195,
    16391, 16396, 8207, 12294, 12292, 8198, 8196, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block1463 : PLift (checkBlock 1463 [
    8198, 8199, 12291, 8201, 16388, 12298, 8207, 16391, 16420, 8207, 16394, 12295, 8213, 12291, 12292, 8198,
    12294, 12325, 8201, 12297, 8194, 8195, 8196, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block1487 : PLift (checkBlock 1487 [
    8195, 8199, 16390, 8194, 12291, 16393, 8204, 8199, 12298, 16390, 8202, 16396, 8207, 8204, 12304, 12310,
    12303, 12304, 8194, 8211, 12291, 8198, 8199, 16390] = true) :=
  ⟨by decide +kernel⟩

private def block1511 : PLift (checkBlock 1511 [
    16390, 12291, 16393, 8204, 8195, 12291, 8195, 8207, 12298, 16388, 16391, 16438, 8207, 12297, 16393, 8195,
    8207, 12303, 16390, 8214, 12291, 12292, 8198, 12300] = true) :=
  ⟨by decide +kernel⟩

private def block1535 : PLift (checkBlock 1535 [
    16396, 8195, 12297, 12298, 16388, 12291, 12295, 8207, 16438, 8213, 16391, 12310, 8195, 8196, 12294, 8195,
    12291, 12295, 8201, 12294, 16390, 8201, 8207, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1559 : PLift (checkBlock 1559 [
    8204, 8216, 12315, 8207, 8211, 8194, 8194, 8195, 12291, 12292, 8198, 12295, 16391, 12297, 16411, 16394,
    16400, 16396, 16388, 8208, 12304, 16400, 16400, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block1583 : PLift (checkBlock 1583 [
    12307, 12300, 16405, 8216, 12303, 8194, 12292, 8196, 12294, 12292, 8198, 12294, 12295, 8201, 12300, 12292,
    8198, 16396, 12295, 12303, 12292, 8198, 8199, 16390] = true) :=
  ⟨by decide +kernel⟩

private def block1607 : PLift (checkBlock 1607 [
    12367, 8202, 12292, 8195, 8196, 16408, 8234, 8199, 12291, 16394, 16388, 12294, 8194, 8195, 16396, 12322,
    16388, 12304, 12295, 16391, 12307, 16393, 16400, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block1631 : PLift (checkBlock 1631 [
    8216, 16403, 12292, 8198, 8195, 12291, 12292, 8198, 12294, 16394, 8201, 12297, 8204, 16394, 12328, 12295,
    12303, 12307, 12307, 8211, 12310, 12307, 12309, 12312] = true) :=
  ⟨by decide +kernel⟩

private def block1655 : PLift (checkBlock 1655 [
    16406, 8196, 12291, 12292, 8198, 12315, 8201, 8222, 12297, 12295, 8195, 12291, 12292, 8196, 12292, 8194,
    8195, 12303, 12292, 8198, 12295, 16390, 8195, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block1679 : PLift (checkBlock 1679 [
    12292, 8196, 16396, 12295, 8211, 12303, 16393, 8196, 12300, 12292, 8198, 8194, 8195, 12291, 12298, 12292,
    8198, 12309, 12295, 8214, 12297, 8194, 12291, 12307] = true) :=
  ⟨by decide +kernel⟩

private def block1703 : PLift (checkBlock 1703 [
    8207, 8199, 16390, 12310, 12297, 12297, 8204, 12291, 12309, 8195, 8199, 12303, 16388, 8211, 12295, 16394,
    8202, 16405, 16394, 12303, 16396, 8219, 8219, 12304] = true) :=
  ⟨by decide +kernel⟩

private def block1727 : PLift (checkBlock 1727 [
    8237, 8237, 8194, 8213, 16394, 12292, 8194, 8195, 12291, 8195, 8267, 12292, 8194, 8196, 12294, 16388,
    8201, 12294, 8201, 8201, 12300, 8204, 8207, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block1751 : PLift (checkBlock 1751 [
    16400, 12303, 12292, 8194, 8211, 12295, 12292, 8198, 12298, 8219, 12300, 12291, 8194, 8195, 16399, 12295,
    8207, 12297, 12295, 8195, 12291, 12292, 8198, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block1775 : PLift (checkBlock 1775 [
    8198, 8196, 12328, 8201, 8199, 12298, 8201, 16388, 12294, 8195, 8196, 16396, 12292, 8198, 12295, 12295,
    16391, 12298, 12292, 8198, 8194, 8195, 8195, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block1799 : PLift (checkBlock 1799 [
    16393, 8199, 12300, 8195, 8196, 16393, 16388, 12300, 12300, 8194, 8195, 12315, 12304, 8195, 12307, 12295,
    12291, 16450, 16393, 8199, 12292, 8198, 12315, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1823 : PLift (checkBlock 1823 [
    8194, 16388, 12303, 8237, 8195, 12309, 12298, 16391, 16399, 12298, 16391, 8194, 16403, 12291, 12325, 16399,
    8199, 12303, 8195, 16403, 16393, 8195, 8196, 12319] = true) :=
  ⟨by decide +kernel⟩

private def block1847 : PLift (checkBlock 1847 [
    12295, 16391, 12295, 8194, 8211, 12298, 8213, 8208, 12310, 16390, 12291, 16408, 16393, 8195, 12300, 12292,
    8198, 8194, 16394, 8196, 12297, 16393, 8195, 12300] = true) :=
  ⟨by decide +kernel⟩

private def block1871 : PLift (checkBlock 1871 [
    8201, 8312, 12294, 16418, 16388, 12294, 12292, 8198, 12300, 12295, 8211, 12303, 12298, 8204, 12300, 8195,
    12291, 12309, 12304, 8195, 12309, 12328, 8202, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1895 : PLift (checkBlock 1895 [
    8195, 12291, 12297, 8207, 8199, 12295, 8207, 12297, 12303, 8195, 16388, 16396, 16403, 8196, 12295, 12298,
    8216, 16393, 8204, 8202, 8194, 8216, 8195, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block1919 : PLift (checkBlock 1919 [
    8198, 8198, 12325, 8195, 8196, 12298, 16388, 12294, 12295, 8194, 8195, 12291, 16394, 12291, 12294, 16388,
    8199, 12294, 12295, 8196, 16429, 16394, 16394, 12325] = true) :=
  ⟨by decide +kernel⟩

private def block1943 : PLift (checkBlock 1943 [
    8194, 8202, 8194, 8195, 16388, 12343, 8194, 8195, 16399, 12292, 8198, 12294, 12295, 8201, 12310, 16406,
    8195, 8194, 16400, 12345, 8194, 8194, 8199, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1967 : PLift (checkBlock 1967 [
    16388, 8196, 12292, 8194, 8207, 12298, 16394, 8202, 12295, 12295, 8195, 8194, 8195, 8196, 12294, 8207,
    8201, 12297, 16391, 8216, 12310, 8213, 8247, 12310] = true) :=
  ⟨by decide +kernel⟩

private def block1991 : PLift (checkBlock 1991 [
    12304, 16388, 16399, 16390, 16391, 16420, 12298, 8204, 8194, 8258, 8207, 12303, 16388, 16400, 8194, 8222,
    8195, 12292, 8198, 8196, 16396, 8195, 8202, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block2015 : PLift (checkBlock 2015 [
    8194, 8196, 12292, 8194, 8202, 12291, 16390, 12312, 12294, 8204, 8201, 12300, 16393, 8204, 12300, 8216,
    12309, 12291, 8194, 8198, 12295, 12295, 16388, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block2039 : PLift (checkBlock 2039 [
    12298, 8201, 12315, 8195, 8207, 8194, 16388, 12294, 12307, 8201, 8199, 16390, 8195, 8247, 12292, 8198,
    8199, 12291, 12292, 8198, 16393, 8194, 8195, 12310] = true) :=
  ⟨by decide +kernel⟩

private def block2063 : PLift (checkBlock 2063 [
    12319, 8207, 16399, 12295, 12315, 16408, 8194, 8196, 12309, 12292, 8196, 12309, 12295, 8196, 12295, 16388,
    8204, 12295, 16414, 8195, 8194, 16399, 16388, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block2087 : PLift (checkBlock 2087 [
    12292, 8198, 12295, 8201, 12309, 12298, 12298, 8204, 12300, 8207, 8207, 12304, 16390, 8211, 16411, 12298,
    8204, 12300, 8216, 8207, 12328, 12292, 8198, 12318] = true) :=
  ⟨by decide +kernel⟩

private def block2111 : PLift (checkBlock 2111 [
    12295, 12291, 8194, 8194, 8199, 12324, 16408, 8199, 12298, 8194, 8195, 16393, 16388, 8199, 12340, 12310,
    8195, 12333, 16394, 8199, 16390, 8195, 8196, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block2135 : PLift (checkBlock 2135 [
    8194, 8211, 12300, 8258, 12294, 12295, 8201, 8195, 12292, 8198, 8198, 16399, 8195, 8202, 8194, 8198,
    8196, 12292, 8194, 12303, 12295, 12304, 16388, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block2159 : PLift (checkBlock 2159 [
    8207, 8208, 12315, 12298, 8208, 12300, 16396, 8207, 12307, 8213, 12309, 12310, 8291, 16388, 8194, 8194,
    8196, 16411, 8222, 16388, 12295, 8195, 8222, 12325] = true) :=
  ⟨by decide +kernel⟩

private def block2183 : PLift (checkBlock 2183 [
    8194, 8199, 16390, 16396, 8195, 12304, 8204, 8216, 16396, 16393, 8208, 12300, 16393, 8216, 12300, 16391,
    16400, 12303, 16394, 8222, 12319, 8195, 12291, 16390] = true) :=
  ⟨by decide +kernel⟩

private def block2207 : PLift (checkBlock 2207 [
    8222, 12297, 12295, 8195, 8196, 12292, 8198, 12294, 16399, 8201, 12297, 12298, 12292, 8198, 12294, 8207,
    8201, 12297, 16400, 12300, 12330, 8194, 8195, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block2231 : PLift (checkBlock 2231 [
    8195, 16388, 12322, 12295, 8199, 12295, 8195, 8204, 12298, 16391, 8207, 12303, 16391, 8223, 12298, 8195,
    8195, 12292, 8198, 8214, 12295, 8267, 8196, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block2255 : PLift (checkBlock 2255 [
    8198, 12315, 16408, 16406, 12318, 16393, 8222, 12300, 12307, 8195, 8198, 16414, 8195, 8196, 12292, 8198,
    8201, 12295, 12298, 12297, 12298, 16394, 8207, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block2279 : PLift (checkBlock 2279 [
    8194, 8195, 12291, 16388, 8199, 12294, 12295, 8201, 12291, 16394, 8195, 16408, 12295, 16583, 12294, 12298,
    8201, 12300, 16393, 8196, 12300, 8194, 8195, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block2303 : PLift (checkBlock 2303 [
    12292, 8198, 12291, 12295, 8222, 12294, 12295, 8201, 12300, 16393, 16394, 12300, 8246, 16421, 12291, 16406,
    16388, 12330, 16390, 12315, 12297, 8195, 8204, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2327 : PLift (checkBlock 2327 [
    16483, 8219, 12295, 8228, 8196, 12292, 8198, 8195, 12295, 16391, 8195, 12294, 12292, 8198, 12300, 12295,
    8204, 8194, 8198, 12294, 12310, 8201, 8199, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block2351 : PLift (checkBlock 2351 [
    8195, 12291, 16396, 8219, 8199, 12304, 12310, 12297, 12298, 8213, 8211, 12307, 16391, 8202, 16393, 16394,
    12300, 12292, 8194, 8198, 12291, 8195, 8196, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block2375 : PLift (checkBlock 2375 [
    8198, 16391, 12297, 16393, 12297, 12298, 16424, 12291, 16396, 16388, 8195, 12291, 12292, 8198, 12298, 8213,
    16391, 12297, 8207, 8208, 16399, 16396, 8195, 12337] = true) :=
  ⟨by decide +kernel⟩

private def block2399 : PLift (checkBlock 2399 [
    8213, 8196, 12294, 16388, 8196, 12292, 8194, 12294, 12295, 8201, 16388, 12295, 8201, 8207, 12298, 16393,
    8196, 12300, 8207, 8214, 16390, 12310, 8271, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2423 : PLift (checkBlock 2423 [
    8204, 8213, 12330, 8207, 12312, 12318, 16408, 8213, 12315, 16403, 8243, 12303, 8194, 8246, 12357, 8219,
    8222, 12318, 8195, 8237, 12319, 16388, 8196, 16390] = true) :=
  ⟨by decide +kernel⟩

private def block2447 : PLift (checkBlock 2447 [
    12340, 12294, 8194, 8195, 8196, 12292, 8198, 12294, 16399, 8201, 8195, 12307, 16394, 8211, 12291, 12295,
    8214, 12294, 16390, 8196, 16453, 12298, 8199, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block2471 : PLift (checkBlock 2471 [
    16396, 8207, 8194, 8198, 8196, 12294, 8195, 8196, 16399, 16388, 8211, 12298, 8213, 16388, 12291, 12295,
    8232, 16399, 16400, 8195, 12291, 16393, 8196, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block2495 : PLift (checkBlock 2495 [
    12295, 8201, 12402, 12298, 8195, 16396, 16394, 8207, 12294, 12322, 16388, 12294, 12292, 8196, 12297, 8194,
    8195, 12297, 8201, 8199, 12300, 12295, 12291, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block2519 : PLift (checkBlock 2519 [
    12304, 8216, 16396, 12295, 12297, 12297, 16399, 8216, 12307, 8207, 12303, 16399, 8216, 8202, 12292, 8198,
    12300, 16396, 12292, 8198, 12294, 16390, 8201, 12307] = true) :=
  ⟨by decide +kernel⟩

private def block2543 : PLift (checkBlock 2543 [
    12298, 8195, 8194, 8195, 12291, 12303, 12295, 8199, 12295, 8222, 12294, 8194, 8194, 16406, 12298, 8194,
    8198, 12291, 16391, 16388, 12294, 8194, 8201, 12294] = true) :=
  ⟨by decide +kernel⟩

private def block2567 : PLift (checkBlock 2567 [
    8237, 16388, 12297, 16396, 8211, 12297, 12304, 8213, 12310, 12304, 16418, 12324, 12304, 8196, 16420, 8222,
    8196, 12295, 16388, 8216, 12295, 8204, 8202, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2591 : PLift (checkBlock 2591 [
    8207, 12300, 16396, 8194, 8195, 12291, 16403, 8214, 8194, 8195, 8196, 12330, 12298, 12294, 12300, 8201,
    8207, 12294, 8213, 8195, 12291, 8207, 8213, 12300] = true) :=
  ⟨by decide +kernel⟩

private def block2615 : PLift (checkBlock 2615 [
    16396, 16391, 12318, 16393, 8214, 12291, 8195, 12291, 12309, 16390, 8196, 16420, 12295, 8199, 16390, 12298,
    8202, 12312, 8204, 8207, 12325, 12304, 12345, 12307] = true) :=
  ⟨by decide +kernel⟩

private def block2639 : PLift (checkBlock 2639 [
    16388, 16406, 12295, 8195, 8202, 12310, 12325, 8196, 12295, 16391, 8282, 12295, 12295, 12297, 8194, 8204,
    12291, 16396, 12343, 8232, 12292, 8195, 12294, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block2663 : PLift (checkBlock 2663 [
    8198, 12312, 12295, 8216, 8262, 12379, 8207, 8219, 16396, 8195, 8208, 12292, 8198, 8247, 12325, 8194,
    12315, 8194, 16394, 16448, 12292, 8198, 8201, 12304] = true) :=
  ⟨by decide +kernel⟩

private def block2687 : PLift (checkBlock 2687 [
    12310, 8204, 12322, 8213, 12309, 12303, 8216, 8208, 12325, 16400, 12291, 12328, 8195, 8196, 12295, 8195,
    8196, 8194, 16394, 12300, 12298, 16388, 12297, 16396] = true) :=
  ⟨by decide +kernel⟩

private def block2711 : PLift (checkBlock 2711 [
    8207, 8202, 12298, 8195, 12291, 12291, 8207, 16388, 12295, 8194, 8202, 16393, 8194, 8198, 8194, 16390,
    12303, 12294, 8194, 8198, 12295, 12307, 12297, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block2735 : PLift (checkBlock 2735 [
    8234, 16391, 12315, 8207, 8208, 12325, 8195, 12375, 8194, 16399, 8199, 12309, 16408, 16388, 12294, 16388,
    8201, 12295, 8201, 8204, 12300, 12319, 8195, 8194] = true) :=
  ⟨by decide +kernel⟩

private def block2759 : PLift (checkBlock 2759 [
    12292, 8198, 16390, 12328, 8202, 8194, 8195, 8196, 12291, 8194, 8199, 12315, 8195, 12291, 12292, 8198,
    8199, 16396, 12343, 12309, 16393, 16399, 12300, 12363] = true) :=
  ⟨by decide +kernel⟩

private def block2783 : PLift (checkBlock 2783 [
    8213, 8195, 12291, 8216, 12378, 12294, 8194, 8201, 12291, 12298, 16388, 12300, 12295, 8207, 12295, 16391,
    12297, 8194, 16390, 8207, 12292, 8198, 8204, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block2807 : PLift (checkBlock 2807 [
    12307, 8211, 12298, 8204, 8222, 12310, 8207, 12303, 16399, 12310, 8222, 12307, 8213, 16388, 12310, 12328,
    8228, 12297, 8194, 8195, 12291, 8198, 16388, 12328] = true) :=
  ⟨by decide +kernel⟩

private def block2831 : PLift (checkBlock 2831 [
    8195, 8195, 12294, 8194, 8196, 12294, 16388, 8201, 8194, 8195, 8201, 12297, 8213, 8199, 12295, 8201,
    12297, 12298, 12292, 8198, 12315, 12292, 8198, 12309] = true) :=
  ⟨by decide +kernel⟩

private def block2855 : PLift (checkBlock 2855 [
    8194, 8195, 12300, 16391, 8204, 16393, 16411, 12291, 8194, 8198, 12291, 16390, 12307, 8199, 12295, 8204,
    8226, 12298, 8216, 12300, 12318, 8207, 16388, 12292] = true) :=
  ⟨by decide +kernel⟩

private def block2879 : PLift (checkBlock 2879 [
    8198, 8195, 12291, 12295, 8201, 12297, 12295, 16394, 12300, 8207, 8204, 12333, 12304, 16403, 12322, 12304,
    8195, 12309, 8195, 8196, 12315, 8194, 16391, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2903 : PLift (checkBlock 2903 [
    8237, 16388, 16393, 12295, 12300, 12292, 8195, 8244, 12300, 8195, 8196, 12292, 8198, 12294, 12312, 8194,
    16388, 12330, 12310, 8237, 12312, 12295, 8223, 16399] = true) :=
  ⟨by decide +kernel⟩

private def block2927 : PLift (checkBlock 2927 [
    12292, 8196, 8194, 8195, 8195, 12291, 8194, 8198, 8194, 8195, 12291, 12297, 12295, 8199, 12300, 12292,
    8198, 16390, 8195, 8195, 12291, 12292, 8198, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block2951 : PLift (checkBlock 2951 [
    8237, 12297, 12304, 12298, 8289, 16396, 8195, 8199, 16390, 16388, 8202, 12295, 8204, 12297, 12315, 8216,
    8195, 16399, 16400, 8208, 16411, 16388, 12294, 16390] = true) :=
  ⟨by decide +kernel⟩

private def block2975 : PLift (checkBlock 2975 [
    8201, 12309, 12298, 8204, 12300, 12295, 16391, 8202, 16399, 8204, 8211, 12294, 16418, 8201, 12297, 8276,
    16394, 12307, 16403, 12309, 12303, 8216, 8262, 12342] = true) :=
  ⟨by decide +kernel⟩

private def block2999 : PLift (checkBlock 2999 [
    8219, 8196] = true) :=
  ⟨by decide +kernel⟩

theorem solve : OMA.R_OeisA229969_conjecture_3a_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases h2015 : n < 2015
  ·
    by_cases h1511 : n < 1511
    ·
      by_cases h1247 : n < 1247
      ·
        by_cases h1127 : n < 1127
        ·
          by_cases h1055 : n < 1055
          ·
            by_cases h1031 : n < 1031
            ·
              have hc := useBlock block1007.down (n - 1007) (by change n - 1007 < 24; omega)
              rwa [show 1007 + (n - 1007) = n by omega] at hc
            ·
              have hc := useBlock block1031.down (n - 1031) (by change n - 1031 < 24; omega)
              rwa [show 1031 + (n - 1031) = n by omega] at hc
          ·
            by_cases h1079 : n < 1079
            ·
              have hc := useBlock block1055.down (n - 1055) (by change n - 1055 < 24; omega)
              rwa [show 1055 + (n - 1055) = n by omega] at hc
            ·
              by_cases h1103 : n < 1103
              ·
                have hc := useBlock block1079.down (n - 1079) (by change n - 1079 < 24; omega)
                rwa [show 1079 + (n - 1079) = n by omega] at hc
              ·
                have hc := useBlock block1103.down (n - 1103) (by change n - 1103 < 24; omega)
                rwa [show 1103 + (n - 1103) = n by omega] at hc
        ·
          by_cases h1175 : n < 1175
          ·
            by_cases h1151 : n < 1151
            ·
              have hc := useBlock block1127.down (n - 1127) (by change n - 1127 < 24; omega)
              rwa [show 1127 + (n - 1127) = n by omega] at hc
            ·
              have hc := useBlock block1151.down (n - 1151) (by change n - 1151 < 24; omega)
              rwa [show 1151 + (n - 1151) = n by omega] at hc
          ·
            by_cases h1199 : n < 1199
            ·
              have hc := useBlock block1175.down (n - 1175) (by change n - 1175 < 24; omega)
              rwa [show 1175 + (n - 1175) = n by omega] at hc
            ·
              by_cases h1223 : n < 1223
              ·
                have hc := useBlock block1199.down (n - 1199) (by change n - 1199 < 24; omega)
                rwa [show 1199 + (n - 1199) = n by omega] at hc
              ·
                have hc := useBlock block1223.down (n - 1223) (by change n - 1223 < 24; omega)
                rwa [show 1223 + (n - 1223) = n by omega] at hc
      ·
        by_cases h1367 : n < 1367
        ·
          by_cases h1295 : n < 1295
          ·
            by_cases h1271 : n < 1271
            ·
              have hc := useBlock block1247.down (n - 1247) (by change n - 1247 < 24; omega)
              rwa [show 1247 + (n - 1247) = n by omega] at hc
            ·
              have hc := useBlock block1271.down (n - 1271) (by change n - 1271 < 24; omega)
              rwa [show 1271 + (n - 1271) = n by omega] at hc
          ·
            by_cases h1319 : n < 1319
            ·
              have hc := useBlock block1295.down (n - 1295) (by change n - 1295 < 24; omega)
              rwa [show 1295 + (n - 1295) = n by omega] at hc
            ·
              by_cases h1343 : n < 1343
              ·
                have hc := useBlock block1319.down (n - 1319) (by change n - 1319 < 24; omega)
                rwa [show 1319 + (n - 1319) = n by omega] at hc
              ·
                have hc := useBlock block1343.down (n - 1343) (by change n - 1343 < 24; omega)
                rwa [show 1343 + (n - 1343) = n by omega] at hc
        ·
          by_cases h1439 : n < 1439
          ·
            by_cases h1391 : n < 1391
            ·
              have hc := useBlock block1367.down (n - 1367) (by change n - 1367 < 24; omega)
              rwa [show 1367 + (n - 1367) = n by omega] at hc
            ·
              by_cases h1415 : n < 1415
              ·
                have hc := useBlock block1391.down (n - 1391) (by change n - 1391 < 24; omega)
                rwa [show 1391 + (n - 1391) = n by omega] at hc
              ·
                have hc := useBlock block1415.down (n - 1415) (by change n - 1415 < 24; omega)
                rwa [show 1415 + (n - 1415) = n by omega] at hc
          ·
            by_cases h1463 : n < 1463
            ·
              have hc := useBlock block1439.down (n - 1439) (by change n - 1439 < 24; omega)
              rwa [show 1439 + (n - 1439) = n by omega] at hc
            ·
              by_cases h1487 : n < 1487
              ·
                have hc := useBlock block1463.down (n - 1463) (by change n - 1463 < 24; omega)
                rwa [show 1463 + (n - 1463) = n by omega] at hc
              ·
                have hc := useBlock block1487.down (n - 1487) (by change n - 1487 < 24; omega)
                rwa [show 1487 + (n - 1487) = n by omega] at hc
    ·
      by_cases h1751 : n < 1751
      ·
        by_cases h1631 : n < 1631
        ·
          by_cases h1559 : n < 1559
          ·
            by_cases h1535 : n < 1535
            ·
              have hc := useBlock block1511.down (n - 1511) (by change n - 1511 < 24; omega)
              rwa [show 1511 + (n - 1511) = n by omega] at hc
            ·
              have hc := useBlock block1535.down (n - 1535) (by change n - 1535 < 24; omega)
              rwa [show 1535 + (n - 1535) = n by omega] at hc
          ·
            by_cases h1583 : n < 1583
            ·
              have hc := useBlock block1559.down (n - 1559) (by change n - 1559 < 24; omega)
              rwa [show 1559 + (n - 1559) = n by omega] at hc
            ·
              by_cases h1607 : n < 1607
              ·
                have hc := useBlock block1583.down (n - 1583) (by change n - 1583 < 24; omega)
                rwa [show 1583 + (n - 1583) = n by omega] at hc
              ·
                have hc := useBlock block1607.down (n - 1607) (by change n - 1607 < 24; omega)
                rwa [show 1607 + (n - 1607) = n by omega] at hc
        ·
          by_cases h1679 : n < 1679
          ·
            by_cases h1655 : n < 1655
            ·
              have hc := useBlock block1631.down (n - 1631) (by change n - 1631 < 24; omega)
              rwa [show 1631 + (n - 1631) = n by omega] at hc
            ·
              have hc := useBlock block1655.down (n - 1655) (by change n - 1655 < 24; omega)
              rwa [show 1655 + (n - 1655) = n by omega] at hc
          ·
            by_cases h1703 : n < 1703
            ·
              have hc := useBlock block1679.down (n - 1679) (by change n - 1679 < 24; omega)
              rwa [show 1679 + (n - 1679) = n by omega] at hc
            ·
              by_cases h1727 : n < 1727
              ·
                have hc := useBlock block1703.down (n - 1703) (by change n - 1703 < 24; omega)
                rwa [show 1703 + (n - 1703) = n by omega] at hc
              ·
                have hc := useBlock block1727.down (n - 1727) (by change n - 1727 < 24; omega)
                rwa [show 1727 + (n - 1727) = n by omega] at hc
      ·
        by_cases h1871 : n < 1871
        ·
          by_cases h1799 : n < 1799
          ·
            by_cases h1775 : n < 1775
            ·
              have hc := useBlock block1751.down (n - 1751) (by change n - 1751 < 24; omega)
              rwa [show 1751 + (n - 1751) = n by omega] at hc
            ·
              have hc := useBlock block1775.down (n - 1775) (by change n - 1775 < 24; omega)
              rwa [show 1775 + (n - 1775) = n by omega] at hc
          ·
            by_cases h1823 : n < 1823
            ·
              have hc := useBlock block1799.down (n - 1799) (by change n - 1799 < 24; omega)
              rwa [show 1799 + (n - 1799) = n by omega] at hc
            ·
              by_cases h1847 : n < 1847
              ·
                have hc := useBlock block1823.down (n - 1823) (by change n - 1823 < 24; omega)
                rwa [show 1823 + (n - 1823) = n by omega] at hc
              ·
                have hc := useBlock block1847.down (n - 1847) (by change n - 1847 < 24; omega)
                rwa [show 1847 + (n - 1847) = n by omega] at hc
        ·
          by_cases h1943 : n < 1943
          ·
            by_cases h1895 : n < 1895
            ·
              have hc := useBlock block1871.down (n - 1871) (by change n - 1871 < 24; omega)
              rwa [show 1871 + (n - 1871) = n by omega] at hc
            ·
              by_cases h1919 : n < 1919
              ·
                have hc := useBlock block1895.down (n - 1895) (by change n - 1895 < 24; omega)
                rwa [show 1895 + (n - 1895) = n by omega] at hc
              ·
                have hc := useBlock block1919.down (n - 1919) (by change n - 1919 < 24; omega)
                rwa [show 1919 + (n - 1919) = n by omega] at hc
          ·
            by_cases h1967 : n < 1967
            ·
              have hc := useBlock block1943.down (n - 1943) (by change n - 1943 < 24; omega)
              rwa [show 1943 + (n - 1943) = n by omega] at hc
            ·
              by_cases h1991 : n < 1991
              ·
                have hc := useBlock block1967.down (n - 1967) (by change n - 1967 < 24; omega)
                rwa [show 1967 + (n - 1967) = n by omega] at hc
              ·
                have hc := useBlock block1991.down (n - 1991) (by change n - 1991 < 24; omega)
                rwa [show 1991 + (n - 1991) = n by omega] at hc
  ·
    by_cases h2519 : n < 2519
    ·
      by_cases h2255 : n < 2255
      ·
        by_cases h2135 : n < 2135
        ·
          by_cases h2063 : n < 2063
          ·
            by_cases h2039 : n < 2039
            ·
              have hc := useBlock block2015.down (n - 2015) (by change n - 2015 < 24; omega)
              rwa [show 2015 + (n - 2015) = n by omega] at hc
            ·
              have hc := useBlock block2039.down (n - 2039) (by change n - 2039 < 24; omega)
              rwa [show 2039 + (n - 2039) = n by omega] at hc
          ·
            by_cases h2087 : n < 2087
            ·
              have hc := useBlock block2063.down (n - 2063) (by change n - 2063 < 24; omega)
              rwa [show 2063 + (n - 2063) = n by omega] at hc
            ·
              by_cases h2111 : n < 2111
              ·
                have hc := useBlock block2087.down (n - 2087) (by change n - 2087 < 24; omega)
                rwa [show 2087 + (n - 2087) = n by omega] at hc
              ·
                have hc := useBlock block2111.down (n - 2111) (by change n - 2111 < 24; omega)
                rwa [show 2111 + (n - 2111) = n by omega] at hc
        ·
          by_cases h2183 : n < 2183
          ·
            by_cases h2159 : n < 2159
            ·
              have hc := useBlock block2135.down (n - 2135) (by change n - 2135 < 24; omega)
              rwa [show 2135 + (n - 2135) = n by omega] at hc
            ·
              have hc := useBlock block2159.down (n - 2159) (by change n - 2159 < 24; omega)
              rwa [show 2159 + (n - 2159) = n by omega] at hc
          ·
            by_cases h2207 : n < 2207
            ·
              have hc := useBlock block2183.down (n - 2183) (by change n - 2183 < 24; omega)
              rwa [show 2183 + (n - 2183) = n by omega] at hc
            ·
              by_cases h2231 : n < 2231
              ·
                have hc := useBlock block2207.down (n - 2207) (by change n - 2207 < 24; omega)
                rwa [show 2207 + (n - 2207) = n by omega] at hc
              ·
                have hc := useBlock block2231.down (n - 2231) (by change n - 2231 < 24; omega)
                rwa [show 2231 + (n - 2231) = n by omega] at hc
      ·
        by_cases h2375 : n < 2375
        ·
          by_cases h2303 : n < 2303
          ·
            by_cases h2279 : n < 2279
            ·
              have hc := useBlock block2255.down (n - 2255) (by change n - 2255 < 24; omega)
              rwa [show 2255 + (n - 2255) = n by omega] at hc
            ·
              have hc := useBlock block2279.down (n - 2279) (by change n - 2279 < 24; omega)
              rwa [show 2279 + (n - 2279) = n by omega] at hc
          ·
            by_cases h2327 : n < 2327
            ·
              have hc := useBlock block2303.down (n - 2303) (by change n - 2303 < 24; omega)
              rwa [show 2303 + (n - 2303) = n by omega] at hc
            ·
              by_cases h2351 : n < 2351
              ·
                have hc := useBlock block2327.down (n - 2327) (by change n - 2327 < 24; omega)
                rwa [show 2327 + (n - 2327) = n by omega] at hc
              ·
                have hc := useBlock block2351.down (n - 2351) (by change n - 2351 < 24; omega)
                rwa [show 2351 + (n - 2351) = n by omega] at hc
        ·
          by_cases h2447 : n < 2447
          ·
            by_cases h2399 : n < 2399
            ·
              have hc := useBlock block2375.down (n - 2375) (by change n - 2375 < 24; omega)
              rwa [show 2375 + (n - 2375) = n by omega] at hc
            ·
              by_cases h2423 : n < 2423
              ·
                have hc := useBlock block2399.down (n - 2399) (by change n - 2399 < 24; omega)
                rwa [show 2399 + (n - 2399) = n by omega] at hc
              ·
                have hc := useBlock block2423.down (n - 2423) (by change n - 2423 < 24; omega)
                rwa [show 2423 + (n - 2423) = n by omega] at hc
          ·
            by_cases h2471 : n < 2471
            ·
              have hc := useBlock block2447.down (n - 2447) (by change n - 2447 < 24; omega)
              rwa [show 2447 + (n - 2447) = n by omega] at hc
            ·
              by_cases h2495 : n < 2495
              ·
                have hc := useBlock block2471.down (n - 2471) (by change n - 2471 < 24; omega)
                rwa [show 2471 + (n - 2471) = n by omega] at hc
              ·
                have hc := useBlock block2495.down (n - 2495) (by change n - 2495 < 24; omega)
                rwa [show 2495 + (n - 2495) = n by omega] at hc
    ·
      by_cases h2759 : n < 2759
      ·
        by_cases h2639 : n < 2639
        ·
          by_cases h2567 : n < 2567
          ·
            by_cases h2543 : n < 2543
            ·
              have hc := useBlock block2519.down (n - 2519) (by change n - 2519 < 24; omega)
              rwa [show 2519 + (n - 2519) = n by omega] at hc
            ·
              have hc := useBlock block2543.down (n - 2543) (by change n - 2543 < 24; omega)
              rwa [show 2543 + (n - 2543) = n by omega] at hc
          ·
            by_cases h2591 : n < 2591
            ·
              have hc := useBlock block2567.down (n - 2567) (by change n - 2567 < 24; omega)
              rwa [show 2567 + (n - 2567) = n by omega] at hc
            ·
              by_cases h2615 : n < 2615
              ·
                have hc := useBlock block2591.down (n - 2591) (by change n - 2591 < 24; omega)
                rwa [show 2591 + (n - 2591) = n by omega] at hc
              ·
                have hc := useBlock block2615.down (n - 2615) (by change n - 2615 < 24; omega)
                rwa [show 2615 + (n - 2615) = n by omega] at hc
        ·
          by_cases h2687 : n < 2687
          ·
            by_cases h2663 : n < 2663
            ·
              have hc := useBlock block2639.down (n - 2639) (by change n - 2639 < 24; omega)
              rwa [show 2639 + (n - 2639) = n by omega] at hc
            ·
              have hc := useBlock block2663.down (n - 2663) (by change n - 2663 < 24; omega)
              rwa [show 2663 + (n - 2663) = n by omega] at hc
          ·
            by_cases h2711 : n < 2711
            ·
              have hc := useBlock block2687.down (n - 2687) (by change n - 2687 < 24; omega)
              rwa [show 2687 + (n - 2687) = n by omega] at hc
            ·
              by_cases h2735 : n < 2735
              ·
                have hc := useBlock block2711.down (n - 2711) (by change n - 2711 < 24; omega)
                rwa [show 2711 + (n - 2711) = n by omega] at hc
              ·
                have hc := useBlock block2735.down (n - 2735) (by change n - 2735 < 24; omega)
                rwa [show 2735 + (n - 2735) = n by omega] at hc
      ·
        by_cases h2879 : n < 2879
        ·
          by_cases h2807 : n < 2807
          ·
            by_cases h2783 : n < 2783
            ·
              have hc := useBlock block2759.down (n - 2759) (by change n - 2759 < 24; omega)
              rwa [show 2759 + (n - 2759) = n by omega] at hc
            ·
              have hc := useBlock block2783.down (n - 2783) (by change n - 2783 < 24; omega)
              rwa [show 2783 + (n - 2783) = n by omega] at hc
          ·
            by_cases h2831 : n < 2831
            ·
              have hc := useBlock block2807.down (n - 2807) (by change n - 2807 < 24; omega)
              rwa [show 2807 + (n - 2807) = n by omega] at hc
            ·
              by_cases h2855 : n < 2855
              ·
                have hc := useBlock block2831.down (n - 2831) (by change n - 2831 < 24; omega)
                rwa [show 2831 + (n - 2831) = n by omega] at hc
              ·
                have hc := useBlock block2855.down (n - 2855) (by change n - 2855 < 24; omega)
                rwa [show 2855 + (n - 2855) = n by omega] at hc
        ·
          by_cases h2951 : n < 2951
          ·
            by_cases h2903 : n < 2903
            ·
              have hc := useBlock block2879.down (n - 2879) (by change n - 2879 < 24; omega)
              rwa [show 2879 + (n - 2879) = n by omega] at hc
            ·
              by_cases h2927 : n < 2927
              ·
                have hc := useBlock block2903.down (n - 2903) (by change n - 2903 < 24; omega)
                rwa [show 2903 + (n - 2903) = n by omega] at hc
              ·
                have hc := useBlock block2927.down (n - 2927) (by change n - 2927 < 24; omega)
                rwa [show 2927 + (n - 2927) = n by omega] at hc
          ·
            by_cases h2975 : n < 2975
            ·
              have hc := useBlock block2951.down (n - 2951) (by change n - 2951 < 24; omega)
              rwa [show 2951 + (n - 2951) = n by omega] at hc
            ·
              by_cases h2999 : n < 2999
              ·
                have hc := useBlock block2975.down (n - 2975) (by change n - 2975 < 24; omega)
                rwa [show 2975 + (n - 2975) = n by omega] at hc
              ·
                have hc := useBlock block2999.down (n - 2999) (by change n - 2999 < 2; omega)
                rwa [show 2999 + (n - 2999) = n by omega] at hc

end OMA.A229969_3AWindow

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3a_R1_H2_R1.H1 :=
  OMA.A229969_3AWindow.solve
