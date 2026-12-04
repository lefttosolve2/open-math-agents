import OMAReductions.R_OeisA229969_conjecture_2_R1_H2_R1

namespace OMA.A229969_2Window

-- The product excludes every possible least prime factor of a composite.
private def smallDivisorProduct : ℕ := 0xcab207415edf1127cf6224f3a4ca04cc074c60a2ec84584a9bdd15f59939f8452eca530c144bef466aaebe405a815d07218d70bdfab3a1f9026394557909aa83933281c0b0ef6864cc2677e5ae7302ac97d174db5254d2b33363c5e90717f90522979dc8339efeb7bd7720288ae9b7d211027317cf5ed7ec75f0540f1531eb1fdccdd0009fded9bccd9cbfc1bc3b5814ce0c0eff4359a910154d0b06ac7887ec9384c973ccc5150b4d71e29427715452599594b8523cdb17595da2d2a517407c68cebc474384c30213439a0cca5e202a2b7d6fa500c80817facf06a56724cc1e8a5eee6fa95bceb1b8a11e4519f59657f11d2aae01db63f8b3509778baa82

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

private def covered1410 : PLift (checkDivisors 1410 51 = true) :=
  ⟨by decide +kernel⟩

private theorem cover {n : ℕ} (hlo : 1 < n) (hhi : n ≤ 1460) :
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
  exact useDivisors covered1410.down (by omega) (by omega)

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 1460 then decide p.Prime else decide (p ≤ 2134417 ∧ p.gcd smallDivisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hle : p.minFac ≤ 1460 := by
      by_contra! hh
      have hhpow : 1461 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at hhpow
      omega
    have hfac : 1 < p.minFac := (Nat.minFac_prime (show p ≠ 1 by omega)).one_lt
    have hc := cover hfac hle
    have hd : p.minFac.gcd smallDivisorProduct ∣ p.gcd smallDivisorProduct :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd _)) (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hd
    exact (ne_of_gt hc) (Nat.dvd_one.mp hd)

private def Claim (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
    (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y - 1).Prime ∧
    (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime

private def check (n q : ℕ) : Bool :=
  let x := q / 4096
  let y := q % 4096
  let z := n - (x + y)
  decide (0 < y ∧ 0 < z ∧ x + y + z = n ∧ x ∈ ({3, 4, 6, 10, 15} : Finset ℕ)) &&
    primeCheck (2 * y - 1) && primeCheck (2 * z - 1) &&
    primeCheck (2 * x * y - 1) && primeCheck (2 * x * z - 1) && primeCheck (2 * y * z - 1)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hy, hz, hsum, hx⟩, hyp⟩, hzp⟩, hxyp⟩, hxzp⟩, hyzp⟩ := h
  exact ⟨_, _, _, hy, hz, hsum, hx, primeSound hyp, primeSound hzp,
    primeSound hxyp, primeSound hxzp, primeSound hyzp⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records one witness. Keeping the certificates in definitions checks them serially.

private def block1007 : PLift (checkBlock 1007 [
    12290, 12291, 24585, 12328, 24582, 12307, 16403, 24585, 12291, 16460, 24612, 24582, 24583, 12303, 12291, 16388,
    12318, 61455, 41030, 24597, 16393, 24578, 61509, 12300] = true) :=
  ⟨by decide +kernel⟩

private def block1031 : PLift (checkBlock 1031 [
    16475, 24582, 12303, 24598, 61494, 24652, 12307, 24633, 24582, 40970, 16520, 61452, 16429, 41060, 61455, 61456,
    24597, 24591, 40967, 12291, 12291, 40970, 24582, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1055 : PLift (checkBlock 1055 [
    12295, 12291, 24582, 24583, 61530, 12295, 61471, 12297, 24591, 16388, 40970, 16390, 12307, 24582, 24583, 12290,
    12291, 61455, 61456, 16388, 12310, 16390, 40970, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1079 : PLift (checkBlock 1079 [
    24583, 16394, 24595, 12352, 40967, 61467, 16475, 40970, 24612, 40972, 16388, 24583, 40970, 12375, 40972, 16393,
    40979, 61506, 40981, 16388, 61455, 40979, 16400, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block1103 : PLift (checkBlock 1103 [
    61456, 16394, 61449, 24667, 40967, 61452, 41039, 40970, 61455, 16388, 61536, 61462, 61459, 24735, 12337, 16394,
    16388, 24613, 16390, 40970, 24582, 16393, 16439, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1127 : PLift (checkBlock 1127 [
    16388, 41012, 61477, 12295, 40991, 24591, 16568, 16388, 12300, 40996, 12447, 12303, 24598, 12291, 61455, 24646,
    61662, 16405, 12310, 12297, 24582, 24583, 16388, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1151 : PLift (checkBlock 1151 [
    12292, 16388, 24582, 24583, 40970, 41035, 40970, 61449, 24582, 24583, 12402, 12303, 16388, 61455, 16390, 61471,
    24582, 16393, 16394, 24585, 24606, 24631, 12291, 40969] = true) :=
  ⟨by decide +kernel⟩

private def block1175 : PLift (checkBlock 1175 [
    12290, 12291, 40990, 16403, 61449, 12291, 12292, 16388, 24582, 16390, 61455, 24582, 16388, 12303, 40969, 40970,
    61650, 16393, 61442, 61449, 12310, 24592, 16388, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1199 : PLift (checkBlock 1199 [
    16405, 61455, 61455, 16393, 40967, 24582, 40969, 40970, 12300, 40967, 16400, 12303, 40970, 40967, 24591, 16405,
    12291, 40996, 61442, 40982, 61452, 61474, 61455, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1223 : PLift (checkBlock 1223 [
    16414, 24582, 61474, 24625, 12303, 16429, 16388, 61455, 24582, 16388, 61581, 16393, 16394, 61506, 16393, 16388,
    40970, 16390, 40970, 16388, 40972, 40982, 12291, 24597] = true) :=
  ⟨by decide +kernel⟩

private def block1247 : PLift (checkBlock 1247 [
    61442, 61452, 24582, 24583, 24582, 24592, 40984, 61509, 16405, 41011, 24597, 24616, 16405, 61455, 61456, 16418,
    61539, 61455, 40996, 41171, 40996, 16418, 41024, 12363] = true) :=
  ⟨by decide +kernel⟩

private def block1271 : PLift (checkBlock 1271 [
    41026, 16418, 24582, 41012, 61509, 24585, 12388, 16388, 61474, 12290, 12291, 61477, 24578, 24582, 12291, 24595,
    24582, 16513, 40967, 16400, 12297, 12298, 16403, 24625] = true) :=
  ⟨by decide +kernel⟩

private def block1295 : PLift (checkBlock 1295 [
    40984, 12447, 12307, 40969, 40970, 24595, 40990, 24597, 24598, 40982, 61596, 12352, 40967, 24582, 24583, 40970,
    12291, 24652, 40967, 24612, 12291, 40970, 40970, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1319 : PLift (checkBlock 1319 [
    16388, 12300, 16390, 40967, 12291, 24583, 40970, 12402, 40972, 41059, 24582, 12298, 12307, 12300, 61587, 41012,
    12303, 24582, 16388, 16388, 24585, 16390, 12387, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1343 : PLift (checkBlock 1343 [
    40969, 16388, 24591, 40991, 16388, 61449, 16390, 12330, 12291, 12290, 12291, 24582, 24583, 24582, 24582, 16388,
    40967, 12291, 12292, 16388, 40996, 16388, 12333, 12297] = true) :=
  ⟨by decide +kernel⟩

private def block1367 : PLift (checkBlock 1367 [
    16393, 16418, 16393, 24595, 24630, 24582, 40979, 16418, 24708, 16400, 12387, 61464, 24578, 61455, 16405, 12358,
    24582, 24735, 40970, 24585, 61455, 16414, 16439, 16414] = true) :=
  ⟨by decide +kernel⟩

private def block1391 : PLift (checkBlock 1391 [
    24616, 16388, 24618, 16390, 61455, 24582, 40970, 16439, 61459, 24631, 12291, 12292, 16388, 61464, 24591, 40991,
    61467, 61494, 40970, 12300, 24582, 16408, 24582, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1415 : PLift (checkBlock 1415 [
    40969, 40970, 40990, 16388, 61455, 24591, 40970, 61452, 12291, 24595, 12291, 12292, 16388, 16538, 16390, 16400,
    24582, 16393, 61459, 24585, 12291, 24787, 12303, 16408] = true) :=
  ⟨by decide +kernel⟩

private def block1439 : PLift (checkBlock 1439 [
    16388, 24591, 61456, 12298, 61449, 40972, 16394, 61506, 61455, 16388, 40970, 12291, 12292, 16388, 16393, 16390,
    12291, 24582, 12298, 16394, 16408, 40979, 24582, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1463 : PLift (checkBlock 1463 [
    61471, 40970, 12291, 41345, 12333, 16408, 40970, 12291, 12297, 12298, 12363, 61455, 12290, 12291, 61471, 40969,
    40970, 24631, 12307, 12297, 12291, 24715, 12300, 61456] = true) :=
  ⟨by decide +kernel⟩

private def block1487 : PLift (checkBlock 1487 [
    16388, 40979, 16390, 24578, 24582, 40972, 16429, 16388, 24583, 12337, 61467, 61506, 40990, 61530, 24652, 61442,
    16499, 61474, 41024, 12291, 16408, 41114, 16388, 24631] = true) :=
  ⟨by decide +kernel⟩

private def block1511 : PLift (checkBlock 1511 [
    40991, 61482, 16474, 16393, 12300, 12291, 12457, 24606, 61527, 24578, 24612, 24582, 24583, 24582, 24585, 40970,
    24696, 16429, 16408, 61449, 41011, 41012, 24582, 24592] = true) :=
  ⟨by decide +kernel⟩

private def block1535 : PLift (checkBlock 1535 [
    16414, 61455, 24597, 16499, 61509, 12291, 24667, 61482, 24582, 24583, 61464, 12291, 40991, 12333, 61455, 12295,
    24672, 61471, 24592, 24582, 24583, 24787, 24582, 12303] = true) :=
  ⟨by decide +kernel⟩

private def block1559 : PLift (checkBlock 1559 [
    40967, 24585, 61576, 40970, 24732, 24652, 12310, 24591, 41011, 16388, 16388, 16390, 16390, 24582, 24582, 16393,
    12291, 24585, 61462, 16628, 24618, 40969, 40970, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block1583 : PLift (checkBlock 1583 [
    40972, 61464, 61449, 61471, 24597, 12291, 40970, 24618, 61455, 16388, 40982, 41002, 12340, 16475, 12300, 40979,
    61539, 12303, 16550, 40967, 61509, 24613, 40970, 24616] = true) :=
  ⟨by decide +kernel⟩

private def block1607 : PLift (checkBlock 1607 [
    40972, 40997, 61452, 12550, 12291, 61455, 61477, 24702, 12295, 40981, 24582, 24583, 40984, 24645, 12291, 12292,
    16388, 61455, 16390, 40991, 24582, 12298, 16394, 12310] = true) :=
  ⟨by decide +kernel⟩

private def block1631 : PLift (checkBlock 1631 [
    24982, 24597, 12303, 16388, 40970, 24591, 24592, 41192, 61482, 16405, 16460, 24582, 24598, 16463, 24585, 61456,
    40982, 12328, 40970, 41039, 24616, 61462, 61452, 61452] = true) :=
  ⟨by decide +kernel⟩

private def block1655 : PLift (checkBlock 1655 [
    16474, 40970, 61455, 24598, 61455, 12291, 61471, 61896, 12291, 61474, 61635, 24631, 12295, 40982, 41077, 40970,
    41060, 24582, 24578, 16388, 24585, 16390, 24582, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1679 : PLift (checkBlock 1679 [
    40969, 40970, 61455, 40972, 40997, 24582, 12290, 12291, 24592, 61462, 40979, 40990, 40991, 24597, 12298, 16388,
    41030, 16390, 40997, 24582, 24583, 12290, 12291, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block1703 : PLift (checkBlock 1703 [
    40972, 16388, 12408, 16400, 12297, 24592, 40972, 12291, 24595, 61442, 12303, 24612, 24578, 12297, 41161, 40981,
    24582, 40990, 41011, 24606, 12291, 61477, 61455, 24847] = true) :=
  ⟨by decide +kernel⟩

private def block1727 : PLift (checkBlock 1727 [
    24631, 40991, 24592, 41030, 61530, 12363, 16388, 24597, 24633, 41026, 16388, 12291, 16390, 24645, 24582, 12295,
    16388, 24585, 40970, 24582, 40972, 61522, 41012, 24591] = true) :=
  ⟨by decide +kernel⟩

private def block1751 : PLift (checkBlock 1751 [
    24655, 24591, 61449, 16388, 61455, 12291, 12292, 16388, 61455, 12295, 61455, 24667, 40967, 61464, 12300, 40970,
    16388, 40972, 16390, 12375, 12291, 12307, 12291, 24658] = true) :=
  ⟨by decide +kernel⟩

private def block1775 : PLift (checkBlock 1775 [
    12295, 61455, 24582, 16388, 24828, 24585, 41116, 12300, 16393, 40970, 16499, 24597, 40970, 40967, 40972, 12310,
    24582, 12310, 61459, 61455, 41095, 16615, 16418, 61464] = true) :=
  ⟨by decide +kernel⟩

private def block1799 : PLift (checkBlock 1799 [
    16388, 12318, 16390, 12290, 12291, 24582, 24578, 24585, 40990, 61474, 24582, 61471, 24616, 16388, 24591, 16390,
    12291, 24582, 12337, 12423, 24582, 61474, 12297, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block1823 : PLift (checkBlock 1823 [
    41002, 16400, 24616, 24592, 16388, 61482, 16405, 12435, 24597, 12352, 40967, 24582, 40969, 12291, 12292, 16388,
    61455, 61506, 24646, 12297, 16393, 16394, 12333, 24612] = true) :=
  ⟨by decide +kernel⟩

private def block1847 : PLift (checkBlock 1847 [
    16498, 24582, 24583, 40970, 24582, 12307, 16403, 16388, 12291, 40990, 40970, 61552, 40970, 16394, 24595, 12298,
    16439, 61452, 24631, 12291, 12292, 16388, 40970, 40969] = true) :=
  ⟨by decide +kernel⟩

private def block1871 : PLift (checkBlock 1871 [
    40970, 12297, 16393, 16394, 61449, 24582, 24592, 12303, 40969, 40970, 61455, 12318, 24598, 61449, 12310, 16520,
    40970, 61641, 24578, 61455, 41116, 40982, 24582, 16414] = true) :=
  ⟨by decide +kernel⟩

private def block1895 : PLift (checkBlock 1895 [
    24658, 24585, 24582, 24578, 41012, 40969, 40970, 24582, 24583, 61459, 12291, 61471, 12290, 12291, 40969, 40970,
    24582, 12295, 40982, 61455, 12298, 16505, 24597, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1919 : PLift (checkBlock 1919 [
    16388, 12303, 12307, 40970, 24612, 24582, 16394, 24597, 12300, 61442, 24582, 24645, 40970, 16388, 40972, 16390,
    24771, 24582, 16393, 61452, 24585, 40979, 61455, 61456] = true) :=
  ⟨by decide +kernel⟩

private def block1943 : PLift (checkBlock 1943 [
    61531, 24597, 12291, 12292, 16388, 61449, 16388, 12333, 16390, 40970, 16388, 61455, 16390, 24645, 24582, 40997,
    16400, 12333, 12307, 24591, 61477, 16388, 41030, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block1967 : PLift (checkBlock 1967 [
    16388, 16388, 24585, 16394, 12291, 24597, 16393, 16388, 12295, 40970, 12402, 12291, 40969, 40970, 24597, 16388,
    16439, 16390, 12298, 24582, 16393, 16408, 24585, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block1991 : PLift (checkBlock 1991 [
    16405, 40970, 24591, 24592, 24591, 61455, 12298, 61449, 24595, 61459, 12291, 12292, 16388, 40970, 24771, 12307,
    61530, 12291, 16388, 12330, 41080, 12295, 12291, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2015 : PLift (checkBlock 2015 [
    24583, 24645, 12295, 40984, 16388, 24583, 24646, 16388, 61509, 24592, 12303, 12372, 16393, 24591, 24592, 41299,
    12291, 12333, 24631, 41399, 12295, 12337, 16388, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block2039 : PLift (checkBlock 2039 [
    16408, 61581, 41035, 40967, 40991, 16429, 24578, 12291, 12292, 16388, 24582, 24583, 12352, 16403, 12291, 40967,
    12333, 61455, 12295, 24582, 24583, 12298, 61575, 12375] = true) :=
  ⟨by decide +kernel⟩

private def block2063 : PLift (checkBlock 2063 [
    61459, 16388, 12303, 16390, 40970, 24582, 40982, 12330, 24595, 12310, 12291, 24598, 24673, 24582, 61455, 41026,
    16394, 61459, 16405, 40967, 24597, 61462, 12291, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2087 : PLift (checkBlock 2087 [
    16388, 40991, 24582, 24583, 61791, 12298, 16394, 40967, 12300, 40981, 40970, 24631, 40970, 61455, 61456, 12307,
    16418, 16405, 24598, 41030, 61462, 16459, 40982, 40981] = true) :=
  ⟨by decide +kernel⟩

private def block2111 : PLift (checkBlock 2111 [
    40991, 61467, 16414, 61474, 12291, 12291, 12292, 16388, 16390, 16505, 12291, 12298, 16394, 16388, 24618, 16390,
    12297, 24582, 40970, 61449, 61455, 61456, 61452, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2135 : PLift (checkBlock 2135 [
    40970, 61455, 61456, 40979, 16388, 61455, 24595, 40991, 12291, 40979, 61449, 12352, 12295, 24591, 24582, 24583,
    61455, 12300, 16388, 24582, 12291, 12292, 16388, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block2159 : PLift (checkBlock 2159 [
    16394, 61464, 61455, 12298, 16394, 40969, 40970, 41270, 40972, 16403, 40970, 12291, 24625, 24696, 40981, 40979,
    41024, 40981, 16388, 16388, 61482, 12290, 12291, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block2183 : PLift (checkBlock 2183 [
    24578, 16394, 12295, 12307, 16388, 24583, 40990, 40970, 40996, 12290, 12291, 24582, 40970, 16460, 41002, 61459,
    40970, 61455, 61456, 40982, 61506, 61442, 12303, 61530] = true) :=
  ⟨by decide +kernel⟩

private def block2207 : PLift (checkBlock 2207 [
    61462, 12528, 40984, 12290, 12291, 61506, 24578, 24585, 12295, 61510, 24582, 24583, 61672, 12300, 41026, 61477,
    41126, 24595, 40996, 24597, 61482, 16459, 24792, 12328] = true) :=
  ⟨by decide +kernel⟩

private def block2231 : PLift (checkBlock 2231 [
    61555, 16388, 61471, 16388, 24606, 16390, 16393, 24582, 24585, 16394, 24606, 61455, 61456, 24582, 24583, 40970,
    24612, 12291, 24578, 24645, 61455, 12295, 24582, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2255 : PLift (checkBlock 2255 [
    24583, 16505, 40981, 40979, 40967, 12291, 40970, 40970, 40972, 24652, 12291, 40990, 40970, 24597, 40972, 40991,
    24582, 12298, 16429, 24582, 24583, 24730, 40970, 24616] = true) :=
  ⟨by decide +kernel⟩

private def block2279 : PLift (checkBlock 2279 [
    40970, 24675, 12291, 12292, 16388, 61452, 16390, 16550, 24582, 24583, 24597, 24585, 41126, 12372, 61464, 16400,
    24633, 24582, 41077, 12291, 16405, 16405, 24645, 24597] = true) :=
  ⟨by decide +kernel⟩

private def block2303 : PLift (checkBlock 2303 [
    16408, 16388, 61456, 16390, 12333, 24582, 24583, 24816, 24655, 16513, 16418, 61492, 12358, 16400, 24591, 40969,
    40970, 12330, 16405, 41030, 61452, 16429, 12291, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block2327 : PLift (checkBlock 2327 [
    61456, 12291, 61497, 40969, 24582, 12295, 41024, 16418, 12298, 41060, 40967, 61467, 40967, 40970, 24582, 40970,
    61494, 24582, 24583, 24597, 40972, 16388, 40967, 24645] = true) :=
  ⟨by decide +kernel⟩

private def block2351 : PLift (checkBlock 2351 [
    24592, 40970, 24591, 40972, 16439, 61455, 40982, 24582, 24583, 24598, 24585, 61455, 40967, 40982, 40969, 40970,
    24591, 24696, 61462, 61449, 24645, 40997, 16388, 61459] = true) :=
  ⟨by decide +kernel⟩

private def block2375 : PLift (checkBlock 2375 [
    24578, 61455, 12498, 16393, 24582, 24618, 24667, 61467, 61596, 41002, 16400, 40990, 40970, 61467, 40972, 24631,
    24702, 24582, 61492, 24618, 24585, 61456, 12363, 41002] = true) :=
  ⟨by decide +kernel⟩

private def block2399 : PLift (checkBlock 2399 [
    40969, 40970, 12291, 40972, 24606, 24582, 24583, 24630, 61452, 41026, 16388, 61455, 61456, 61497, 12303, 61442,
    24618, 24606, 40970, 12498, 40972, 12310, 16400, 61467] = true) :=
  ⟨by decide +kernel⟩

private def block2423 : PLift (checkBlock 2423 [
    16438, 61452, 61455, 41030, 61455, 40981, 40970, 61455, 61510, 61462, 41126, 61459, 24613, 24801, 61522, 40979,
    16388, 24618, 24631, 41012, 61459, 24578, 12291, 61531] = true) :=
  ⟨by decide +kernel⟩

private def block2447 : PLift (checkBlock 2447 [
    61492, 24582, 40990, 12340, 12291, 12292, 16388, 16403, 16390, 16405, 24582, 24592, 40970, 12300, 24595, 40981,
    40982, 24582, 12290, 12291, 61456, 40979, 41039, 12295] = true) :=
  ⟨by decide +kernel⟩

private def block2471 : PLift (checkBlock 2471 [
    24745, 12297, 12298, 16388, 12291, 12292, 12290, 12291, 40969, 24578, 12687, 12295, 16418, 24582, 24583, 41116,
    40970, 61477, 40972, 12303, 40981, 24787, 24591, 24592] = true) :=
  ⟨by decide +kernel⟩

private def block2495 : PLift (checkBlock 2495 [
    24673, 41126, 24582, 40981, 24633, 24585, 40991, 61455, 61456, 61672, 12330, 24582, 40970, 40991, 41212, 61540,
    41030, 24597, 61462, 16388, 24613, 16390, 24582, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2519 : PLift (checkBlock 2519 [
    24583, 16394, 24606, 40972, 40967, 61477, 16460, 40970, 12352, 24592, 40979, 24595, 40981, 12372, 24597, 41024,
    61449, 12352, 40981, 61617, 61459, 24826, 61455, 12358] = true) :=
  ⟨by decide +kernel⟩

private def block2543 : PLift (checkBlock 2543 [
    61492, 40997, 12291, 40996, 40967, 24613, 16388, 12291, 16390, 40972, 24582, 24583, 61870, 12291, 12292, 16388,
    16388, 61509, 24625, 16388, 61477, 16403, 24630, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2567 : PLift (checkBlock 2567 [
    12292, 16388, 16408, 12295, 12387, 41035, 12298, 16394, 16405, 40996, 40967, 16408, 16418, 12291, 24646, 41026,
    12291, 41137, 16414, 12402, 12298, 61537, 61509, 12298] = true) :=
  ⟨by decide +kernel⟩

private def block2591 : PLift (checkBlock 2591 [
    12337, 16418, 12328, 40970, 12765, 24625, 40970, 16388, 16429, 16390, 12291, 12292, 16388, 40970, 16390, 40970,
    24582, 12298, 16394, 12318, 12291, 41095, 12303, 61449] = true) :=
  ⟨by decide +kernel⟩

private def block2615 : PLift (checkBlock 2615 [
    12295, 24591, 24582, 24583, 41039, 12291, 24652, 41012, 40996, 24578, 61455, 12297, 41077, 24582, 61455, 16459,
    24585, 40996, 61442, 16463, 40990, 61471, 24591, 24613] = true) :=
  ⟨by decide +kernel⟩

private def block2639 : PLift (checkBlock 2639 [
    40970, 61449, 12352, 40997, 24618, 61474, 61471, 61455, 61455, 41024, 24582, 12330, 24631, 61482, 40984, 41137,
    12363, 12472, 16388, 61464, 24777, 41026, 61455, 16393] = true) :=
  ⟨by decide +kernel⟩

private def block2663 : PLift (checkBlock 2663 [
    41116, 24597, 24598, 24646, 24582, 12291, 61442, 24645, 61455, 12290, 12291, 24792, 24578, 16505, 12295, 12358,
    24582, 24583, 24646, 16388, 24598, 16388, 16634, 24751] = true) :=
  ⟨by decide +kernel⟩

private def block2687 : PLift (checkBlock 2687 [
    16393, 16394, 61462, 24655, 12402, 24646, 40969, 40970, 41026, 61756, 16403, 12423, 24730, 12318, 61510, 16408,
    61452, 61477, 61540, 24582, 61660, 16388, 24582, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2711 : PLift (checkBlock 2711 [
    40970, 12330, 24616, 16418, 12291, 12387, 40970, 24591, 24652, 16400, 24582, 12303, 16429, 16388, 61474, 61510,
    16388, 61537, 16388, 16394, 12291, 12292, 16388, 61449] = true) :=
  ⟨by decide +kernel⟩

private def block2735 : PLift (checkBlock 2735 [
    12295, 40970, 40996, 12298, 16394, 61455, 40970, 40967, 12303, 16405, 12291, 12292, 16388, 12291, 24583, 40984,
    61455, 12298, 16394, 40979, 61455, 12337, 40991, 61462] = true) :=
  ⟨by decide +kernel⟩

private def block2759 : PLift (checkBlock 2759 [
    40970, 40970, 24595, 16388, 61467, 24582, 24730, 61851, 12310, 16388, 40979, 16390, 40981, 16388, 24583, 40970,
    16439, 12352, 16403, 24582, 24583, 40969, 24585, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block2783 : PLift (checkBlock 2783 [
    40979, 61455, 12291, 40996, 61452, 12291, 61510, 61455, 24582, 12298, 16388, 24585, 12298, 16460, 61462, 16393,
    40970, 12303, 12307, 40970, 61587, 16388, 16400, 12387] = true) :=
  ⟨by decide +kernel⟩

private def block2807 : PLift (checkBlock 2807 [
    16513, 40979, 61509, 16405, 40970, 61455, 40984, 41024, 24606, 41026, 61455, 12291, 40990, 40991, 16405, 12295,
    16439, 16408, 12298, 12402, 12330, 41024, 16388, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2831 : PLift (checkBlock 2831 [
    16390, 40970, 24582, 16393, 24645, 12291, 12292, 16388, 24582, 12295, 24585, 24591, 16388, 16394, 16390, 40970,
    24582, 24591, 24598, 40970, 61455, 61456, 24597, 61455] = true) :=
  ⟨by decide +kernel⟩

private def block2855 : PLift (checkBlock 2855 [
    61459, 24591, 61455, 61462, 16388, 61456, 16390, 24597, 24582, 41002, 61455, 61650, 16388, 61506, 61452, 61474,
    24606, 16393, 16394, 61539, 40969, 40970, 61467, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2879 : PLift (checkBlock 2879 [
    40970, 41399, 24616, 16613, 41072, 16405, 12340, 61635, 24582, 16438, 16439, 24585, 41080, 41012, 16414, 61729,
    41171, 24591, 61540, 12291, 61449, 61456, 24735, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2903 : PLift (checkBlock 2903 [
    24583, 16388, 24583, 24625, 61635, 24652, 16393, 41030, 24702, 40970, 41039, 61464, 24595, 24582, 24597, 41012,
    24582, 12291, 12292, 16388, 24658, 40982, 24591, 12291] = true) :=
  ⟨by decide +kernel⟩

private def block2927 : PLift (checkBlock 2927 [
    12340, 61566, 16474, 12295, 24597, 61522, 16388, 61455, 12291, 12292, 16388, 24582, 16388, 24618, 12291, 16393,
    24582, 16393, 24763, 24585, 12303, 12298, 40970, 12300] = true) :=
  ⟨by decide +kernel⟩

private def block2951 : PLift (checkBlock 2951 [
    24595, 24582, 24582, 40970, 24585, 24585, 40972, 40979, 61455, 24578, 24606, 24592, 24592, 24582, 61456, 40981,
    24597, 61459, 40970, 12291, 61575, 12328, 61464, 24582] = true) :=
  ⟨by decide +kernel⟩

private def block2975 : PLift (checkBlock 2975 [
    24583, 41135, 24606, 40979, 40967, 24598, 40996, 40970, 61459, 16505, 24630, 24616, 40967, 61464, 24633, 40970,
    16475, 24631, 61576, 61455, 61456, 24745, 40970, 61641] = true) :=
  ⟨by decide +kernel⟩

private def block2999 : PLift (checkBlock 2999 [
    40979, 24645] = true) :=
  ⟨by decide +kernel⟩

theorem solve : OMA.R_OeisA229969_conjecture_2_R1_H2_R1.H1 := by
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

end OMA.A229969_2Window

theorem OMA.solution : OMA.R_OeisA229969_conjecture_2_R1_H2_R1.H1 :=
  OMA.A229969_2Window.solve
