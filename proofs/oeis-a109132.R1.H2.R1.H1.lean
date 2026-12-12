import OMAReductions.R_oeis_a109132_R1_H2_R1

-- Step oeis-a109132.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a109132.R1.H2.R1
-- Credit: @ksepehr
-- H1 := ∀ n : ℕ, 78 ≤ n → n ≤ 500 →     ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

/-!
A row is twice a proper divisor, plus a bit selecting n!+1 (even)
or n!/3+1 (odd). If the divisor field is zero, a failed base-two Fermat
congruence rules out primality instead. The sweep carries the current
factorial so that the
kernel multiplies by each new index only once. Both the divisor checks
and the finite range are verified by the kernel.
-/

namespace ChenSweep
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9301cbd0a1bf81a993e78c2e73b2c3142f459e4/proofs/oeis-a399052.R1.H1.lean#L19-L96 (via LTS Wiki)

/-- Repeated squaring. The fuel bounds the number of bits in the exponent. -/
def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let t := modPow m a f (e / 2)
      ((t * t) % m * (if e % 2 = 1 then a else 1)) % m

theorem modPow_correct (m a f e : ℕ) (h : e < 2 ^ f) :
    modPow m a f e = a ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [modPow, he]
  | succ f ih =>
    have h' : e / 2 < 2 ^ f := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using h)
    by_cases hz : e = 0
    · simp [modPow, hz]
    rw [modPow, if_neg hz, ih _ h']
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    by_cases he : e % 2 = 1
    · simp only [if_pos he, ← pow_add, ← pow_succ]
      rw [show e / 2 + e / 2 + 1 = e by omega]
    · simp only [if_neg he, mul_one, ← pow_add]
      rw [show e / 2 + e / 2 = e by omega]


def reject (p w : ℕ) : Bool :=
  if w = 0 then decide (p < 2^4096 ∧ modPow p 2 4096 p ≠ 2 % p)
  else decide (2 ≤ w ∧ w < p ∧ p % w = 0)

lemma reject_sound {p w : ℕ} (h : reject p w = true) : ¬p.Prime := by
  unfold reject at h
  split at h
  · obtain ⟨small,bad⟩ := of_decide_eq_true h
    intro hp
    have : Fact p.Prime := ⟨hp⟩
    apply bad
    rw [modPow_correct _ _ _ _ small]
    have e : ((2:ℕ) : ZMod p) ^ p = (2:ℕ) := ZMod.pow_card _
    rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at e
    exact e
  · obtain ⟨l,r,e⟩ := of_decide_eq_true h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e) l r

def sweep : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | n, f, w :: ws =>
      reject (if w % 2 = 0 then f + 1 else f / 3 + 1) (w / 2) &&
        sweep (n+1) ((n+1)*f) ws

lemma sound (n : ℕ) (ws : List ℕ) (h : sweep n n.factorial ws = true) :
    ∀ i, n ≤ i → i < n+ws.length →
      ¬ ((i.factorial+1).Prime ∧ (i.factorial/3+1).Prime) := by
  induction ws generalizing n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero]
    intro i lo hi
    exact (not_lt_of_ge lo hi).elim
  | cons w ws ih =>
    intro i lo hi
    rw [sweep,Bool.and_eq_true,← Nat.factorial_succ] at h
    rcases lo.eq_or_lt with rfl | lt
    · intro primes
      apply reject_sound h.1
      split
      · exact primes.1
      · exact primes.2
    · rw [List.length_cons] at hi
      exact ih (n+1) h.2 i lt (by omega)

def rows : List ℕ := [
  158, 383, 1345874, 279, 166, 11081542899, 807915, 766,
  218, 423, 178, 358, 3143, 634, 506855, 542,
  972706869922, 359, 194, 502, 280541664171014, 398, 202, 274,
  206, 54874, 7355, 9278, 214, 1659, 218, 0,
  3814, 347, 226, 454, 195528519, 2103, 3507, 62624741760207,
  2879, 299, 255, 428294, 718, 1715, 5342, 1995,
  254, 1139, 802, 1366, 262, 526, 1487, 747,
  38363, 1262, 274, 14642, 278, 468383, 84580281335, 24746,
  11626, 57898, 454, 2302, 359, 423, 298, 261946,
  302, 926, 2579, 502, 9721041807979126882143, 1751859, 314, 12075,
  3467, 3694, 20266, 663, 326, 543, 38927, 454,
  334, 1126, 747, 20823122, 635, 90323, 346, 694,
  423, 13799, 21195, 542, 358, 2954162, 362, 6542,
  675, 734, 1143, 3803, 3322622, 21221967, 1114, 1294,
  382, 766, 386, 1679, 25814, 1895, 394, 11307,
  398, 867, 3106, 90262, 1767, 101294, 209087, 975,
  483, 1601326, 2602, 838, 422, 403178, 800338144863, 188894,
  15346907, 862, 1594, 479, 18983, 6326, 622, 479,
  446, 1095, 20187, 514, 454, 802, 458, 1226,
  778, 13967, 466, 4139, 62867906, 2062, 4426, 1727,
  478, 958, 482, 6934, 543, 614, 539, 982,
  33500879, 586, 1934, 41086, 502, 779, 614, 2402,
  983, 1619, 514, 23006, 9575, 538, 779, 1046,
  526, 364682, 1594, 254781160787, 15519, 0, 538, 1162822,
  542, 1198, 1236926, 975, 1186, 66958, 554, 439047,
  1214, 0, 562, 1126, 566, 7544367, 1427849986, 1142,
  3255, 3754, 975, 1566387, 934, 707, 586, 4306,
  1322, 5398, 3814, 675, 1323, 1198, 922, 146843,
  635, 794, 76226, 695, 614, 4847, 12095, 1238,
  622, 926, 626, 1679, 1774, 1262, 634, 16546,
  1322, 6418, 1227, 20663, 5463, 69098, 1238, 85305328353926,
  559899, 1198, 2798, 735, 662, 1383, 926112259486, 6686,
  1214, 1323925222, 674, 3603, 15874, 1823, 12399, 1007,
  6626, 758, 23906, 1382, 694, 124163, 698, 1418,
  2458, 3040682, 706, 8422, 2303, 263722, 18363, 8594,
  718, 1418, 1142, 1346, 255058, 1454, 1115, 0,
  734, 102695, 136129572387, 1478, 1006, 1486, 746, 18002,
  43678, 802, 8403, 1138, 758, 86883, 887, 297922,
  766, 1226, 12327, 29412527935767, 20135, 1659, 778, 15635,
  5319, 17726, 65498, 1574, 16675982, 1126, 794, 35158,
  37607, 4487, 802, 6954443040254, 5938, 977147, 200559, 15205547,
  93098, 17247, 818, 13257959003, 934, 1646, 970275, 7326939,
  11018153535226, 910133501283, 67163, 7274, 838, 1678, 842, 19394,
  26998, 6295594, 927, 1039079, 1154, 7167, 67232294, 4799,
  862, 1726, 866, 7066, 66098, 740267, 13467, 9863,
  878, 12674, 367367, 34055, 886, 1774, 1346, 11387,
  1095, 113894233382373694641277401068306, 898, 66623, 1454, 68805526, 15898903698394, 1095,
  3662, 238232535, 914, 1294, 1142, 1383, 922, 8007,
  926, 958, 110415, 6719, 934, 3218, 339254, 47019,
  1823, 133159583, 1650826, 1894, 6238, 4888942, 1739427842, 27599,
  958, 33686463, 2434, 1966, 133595, 2943, 955763, 23434,
  974, 2583, 3226, 3063, 982, 9939, 6898, 315568098139634,
  111934, 1262, 1143, 1658, 998, 3944846, 4834]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checked : sweep 78 (Nat.factorial 78) rows = true := by decide +kernel

end ChenSweep

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R1.H1 := by
  intro n lo hi
  apply ChenSweep.sound _ _ ChenSweep.checked n lo
  have e : ChenSweep.rows.length = 423 := by decide +kernel
  omega
