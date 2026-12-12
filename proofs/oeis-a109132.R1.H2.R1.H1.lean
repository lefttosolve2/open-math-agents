import OMAReductions.R_oeis_a109132_R1_H2_R1

/-!
Trial division and the p−1 method give a proper divisor of one
candidate for 408 of the 423 inputs. For the other 15, a failure
of Fermat's congruence with base 2 suffices.
-/

namespace FactorialCheck

/-- Compute 2^e modulo m by reading one hexadecimal digit per level. -/
private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let x := residue m k (e/16)
      ((x^4 % m)^4 * 2^(e%16)) % m

private lemma residue_spec (m k e : ℕ) (h : e < 16^k) : residue m k e = 2^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue]
  | succ k ih =>
    by_cases he : e = 0
    · simp [he, residue]
    rw [residue, if_neg he]
    have hr : e/16 < 16^k := by rw [pow_succ] at h; omega
    have h1 : residue m k (e/16) ≡ 2^(e/16) [MOD m] := by
      rw [ih _ hr]; exact Nat.mod_mod _ _
    have h2 : (residue m k (e/16))^4 % m ≡ (residue m k (e/16))^4 [MOD m] :=
      Nat.mod_mod _ _
    have h3 := ((h2.trans (h1.pow 4)).pow 4).mul_right (2^(e%16))
    rw [← pow_mul (2:ℕ) (e/16) 4, ← pow_mul (2:ℕ) (e/16*4) 4, ← pow_add, show e/16*4*4+e%16 = e by omega] at h3
    exact h3

private def reject (m d : ℕ) :=
  if d = 0 then decide (m < 16^1024 ∧ residue m 1024 m ≠ 2%m)
  else decide (1 < d ∧ d < m ∧ m % d = 0)

private lemma reject_sound {m d : ℕ} (h : reject m d) : ¬ m.Prime := by
  intro hp
  unfold reject at h
  split at h
  · obtain ⟨hle, hn⟩ := of_decide_eq_true h
    rw [residue_spec m _ _ hle] at hn
    apply hn
    have hh : 2^m ≡ 2 [MOD m] := by
      rw [← Int.natCast_modEq_iff, Nat.cast_pow]
      exact Int.ModEq.pow_prime_eq_self hp _
    exact hh
  · obtain ⟨hd, hm, hv⟩ := of_decide_eq_true h
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hv)
    omega

/-- Each entry stores a trial divisor (zero for the modular test) and
a bit selecting the first or second candidate. Entry 0 corresponds to n=78. -/
private def certificates : List ℕ :=
  [ 158, 383, 1345874, 279, 166, 0, 807915, 766, 218, 423, 178, 358,
    3143, 634, 506855, 542, 972706869922, 359, 194, 502, 0, 398, 202, 274,
    206, 54874, 7355, 9278, 214, 1659, 218, 0, 3814, 347, 226, 454,
    195528519, 2103, 3507, 62624741760207, 2879, 299, 255, 428294, 718, 1715, 5342, 1995,
    254, 1139, 802, 1366, 262, 526, 1487, 747, 38363, 1262, 274, 14642,
    278, 468383, 0, 24746, 11626, 57898, 454, 2302, 359, 423, 298, 261946,
    302, 926, 2579, 502, 1, 1751859, 314, 12075, 3467, 3694, 20266, 663,
    326, 543, 38927, 454, 334, 1126, 747, 2479758194534086, 635, 90323, 346, 694,
    423, 13799, 21195, 542, 358, 2954162, 362, 6542, 675, 734, 1143, 3803,
    3322622, 21380050226, 1114, 1294, 382, 766, 386, 1679, 25814, 1895, 394, 11307,
    398, 867, 3106, 90262, 1767, 101294, 209087, 975, 483, 1601326, 2602, 838,
    422, 403178, 0, 188894, 15346907, 862, 1594, 479, 18983, 6326, 622, 479,
    446, 1095, 20187, 514, 454, 802, 458, 1226, 778, 13967, 466, 4139,
    62867906, 2062, 4426, 1727, 478, 958, 482, 6934, 543, 614, 539, 982,
    33500879, 586, 1934, 41086, 502, 779, 614, 2402, 983, 1619, 514, 23006,
    9575, 538, 779, 1046, 526, 364682, 1594, 0, 15519, 0, 538, 1162822,
    542, 1198, 1236926, 975, 1186, 66958, 554, 439047, 1214, 0, 562, 1126,
    566, 7544367, 1427849986, 1142, 3255, 3754, 975, 1566387, 934, 707, 586, 4306,
    1322, 5398, 3814, 675, 1323, 1198, 922, 146843, 635, 794, 76226, 695,
    614, 4847, 12095, 1238, 622, 926, 626, 1679, 1774, 1262, 634, 16546,
    1322, 6418, 1227, 20663, 5463, 69098, 1238, 85305328353926, 559899, 1198, 2798, 735,
    662, 1383, 0, 6686, 1214, 1323925222, 674, 3603, 15874, 1823, 12399, 1007,
    6626, 758, 23906, 1382, 694, 124163, 698, 1418, 2458, 3040682, 706, 8422,
    2303, 263722, 18363, 8594, 718, 1418, 1142, 1346, 255058, 1454, 1115, 0,
    734, 102695, 136129572387, 1478, 1006, 1486, 746, 18002, 43678, 802, 8403, 1138,
    758, 86883, 887, 297922, 766, 1226, 12327, 29412527935767, 20135, 1659, 778, 15635,
    5319, 17726, 65498, 1574, 16675982, 1126, 794, 35158, 37607, 4487, 802, 6954443040254,
    5938, 977147, 200559, 15205547, 93098, 17247, 818, 13257959003, 934, 1646, 970275, 7326939,
    0, 910133501283, 67163, 7274, 838, 1678, 842, 19394, 26998, 6295594, 927, 1039079,
    1154, 7167, 67232294, 4799, 862, 1726, 866, 7066, 66098, 740267, 13467, 9863,
    878, 12674, 367367, 34055, 886, 1774, 1346, 11387, 1095, 4856110372118, 898, 66623,
    1454, 34106240746, 0, 1095, 3662, 238232535, 914, 1294, 1142, 1383, 922, 8007,
    926, 958, 110415, 6719, 934, 3218, 339254, 47019, 1823, 0, 1650826, 1894,
    6238, 4888942, 1739427842, 27599, 958, 2534560092693716897496159, 2434, 1966, 133595, 2943, 955763, 23434,
    974, 2583, 3226, 3063, 982, 9939, 6898, 0, 111934, 1262, 1143, 1658,
    998, 3944846, 4834 ]

private def check (n : ℕ) :=
  let c := certificates[n-78]?.getD 0
  reject (if c%2 = 0 then n.factorial + 1 else n.factorial / 3 + 1) (c/2)

private lemma sound {n : ℕ} (h : check n) :
    ¬ ((n.factorial+1).Prime ∧ (n.factorial/3+1).Prime) := by
  intro hp
  apply reject_sound h
  split
  · exact hp.1
  · exact hp.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem tested : ∀ j < 423, check (78+j) = true := by decide +kernel

end FactorialCheck

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R1.H1 := by
  intro n hn hu
  have h := FactorialCheck.tested (n-78) (by omega)
  rw [show 78+(n-78) = n by omega] at h
  exact FactorialCheck.sound h
