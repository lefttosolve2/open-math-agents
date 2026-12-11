import OMAStatements.S_oeis_a234516

/-!
Taylor bounds certify disjoint intervals for the values at all composite
inputs through 512. The residual comparison separates rational slopes and
multiplicatively dependent bases from the irrational four-exponentials case.
-/

namespace OMA.R_oeis_a234516_R1

open Finset
open OMA.S_oeis_a234516 (alpha)

private def scale : ℕ := 1000000000000000

private noncomputable def series (x : ℝ) : ℝ :=
  2 * ∑ i ∈ range 12, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

private theorem series_error (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1 / 3) :
    |Real.log ((1 + x) / (1 - x)) - series x| ≤ 1 / 10 ^ 11 := by
  have ha : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.sum_range_sub_log_div_le ha 12
  rw [abs_of_nonneg hx] at h
  have hs : x ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
  have hp : x ^ 25 ≤ (1 / 3 : ℝ) ^ 25 := by gcongr
  have hd : 0 < 1 - x ^ 2 := by nlinarith only [hs]
  have hr : x ^ 25 / (1 - x ^ 2) ≤ (1 / 3 : ℝ) ^ 25 / (1 - (1 / 3 : ℝ) ^ 2) :=
    (div_le_div_of_nonneg_right hp hd.le).trans <|
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hs])
  have hh : |1 / 2 * Real.log ((1 + x) / (1 - x)) -
      ∑ i ∈ range 12, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)| ≤ 1 / 2 / 10 ^ 11 :=
    h.trans (hr.trans (by norm_num))
  unfold series
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩

private def scaledSeries (a b : ℕ) : ℕ :=
  2 * ∑ i ∈ range 12, scale * a ^ (2 * i + 1) / (b ^ (2 * i + 1) * (2 * i + 1))

private theorem scaled_series_bounds (a b : ℕ) (hb : 0 < b) :
    (scaledSeries a b : ℝ) ≤ scale * series (a / (b : ℝ)) ∧
    scale * series (a / (b : ℝ)) ≤ scaledSeries a b + 24 := by
  let P (i : ℕ) : ℕ := scale * a ^ (2 * i + 1)
  let Q (i : ℕ) : ℕ := b ^ (2 * i + 1) * (2 * i + 1)
  let F (i : ℕ) : ℝ := scale * (((a : ℝ) / b) ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
  have hTerm (i : ℕ) : ((P i / Q i : ℕ) : ℝ) ≤ F i ∧ F i ≤ (P i / Q i : ℕ) + 1 := by
    have hq : 0 < Q i := by dsimp [Q]; positivity
    have hq' : 0 < (Q i : ℝ) := by exact_mod_cast hq
    have he : F i = (P i : ℝ) / (Q i : ℝ) := by
      dsimp [F, P, Q]
      push_cast
      simp only [div_pow, div_div, mul_div_assoc]
    rw [he, le_div_iff₀ hq', div_le_iff₀ hq']
    constructor
    · exact_mod_cast Nat.div_mul_le_self (P i) (Q i)
    · rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (P i) hq).le
  have hleft := sum_le_sum (s := range 12) fun i _ => (hTerm i).1
  have hright := sum_le_sum (s := range 12) fun i _ => (hTerm i).2
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hright
  simp only [F, ← mul_sum, Nat.cast_ofNat] at hleft hright
  simp only [scaledSeries, series, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, mul_left_comm (scale : ℝ)]
  exact ⟨by dsimp only [P, Q] at hleft; linarith only [hleft],
    by dsimp only [P, Q] at hright; linarith only [hright]⟩

private def estimate (n : ℕ) : ℕ :=
  let p := 2 ^ n.log2
  n.log2 * scaledSeries 1 3 + scaledSeries (n - p) (n + p)

private def lower (n : ℕ) : ℤ := (estimate n : ℤ) - ((n.log2 : ℤ) + 1) * 10000

private def upper (n : ℕ) : ℤ := (estimate n : ℤ) + ((n.log2 : ℤ) + 1) * 10024

private theorem scaled_log_interval (a b : ℕ) (hb : 0 < b) (h : (a : ℝ) / b ≤ 1 / 3) :
    (scaledSeries a b : ℝ) - 10000 ≤
        scale * Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)) ∧
    scale * Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)) ≤ scaledSeries a b + 10024 := by
  have he := abs_le.mp (series_error _ (by positivity) h)
  have hs := scaled_series_bounds a b hb
  norm_num [scale] at hs ⊢
  constructor <;> linarith only [he.1, he.2, hs.1, hs.2]

private theorem log_between {n : ℕ} (hn : 0 < n) :
    (lower n : ℝ) ≤ scale * Real.log n ∧ scale * Real.log n ≤ (upper n : ℝ) := by
  let k := n.log2
  let p : ℕ := 2 ^ k
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : p ≤ n := Nat.log2_self_le hn.ne'
  have hpow' : n < p * 2 := by
    simpa only [p, k, pow_succ] using (Nat.lt_log2_self (n := n))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpowR : (n : ℝ) < (p : ℝ) * 2 := by exact_mod_cast hpow'
  have hx : ((n - p : ℕ) : ℝ) / ((n + p : ℕ) : ℝ) = ((n : ℝ) - p) / (n + p) := by
    rw [Nat.cast_sub hpow, Nat.cast_add]
  have hy : ((n - p : ℕ) : ℝ) / ((n + p : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith
  have h := scaled_log_interval (n - p) (n + p) (by omega) hy
  have hratio : (1 + ((n : ℝ) - p) / (n + p)) / (1 - ((n : ℝ) - p) / (n + p)) = (n : ℝ) / p := by
    field_simp [hp'.ne']
    ring
  have h2 := scaled_log_interval 1 3 (by decide) (by norm_num)
  have h2ratio : (1 + ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) /
      (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2ratio] at h2
  rw [hx, hratio, Real.log_div hn'.ne' hp'.ne'] at h
  have hpLog : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [p, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hpLog] at h
  have hk : 0 ≤ (k : ℝ) := by positivity
  have h2lo := mul_le_mul_of_nonneg_left h2.1 hk
  have h2hi := mul_le_mul_of_nonneg_left h2.2 hk
  unfold lower upper estimate
  push_cast
  change _ ≤ scale * Real.log n ∧ scale * Real.log n ≤ _
  constructor <;> nlinarith only [h.1, h.2, h2lo, h2hi]

private def bucketData : Array ℤ := #[-1, -2, -3, -4, 2427134, -6, 3008197, -8, 2456552, 1194071, 2138798, -12, 3087662, -14, 1780953, 1497258,
  2166834, -18, 2487994, -20, 2313782, 1230713, 1449429, -24, 2754732, 546435, 1356107, 1082198, 1974836, -30, 2477595, -32,
  1865771, 986242, 1229698, 809153, 2511335, -38, 1184255, 918429, 2131372, -42, 2148793, -44, 1649374, 1387219, 1114020, -48,
  2398380, 336676, 1535711, 827662, 1555651, -54, 1955782, 627136, 1849380, 795398, 1039966, -60, 2474364, -62, 1020595, 1171837,
  1610528, 577718, 1826214, -68, 1427122, 745973, 1664432, -72, 2297444, -74, 972825, 1133873, 1380452, 478012, 1731849, -80,
  1897062, 885370, 947283, -84, 2186944, 512721, 935926, 694494, 1573079, -90, 2098892, 436081, 1307811, 681144, 915495, 490008,
  2091685, -98, 1192034, 967735, 1660692, -102, 1601197, -104, 1492439, 1276453, 889402, -108, 2014983, -110, 1416341, 648433,
  1665871, -114, 1553370, 455693, 1230509, 909925, 867451, 381496, 2277421, 180008, 860867, 631070, 1210162, 442337, 1858486, -128,
  1404466, 623377, 1344072, -132, 1898013, 362620, 842913, 1157904, 1381007, -138, 1478484, -140, 1757212, 609583, 832220, 310609,
  2056823, 420658, 827202, 865923, 1159746, -150, 1799400, -152, 1340288, 831674, 1229980, 411703, 1811964, -158, 813288, 592050,
  1681696, 334354, 1573734, -164, 1132646, 1079080, 804844, -168, 2037265, 143643, 1244363, 803606, 1120561, -174, 1398159, 664006,
  1436508, 577370, 793233, -180, 2126191, -182, 1167610, 572980, 1276618, 390010, 1376902, 265405, 1098769, 994510, 1207981, -192,
  1840784, -194, 779406, 1022182, 1337140, -198, 1617096, -200, 1583017, 561036, 773094, 305877, 1691512, 378644, 770071, 760335,
  1369002, 249949, 1878117, -212, 1070835, 553942, 764270, 373644, 1892055, 298672, 761484, 550618, 1528495, 234805, 1324012, -224,
  1490260, 1067930, 756126, -228, 1647003, -230, 1151156, 925885, 1208446, -234, 1545341, 364732, 1047240, 541417, 1081748, -240,
  2056775, -242, 903453, 728165, 1040147, 598916, 1295449, 220280, 1190426, 535845, 1128352, -252, 1911430, 227033, 739307, 944276,
  1239443, -258, 1282682, 281358, 1460624, 714890, 734976, -264, 1792558, 353507, 1050484, 528197, 1020761, -270, 1745371, -272,
  1275263, 876491, 728818, 531431, 1576828, -278, 726849, 703038, 1669799, -282, 1259611, -284, 1009187, 916046, 995571, 272376,
  1839422, 100534, 1090403, 519110, 1003747, -294, 1479670, 344198, 1145629, 837223, 717566, 198807, 1856805, 268444, 715813, 514969,
  1240868, 341430, 1445048, -308, 1355852, 512987, 1074360, -312, 1718959, -314, 710744, 1182789, 988639, -318, 1229943, 204300,
  1498712, 509186, 1001732, 182359, 1657011, 494737, 705937, 507363, 1121458, 261470, 1654490, -332, 979451, 673872, 702867, 333938,
  1855973, -338, 827914, 503857, 1365871, 198618, 1408038, 258359, 1110658, 872191, 698447, -348, 1500854, -350, 1282457, 792224,
  1298808, -354, 1204801, 329514, 966793, 809112, 694234, -360, 1997724, 86867, 692873, 643813, 1296408, 327448, 1197227, -368,
  1186924, 658314, 1034507, 252749, 1480618, -374, 923263, 854678, 1091148, 177606, 1565987, -380, 1330942, 492872, 686365, -384,
  1637326, 672357, 685119, 651403, 951682, -390, 1587316, 162788, 1301721, 490048, 682680, 321752, 1691623, -398, 681486, 784783,
  1458763, -402, 1176492, 172328, 944770, 968034, 949724, 185104, 1615302, -410, 1013019, 486035, 941457, 245574, 1349743, 318318,
  1242157, 484752, 896996, -420, 1921728, -422, 674650, 638983, 1066072, 445994, 1164086, 243450, 935093, 736577, 1003421, -432,
  1733776, -434, 936011, 825647, 932034, 150605, 1158249, -440, 1471504, 848558, 877433, -444, 1430022, 313624, 668325, 478711,
  1337647, -450, 1614080, 178180, 926146, 477572, 666319, 633573, 1576798, -458, 665334, 730985, 1275969, -462, 1485646, -464,
  1128925, 813417, 663398, -468, 1625306, 237727, 986090, 474276, 1044829, 175170, 1142014, 428830, 1213554, 623140, 660577, -480,
  1855136, 159814, 659658, 747093, 1054839, 308075, 1305326, -488, 1038432, 471153, 1189749, -492, 1402546, 143591, 852626, 1023505,
  1113550, 234365, 1132124, -500, 1253756, 469160, 655214, -504, 1812565, 305557, 856113, 586495, 907622, -510, 1492793, 232799,
  1106417]

private def bucket (n : ℕ) : ℤ := bucketData[n]!

private def checkOne (n : ℕ) : Bool :=
  if 2 ≤ n ∧ ¬ n.Prime then
    let s := ArithmeticFunction.sigma 1 n
    let lo := 3 * bucket n - 1
    let hi := lo + 3
    decide (0 ≤ lo ∧ 0 ≤ hi ∧
      lo * upper n ≤ 30000000 * (lower s - upper (n + 1)) ∧
      30000000 * (upper s - lower (n + 1)) < hi * lower n)
  else true

private def checkBlock (j : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let n := j * 16 + i
    if n ≤ 512 then checkOne n else true

set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_0 : checkBlock 0 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_1 : checkBlock 1 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_2 : checkBlock 2 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_3 : checkBlock 3 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_4 : checkBlock 4 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_5 : checkBlock 5 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_6 : checkBlock 6 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_7 : checkBlock 7 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_8 : checkBlock 8 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_9 : checkBlock 9 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_10 : checkBlock 10 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_11 : checkBlock 11 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_12 : checkBlock 12 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_13 : checkBlock 13 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_14 : checkBlock 14 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_15 : checkBlock 15 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_16 : checkBlock 16 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_17 : checkBlock 17 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_18 : checkBlock 18 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_19 : checkBlock 19 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_20 : checkBlock 20 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_21 : checkBlock 21 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_22 : checkBlock 22 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_23 : checkBlock 23 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_24 : checkBlock 24 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_25 : checkBlock 25 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_26 : checkBlock 26 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_27 : checkBlock 27 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_28 : checkBlock 28 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_29 : checkBlock 29 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_30 : checkBlock 30 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_31 : checkBlock 31 = true := by decide
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem block_32 : checkBlock 32 = true := by decide

private theorem checked {n : ℕ} (h : n ≤ 512) : checkOne n = true := by
  have hj : n / 16 ≤ 32 := by omega
  have hcheck : checkBlock (n / 16) = true := by
    interval_cases j : (n / 16)
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
    · exact block_16
    · exact block_17
    · exact block_18
    · exact block_19
    · exact block_20
    · exact block_21
    · exact block_22
    · exact block_23
    · exact block_24
    · exact block_25
    · exact block_26
    · exact block_27
    · exact block_28
    · exact block_29
    · exact block_30
    · exact block_31
    · exact block_32
  have hh := List.all_eq_true.mp hcheck (n % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hn : n / 16 * 16 + n % 16 = n := by omega
  simpa only [hn, if_pos h] using hh

set_option maxRecDepth 12500 in
set_option maxHeartbeats 12000000 in
private theorem buckets_nodup : ((List.range 513).map bucket).Nodup := by decide

private theorem sigma_pos_real (n : ℕ) (hn : 2 ≤ n) : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
  exact_mod_cast ArithmeticFunction.sigma_pos 1 n (by omega : n ≠ 0)

private theorem alpha_log {n : ℕ} (hn : 2 ≤ n) :
    alpha n = (Real.log (ArithmeticFunction.sigma 1 n : ℝ) - Real.log ((n : ℝ) + 1)) / Real.log n := by
  unfold alpha
  rw [Real.log_div (sigma_pos_real n hn).ne' (by positivity)]

private theorem bucket_sound {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) (hb : n ≤ 512) :
    ⌊10000000 * alpha n + (1 / 3 : ℝ)⌋ = bucket n := by
  have hc := checked hb
  rw [checkOne, if_pos ⟨hn, hp⟩] at hc
  let s := ArithmeticFunction.sigma 1 n
  let lo := 3 * bucket n - 1
  let hi := lo + 3
  obtain ⟨hlo, hhi, hleft, hright⟩ : 0 ≤ lo ∧ 0 ≤ hi ∧
      lo * upper n ≤ 30000000 * (lower s - upper (n + 1)) ∧
      30000000 * (upper s - lower (n + 1)) < hi * lower n := of_decide_eq_true hc
  have hs := log_between (n := s) (ArithmeticFunction.sigma_pos 1 n (by omega))
  have hsn := log_between (n := n + 1) (by omega)
  have hnB := log_between (n := n) (by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpos : 0 < (scale : ℝ) := by norm_num [scale]
  have hprod := mul_pos hpos hlog
  have hstep : alpha n * ((scale : ℝ) * Real.log n) =
      scale * (Real.log (s : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by
    rw [alpha_log hn, Nat.cast_add_one]
    dsimp [s]
    field_simp
  have hleft' : (lo : ℝ) * (upper n : ℝ) ≤ 30000000 * ((lower s : ℝ) - upper (n + 1)) := by
    exact_mod_cast hleft
  have hright' : 30000000 * ((upper s : ℝ) - lower (n + 1)) < (hi : ℝ) * (lower n : ℝ) := by
    exact_mod_cast hright
  have hLower : (lo : ℝ) ≤ 30000000 * alpha n := by
    apply (mul_le_mul_iff_right₀ hprod).mp
    have hh := mul_le_mul_of_nonneg_left hnB.2 (by exact_mod_cast hlo : 0 ≤ (lo : ℝ))
    nlinarith only [hh, hleft', hs.1, hsn.2, hstep]
  have hUpper : 30000000 * alpha n < (hi : ℝ) := by
    apply (mul_lt_mul_iff_right₀ hprod).mp
    have hh := mul_le_mul_of_nonneg_left hnB.1 (by exact_mod_cast hhi : 0 ≤ (hi : ℝ))
    nlinarith only [hh, hright', hs.2, hsn.1, hstep]
  apply Int.floor_eq_iff.mpr
  dsimp only [lo, hi] at hLower hUpper
  push_cast at hLower hUpper
  constructor <;> linarith only [hLower, hUpper]

/-- The finite certificate excludes every collision among composite inputs through 512. -/
theorem finite_injective {m n : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime) (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hmB : m ≤ 512) (hnB : n ≤ 512) (he : alpha m = alpha n) : m = n := by
  apply (List.nodup_map_iff_inj_on (List.nodup_range)).mp buckets_nodup m
    (List.mem_range.mpr (by omega)) n (List.mem_range.mpr (by omega))
  rw [← bucket_sound hm hmp hmB, ← bucket_sound hn hnp hnB, he]

private theorem exp_alpha {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (alpha n * Real.log n) =
      ((ArithmeticFunction.sigma 1 n : ℚ) / (n + 1) : ℚ) := by
  have hlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  unfold alpha
  rw [div_mul_cancel₀ _ hlog, Real.exp_log (div_pos (sigma_pos_real n hn) (by positivity))]
  push_cast
  rfl

/-- Collisions with a rational slope or positive powers of the two bases equal. -/
def H1 : Prop := ∀ m n : ℕ, 2 ≤ m → ¬ m.Prime → 2 ≤ n → ¬ n.Prime → m ≠ n →
  512 < max m n → ((∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m ^ a = n ^ b) ∨ ¬ Irrational (alpha m)) →
  alpha m ≠ alpha n

/-- A rational-value specialization of four exponentials for independent integer bases. -/
def H2 : Prop := ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → 512 < max m n →
  (∀ a b : ℕ, 0 < a → 0 < b → m ^ a ≠ n ^ b) → ∀ x : ℝ, Irrational x →
    ¬ ∃ q r : ℚ, Real.exp (x * Real.log m) = q ∧ Real.exp (x * Real.log n) = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234516.main := by
  intro h1 h2 m n hm hmp hn hnp hne he
  by_cases hs : 512 < max m n
  · by_cases hr : (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m ^ a = n ^ b) ∨ ¬ Irrational (alpha m)
    · exact h1 m n hm hmp hn hnp hne hs hr he
    · have hI : Irrational (alpha m) := by by_contra h; exact hr (Or.inr h)
      have hPow : ∀ a b : ℕ, 0 < a → 0 < b → m ^ a ≠ n ^ b := by
        intro a b ha hb hab
        exact hr (Or.inl ⟨a, b, ha, hb, hab⟩)
      refine h2 m n hm hn hs hPow (alpha m) hI
        ⟨(ArithmeticFunction.sigma 1 m : ℚ) / (m + 1),
          (ArithmeticFunction.sigma 1 n : ℚ) / (n + 1), exp_alpha hm, ?_⟩
      rw [he]
      exact exp_alpha hn
  · exact hne (finite_injective hm hmp hn hnp (by omega) (by omega) he)

end OMA.R_oeis_a234516_R1
