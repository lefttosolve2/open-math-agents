import OMAStatements.S_oeis_a224299

/-!
The numerator iteration at an odd denominator is exactly the integer
`3u+d` map with starting point `-1`. Finite witnesses for a repeat are
checked by evaluating this integer map in the kernel.
-/

namespace OMA.R_oeis_a224299_R1

open Function OMA.S_oeis_a224299

private def denominator (m : ℕ) : ℤ := 2 * (m : ℤ) - 1

private def step (d u : ℤ) : ℤ :=
  if u % 2 = 0 then u / 2 else 3 * u + d

private theorem parity {d : ℤ} (hd : Odd d) (u : ℤ) :
    Even u ↔ Even ((u : ℚ) / (d : ℚ)).num := by
  let q := (u : ℚ) / (d : ℚ)
  have hd0 : d ≠ 0 := by
    obtain ⟨k, hk⟩ := hd
    omega
  obtain ⟨c, hu, hd'⟩ := Rat.num_den_mk hd0 (Rat.intCast_div_eq_divInt u d)
  change u = c * q.num at hu
  change d = c * (q.den : ℤ) at hd'
  have hc : Odd c := Int.Odd.of_mul_left (hd' ▸ hd)
  change Even u ↔ Even q.num
  rw [hu, Int.even_mul]
  simp [Int.not_even_iff_odd.mpr hc]

private theorem conjugate {d : ℤ} (hd : Odd d) (u : ℤ) :
    T ((u : ℚ) / (d : ℚ)) = (step d u : ℚ) / (d : ℚ) := by
  have hd0 : (d : ℚ) ≠ 0 := by
    obtain ⟨k, hk⟩ := hd
    exact_mod_cast (show d ≠ 0 by omega)
  unfold T step
  by_cases h : Even u
  · rw [if_pos ((parity hd u).mp h), if_pos (Int.even_iff.mp h)]
    rw [Rat.intCast_div u 2 (even_iff_two_dvd.mp h)]
    push_cast
    ring
  · rw [if_neg (fun he => h ((parity hd u).mpr he)), if_neg (Int.even_iff.not.mp h)]
    push_cast
    field_simp
    <;> ring

private theorem conjugate_iterate {d : ℤ} (hd : Odd d) (n : ℕ) (u : ℤ) :
    T^[n] ((u : ℚ) / (d : ℚ)) = ((step d)^[n] u : ℚ) / (d : ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, conjugate hd]

private def Periodic (d : ℤ) : Prop :=
  ∃ i j : ℕ, i < j ∧ (step d)^[i] (-1) = (step d)^[j] (-1)

private def shortStep (d u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else (3 * u + d) / 2

private theorem shortStep_lift {d : ℕ} (hd : d % 2 = 1) (u : ℕ) :
    ∃ t : ℕ, 0 < t ∧ (step (d : ℤ))^[t] (u : ℤ) = (shortStep d u : ℤ) := by
  by_cases h : u % 2 = 0
  · refine ⟨1, by decide, ?_⟩
    have hz : (u : ℤ) % 2 = 0 := by omega
    simp [step, shortStep, h, hz]
  · refine ⟨2, by decide, ?_⟩
    have hz : (u : ℤ) % 2 ≠ 0 := by omega
    have hm : (3 * (u : ℤ) + (d : ℤ)) % 2 = 0 := by omega
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply]
    simp [step, shortStep, h, hz, hm]

private def walk (d : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u =>
    if u % 2 = 0 then walk d n (u / 2) else walk d n ((3 * u + d) / 2)

private theorem walk_succ (d n u : ℕ) : walk d (n + 1) u = walk d n (shortStep d u) := by
  rw [walk, shortStep]
  split_ifs <;> rfl

private theorem walk_lift {d : ℕ} (hd : d % 2 = 1) (n u : ℕ) :
    ∃ t : ℕ, n ≤ t ∧ (step (d : ℤ))^[t] (u : ℤ) = (walk d n u : ℤ) := by
  induction n generalizing u with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := shortStep_lift hd u
    obtain ⟨s, hs, he'⟩ := ih (shortStep d u)
    exact ⟨s + t, by omega, by rw [iterate_add_apply, he, he', walk_succ]⟩

private def check (m code : ℕ) : Bool :=
  let d := 2 * m - 1
  let i := code % 4096
  let k := code / 4096
  let u := walk d i (m - 2)
  decide (0 < k) && (walk d k u == u)

private theorem check_sound {m code : ℕ} (hm : 2 ≤ m) (h : check m code = true) :
    Periodic (denominator m) := by
  let d := 2 * m - 1
  let i := code % 4096
  let k := code / 4096
  let u := walk d i (m - 2)
  obtain ⟨hk, he⟩ := Bool.and_eq_true_iff.mp h
  have hk' : 0 < k := of_decide_eq_true hk
  have hr : walk d k u = u := by simpa using he
  have hd : d % 2 = 1 := by dsimp [d]; omega
  have hden : (d : ℤ) = denominator m := by dsimp [d, denominator]; omega
  have hfirst : (step (d : ℤ))^[2] (-1) = (m - 2 : ℕ) := by
    have hz : (d : ℤ) - 3 = 2 * ((m - 2 : ℕ) : ℤ) := by dsimp [d]; omega
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply]
    simp only [iterate_one, step, show (-1 : ℤ) % 2 ≠ 0 by decide, if_false]
    rw [show (3 : ℤ) * -1 + d = (d : ℤ) - 3 by ring, hz]
    simp
  obtain ⟨t, _, ht⟩ := walk_lift hd i (m - 2)
  obtain ⟨s, hs, he'⟩ := walk_lift hd k u
  have hA : (step (d : ℤ))^[t + 2] (-1) = (u : ℤ) := by
    rw [iterate_add_apply, hfirst, ht]
  have hB : (step (d : ℤ))^[s + (t + 2)] (-1) = (u : ℤ) := by
    rw [iterate_add_apply, hA, he', hr]
  rw [← hden]
  exact ⟨t + 2, s + (t + 2), by omega, hA.trans hB.symm⟩

private def checkBlock (start : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs => check start c && checkBlock (start + 1) cs

private theorem checkBlock_sound {cs : List ℕ} {start m : ℕ} (h : checkBlock start cs = true)
    (hlo : start ≤ m) (hhi : m < start + cs.length) (hm : 2 ≤ m) : Periodic (denominator m) := by
  induction cs generalizing start with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : m = start
    · subst m
      exact check_sound hm hc
    · have hlen := List.length_cons (a := c) (as := cs)
      exact ih hs (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk0 {m : ℕ} (hlo : 2 ≤ m) (hhi : m < 34) : Periodic (denominator m) :=
  checkBlock_sound (start := 2) (cs := [4096, 12288, 16386, 8193, 24576, 16390, 12288, 28677,
      45069, 16389, 20480, 65536, 8197, 69639, 94210, 57345,
      32776, 24605, 16394, 81920, 45098, 20487, 73728, 155670,
      28672, 118821, 24590, 45069, 40974, 24624, 16392, 98304]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk1 {m : ℕ} (hlo : 34 ≤ m) (hhi : m < 66) : Periodic (denominator m) :=
  checkBlock_sound (start := 34) (cs := [122929, 20480, 40991, 245764, 32771, 155648, 180226, 8196,
      49210, 409619, 69644, 69666, 196662, 94220, 45056, 73767,
      57353, 28672, 86130, 32768, 434183, 213078, 24589, 118796,
      139268, 16386, 159744, 180243, 81937, 135191, 151554, 45141]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk2 {m : ℕ} (hlo : 66 ≤ m) (hhi : m < 98) : Periodic (denominator m) :=
  checkBlock_sound (start := 66) (cs := [106506, 147477, 12294, 294921, 557080, 73734, 65549, 139303,
      155656, 241718, 294928, 28676, 172032, 114818, 118791, 118784,
      364584, 24596, 192512, 180228, 45066, 69639, 98310, 114688,
      450586, 327690, 24600, 294916, 106554, 16387, 188416, 98327]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk3 {m : ℕ} (hlo : 98 ≤ m) (hhi : m < 130) : Periodic (denominator m) :=
  checkBlock_sound (start := 98) (cs := [98312, 577592, 61494, 122950, 417806, 327683, 20482, 278537,
      360540, 40971, 77855, 208951, 245763, 82069, 192550, 32774,
      270336, 32794, 155690, 438290, 102436, 180235, 118784, 221296,
      8205, 467040, 294938, 49210, 303126, 172035, 409611, 176175]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk4 {m : ℕ} (hlo : 130 ≤ m) (hhi : m < 162) : Periodic (denominator m) :=
  checkBlock_sound (start := 130) (cs := [147464, 69649, 417792, 180257, 69635, 73739, 184463, 196662,
      450571, 491532, 94215, 45060, 364585, 45057, 122887, 135210,
      73733, 168010, 81935, 57346, 81944, 122965, 57344, 147512,
      86071, 184329, 253952, 819226, 32777, 278616, 417875, 434176]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk5 {m : ℕ} (hlo : 162 ≤ m) (hhi : m < 194) : Periodic (denominator m) :=
  checkBlock_sound (start := 162) (cs := [237568, 98341, 213010, 204836, 258127, 24577, 208896, 131096,
      118825, 204859, 168023, 139265, 655360, 475139, 16402, 114703,
      53305, 159745, 61449, 90176, 180231, 49191, 553119, 81977,
      909316, 352297, 135191, 507942, 114761, 151599, 180328, 344119]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk6 {m : ℕ} (hlo : 194 ≤ m) (hhi : m < 226) : Periodic (denominator m) :=
  checkBlock_sound (start := 194) (cs := [45101, 356360, 81998, 106497, 90146, 426027, 147463, 770048,
      639015, 12295, 122889, 200719, 57353, 352285, 573494, 557062,
      761903, 213135, 28675, 131317, 491566, 65549, 36870, 852022,
      139291, 122892, 53271, 155656, 131072, 442371, 241735, 217216]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk7 {m : ℕ} (hlo : 226 ≤ m) (hhi : m < 258) : Periodic (denominator m) :=
  checkBlock_sound (start := 226) (cs := [327686, 73734, 196646, 282628, 28685, 192667, 565328, 172037,
      204804, 344116, 114818, 745472, 294917, 118806, 192521, 49163,
      61445, 180224, 360495, 364584, 450587, 819203, 49159, 573440,
      192520, 192512, 426008, 57352, 98318, 1073152, 184338, 45080]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk8 {m : ℕ} (hlo : 258 ≤ m) (hhi : m < 290) : Periodic (denominator m) :=
  checkBlock_sound (start := 258) (cs := [270408, 286724, 69656, 389262, 184330, 98307, 192585, 217243,
      41002, 82088, 319508, 450586, 73810, 737335, 327690, 114867,
      638981, 24630, 180224, 184355, 294983, 188433, 245872, 106584,
      1744909, 999445, 16399, 557130, 458805, 188425, 192525, 61507]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk9 {m : ℕ} (hlo : 290 ≤ m) (hhi : m < 322) : Periodic (denominator m) :=
  checkBlock_sound (start := 290) (cs := [98310, 483328, 311338, 98327, 123080, 516232, 577536, 442390,
      131099, 61524, 147533, 331785, 122883, 450560, 110623, 417806,
      114738, 122982, 327740, 602131, 725208, 20496, 323692, 413763,
      57378, 671810, 397386, 360540, 606299, 638979, 40962, 876585]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk10 {m : ℕ} (hlo : 322 ≤ m) (hhi : m < 354) : Periodic (denominator m) :=
  checkBlock_sound (start := 322) (cs := [77861, 77836, 241664, 548881, 208914, 913408, 794640, 245765,
      360633, 737372, 82033, 270413, 69687, 192574, 122880, 90149,
      32781, 127111, 393218, 270358, 721057, 524291, 32774, 606266,
      454749, 155708, 331802, 307213, 438275, 454720, 147704, 102452]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk11 {m : ℕ} (hlo : 354 ≤ m) (hhi : m < 386) : Periodic (denominator m) :=
  checkBlock_sound (start := 354) (cs := [344080, 770054, 180230, 372845, 458786, 118839, 303155, 282642,
      221214, 221194, 180226, 8205, 245827, 294956, 467040, 909339,
      254003, 294913, 290816, 69694, 49186, 638976, 1175554, 303104,
      294971, 344118, 172099, 471040, 884751, 409602, 622602, 163937]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk12 {m : ℕ} (hlo : 386 ≤ m) (hhi : m < 418) : Periodic (denominator m) :=
  checkBlock_sound (start := 386) (cs := [176128, 364740, 286722, 147474, 123012, 40963, 69671, 114693,
      442387, 417797, 397323, 245915, 180229, 471047, 229448, 69652,
      49152, 303149, 73730, 192576, 319501, 184580, 77855, 331781,
      196616, 925696, 426028, 450571, 98353, 786488, 491537, 376883]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk13 {m : ℕ} (hlo : 418 ≤ m) (hhi : m < 450) : Periodic (denominator m) :=
  checkBlock_sound (start := 418) (cs := [315398, 94225, 127030, 1036379, 45083, 278566, 630842, 364585,
      745472, 1204370, 45069, 569495, 180394, 122880, 946176, 209032,
      135243, 1196043, 884895, 73750, 327736, 385129, 167960, 147525,
      888883, 122922, 421900, 331776, 57356, 57405, 352337, 81944]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk14 {m : ℕ} (hlo : 450 ≤ m) (hhi : m < 482) : Periodic (denominator m) :=
  checkBlock_sound (start := 450) (cs := [1097815, 180382, 442376, 163840, 262349, 57350, 253969, 139379,
      147474, 213004, 278569, 86071, 557086, 98346, 184333, 192632,
      614467, 253960, 213099, 254054, 819209, 430114, 40962, 32786,
      1155377, 147474, 278577, 372965, 118795, 417875, 528394, 1093764]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk15 {m : ℕ} (hlo : 482 ≤ m) (hhi : m < 514) : Periodic (denominator m) :=
  checkBlock_sound (start := 482) (cs := [434186, 98314, 110676, 237578, 671750, 376848, 98345, 1130501,
      696346, 213054, 507919, 385129, 204800, 733255, 1105998, 258127,
      745483, 557088, 24594, 245876, 925812, 208905, 552969, 381038,
      131076, 274539, 458754, 118825, 696507, 286725, 204929, 655377]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk16 {m : ℕ} (hlo : 514 ≤ m) (hhi : m < 546) : Periodic (denominator m) :=
  checkBlock_sound (start := 514) (cs := [180258, 155679, 389162, 1495114, 139294, 294918, 569508, 655365,
      139373, 565257, 475143, 180565, 81984, 16398, 340150, 221262,
      114756, 389427, 598161, 53299, 73886, 876580, 159767, 311296,
      299022, 61456, 425999, 131100, 225283, 639061, 176130, 180225]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk17 {m : ℕ} (hlo : 546 ≤ m) (hhi : m < 578) : Periodic (denominator m) :=
  checkBlock_sound (start := 546) (cs := [1187898, 213047, 49203, 102465, 639040, 552994, 532480, 311301,
      81933, 418013, 286886, 909313, 770069, 1327140, 352297, 925901,
      1654791, 135198, 303162, 499731, 507944, 466944, 1949771, 114766,
      491663, 442408, 151569, 1130500, 491643, 180277, 864279, 434233]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk18 {m : ℕ} (hlo : 578 ≤ m) (hhi : m < 610) : Periodic (denominator m) :=
  checkBlock_sound (start := 578) (cs := [344097, 278538, 737356, 45090, 2154507, 917589, 356368, 471060,
      1064988, 81978, 331822, 647399, 106501, 1449984, 196756, 90150,
      311405, 819430, 426111, 864508, 372746, 147458, 770069, 426003,
      770078, 221233, 655362, 639015, 139377, 802819, 20495, 323633]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk19 {m : ℕ} (hlo : 610 ≤ m) (hhi : m < 642) : Periodic (denominator m) :=
  checkBlock_sound (start := 610) (cs := [962578, 122886, 585880, 1146884, 200860, 704698, 1544217, 57353,
      114708, 737468, 352285, 344064, 196813, 573443, 200824, 479375,
      557061, 1056835, 557155, 761857, 393223, 425987, 213044, 139292,
      163858, 73738, 266309, 712720, 131075, 360627, 1380407, 491566]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk20 {m : ℕ} (hlo : 642 ≤ m) (hhi : m < 674) : Periodic (denominator m) :=
  checkBlock_sound (start := 642) (cs := [434388, 573650, 65542, 487436, 1564753, 36864, 294931, 458830,
      851975, 122927, 467366, 139291, 2605056, 639023, 122892, 344084,
      127028, 53297, 45097, 491646, 155678, 237750, 753727, 131073,
      630857, 565278, 442403, 282783, 540794, 241735, 634908, 368710]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk21 {m : ℕ} (hlo : 674 ≤ m) (hhi : m < 706) : Periodic (denominator m) :=
  checkBlock_sound (start := 674) (cs := [217140, 1286242, 196635, 327771, 516102, 745520, 294921, 532485,
      479315, 196622, 434204, 434486, 282710, 708879, 163867, 28685,
      901153, 1130759, 192605, 1310887, 294958, 565328, 213013, 61577,
      172107, 974869, 69676, 204800, 98355, 1753262, 344116, 200704]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk22 {m : ℕ} (hlo : 706 ≤ m) (hhi : m < 738) : Periodic (denominator m) :=
  checkBlock_sound (start := 706) (cs := [188744, 114690, 495616, 540676, 745584, 688292, 266334, 294913,
      1548292, 729316, 118807, 225513, 409677, 192557, 315482, 1065004,
      49205, 1458176, 1052794, 118794, 229633, 1785946, 36864, 430267,
      909338, 360540, 393347, 827519, 294920, 1081385, 1495239, 450560]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk23 {m : ℕ} (hlo : 738 ≤ m) (hhi : m < 770) : Periodic (denominator m) :=
  checkBlock_sound (start := 738) (cs := [540928, 639134, 819202, 827438, 749583, 114702, 782379, 630836,
      81954, 307209, 81922, 192520, 1319115, 90138, 192521, 221184,
      1286158, 426017, 635058, 114748, 57435, 1228887, 209093, 98362,
      753685, 983151, 1073179, 2244664, 2064425, 184332, 442368, 667648]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk24 {m : ℕ} (hlo : 770 ≤ m) (hhi : m < 802) : Periodic (denominator m) :=
  checkBlock_sound (start := 770) (cs := [45079, 540746, 479270, 270412, 393338, 540715, 57398, 180331,
      684089, 69676, 692253, 663596, 389120, 540754, 675913, 184471,
      720936, 180358, 98311, 581781, 204871, 266254, 630857, 278533,
      217102, 974988, 688360, 41002, 139300, 114820, 81924, 127130]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk25 {m : ℕ} (hlo : 802 ≤ m) (hhi : m < 834) : Periodic (denominator m) :=
  checkBlock_sound (start := 802) (cs := [196614, 852017, 233554, 258255, 450672, 258247, 245942, 73810,
      892974, 884852, 737426, 491658, 1175964, 81994, 53354, 397318,
      114693, 1556502, 589889, 638987, 548934, 688131, 24642, 851988,
      786578, 90135, 684087, 1540165, 86049, 1597451, 807259, 295007]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk26 {m : ℕ} (hlo : 834 ≤ m) (hhi : m < 866) : Periodic (denominator m) :=
  checkBlock_sound (start := 834) (cs := [106960, 294925, 94242, 712868, 1339504, 245872, 282673, 1269771,
      106554, 262144, 442413, 1744909, 2302011, 1048607, 999428, 733276,
      3018761, 16398, 639000, 696338, 557218, 512271, 286783, 274487,
      155768, 950924, 188470, 536884, 1708145, 192525, 524431, 147488]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk27 {m : ℕ} (hlo : 866 ≤ m) (hhi : m < 898) : Periodic (denominator m) :=
  checkBlock_sound (start := 866) (cs := [61446, 856169, 253954, 270337, 409666, 1777698, 483342, 409755,
      1237216, 311376, 184320, 1568793, 98332, 303233, 528427, 123080,
      245807, 1851411, 516154, 884816, 483454, 577546, 327680, 237737,
      442368, 524386, 233885, 131099, 286734, 1835054, 61524, 434176]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk28 {m : ℕ} (hlo : 898 ≤ m) (hhi : m < 930) : Periodic (denominator m) :=
  checkBlock_sound (start := 898) (cs := [737425, 147497, 286738, 536624, 122883, 45056, 197248, 122885,
      180337, 344155, 811021, 266381, 672055, 110599, 745488, 295036,
      417816, 1343524, 761884, 344064, 172246, 139346, 123012, 471061,
      319494, 327720, 610391, 110685, 200826, 458832, 368642, 725208]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk29 {m : ℕ} (hlo : 930 ≤ m) (hhi : m < 962) : Periodic (denominator m) :=
  checkBlock_sound (start := 930) (cs := [180311, 614416, 20489, 409971, 897393, 323692, 450646, 340164,
      413704, 974863, 258097, 57378, 221250, 540710, 671782, 491797,
      737356, 397470, 229670, 1216539, 360520, 266240, 516123, 606244,
      1482893, 49284, 639096, 663713, 1327126, 40984, 962560, 917629]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk30 {m : ℕ} (hlo : 962 ≤ m) (hhi : m < 994) : Periodic (denominator m) :=
  checkBlock_sound (start := 962) (cs := [876555, 491595, 696338, 606300, 2711552, 376895, 77826, 311301,
      835634, 241702, 1142802, 610392, 548867, 696477, 172394, 208910,
      81958, 270396, 913435, 1589337, 786636, 794640, 45056, 352256,
      245773, 651421, 450710, 360633, 1040633, 1253528, 737432, 344301]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk31 {m : ℕ} (hlo : 994 ≤ m) (hhi : m < 1026) : Periodic (denominator m) :=
  checkBlock_sound (start := 994) (cs := [1949717, 82089, 163865, 606290, 270336, 1433600, 819450, 69687,
      475136, 1605684, 192574, 716860, 2289874, 122943, 344091, 491581,
      90171, 45167, 364634, 65554, 999561, 688393, 127049, 1433820,
      671868, 393254, 1179673, 344250, 270350, 200766, 811186, 720959]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk32 {m : ℕ} (hlo : 1026 ≤ m) (hhi : m < 1058) : Periodic (denominator m) :=
  checkBlock_sound (start := 1026) (cs := [2302050, 221279, 524372, 1261629, 1060878, 32770, 692224, 581763,
      606220, 2064434, 884908, 454749, 1163298, 688403, 155708, 1073251,
      499736, 331814, 1093802, 307220, 307219, 295076, 761916, 53283,
      729526, 1106207, 454680, 1146880, 1204333, 147596, 286733, 1138951]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk33 {m : ℕ} (hlo : 1058 ≤ m) (hhi : m < 1090) : Periodic (denominator m) :=
  checkBlock_sound (start := 1058) (cs := [102433, 1425468, 147586, 344064, 516232, 655479, 770130, 180224,
      245948, 180234, 983065, 532829, 372841, 778325, 401436, 458786,
      835706, 172161, 118786, 1163617, 147531, 303176, 606325, 1617925,
      565280, 721001, 1990696, 221214, 852144, 491860, 221184, 507928]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk34 {m : ℕ} (hlo : 1090 ≤ m) (hhi : m < 1122) : Periodic (denominator m) :=
  checkBlock_sound (start := 1090) (cs := [553127, 184385, 1409063, 245764, 8207, 622646, 213009, 245827,
      450841, 1458256, 294963, 245812, 598055, 466962, 213184, 389394,
      909312, 512122, 786758, 254104, 794731, 344436, 294927, 721138,
      541009, 290841, 327911, 311405, 69645, 573604, 725581, 49186]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk35 {m : ℕ} (hlo : 1122 ≤ m) (hhi : m < 1154) : Periodic (denominator m) :=
  checkBlock_sound (start := 1122) (cs := [901474, 934070, 639068, 655584, 761882, 1175694, 327680, 123062,
      303108, 466965, 700454, 294971, 1556485, 1990876, 344118, 557208,
      983045, 172050, 733358, 491540, 471184, 434199, 450661, 884737,
      90390, 573697, 409604, 659666, 901140, 622593, 634994, 512077]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk36 {m : ℕ} (hlo : 1154 ≤ m) (hhi : m < 1186) : Periodic (denominator m) :=
  checkBlock_sound (start := 1154) (cs := [163873, 1200270, 942712, 176272, 1130662, 1671174, 364651, 360540,
      790639, 287086, 376948, 57540, 147459, 1204341, 409628, 123012,
      1548430, 294941, 40986, 909433, 77890, 69654, 258174, 245868,
      114735, 1826816, 196610, 442387, 466953, 712839, 417807, 196893]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk37 {m : ℕ} (hlo : 1186 ≤ m) (hhi : m < 1218) : Periodic (denominator m) :=
  checkBlock_sound (start := 1186) (cs := [1294515, 397318, 434370, 708768, 245855, 1724649, 692303, 180225,
      491682, 1302613, 393296, 1053229, 1720325, 229448, 586114, 1450045,
      69686, 98378, 1056797, 49180, 467106, 663700, 303118, 991272,
      2334804, 36872, 1093690, 462879, 192817, 762322, 229487, 319501]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk38 {m : ℕ} (hlo : 1218 ≤ m) (hhi : m < 1250) : Periodic (denominator m) :=
  checkBlock_sound (start := 1218) (cs := [1458619, 720944, 184463, 2273460, 475158, 77855, 483335, 1376358,
      331920, 770448, 2334720, 196616, 237630, 761859, 925786, 1261640,
      770235, 426171, 344071, 393394, 450612, 2146386, 541260, 98377,
      802890, 491546, 786488, 1916971, 913562, 491563, 131123, 319583]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk39 {m : ℕ} (hlo : 1250 ≤ m) (hhi : m < 1282) : Periodic (denominator m) :=
  checkBlock_sound (start := 1250) (cs := [376855, 737305, 1228831, 315513, 393334, 196631, 94220, 368715,
      778423, 126985, 802859, 204870, 1036293, 286826, 270672, 45083,
      401510, 311363, 278786, 1343583, 1380539, 630864, 598084, 647173,
      364601, 958991, 766083, 745476, 294940, 1261889, 1204228, 1736704]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk40 {m : ℕ} (hlo : 1282 ≤ m) (hhi : m < 1314) : Periodic (denominator m) :=
  checkBlock_sound (start := 1282) (cs := [598052, 45060, 590058, 1032263, 569347, 475257, 663806, 180394,
      467332, 1278085, 122916, 229442, 753747, 946198, 798807, 794664,
      208957, 2301952, 159755, 135243, 704554, 852102, 1196050, 2723936,
      294931, 884847, 184558, 122899, 73742, 1454134, 933896, 327736]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk41 {m : ℕ} (hlo : 1314 ≤ m) (hhi : m < 1346) : Periodic (denominator m) :=
  checkBlock_sound (start := 1314) (cs := [368646, 237691, 385152, 1425811, 606224, 167964, 540693, 933984,
      147467, 2035816, 675891, 888883, 1187840, 229400, 122922, 962566,
      1355960, 421888, 1015904, 163884, 122921, 933921, 1220616, 24584,
      1876005, 2130156, 57405, 569405, 1028580, 352259, 1687670, 536755]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk42 {m : ℕ} (hlo : 1346 ≤ m) (hhi : m < 1378) : Periodic (denominator m) :=
  checkBlock_sound (start := 1346) (cs := [163858, 1249280, 73966, 1097830, 1974285, 295086, 180338, 1474617,
      2203709, 122898, 438479, 639050, 163862, 229511, 1773802, 262145,
      483508, 1769532, 28702, 720954, 1745126, 253969, 958559, 843847,
      139413, 139271, 720993, 147474, 737413, 131884, 213254, 577589]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk43 {m : ℕ} (hlo : 1378 ≤ m) (hhi : m < 1410) : Periodic (denominator m) :=
  checkBlock_sound (start := 1378) (cs := [90182, 278585, 417818, 696351, 86019, 270586, 524837, 557086,
      1179835, 360565, 98346, 90161, 344318, 184326, 450735, 94356,
      192679, 1245255, 225296, 614566, 688192, 1097767, 253963, 598267,
      737488, 212992, 192517, 2371725, 253990, 721010, 1114172, 819217]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk44 {m : ℕ} (hlo : 1410 ≤ m) (hhi : m < 1442) : Periodic (denominator m) :=
  checkBlock_sound (start := 1410) (cs := [434292, 245798, 430246, 917523, 1081442, 40966, 520192, 258221,
      32801, 1208622, 888905, 1155377, 1835008, 278606, 147474, 245771,
      921693, 159761, 917785, 766101, 372965, 372931, 401530, 118887,
      638986, 663713, 417836, 1114149, 1224885, 528385, 1269814, 454766]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk45 {m : ℕ} (hlo : 1442 ≤ m) (hhi : m < 1474) : Periodic (denominator m) :=
  checkBlock_sound (start := 1442) (cs := [1093638, 761920, 1363970, 434182, 1073470, 1491011, 98322, 876691,
      1818754, 110676, 716800, 483339, 237638, 364884, 327995, 671744,
      1212451, 843798, 376868, 786501, 1278181, 98345, 229715, 200790,
      1130545, 1597547, 245840, 696346, 352674, 934018, 213066, 1155216]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk46 {m : ℕ} (hlo : 1474 ≤ m) (hhi : m < 1506) : Periodic (denominator m) :=
  checkBlock_sound (start := 1474) (cs := [573505, 507994, 622702, 139268, 385051, 1232902, 369294, 204805,
      1057065, 147469, 733184, 1356041, 389294, 1105921, 131072, 196706,
      258064, 442545, 983493, 745494, 270628, 541038, 557098, 491648,
      1179947, 24615, 1065144, 872589, 245912, 94261, 319552, 925812]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk47 {m : ℕ} (hlo : 1506 ≤ m) (hhi : m < 1538) : Periodic (denominator m) :=
  checkBlock_sound (start := 1506) (cs := [983323, 1327128, 245804, 110602, 221500, 487424, 389588, 450621,
      381149, 705036, 1081416, 131073, 1434039, 2301955, 274454, 757766,
      1007634, 458759, 819200, 2064388, 118825, 1175561, 114871, 696393,
      123036, 458809, 286823, 884977, 946435, 204929, 2015252, 159894]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk48 {m : ℕ} (hlo : 1538 ≤ m) (hhi : m < 1570) : Periodic (denominator m) :=
  checkBlock_sound (start := 1538) (cs := [655385, 1622133, 1327291, 180326, 1613912, 950278, 167985, 311301,
      614400, 389213, 159769, 147502, 1495053, 2007116, 745881, 139301,
      737324, 2359374, 294931, 1122500, 114847, 569508, 151694, 364578,
      655381, 676121, 1532213, 139373, 57355, 540860, 565256, 303341]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk49 {m : ℕ} (hlo : 1570 ≤ m) (hhi : m < 1602) : Periodic (denominator m) :=
  checkBlock_sound (start := 1570) (cs := [442579, 475209, 651306, 786441, 180565, 467029, 761858, 81984,
      688266, 327951, 16402, 802849, 987326, 339982, 446619, 360510,
      221208, 1253376, 1097848, 114728, 2039998, 1474619, 389288, 540759,
      995520, 602128, 962613, 282808, 53272, 331819, 565331, 991252]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk50 {m : ℕ} (hlo : 1602 ≤ m) (hhi : m < 1634) : Periodic (denominator m) :=
  checkBlock_sound (start := 1602) (cs := [2777177, 999550, 876560, 2482404, 589886, 159767, 1142797, 1069176,
      311429, 143377, 1228873, 299022, 958885, 1146883, 61442, 1081553,
      241742, 426037, 737593, 565531, 131132, 868473, 610699, 225281,
      1458816, 688285, 639046, 720951, 598427, 176136, 999424, 540710]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk51 {m : ℕ} (hlo : 1634 ≤ m) (hhi : m < 1666) : Periodic (denominator m) :=
  checkBlock_sound (start := 1634) (cs := [360459, 614931, 1441925, 1187898, 794643, 802940, 213047, 1966099,
      1400894, 49234, 684105, 311373, 102415, 114806, 1196210, 639040,
      7872522, 614497, 553035, 1720466, 352346, 532492, 811358, 843937,
      311355, 319530, 1364702, 81933, 573520, 294955, 418013, 565694]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk52 {m : ℕ} (hlo : 1666 ≤ m) (hhi : m < 1698) : Periodic (denominator m) :=
  checkBlock_sound (start := 1666) (cs := [405870, 286756, 139305, 176208, 909350, 507910, 274462, 770069,
      926105, 1409363, 1327140, 1335335, 491644, 352258, 1101881, 233478,
      925723, 2555959, 49154, 1654812, 3743752, 180425, 135198, 221368,
      114824, 303193, 245793, 253956, 499838, 475429, 745474, 507944]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk53 {m : ℕ} (hlo : 1698 ≤ m) (hhi : m < 1730) : Periodic (denominator m) :=
  checkBlock_sound (start := 1698) (cs := [466950, 2088982, 466950, 1654951, 1351808, 1949771, 651314, 1265751,
      114738, 1831141, 1531915, 491663, 491533, 450708, 442372, 1114139,
      831587, 151561, 1277961, 1413243, 1130499, 2990295, 1474759, 491703,
      1130496, 606230, 180233, 2912256, 1540140, 864286, 1761289, 1098205]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk54 {m : ℕ} (hlo : 1730 ≤ m) (hhi : m < 1762) : Periodic (denominator m) :=
  checkBlock_sound (start := 1730) (cs := [434668, 1216642, 634920, 344079, 770171, 1130893, 278528, 786456,
      753675, 737349, 573484, 1064979, 45101, 81982, 1712135, 2154531,
      745632, 778264, 917797, 1163866, 1720638, 356368, 1077317, 819455,
      471040, 1982962, 2130093, 1064988, 1327405, 1523845, 82018, 778288]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk55 {m : ℕ} (hlo : 1762 ≤ m) (hhi : m < 1794) : Periodic (denominator m) :=
  checkBlock_sound (start := 1762) (cs := [1327151, 331777, 1908822, 1081348, 647325, 254067, 172109, 106498,
      2252834, 778265, 1449993, 852105, 880931, 196635, 2494679, 1188042,
      90123, 815219, 250261, 311329, 721027, 663565, 819270, 2244650,
      1912937, 425990, 491869, 479274, 864346, 462864, 479358, 372737]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk56 {m : ℕ} (hlo : 1794 ≤ m) (hhi : m < 1826) : Periodic (denominator m) :=
  checkBlock_sound (start := 1794) (cs := [319973, 1523966, 147525, 1134711, 782348, 770069, 786503, 639109,
      426003, 270348, 1343518, 770078, 1073330, 2465872, 221233, 2535845,
      344503, 655523, 2379783, 704564, 639015, 1249280, 1118372, 139343,
      721031, 1114337, 802993, 819336, 844028, 20495, 536658, 1392700]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk57 {m : ℕ} (hlo : 1826 ≤ m) (hhi : m < 1858) : Periodic (denominator m) :=
  checkBlock_sound (start := 1826) (cs := [323628, 704864, 753950, 962639, 975026, 958467, 368666, 1212590,
      590274, 585841, 1339524, 1351802, 1147079, 2023530, 197045, 200860,
      2064468, 589861, 704795, 1019999, 348358, 1544193, 413696, 589881,
      57367, 516167, 905432, 114708, 327775, 2810158, 737640, 1560600]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk58 {m : ℕ} (hlo : 1858 ≤ m) (hhi : m < 1890) : Periodic (denominator m) :=
  checkBlock_sound (start := 1858) (cs := [643179, 352288, 372795, 2285826, 344074, 864308, 884878, 196813,
      245790, 1327185, 573516, 2457756, 921685, 200754, 192595, 639277,
      479396, 807085, 2703577, 557075, 303671, 688256, 1056823, 2994221,
      434306, 557439, 1302548, 1556605, 761914, 778729, 1352240, 196763]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk59 {m : ℕ} (hlo : 1890 ≤ m) (hhi : m < 1922) : Periodic (denominator m) :=
  checkBlock_sound (start := 1890) (cs := [2638291, 630807, 426058, 1720320, 557198, 360454, 86152, 897029,
      139326, 631213, 909553, 163858, 909383, 901705, 73759, 2146364,
      884756, 450560, 540837, 2113705, 712780, 815456, 458833, 131103,
      1000115, 2236468, 360715, 1650944, 622873, 1380407, 1187898, 208927]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk60 {m : ℕ} (hlo : 1922 ≤ m) (hhi : m < 1954) : Periodic (denominator m) :=
  checkBlock_sound (start := 1922) (cs := [491561, 1179795, 1683543, 434208, 1434070, 49158, 573650, 270341,
      606322, 65554, 229462, 729213, 487504, 1474804, 1179882, 1564982,
      983234, 2760782, 36871, 610305, 114709, 294955, 999770, 196733,
      458756, 1999171, 1064980, 851975, 1483006, 1400949, 61440, 163955]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk61 {m : ℕ} (hlo : 1954 ≤ m) (hhi : m < 1986) : Periodic (denominator m) :=
  checkBlock_sound (start := 1954) (cs := [528598, 466945, 1380352, 1327148, 139279, 970793, 250267, 2605061,
      1040585, 1851496, 639000, 520617, 1306868, 122888, 860224, 151588,
      344366, 1261892, 1265860, 127059, 1417704, 1228981, 53270, 2211923,
      835593, 45086, 1507464, 983093, 491646, 1572864, 1818759, 155678]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk62 {m : ℕ} (hlo : 1986 ≤ m) (hhi : m < 2018) : Periodic (denominator m) :=
  checkBlock_sound (start := 1986) (cs := [1089908, 409744, 237646, 1638413, 307521, 753727, 716910, 786454,
      65545, 2383907, 344130, 630857, 229664, 458839, 565265, 626688,
      475205, 442403, 819246, 401571, 282633, 1040458, 49403, 540749,
      1344157, 2130026, 241718, 721025, 352541, 634900, 708830, 1327322]) (by decide +kernel) hlo hhi (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blk63 {m : ℕ} (hlo : 2018 ≤ m) (hhi : m < 2050) : Periodic (denominator m) :=
  checkBlock_sound (start := 2018) (cs := [368653, 860706, 1106033, 217105, 409871, 2719834, 1286175, 1302710,
      634971, 98326, 213206, 135237, 327691, 1433600, 127425, 516096,
      189095, 639002, 745480, 1347781, 294977, 294915, 638985, 1843261,
      532765, 1536064, 1179793, 479315, 647548, 3391547, 196646, 557069]) (by decide +kernel) hlo hhi (by omega)

set_option maxHeartbeats 4000000 in
private theorem finite_periodic {m : ℕ} (hlo : 1 ≤ m) (hhi : m ≤ 2049) :
    Periodic (denominator m) := by
  by_cases he : m = 1
  · subst m
    exact ⟨0, 2, by decide, by decide⟩
  let j := (m - 2) / 32
  have hj : j < 64 := by dsimp [j]; omega
  have hl : 32 * j + 2 ≤ m := by dsimp [j]; omega
  have hu : m < 32 * j + 34 := by dsimp [j]; omega
  clear_value j
  interval_cases j
  · exact blk0 hl hu
  · exact blk1 hl hu
  · exact blk2 hl hu
  · exact blk3 hl hu
  · exact blk4 hl hu
  · exact blk5 hl hu
  · exact blk6 hl hu
  · exact blk7 hl hu
  · exact blk8 hl hu
  · exact blk9 hl hu
  · exact blk10 hl hu
  · exact blk11 hl hu
  · exact blk12 hl hu
  · exact blk13 hl hu
  · exact blk14 hl hu
  · exact blk15 hl hu
  · exact blk16 hl hu
  · exact blk17 hl hu
  · exact blk18 hl hu
  · exact blk19 hl hu
  · exact blk20 hl hu
  · exact blk21 hl hu
  · exact blk22 hl hu
  · exact blk23 hl hu
  · exact blk24 hl hu
  · exact blk25 hl hu
  · exact blk26 hl hu
  · exact blk27 hl hu
  · exact blk28 hl hu
  · exact blk29 hl hu
  · exact blk30 hl hu
  · exact blk31 hl hu
  · exact blk32 hl hu
  · exact blk33 hl hu
  · exact blk34 hl hu
  · exact blk35 hl hu
  · exact blk36 hl hu
  · exact blk37 hl hu
  · exact blk38 hl hu
  · exact blk39 hl hu
  · exact blk40 hl hu
  · exact blk41 hl hu
  · exact blk42 hl hu
  · exact blk43 hl hu
  · exact blk44 hl hu
  · exact blk45 hl hu
  · exact blk46 hl hu
  · exact blk47 hl hu
  · exact blk48 hl hu
  · exact blk49 hl hu
  · exact blk50 hl hu
  · exact blk51 hl hu
  · exact blk52 hl hu
  · exact blk53 hl hu
  · exact blk54 hl hu
  · exact blk55 hl hu
  · exact blk56 hl hu
  · exact blk57 hl hu
  · exact blk58 hl hu
  · exact blk59 hl hu
  · exact blk60 hl hu
  · exact blk61 hl hu
  · exact blk62 hl hu
  · exact blk63 hl hu

/-- The unchecked odd denominators coprime to 3. -/
def H1 : Prop := ∀ m : ℕ, 2049 < m → ¬(3 : ℤ) ∣ denominator m → Periodic (denominator m)

/-- The unchecked odd denominators divisible by 3. -/
def H2 : Prop := ∀ m : ℕ, 2049 < m → (3 : ℤ) ∣ denominator m → Periodic (denominator m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224299.main := by
  intro h₁ h₂ m hm
  have hp : Periodic (denominator m) := by
    by_cases hb : m ≤ 2049
    · exact finite_periodic hm hb
    · by_cases h3 : (3 : ℤ) ∣ denominator m
      · exact h₂ m (by omega) h3
      · exact h₁ m (by omega) h3
  have hd : Odd (denominator m) := ⟨(m : ℤ) - 1, by simp [denominator]; ring⟩
  obtain ⟨i, j, hij, he⟩ := hp
  refine ⟨i, j, hij, ?_⟩
  have hr : (denominator m : ℚ) = 2 * (m : ℚ) - 1 := by simp [denominator]
  rw [← hr]
  change T^[i] (((-1 : ℤ) : ℚ) / (denominator m : ℚ)) =
    T^[j] (((-1 : ℤ) : ℚ) / (denominator m : ℚ))
  rw [conjugate_iterate hd, conjugate_iterate hd, he]

end OMA.R_oeis_a224299_R1
