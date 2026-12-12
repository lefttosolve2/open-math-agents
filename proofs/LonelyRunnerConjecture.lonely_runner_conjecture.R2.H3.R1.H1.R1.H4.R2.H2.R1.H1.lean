import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1
-- Credit: @PeytonNowlin

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H1`

Finite rational-point pigeonhole proof covering all `m ∈ [61, 1017]` and
`1 ≤ a, b, c, d ≤ 1023`.

The range `[61, 1017]` is partitioned into 88 adaptive buckets `[m_lo, m_hi]`.
For each bucket we exhibit `21` rational times `t_i = p_i / 65521` such that:
1. Every `t_i` clears every block speed `v ∈ [m_lo, m_hi + 13]` with `dist (t_i * v) 0 ≥ 1/19`.
2. Every speed `v ∈ [1, 1023]` fails on at most `5` of the `21` points.

Since `4 * 5 = 20 < 21`, by finite pigeonhole at least one of the `21` rational times
simultaneously clears all `14` block speeds and all `4` free speeds `a, b, c, d`.
-/

namespace LRC_H4_R2_H2_R1_H1

private def Q : ℕ := 65521

private def isSafe (p v : ℕ) : Bool :=
  let r := (v * p) % Q
  Nat.ble Q (19 * r) && Nat.ble (19 * r) (18 * Q)

private def isSafeRange (p lo hi : ℕ) : Bool :=
  let rec go (v fuel : ℕ) : Bool :=
    match fuel with
    | 0 => true
    | f + 1 => if isSafe p v then go (v + 1) f else false
  go lo (hi + 1 - lo)

private def countBad (pts : List ℕ) (v : ℕ) : ℕ :=
  match pts with
  | [] => 0
  | p :: tl => (if isSafe p v then 0 else 1) + countBad tl v

private def allSpeedsBound (pts : List ℕ) : Bool :=
  let rec go (v fuel : ℕ) : Bool :=
    match fuel with
    | 0 => true
    | f + 1 => if Nat.ble (countBad pts v) 5 then go (v + 1) f else false
  go 1 1023

private def allPtsBlockSafe (pts : List ℕ) (lo hi : ℕ) : Bool :=
  match pts with
  | [] => true
  | p :: tl => if isSafeRange p lo hi then allPtsBlockSafe tl lo hi else false

private def checkBucket (b : ℕ × ℕ × List ℕ) : Bool :=
  let (m_lo, m_hi, pts) := b
  Nat.ble 21 pts.length &&
  allPtsBlockSafe pts m_lo (m_hi + 13) &&
  allSpeedsBound pts

private def checkBuckets (bs : List (ℕ × ℕ × List ℕ)) : Bool :=
  match bs with
  | [] => true
  | b :: tl => if checkBucket b then checkBuckets tl else false

private def coversRange (bs : List (ℕ × ℕ × List ℕ)) (cur target : ℕ) : Bool :=
  match bs with
  | [] => Nat.ble (target + 1) cur
  | (m_lo, m_hi, _) :: tl =>
    if Nat.ble m_lo cur && Nat.ble cur m_hi then
      coversRange tl (m_hi + 1) target
    else false

-- Soundness bridge: `isSafe p v = true` implies `1/19 ≤ dist ((p/Q * v : ℝ) : UnitAddCircle) 0`.
private lemma unitAddCircle_dist_ge_of_mod19 (n : ℕ)
    (hlo : Q ≤ 19 * (n % Q)) (hhi : 19 * (n % Q) ≤ 18 * Q) :
    (1 : ℝ) / 19 ≤ dist (((n : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hQ : 0 < Q := by decide
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set q : ℕ := n / Q
  set r : ℕ := n % Q
  have hdiv : Q * q + r = n := Nat.div_add_mod n Q
  have hreal : (n : ℝ) / (Q : ℝ) = (q : ℝ) + (r : ℝ) / (Q : ℝ) := by
    field_simp [hQ0]
    have hdivR : (Q : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    linarith
  have hloR : (Q : ℝ) ≤ 19 * (r : ℝ) := by exact_mod_cast hlo
  have hhiR : 19 * (r : ℝ) ≤ 18 * (Q : ℝ) := by exact_mod_cast hhi
  have hr_ge : (1 : ℝ) / 19 ≤ (r : ℝ) / (Q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hQpos]; linarith
  have hr_le : (r : ℝ) / (Q : ℝ) ≤ 18 / 19 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]; linarith
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set k : ℤ := round ((n : ℝ) / (Q : ℝ))
  rcases le_or_gt k (q : ℤ) with hk | hk
  · have hkR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk
    have hge : (1 : ℝ) / 19 ≤ (n : ℝ) / (Q : ℝ) - (k : ℝ) := by linarith
    exact le_trans hge (le_abs_self _)
  · have hk1 : (q : ℤ) + 1 ≤ k := by omega
    have hkR : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hge : (1 : ℝ) / 19 ≤ -((n : ℝ) / (Q : ℝ) - (k : ℝ)) := by linarith
    exact le_trans hge (neg_le_abs _)

private lemma isSafe_spec (p v : ℕ) (h : isSafe p v = true) :
    (1 : ℝ) / 19 ≤ dist ((((p : ℝ) / (Q : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  simp only [isSafe, Bool.and_eq_true, Nat.ble_eq] at h
  have hmul : ((p : ℝ) / (Q : ℝ)) * (v : ℝ) = ((v * p : ℕ) : ℝ) / (Q : ℝ) := by
    push_cast; ring
  rw [hmul]
  exact unitAddCircle_dist_ge_of_mod19 (v * p) h.1 h.2

private lemma isSafeRange_go_spec (p : ℕ) :
    ∀ (fuel v w : ℕ), isSafeRange.go p v fuel = true → v ≤ w → w < v + fuel → isSafe p w = true
  | 0, _, _, _, h1, h2 => by omega
  | f + 1, v, w, h, h1, h2 => by
    simp only [isSafeRange.go] at h
    split at h
    · rename_i hs
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hs
      · exact isSafeRange_go_spec p f (v + 1) w h (by omega) (by omega)
    · cases h

private lemma isSafeRange_spec (p lo hi w : ℕ) (h : isSafeRange p lo hi = true)
    (h1 : lo ≤ w) (h2 : w ≤ hi) : isSafe p w = true :=
  isSafeRange_go_spec p (hi + 1 - lo) lo w h h1 (by omega)

private lemma allPtsBlockSafe_spec (pts : List ℕ) (lo hi : ℕ)
    (h : allPtsBlockSafe pts lo hi = true) :
    ∀ p ∈ pts, ∀ w, lo ≤ w → w ≤ hi → isSafe p w = true := by
  induction pts with
  | nil => intro p hp; cases hp
  | cons x tl ih =>
    simp only [allPtsBlockSafe] at h
    split at h
    · rename_i hx
      intro p hp w hw1 hw2
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact isSafeRange_spec p lo hi w hx hw1 hw2
      · exact ih h p hmem w hw1 hw2
    · cases h

private lemma allSpeedsBound_go_spec (pts : List ℕ) :
    ∀ (fuel v w : ℕ), allSpeedsBound.go pts v fuel = true → v ≤ w → w < v + fuel → countBad pts w ≤ 5
  | 0, _, _, _, h1, h2 => by omega
  | f + 1, v, w, h, h1, h2 => by
    simp only [allSpeedsBound.go] at h
    split at h
    · rename_i hb
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Nat.le_of_ble_eq_true hb
      · exact allSpeedsBound_go_spec pts f (v + 1) w h (by omega) (by omega)
    · cases h

private lemma allSpeedsBound_spec (pts : List ℕ) (h : allSpeedsBound pts = true)
    (w : ℕ) (hw1 : 1 ≤ w) (hw2 : w ≤ 1023) : countBad pts w ≤ 5 :=
  allSpeedsBound_go_spec pts 1023 1 w h hw1 (by omega)

private lemma pigeonhole_four (a b c d : ℕ) :
    ∀ (pts : List ℕ),
      countBad pts a + countBad pts b + countBad pts c + countBad pts d < pts.length →
      ∃ p ∈ pts, isSafe p a = true ∧ isSafe p b = true ∧ isSafe p c = true ∧ isSafe p d = true
  | [], h => by simp at h
  | p :: tl, h => by
    by_cases hgood : isSafe p a = true ∧ isSafe p b = true ∧ isSafe p c = true ∧ isSafe p d = true
    · exact ⟨p, List.mem_cons_self, hgood⟩
    · have hbad : (if isSafe p a then 0 else 1) + (if isSafe p b then 0 else 1) +
                  (if isSafe p c then 0 else 1) + (if isSafe p d then 0 else 1) ≥ 1 := by
        by_cases ha : isSafe p a = true <;>
        by_cases hb : isSafe p b = true <;>
        by_cases hc : isSafe p c = true <;>
        by_cases hd : isSafe p d = true <;>
        simp_all
      simp only [countBad, List.length_cons] at h
      obtain ⟨q, hq, hqs⟩ := pigeonhole_four a b c d tl (by omega)
      exact ⟨q, List.mem_cons_of_mem p hq, hqs⟩

private lemma solve_from_bucket (m_lo m_hi : ℕ) (pts : List ℕ)
    (hchk : checkBucket (m_lo, m_hi, pts) = true)
    (m a b c d : ℕ) (hm1 : m_lo ≤ m) (hm2 : m ≤ m_hi)
    (ha1 : 0 < a) (hb1 : 0 < b) (hc1 : 0 < c) (hd1 : 0 < d)
    (ha2 : a ≤ 1023) (hb2 : b ≤ 1023) (hc2 : c ≤ 1023) (hd2 : d ≤ 1023) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      (1 : ℝ) / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  simp only [checkBucket, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨hlen, hblk⟩, hspd⟩ := hchk
  have hba := allSpeedsBound_spec pts hspd a (by omega) ha2
  have hbb := allSpeedsBound_spec pts hspd b (by omega) hb2
  have hbc := allSpeedsBound_spec pts hspd c (by omega) hc2
  have hbd := allSpeedsBound_spec pts hspd d (by omega) hd2
  obtain ⟨p, hp_mem, hpa, hpb, hpc, hpd⟩ := pigeonhole_four a b c d pts (by omega)
  refine ⟨(p : ℝ) / (Q : ℝ), by positivity, fun v hv => ?_⟩
  rw [List.mem_append] at hv
  rcases hv with hv1 | hv2
  · rw [List.mem_range'] at hv1
    obtain ⟨j, hj, rfl⟩ := hv1
    exact isSafe_spec p (m + 1 * j)
      (allPtsBlockSafe_spec pts m_lo (m_hi + 13) hblk p hp_mem (m + 1 * j) (by omega) (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
    rcases hv2 with rfl | rfl | rfl | rfl
    · exact isSafe_spec p _ hpa
    · exact isSafe_spec p _ hpb
    · exact isSafe_spec p _ hpc
    · exact isSafe_spec p _ hpd

private lemma find_bucket (bs : List (ℕ × ℕ × List ℕ)) (cur target m : ℕ)
    (hcov : coversRange bs cur target = true)
    (hchk : checkBuckets bs = true)
    (hm1 : cur ≤ m) (hm2 : m ≤ target) :
    ∃ b ∈ bs, b.1 ≤ m ∧ m ≤ b.2.1 ∧ checkBucket b = true := by
  induction bs generalizing cur with
  | nil =>
    simp only [coversRange, Nat.ble_eq] at hcov
    omega
  | cons b tl ih =>
    rcases b with ⟨m_lo, m_hi, pts⟩
    simp only [checkBuckets] at hchk
    split at hchk
    · rename_i hcb
      simp only [coversRange] at hcov
      split at hcov
      · rename_i hrng
        simp only [Bool.and_eq_true, Nat.ble_eq] at hrng
        by_cases hle : m ≤ m_hi
        · exact ⟨(m_lo, m_hi, pts), List.mem_cons_self, by omega, hle, hcb⟩
        · obtain ⟨b', hb'_mem, hb'1, hb'2, hb'c⟩ := ih (m_hi + 1) hcov hchk (by omega)
          exact ⟨b', List.mem_cons_of_mem _ hb'_mem, hb'1, hb'2, hb'c⟩
      · cases hcov
    · cases hchk


private def buckets_0 : List (ℕ × ℕ × List ℕ) := [
  (61, 65, [58, 32381, 2205, 12810, 26477, 9286, 21626, 22614, 31966, 3279, 18916, 10672, 2449, 32098, 13193, 8246, 8126, 31554, 16729, 9150, 21897]),
  (66, 71, [54, 16678, 31689, 10827, 18648, 8132, 682, 25928, 28018, 14511, 1046, 29266, 10692, 2178, 22033, 16221, 8240, 26640, 9285, 9168, 13155]),
  (72, 75, [49, 8339, 9291, 681, 18421, 22033, 32056, 10834, 24515, 2177, 25782, 11107, 27671, 13194, 24620, 18542, 21489, 32098, 16229, 25977, 1905]),
  (76, 81, [47, 1771, 32506, 20949, 32447, 18556, 9405, 12719, 2633, 26584, 2721, 22034, 24520, 25978, 21173, 14516, 9530, 32102, 11107, 13057, 16846]),
  (82, 87, [44, 10625, 13005, 14521, 9302, 12740, 1090, 22416, 31485, 16083, 8231, 16620, 21489, 13465, 1226, 21761, 3239, 31803, 13330, 8059, 1769]),
  (88, 92, [21250, 41, 32165, 10959, 22376, 31859, 2314, 16259, 26680, 27832, 10518, 7319, 18664, 24696, 26543, 26390, 784, 1770, 3019, 27930, 16322]),
  (93, 98, [39, 21673, 15661, 8069, 2151, 31907, 29085, 18950, 2313, 18769, 21489, 26386, 1498, 16767, 8228, 21282, 16947, 26005, 2858, 28027, 13424]),
  (99, 106, [697, 13057, 21898, 2042, 31689, 16457, 9228, 31414, 16271, 21354, 32370, 22170, 28030, 18670, 26128, 10882, 16737, 1497, 18586, 13394, 26250]),
  (107, 115, [26029, 16457, 21898, 16050, 25920, 16322, 21528, 1257, 26133, 28202, 13379, 11055, 21181, 2482, 10682, 16865, 1498, 953, 9315, 12825, 32276]),
  (116, 124, [12740, 31825, 1769, 682, 28037, 26459, 10881, 10784, 16831, 21626, 21225, 24474, 32547, 32069, 1725, 9250, 26136, 12940, 22241, 16457, 31591]),
  (125, 139, [21898, 10800, 1076, 18820, 16457, 13057, 26058, 817, 25968, 32134, 9259, 8161, 9388, 21285, 13233, 16185, 22212, 16669, 12863, 1602, 18683]),
  (140, 146, [32165, 21761, 11021, 28171, 12960, 18622, 22174, 13220, 16457, 21489, 16873, 16093, 1498, 962, 31540, 2833, 9204, 10660, 18810, 1430, 13057]),
  (147, 155, [11232, 10881, 681, 16457, 28289, 1497, 8061, 21625, 28168, 22170, 31801, 13217, 25916, 31612, 13476, 24649, 32392, 18633, 21082, 2314, 15913]),
  (156, 170, [21898, 443, 16611, 29099, 16322, 21502, 12980, 28163, 1283, 26010, 21378, 16505, 1361, 26156, 24544, 954, 9275, 11017, 32097, 9386, 13058]),
  (171, 177, [1170, 21762, 12847, 1937, 32259, 8078, 29141, 16226, 954, 25882, 28153, 8121, 16051, 18537, 1226, 21167, 22367, 12921, 26386, 21279, 13354]),
  (178, 186, [27907, 21420, 21762, 26386, 9285, 16764, 9238, 1497, 32118, 25892, 8167, 12721, 26113, 2598, 24548, 22349, 1225, 15983, 26029, 31825, 22475]),
  (187, 195, [12740, 1771, 32506, 24548, 27914, 16487, 1071, 21541, 21646, 26249, 18506, 2472, 9385, 26433, 9241, 14579, 25906, 32149, 32370, 24466, 21354]),
  (196, 204, [21250, 21761, 1361, 13194, 2359, 9385, 12937, 21354, 11051, 16733, 13330, 29138, 18560, 32506, 31868, 32234, 9245, 31564, 22521, 13060, 16093]),
  (205, 213, [21898, 16324, 682, 1634, 22175, 32234, 13194, 1935, 12945, 16730, 18610, 21076, 26546, 24514, 18653, 14577, 15883, 13377, 22306, 1297, 28188]),
  (214, 225, [22464, 9385, 2160, 681, 11040, 32234, 13194, 16051, 1241, 21670, 9255, 24624, 21302, 16473, 9420, 29104, 13364, 13065, 7264, 1633, 12954]),
  (226, 234, [21898, 1755, 15930, 18937, 138, 32509, 1466, 13194, 9416, 31976, 27902, 10890, 2335, 8138, 26283, 21409, 31443, 28019, 13352, 24484, 22441]),
  (235, 246, [1409, 573, 21354, 7295, 28175, 9530, 26018, 13068, 16205, 1498, 13342, 28021, 16604, 28214, 21625, 10722, 32266, 8173, 18774, 13229, 24620])
]

private def buckets_1 : List (ℕ × ℕ × List ℕ) := [
  (247, 258, [1872, 31803, 21898, 22033, 28024, 32412, 1341, 24491, 8174, 16594, 32046, 14574, 9413, 2402, 22306, 26386, 26126, 32169, 16461, 22208, 12775]),
  (259, 267, [12740, 16335, 15861, 21225, 9239, 32540, 26422, 1361, 9272, 11017, 1533, 15983, 22357, 13467, 1090, 29107, 13071, 1785, 26273, 16050, 22033]),
  (268, 276, [10625, 32097, 10742, 1236, 16458, 21098, 13361, 12797, 8175, 25991, 10781, 1498, 28163, 13504, 22179, 28027, 12753, 31980, 14573, 2459, 18535]),
  (277, 283, [21779, 2851, 12803, 21631, 9407, 724, 31887, 10746, 24641, 26270, 8090, 12939, 16058, 22485, 15889, 27933, 31554, 18770, 31445, 22033, 1432]),
  (284, 295, [22464, 21781, 16071, 10753, 16457, 13347, 15967, 12817, 27970, 953, 24639, 27999, 32026, 2089, 26005, 18609, 22169, 13208, 1859, 21898, 8176]),
  (296, 304, [12740, 21783, 681, 2447, 2668, 21507, 26528, 11043, 7268, 16079, 22033, 8150, 25977, 15978, 9253, 28155, 1119, 15871, 16341, 26266, 28033]),
  (305, 311, [10625, 15884, 681, 21784, 9523, 1730, 16606, 3020, 10762, 8125, 2805, 31453, 27945, 12792, 16189, 28154, 31964, 26139, 11039, 26264, 18555]),
  (312, 323, [21198, 10736, 21525, 32097, 681, 12922, 28181, 32506, 25905, 1483, 2113, 14549, 28036, 28153, 26113, 16602, 8176, 21922, 8152, 26262, 18648]),
  (324, 335, [21761, 7269, 1427, 2237, 21353, 1089, 9263, 16061, 32505, 12926, 25914, 31831, 21490, 18788, 14571, 9289, 12773, 31732, 8177, 13396, 21919]),
  (336, 344, [25811, 13347, 21761, 29110, 32505, 32128, 2157, 1377, 2178, 12817, 22047, 31851, 8154, 8177, 16731, 10745, 1769, 31962, 24511, 18571, 12745]),
  (345, 353, [21250, 21135, 10752, 9530, 24466, 16457, 18918, 16211, 1721, 32369, 2479, 29131, 31875, 26258, 22042, 22306, 10901, 9241, 31696, 31424, 26409]),
  (354, 368, [22464, 2047, 21507, 1497, 10902, 16322, 31996, 15957, 18784, 9270, 13337, 18606, 24536, 1307, 32370, 25941, 13057, 26403, 14550, 16483, 22169]),
  (369, 380, [31768, 10902, 16321, 15971, 21516, 22441, 16611, 31686, 18782, 1253, 12810, 22033, 25984, 7290, 22322, 26254, 2319, 13193, 24624, 32102, 953]),
  (381, 389, [21250, 697, 13490, 32118, 13057, 11017, 26388, 28020, 16476, 22195, 2417, 21632, 9251, 1225, 32526, 7308, 26526, 10766, 21087, 1729, 8096]),
  (390, 401, [22464, 10881, 16071, 681, 7271, 2361, 18616, 12794, 26122, 13215, 21638, 27952, 8139, 8180, 8119, 21490, 21374, 1857, 9255, 25994, 32374]),
  (402, 412, [12740, 10881, 21179, 681, 16081, 21903, 1150, 32384, 28160, 21489, 18617, 26125, 1640, 16472, 18596, 31689, 26000, 29129, 25938, 21229, 8160]),
  (413, 423, [21902, 13057, 681, 32392, 8161, 26406, 16594, 1278, 28024, 21144, 24619, 1769, 18775, 1437, 29129, 10881, 32097, 21648, 8123, 9260, 12933]),
  (424, 431, [22464, 21901, 16322, 31512, 1906, 409, 13206, 27940, 16204, 12786, 18644, 22310, 24467, 32104, 2791, 13330, 21356, 9262, 2328, 31962, 2042]),
  (432, 445, [31768, 21900, 16321, 681, 26131, 22201, 16615, 25958, 14552, 32506, 21514, 2133, 27985, 1226, 8144, 18647, 21371, 28027, 31980, 24635, 13355]),
  (446, 459, [21198, 1771, 13347, 8145, 26250, 21761, 32506, 22045, 2066, 1361, 25994, 16609, 2212, 32234, 24525, 954, 27988, 18628, 27969, 16321, 32003]),
  (460, 467, [22464, 16321, 21897, 2313, 294, 1575, 25998, 16885, 10629, 29097, 32506, 18770, 26249, 18552, 8304, 2429, 31825, 26388, 2586, 16460, 10745]),
  (468, 473, [25811, 21898, 288, 2808, 12786, 16322, 3228, 15846, 31420, 22452, 11022, 32098, 28169, 26386, 24510, 9134, 16737, 22593, 26113, 28326, 7288])
]

private def buckets_2 : List (ℕ × ℕ × List ℕ) := [
  (474, 487, [21898, 700, 16322, 28167, 12928, 2220, 25899, 32245, 21190, 12875, 29128, 1806, 26113, 10796, 8148, 27993, 15960, 32114, 22033, 24528, 21499]),
  (488, 498, [10625, 13060, 21898, 681, 29128, 9219, 9275, 16196, 24529, 2425, 13194, 22033, 2291, 8166, 16593, 32126, 25984, 954, 15970, 22169, 25932]),
  (499, 506, [13347, 16457, 8166, 26114, 31695, 32388, 1089, 11188, 1846, 15914, 16594, 26401, 28017, 22632, 9260, 21898, 1978, 9535, 12782, 9386, 14553]),
  (507, 524, [21898, 10804, 12890, 953, 7287, 16051, 27964, 16326, 13342, 26119, 28161, 22192, 31974, 682, 28000, 8151, 16203, 26019, 1817, 18639, 14567]),
  (525, 535, [10625, 12847, 15967, 22471, 10726, 21898, 7287, 681, 16606, 28160, 21368, 31691, 31630, 27967, 9526, 1634, 16457, 9247, 1006, 13193, 24502]),
  (536, 553, [21898, 864, 29127, 9300, 32013, 18660, 985, 16457, 8168, 16186, 21498, 28021, 25959, 13064, 1107, 12925, 13209, 16039, 27970, 11029, 10772]),
  (554, 564, [13347, 16457, 12928, 10889, 21087, 31689, 21898, 32098, 25918, 32257, 953, 18778, 16187, 18597, 22170, 1781, 31743, 28022, 25987, 21241, 10756]),
  (565, 578, [22464, 31768, 21897, 16025, 10890, 545, 8183, 26400, 9385, 12933, 16457, 16052, 2095, 1515, 22194, 13343, 9287, 18615, 31989, 24507, 21626]),
  (579, 589, [21898, 22187, 26529, 31622, 29102, 21191, 28168, 28025, 32114, 21231, 18586, 25930, 16196, 12805, 25887, 24619, 1252, 16614, 27978, 21489, 10891]),
  (590, 597, [21898, 21020, 31478, 9259, 8169, 26393, 22033, 10748, 16747, 681, 14554, 16063, 26524, 2784, 31422, 15903, 26113, 12789, 18775, 31853, 28307]),
  (598, 611, [21250, 31768, 16071, 13069, 21761, 16019, 1650, 2088, 22033, 16469, 7274, 24550, 682, 9230, 9276, 10892, 12837, 13198, 16606, 1541, 21496]),
  (612, 625, [13069, 16321, 16601, 21504, 9218, 16185, 21228, 13345, 1934, 28028, 27968, 10892, 1506, 682, 32098, 11017, 1089, 13195, 28193, 22170, 9278]),
  (626, 636, [21898, 16322, 426, 2314, 18551, 32110, 28161, 29126, 1367, 26526, 16186, 8068, 953, 13195, 21374, 13070, 21762, 2099, 27985, 10740, 12928]),
  (637, 650, [21898, 16322, 682, 1653, 26400, 22190, 10727, 29126, 28001, 31828, 13057, 16746, 32370, 1769, 8183, 28030, 25977, 9267, 18598, 10760, 16594]),
  (651, 664, [16071, 10881, 29115, 24638, 16193, 13194, 954, 13331, 18643, 11026, 32235, 13057, 22181, 31992, 8147, 1415, 12857, 31797, 10781, 1817, 25981]),
  (665, 675, [15884, 21898, 696, 10881, 14555, 16196, 31861, 28156, 1089, 16051, 10718, 21497, 8172, 1682, 9395, 24625, 22470, 2469, 18643, 13345, 25985]),
  (676, 686, [21898, 22330, 31733, 13058, 1090, 2236, 12922, 9244, 1654, 21062, 10753, 9394, 31970, 24624, 26389, 24529, 14555, 27991, 1945, 24493, 1769]),
  (687, 700, [13057, 16601, 32370, 22170, 1246, 1818, 21356, 8161, 7275, 16203, 2105, 32122, 9273, 13338, 11022, 1914, 21762, 8126, 682, 13205, 28167]),
  (701, 717, [16071, 10881, 7275, 28009, 32370, 32097, 21636, 26124, 681, 22313, 1782, 27969, 25998, 24530, 1128, 18792, 16595, 26400, 10760, 12930, 28022]),
  (718, 730, [21198, 13057, 681, 2105, 32370, 13345, 10748, 16322, 18637, 21228, 16594, 18790, 11017, 1648, 27984, 26396, 7285, 9238, 25983, 32104, 8140]),
  (731, 740, [15884, 1260, 16458, 28024, 31853, 8162, 818, 24620, 22033, 18778, 7275, 21762, 25987, 26392, 21354, 16190, 11030, 12777, 22174, 31721, 2246]),
  (741, 747, [22464, 16321, 21501, 1361, 28024, 9129, 16606, 22580, 2314, 27912, 3012, 24620, 2746, 16063, 16871, 13479, 26113, 22033, 16458, 14633, 9390])
]

private def buckets_3 : List (ℕ × ℕ × List ℕ) := [
  (748, 757, [10625, 32097, 16322, 24630, 12803, 21077, 15959, 21136, 1089, 28160, 1933, 21363, 31961, 11028, 9231, 22170, 16066, 1232, 26249, 28025, 13337]),
  (758, 764, [1820, 697, 8078, 28160, 15836, 12787, 21225, 16322, 24618, 31458, 818, 31583, 11169, 26387, 10756, 18544, 21625, 32386, 13333, 9257, 14565]),
  (765, 777, [21902, 7285, 1975, 32518, 12842, 2232, 545, 9258, 25980, 21264, 18774, 10884, 2062, 8174, 31853, 16600, 21375, 18630, 1226, 16457, 24618]),
  (778, 784, [21901, 22714, 13546, 7257, 12795, 9521, 10747, 8102, 2042, 22042, 26549, 24794, 3037, 31825, 9270, 29125, 545, 32519, 16869, 2784, 13194]),
  (785, 797, [21901, 29116, 21225, 24483, 32118, 953, 16760, 8175, 13061, 31672, 13193, 32370, 1769, 25986, 12849, 10885, 16594, 1674, 21495, 22040, 12833]),
  (798, 814, [21901, 1236, 11021, 681, 29116, 16028, 18657, 22174, 28167, 32097, 26393, 13338, 12934, 8145, 16325, 16594, 1975, 8175, 28155, 26119, 10765]),
  (815, 831, [21900, 8185, 14556, 26120, 16191, 1130, 8126, 22328, 32260, 16606, 21248, 18782, 28154, 26250, 16074, 25995, 10887, 28018, 31990, 10782, 26390]),
  (832, 844, [21898, 14556, 8137, 21232, 2211, 12926, 31963, 9266, 8175, 32506, 18770, 22033, 16061, 9244, 25999, 1905, 25937, 32383, 817, 21768, 31694]),
  (845, 857, [22464, 21897, 7276, 26122, 24642, 702, 26398, 8166, 13341, 21625, 31974, 1944, 31747, 14573, 16733, 12927, 11028, 954, 16197, 10723, 28020]),
  (858, 874, [21898, 7276, 22327, 28000, 9269, 12931, 10889, 12886, 24556, 1914, 13337, 21376, 21252, 32099, 13201, 846, 32369, 25975, 9386, 31989, 16746]),
  (875, 887, [13347, 21761, 13066, 16185, 31708, 8176, 829, 28023, 682, 8130, 32256, 27991, 25994, 28181, 10742, 21213, 14556, 1503, 15983, 18641, 10766]),
  (888, 897, [1260, 16459, 24502, 22042, 18538, 545, 18559, 16321, 12805, 31575, 21124, 22170, 15880, 1361, 12732, 9386, 21898, 12922, 1923, 31973, 26113]),
  (898, 910, [2047, 21897, 7284, 32517, 21181, 1246, 12925, 12867, 18623, 1769, 31842, 9283, 10890, 2194, 31983, 11023, 25985, 27973, 21371, 25956, 18633]),
  (911, 923, [21898, 7284, 2091, 22324, 26385, 18614, 16457, 954, 27984, 10890, 31679, 16193, 16053, 681, 26256, 9274, 8159, 13057, 1947, 27964, 21495]),
  (924, 936, [21898, 288, 16322, 1920, 7284, 32247, 1089, 8177, 9245, 28185, 13195, 13057, 10762, 16739, 1497, 18775, 10890, 18605, 25977, 13348, 2203]),
  (937, 949, [21898, 7284, 32118, 703, 26255, 21231, 13194, 16594, 9385, 10753, 18637, 25994, 9237, 8134, 16321, 983, 16196, 28017, 8186, 21208, 29132]),
  (950, 959, [21898, 7284, 31719, 9394, 22441, 11017, 16322, 18920, 25901, 13194, 32097, 26529, 32370, 10755, 31619, 1935, 16457, 9258, 9209, 25983, 16730]),
  (960, 972, [21898, 7284, 9393, 8152, 18619, 22033, 15985, 16743, 1780, 823, 10757, 13057, 13340, 24625, 27979, 22186, 21178, 26254, 16605, 25985, 28018]),
  (973, 982, [21898, 14564, 682, 31710, 8161, 2361, 24516, 2227, 16604, 22316, 26254, 25989, 21118, 10715, 13193, 10759, 16054, 2496, 9393, 16186, 25895]),
  (983, 995, [13347, 12926, 16457, 8161, 545, 31691, 21898, 22177, 1671, 16189, 26121, 953, 9393, 18650, 8120, 2071, 14564, 27991, 22310, 11024, 26253]),
  (996, 1008, [21898, 12851, 16322, 31963, 26385, 1649, 11022, 1781, 18641, 21223, 22174, 16597, 681, 13331, 32379, 953, 28020, 14571, 10752, 9281, 26122]),
  (1009, 1017, [21898, 16322, 31715, 12931, 682, 16051, 21124, 29124, 2601, 10679, 22170, 2473, 13057, 15922, 8130, 15874, 9273, 18587, 13200, 27901, 18936])
]

private theorem check_buckets_0 : checkBuckets buckets_0 = true := by decide +kernel
private theorem cover_buckets_0 : coversRange buckets_0 61 246 = true := by decide +kernel

private theorem check_buckets_1 : checkBuckets buckets_1 = true := by decide +kernel
private theorem cover_buckets_1 : coversRange buckets_1 247 473 = true := by decide +kernel

private theorem check_buckets_2 : checkBuckets buckets_2 = true := by decide +kernel
private theorem cover_buckets_2 : coversRange buckets_2 474 747 = true := by decide +kernel

private theorem check_buckets_3 : checkBuckets buckets_3 = true := by decide +kernel
private theorem cover_buckets_3 : coversRange buckets_3 748 1017 = true := by decide +kernel

theorem H1_proof :
    ∀ m a b c d : ℕ, 61 ≤ m → m ≤ 1017 → 0 < a → 0 < b → 0 < c → 0 < d →
      a ≤ 1023 → b ≤ 1023 → c ≤ 1023 → d ≤ 1023 →
      2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
        (1 : ℝ) / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  intro m a b c d hm1 hm2 ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2 _
  by_cases h0 : m ≤ 246
  · obtain ⟨⟨m_lo, m_hi, pts⟩, _, h1, h2, hchk⟩ :=
      find_bucket buckets_0 61 246 m cover_buckets_0 check_buckets_0 hm1 h0
    exact solve_from_bucket m_lo m_hi pts hchk m a b c d h1 h2 ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
  · by_cases h1 : m ≤ 473
    · obtain ⟨⟨m_lo, m_hi, pts⟩, _, h1', h2', hchk⟩ :=
        find_bucket buckets_1 247 473 m cover_buckets_1 check_buckets_1 (by omega) h1
      exact solve_from_bucket m_lo m_hi pts hchk m a b c d h1' h2' ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
    · by_cases h2 : m ≤ 747
      · obtain ⟨⟨m_lo, m_hi, pts⟩, _, h1', h2', hchk⟩ :=
          find_bucket buckets_2 474 747 m cover_buckets_2 check_buckets_2 (by omega) h2
        exact solve_from_bucket m_lo m_hi pts hchk m a b c d h1' h2' ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
      · obtain ⟨⟨m_lo, m_hi, pts⟩, _, h1', h2', hchk⟩ :=
          find_bucket buckets_3 748 1017 m cover_buckets_3 check_buckets_3 (by omega) hm2
        exact solve_from_bucket m_lo m_hi pts hchk m a b c d h1' h2' ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2

end LRC_H4_R2_H2_R1_H1

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1.H1 :=
  LRC_H4_R2_H2_R1_H1.H1_proof
