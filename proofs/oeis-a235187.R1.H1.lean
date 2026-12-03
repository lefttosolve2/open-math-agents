import OMAReductions.R_oeis_a235187_R1
import Mathlib

namespace OMA.P_oeis_a235187_R1_H1

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

def MASK130 : ℕ := 170152392186162032610075049835446806700

def PRIM130 : ℕ := smallPrimes.prod

def isP (p : ℕ) : Bool :=
  if p ≤ 130 then MASK130 / 2 ^ p % 2 == 1
  else decide (p < 17161) && !(p % 2 == 0) && !(p % 3 == 0) && !(p % 5 == 0) && Nat.gcd p PRIM130 == 1

set_option maxRecDepth 4000 in
lemma small_char : ∀ p, p < 131 →
    (MASK130 / 2 ^ p % 2 = 1 ↔ (2 ≤ p ∧ ∀ m, m < p → 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

lemma small_mem_of_mask : ∀ r, r < 131 → MASK130 / 2 ^ r % 2 = 1 → r ∈ smallPrimes := by
  decide +kernel

lemma smallPrimes_spec : ∀ q ∈ smallPrimes, q ≤ 130 ∧ MASK130 / 2 ^ q % 2 = 1 := by
  decide +kernel

lemma prim130_pos : 0 < PRIM130 := by
  decide +kernel

lemma small_prime_iff (p : ℕ) (hp : p ≤ 130) : MASK130 / 2 ^ p % 2 = 1 ↔ p.Prime := by
  rw [small_char p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hm1 hd => h m hm1 hm2 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

lemma prime_dvd_list_prod {r : ℕ} (hr : r.Prime) :
    ∀ {l : List ℕ}, r ∣ l.prod → ∃ q ∈ l, r ∣ q
  | [], h => by simp at h; exact (hr.ne_one h).elim
  | q :: qs, h => by
    rw [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact ⟨q, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy1, hy2⟩ := prime_dvd_list_prod hr h2
      exact ⟨y, List.mem_cons_of_mem q hy1, hy2⟩

lemma isP_iff_prime (p : ℕ) (hp : p < 17161) : isP p = true ↔ p.Prime := by
  unfold isP
  split_ifs with hle
  · simpa using small_prime_iff p hle
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne, hp, true_and]
    constructor
    · rintro ⟨⟨⟨_, _⟩, _⟩, hg⟩
      by_contra hnp
      have hpos : 0 < p := by omega
      have hsq := Nat.minFac_sq_le_self hpos hnp
      have hr : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
      have hr130 : Nat.minFac p ≤ 130 := by
        by_contra hc
        have h131 := Nat.pow_le_pow_left (show 131 ≤ Nat.minFac p by omega) 2
        omega
      have hrM : MASK130 / 2 ^ (Nat.minFac p) % 2 = 1 :=
        (small_prime_iff _ hr130).mpr hr
      have hr_mem : Nat.minFac p ∈ smallPrimes :=
        small_mem_of_mask _ (by omega) hrM
      have hrP : Nat.minFac p ∣ PRIM130 := List.dvd_prod hr_mem
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
      rw [hg] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hprime
      have hndvd : ∀ d ∈ ([2, 3, 5] : List ℕ), p % d ≠ 0 := by
        intro d hd hmod
        have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        have hd_bounds : 2 ≤ d ∧ d ≤ 5 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          omega
        rcases hprime.eq_one_or_self_of_dvd d hd_dvd with h1 | h2 <;> omega
      refine ⟨⟨⟨hndvd 2 (by simp), hndvd 3 (by simp)⟩, hndvd 5 (by simp)⟩, ?_⟩
      by_contra hne
      have hdpos : 0 < Nat.gcd p PRIM130 :=
        Nat.gcd_pos_of_pos_right p prim130_pos
      let r := (Nat.gcd p PRIM130).minFac
      have hr : r.Prime := Nat.minFac_prime hne
      have hrd : r ∣ Nat.gcd p PRIM130 := Nat.minFac_dvd _
      have hrp : r ∣ p := dvd_trans hrd (Nat.gcd_dvd_left p PRIM130)
      have hrP : r ∣ PRIM130 := dvd_trans hrd (Nat.gcd_dvd_right p PRIM130)
      obtain ⟨q, hq_mem, hrq⟩ := prime_dvd_list_prod hr hrP
      have hq_spec := smallPrimes_spec q hq_mem
      have hq_prime : q.Prime := (small_prime_iff q hq_spec.1).mp hq_spec.2
      have hreq : r = q := (hq_prime.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
      have hr_lt : r < p := by omega
      rcases hprime.eq_one_or_self_of_dvd r hrp with r1 | rp
      · exact hr.ne_one r1
      · omega

def WIT82 : List (ℕ × ℕ) := [(3, 5), (5, 11), (7, 17), (11, 31), (13, 41), (17, 59), (19, 67), (23, 83), (29, 109), (31, 127), (37, 157), (41, 179), (43, 191), (47, 211), (53, 241), (59, 277), (61, 283), (67, 331), (71, 353), (73, 367), (79, 401), (83, 431), (89, 461), (97, 509), (101, 547), (103, 563), (107, 587), (109, 599), (113, 617), (127, 709), (131, 739), (137, 773), (139, 797), (149, 859), (151, 877), (157, 919), (163, 967), (167, 991), (179, 1063), (181, 1087), (191, 1153), (193, 1171), (197, 1201), (199, 1217), (211, 1297), (223, 1409), (229, 1447), (233, 1471), (241, 1523), (251, 1597), (257, 1621), (263, 1669), (269, 1723), (271, 1741), (277, 1787), (283, 1847), (313, 2081), (331, 2221), (337, 2269), (347, 2341), (367, 2477), (379, 2609), (383, 2647), (389, 2683), (401, 2749), (421, 2909), (431, 3001), (439, 3067), (443, 3109), (449, 3169), (461, 3259), (491, 3517), (523, 3761), (587, 4273), (593, 4339), (613, 4517), (617, 4549), (641, 4759), (773, 5869), (863, 6691), (941, 7417), (1019, 8101)]

def RANK82 : List (ℕ × ℕ) := WIT82.map (fun pr => (pr.2, pr.1 - 1))

def checkRanks : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, cur, cnt, (q, target) :: rest =>
    if cur == q then
      (cnt == target) && isP cur && checkRanks fuel (cur + 1) (cnt + 1) rest
    else
      checkRanks fuel (cur + 1) (if isP cur then cnt + 1 else cnt) ((q, target) :: rest)

lemma checkRanks_sound : ∀ (fuel cur cnt : ℕ) (ps : List (ℕ × ℕ)),
    checkRanks fuel cur cnt ps = true →
    cnt = Nat.count Nat.Prime cur →
    cur + fuel ≤ 17161 →
    ∀ pq ∈ ps, Nat.nth Nat.Prime pq.2 = pq.1
  | 0, _, _, [], _, _, _, _, hmem => by simp at hmem
  | 0, _, _, _ :: _, h, _, _, _, _ => by simp [checkRanks] at h
  | fuel + 1, cur, cnt, [], _, _, _, _, hmem => by simp at hmem
  | fuel + 1, cur, cnt, (q, target) :: rest, h, hcnt, hbound, pq, hmem => by
    have hcur_lt : cur < 17161 := by omega
    have hsucc_cnt : (if isP cur then cnt + 1 else cnt) = Nat.count Nat.Prime (cur + 1) := by
      rw [Nat.count_succ, hcnt]
      by_cases hp : cur.Prime
      · have his : isP cur = true := (isP_iff_prime cur hcur_lt).mpr hp
        simp [his, hp]
      · have his : isP cur = false := by
          cases hb : isP cur
          · rfl
          · exact (hp ((isP_iff_prime cur hcur_lt).mp hb)).elim
        simp [his, hp]
    rcases eq_or_ne cur q with rfl | hne
    · simp only [checkRanks, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hct, hqis⟩, hrest⟩ := h
      have hq_prime : cur.Prime := (isP_iff_prime cur hcur_lt).mp hqis
      have hcnt_q : Nat.count Nat.Prime cur = target := by rw [← hcnt, hct]
      have hnth_q : Nat.nth Nat.Prime target = cur := by rw [← hcnt_q]; exact Nat.nth_count hq_prime
      have hsucc_q : cnt + 1 = Nat.count Nat.Prime (cur + 1) := by simpa [hqis] using hsucc_cnt
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · exact hnth_q
      · exact checkRanks_sound fuel (cur + 1) (cnt + 1) rest hrest hsucc_q (by omega) pq hmem_rest
    · have hbeq : (cur == q) = false := beq_false_of_ne hne
      simp only [checkRanks, hbeq, Bool.false_eq_true, ↓reduceIte] at h
      exact checkRanks_sound fuel (cur + 1) (if isP cur then cnt + 1 else cnt)
        ((q, target) :: rest) h hsucc_cnt (by omega) pq hmem

set_option maxRecDepth 20000 in
lemma ranks_ok : checkRanks 8110 0 0 RANK82 = true := by
  decide +kernel

def checkWitPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: rest => decide (p < 17161) && isP p && checkWitPairs rest

lemma witPairs_ok : checkWitPairs WIT82 = true := by
  decide +kernel

lemma witPairs_sound : ∀ ps : List (ℕ × ℕ), checkWitPairs ps = true →
    ∀ pr ∈ ps, pr.1.Prime
  | [], _, _, h => by simp at h
  | (p, _) :: rest, h, pr, hmem => by
    simp only [checkWitPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp_lt, hp_is⟩, hrest⟩ := h
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · exact (isP_iff_prime p hp_lt).mp hp_is
    · exact witPairs_sound rest hrest pr hmem_rest

lemma wit82_valid : ∀ pr ∈ WIT82, pr.1.Prime ∧ OMA.S_oeis_a235187.pr pr.1 = pr.2 := by
  intro pr hmem
  have hp := witPairs_sound WIT82 witPairs_ok pr hmem
  have hmem_r : (pr.2, pr.1 - 1) ∈ RANK82 :=
    List.mem_map.mpr ⟨pr, hmem, rfl⟩
  have hnth := checkRanks_sound 8110 0 0 RANK82 ranks_ok (Nat.count_zero Nat.Prime).symm (by omega)
    (pr.2, pr.1 - 1) hmem_r
  exact ⟨hp, hnth⟩

def witIdx : List ℕ := [
    0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 4, 3, 5, 4, 3, 1, 2, 0, 1, 2, 0, 1, 2, 3, 3, 4, 8, 5, 6, 3, 1, 9, 0, 8, 2, 13, 1, 2, 0, 1,
    4, 8, 3, 6, 3, 5, 9, 0, 1, 2, 0, 1, 4, 0, 11, 6, 3, 3, 4, 14, 5, 9, 0, 1, 9, 30, 3, 4, 15, 1, 6, 3, 6, 4, 13, 5, 2, 3, 1, 2,
    0, 1, 2, 15, 3, 6, 3, 7, 6, 13, 1, 2, 30, 3, 10, 0, 5, 12, 8, 3, 4, 3, 3, 4, 24, 5, 2, 13, 3, 4, 0, 1, 2, 0, 1, 4, 3, 5, 4, 3,
    1, 2, 3, 3, 4, 42, 8, 6, 3, 9, 36, 8, 6, 9, 3, 1, 10, 0, 11, 2, 13, 1, 4, 3, 3, 32, 13, 6, 6, 13, 17, 17, 0, 1, 9, 0, 3, 4, 8, 9,
    4, 3, 7, 6, 14, 6, 2, 8, 1, 2, 38, 3, 6, 0, 1, 12, 13, 3, 4, 3, 19, 9, 3, 6, 2, 15, 1, 2, 0, 1, 6, 8, 3, 4, 13, 15, 16, 0, 6, 9,
    13, 8, 12, 3, 1, 6, 24, 3, 4, 30, 1, 9, 3, 7, 4, 13, 1, 2, 0, 1, 17, 40, 5, 4, 14, 13, 10, 0, 1, 17, 0, 3, 2, 3, 9, 4, 8, 5, 25, 24,
    14, 17, 0, 8, 2, 13, 9, 10, 0, 1, 12, 8, 6, 25, 13, 5, 9, 8, 6, 10, 15, 8, 12, 14, 17, 4, 8, 6, 20, 49, 13, 2, 33, 1, 2, 13, 3, 4, 49, 11,
    6, 3, 13, 27, 3, 17, 2, 3, 1, 2, 37, 3, 4, 33, 7, 6, 3, 7, 16, 24, 6, 2, 13, 1, 4, 0, 5, 4, 8, 3, 4, 3, 8, 4, 13, 1, 2, 14, 3, 9,
    0, 1, 2, 14, 3, 4, 3, 5, 6, 3, 13, 2, 14, 3, 4, 0, 1, 6, 8, 7, 36, 37, 8, 6, 13, 1, 20, 13, 11, 19, 42, 16, 6, 15, 1, 12, 24, 3, 25, 13,
    19, 17, 8, 9, 2, 15, 1, 20, 0, 21, 4, 8, 3, 32, 3, 1, 9, 0, 6, 2, 13, 3, 4, 0, 11, 6, 24, 6, 4, 24, 5, 9, 13, 1, 12, 14, 8, 4, 8, 13,
    6, 3, 10, 16, 37, 1, 2, 3, 14, 17, 0, 17, 2, 15, 1, 4, 3, 3, 9, 24, 5, 10, 8, 7, 17, 0, 1, 19, 0, 3, 12, 3, 5, 6, 14, 13, 27, 0, 1, 34,
    0, 3, 10, 3, 10, 32, 42, 5, 12, 30, 6, 20, 0, 8, 9, 14, 3, 4, 3, 1, 32, 13, 6, 43, 13, 5, 9, 0, 1, 2, 15, 3, 4, 3, 13, 19, 3, 7, 12, 3,
    6, 9, 0, 1, 2, 47, 3, 16, 8, 10, 6, 13, 7, 27, 3, 15, 9, 13, 3, 2, 14, 5, 19, 0, 1, 6, 13, 3, 4, 13, 1, 9, 3, 3, 4, 14, 8, 2, 3, 1,
    20, 24, 3, 41, 24, 1, 16, 13, 14, 4, 13, 5, 6, 3, 3, 4, 24, 11, 4, 42, 13, 20, 0, 1, 2, 0, 1, 2, 14, 3, 6, 37, 5, 12, 14, 6, 9, 38, 8, 25,
    42, 9, 10, 49, 3, 4, 8, 5, 25, 13, 5, 23, 15, 8, 9, 13, 1, 10, 3, 11, 4, 33, 6, 12, 3, 1, 2, 8, 3, 9, 47, 5, 6, 24, 9, 17, 3, 8, 9, 3,
    21, 2, 8, 3, 12, 0, 1, 2, 8, 7, 23, 38, 15, 6, 49, 6, 53, 3, 6, 41, 14, 5, 4, 24, 1, 6, 37, 3, 4, 13, 5, 17, 3, 11, 19, 13, 16, 12, 0, 1,
    19, 3, 11, 4, 30, 1, 2, 0, 1, 17, 0, 3, 2, 14, 7, 17, 37, 5, 27, 13, 6, 9, 8, 9, 4, 13, 9, 4, 15, 11, 12, 8, 7, 9, 49, 14, 9, 38, 11, 10,
    15, 13, 19, 14, 17, 19, 24, 6, 39, 37, 6, 16, 30, 6, 17, 47, 5, 6, 8, 1, 29, 13, 3, 4, 14, 22, 29, 3, 7, 12, 0, 1, 2, 0, 1, 45, 50, 3, 6, 37,
    5, 29, 0, 6, 9, 13, 9, 4, 3, 3, 4, 24, 3, 4, 13, 1, 2, 8, 14, 4, 0, 1, 2, 0, 1, 4, 38, 8, 6, 3, 6, 10, 69, 6, 9, 47, 8, 16, 8, 9,
    17, 8, 11, 16, 3, 13, 17, 8, 9, 4, 13, 1, 2, 0, 1, 4, 13, 3, 6, 3, 5, 20, 0, 6, 2, 37, 3, 4, 0, 11, 12, 8, 3, 4, 3, 5, 9, 0, 1, 2,
    42, 3, 4, 0, 1, 6, 3, 6, 34, 14, 5, 2, 8, 1, 10, 14, 3, 4, 8, 24, 6, 3, 7, 9, 24, 15, 9, 13, 1, 10, 0, 13, 4, 15, 3, 6, 3, 3, 4, 13,
    6, 9, 14, 18, 9, 0, 8, 2, 30, 1, 4, 24, 11, 6, 13, 13, 23, 14, 8, 17, 37, 1, 16, 30, 3, 17, 38, 6, 6, 13, 14, 20, 30, 8, 45, 15, 3, 4, 14, 3,
    12, 13, 3, 9, 49, 17, 9, 15, 1, 9, 0, 8, 17, 40, 11, 4, 24, 14, 12, 47, 1, 16, 62, 3, 10, 38, 9, 6, 24, 13, 12, 40, 6, 12, 13, 13, 2, 14, 3, 4,
    15, 5, 17, 8, 7, 23, 3, 10, 16, 37, 1, 2, 0, 1, 4, 0, 9, 2, 3, 1, 4, 3, 5, 9, 42, 28, 9, 8, 9, 9, 42, 8, 10, 3, 28, 12, 8, 13, 12, 13,
    6, 23, 47, 6, 25, 13, 26, 2, 14, 9, 4, 13, 6, 6, 14, 50, 29, 3, 21, 25, 14, 10, 6, 24, 11, 41, 13, 13, 25, 3, 36, 27, 15, 1, 2, 0, 1, 4, 0, 9,
    6, 3, 3, 4, 24, 6, 2, 33, 1, 10, 14, 5, 20, 8, 1, 6, 37, 7, 4, 13, 5, 9, 3, 7, 56, 14, 1, 2, 40, 3, 43, 66, 5, 16, 13, 13, 17, 3, 6, 9,
    0, 16, 2, 3, 1, 12, 24, 5, 4, 24, 6, 48, 3, 9, 36, 37, 9, 2, 3, 3, 4, 8, 11, 6, 13, 1, 29, 0, 3, 2, 13, 1, 10, 14, 7, 6, 8, 6, 34, 14,
    31, 10, 30, 8, 9, 13, 10, 23, 49, 7, 12, 13, 8, 9, 14, 5, 27, 15, 11, 12, 0, 1, 17, 24, 24, 4, 3, 11, 6, 3, 6, 2, 30, 3, 25, 59, 9, 6, 0, 9,
    12, 3, 3, 9, 3, 5, 2, 13, 3, 12, 37, 5, 29, 0, 7, 23, 3, 10, 4, 13, 6, 2, 14, 1, 12, 0, 5, 2, 8, 9, 4, 24, 5, 12, 13, 19, 10, 3, 3, 4,
    15, 9, 6, 15, 7, 41, 8, 13, 9, 24, 1, 2, 0, 1, 4, 50, 3, 35, 3, 7, 19, 8, 6, 9, 24, 1, 9, 0, 9, 2, 13, 1, 2, 0, 1, 4, 24, 5, 39, 3,
    5, 9, 42, 6, 17, 15, 18, 10, 3, 17, 32, 3, 6, 12, 14, 37, 16, 0, 1, 17, 13, 3, 4, 8, 9, 6, 3, 10, 34, 42, 17, 20, 8, 1, 10, 0, 16, 25, 15, 3,
    23, 38, 5, 6, 13, 6, 9, 14, 30, 17, 37, 16, 12, 14, 10, 4, 24, 13, 44, 13, 1, 16, 30, 3, 17, 15, 5, 10, 0, 1, 12, 33, 13, 4, 42, 21, 10, 3, 6, 4,
    37, 5, 6, 40, 7, 43, 8, 8, 9, 37, 13, 9, 3, 11, 10, 51, 17, 2, 3, 13, 4, 8, 6, 6, 42, 15, 20, 0, 18, 2, 13, 3, 4, 14, 28, 6, 13, 6, 32, 3,
    14, 27, 8, 1, 2, 13, 3, 4, 0, 19, 6, 3, 3, 4, 3, 17, 2, 13, 1, 2, 0, 1, 2, 0, 1, 35, 33, 3, 4, 66, 6, 9, 0, 8, 10, 14, 8, 2, 3, 1,
    4, 49, 3, 12, 13, 1, 9, 8, 7, 19, 13, 5, 6, 0, 13, 12, 8, 11, 4, 24, 14, 10, 76, 1, 17, 13, 3, 16, 8, 9, 6, 38, 10, 12, 49, 1, 17, 0, 16, 44,
    51, 9, 2, 24, 3, 4, 8, 5, 9, 59, 19, 16, 8, 9, 10, 0, 1, 27, 30, 28, 20, 8, 14, 61, 14, 1, 16, 0, 6, 39, 50, 3, 4, 49, 9, 12, 24, 6, 20, 30,
    22, 23, 3, 1, 2, 14, 3, 4, 15, 13, 6, 3, 7, 41, 49, 6, 17, 3, 1, 17, 13, 9, 4, 8, 30, 20, 3, 7, 41, 24, 15, 16, 3, 34, 17, 0, 1, 2, 24, 10,
    36, 33, 5, 6, 13, 6, 29, 3, 3, 4, 15, 9, 6, 33, 9, 43, 38, 8, 34, 13, 1, 34, 30, 15, 4, 14, 13, 6, 0, 7, 19, 37, 3, 16, 47, 17, 17, 0, 6, 12,
    13, 3, 20, 33, 24, 43, 13, 3, 4, 14, 13, 9, 30, 9, 2, 42, 5, 16, 0, 1, 55, 13, 3, 4, 30, 5, 10, 3, 16, 12, 37, 8, 12, 8, 1, 23, 38, 11, 16, 37,
    5, 2, 40, 7, 54, 13, 8, 6, 14, 7, 20, 3, 8, 12, 30, 6, 35, 47, 11, 25, 0, 13, 16, 14, 14, 4, 37, 5, 4, 13, 1, 27, 0, 7, 2, 15, 3, 10, 3, 10,
    6, 42, 6, 9, 30, 29, 9, 0, 11, 10, 52, 10, 4, 3, 9, 17, 33, 3, 16, 47, 15, 9, 8, 9, 10, 0, 18, 12, 14, 19, 23, 52, 11, 4, 14, 6, 16, 8, 3, 17,
    42, 5, 16, 49, 10, 17, 13, 13, 12, 13, 13, 29, 3, 3, 2, 15, 1, 2, 0, 1, 6, 8, 5, 4, 37, 29, 2, 3, 3, 4, 0, 5, 2, 14, 3, 23, 24, 14, 9, 64,
    1, 17, 3, 3, 9, 13, 13, 2, 30, 14, 4, 8, 8, 16, 13, 14, 2, 38, 11, 9, 15, 5, 6, 40, 17, 19, 13, 8, 9, 50, 14, 10, 77, 22, 12, 47, 9, 2, 47, 3,
    19, 33, 5, 6, 13, 17, 35, 0, 1, 9, 0, 26, 23, 3, 21, 12, 8, 3, 6, 47, 5, 9, 40, 8, 10, 13, 9, 27, 70, 10, 41, 13, 3, 4, 13, 5, 2, 30, 1, 2,
    37, 3, 4, 0, 1, 6, 3, 3, 9, 42, 6, 2, 15, 1, 4, 47, 8, 6, 24, 7, 6, 24, 18, 12, 37, 1, 9, 14, 11, 17, 15, 1, 6, 14, 3, 4, 49, 16, 9, 3,
    13, 10, 14, 1, 2, 0, 1, 10, 8, 3, 6, 24, 5, 16, 14, 14, 9, 13, 16, 4, 14, 17, 2, 66, 3, 12, 37, 5, 6, 30, 14, 16, 13, 15, 9, 0, 26, 17, 3, 11,
    12, 8, 13, 6, 24, 1, 16, 0, 9, 17, 79, 3, 19, 71, 1, 12, 13, 3, 27, 14, 5, 9, 14, 24, 10, 52, 17, 4, 33, 13, 6, 13, 3, 4, 66, 5, 9, 37, 7, 17,
    13, 8, 10, 24, 1, 12, 3, 11, 12, 50, 6, 34, 30, 7, 17, 0, 1, 16, 30, 3, 4, 33, 5, 20, 3, 6, 20, 14, 34, 9, 13, 1, 16, 3, 3, 4, 38, 5, 6, 3,
    28, 27, 0, 8, 2, 15, 1, 29, 3, 11, 12, 37, 5, 6, 42, 35, 34, 0, 6, 10, 14, 3, 4, 3, 9, 6, 81, 3, 4, 14, 5, 9, 0, 1, 2, 42, 34, 4, 0, 1,
    19, 3, 7, 12, 47, 13, 2, 8, 6, 53, 0, 5, 19, 24, 7, 17, 40, 5, 9, 13, 6, 20, 13, 8, 54, 13, 9, 4, 33, 26, 12, 52, 7, 25, 13, 17, 9, 3, 15, 19,
    0, 1, 2, 24, 13, 29, 24, 22, 25, 50, 6, 27, 3, 3, 9, 47, 3, 10, 14, 9, 6, 8, 8, 67, 13, 14, 9, 3, 16, 2, 13, 13, 12, 14, 7, 45, 8, 7, 9, 71,
    17, 39, 38, 6, 12, 13, 13, 20, 14, 21, 4, 50, 3, 4, 37, 5, 2, 13, 8, 9, 13, 18, 6, 0, 1, 12, 3, 3, 12, 30, 17, 29, 47, 7, 57, 0, 9, 17, 8, 9,
    36, 33, 5, 6, 13, 5, 17, 30, 7, 36, 13, 9, 4, 15, 17, 6, 38, 7, 12, 64, 1, 2, 14, 3, 4, 37, 5, 16, 3, 1, 19, 24, 19, 4, 24, 1, 10, 3, 3, 4,
    47, 1, 2, 3, 3, 4, 8, 8, 9, 3, 1, 58, 3, 11, 12, 15, 1, 2, 47, 11, 17, 13, 6, 6, 14, 14, 17, 13, 6, 12, 14, 3, 4, 8, 9, 6, 8, 13, 20, 37,
    14, 9, 13, 1, 25, 14, 3, 17, 24, 1, 19, 40, 7, 20, 24, 5, 35, 30, 7, 2, 59, 1, 4, 24, 10, 6, 8, 5, 27, 13, 13, 9, 33, 30, 10, 38, 18, 10, 3, 13,
    36, 37, 6, 72, 30, 6, 16, 13, 9, 36, 52, 9, 19, 3, 36, 4, 8, 5, 39, 66, 1, 2, 0, 1, 2, 15, 16, 6, 3, 7, 6, 38, 6, 9, 3, 6, 10, 30, 16, 10,
    50, 1, 12, 24, 3, 4, 24, 6, 6, 3, 15, 16, 13, 1, 2, 0, 1, 4, 0, 17, 12, 3, 3, 27, 14, 6, 39, 13, 8, 9, 14, 9, 17, 70, 9, 12, 24, 10, 57, 24,
    13, 16, 13, 3, 2, 15, 3, 16, 15, 7, 56, 38, 7, 27, 24, 13, 20, 14, 3, 10, 47, 5, 4, 8, 7, 4, 37, 7, 25, 30, 46, 2, 13, 3, 9, 38, 5, 10, 0, 1,
    12, 37, 8, 4, 3, 6, 27, 3, 7, 2, 50, 1, 2, 8, 7, 4, 52, 5, 6, 3, 38, 9, 14, 18, 9, 59, 13, 20, 3, 9, 17, 8, 16, 16, 3, 14, 20, 8, 9, 17,
    13, 1, 17, 0, 21, 23, 50, 3, 6, 14, 5, 27, 15, 6, 34, 14, 10, 23, 78, 24, 29, 13, 3, 4, 30, 5, 39, 13, 9, 39, 0, 1, 2, 0, 1, 17, 3, 11, 34, 80,
    13, 2, 30, 3, 9, 0, 17, 23, 33, 9, 12, 38, 5, 39, 24, 13, 10, 13, 3, 4, 13, 5, 10, 14, 10, 12, 38, 13, 9, 30, 1, 2, 37, 11, 12, 42, 5, 35, 33, 7,
    19, 24, 6, 9, 50, 6, 23, 3, 11, 12, 47, 9, 2, 51, 1, 4, 13, 26, 6, 13, 5, 53, 15, 8, 19, 0, 1, 10, 33, 11, 4, 3, 11, 6, 3, 6, 2, 8, 1, 2,
    38, 3, 17, 0, 28, 6, 38, 3, 4, 3, 21, 10, 13, 6, 2, 38, 1, 2, 0, 1, 23, 73, 5, 4, 66, 1, 9, 3, 7, 4, 47, 8, 2, 3, 11, 45, 24, 5, 12, 37,
    13, 10, 30, 9, 34, 37, 24, 10, 3, 47, 20, 8, 13, 4, 14, 51, 20, 0, 1, 45, 42, 3, 23, 14, 19, 23, 13, 6, 27, 30, 6, 23, 8, 16, 10, 74, 10, 4, 47, 19,
    4, 40, 5, 6, 13, 28, 9, 42, 11, 17, 13, 8, 12, 33, 17, 12, 33, 11, 12, 68, 35, 17, 0, 33, 17, 68, 3, 17, 8, 1, 6, 33, 3, 48, 51, 5, 20, 8, 7, 10,
    14, 3, 4, 40, 17, 55, 8, 7, 27, 49, 15, 9, 0, 1, 75, 0, 17, 12, 3, 13, 4, 24, 6, 12, 47, 6, 16, 38, 14, 17, 37, 10, 12, 24, 10, 35, 13, 13, 25, 3,
    15, 2, 3, 9, 17, 42, 10, 6, 8, 9, 23, 8, 21, 9, 3, 29, 10, 13, 22, 12, 62, 1, 23, 14, 14, 45, 8, 5, 16, 13, 19, 34, 0, 6, 9, 13, 29, 4, 3, 11,
    6, 66, 6, 32, 68, 14, 60, 33, 9, 10, 14, 10, 17, 69, 13, 19, 3, 29, 41, 14, 15, 48, 63, 1, 65, 0, 3, 41, 8, 3, 56, 8, 3, 6, 24, 1, 35, 0, 7, 4,
    37, 8, 4, 3, 10, 4, 52, 3, 9, 37, 5, 9, 14, 7, 9, 15, 8, 16, 0, 13, 17, 3, 13, 4, 24, 13, 53, 15, 14, 45, 0, 22, 2, 3, 19, 17, 66, 10, 6, 14,
    1, 20, 0, 21, 44, 50, 3, 10, 24, 17, 12, 13, 17, 9, 13, 14, 9, 8, 9, 2, 15, 1, 12, 0, 13, 6, 13, 7, 20, 24, 1, 9, 15, 6, 9, 42, 5, 6, 24, 11,
    20, 24, 6, 27, 30, 13, 10, 13, 9, 39, 14, 13, 2, 15, 3, 35, 13, 15, 6, 62, 1, 2, 0, 1, 9, 0, 22, 2, 30, 1, 4, 37, 3, 25, 47, 5, 23, 33, 7, 9,
    13, 1, 17, 0, 10, 12, 13, 5, 6, 13, 1, 2, 14, 8, 4, 13, 16, 10, 3, 7, 20, 66, 10, 9, 47, 6, 10, 0, 11, 25, 51, 9, 46, 24, 24, 4, 24, 3, 25, 13,
    5, 20, 8, 8, 9, 52, 8, 12, 0, 17, 23, 42, 11, 12, 3, 1, 2, 52, 3, 17, 47, 5, 6, 24, 28, 17, 24, 6, 20, 3, 21, 39, 40, 3, 2, 37, 3, 4, 0, 1,
    23, 13, 3, 4, 42, 1, 2, 0, 1, 12, 14, 16, 4, 15, 1, 6, 3, 6, 12, 24, 5, 2, 13, 9, 25, 38, 5, 12, 14, 13, 36, 3, 11, 9, 14, 13, 10, 38, 16, 19,
    0, 13, 2, 8, 3, 17, 73, 5, 16, 24, 22, 17, 13, 21, 19, 14, 9, 10, 49, 11, 12, 8, 5, 41, 30, 14, 23, 37, 15, 9, 15, 29, 36, 3, 11, 12, 40, 6
  ]

def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | n, idx :: rest =>
    match WIT82[idx]? with
    | none => false
    | some pr =>
      decide (pr.1 ≤ 2 * n) && decide (2 * n - pr.1 < 17161) &&
        decide (pr.2 + (2 * n - pr.1) - 1 < 17161) &&
        isP (2 * n - pr.1) && isP (pr.2 + (2 * n - pr.1) - 1) && checkTable (n + 1) rest

lemma checkTable_sound : ∀ (base : ℕ) (xs : List ℕ),
    checkTable base xs = true →
    ∀ n, base ≤ n → n < base + xs.length →
      ∃ pr ∈ WIT82, pr.1 ≤ 2 * n ∧ (2 * n - pr.1).Prime ∧ (pr.2 + (2 * n - pr.1) - 1).Prime
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, idx :: rest, h, n, h1, h2 => by
    simp only [checkTable] at h
    cases hget : WIT82[idx]? with
    | none => simp [hget] at h
    | some pr =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hle, hq_lt⟩, hr_lt⟩, hq_is⟩, hr_is⟩, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
      · exact ⟨pr, List.mem_of_getElem? hget, hle,
          (isP_iff_prime (2 * base - pr.1) hq_lt).mp hq_is,
          (isP_iff_prime (pr.2 + (2 * base - pr.1) - 1) hr_lt).mp hr_is⟩
      · simp only [List.length_cons] at h2
        exact checkTable_sound (base + 1) rest hrest n (by omega) (by omega)

set_option maxRecDepth 20000 in
lemma table_ok : checkTable 3 witIdx = true := by
  decide +kernel

lemma pos_of_witness {n p q : ℕ} (hw : OMA.S_oeis_a235187.P n p q) :
    0 < OMA.S_oeis_a235187.a n := by
  unfold OMA.S_oeis_a235187.a
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a235187.P n t.1 t.2}.Finite := by
    refine Set.Finite.subset ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n))) ?_
    intro t ht
    exact ⟨ht.1 ▸ Nat.le_add_right t.1 t.2, ht.1 ▸ Nat.le_add_left t.2 t.1⟩
  exact (Set.ncard_pos hfin).mpr ⟨(p, q), hw⟩

end OMA.P_oeis_a235187_R1_H1

theorem OMA.solution : OMA.R_oeis_a235187_R1.H1 := by
  intro n hn1 hn2
  have hlen : OMA.P_oeis_a235187_R1_H1.witIdx.length = 2998 := by decide +kernel
  obtain ⟨pr, hpr_mem, hle, hq, hcomb⟩ :=
    OMA.P_oeis_a235187_R1_H1.checkTable_sound 3 OMA.P_oeis_a235187_R1_H1.witIdx
      OMA.P_oeis_a235187_R1_H1.table_ok n hn1 (by omega)
  have hpr := OMA.P_oeis_a235187_R1_H1.wit82_valid pr hpr_mem
  refine OMA.P_oeis_a235187_R1_H1.pos_of_witness
    ⟨Nat.add_sub_of_le hle, hpr.1, hq, ?_⟩
  rw [hpr.2]
  exact hcomb

