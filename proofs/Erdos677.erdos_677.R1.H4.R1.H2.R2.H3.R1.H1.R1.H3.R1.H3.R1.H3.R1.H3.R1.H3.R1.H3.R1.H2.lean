import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [325000, 350000)` for all `29 <= k` using a 1245-step
prime-ladder and multi-witness gap certificate (1082 prime steps, 163 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma prime_dvd_lcmInterval_iff {s k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have h1 : p ^ 1 ∣ Finset.lcmInterval s k := by simpa using hdvd
    have he_le : 1 ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp h1
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hpy1 : p ^ 1 ∣ y :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr
        (by rw [← hy_eq]; exact he_le)
    exact ⟨y, hy_mem, by simpa using hpy1⟩
  · rintro ⟨y, hy_mem, hpy⟩
    exact dvd_trans hpy (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivFrom n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivFrom n 3 300

private lemma noDivFrom_sound (n : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom n d fuel = true →
      d % 2 = 1 →
      n < (d + 2 * fuel) * (d + 2 * fuel) →
      ∀ j : ℕ, d ≤ j → j * j ≤ n → j % 2 = 1 → n % j ≠ 0
  | 0, d, _, _, hbound, j, hdj, hjn, _ => by
    have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
    have h0 : d + 2 * 0 = d := by omega
    rw [h0] at hbound
    omega
  | fuel + 1, d, h, hd_odd, hbound, j, hdj, hjn, hj_odd => by
    simp only [noDivFrom] at h
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at h
      have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
      omega
    by_cases hdiv : n % d = 0
    · rw [if_neg hlt, if_pos hdiv] at h
      cases h
    rw [if_neg hlt, if_neg hdiv] at h
    · by_cases hjeq : j = d
      · subst hjeq
        exact hdiv
      · have hdj2 : d + 2 ≤ j := by omega
        have hbound' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
          have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [heq]
          exact hbound
        exact noDivFrom_sound n fuel (d + 2) h (by omega) hbound' j hdj2 hjn hj_odd

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 351000) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast] at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h
    cases h
  by_cases heq2 : n = 2
  · subst heq2
    exact Nat.prime_two
  by_cases heven : n % 2 = 0
  · rw [if_neg hlt2, if_neg heq2, if_pos heven] at h
    cases h
  rw [if_neg hlt2, if_neg heq2, if_neg heven] at h
  · have hn3 : 3 ≤ n := by omega
    have hbound : n < (3 + 2 * 300) * (3 + 2 * 300) := by omega
    have hnodiv := noDivFrom_sound n 300 3 h (by omega) hbound
    set p := n.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    by_cases hpeq : p = n
    · rw [← hpeq]
      exact hp_prime
    · exfalso
      rcases hp_dvd with ⟨q, hnq⟩
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hq2 : 2 ≤ q := by
        by_contra hqlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · simp at hnq
          omega
        · simp at hnq
          exact hpeq hnq.symm
      have hp_le_q : p ≤ q :=
        Nat.minFac_le_of_dvd hq2 ⟨p, by rw [Nat.mul_comm]; exact hnq⟩
      have hpsq : p * p ≤ n := by
        calc p * p ≤ p * q := Nat.mul_le_mul_left p hp_le_q
          _ = n := hnq.symm
      by_cases hp_is_2 : p = 2
      · have h2dvd : 2 ∣ n := hp_is_2 ▸ Nat.minFac_dvd n
        exact heven (Nat.mod_eq_zero_of_dvd h2dvd)
      · have hp_odd : p % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
          · exfalso
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases hp_prime.eq_one_or_self_of_dvd 2 h2p with h21 | h2p_eq
            · omega
            · exact hp_is_2 h2p_eq.symm
          · exact h1
        have hnp : n % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
        exact hnodiv p (by omega) hpsq hp_odd hnp

private inductive Step
  | prime (b : ℕ)
  | gap (b pNext p1 a1 : ℕ) (ws : List (ℕ × ℕ × ℕ))

private def stepEnd : Step → ℕ
  | Step.prime b => b
  | Step.gap b _ _ _ _ => b

private def checkWitnesses (a b D p1 : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | c, [] => decide (b ≤ c * p1)
  | c, (p2, a2, q) :: rest =>
    decide (p2 < 351000) && isPrimeFast p2 &&
    decide (b ≤ a2) && decide (a2 ≤ a + 29) &&
    decide (a2 % p2 = 0) &&
    decide (q * p2 + D ≤ c * p1) &&
    decide (c * p1 + D ≤ (q + 1) * p2) &&
    checkWitnesses a b D p1 (c + 1) rest

private lemma checkWitnesses_sound {a b D p1 m n k c1 : ℕ} :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (c : ℕ),
      checkWitnesses a b D p1 c ws = true →
      c ≤ c1 →
      29 ≤ k → n + k ≤ m → a ≤ m → m < b → k ≤ D →
      Finset.lcmInterval m k = Finset.lcmInterval n k →
      n < c1 * p1 → c1 * p1 ≤ n + k → False
  | [], c, h, hc_le, _, hm, _, hmb, _, _, _, hc1_hi => by
    simp only [checkWitnesses, decide_eq_true_eq] at h
    have hmul : c * p1 ≤ c1 * p1 := Nat.mul_le_mul_right p1 hc_le
    omega
  | (p2, a2, q) :: rest, c, h, hc_le, hk29, hm, ham, hmb, hkD, heq, hc1_lo, hc1_hi => by
    simp only [checkWitnesses, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨hp2_lt, hp2_b, ha2_lo, ha2_hi, hdvd2, hq_lo, hq_hi, hrest⟩
    by_cases hceq : c1 = c
    · subst hceq
      have hp2 : p2.Prime := isPrimeFast_sound hp2_lt hp2_b
      have ha2_mem : a2 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp2_dvd : p2 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (prime_dvd_lcmInterval_iff (by omega) hp2).mpr
          ⟨a2, ha2_mem, Nat.dvd_of_mod_eq_zero hdvd2⟩
      obtain ⟨y2, hy2_mem, hp2_y2⟩ := (prime_dvd_lcmInterval_iff (by omega) hp2).mp hp2_dvd
      have hy2_bounds : n < y2 ∧ y2 ≤ n + k := Finset.mem_Ioc.mp hy2_mem
      rcases hp2_y2 with ⟨c2, hc2⟩
      have hle_q : c2 ≤ q := by
        by_contra hgt
        have h1 : (q + 1) * p2 ≤ p2 * c2 := by
          calc (q + 1) * p2 = p2 * (q + 1) := Nat.mul_comm (q + 1) p2
            _ ≤ p2 * c2 := Nat.mul_le_mul_left p2 (by omega)
        omega
      have hgt_q : q < c2 := by
        by_contra hle
        have h1 : p2 * c2 ≤ q * p2 := by
          calc p2 * c2 ≤ p2 * q := Nat.mul_le_mul_left p2 (by omega)
            _ = q * p2 := Nat.mul_comm p2 q
        omega
      omega
    · exact checkWitnesses_sound rest (c + 1) hrest (by omega)
        hk29 hm ham hmb hkD heq hc1_lo hc1_hi

private def checkStep (a : ℕ) : Step → Bool
  | Step.prime b =>
    decide (a < b) && decide (b < 351000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 351000) &&
    isPrimeFast pNext &&
    decide (p1 < 351000) && isPrimeFast p1 &&
    decide (b ≤ a1) && decide (a1 ≤ a + 29) && decide (a1 % p1 = 0) &&
    checkWitnesses a b (pNext - a - 1) p1 1 ws

private lemma checkStep_sound {a m n k : ℕ} {s : Step}
    (h : checkStep a s = true)
    (hk29 : 29 ≤ k) (hm : n + k ≤ m) (ham : a ≤ m) (hmb : m < stepEnd s)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  cases s with
  | prime b =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hb_lt, hb_k, hb_b⟩
    have hb_prime : b.Prime := isPrimeFast_sound hb_lt hb_b
    exfalso
    have hb_mem : b ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmb, by omega⟩
    have hb_dvd : b ∣ Finset.lcmInterval m k :=
      (prime_dvd_lcmInterval_iff (by omega) hb_prime).mpr ⟨b, hb_mem, dvd_refl b⟩
    have hb_le : b ≤ n + k := hsmooth b hb_prime hb_dvd
    omega
  | gap b pNext p1 a1 ws =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hbp, hpNext_lt, hpNext_b, hp1_lt, hp1_b, ha1_lo, ha1_hi, hdvd1, hws⟩
    have hpNext : pNext.Prime := isPrimeFast_sound hpNext_lt hpNext_b
    by_cases hpk : pNext ≤ m + k
    · exfalso
      have hp_mem : pNext ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, hpk⟩
      have hp_dvd : pNext ∣ Finset.lcmInterval m k :=
        (prime_dvd_lcmInterval_iff (by omega) hpNext).mpr ⟨pNext, hp_mem, dvd_refl pNext⟩
      have hp_le : pNext ≤ n + k := hsmooth pNext hpNext hp_dvd
      omega
    · intro heq
      have hp1 : p1.Prime := isPrimeFast_sound hp1_lt hp1_b
      have ha1_mem : a1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp1_dvd : p1 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (prime_dvd_lcmInterval_iff (by omega) hp1).mpr
          ⟨a1, ha1_mem, Nat.dvd_of_mod_eq_zero hdvd1⟩
      obtain ⟨y1, hy1_mem, hp1_y1⟩ := (prime_dvd_lcmInterval_iff (by omega) hp1).mp hp1_dvd
      have hy1_bounds : n < y1 ∧ y1 ≤ n + k := Finset.mem_Ioc.mp hy1_mem
      rcases hp1_y1 with ⟨c1, hc1⟩
      have hc1_pos : 1 ≤ c1 := by
        by_contra hc0
        have h0 : c1 = 0 := by omega
        subst h0
        simp at hc1
        omega
      have hc1_lo : n < c1 * p1 := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.1
      have hc1_hi : c1 * p1 ≤ n + k := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.2
      exact checkWitnesses_sound ws 1 hws hc1_pos hk29 hm ham hmb (by omega) heq hc1_lo hc1_hi

private def checkChunk : ℕ → List Step → ℕ → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, s :: rest, target => checkStep cur s && checkChunk (stepEnd s) rest target

private lemma checkChunk_sound :
    ∀ (xs : List Step) (cur target : ℕ),
      checkChunk cur xs target = true →
      ∀ (m n k : ℕ),
        29 ≤ k → n + k ≤ m → cur ≤ m → m < target →
        (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, hcur, htarget, _ => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | s :: rest, cur, target, h, m, n, k, hk29, hm, hcur, htarget, hsmooth => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < stepEnd s
    · exact checkStep_sound h.1 hk29 hm hcur hmb hsmooth
    · exact checkChunk_sound rest (stepEnd s) target h.2 m n k hk29 hm (by omega) htarget hsmooth

private def chunk0 : List Step := [
  Step.prime 325027, Step.prime 325051, Step.prime 325079, Step.prime 325093,
  Step.gap 325104 325133 162557 325114 [(12041, 325107, 13)],
  Step.prime 325133, Step.prime 325153, Step.prime 325181, Step.prime 325201,
  Step.prime 325229, Step.prime 325249, Step.prime 325271,
  Step.gap 325272 325301 162649 325298 [(46471, 325297, 3)],
  Step.prime 325301, Step.prime 325319, Step.prime 325343, Step.prime 325349,
  Step.gap 325350 325379 162683 325366 [(108457, 325371, 1)],
  Step.prime 325379,
  Step.gap 325382 325411 162703 325406 [(108463, 325389, 1)],
  Step.prime 325411, Step.prime 325439, Step.prime 325463, Step.prime 325487,
  Step.prime 325513, Step.prime 325541, Step.prime 325543, Step.prime 325571,
  Step.prime 325597, Step.prime 325607, Step.prime 325631, Step.prime 325643,
  Step.prime 325667, Step.prime 325693, Step.prime 325709, Step.prime 325729,
  Step.prime 325753, Step.prime 325781, Step.prime 325807, Step.prime 325813,
  Step.gap 325820 325849 162917 325834 [(65167, 325835, 2)],
  Step.prime 325849, Step.prime 325877, Step.prime 325901, Step.prime 325921,
  Step.prime 325943, Step.prime 325957,
  Step.gap 325958 325987 162989 325978 [(46567, 325969, 3)],
  Step.prime 325987, Step.prime 325999, Step.prime 326023,
  Step.gap 326028 326057 163021 326042 [(108677, 326031, 1)],
  Step.prime 326057, Step.prime 326083, Step.prime 326101, Step.prime 326119,
  Step.prime 326147, Step.prime 326171, Step.prime 326189, Step.prime 326203,
  Step.prime 326219,
  Step.gap 326222 326251 163117 326234 [(13049, 326225, 12)],
  Step.prime 326251, Step.prime 326257,
  Step.gap 326280 326309 108761 326283 [(65257, 326285, 1), (65257, 326285, 3)],
  Step.prime 326309, Step.prime 326323, Step.prime 326351, Step.prime 326369,
  Step.gap 326397 326437 163199 326398 [(108799, 326397, 1)],
  Step.gap 326408 326437 163211 326422 [(108803, 326409, 1)],
  Step.prime 326437, Step.prime 326449, Step.prime 326467, Step.prime 326479,
  Step.prime 326503,
  Step.gap 326508 326537 163259 326518 [(29683, 326513, 5)],
  Step.prime 326537, Step.prime 326563, Step.prime 326581, Step.prime 326609,
  Step.prime 326633, Step.prime 326659
]
private lemma cert_chunk0 : checkChunk 325000 chunk0 326659 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 326687, Step.prime 326707,
  Step.gap 326708 326737 163367 326734 [(108907, 326721, 1)],
  Step.prime 326737, Step.prime 326741,
  Step.gap 326744 326773 108923 326769 [(81689, 326756, 1), (81689, 326756, 2)],
  Step.prime 326773, Step.prime 326779,
  Step.gap 326802 326831 163403 326806 [(21787, 326805, 7)],
  Step.prime 326831,
  Step.gap 326834 326863 163417 326834 [(108949, 326847, 1)],
  Step.prime 326863, Step.prime 326881, Step.prime 326903, Step.prime 326923,
  Step.prime 326951,
  Step.gap 326954 326983 163487 326974 [(108991, 326973, 1)],
  Step.prime 326983, Step.prime 327011, Step.prime 327023,
  Step.gap 327030 327059 163517 327034 [(109013, 327039, 1)],
  Step.prime 327059, Step.prime 327079,
  Step.gap 327098 327127 54517 327102 [(7607, 327101, 7), (7607, 327101, 14), (7607, 327101, 21), (7607, 327101, 28), (7607, 327101, 35)],
  Step.prime 327127, Step.prime 327133,
  Step.gap 327134 327163 163573 327146 [(109049, 327147, 1)],
  Step.prime 327163, Step.prime 327179, Step.prime 327203, Step.prime 327211,
  Step.gap 327218 327247 163613 327226 [(109073, 327219, 1)],
  Step.prime 327247, Step.prime 327263, Step.prime 327289, Step.prime 327317,
  Step.prime 327343, Step.prime 327347,
  Step.gap 327372 327401 27281 327372 [(1217, 327373, 22), (1217, 327373, 44), (1217, 327373, 67), (1217, 327373, 89), (1217, 327373, 112), (1217, 327373, 134), (1217, 327373, 156), (1217, 327373, 179), (1217, 327373, 201), (1217, 327373, 224), (1217, 327373, 246)],
  Step.prime 327401, Step.prime 327421, Step.prime 327443, Step.prime 327469,
  Step.prime 327493, Step.prime 327517, Step.prime 327529, Step.prime 327557,
  Step.prime 327583, Step.prime 327599, Step.prime 327619, Step.prime 327647,
  Step.prime 327673, Step.prime 327689, Step.prime 327707, Step.prime 327721,
  Step.prime 327739, Step.prime 327757, Step.prime 327779, Step.prime 327799,
  Step.prime 327827, Step.prime 327853, Step.prime 327881, Step.prime 327889,
  Step.prime 327917, Step.prime 327941, Step.prime 327967, Step.prime 327983,
  Step.prime 328007,
  Step.gap 328008 328037 164011 328022 [(46861, 328027, 3)],
  Step.prime 328037, Step.prime 328063, Step.prime 328067, Step.prime 328093,
  Step.prime 328121, Step.prime 328129,
  Step.gap 328142 328171 164071 328142 [(65629, 328145, 2)],
  Step.prime 328171, Step.prime 328177,
  Step.gap 328184 328213 164093 328186 [(109397, 328191, 1)],
  Step.prime 328213,
  Step.gap 328214 328243 164117 328234 [(65647, 328235, 2)],
  Step.prime 328243, Step.prime 328271
]
private lemma cert_chunk1 : checkChunk 326659 chunk1 328271 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 328291, Step.prime 328303, Step.prime 328331, Step.prime 328357,
  Step.prime 328381, Step.prime 328397, Step.prime 328421, Step.prime 328439,
  Step.gap 328452 328481 164233 328466 [(15641, 328461, 10)],
  Step.prime 328481,
  Step.gap 328482 328511 164251 328502 [(65701, 328505, 2)],
  Step.prime 328511, Step.prime 328519, Step.prime 328543,
  Step.gap 328550 328579 164279 328558 [(109519, 328557, 1)],
  Step.prime 328579, Step.prime 328591, Step.prime 328619, Step.prime 328639,
  Step.prime 328667, Step.prime 328687, Step.prime 328709, Step.prime 328721,
  Step.gap 328724 328753 164371 328742 [(109583, 328749, 1)],
  Step.prime 328753, Step.prime 328781, Step.prime 328789, Step.prime 328813,
  Step.prime 328837, Step.prime 328849,
  Step.gap 328854 328883 164431 328862 [(109621, 328863, 1)],
  Step.prime 328883, Step.prime 328901, Step.prime 328921, Step.prime 328931,
  Step.gap 328932 328961 164477 328954 [(65789, 328945, 2)],
  Step.prime 328961, Step.prime 328981, Step.prime 329009, Step.prime 329027,
  Step.prime 329053, Step.prime 329081, Step.prime 329101, Step.prime 329123,
  Step.prime 329143, Step.prime 329167, Step.prime 329191, Step.prime 329209,
  Step.prime 329233, Step.prime 329257, Step.prime 329281, Step.prime 329309,
  Step.prime 329333, Step.prime 329347,
  Step.gap 329358 329387 164683 329366 [(109789, 329367, 1)],
  Step.prime 329387, Step.prime 329401, Step.prime 329419, Step.prime 329431,
  Step.gap 329442 329471 164729 329458 [(109819, 329457, 1)],
  Step.prime 329471, Step.prime 329489, Step.prime 329503, Step.prime 329519,
  Step.prime 329533, Step.prime 329557,
  Step.gap 329558 329587 164789 329578 [(109859, 329577, 1)],
  Step.prime 329587, Step.prime 329603, Step.prime 329629, Step.prime 329657,
  Step.prime 329683, Step.prime 329711, Step.prime 329729,
  Step.gap 329732 329761 109919 329757 [(65951, 329755, 1), (65951, 329755, 3)],
  Step.prime 329761, Step.prime 329789, Step.prime 329803,
  Step.gap 329830 329863 32983 329830 [(1453, 329831, 22), (1453, 329831, 45), (1453, 329831, 68), (1453, 329831, 90), (1453, 329831, 113), (1453, 329831, 136), (1453, 329831, 158), (1453, 329831, 181), (1453, 329831, 204)],
  Step.gap 329834 329863 82463 329852 [(54973, 329838, 1), (25373, 329849, 6), (54973, 329838, 4)],
  Step.prime 329863, Step.prime 329891, Step.prime 329899
]
private lemma cert_chunk2 : checkChunk 328271 chunk2 329899 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 329912 329941 164963 329926 [(65983, 329915, 2)],
  Step.prime 329941, Step.prime 329969, Step.prime 329993, Step.prime 330019,
  Step.prime 330047, Step.prime 330067,
  Step.gap 330068 330097 165047 330094 [(110023, 330069, 1)],
  Step.prime 330097, Step.prime 330103, Step.prime 330131, Step.prime 330149,
  Step.prime 330167,
  Step.gap 330170 330199 165089 330178 [(110063, 330189, 1)],
  Step.prime 330199, Step.prime 330227, Step.prime 330247, Step.prime 330271,
  Step.prime 330289, Step.prime 330313, Step.prime 330331, Step.prime 330359,
  Step.prime 330383, Step.prime 330409, Step.prime 330433, Step.prime 330439,
  Step.gap 330440 330469 165233 330466 [(66089, 330445, 2)],
  Step.prime 330469,
  Step.gap 330480 330509 165247 330494 [(110161, 330483, 1)],
  Step.prime 330509,
  Step.gap 330528 330557 82633 330532 [(66107, 330535, 1), (66107, 330535, 2), (66107, 330535, 3)],
  Step.prime 330557, Step.prime 330569, Step.prime 330587, Step.prime 330611,
  Step.prime 330623, Step.prime 330643, Step.prime 330661, Step.prime 330689,
  Step.prime 330703, Step.prime 330731, Step.prime 330749, Step.prime 330767,
  Step.prime 330793, Step.prime 330821, Step.prime 330839, Step.prime 330859,
  Step.prime 330887, Step.prime 330907, Step.prime 330917, Step.prime 330943,
  Step.gap 330954 330983 165479 330958 [(110323, 330969, 1)],
  Step.prime 330983, Step.prime 330997, Step.prime 331013, Step.prime 331031,
  Step.prime 331043, Step.prime 331063, Step.prime 331081, Step.prime 331099,
  Step.prime 331127, Step.prime 331153, Step.prime 331171, Step.prime 331183,
  Step.prime 331207, Step.prime 331231, Step.prime 331259, Step.prime 331283,
  Step.prime 331307, Step.prime 331333, Step.prime 331349, Step.prime 331369,
  Step.prime 331391, Step.prime 331399, Step.prime 331423, Step.prime 331451,
  Step.gap 331460 331489 110491 331473 [(66293, 331465, 1), (66293, 331465, 3)],
  Step.prime 331489, Step.prime 331511, Step.prime 331537, Step.prime 331553,
  Step.prime 331579, Step.prime 331603
]
private lemma cert_chunk3 : checkChunk 329899 chunk3 331603 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 331613,
  Step.gap 331622 331651 165817 331634 [(110543, 331629, 1)],
  Step.prime 331651, Step.prime 331663, Step.prime 331691, Step.prime 331711,
  Step.prime 331739, Step.prime 331753, Step.prime 331781, Step.prime 331801,
  Step.prime 331819, Step.prime 331843, Step.prime 331871, Step.prime 331897,
  Step.prime 331921, Step.prime 331943, Step.prime 331967, Step.prime 331973,
  Step.prime 331999, Step.prime 332011, Step.prime 332039, Step.prime 332053,
  Step.prime 332081, Step.prime 332099, Step.prime 332117,
  Step.gap 332118 332147 166063 332126 [(110711, 332133, 1)],
  Step.prime 332147, Step.prime 332161, Step.prime 332183, Step.prime 332207,
  Step.prime 332221,
  Step.gap 332222 332251 110749 332247 [(83059, 332236, 1), (83059, 332236, 2)],
  Step.prime 332251, Step.prime 332273, Step.prime 332287, Step.prime 332309,
  Step.prime 332317,
  Step.gap 332344 332393 41543 332344 [(5113, 332345, 8), (5113, 332345, 16), (5113, 332345, 24), (5113, 332345, 32), (5113, 332345, 40), (5113, 332345, 48), (5113, 332345, 56)],
  Step.gap 332364 332393 166183 332366 [(6043, 332365, 27)],
  Step.prime 332393, Step.prime 332417, Step.prime 332441, Step.prime 332467,
  Step.prime 332489, Step.prime 332513,
  Step.gap 332532 332561 23753 332542 [(7229, 332534, 3), (7229, 332534, 6), (7229, 332534, 9), (7229, 332534, 13), (7229, 332534, 16), (7229, 332534, 19), (3359, 332541, 49), (7229, 332534, 26), (7229, 332534, 29), (7229, 332534, 32), (7229, 332534, 36), (7229, 332534, 39), (7229, 332534, 42)],
  Step.prime 332561, Step.prime 332573,
  Step.gap 332582 332611 166301 332602 [(110863, 332589, 1)],
  Step.prime 332611, Step.prime 332623, Step.prime 332641,
  Step.gap 332658 332687 66533 332665 [(18481, 332658, 3), (18481, 332658, 7), (18481, 332658, 10), (18481, 332658, 14)],
  Step.prime 332687, Step.prime 332711, Step.prime 332729, Step.prime 332749,
  Step.prime 332767, Step.prime 332791, Step.prime 332803,
  Step.gap 332808 332837 166409 332818 [(110939, 332817, 1)],
  Step.prime 332837, Step.prime 332851, Step.prime 332873, Step.prime 332887,
  Step.prime 332903, Step.prime 332921, Step.prime 332947, Step.prime 332951,
  Step.gap 332958 332987 166487 332974 [(110989, 332967, 1)],
  Step.prime 332987, Step.prime 332993, Step.prime 333019, Step.prime 333041,
  Step.prime 333049, Step.prime 333071, Step.prime 333097, Step.prime 333107,
  Step.prime 333131, Step.prime 333139, Step.prime 333161, Step.prime 333187,
  Step.prime 333209
]
private lemma cert_chunk4 : checkChunk 331603 chunk4 333209 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 333233, Step.prime 333253, Step.prime 333271, Step.prime 333299,
  Step.prime 333323, Step.prime 333349, Step.prime 333367, Step.prime 333383,
  Step.prime 333397, Step.prime 333419, Step.prime 333439, Step.prime 333457,
  Step.prime 333479, Step.prime 333503, Step.prime 333517, Step.prime 333539,
  Step.prime 333563, Step.prime 333589,
  Step.gap 333594 333623 166807 333614 [(66721, 333605, 2)],
  Step.prime 333623, Step.prime 333647, Step.prime 333673, Step.prime 333701,
  Step.prime 333721, Step.prime 333737, Step.prime 333757, Step.prime 333779,
  Step.prime 333803, Step.prime 333821,
  Step.gap 333828 333857 166919 333838 [(7103, 333841, 23)],
  Step.prime 333857, Step.prime 333871,
  Step.gap 333882 333911 166949 333898 [(47699, 333893, 3)],
  Step.prime 333911, Step.prime 333929, Step.prime 333941, Step.prime 333959,
  Step.prime 333973, Step.prime 333997, Step.prime 334021, Step.prime 334049,
  Step.prime 334069, Step.prime 334093, Step.prime 334099, Step.prime 334127,
  Step.prime 334133, Step.prime 334157, Step.prime 334183, Step.prime 334199,
  Step.gap 334202 334231 167113 334226 [(111409, 334227, 1)],
  Step.prime 334231, Step.prime 334247, Step.prime 334261, Step.prime 334289,
  Step.prime 334297, Step.prime 334319, Step.prime 334333, Step.prime 334349,
  Step.prime 334363, Step.prime 334387, Step.prime 334403, Step.prime 334429,
  Step.prime 334447,
  Step.gap 334458 334487 111491 334473 [(83617, 334468, 1), (83617, 334468, 2)],
  Step.prime 334487, Step.prime 334513, Step.prime 334541, Step.prime 334561,
  Step.gap 334574 334603 55763 334578 [(47797, 334579, 1), (47797, 334579, 2), (47797, 334579, 3), (47797, 334579, 4), (47797, 334579, 5)],
  Step.prime 334603, Step.prime 334619, Step.prime 334643, Step.prime 334667,
  Step.prime 334693, Step.prime 334721, Step.prime 334727, Step.prime 334753,
  Step.prime 334777, Step.prime 334793,
  Step.gap 334814 334843 167407 334814 [(6833, 334817, 24)],
  Step.prime 334843, Step.prime 334861, Step.prime 334889
]
private lemma cert_chunk5 : checkChunk 333209 chunk5 334889 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 334897,
  Step.gap 334902 334931 111641 334923 [(41863, 334904, 2), (41863, 334904, 5)],
  Step.prime 334931,
  Step.gap 334934 334963 167471 334942 [(111653, 334959, 1)],
  Step.prime 334963, Step.prime 334991, Step.prime 335009, Step.prime 335033,
  Step.prime 335057, Step.prime 335081, Step.prime 335107, Step.prime 335131,
  Step.prime 335149, Step.prime 335173,
  Step.gap 335178 335207 167597 335194 [(111733, 335199, 1)],
  Step.prime 335207, Step.prime 335221, Step.prime 335249, Step.prime 335273,
  Step.prime 335299, Step.prime 335323, Step.prime 335347,
  Step.gap 335352 335381 167683 335366 [(111791, 335373, 1)],
  Step.prime 335381, Step.prime 335383, Step.prime 335411, Step.prime 335429,
  Step.prime 335453, Step.prime 335477,
  Step.gap 335478 335507 167747 335494 [(111833, 335499, 1)],
  Step.prime 335507, Step.prime 335527, Step.prime 335539, Step.prime 335567,
  Step.prime 335591, Step.prime 335609, Step.prime 335633, Step.prime 335653,
  Step.prime 335681, Step.prime 335693, Step.prime 335719, Step.prime 335747,
  Step.prime 335771,
  Step.gap 335778 335807 167899 335798 [(67157, 335785, 2)],
  Step.prime 335807, Step.prime 335833, Step.prime 335857, Step.prime 335879,
  Step.prime 335897, Step.prime 335917, Step.prime 335941, Step.prime 335957,
  Step.gap 335970 335999 167987 335974 [(19763, 335971, 8)],
  Step.prime 335999,
  Step.gap 336000 336029 168013 336026 [(25847, 336011, 6)],
  Step.prime 336029, Step.prime 336041, Step.prime 336059, Step.prime 336079,
  Step.prime 336103, Step.prime 336121, Step.prime 336143, Step.prime 336163,
  Step.prime 336181, Step.prime 336199, Step.prime 336227, Step.prime 336253,
  Step.prime 336263,
  Step.gap 336278 336307 168143 336286 [(112097, 336291, 1)],
  Step.prime 336307, Step.prime 336317,
  Step.gap 336324 336353 112111 336333 [(48049, 336343, 2), (48049, 336343, 4)],
  Step.prime 336353, Step.prime 336373, Step.prime 336397, Step.prime 336419,
  Step.prime 336437, Step.prime 336463, Step.prime 336491, Step.prime 336503,
  Step.prime 336529, Step.prime 336551, Step.prime 336577
]
private lemma cert_chunk6 : checkChunk 334889 chunk6 336577 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 336599, Step.prime 336613, Step.prime 336631, Step.prime 336653,
  Step.prime 336671, Step.prime 336689, Step.prime 336703, Step.prime 336727,
  Step.gap 336728 336757 112249 336747 [(67349, 336745, 1), (67349, 336745, 3)],
  Step.prime 336757, Step.prime 336773, Step.prime 336799, Step.prime 336827,
  Step.prime 336829, Step.prime 336857, Step.prime 336871, Step.prime 336899,
  Step.prime 336911, Step.prime 336929,
  Step.gap 336932 336961 84239 336956 [(67391, 336955, 1), (67391, 336955, 2), (67391, 336955, 3)],
  Step.prime 336961, Step.prime 336989, Step.prime 337013, Step.prime 337039,
  Step.prime 337049, Step.prime 337069, Step.prime 337097, Step.prime 337121,
  Step.gap 337124 337153 67429 337145 [(48163, 337141, 1), (48163, 337141, 2), (48163, 337141, 4), (48163, 337141, 5)],
  Step.prime 337153,
  Step.gap 337160 337189 67433 337165 [(56197, 337182, 1), (56197, 337182, 2), (56197, 337182, 3), (56197, 337182, 4)],
  Step.prime 337189, Step.prime 337217, Step.prime 337223,
  Step.gap 337232 337261 168617 337234 [(67447, 337235, 2)],
  Step.prime 337261, Step.prime 337283, Step.prime 337301, Step.prime 337327,
  Step.prime 337349, Step.prime 337369, Step.prime 337397, Step.prime 337411,
  Step.prime 337427, Step.prime 337453, Step.prime 337457,
  Step.gap 337458 337487 168743 337486 [(67493, 337465, 2)],
  Step.prime 337487, Step.prime 337511, Step.prime 337537, Step.prime 337543,
  Step.gap 337554 337583 168781 337562 [(67511, 337555, 2)],
  Step.prime 337583, Step.prime 337609, Step.prime 337633, Step.prime 337661,
  Step.prime 337681, Step.prime 337697, Step.prime 337721, Step.prime 337741,
  Step.prime 337759, Step.prime 337781, Step.prime 337793, Step.prime 337817,
  Step.prime 337837, Step.prime 337861, Step.prime 337873, Step.prime 337901,
  Step.prime 337919,
  Step.gap 337920 337949 112643 337929 [(84481, 337924, 1), (84481, 337924, 2)],
  Step.prime 337949, Step.prime 337973, Step.prime 337999, Step.prime 338027,
  Step.prime 338033,
  Step.gap 338060 338119 112687 338061 [(16903, 338060, 6), (16903, 338060, 13)],
  Step.gap 338088 338119 14087 338088 [(2239, 338089, 6), (2239, 338089, 12), (2239, 338089, 18), (2239, 338089, 25), (2239, 338089, 31), (2239, 338089, 37), (2239, 338089, 44), (2239, 338089, 50), (2239, 338089, 56), (2239, 338089, 62), (2239, 338089, 69), (2239, 338089, 75), (2239, 338089, 81), (2239, 338089, 88), (2239, 338089, 94), (2239, 338089, 100), (2239, 338089, 106), (2239, 338089, 113), (2239, 338089, 119), (2239, 338089, 125), (2239, 338089, 132), (2239, 338089, 138), (2239, 338089, 144)],
  Step.gap 338090 338119 169049 338098 [(67619, 338095, 2)],
  Step.prime 338119, Step.prime 338141, Step.prime 338167, Step.prime 338183,
  Step.prime 338207
]
private lemma cert_chunk7 : checkChunk 336577 chunk7 338207 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 338231, Step.prime 338251, Step.prime 338279, Step.prime 338297,
  Step.prime 338323, Step.prime 338347, Step.prime 338369, Step.prime 338389,
  Step.prime 338413, Step.prime 338431, Step.prime 338449, Step.prime 338477,
  Step.prime 338497,
  Step.gap 338502 338531 169259 338518 [(30773, 338503, 5)],
  Step.prime 338531, Step.prime 338543, Step.prime 338567, Step.prime 338581,
  Step.prime 338609,
  Step.gap 338630 338659 169319 338638 [(112877, 338631, 1)],
  Step.prime 338659, Step.prime 338687, Step.prime 338707, Step.prime 338731,
  Step.prime 338753, Step.prime 338777, Step.prime 338803,
  Step.gap 338810 338839 169409 338818 [(112939, 338817, 1)],
  Step.prime 338839, Step.prime 338867, Step.prime 338893, Step.prime 338909,
  Step.prime 338927,
  Step.gap 338930 338959 169471 338942 [(112979, 338937, 1)],
  Step.prime 338959,
  Step.gap 338964 338993 169493 338986 [(37663, 338967, 4)],
  Step.prime 338993, Step.prime 338999, Step.prime 339023, Step.prime 339049,
  Step.prime 339071, Step.prime 339091, Step.prime 339107, Step.prime 339127,
  Step.prime 339151, Step.prime 339173, Step.prime 339187, Step.prime 339211,
  Step.prime 339239, Step.prime 339263, Step.prime 339289, Step.prime 339307,
  Step.prime 339331, Step.prime 339341,
  Step.gap 339344 339373 169681 339362 [(113123, 339369, 1)],
  Step.prime 339373, Step.prime 339389, Step.prime 339413, Step.prime 339433,
  Step.gap 339438 339467 113153 339459 [(67891, 339455, 1), (67891, 339455, 3)],
  Step.prime 339467, Step.prime 339491, Step.prime 339517, Step.prime 339539,
  Step.prime 339557, Step.prime 339583, Step.prime 339601, Step.prime 339617,
  Step.prime 339637, Step.prime 339659, Step.prime 339679, Step.prime 339707,
  Step.prime 339727, Step.prime 339751, Step.prime 339769,
  Step.gap 339770 339799 169891 339782 [(67957, 339785, 2)],
  Step.prime 339799, Step.prime 339827, Step.prime 339841, Step.prime 339863,
  Step.prime 339887, Step.prime 339907,
  Step.gap 339914 339943 169957 339914 [(67987, 339935, 2)]
]
private lemma cert_chunk8 : checkChunk 338207 chunk8 339914 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 339943, Step.prime 339959,
  Step.gap 339962 339991 169991 339982 [(113329, 339987, 1)],
  Step.prime 339991, Step.prime 340007, Step.prime 340031, Step.prime 340057,
  Step.prime 340079, Step.prime 340103, Step.prime 340129,
  Step.gap 340140 340169 113383 340149 [(85037, 340148, 1), (85037, 340148, 2)],
  Step.prime 340169, Step.prime 340183, Step.prime 340211, Step.prime 340237,
  Step.prime 340261, Step.prime 340283, Step.prime 340297, Step.prime 340321,
  Step.prime 340339,
  Step.gap 340340 340369 170179 340358 [(113453, 340359, 1)],
  Step.prime 340369, Step.prime 340397, Step.prime 340409, Step.prime 340429,
  Step.prime 340453, Step.prime 340481,
  Step.gap 340490 340519 170249 340498 [(113501, 340503, 1)],
  Step.prime 340519, Step.prime 340541, Step.prime 340559, Step.prime 340583,
  Step.prime 340601, Step.prime 340619, Step.prime 340643, Step.prime 340661,
  Step.prime 340687, Step.prime 340709, Step.prime 340723,
  Step.gap 340728 340757 170371 340742 [(68147, 340735, 2)],
  Step.prime 340757, Step.prime 340777, Step.prime 340801, Step.prime 340819,
  Step.gap 340820 340849 170413 340826 [(37871, 340839, 4)],
  Step.prime 340849, Step.prime 340877, Step.prime 340903, Step.prime 340931,
  Step.prime 340957, Step.prime 340979, Step.prime 340999, Step.prime 341027,
  Step.prime 341041, Step.prime 341063, Step.prime 341087,
  Step.gap 341094 341123 170557 341114 [(68219, 341095, 2)],
  Step.prime 341123, Step.prime 341141,
  Step.gap 341142 341171 170579 341158 [(113723, 341169, 1)],
  Step.prime 341171, Step.prime 341191, Step.prime 341219, Step.prime 341233,
  Step.gap 341240 341269 170627 341254 [(113749, 341247, 1)],
  Step.prime 341269, Step.prime 341293, Step.prime 341321, Step.prime 341347,
  Step.prime 341357,
  Step.gap 341382 341423 56897 341382 [(6967, 341383, 8), (6967, 341383, 16), (6967, 341383, 24), (6967, 341383, 32), (6967, 341383, 40)],
  Step.gap 341394 341423 170701 341402 [(68281, 341405, 2)],
  Step.prime 341423, Step.prime 341447, Step.prime 341461, Step.prime 341477,
  Step.prime 341501, Step.prime 341521, Step.prime 341543, Step.prime 341569,
  Step.prime 341597, Step.prime 341623, Step.prime 341647
]
private lemma cert_chunk9 : checkChunk 339914 chunk9 341647 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 341659, Step.prime 341687, Step.prime 341701, Step.prime 341729,
  Step.prime 341749, Step.prime 341777,
  Step.gap 341784 341813 170899 341798 [(113933, 341799, 1)],
  Step.prime 341813, Step.prime 341839, Step.prime 341863, Step.prime 341879,
  Step.gap 341882 341911 170953 341906 [(113969, 341907, 1)],
  Step.prime 341911, Step.prime 341927, Step.prime 341953, Step.prime 341963,
  Step.prime 341983, Step.prime 341993,
  Step.gap 342008 342037 171007 342014 [(48859, 342013, 3)],
  Step.prime 342037, Step.prime 342061, Step.prime 342077, Step.prime 342101,
  Step.prime 342107, Step.prime 342131, Step.prime 342143,
  Step.gap 342150 342179 171079 342158 [(22811, 342165, 7)],
  Step.prime 342179, Step.prime 342203, Step.prime 342211, Step.prime 342239,
  Step.prime 342257, Step.prime 342283, Step.prime 342299, Step.prime 342319,
  Step.prime 342347, Step.prime 342373, Step.prime 342389, Step.prime 342413,
  Step.prime 342421, Step.prime 342449, Step.prime 342469, Step.prime 342497,
  Step.prime 342521, Step.prime 342547, Step.prime 342569, Step.prime 342593,
  Step.prime 342607,
  Step.gap 342618 342647 171317 342634 [(48947, 342629, 3)],
  Step.prime 342647, Step.prime 342673, Step.prime 342697,
  Step.gap 342704 342733 68543 342715 [(57119, 342714, 1), (57119, 342714, 2), (57119, 342714, 3), (57119, 342714, 4)],
  Step.prime 342733, Step.prime 342761,
  Step.gap 342762 342791 171383 342766 [(114259, 342777, 1)],
  Step.prime 342791, Step.prime 342803, Step.prime 342821, Step.prime 342847,
  Step.prime 342871, Step.prime 342899,
  Step.gap 342900 342929 68581 342905 [(48989, 342923, 1), (48989, 342923, 2), (48989, 342923, 4), (48989, 342923, 5)],
  Step.prime 342929, Step.prime 342949, Step.prime 342971, Step.prime 342989,
  Step.gap 342990 343019 85751 343004 [(38113, 343017, 2), (38113, 343017, 4), (38113, 343017, 6)],
  Step.prime 343019, Step.prime 343037, Step.prime 343061, Step.prime 343087,
  Step.gap 343098 343127 171553 343106 [(114371, 343113, 1)],
  Step.prime 343127, Step.prime 343153, Step.prime 343177, Step.prime 343199,
  Step.prime 343219, Step.prime 343243, Step.prime 343267, Step.prime 343289,
  Step.prime 343313, Step.prime 343337
]
private lemma cert_chunk10 : checkChunk 341647 chunk10 343337 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.gap 343344 343373 171679 343358 [(114451, 343353, 1)],
  Step.prime 343373, Step.prime 343393, Step.prime 343411, Step.prime 343433,
  Step.gap 343452 343481 114487 343461 [(31223, 343453, 3), (31223, 343453, 7)],
  Step.prime 343481, Step.prime 343489, Step.prime 343517, Step.prime 343543,
  Step.prime 343561, Step.prime 343589, Step.prime 343601, Step.prime 343627,
  Step.prime 343649, Step.prime 343667, Step.prime 343687, Step.prime 343709,
  Step.prime 343727,
  Step.gap 343740 343769 171877 343754 [(68749, 343745, 2)],
  Step.prime 343769, Step.prime 343787, Step.prime 343813, Step.prime 343831,
  Step.gap 343858 343891 171929 343858 [(179, 343859, 960)],
  Step.gap 343862 343891 171937 343874 [(68777, 343885, 2)],
  Step.prime 343891, Step.prime 343913, Step.prime 343939, Step.prime 343963,
  Step.gap 343968 343997 114661 343983 [(49139, 343973, 2), (49139, 343973, 4)],
  Step.prime 343997, Step.prime 344021, Step.prime 344039, Step.prime 344053,
  Step.gap 344054 344083 172031 344062 [(114691, 344073, 1)],
  Step.prime 344083, Step.prime 344111, Step.prime 344117,
  Step.gap 344124 344153 172069 344138 [(114713, 344139, 1)],
  Step.prime 344153, Step.prime 344177, Step.prime 344189, Step.prime 344213,
  Step.prime 344237, Step.prime 344263, Step.prime 344291, Step.prime 344293,
  Step.prime 344321, Step.prime 344347, Step.prime 344371,
  Step.gap 344388 344417 172199 344398 [(114799, 344397, 1)],
  Step.prime 344417, Step.prime 344429, Step.prime 344453, Step.prime 344479,
  Step.prime 344497,
  Step.gap 344514 344543 172259 344518 [(68903, 344515, 2)],
  Step.prime 344543, Step.prime 344567, Step.prime 344587, Step.prime 344611,
  Step.prime 344639, Step.prime 344653, Step.prime 344681, Step.prime 344693,
  Step.prime 344719,
  Step.gap 344720 344749 172373 344746 [(114913, 344739, 1)],
  Step.prime 344749, Step.prime 344759,
  Step.gap 344762 344791 86197 344788 [(49253, 344771, 1), (49253, 344771, 3), (49253, 344771, 5)],
  Step.prime 344791, Step.prime 344819, Step.prime 344843, Step.prime 344863,
  Step.prime 344887, Step.prime 344909, Step.prime 344921, Step.prime 344941,
  Step.prime 344969, Step.prime 344987, Step.prime 345011, Step.prime 345019
]
private lemma cert_chunk11 : checkChunk 343337 chunk11 345019 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 345047, Step.prime 345067, Step.prime 345089, Step.prime 345109,
  Step.prime 345133, Step.prime 345143,
  Step.gap 345152 345181 172583 345166 [(115057, 345171, 1)],
  Step.prime 345181, Step.prime 345193, Step.prime 345221, Step.prime 345229,
  Step.gap 345230 345259 172619 345238 [(115079, 345237, 1)],
  Step.prime 345259, Step.prime 345271,
  Step.gap 345278 345307 172649 345298 [(115099, 345297, 1)],
  Step.prime 345307, Step.prime 345329,
  Step.gap 345350 345379 115117 345351 [(6907, 345350, 16), (6907, 345350, 33)],
  Step.prime 345379,
  Step.gap 345384 345413 115133 345399 [(86351, 345404, 1), (86351, 345404, 2)],
  Step.prime 345413, Step.prime 345431, Step.prime 345451, Step.prime 345479,
  Step.prime 345487, Step.prime 345511, Step.prime 345533, Step.prime 345551,
  Step.prime 345577, Step.prime 345601, Step.prime 345607,
  Step.gap 345608 345637 172807 345614 [(115211, 345633, 1)],
  Step.prime 345637, Step.prime 345659, Step.prime 345679, Step.prime 345707,
  Step.prime 345733, Step.prime 345757, Step.prime 345773, Step.prime 345791,
  Step.prime 345817, Step.prime 345823,
  Step.gap 345824 345853 115279 345837 [(86461, 345844, 1), (86461, 345844, 2)],
  Step.prime 345853, Step.prime 345881, Step.prime 345907, Step.prime 345923,
  Step.prime 345937, Step.prime 345953, Step.prime 345979, Step.prime 345997,
  Step.prime 346013, Step.prime 346039, Step.prime 346051, Step.prime 346079,
  Step.prime 346097, Step.prime 346117, Step.prime 346141, Step.prime 346169,
  Step.prime 346187, Step.prime 346207, Step.prime 346223,
  Step.gap 346230 346259 86561 346244 [(69247, 346235, 1), (69247, 346235, 2), (69247, 346235, 3)],
  Step.prime 346259, Step.prime 346277, Step.prime 346303, Step.prime 346331,
  Step.prime 346349, Step.prime 346373, Step.prime 346399, Step.prime 346421,
  Step.prime 346447, Step.prime 346469,
  Step.gap 346472 346501 173249 346498 [(115499, 346497, 1)],
  Step.prime 346501, Step.prime 346529, Step.prime 346553, Step.prime 346561,
  Step.prime 346589, Step.prime 346607, Step.prime 346627, Step.prime 346651,
  Step.prime 346669
]
private lemma cert_chunk12 : checkChunk 345019 chunk12 346669 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 346670 346699 173347 346694 [(115561, 346683, 1)],
  Step.prime 346699, Step.prime 346721, Step.prime 346739, Step.prime 346763,
  Step.gap 346764 346793 115597 346791 [(86693, 346772, 1), (86693, 346772, 2)],
  Step.prime 346793,
  Step.gap 346802 346831 115603 346809 [(18253, 346807, 6), (18253, 346807, 12)],
  Step.prime 346831, Step.prime 346849, Step.prime 346877, Step.prime 346903,
  Step.gap 346904 346933 115637 346911 [(86729, 346916, 1), (86729, 346916, 2)],
  Step.prime 346933, Step.prime 346961, Step.prime 346963,
  Step.gap 346974 347003 173491 346982 [(115663, 346989, 1)],
  Step.prime 347003,
  Step.gap 347004 347033 86753 347012 [(69403, 347015, 1), (69403, 347015, 2), (69403, 347015, 3)],
  Step.prime 347033, Step.prime 347059, Step.prime 347071, Step.prime 347099,
  Step.gap 347100 347129 173561 347122 [(38569, 347121, 4)],
  Step.prime 347129, Step.prime 347143, Step.prime 347167, Step.prime 347183,
  Step.prime 347209, Step.prime 347233, Step.prime 347257,
  Step.gap 347258 347287 173629 347258 [(115757, 347271, 1)],
  Step.prime 347287, Step.prime 347299, Step.prime 347317, Step.prime 347341,
  Step.prime 347359,
  Step.gap 347372 347401 173687 347374 [(115793, 347379, 1)],
  Step.prime 347401, Step.prime 347411, Step.prime 347437, Step.prime 347443,
  Step.gap 347460 347489 115823 347469 [(69493, 347465, 1), (69493, 347465, 3)],
  Step.prime 347489, Step.prime 347513, Step.prime 347539, Step.prime 347563,
  Step.prime 347591, Step.prime 347609, Step.prime 347629, Step.prime 347651,
  Step.prime 347671,
  Step.gap 347678 347707 173839 347678 [(69539, 347695, 2)],
  Step.prime 347707, Step.prime 347731, Step.prime 347759, Step.prime 347779,
  Step.prime 347801, Step.prime 347821, Step.prime 347849, Step.prime 347873,
  Step.prime 347899,
  Step.gap 347900 347929 86981 347924 [(24851, 347914, 3), (18311, 347909, 9), (24851, 347914, 10)],
  Step.prime 347929, Step.prime 347957, Step.prime 347983, Step.prime 348011,
  Step.prime 348031, Step.prime 348053, Step.prime 348077, Step.prime 348097,
  Step.gap 348120 348149 174061 348122 [(116041, 348123, 1)],
  Step.prime 348149, Step.prime 348163, Step.prime 348191, Step.prime 348217,
  Step.prime 348241, Step.prime 348269, Step.prime 348287, Step.prime 348307,
  Step.prime 348323,
  Step.gap 348324 348353 174169 348338 [(116113, 348339, 1)],
  Step.prime 348353
]
private lemma cert_chunk13 : checkChunk 346669 chunk13 348353 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 348367, Step.prime 348389, Step.prime 348407, Step.prime 348433,
  Step.prime 348461, Step.prime 348487,
  Step.gap 348498 348527 174257 348514 [(116167, 348501, 1)],
  Step.prime 348527, Step.prime 348553, Step.prime 348571, Step.prime 348587,
  Step.gap 348588 348617 174299 348598 [(116201, 348603, 1)],
  Step.prime 348617, Step.prime 348643, Step.prime 348671,
  Step.gap 348680 348709 174347 348694 [(69739, 348695, 2)],
  Step.prime 348709, Step.prime 348731, Step.prime 348757, Step.prime 348779,
  Step.gap 348782 348811 116269 348807 [(69761, 348805, 1), (69761, 348805, 3)],
  Step.prime 348811, Step.prime 348839, Step.prime 348851,
  Step.gap 348854 348883 174431 348862 [(116293, 348879, 1)],
  Step.prime 348883, Step.prime 348911, Step.prime 348937, Step.prime 348949,
  Step.gap 348960 348989 174487 348974 [(49853, 348971, 3)],
  Step.prime 348989, Step.prime 349007,
  Step.gap 349010 349039 116341 349023 [(87257, 349028, 1), (87257, 349028, 2)],
  Step.prime 349039, Step.prime 349051, Step.prime 349079, Step.prime 349099,
  Step.prime 349121, Step.prime 349133,
  Step.gap 349142 349171 174571 349142 [(116387, 349161, 1)],
  Step.prime 349171, Step.prime 349199, Step.prime 349211,
  Step.gap 349212 349241 174617 349234 [(116411, 349233, 1)],
  Step.prime 349241,
  Step.gap 349262 349291 174631 349262 [(116423, 349269, 1)],
  Step.prime 349291, Step.prime 349313, Step.prime 349337, Step.prime 349357,
  Step.prime 349381, Step.prime 349409, Step.prime 349423,
  Step.gap 349442 349471 174721 349442 [(116483, 349449, 1)],
  Step.prime 349471, Step.prime 349499, Step.prime 349519, Step.prime 349529,
  Step.prime 349553, Step.prime 349579, Step.prime 349603,
  Step.gap 349608 349637 116539 349617 [(87407, 349628, 1), (87407, 349628, 2)],
  Step.prime 349637, Step.prime 349663, Step.prime 349667,
  Step.gap 349668 349697 87421 349684 [(24977, 349678, 3), (16651, 349671, 10), (24977, 349678, 10)],
  Step.prime 349697, Step.prime 349717, Step.prime 349729, Step.prime 349753,
  Step.prime 349759, Step.prime 349787, Step.prime 349813, Step.prime 349841,
  Step.prime 349849, Step.prime 349871,
  Step.gap 349874 349903 174943 349886 [(16661, 349881, 10)],
  Step.prime 349903, Step.prime 349931, Step.prime 349949, Step.prime 349967,
  Step.prime 349981, Step.prime 350003
]
private lemma cert_chunk14 : checkChunk 348353 chunk14 350000 = true := by
  decide +kernel

private theorem erdos_677_m_325000_to_349999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 325000 ≤ m) (hm_hi : m < 350000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 326659
  · exact checkChunk_sound chunk0 325000 326659 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 328271
    · exact checkChunk_sound chunk1 326659 328271 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 329899
      · exact checkChunk_sound chunk2 328271 329899 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 331603
        · exact checkChunk_sound chunk3 329899 331603 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 333209
          · exact checkChunk_sound chunk4 331603 333209 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 334889
            · exact checkChunk_sound chunk5 333209 334889 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 336577
              · exact checkChunk_sound chunk6 334889 336577 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 338207
                · exact checkChunk_sound chunk7 336577 338207 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 339914
                  · exact checkChunk_sound chunk8 338207 339914 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 341647
                    · exact checkChunk_sound chunk9 339914 341647 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 343337
                      · exact checkChunk_sound chunk10 341647 343337 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 345019
                        · exact checkChunk_sound chunk11 343337 345019 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 346669
                          · exact checkChunk_sound chunk12 345019 346669 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 348353
                            · exact checkChunk_sound chunk13 346669 348353 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 348353 350000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_325000_to_349999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
