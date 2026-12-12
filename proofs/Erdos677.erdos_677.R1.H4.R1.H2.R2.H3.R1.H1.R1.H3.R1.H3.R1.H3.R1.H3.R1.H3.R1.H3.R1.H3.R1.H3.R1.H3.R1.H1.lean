import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [450000, 475000)` for all `29 <= k` using a 1242-step
prime-ladder and multi-witness gap certificate (1083 prime steps, 159 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 350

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 476000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 350) * (3 + 2 * 350) := by omega
    have hnodiv := noDivFrom_sound n 350 3 h (by omega) hbound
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
    decide (p2 < 476000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 476000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 476000) &&
    isPrimeFast pNext &&
    decide (p1 < 476000) && isPrimeFast p1 &&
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
  Step.prime 450029,
  Step.gap 450038 450067 225023 450046 [(90011, 450055, 2)],
  Step.prime 450067, Step.prime 450083, Step.prime 450103, Step.prime 450127,
  Step.prime 450137, Step.prime 450161, Step.prime 450169, Step.prime 450193,
  Step.prime 450217, Step.prime 450239, Step.prime 450259, Step.prime 450287,
  Step.prime 450311,
  Step.gap 450314 450343 225167 450334 [(150107, 450321, 1)],
  Step.prime 450343, Step.prime 450367, Step.prime 450391, Step.prime 450413,
  Step.prime 450431, Step.prime 450451, Step.prime 450479, Step.prime 450503,
  Step.prime 450529, Step.prime 450557, Step.prime 450581, Step.prime 450601,
  Step.prime 450617, Step.prime 450643, Step.prime 450649, Step.prime 450677,
  Step.prime 450691, Step.prime 450719, Step.prime 450727,
  Step.gap 450732 450761 225373 450746 [(150247, 450741, 1)],
  Step.prime 450761, Step.prime 450787, Step.prime 450811, Step.prime 450839,
  Step.prime 450859, Step.prime 450887, Step.prime 450913, Step.prime 450929,
  Step.prime 450949, Step.prime 450971, Step.prime 450997, Step.prime 451013,
  Step.prime 451039, Step.prime 451057, Step.prime 451069, Step.prime 451097,
  Step.prime 451109,
  Step.gap 451130 451159 225569 451138 [(150379, 451137, 1)],
  Step.prime 451159, Step.prime 451183, Step.prime 451207,
  Step.gap 451220 451249 225613 451226 [(150407, 451221, 1)],
  Step.prime 451249, Step.prime 451277, Step.prime 451303, Step.prime 451331,
  Step.prime 451343, Step.prime 451361, Step.prime 451387, Step.prime 451411,
  Step.prime 451439, Step.prime 451441,
  Step.gap 451452 451481 225733 451466 [(30097, 451455, 7)],
  Step.prime 451481, Step.prime 451499, Step.prime 451523, Step.prime 451547,
  Step.prime 451553, Step.prime 451579, Step.prime 451601, Step.prime 451621,
  Step.prime 451637, Step.prime 451663, Step.prime 451691, Step.prime 451709,
  Step.prime 451723, Step.prime 451747, Step.prime 451771, Step.prime 451799,
  Step.prime 451823, Step.prime 451837, Step.prime 451859, Step.prime 451879,
  Step.prime 451903, Step.prime 451921, Step.prime 451939, Step.prime 451967,
  Step.prime 451987, Step.prime 452009, Step.prime 452033, Step.prime 452041,
  Step.gap 452048 452077 226027 452054 [(64579, 452053, 3)],
  Step.prime 452077, Step.prime 452087,
  Step.gap 452102 452131 113027 452108 [(25117, 452106, 4), (21529, 452109, 10), (25117, 452106, 13)]
]
private lemma cert_chunk0 : checkChunk 450000 chunk0 452102 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 452131, Step.prime 452159, Step.prime 452171, Step.prime 452191,
  Step.prime 452213, Step.prime 452239,
  Step.gap 452240 452269 226133 452266 [(64609, 452263, 3)],
  Step.prime 452269, Step.prime 452297,
  Step.gap 452300 452329 150769 452307 [(113081, 452324, 1), (113081, 452324, 2)],
  Step.prime 452329,
  Step.gap 452334 452363 226169 452338 [(150779, 452337, 1)],
  Step.prime 452363, Step.prime 452377, Step.prime 452401,
  Step.gap 452414 452443 75403 452418 [(30161, 452415, 2), (22621, 452420, 6), (30161, 452415, 7), (22621, 452420, 13), (30161, 452415, 12)],
  Step.prime 452443, Step.prime 452453,
  Step.gap 452468 452497 226241 452482 [(150827, 452481, 1)],
  Step.prime 452497, Step.prime 452521, Step.prime 452549,
  Step.gap 452550 452579 226283 452566 [(90511, 452555, 2)],
  Step.prime 452579, Step.prime 452597, Step.prime 452611, Step.prime 452633,
  Step.gap 452642 452671 150883 452649 [(113161, 452644, 1), (113161, 452644, 2)],
  Step.prime 452671, Step.prime 452689, Step.prime 452701,
  Step.gap 452702 452731 226357 452714 [(150907, 452721, 1)],
  Step.prime 452731, Step.prime 452759, Step.prime 452773, Step.prime 452797,
  Step.prime 452821, Step.prime 452831, Step.prime 452857, Step.prime 452873,
  Step.gap 452894 452923 226451 452902 [(150967, 452901, 1)],
  Step.prime 452923,
  Step.gap 452924 452953 226463 452926 [(150979, 452937, 1)],
  Step.prime 452953, Step.prime 452957, Step.prime 452983, Step.prime 452989,
  Step.gap 452994 453023 90599 452995 [(75503, 453018, 1), (75503, 453018, 2), (75503, 453018, 3), (75503, 453018, 4)],
  Step.prime 453023, Step.prime 453029, Step.prime 453053, Step.prime 453073,
  Step.gap 453078 453107 226549 453098 [(151027, 453081, 1)],
  Step.prime 453107, Step.prime 453133, Step.prime 453161, Step.prime 453181,
  Step.prime 453209, Step.prime 453227, Step.prime 453247, Step.prime 453269,
  Step.prime 453293, Step.prime 453317, Step.prime 453329, Step.prime 453347,
  Step.prime 453371, Step.prime 453379,
  Step.gap 453392 453421 226697 453394 [(90679, 453395, 2)],
  Step.prime 453421,
  Step.gap 453422 453451 151141 453423 [(113359, 453436, 1), (113359, 453436, 2)],
  Step.prime 453451, Step.prime 453461,
  Step.gap 453477 453527 226741 453482 [(151163, 453489, 1)],
  Step.gap 453498 453527 226753 453506 [(14629, 453499, 15)]
]
private lemma cert_chunk1 : checkChunk 452102 chunk1 453498 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 453527, Step.prime 453553, Step.prime 453571, Step.prime 453599,
  Step.prime 453617, Step.prime 453643, Step.prime 453671, Step.prime 453683,
  Step.prime 453709, Step.prime 453737, Step.prime 453757,
  Step.gap 453768 453797 75629 453774 [(45377, 453770, 1), (45377, 453770, 3), (26693, 453781, 8), (45377, 453770, 6), (45377, 453770, 8)],
  Step.prime 453797, Step.prime 453823, Step.prime 453851, Step.prime 453877,
  Step.prime 453889, Step.prime 453913, Step.prime 453931, Step.prime 453949,
  Step.prime 453977, Step.prime 453991, Step.prime 454009, Step.prime 454033,
  Step.prime 454061, Step.prime 454079,
  Step.gap 454080 454109 227053 454106 [(90821, 454105, 2)],
  Step.prime 454109,
  Step.gap 454112 454141 151379 454137 [(90823, 454115, 1), (90823, 454115, 3)],
  Step.prime 454141, Step.prime 454159, Step.prime 454183, Step.prime 454211,
  Step.prime 454231, Step.prime 454253, Step.prime 454277, Step.prime 454303,
  Step.prime 454331, Step.prime 454357, Step.prime 454379, Step.prime 454387,
  Step.prime 454409, Step.prime 454417,
  Step.gap 454422 454451 227219 454438 [(151477, 454431, 1)],
  Step.prime 454451, Step.prime 454453,
  Step.gap 454454 454483 227233 454466 [(50497, 454473, 4)],
  Step.prime 454483, Step.prime 454507, Step.prime 454513, Step.prime 454541,
  Step.prime 454547,
  Step.gap 454548 454577 227281 454562 [(151523, 454569, 1)],
  Step.prime 454577, Step.prime 454603, Step.prime 454627, Step.prime 454637,
  Step.gap 454644 454673 151553 454659 [(90931, 454655, 1), (90931, 454655, 3)],
  Step.prime 454673, Step.prime 454679,
  Step.gap 454680 454709 151561 454683 [(32479, 454706, 4), (32479, 454706, 9)],
  Step.prime 454709, Step.prime 454723,
  Step.gap 454730 454759 227371 454742 [(151579, 454737, 1)],
  Step.prime 454759, Step.prime 454777, Step.prime 454799, Step.prime 454823,
  Step.prime 454849, Step.prime 454859,
  Step.gap 454860 454889 227431 454862 [(90977, 454885, 2)],
  Step.prime 454889, Step.prime 454907, Step.prime 454931, Step.prime 454943,
  Step.prime 454969, Step.prime 454991, Step.prime 455011, Step.prime 455033,
  Step.prime 455053,
  Step.gap 455064 455093 227537 455074 [(151693, 455079, 1)],
  Step.prime 455093, Step.prime 455099, Step.prime 455123, Step.prime 455149,
  Step.prime 455177
]
private lemma cert_chunk2 : checkChunk 453498 chunk2 455177 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 455201, Step.prime 455227, Step.prime 455237, Step.prime 455263,
  Step.prime 455291, Step.prime 455317, Step.prime 455341, Step.prime 455353,
  Step.prime 455381, Step.prime 455407, Step.prime 455431, Step.prime 455443,
  Step.prime 455471, Step.prime 455491, Step.prime 455513, Step.prime 455537,
  Step.prime 455557, Step.prime 455579, Step.prime 455603, Step.prime 455627,
  Step.prime 455647, Step.prime 455659, Step.prime 455687, Step.prime 455711,
  Step.prime 455737, Step.prime 455761, Step.prime 455789, Step.prime 455809,
  Step.prime 455831, Step.prime 455849, Step.prime 455863, Step.prime 455881,
  Step.prime 455899, Step.prime 455921, Step.prime 455941, Step.prime 455969,
  Step.prime 455993, Step.prime 456013, Step.prime 456037, Step.prime 456061,
  Step.gap 456062 456091 152029 456087 [(35083, 456079, 4), (35083, 456079, 8)],
  Step.prime 456091, Step.prime 456119,
  Step.gap 456120 456149 228061 456122 [(152041, 456123, 1)],
  Step.prime 456149, Step.prime 456167, Step.prime 456193,
  Step.gap 456194 456223 228103 456206 [(91243, 456215, 2)],
  Step.prime 456223, Step.prime 456241,
  Step.gap 456254 456283 228131 456262 [(91253, 456265, 2)],
  Step.prime 456283, Step.prime 456293,
  Step.gap 456300 456329 114077 456308 [(45631, 456310, 2), (7243, 456309, 31), (45631, 456310, 7)],
  Step.prime 456329, Step.prime 456353, Step.prime 456377, Step.prime 456403,
  Step.prime 456427, Step.prime 456451, Step.prime 456461,
  Step.gap 456470 456499 91297 456485 [(76081, 456486, 1), (76081, 456486, 2), (76081, 456486, 3), (76081, 456486, 4)],
  Step.prime 456499, Step.prime 456523, Step.prime 456539, Step.prime 456559,
  Step.prime 456587, Step.prime 456613, Step.prime 456641, Step.prime 456653,
  Step.prime 456679, Step.prime 456697,
  Step.gap 456698 456727 228359 456718 [(152239, 456717, 1)],
  Step.prime 456727, Step.prime 456737, Step.prime 456763, Step.prime 456791,
  Step.prime 456811, Step.prime 456821,
  Step.gap 456842 456871 228421 456842 [(91369, 456845, 2)],
  Step.prime 456871, Step.prime 456899, Step.prime 456923, Step.prime 456949,
  Step.prime 456959, Step.prime 456979, Step.prime 457003, Step.prime 457021,
  Step.prime 457049, Step.prime 457057,
  Step.gap 457058 457087 228539 457078 [(35159, 457067, 6)]
]
private lemma cert_chunk3 : checkChunk 455177 chunk3 457058 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 457087, Step.prime 457099, Step.prime 457117, Step.prime 457139,
  Step.prime 457153,
  Step.gap 457154 457183 228587 457174 [(152393, 457179, 1)],
  Step.prime 457183, Step.prime 457201, Step.prime 457229, Step.prime 457253,
  Step.prime 457279, Step.prime 457307, Step.prime 457333, Step.prime 457339,
  Step.prime 457367, Step.prime 457393, Step.prime 457421, Step.prime 457433,
  Step.prime 457459, Step.prime 457469,
  Step.gap 457478 457507 114371 457484 [(91499, 457495, 1), (91499, 457495, 2), (91499, 457495, 3)],
  Step.prime 457507, Step.prime 457517,
  Step.gap 457518 457547 228773 457546 [(41593, 457523, 5)],
  Step.prime 457547, Step.prime 457571,
  Step.gap 457578 457607 228799 457598 [(152533, 457599, 1)],
  Step.prime 457607, Step.prime 457621, Step.prime 457643, Step.prime 457669,
  Step.prime 457697, Step.prime 457711, Step.prime 457739, Step.prime 457757,
  Step.gap 457760 457789 228887 457774 [(21799, 457779, 10)],
  Step.prime 457789, Step.prime 457817, Step.prime 457837,
  Step.gap 457842 457871 228929 457858 [(152617, 457851, 1)],
  Step.prime 457871, Step.prime 457889, Step.prime 457913,
  Step.gap 457914 457943 228961 457922 [(152641, 457923, 1)],
  Step.prime 457943,
  Step.gap 457950 457979 228983 457966 [(152657, 457971, 1)],
  Step.prime 457979, Step.prime 457987, Step.prime 458009, Step.prime 458027,
  Step.prime 458053, Step.prime 458069,
  Step.gap 458090 458119 28631 458096 [(11173, 458093, 2), (11173, 458093, 5), (11173, 458093, 7), (11173, 458093, 10), (11173, 458093, 12), (11173, 458093, 15), (11173, 458093, 17), (11173, 458093, 20), (11173, 458093, 23), (11173, 458093, 25), (11173, 458093, 28), (11173, 458093, 30), (11173, 458093, 33), (11173, 458093, 35), (11173, 458093, 38)],
  Step.prime 458119, Step.prime 458123,
  Step.gap 458144 458173 152717 458151 [(57269, 458152, 2), (57269, 458152, 5)],
  Step.prime 458173, Step.prime 458197, Step.prime 458219, Step.prime 458239,
  Step.gap 458255 458309 229133 458266 [(152753, 458259, 1)],
  Step.gap 458280 458309 114571 458284 [(4283, 458281, 26), (4283, 458281, 53), (4283, 458281, 80)],
  Step.prime 458309, Step.prime 458333, Step.prime 458357, Step.prime 458377,
  Step.prime 458401, Step.prime 458407,
  Step.gap 458420 458449 229217 458434 [(152809, 458427, 1)],
  Step.prime 458449
]
private lemma cert_chunk4 : checkChunk 457058 chunk4 458449 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 458477, Step.prime 458501,
  Step.gap 458502 458531 229261 458522 [(152843, 458529, 1)],
  Step.prime 458531, Step.prime 458543, Step.prime 458569, Step.prime 458593,
  Step.prime 458621, Step.prime 458639, Step.prime 458663, Step.prime 458683,
  Step.prime 458701, Step.prime 458729, Step.prime 458747,
  Step.gap 458760 458789 114691 458764 [(91753, 458765, 1), (91753, 458765, 2), (91753, 458765, 3)],
  Step.prime 458789, Step.prime 458807, Step.prime 458819,
  Step.gap 458820 458849 229423 458846 [(152947, 458841, 1)],
  Step.prime 458849, Step.prime 458863, Step.prime 458891, Step.prime 458917,
  Step.prime 458929, Step.prime 458957, Step.prime 458981, Step.prime 459007,
  Step.prime 459031, Step.prime 459047,
  Step.gap 459060 459089 114769 459076 [(91813, 459065, 1), (91813, 459065, 2), (91813, 459065, 3)],
  Step.prime 459089, Step.prime 459113, Step.prime 459127,
  Step.gap 459138 459167 28697 459152 [(19963, 459149, 1), (19963, 459149, 2), (19963, 459149, 4), (19963, 459149, 5), (19963, 459149, 7), (19963, 459149, 8), (19963, 459149, 10), (19963, 459149, 11), (19963, 459149, 12), (19963, 459149, 14), (19963, 459149, 15), (19963, 459149, 17), (19963, 459149, 18), (19963, 459149, 20), (19963, 459149, 21)],
  Step.prime 459167, Step.prime 459181, Step.prime 459209, Step.prime 459233,
  Step.prime 459257, Step.prime 459271, Step.prime 459293, Step.prime 459317,
  Step.prime 459343, Step.prime 459353, Step.prime 459377, Step.prime 459397,
  Step.prime 459421, Step.prime 459443, Step.prime 459469, Step.prime 459479,
  Step.gap 459480 459509 229753 459506 [(41771, 459481, 5)],
  Step.prime 459509, Step.prime 459523,
  Step.gap 459544 459593 91909 459545 [(51061, 459549, 1), (51061, 459549, 3), (51061, 459549, 5), (51061, 459549, 7)],
  Step.gap 459564 459593 153191 459573 [(28723, 459568, 5), (28723, 459568, 10)],
  Step.prime 459593, Step.prime 459619, Step.prime 459647, Step.prime 459671,
  Step.prime 459691, Step.prime 459703,
  Step.gap 459712 459749 91943 459715 [(35363, 459719, 2), (35363, 459719, 5), (35363, 459719, 7), (35363, 459719, 10)],
  Step.gap 459720 459749 153247 459741 [(65677, 459739, 2), (65677, 459739, 4)],
  Step.prime 459749, Step.prime 459763, Step.prime 459791, Step.prime 459817,
  Step.prime 459841, Step.prime 459847
]
private lemma cert_chunk5 : checkChunk 458449 chunk5 459847 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.gap 459854 459883 229937 459874 [(153287, 459861, 1)],
  Step.prime 459883,
  Step.gap 459884 459913 229949 459898 [(65701, 459907, 3)],
  Step.prime 459913, Step.prime 459937, Step.prime 459961,
  Step.gap 459984 460013 114997 459988 [(91997, 459985, 1), (91997, 459985, 2), (91997, 459985, 3)],
  Step.prime 460013, Step.prime 460039, Step.prime 460063, Step.prime 460091,
  Step.prime 460111, Step.prime 460127, Step.prime 460147, Step.prime 460171,
  Step.prime 460189, Step.prime 460217, Step.prime 460231, Step.prime 460247,
  Step.prime 460267, Step.prime 460289, Step.prime 460301,
  Step.gap 460308 460337 153443 460329 [(115079, 460316, 1), (115079, 460316, 2)],
  Step.prime 460337, Step.prime 460349, Step.prime 460373, Step.prime 460393,
  Step.prime 460417,
  Step.gap 460422 460451 230221 460442 [(65777, 460439, 3)],
  Step.prime 460451, Step.prime 460477,
  Step.gap 460485 460531 153499 460497 [(115123, 460492, 1), (115123, 460492, 2)],
  Step.gap 460502 460531 230257 460514 [(21929, 460509, 10)],
  Step.prime 460531, Step.prime 460543, Step.prime 460571, Step.prime 460589,
  Step.prime 460609, Step.prime 460637, Step.prime 460657, Step.prime 460673,
  Step.prime 460697, Step.prime 460721,
  Step.gap 460742 460771 57593 460744 [(9403, 460747, 6), (9403, 460747, 12), (9403, 460747, 18), (9403, 460747, 24), (9403, 460747, 30), (9403, 460747, 36), (9403, 460747, 42)],
  Step.prime 460771, Step.prime 460793, Step.prime 460813, Step.prime 460841,
  Step.prime 460843, Step.prime 460871, Step.prime 460891, Step.prime 460919,
  Step.prime 460937, Step.prime 460951, Step.prime 460979, Step.prime 460991,
  Step.prime 461017,
  Step.gap 461022 461051 115259 461036 [(76837, 461022, 1), (4657, 461043, 49), (76837, 461022, 4)],
  Step.prime 461051, Step.prime 461059,
  Step.gap 461064 461093 230539 461078 [(153689, 461067, 1)],
  Step.prime 461093, Step.prime 461119, Step.prime 461147, Step.prime 461171,
  Step.prime 461191, Step.prime 461207, Step.prime 461233, Step.prime 461257,
  Step.prime 461273, Step.prime 461299, Step.prime 461327, Step.prime 461333,
  Step.prime 461359, Step.prime 461381, Step.prime 461407, Step.prime 461413,
  Step.prime 461441, Step.prime 461467, Step.prime 461479, Step.prime 461507,
  Step.prime 461521,
  Step.gap 461532 461561 230773 461546 [(51283, 461547, 4)]
]
private lemma cert_chunk6 : checkChunk 459847 chunk6 461532 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 461561, Step.prime 461581, Step.prime 461609, Step.prime 461627,
  Step.prime 461653, Step.prime 461677, Step.prime 461693, Step.prime 461717,
  Step.gap 461745 461801 230873 461746 [(331, 461745, 697)],
  Step.gap 461772 461801 35521 461773 [(619, 461774, 57), (619, 461774, 114), (619, 461774, 172), (619, 461774, 229), (373, 461774, 476), (619, 461774, 344), (619, 461774, 401), (373, 461774, 761), (619, 461774, 516), (619, 461774, 573), (619, 461774, 631), (619, 461774, 688)],
  Step.prime 461801, Step.prime 461819, Step.prime 461843, Step.prime 461861,
  Step.prime 461887, Step.prime 461891, Step.prime 461917, Step.prime 461933,
  Step.prime 461957, Step.prime 461983,
  Step.gap 461984 462013 231001 462002 [(154001, 462003, 1)],
  Step.prime 462013, Step.prime 462041, Step.prime 462067, Step.prime 462079,
  Step.prime 462103, Step.prime 462131, Step.prime 462149,
  Step.gap 462152 462181 231079 462158 [(154057, 462171, 1)],
  Step.prime 462181, Step.prime 462199, Step.prime 462221, Step.prime 462239,
  Step.prime 462263, Step.prime 462271,
  Step.gap 462278 462307 154097 462291 [(115571, 462284, 1), (115571, 462284, 2)],
  Step.prime 462307, Step.prime 462331, Step.prime 462337, Step.prime 462361,
  Step.prime 462377, Step.prime 462401, Step.prime 462421, Step.prime 462443,
  Step.prime 462467, Step.prime 462493, Step.prime 462499,
  Step.gap 462500 462529 115631 462524 [(92503, 462515, 1), (92503, 462515, 2), (92503, 462515, 3)],
  Step.prime 462529, Step.prime 462557, Step.prime 462577, Step.prime 462589,
  Step.prime 462607, Step.prime 462629, Step.prime 462653, Step.prime 462677,
  Step.prime 462697, Step.prime 462719, Step.prime 462739,
  Step.gap 462744 462773 231379 462758 [(92551, 462755, 2)],
  Step.prime 462773,
  Step.gap 462798 462827 154267 462801 [(14929, 462799, 10), (14929, 462799, 20)],
  Step.prime 462827, Step.prime 462851, Step.prime 462871, Step.prime 462899,
  Step.prime 462911, Step.prime 462937, Step.prime 462953,
  Step.gap 462954 462983 231481 462962 [(154321, 462963, 1)],
  Step.prime 462983, Step.prime 463003, Step.prime 463031, Step.prime 463033,
  Step.gap 463037 463093 231529 463058 [(154351, 463053, 1)],
  Step.gap 463064 463093 231533 463066 [(30871, 463065, 7)],
  Step.prime 463093, Step.prime 463103
]
private lemma cert_chunk7 : checkChunk 461532 chunk7 463103 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.gap 463128 463157 115783 463132 [(12517, 463129, 9), (12517, 463129, 18), (12517, 463129, 27)],
  Step.prime 463157, Step.prime 463181, Step.prime 463207, Step.prime 463231,
  Step.prime 463249, Step.prime 463261, Step.prime 463283, Step.prime 463303,
  Step.prime 463321, Step.prime 463343, Step.prime 463363, Step.prime 463387,
  Step.prime 463399,
  Step.gap 463404 463433 231709 463418 [(92683, 463415, 2)],
  Step.prime 463433, Step.prime 463459, Step.prime 463483, Step.prime 463511,
  Step.prime 463537, Step.prime 463549,
  Step.gap 463550 463579 231779 463558 [(154523, 463569, 1)],
  Step.prime 463579,
  Step.gap 463584 463613 231799 463598 [(92717, 463585, 2)],
  Step.prime 463613, Step.prime 463633, Step.prime 463649, Step.prime 463663,
  Step.prime 463679, Step.prime 463693, Step.prime 463717, Step.prime 463741,
  Step.prime 463763, Step.prime 463787, Step.prime 463807, Step.prime 463831,
  Step.prime 463849, Step.prime 463873, Step.prime 463891, Step.prime 463919,
  Step.prime 463921, Step.prime 463949, Step.prime 463973, Step.prime 463993,
  Step.prime 464021, Step.prime 464047, Step.prime 464069, Step.prime 464089,
  Step.gap 464090 464119 232051 464102 [(154699, 464097, 1)],
  Step.prime 464119, Step.prime 464143, Step.prime 464171, Step.prime 464197,
  Step.prime 464213, Step.prime 464237, Step.prime 464263, Step.prime 464291,
  Step.prime 464311, Step.prime 464327, Step.prime 464351, Step.prime 464371,
  Step.prime 464383,
  Step.gap 464384 464413 154799 464397 [(116101, 464404, 1), (116101, 464404, 2)],
  Step.prime 464413, Step.prime 464437, Step.prime 464459, Step.prime 464483,
  Step.gap 464492 464521 92899 464495 [(77417, 464502, 1), (77417, 464502, 2), (77417, 464502, 3), (77417, 464502, 4)],
  Step.prime 464521, Step.prime 464549, Step.prime 464561, Step.prime 464587,
  Step.prime 464603, Step.prime 464621, Step.prime 464647, Step.prime 464663,
  Step.prime 464687, Step.prime 464699,
  Step.gap 464712 464741 232363 464726 [(2851, 464713, 81)],
  Step.prime 464741, Step.prime 464767, Step.prime 464777, Step.prime 464803,
  Step.prime 464819, Step.prime 464843, Step.prime 464857, Step.prime 464879,
  Step.prime 464897, Step.prime 464923, Step.prime 464951, Step.prime 464963,
  Step.prime 464983, Step.prime 465011
]
private lemma cert_chunk8 : checkChunk 463103 chunk8 465011 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 465019, Step.prime 465041, Step.prime 465067, Step.prime 465089,
  Step.prime 465107, Step.prime 465133, Step.prime 465161, Step.prime 465187,
  Step.prime 465211,
  Step.gap 465230 465259 93047 465235 [(29077, 465232, 3), (29077, 465232, 6), (29077, 465232, 9), (29077, 465232, 12)],
  Step.prime 465259, Step.prime 465281, Step.prime 465299, Step.prime 465319,
  Step.prime 465337,
  Step.gap 465344 465373 232681 465362 [(155119, 465357, 1)],
  Step.prime 465373, Step.prime 465383, Step.prime 465407, Step.prime 465433,
  Step.gap 465434 465463 155153 465459 [(116359, 465436, 1), (116359, 465436, 2)],
  Step.prime 465463, Step.prime 465469,
  Step.gap 465473 465523 232741 465482 [(155161, 465483, 1)],
  Step.gap 465494 465523 232751 465502 [(155167, 465501, 1)],
  Step.prime 465523, Step.prime 465551,
  Step.gap 465552 465581 232777 465554 [(155191, 465573, 1)],
  Step.prime 465581, Step.prime 465587, Step.prime 465611, Step.prime 465631,
  Step.prime 465659, Step.prime 465679, Step.prime 465701, Step.prime 465721,
  Step.prime 465743, Step.prime 465761, Step.prime 465781, Step.prime 465809,
  Step.prime 465833, Step.prime 465841,
  Step.gap 465844 465887 116461 465844 [(93169, 465845, 1), (93169, 465845, 2), (93169, 465845, 3)],
  Step.gap 465858 465887 155291 465873 [(66553, 465871, 2), (66553, 465871, 4)],
  Step.prime 465887, Step.prime 465901, Step.prime 465929, Step.prime 465947,
  Step.gap 465948 465977 232987 465974 [(155317, 465951, 1)],
  Step.prime 465977, Step.prime 465989, Step.prime 466009, Step.prime 466033,
  Step.prime 466061, Step.prime 466087, Step.prime 466091,
  Step.gap 466092 466121 155371 466113 [(66587, 466109, 2), (66587, 466109, 4)],
  Step.prime 466121, Step.prime 466139, Step.prime 466153, Step.prime 466181,
  Step.prime 466201,
  Step.gap 466214 466243 233113 466226 [(51803, 466227, 4)],
  Step.prime 466243, Step.prime 466267, Step.prime 466283, Step.prime 466303,
  Step.prime 466331, Step.prime 466357, Step.prime 466373,
  Step.gap 466380 466409 233201 466402 [(155461, 466383, 1)],
  Step.prime 466409, Step.prime 466423, Step.prime 466451,
  Step.gap 466454 466483 233239 466478 [(51829, 466461, 4)],
  Step.prime 466483,
  Step.gap 466488 466517 233251 466502 [(155501, 466503, 1)],
  Step.prime 466517, Step.prime 466537
]
private lemma cert_chunk9 : checkChunk 465011 chunk9 466537 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 466561, Step.prime 466579, Step.prime 466603, Step.prime 466619,
  Step.prime 466637, Step.prime 466651, Step.prime 466673,
  Step.gap 466688 466717 233347 466694 [(9151, 466701, 25)],
  Step.prime 466717, Step.prime 466733, Step.prime 466751, Step.prime 466777,
  Step.prime 466801, Step.prime 466819,
  Step.gap 466824 466853 233423 466846 [(155609, 466827, 1)],
  Step.prime 466853, Step.prime 466859,
  Step.gap 466868 466897 233437 466874 [(155627, 466881, 1)],
  Step.prime 466897, Step.prime 466919,
  Step.gap 466922 466951 116731 466924 [(33353, 466942, 3), (10859, 466937, 21), (33353, 466942, 10)],
  Step.prime 466951, Step.prime 466957,
  Step.gap 466968 466997 233489 466978 [(155657, 466971, 1)],
  Step.prime 466997, Step.prime 467021,
  Step.gap 467034 467063 93407 467035 [(77839, 467034, 1), (77839, 467034, 2), (77839, 467034, 3), (77839, 467034, 4)],
  Step.prime 467063, Step.prime 467083, Step.prime 467101, Step.prime 467123,
  Step.prime 467147, Step.prime 467171, Step.prime 467197, Step.prime 467213,
  Step.prime 467239, Step.prime 467261,
  Step.gap 467264 467293 233641 467282 [(31151, 467265, 7)],
  Step.prime 467293, Step.prime 467317, Step.prime 467333, Step.prime 467353,
  Step.prime 467371, Step.prime 467399, Step.prime 467417, Step.prime 467437,
  Step.prime 467447, Step.prime 467473, Step.prime 467497, Step.prime 467507,
  Step.prime 467531, Step.prime 467557,
  Step.gap 467558 467587 155861 467583 [(66797, 467579, 2), (66797, 467579, 4)],
  Step.prime 467587, Step.prime 467611, Step.prime 467633, Step.prime 467657,
  Step.prime 467681, Step.prime 467699, Step.prime 467713, Step.prime 467737,
  Step.prime 467749, Step.prime 467773, Step.prime 467783,
  Step.gap 467784 467813 116953 467812 [(93559, 467795, 1), (93559, 467795, 2), (93559, 467795, 3)],
  Step.prime 467813, Step.prime 467833,
  Step.gap 467838 467867 233923 467846 [(22279, 467859, 10)],
  Step.prime 467867, Step.prime 467893, Step.prime 467903, Step.prime 467927,
  Step.prime 467953, Step.prime 467977, Step.prime 468001, Step.prime 468029,
  Step.prime 468049, Step.prime 468071, Step.prime 468079, Step.prime 468107,
  Step.prime 468133, Step.prime 468157, Step.prime 468173, Step.prime 468199,
  Step.gap 468210 468239 156071 468213 [(117053, 468212, 1), (117053, 468212, 2)]
]
private lemma cert_chunk10 : checkChunk 466537 chunk10 468210 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 468239, Step.prime 468253, Step.prime 468277, Step.prime 468289,
  Step.gap 468290 468319 234149 468298 [(15107, 468317, 15)],
  Step.prime 468319, Step.prime 468323,
  Step.gap 468324 468353 234167 468334 [(156109, 468327, 1)],
  Step.prime 468353, Step.prime 468371, Step.prime 468389,
  Step.gap 468392 468421 234203 468406 [(156139, 468417, 1)],
  Step.prime 468421, Step.prime 468439, Step.prime 468463, Step.prime 468491,
  Step.prime 468509, Step.prime 468527, Step.prime 468551, Step.prime 468577,
  Step.prime 468599, Step.prime 468623, Step.prime 468647, Step.prime 468667,
  Step.prime 468691, Step.prime 468719, Step.prime 468739, Step.prime 468761,
  Step.prime 468781, Step.prime 468803, Step.prime 468821, Step.prime 468841,
  Step.prime 468869, Step.prime 468893, Step.prime 468913,
  Step.gap 468924 468953 234467 468934 [(93787, 468935, 2)],
  Step.prime 468953, Step.prime 468973, Step.prime 468983, Step.prime 469009,
  Step.prime 469037,
  Step.gap 469040 469069 234529 469058 [(156353, 469059, 1)],
  Step.prime 469069,
  Step.gap 469070 469099 234547 469094 [(156361, 469083, 1)],
  Step.prime 469099, Step.prime 469127, Step.prime 469153, Step.prime 469169,
  Step.prime 469193, Step.prime 469219, Step.prime 469241, Step.prime 469267,
  Step.prime 469283, Step.prime 469303, Step.prime 469331, Step.prime 469351,
  Step.prime 469379, Step.prime 469397, Step.prime 469411, Step.prime 469439,
  Step.prime 469457,
  Step.gap 469458 469487 234743 469486 [(156493, 469479, 1)],
  Step.prime 469487, Step.prime 469501, Step.prime 469529, Step.prime 469543,
  Step.prime 469561, Step.prime 469589, Step.prime 469613, Step.prime 469631,
  Step.prime 469657, Step.prime 469673, Step.prime 469691, Step.prime 469717,
  Step.prime 469723, Step.prime 469747, Step.prime 469769, Step.prime 469793,
  Step.prime 469811, Step.prime 469823, Step.prime 469849, Step.prime 469877,
  Step.prime 469891, Step.prime 469919, Step.prime 469939, Step.prime 469957,
  Step.prime 469979, Step.prime 469993, Step.prime 470021, Step.prime 470039,
  Step.prime 470059, Step.prime 470087, Step.prime 470089,
  Step.gap 470102 470131 235057 470114 [(156703, 470109, 1)],
  Step.prime 470131, Step.prime 470153, Step.prime 470179, Step.prime 470207,
  Step.prime 470227
]
private lemma cert_chunk11 : checkChunk 468210 chunk11 470227 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 470251, Step.prime 470279, Step.prime 470303, Step.prime 470317,
  Step.prime 470333, Step.prime 470359,
  Step.gap 470360 470389 235181 470362 [(15173, 470363, 15)],
  Step.prime 470389, Step.prime 470417, Step.prime 470443, Step.prime 470471,
  Step.prime 470489, Step.prime 470513, Step.prime 470539, Step.prime 470551,
  Step.prime 470579, Step.prime 470599, Step.prime 470627, Step.prime 470653,
  Step.prime 470669, Step.prime 470689, Step.prime 470711, Step.prime 470731,
  Step.prime 470749,
  Step.gap 470750 470779 94153 470765 [(42797, 470767, 2), (42797, 470767, 4), (42797, 470767, 6), (42797, 470767, 8)],
  Step.prime 470779, Step.prime 470791, Step.prime 470819, Step.prime 470837,
  Step.prime 470863, Step.prime 470891, Step.prime 470903, Step.prime 470927,
  Step.prime 470947, Step.prime 470959,
  Step.gap 470964 470993 235493 470986 [(36229, 470977, 6)],
  Step.prime 470993, Step.prime 471007,
  Step.gap 471012 471041 235513 471026 [(157007, 471021, 1)],
  Step.prime 471041, Step.prime 471061, Step.prime 471089, Step.prime 471101,
  Step.gap 471108 471137 235559 471118 [(157037, 471111, 1)],
  Step.prime 471137, Step.prime 471161, Step.prime 471187, Step.prime 471209,
  Step.prime 471217, Step.prime 471241, Step.prime 471259, Step.prime 471283,
  Step.prime 471301, Step.prime 471313,
  Step.gap 471324 471353 235663 471326 [(157109, 471327, 1)],
  Step.prime 471353,
  Step.gap 471360 471389 157127 471381 [(117841, 471364, 1), (117841, 471364, 2)],
  Step.prime 471389, Step.prime 471407,
  Step.gap 471410 471439 157141 471423 [(47143, 471430, 3), (47143, 471430, 6)],
  Step.prime 471439, Step.prime 471467, Step.prime 471487, Step.prime 471509,
  Step.prime 471533, Step.prime 471553, Step.prime 471571, Step.prime 471593,
  Step.prime 471619, Step.prime 471641, Step.prime 471659, Step.prime 471683,
  Step.prime 471703, Step.prime 471721, Step.prime 471749, Step.prime 471769,
  Step.prime 471791, Step.prime 471817, Step.prime 471841, Step.prime 471853,
  Step.prime 471871, Step.prime 471893, Step.prime 471907, Step.prime 471931,
  Step.prime 471959,
  Step.gap 471968 471997 157327 471981 [(94397, 471985, 1), (94397, 471985, 3)],
  Step.prime 471997, Step.prime 472019, Step.prime 472027, Step.prime 472051,
  Step.prime 472067
]
private lemma cert_chunk12 : checkChunk 470227 chunk12 472067 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 472074 472103 157363 472089 [(59011, 472088, 2), (59011, 472088, 5)],
  Step.prime 472103, Step.prime 472127, Step.prime 472151, Step.prime 472163,
  Step.prime 472189, Step.prime 472193,
  Step.gap 472218 472247 236111 472222 [(42929, 472219, 5)],
  Step.prime 472247, Step.prime 472273, Step.prime 472301, Step.prime 472319,
  Step.prime 472333, Step.prime 472349, Step.prime 472369, Step.prime 472393,
  Step.prime 472421,
  Step.gap 472428 472457 236219 472438 [(157483, 472449, 1)],
  Step.prime 472457, Step.prime 472477,
  Step.gap 472494 472523 59063 472504 [(7621, 472502, 7), (7621, 472502, 15), (7621, 472502, 23), (5981, 472499, 39), (7621, 472502, 38), (7621, 472502, 46), (7621, 472502, 54)],
  Step.prime 472523, Step.prime 472543, Step.prime 472561, Step.prime 472573,
  Step.prime 472597,
  Step.gap 472602 472631 59077 472616 [(16879, 472612, 3), (12437, 472606, 9), (16879, 472612, 10), (11527, 472607, 20), (16879, 472612, 17), (12437, 472606, 28), (16879, 472612, 24)],
  Step.prime 472631, Step.prime 472643, Step.prime 472669, Step.prime 472697,
  Step.prime 472721, Step.prime 472741, Step.prime 472763,
  Step.gap 472764 472793 236387 472774 [(42979, 472769, 5)],
  Step.prime 472793, Step.prime 472817, Step.prime 472837, Step.prime 472859,
  Step.prime 472883, Step.prime 472909, Step.prime 472937, Step.prime 472963,
  Step.gap 472964 472993 118247 472988 [(94597, 472985, 1), (94597, 472985, 2), (94597, 472985, 3)],
  Step.prime 472993, Step.prime 473021, Step.prime 473027,
  Step.gap 473036 473089 236527 473054 [(157679, 473037, 1)],
  Step.gap 473060 473089 94613 473065 [(1289, 473063, 73), (1289, 473063, 146), (1289, 473063, 220), (1289, 473063, 293)],
  Step.prime 473089, Step.prime 473117, Step.prime 473141, Step.prime 473167,
  Step.prime 473191, Step.prime 473219, Step.prime 473227,
  Step.gap 473228 473257 236627 473254 [(157747, 473241, 1)],
  Step.prime 473257, Step.prime 473279, Step.prime 473293, Step.prime 473321,
  Step.prime 473327, Step.prime 473353, Step.prime 473381, Step.prime 473383,
  Step.prime 473411, Step.prime 473419, Step.prime 473443, Step.prime 473471,
  Step.prime 473497, Step.prime 473519, Step.prime 473533, Step.prime 473549,
  Step.gap 473550 473579 236783 473566 [(67651, 473557, 3)],
  Step.prime 473579
]
private lemma cert_chunk13 : checkChunk 472067 chunk13 473579 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 473597, Step.prime 473617, Step.prime 473633, Step.prime 473659,
  Step.gap 473663 473719 157889 473667 [(59209, 473672, 2), (59209, 473672, 5)],
  Step.gap 473690 473719 157897 473691 [(118423, 473692, 1), (118423, 473692, 2)],
  Step.prime 473719, Step.prime 473743, Step.prime 473761, Step.prime 473789,
  Step.gap 473804 473833 236909 473818 [(12149, 473811, 19)],
  Step.prime 473833, Step.prime 473861, Step.prime 473887, Step.prime 473911,
  Step.prime 473939, Step.prime 473953, Step.prime 473981, Step.prime 473999,
  Step.prime 474017, Step.prime 474043, Step.prime 474059, Step.prime 474077,
  Step.prime 474101, Step.prime 474127, Step.prime 474151, Step.prime 474169,
  Step.prime 474197, Step.prime 474223, Step.prime 474241, Step.prime 474263,
  Step.prime 474289, Step.prime 474311, Step.prime 474337, Step.prime 474359,
  Step.prime 474379, Step.prime 474391, Step.prime 474413, Step.prime 474437,
  Step.prime 474443,
  Step.gap 474450 474479 237233 474466 [(43133, 474463, 5)],
  Step.prime 474479, Step.prime 474503,
  Step.gap 474504 474533 237257 474514 [(94903, 474515, 2)],
  Step.prime 474533, Step.prime 474557, Step.prime 474583,
  Step.gap 474590 474619 237301 474602 [(158201, 474603, 1)],
  Step.prime 474619, Step.prime 474647, Step.prime 474671,
  Step.gap 474678 474707 237343 474686 [(158233, 474699, 1)],
  Step.prime 474707, Step.prime 474709, Step.prime 474737, Step.prime 474757,
  Step.prime 474779, Step.prime 474787, Step.prime 474811, Step.prime 474839,
  Step.prime 474857,
  Step.gap 474870 474899 158293 474879 [(59359, 474872, 2), (59359, 474872, 5)],
  Step.prime 474899, Step.prime 474923, Step.prime 474949, Step.prime 474977,
  Step.prime 474983,
  Step.gap 475008 475037 47501 475010 [(1237, 475008, 38), (1237, 475008, 76), (1237, 475008, 115), (1237, 475008, 153), (241, 475011, 985), (1237, 475008, 230), (1237, 475008, 268), (1237, 475008, 307), (1237, 475008, 345)]
]
private lemma cert_chunk14 : checkChunk 473579 chunk14 475000 = true := by
  decide +kernel

private theorem erdos_677_m_450000_to_474999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 450000 ≤ m) (hm_hi : m < 475000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 452102
  · exact checkChunk_sound chunk0 450000 452102 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 453498
    · exact checkChunk_sound chunk1 452102 453498 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 455177
      · exact checkChunk_sound chunk2 453498 455177 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 457058
        · exact checkChunk_sound chunk3 455177 457058 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 458449
          · exact checkChunk_sound chunk4 457058 458449 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 459847
            · exact checkChunk_sound chunk5 458449 459847 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 461532
              · exact checkChunk_sound chunk6 459847 461532 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 463103
                · exact checkChunk_sound chunk7 461532 463103 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 465011
                  · exact checkChunk_sound chunk8 463103 465011 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 466537
                    · exact checkChunk_sound chunk9 465011 466537 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 468210
                      · exact checkChunk_sound chunk10 466537 468210 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 470227
                        · exact checkChunk_sound chunk11 468210 470227 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 472067
                          · exact checkChunk_sound chunk12 470227 472067 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 473579
                            · exact checkChunk_sound chunk13 472067 473579 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 473579 475000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_450000_to_474999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
