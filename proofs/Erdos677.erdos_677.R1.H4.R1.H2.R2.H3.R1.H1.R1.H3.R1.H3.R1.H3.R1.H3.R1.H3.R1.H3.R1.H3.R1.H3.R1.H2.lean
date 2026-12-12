import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [425000, 450000)` for all `29 <= k` using a 1242-step
prime-ladder and multi-witness gap certificate (1070 prime steps, 172 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 340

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 451000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 340) * (3 + 2 * 340) := by omega
    have hnodiv := noDivFrom_sound n 340 3 h (by omega) hbound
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
    decide (p2 < 451000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 451000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 451000) &&
    isPrimeFast pNext &&
    decide (p1 < 451000) && isPrimeFast p1 &&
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
  Step.prime 425027, Step.prime 425039, Step.prime 425059, Step.prime 425083,
  Step.prime 425107, Step.prime 425123, Step.prime 425149,
  Step.gap 425160 425189 212587 425174 [(38651, 425161, 5)],
  Step.prime 425189, Step.prime 425207, Step.prime 425233, Step.prime 425251,
  Step.prime 425279, Step.prime 425297, Step.prime 425317, Step.prime 425333,
  Step.gap 425334 425363 212677 425354 [(60763, 425341, 3)],
  Step.prime 425363, Step.prime 425387, Step.prime 425393, Step.prime 425419,
  Step.prime 425443, Step.prime 425471, Step.prime 425489, Step.prime 425501,
  Step.prime 425521, Step.prime 425549, Step.prime 425563, Step.prime 425591,
  Step.prime 425609,
  Step.gap 425612 425641 141871 425613 [(38693, 425623, 3), (38693, 425623, 7)],
  Step.prime 425641, Step.prime 425653, Step.prime 425681, Step.prime 425701,
  Step.prime 425713,
  Step.gap 425741 425779 70957 425742 [(1571, 425741, 45), (1571, 425741, 90), (1571, 425741, 135), (1571, 425741, 180), (1571, 425741, 225)],
  Step.gap 425750 425779 212881 425762 [(141917, 425751, 1)],
  Step.prime 425779, Step.prime 425801, Step.prime 425819, Step.prime 425839,
  Step.prime 425861, Step.prime 425879, Step.prime 425903, Step.prime 425911,
  Step.prime 425939, Step.prime 425959, Step.prime 425987, Step.prime 426011,
  Step.gap 426032 426061 213019 426038 [(1319, 426037, 161)],
  Step.prime 426061, Step.prime 426089, Step.prime 426103, Step.prime 426131,
  Step.gap 426132 426161 213079 426158 [(142049, 426147, 1)],
  Step.prime 426161, Step.prime 426163,
  Step.gap 426164 426193 213091 426182 [(142061, 426183, 1)],
  Step.prime 426193, Step.prime 426211, Step.prime 426233, Step.prime 426253,
  Step.gap 426258 426287 213139 426278 [(47363, 426267, 4)],
  Step.prime 426287, Step.prime 426311, Step.prime 426331, Step.prime 426353,
  Step.gap 426354 426383 213181 426362 [(142123, 426369, 1)],
  Step.prime 426383, Step.prime 426407, Step.prime 426427,
  Step.gap 426440 426469 213223 426446 [(142151, 426453, 1)],
  Step.prime 426469, Step.prime 426487,
  Step.gap 426498 426527 213253 426506 [(142169, 426507, 1)],
  Step.prime 426527, Step.prime 426553, Step.prime 426563, Step.prime 426583,
  Step.prime 426611, Step.prime 426637
]
private lemma cert_chunk0 : checkChunk 425000 chunk0 426637 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 426661,
  Step.gap 426662 426691 213337 426674 [(142223, 426669, 1)],
  Step.prime 426691, Step.prime 426709, Step.prime 426737, Step.prime 426763,
  Step.prime 426787, Step.prime 426799,
  Step.gap 426812 426841 213407 426814 [(142271, 426813, 1)],
  Step.prime 426841, Step.prime 426863, Step.prime 426889, Step.prime 426917,
  Step.prime 426941,
  Step.gap 426942 426971 213481 426962 [(142319, 426957, 1)],
  Step.prime 426971, Step.prime 426997, Step.prime 427013, Step.prime 427039,
  Step.prime 427067, Step.prime 427081, Step.prime 427103, Step.prime 427117,
  Step.gap 427122 427151 142381 427143 [(106783, 427132, 1), (106783, 427132, 2)],
  Step.prime 427151, Step.prime 427169, Step.prime 427181,
  Step.gap 427184 427213 213599 427198 [(142403, 427209, 1)],
  Step.prime 427213, Step.prime 427241, Step.prime 427249,
  Step.gap 427250 427279 213637 427274 [(142421, 427263, 1)],
  Step.prime 427279, Step.prime 427307, Step.prime 427333, Step.prime 427351,
  Step.prime 427379, Step.prime 427403, Step.prime 427429, Step.prime 427457,
  Step.prime 427477,
  Step.gap 427484 427513 213751 427502 [(142501, 427503, 1)],
  Step.prime 427513, Step.prime 427541,
  Step.gap 427550 427579 85513 427565 [(71261, 427566, 1), (71261, 427566, 2), (71261, 427566, 3), (71261, 427566, 4)],
  Step.prime 427579, Step.prime 427597, Step.prime 427621,
  Step.gap 427647 427681 12959 427647 [(2851, 427650, 4), (2851, 427650, 9), (2851, 427650, 13), (2851, 427650, 18), (2851, 427650, 22), (2851, 427650, 27), (2851, 427650, 31), (2851, 427650, 36), (2851, 427650, 40), (2851, 427650, 45), (2239, 427649, 63), (2851, 427650, 54), (2851, 427650, 59), (2851, 427650, 63), (2851, 427650, 68), (2851, 427650, 72), (2851, 427650, 77), (2851, 427650, 81), (2851, 427650, 86), (2851, 427650, 90), (2851, 427650, 95), (2239, 427649, 127), (2851, 427650, 104), (2851, 427650, 109), (2851, 427650, 113), (2851, 427650, 118), (2851, 427650, 122), (2851, 427650, 127), (2851, 427650, 131), (2851, 427650, 136), (2851, 427650, 140), (2851, 427650, 145)],
  Step.gap 427652 427681 213833 427666 [(142553, 427659, 1)],
  Step.prime 427681,
  Step.gap 427682 427711 213847 427694 [(142567, 427701, 1)],
  Step.prime 427711, Step.prime 427733, Step.prime 427751,
  Step.gap 427752 427781 213887 427774 [(142591, 427773, 1)],
  Step.prime 427781, Step.prime 427789, Step.prime 427813,
  Step.gap 427820 427849 213919 427838 [(142609, 427827, 1)],
  Step.prime 427849, Step.prime 427877, Step.prime 427883,
  Step.gap 427884 427913 213953 427906 [(85577, 427885, 2)],
  Step.prime 427913, Step.prime 427939, Step.prime 427967, Step.prime 427993,
  Step.prime 428003, Step.prime 428027, Step.prime 428047,
  Step.gap 428054 428083 214033 428066 [(61153, 428071, 3)],
  Step.prime 428083, Step.prime 428093,
  Step.gap 428108 428137 71353 428118 [(47569, 428121, 1), (25183, 428111, 5), (47569, 428121, 4), (25183, 428111, 11), (47569, 428121, 7)],
  Step.prime 428137, Step.prime 428161, Step.prime 428177,
  Step.gap 428192 428221 142733 428199 [(85639, 428195, 1), (85639, 428195, 3)],
  Step.prime 428221, Step.prime 428249, Step.prime 428273, Step.prime 428299
]
private lemma cert_chunk1 : checkChunk 426637 chunk1 428299 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 428303,
  Step.gap 428310 428339 214163 428326 [(142771, 428313, 1)],
  Step.prime 428339, Step.prime 428353, Step.prime 428369,
  Step.gap 428372 428401 214189 428378 [(142799, 428397, 1)],
  Step.prime 428401, Step.prime 428429,
  Step.gap 428442 428471 85691 428455 [(4657, 428444, 18), (4657, 428444, 36), (4657, 428444, 55), (4657, 428444, 73)],
  Step.prime 428471, Step.prime 428489, Step.prime 428509, Step.prime 428531,
  Step.prime 428557, Step.prime 428579,
  Step.gap 428600 428629 142867 428601 [(11279, 428602, 12), (11279, 428602, 25)],
  Step.prime 428629, Step.prime 428657, Step.prime 428683, Step.prime 428693,
  Step.gap 428702 428731 214351 428702 [(142907, 428721, 1)],
  Step.prime 428731, Step.prime 428759, Step.prime 428777, Step.prime 428801,
  Step.prime 428809, Step.prime 428833, Step.prime 428851, Step.prime 428873,
  Step.prime 428899,
  Step.gap 428922 428951 214463 428926 [(38993, 428923, 5)],
  Step.prime 428951, Step.prime 428977,
  Step.gap 428978 429007 214499 428998 [(142993, 428979, 1)],
  Step.prime 429007, Step.prime 429017, Step.prime 429043,
  Step.gap 429054 429083 214531 429062 [(13841, 429071, 15)],
  Step.prime 429083, Step.prime 429109, Step.prime 429137, Step.prime 429161,
  Step.prime 429181, Step.prime 429197, Step.prime 429223, Step.prime 429241,
  Step.prime 429259, Step.prime 429283,
  Step.gap 429300 429329 214651 429302 [(47701, 429309, 4)],
  Step.prime 429329, Step.prime 429349, Step.prime 429367, Step.prime 429389,
  Step.prime 429413, Step.prime 429431, Step.prime 429449, Step.prime 429469,
  Step.prime 429497, Step.prime 429521, Step.prime 429547, Step.prime 429563,
  Step.prime 429589, Step.prime 429599,
  Step.gap 429602 429631 214811 429622 [(18679, 429617, 11)],
  Step.prime 429631, Step.prime 429659, Step.prime 429683, Step.prime 429701,
  Step.prime 429727, Step.prime 429733,
  Step.gap 429744 429773 143249 429747 [(53719, 429752, 2), (53719, 429752, 5)],
  Step.prime 429773, Step.prime 429797, Step.prime 429823, Step.prime 429851,
  Step.prime 429853, Step.prime 429881, Step.prime 429907, Step.prime 429931,
  Step.prime 429953, Step.prime 429973, Step.prime 429991, Step.prime 430019
]
private lemma cert_chunk2 : checkChunk 428299 chunk2 430019 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 430028 430057 107509 430036 [(43003, 430030, 2), (28669, 430035, 7), (43003, 430030, 7)],
  Step.prime 430057, Step.prime 430081, Step.prime 430093, Step.prime 430121,
  Step.prime 430147,
  Step.gap 430164 430193 215087 430174 [(47797, 430173, 4)],
  Step.prime 430193,
  Step.gap 430221 430259 16547 430222 [(13037, 430221, 1), (13037, 430221, 2), (13037, 430221, 3), (13037, 430221, 5), (13037, 430221, 6), (13037, 430221, 7), (13037, 430221, 8), (13037, 430221, 10), (13037, 430221, 11), (13037, 430221, 12), (13037, 430221, 13), (13037, 430221, 15), (13037, 430221, 16), (13037, 430221, 17), (13037, 430221, 19), (13037, 430221, 20), (13037, 430221, 21), (13037, 430221, 22), (13037, 430221, 24), (13037, 430221, 25), (13037, 430221, 26), (13037, 430221, 27), (13037, 430221, 29), (13037, 430221, 30), (13037, 430221, 31)],
  Step.gap 430230 430259 215123 430246 [(143413, 430239, 1)],
  Step.prime 430259, Step.prime 430279, Step.prime 430303, Step.prime 430319,
  Step.prime 430343, Step.prime 430357,
  Step.gap 430364 430393 215191 430382 [(143461, 430383, 1)],
  Step.prime 430393, Step.prime 430411, Step.prime 430433, Step.prime 430453,
  Step.gap 430458 430487 215239 430478 [(143489, 430467, 1)],
  Step.prime 430487, Step.prime 430513, Step.prime 430517, Step.prime 430543,
  Step.prime 430571, Step.prime 430589, Step.prime 430603,
  Step.gap 430620 430649 43063 430630 [(13457, 430624, 3), (13457, 430624, 6), (13457, 430624, 9), (13457, 430624, 12), (1301, 430631, 165), (13457, 430624, 19), (13457, 430624, 22), (13457, 430624, 25), (13457, 430624, 28)],
  Step.prime 430649, Step.prime 430663, Step.prime 430691, Step.prime 430709,
  Step.prime 430723, Step.prime 430751, Step.prime 430769, Step.prime 430789,
  Step.prime 430811, Step.prime 430823, Step.prime 430847, Step.prime 430873,
  Step.prime 430897, Step.prime 430921, Step.prime 430949, Step.prime 430957,
  Step.prime 430981, Step.prime 430999, Step.prime 431021, Step.prime 431047,
  Step.prime 431063, Step.prime 431083, Step.prime 431107,
  Step.gap 431112 431141 215563 431126 [(143711, 431133, 1)],
  Step.prime 431141, Step.prime 431153, Step.prime 431173, Step.prime 431191,
  Step.prime 431219, Step.prime 431237, Step.prime 431257, Step.prime 431269,
  Step.prime 431297, Step.prime 431311, Step.prime 431339, Step.prime 431363,
  Step.prime 431381, Step.prime 431399, Step.prime 431423, Step.prime 431449,
  Step.gap 431450 431479 215737 431474 [(143821, 431463, 1)],
  Step.prime 431479,
  Step.gap 431484 431513 215753 431506 [(143833, 431499, 1)],
  Step.prime 431513, Step.prime 431533,
  Step.gap 431538 431567 215771 431542 [(86311, 431555, 2)],
  Step.prime 431567, Step.prime 431581, Step.prime 431603, Step.prime 431621,
  Step.gap 431628 431657 143881 431643 [(39239, 431629, 3), (39239, 431629, 7)],
  Step.prime 431657, Step.prime 431671
]
private lemma cert_chunk3 : checkChunk 430019 chunk3 431671 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 431693, Step.prime 431707, Step.prime 431731, Step.prime 431759,
  Step.prime 431777, Step.prime 431803, Step.prime 431831, Step.prime 431857,
  Step.prime 431881, Step.prime 431903, Step.prime 431929, Step.prime 431947,
  Step.gap 431954 431983 215983 431966 [(5333, 431973, 40)],
  Step.prime 431983, Step.prime 432007, Step.prime 432031, Step.prime 432059,
  Step.prime 432073, Step.prime 432097, Step.prime 432121, Step.prime 432149,
  Step.prime 432167,
  Step.gap 432170 432199 216091 432182 [(144061, 432183, 1)],
  Step.prime 432199, Step.prime 432227, Step.prime 432251, Step.prime 432277,
  Step.prime 432301, Step.prime 432323, Step.prime 432349, Step.prime 432373,
  Step.prime 432401, Step.prime 432413, Step.prime 432437, Step.prime 432457,
  Step.prime 432479, Step.prime 432503, Step.prime 432527, Step.prime 432539,
  Step.prime 432559, Step.prime 432587, Step.prime 432613, Step.prime 432637,
  Step.prime 432661,
  Step.gap 432684 432713 27043 432688 [(14423, 432690, 1), (14423, 432690, 3), (14423, 432690, 5), (14423, 432690, 7), (14423, 432690, 9), (14423, 432690, 11), (14423, 432690, 13), (7867, 432685, 27), (14423, 432690, 16), (14423, 432690, 18), (14423, 432690, 20), (14423, 432690, 22), (14423, 432690, 24), (14423, 432690, 26), (14423, 432690, 28)],
  Step.prime 432713, Step.prime 432737, Step.prime 432749,
  Step.gap 432752 432781 216379 432758 [(144259, 432777, 1)],
  Step.prime 432781, Step.prime 432799,
  Step.gap 432804 432833 144271 432813 [(108203, 432812, 1), (108203, 432812, 2)],
  Step.prime 432833, Step.prime 432857, Step.prime 432869, Step.prime 432893,
  Step.prime 432907, Step.prime 432931, Step.prime 432959, Step.prime 432983,
  Step.prime 433003,
  Step.gap 433004 433033 216509 433018 [(144341, 433023, 1)],
  Step.prime 433033, Step.prime 433061, Step.prime 433087, Step.prime 433099,
  Step.prime 433123, Step.prime 433151,
  Step.gap 433158 433187 108293 433172 [(48131, 433179, 2), (48131, 433179, 4), (48131, 433179, 6)],
  Step.prime 433187, Step.prime 433207, Step.prime 433229, Step.prime 433253,
  Step.prime 433271, Step.prime 433291, Step.prime 433319, Step.prime 433337,
  Step.prime 433361, Step.prime 433373, Step.prime 433399, Step.prime 433421,
  Step.prime 433439, Step.prime 433453
]
private lemma cert_chunk4 : checkChunk 431671 chunk4 433453 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 433471,
  Step.gap 433472 433501 216743 433486 [(144497, 433491, 1)],
  Step.prime 433501, Step.prime 433513,
  Step.gap 433520 433549 216761 433522 [(144511, 433533, 1)],
  Step.prime 433549, Step.prime 433577,
  Step.gap 433578 433607 216803 433606 [(86719, 433595, 2)],
  Step.prime 433607, Step.prime 433633, Step.prime 433661, Step.prime 433681,
  Step.prime 433703, Step.prime 433729, Step.prime 433747, Step.prime 433759,
  Step.prime 433787, Step.prime 433813, Step.prime 433817,
  Step.gap 433818 433847 216919 433838 [(144611, 433833, 1)],
  Step.prime 433847, Step.prime 433861, Step.prime 433889,
  Step.gap 433902 433931 86783 433915 [(61987, 433909, 1), (61987, 433909, 2), (61987, 433909, 4), (61987, 433909, 5)],
  Step.prime 433931, Step.prime 433943, Step.prime 433967, Step.prime 433981,
  Step.prime 434009, Step.prime 434029, Step.prime 434039,
  Step.gap 434052 434081 217033 434066 [(86813, 434065, 2)],
  Step.prime 434081, Step.prime 434107, Step.prime 434117, Step.prime 434141,
  Step.prime 434167, Step.prime 434191, Step.prime 434209, Step.prime 434237,
  Step.prime 434261, Step.prime 434267, Step.prime 434293, Step.prime 434311,
  Step.prime 434323, Step.prime 434347, Step.prime 434363, Step.prime 434389,
  Step.prime 434411, Step.prime 434437, Step.prime 434461, Step.prime 434479,
  Step.prime 434501, Step.prime 434521,
  Step.gap 434532 434561 217271 434542 [(144847, 434541, 1)],
  Step.prime 434561, Step.prime 434573, Step.prime 434597, Step.prime 434611,
  Step.gap 434618 434647 217319 434638 [(86927, 434635, 2)],
  Step.prime 434647, Step.prime 434659, Step.prime 434683, Step.prime 434699,
  Step.prime 434719, Step.prime 434743, Step.prime 434761, Step.prime 434783,
  Step.prime 434807, Step.prime 434831, Step.prime 434857, Step.prime 434881,
  Step.prime 434909, Step.prime 434933, Step.prime 434957, Step.prime 434981,
  Step.prime 434989,
  Step.gap 435008 435037 72503 435018 [(54377, 435016, 1), (54377, 435016, 2), (25589, 435013, 8), (54377, 435016, 5), (54377, 435016, 6)],
  Step.prime 435037, Step.prime 435059,
  Step.gap 435074 435103 108769 435076 [(9257, 435079, 11), (9257, 435079, 23), (9257, 435079, 35)],
  Step.prime 435103
]
private lemma cert_chunk5 : checkChunk 433453 chunk5 435103 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 435131, Step.prime 435151, Step.prime 435179, Step.prime 435191,
  Step.gap 435192 435221 145069 435207 [(108803, 435212, 1), (108803, 435212, 2)],
  Step.prime 435221, Step.prime 435247, Step.prime 435263, Step.prime 435287,
  Step.prime 435307, Step.prime 435317, Step.prime 435343, Step.prime 435371,
  Step.prime 435397, Step.prime 435419, Step.prime 435439, Step.prime 435451,
  Step.gap 435452 435481 217739 435478 [(17419, 435475, 12)],
  Step.prime 435481, Step.prime 435503, Step.prime 435529, Step.prime 435553,
  Step.prime 435577, Step.prime 435593, Step.prime 435619, Step.prime 435647,
  Step.prime 435661, Step.prime 435679,
  Step.gap 435680 435709 217849 435698 [(48409, 435681, 4)],
  Step.prime 435709, Step.prime 435733, Step.prime 435751, Step.prime 435779,
  Step.gap 435788 435817 217901 435802 [(145267, 435801, 1)],
  Step.prime 435817, Step.prime 435839, Step.prime 435859, Step.prime 435881,
  Step.prime 435907, Step.prime 435923, Step.prime 435949, Step.prime 435973,
  Step.prime 435997, Step.prime 436013, Step.prime 436027,
  Step.gap 436032 436061 218021 436042 [(145349, 436047, 1)],
  Step.prime 436061, Step.prime 436087, Step.prime 436097,
  Step.gap 436098 436127 87223 436115 [(62303, 436121, 1), (62303, 436121, 2), (62303, 436121, 4), (62303, 436121, 5)],
  Step.prime 436127, Step.prime 436151, Step.prime 436171, Step.prime 436181,
  Step.gap 436188 436217 145399 436197 [(109049, 436196, 1), (109049, 436196, 2)],
  Step.prime 436217, Step.prime 436231, Step.prime 436253, Step.prime 436279,
  Step.prime 436307, Step.prime 436313,
  Step.gap 436314 436343 218171 436342 [(145441, 436323, 1)],
  Step.prime 436343, Step.prime 436357,
  Step.gap 436370 436399 218191 436382 [(145459, 436377, 1)],
  Step.prime 436399, Step.prime 436427, Step.prime 436439, Step.prime 436463,
  Step.prime 436483, Step.prime 436507, Step.prime 436531, Step.prime 436549,
  Step.prime 436571, Step.prime 436591, Step.prime 436607, Step.prime 436627,
  Step.prime 436651, Step.prime 436673, Step.prime 436693, Step.prime 436717,
  Step.prime 436741, Step.prime 436757
]
private lemma cert_chunk6 : checkChunk 435103 chunk6 436757 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 436772 436801 218389 436778 [(25693, 436781, 8)],
  Step.prime 436801, Step.prime 436819, Step.prime 436841, Step.prime 436853,
  Step.prime 436871, Step.prime 436889, Step.prime 436913,
  Step.gap 436928 436957 145643 436929 [(54617, 436936, 2), (54617, 436936, 5)],
  Step.prime 436957, Step.prime 436979, Step.prime 436999, Step.prime 437011,
  Step.prime 437033,
  Step.gap 437042 437071 218531 437062 [(145687, 437061, 1)],
  Step.prime 437071, Step.prime 437093, Step.prime 437113, Step.prime 437141,
  Step.prime 437159,
  Step.gap 437162 437191 218591 437182 [(145723, 437169, 1)],
  Step.prime 437191, Step.prime 437219, Step.prime 437243, Step.prime 437263,
  Step.prime 437287, Step.prime 437293, Step.prime 437321,
  Step.gap 437322 437351 145777 437331 [(109331, 437324, 1), (109331, 437324, 2)],
  Step.prime 437351, Step.prime 437363, Step.prime 437389, Step.prime 437413,
  Step.gap 437438 437467 218719 437438 [(3391, 437439, 64)],
  Step.prime 437467, Step.prime 437473, Step.prime 437501, Step.prime 437527,
  Step.prime 437543, Step.prime 437557,
  Step.gap 437558 437587 218783 437566 [(145861, 437583, 1)],
  Step.prime 437587,
  Step.gap 437600 437629 87523 437615 [(48623, 437607, 1), (48623, 437607, 3), (48623, 437607, 5), (48623, 437607, 7)],
  Step.prime 437629, Step.prime 437653, Step.prime 437681, Step.prime 437693,
  Step.prime 437719, Step.prime 437743, Step.prime 437771,
  Step.gap 437780 437809 145933 437799 [(87559, 437795, 1), (87559, 437795, 3)],
  Step.prime 437809, Step.prime 437837, Step.prime 437861, Step.prime 437881,
  Step.prime 437909, Step.prime 437923, Step.prime 437947, Step.prime 437959,
  Step.prime 437977, Step.prime 438001, Step.prime 438029, Step.prime 438049,
  Step.gap 438062 438091 219031 438062 [(146023, 438069, 1)],
  Step.prime 438091,
  Step.gap 438102 438131 219059 438118 [(87623, 438115, 2)],
  Step.prime 438131, Step.prime 438143, Step.prime 438169,
  Step.gap 438174 438203 219097 438194 [(146063, 438189, 1)],
  Step.prime 438203, Step.prime 438223, Step.prime 438241, Step.prime 438259,
  Step.prime 438287, Step.prime 438313, Step.prime 438341,
  Step.gap 438348 438377 146117 438351 [(109589, 438356, 1), (109589, 438356, 2)],
  Step.prime 438377, Step.prime 438401, Step.prime 438419, Step.prime 438443,
  Step.prime 438467
]
private lemma cert_chunk7 : checkChunk 436757 chunk7 438467 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 438479, Step.prime 438499, Step.prime 438527, Step.prime 438551,
  Step.prime 438569, Step.prime 438589, Step.prime 438611, Step.prime 438637,
  Step.prime 438661, Step.prime 438671,
  Step.gap 438672 438701 109673 438692 [(87739, 438695, 1), (87739, 438695, 2), (87739, 438695, 3)],
  Step.prime 438701, Step.prime 438721, Step.prime 438733, Step.prime 438761,
  Step.prime 438769, Step.prime 438793,
  Step.gap 438798 438827 219409 438818 [(146273, 438819, 1)],
  Step.prime 438827, Step.prime 438853, Step.prime 438877, Step.prime 438899,
  Step.prime 438913, Step.prime 438941, Step.prime 438967, Step.prime 438989,
  Step.prime 439009,
  Step.gap 439034 439063 219517 439034 [(29269, 439035, 7)],
  Step.prime 439063, Step.prime 439081,
  Step.gap 439094 439123 219547 439094 [(146369, 439107, 1)],
  Step.prime 439123, Step.prime 439141, Step.prime 439163, Step.prime 439183,
  Step.prime 439199, Step.prime 439217,
  Step.gap 439224 439253 219619 439238 [(17569, 439225, 12)],
  Step.prime 439253, Step.prime 439279, Step.prime 439303,
  Step.gap 439310 439339 146437 439311 [(109831, 439324, 1), (109831, 439324, 2)],
  Step.prime 439339, Step.prime 439367, Step.prime 439381, Step.prime 439409,
  Step.prime 439429, Step.prime 439441, Step.prime 439463, Step.prime 439471,
  Step.prime 439493, Step.prime 439519, Step.prime 439541, Step.prime 439567,
  Step.prime 439583, Step.prime 439601, Step.prime 439613, Step.prime 439639,
  Step.prime 439667, Step.prime 439693, Step.prime 439709, Step.prime 439729,
  Step.prime 439753, Step.prime 439781, Step.prime 439799, Step.prime 439823,
  Step.prime 439849, Step.prime 439867, Step.prime 439891, Step.prime 439919,
  Step.gap 439920 439949 219971 439942 [(146647, 439941, 1)],
  Step.prime 439949, Step.prime 439973, Step.prime 439991, Step.prime 440009,
  Step.prime 440023, Step.prime 440047,
  Step.gap 440058 440087 110017 440068 [(33851, 440063, 3), (33851, 440063, 6), (33851, 440063, 9)],
  Step.prime 440087, Step.prime 440101,
  Step.gap 440102 440131 220063 440126 [(146701, 440103, 1)],
  Step.prime 440131, Step.prime 440159
]
private lemma cert_chunk8 : checkChunk 438467 chunk8 440159 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 440183, Step.prime 440207, Step.prime 440227, Step.prime 440239,
  Step.prime 440261, Step.prime 440281, Step.prime 440303, Step.prime 440329,
  Step.prime 440347, Step.prime 440371, Step.prime 440399,
  Step.gap 440402 440431 146807 440421 [(55051, 440408, 2), (55051, 440408, 5)],
  Step.prime 440431, Step.prime 440443, Step.prime 440471, Step.prime 440497,
  Step.prime 440509, Step.prime 440537, Step.prime 440551, Step.prime 440579,
  Step.prime 440581,
  Step.gap 440609 440641 33893 440609 [(773, 440610, 43), (773, 440610, 87), (773, 440610, 131), (773, 440610, 175), (773, 440610, 219), (773, 440610, 263), (773, 440610, 306), (773, 440610, 350), (773, 440610, 394), (773, 440610, 438), (773, 440610, 482), (773, 440610, 526)],
  Step.gap 440612 440641 220307 440614 [(25919, 440623, 8)],
  Step.prime 440641, Step.prime 440669, Step.prime 440683, Step.prime 440711,
  Step.prime 440731, Step.prime 440753, Step.prime 440773,
  Step.gap 440778 440807 220399 440798 [(146933, 440799, 1)],
  Step.prime 440807, Step.prime 440831, Step.prime 440849, Step.prime 440863,
  Step.gap 440864 440893 110221 440884 [(88177, 440885, 1), (88177, 440885, 2), (88177, 440885, 3)],
  Step.prime 440893, Step.prime 440911, Step.prime 440939, Step.prime 440959,
  Step.prime 440987, Step.prime 441011, Step.prime 441029, Step.prime 441053,
  Step.prime 441079, Step.prime 441107, Step.prime 441127,
  Step.gap 441128 441157 220573 441146 [(147047, 441141, 1)],
  Step.prime 441157, Step.prime 441179, Step.prime 441193,
  Step.gap 441200 441229 147073 441219 [(88241, 441205, 1), (88241, 441205, 3)],
  Step.prime 441229, Step.prime 441257, Step.prime 441281, Step.prime 441307,
  Step.prime 441319,
  Step.gap 441320 441349 220673 441346 [(147107, 441321, 1)],
  Step.prime 441349, Step.prime 441361,
  Step.gap 441374 441403 220687 441374 [(49043, 441387, 4)],
  Step.prime 441403, Step.prime 441421, Step.prime 441449, Step.prime 441461,
  Step.prime 441479, Step.prime 441499, Step.prime 441527, Step.prime 441547,
  Step.prime 441569, Step.prime 441587, Step.prime 441613, Step.prime 441631,
  Step.prime 441647, Step.prime 441667,
  Step.gap 441668 441697 220841 441682 [(147229, 441687, 1)],
  Step.prime 441697, Step.prime 441713, Step.prime 441737, Step.prime 441751,
  Step.gap 441758 441787 220889 441778 [(147253, 441759, 1)],
  Step.prime 441787, Step.prime 441811
]
private lemma cert_chunk9 : checkChunk 440159 chunk9 441811 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 441839, Step.prime 441841,
  Step.gap 441848 441877 220933 441866 [(147289, 441867, 1)],
  Step.prime 441877, Step.prime 441887, Step.prime 441913, Step.prime 441937,
  Step.prime 441953, Step.prime 441971,
  Step.gap 441974 442003 147331 441993 [(88397, 441985, 1), (88397, 441985, 3)],
  Step.prime 442003, Step.prime 442031, Step.prime 442033, Step.prime 442061,
  Step.prime 442069, Step.prime 442097, Step.prime 442121, Step.prime 442147,
  Step.prime 442171, Step.prime 442193, Step.prime 442217, Step.prime 442243,
  Step.prime 442271, Step.prime 442291, Step.prime 442319, Step.prime 442333,
  Step.gap 442334 442363 221173 442346 [(147451, 442353, 1)],
  Step.prime 442363, Step.prime 442367,
  Step.gap 442368 442397 221197 442394 [(147457, 442371, 1)],
  Step.prime 442397, Step.prime 442399,
  Step.gap 442410 442439 221209 442418 [(49157, 442413, 4)],
  Step.prime 442439, Step.prime 442457, Step.prime 442469, Step.prime 442489,
  Step.prime 442517, Step.prime 442537,
  Step.gap 442542 442571 221281 442562 [(147517, 442551, 1)],
  Step.prime 442571, Step.prime 442579, Step.prime 442601, Step.prime 442619,
  Step.prime 442633,
  Step.gap 442660 442691 22133 442660 [(353, 442662, 62), (739, 442661, 59), (739, 442661, 89), (739, 442661, 119), (739, 442661, 149), (739, 442661, 179), (739, 442661, 209), (739, 442661, 239), (739, 442661, 269), (739, 442661, 299), (739, 442661, 329), (739, 442661, 359), (739, 442661, 389), (739, 442661, 419), (739, 442661, 449), (739, 442661, 479), (739, 442661, 509), (739, 442661, 539), (353, 442662, 1191)],
  Step.gap 442662 442691 147557 442671 [(63241, 442687, 2), (63241, 442687, 4)],
  Step.prime 442691, Step.prime 442703, Step.prime 442721, Step.prime 442747,
  Step.prime 442769, Step.prime 442789, Step.prime 442817, Step.prime 442843,
  Step.prime 442861, Step.prime 442879, Step.prime 442903, Step.prime 442919,
  Step.gap 442932 442961 221471 442942 [(147647, 442941, 1)],
  Step.prime 442961, Step.prime 442987, Step.prime 443011, Step.prime 443039,
  Step.prime 443063, Step.prime 443089, Step.prime 443117, Step.prime 443129,
  Step.prime 443153, Step.prime 443171, Step.prime 443189, Step.prime 443203,
  Step.prime 443231, Step.prime 443249, Step.prime 443273, Step.prime 443293,
  Step.gap 443312 443341 221659 443318 [(147773, 443319, 1)],
  Step.prime 443341, Step.prime 443369, Step.prime 443389, Step.prime 443413,
  Step.prime 443437
]
private lemma cert_chunk10 : checkChunk 441811 chunk10 443437 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 443453, Step.prime 443467, Step.prime 443489, Step.prime 443501,
  Step.gap 443504 443533 110881 443524 [(63361, 443527, 1), (63361, 443527, 3), (63361, 443527, 5)],
  Step.prime 443533, Step.prime 443561, Step.prime 443587, Step.prime 443609,
  Step.prime 443629,
  Step.gap 443630 443659 221827 443654 [(147881, 443643, 1)],
  Step.prime 443659, Step.prime 443687, Step.prime 443711, Step.prime 443731,
  Step.prime 443759, Step.prime 443777, Step.prime 443791,
  Step.gap 443808 443837 221909 443818 [(147937, 443811, 1)],
  Step.prime 443837, Step.prime 443851, Step.prime 443879, Step.prime 443899,
  Step.prime 443917, Step.prime 443941, Step.prime 443953,
  Step.gap 443954 443983 221989 443978 [(88793, 443965, 2)],
  Step.prime 443983, Step.prime 444007, Step.prime 444029, Step.prime 444047,
  Step.gap 444050 444079 222029 444058 [(148021, 444063, 1)],
  Step.prime 444079, Step.prime 444089, Step.prime 444113, Step.prime 444131,
  Step.prime 444151, Step.prime 444179, Step.prime 444187, Step.prime 444209,
  Step.gap 444224 444253 222113 444226 [(148079, 444237, 1)],
  Step.prime 444253, Step.prime 444281, Step.prime 444307,
  Step.gap 444312 444341 222163 444326 [(88867, 444335, 2)],
  Step.prime 444341, Step.prime 444349,
  Step.gap 444372 444401 55547 444376 [(31741, 444374, 1), (31741, 444374, 3), (31741, 444374, 5), (4993, 444377, 44), (31741, 444374, 8), (31741, 444374, 10), (31741, 444374, 12)],
  Step.prime 444401, Step.prime 444421, Step.prime 444449, Step.prime 444473,
  Step.prime 444487,
  Step.gap 444488 444517 222247 444494 [(148171, 444513, 1)],
  Step.prime 444517, Step.prime 444539, Step.prime 444557, Step.prime 444569,
  Step.prime 444589, Step.prime 444607, Step.prime 444623, Step.prime 444649,
  Step.prime 444677, Step.prime 444701, Step.prime 444713, Step.prime 444739,
  Step.prime 444767, Step.prime 444793, Step.prime 444817, Step.prime 444841,
  Step.prime 444869, Step.prime 444893, Step.prime 444901, Step.prime 444929,
  Step.prime 444953, Step.prime 444979, Step.prime 445001, Step.prime 445021,
  Step.prime 445033,
  Step.gap 445040 445069 222527 445054 [(89009, 445045, 2)],
  Step.prime 445069, Step.prime 445097, Step.prime 445103
]
private lemma cert_chunk11 : checkChunk 443437 chunk11 445103 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.gap 445112 445141 222557 445114 [(63589, 445123, 3)],
  Step.prime 445141, Step.prime 445169, Step.prime 445187, Step.prime 445199,
  Step.gap 445200 445229 222613 445226 [(148403, 445209, 1)],
  Step.prime 445229,
  Step.gap 445232 445261 222619 445238 [(148411, 445233, 1)],
  Step.prime 445261, Step.prime 445283, Step.prime 445307, Step.prime 445321,
  Step.prime 445339, Step.prime 445363,
  Step.gap 445390 445427 7549 445391 [(4049, 445390, 1), (4049, 445390, 3), (4049, 445390, 5), (4049, 445390, 7), (4049, 445390, 9), (4049, 445390, 11), (4049, 445390, 13), (4049, 445390, 14), (4049, 445390, 16), (4049, 445390, 18), (4049, 445390, 20), (4049, 445390, 22), (4049, 445390, 24), (4049, 445390, 26), (4049, 445390, 27), (4049, 445390, 29), (4049, 445390, 31), (4049, 445390, 33), (4049, 445390, 35), (4049, 445390, 37), (4049, 445390, 39), (4049, 445390, 41), (4049, 445390, 42), (4049, 445390, 44), (4049, 445390, 46), (4049, 445390, 48), (4049, 445390, 50), (4049, 445390, 52), (4049, 445390, 54), (4049, 445390, 55), (4049, 445390, 57), (4049, 445390, 59), (4049, 445390, 61), (4049, 445390, 63), (4049, 445390, 65), (4049, 445390, 67), (4049, 445390, 68), (4049, 445390, 70), (4049, 445390, 72), (4049, 445390, 74), (4049, 445390, 76), (4049, 445390, 78), (4049, 445390, 80), (4049, 445390, 82), (4049, 445390, 83), (4049, 445390, 85), (4049, 445390, 87), (4049, 445390, 89), (4049, 445390, 91), (4049, 445390, 93), (4049, 445390, 95), (4049, 445390, 96), (4049, 445390, 98), (4049, 445390, 100), (4049, 445390, 102), (4049, 445390, 104), (4049, 445390, 106), (4049, 445390, 108)],
  Step.gap 445398 445427 222707 445414 [(148471, 445413, 1)],
  Step.prime 445427, Step.prime 445453, Step.prime 445477, Step.prime 445499,
  Step.prime 445507,
  Step.gap 445508 445537 89107 445535 [(63647, 445529, 1), (63647, 445529, 2), (63647, 445529, 4), (63647, 445529, 5)],
  Step.prime 445537, Step.prime 445541, Step.prime 445567, Step.prime 445589,
  Step.prime 445597, Step.prime 445619, Step.prime 445633, Step.prime 445657,
  Step.gap 445662 445691 222841 445682 [(89137, 445685, 2)],
  Step.prime 445691, Step.prime 445703,
  Step.gap 445712 445741 222863 445726 [(148573, 445719, 1)],
  Step.prime 445741, Step.prime 445769, Step.prime 445789, Step.prime 445807,
  Step.prime 445829, Step.prime 445853, Step.prime 445877, Step.prime 445891,
  Step.gap 445902 445931 222953 445906 [(148639, 445917, 1)],
  Step.prime 445931, Step.prime 445943, Step.prime 445969,
  Step.gap 445974 446003 222991 445982 [(148663, 445989, 1)],
  Step.prime 446003, Step.prime 446009,
  Step.gap 446012 446041 223019 446038 [(89203, 446015, 2)],
  Step.prime 446041, Step.prime 446053, Step.prime 446081, Step.prime 446087,
  Step.prime 446111, Step.prime 446129, Step.prime 446141,
  Step.gap 446150 446179 148723 446169 [(111539, 446156, 1), (111539, 446156, 2)],
  Step.prime 446179, Step.prime 446197, Step.prime 446221, Step.prime 446231,
  Step.gap 446232 446261 223129 446258 [(148747, 446241, 1)],
  Step.prime 446261, Step.prime 446279, Step.prime 446293, Step.prime 446309,
  Step.prime 446333, Step.prime 446353, Step.prime 446363, Step.prime 446389,
  Step.prime 446417, Step.prime 446441, Step.prime 446461, Step.prime 446477,
  Step.prime 446503,
  Step.gap 446504 446533 223259 446518 [(89303, 446515, 2)],
  Step.prime 446533, Step.prime 446561, Step.prime 446569, Step.prime 446597,
  Step.prime 446609,
  Step.gap 446618 446647 223319 446638 [(148873, 446619, 1)]
]
private lemma cert_chunk12 : checkChunk 445103 chunk12 446618 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 446647, Step.prime 446657,
  Step.gap 446683 446713 19421 446683 [(1291, 446686, 15), (1291, 446686, 30), (1291, 446686, 45), (1291, 446686, 60), (1291, 446686, 75), (1291, 446686, 90), (1291, 446686, 105), (1291, 446686, 120), (1291, 446686, 135), (1291, 446686, 150), (1291, 446686, 165), (1291, 446686, 180), (1291, 446686, 195), (1291, 446686, 210), (1291, 446686, 225), (1291, 446686, 240), (1291, 446686, 255), (1291, 446686, 270), (1291, 446686, 285), (1291, 446686, 300), (1291, 446686, 315), (1291, 446686, 330)],
  Step.gap 446684 446713 74449 446694 [(55837, 446696, 1), (55837, 446696, 2), (49633, 446697, 4), (55837, 446696, 5), (55837, 446696, 6)],
  Step.prime 446713, Step.prime 446731, Step.prime 446759, Step.prime 446773,
  Step.gap 446790 446819 148933 446799 [(55849, 446792, 2), (55849, 446792, 5)],
  Step.prime 446819, Step.prime 446839, Step.prime 446863, Step.prime 446891,
  Step.prime 446911, Step.prime 446933, Step.prime 446951, Step.prime 446969,
  Step.prime 446983, Step.prime 447011, Step.prime 447019,
  Step.gap 447024 447053 149011 447033 [(63863, 447041, 2), (63863, 447041, 4)],
  Step.prime 447053, Step.prime 447079, Step.prime 447107, Step.prime 447133,
  Step.prime 447137,
  Step.gap 447144 447173 223577 447154 [(149053, 447159, 1)],
  Step.prime 447173, Step.prime 447197, Step.prime 447221, Step.prime 447247,
  Step.prime 447263,
  Step.gap 447282 447311 111821 447284 [(44729, 447290, 2), (29819, 447285, 7), (44729, 447290, 7)],
  Step.prime 447311, Step.prime 447331, Step.prime 447353,
  Step.gap 447372 447401 27961 447376 [(22369, 447380, 1), (22369, 447380, 2), (22369, 447380, 3), (17207, 447382, 6), (22369, 447380, 6), (22369, 447380, 7), (22369, 447380, 8), (4519, 447381, 49), (22369, 447380, 11), (22369, 447380, 12), (22369, 447380, 13), (17207, 447382, 19), (22369, 447380, 16), (22369, 447380, 17), (22369, 447380, 18)],
  Step.prime 447401, Step.prime 447427, Step.prime 447451, Step.prime 447467,
  Step.prime 447481, Step.prime 447509, Step.prime 447527, Step.prime 447541,
  Step.prime 447569, Step.prime 447571,
  Step.gap 447582 447611 149197 447591 [(89519, 447595, 1), (89519, 447595, 3)],
  Step.prime 447611, Step.prime 447637, Step.prime 447641,
  Step.gap 447648 447677 223831 447662 [(89533, 447665, 2)],
  Step.prime 447677, Step.prime 447703,
  Step.gap 447714 447743 149239 447717 [(44773, 447730, 3), (44773, 447730, 6)],
  Step.prime 447743, Step.prime 447757, Step.prime 447779, Step.prime 447793,
  Step.prime 447817, Step.prime 447841, Step.prime 447859, Step.prime 447883,
  Step.prime 447907,
  Step.gap 447914 447943 223963 447926 [(149309, 447927, 1)],
  Step.prime 447943, Step.prime 447961, Step.prime 447983, Step.prime 448003,
  Step.prime 448031, Step.prime 448057, Step.prime 448073, Step.prime 448093,
  Step.prime 448121, Step.prime 448141, Step.prime 448169, Step.prime 448193,
  Step.prime 448207,
  Step.gap 448212 448241 224113 448226 [(149411, 448233, 1)],
  Step.prime 448241, Step.prime 448249,
  Step.gap 448274 448303 112069 448276 [(74713, 448278, 1), (2347, 448277, 95), (74713, 448278, 4)],
  Step.prime 448303
]
private lemma cert_chunk13 : checkChunk 446618 chunk13 448303 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 448321,
  Step.gap 448322 448351 224171 448342 [(149441, 448323, 1)],
  Step.prime 448351, Step.prime 448379, Step.prime 448397, Step.prime 448421,
  Step.gap 448422 448451 224221 448442 [(89689, 448445, 2)],
  Step.prime 448451,
  Step.gap 448479 448519 49831 448479 [(2803, 448480, 17), (2803, 448480, 35), (2803, 448480, 53), (2803, 448480, 71), (2803, 448480, 88), (2803, 448480, 106), (2803, 448480, 124), (2803, 448480, 142)],
  Step.gap 448490 448519 224251 448502 [(149497, 448491, 1)],
  Step.prime 448519, Step.prime 448531,
  Step.gap 448532 448561 224267 448534 [(149519, 448557, 1)],
  Step.prime 448561,
  Step.gap 448568 448597 224291 448582 [(49843, 448587, 4)],
  Step.prime 448597, Step.prime 448607, Step.prime 448633,
  Step.gap 448638 448667 224327 448654 [(149551, 448653, 1)],
  Step.prime 448667, Step.prime 448687, Step.prime 448703, Step.prime 448727,
  Step.prime 448741, Step.prime 448769, Step.prime 448793, Step.prime 448807,
  Step.prime 448829, Step.prime 448853, Step.prime 448879, Step.prime 448907,
  Step.prime 448927, Step.prime 448939,
  Step.gap 448940 448969 224473 448946 [(40813, 448943, 5)],
  Step.prime 448969, Step.prime 448997, Step.prime 449011,
  Step.gap 449022 449051 224513 449026 [(23633, 449027, 9)],
  Step.prime 449051, Step.prime 449077, Step.prime 449093, Step.prime 449117,
  Step.prime 449131, Step.prime 449153, Step.prime 449173, Step.prime 449201,
  Step.prime 449227, Step.prime 449249, Step.prime 449269, Step.prime 449287,
  Step.prime 449311, Step.prime 449333, Step.prime 449353, Step.prime 449381,
  Step.prime 449399, Step.prime 449419, Step.prime 449441, Step.prime 449459,
  Step.prime 449473,
  Step.gap 449498 449543 3943 449502 [(269, 449499, 14), (557, 449499, 14), (557, 449499, 21), (557, 449499, 28), (557, 449499, 35), (557, 449499, 42), (557, 449499, 49), (557, 449499, 56), (557, 449499, 63), (557, 449499, 70), (557, 449499, 77), (487, 449501, 97), (487, 449501, 105), (487, 449501, 113), (557, 449499, 106), (557, 449499, 113), (557, 449499, 120), (557, 449499, 127), (557, 449499, 134), (557, 449499, 141), (557, 449499, 148), (557, 449499, 155), (557, 449499, 162), (487, 449501, 194), (487, 449501, 202), (487, 449501, 210), (557, 449499, 191), (557, 449499, 198), (557, 449499, 205), (557, 449499, 212), (557, 449499, 219), (557, 449499, 226), (557, 449499, 233), (557, 449499, 240), (557, 449499, 247), (557, 449499, 254), (487, 449501, 299), (487, 449501, 307), (487, 449501, 315), (557, 449499, 283), (557, 449499, 290), (557, 449499, 297), (557, 449499, 304), (557, 449499, 311), (557, 449499, 318), (557, 449499, 325), (557, 449499, 332), (557, 449499, 339), (557, 449499, 346), (487, 449501, 404), (331, 449498, 607), (331, 449498, 619), (557, 449499, 375), (557, 449499, 382), (557, 449499, 389), (557, 449499, 396), (557, 449499, 403), (557, 449499, 410), (557, 449499, 417), (557, 449499, 424), (557, 449499, 431), (331, 449498, 738), (331, 449498, 750), (487, 449501, 518), (557, 449499, 460), (557, 449499, 467), (557, 449499, 474), (557, 449499, 481), (557, 449499, 488), (557, 449499, 495), (557, 449499, 502), (557, 449499, 509), (557, 449499, 516), (557, 449499, 523), (487, 449501, 607), (487, 449501, 615), (487, 449501, 623), (557, 449499, 552), (557, 449499, 559), (557, 449499, 566), (557, 449499, 573), (557, 449499, 580), (557, 449499, 587), (557, 449499, 594), (557, 449499, 601), (557, 449499, 608), (557, 449499, 615), (487, 449501, 712), (487, 449501, 720), (487, 449501, 728), (557, 449499, 644), (557, 449499, 651), (557, 449499, 658), (557, 449499, 665), (557, 449499, 672), (557, 449499, 679), (557, 449499, 686), (557, 449499, 693), (557, 449499, 700), (487, 449501, 809), (487, 449501, 817), (487, 449501, 825), (557, 449499, 729), (557, 449499, 736), (557, 449499, 743), (557, 449499, 750), (557, 449499, 757), (557, 449499, 764), (557, 449499, 771), (557, 449499, 778), (557, 449499, 785), (557, 449499, 792), (269, 449499, 1656)],
  Step.gap 449514 449543 224759 449518 [(149839, 449517, 1)],
  Step.prime 449543, Step.prime 449569, Step.prime 449591, Step.prime 449609,
  Step.prime 449629, Step.prime 449653, Step.prime 449681, Step.prime 449699,
  Step.gap 449712 449741 224863 449726 [(149909, 449727, 1)],
  Step.prime 449741, Step.prime 449767, Step.prime 449783, Step.prime 449807,
  Step.prime 449833, Step.prime 449851, Step.prime 449879,
  Step.gap 449892 449921 224951 449902 [(149969, 449907, 1)],
  Step.prime 449921, Step.prime 449941, Step.prime 449963, Step.prime 449989,
  Step.prime 450011
]
private lemma cert_chunk14 : checkChunk 448303 chunk14 450000 = true := by
  decide +kernel

private theorem erdos_677_m_425000_to_449999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 425000 ≤ m) (hm_hi : m < 450000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 426637
  · exact checkChunk_sound chunk0 425000 426637 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 428299
    · exact checkChunk_sound chunk1 426637 428299 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 430019
      · exact checkChunk_sound chunk2 428299 430019 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 431671
        · exact checkChunk_sound chunk3 430019 431671 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 433453
          · exact checkChunk_sound chunk4 431671 433453 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 435103
            · exact checkChunk_sound chunk5 433453 435103 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 436757
              · exact checkChunk_sound chunk6 435103 436757 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 438467
                · exact checkChunk_sound chunk7 436757 438467 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 440159
                  · exact checkChunk_sound chunk8 438467 440159 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 441811
                    · exact checkChunk_sound chunk9 440159 441811 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 443437
                      · exact checkChunk_sound chunk10 441811 443437 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 445103
                        · exact checkChunk_sound chunk11 443437 445103 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 446618
                          · exact checkChunk_sound chunk12 445103 446618 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 448303
                            · exact checkChunk_sound chunk13 446618 448303 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 448303 450000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_425000_to_449999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
