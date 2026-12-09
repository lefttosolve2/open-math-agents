import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H2`.
Covers `m in [25000, 50000)` for all `29 <= k` using a 1197-step
prime-ladder and multi-witness gap certificate (1097 prime steps, 100 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H2_Proof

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
  else noDivFrom n 3 120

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 51000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 120) * (3 + 2 * 120) := by omega
    have hnodiv := noDivFrom_sound n 120 3 h (by omega) hbound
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
    decide (p2 < 51000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 51000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 51000) &&
    isPrimeFast pNext &&
    decide (p1 < 51000) && isPrimeFast p1 &&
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
    rcases h with ⟨_, hb_lt, hb_29, hb_b⟩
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
  Step.prime 25013, Step.prime 25037, Step.prime 25057, Step.prime 25073,
  Step.prime 25097, Step.prime 25121, Step.prime 25147, Step.prime 25171,
  Step.prime 25189,
  Step.gap 25190 25219 12601 25202 [(311, 25191, 40)],
  Step.prime 25219, Step.prime 25247, Step.prime 25261,
  Step.gap 25272 25301 12641 25282 [(199, 25273, 63)],
  Step.prime 25301, Step.prime 25321, Step.prime 25349, Step.prime 25373,
  Step.prime 25391, Step.prime 25411, Step.prime 25439, Step.prime 25463,
  Step.prime 25471,
  Step.gap 25494 25523 5099 25495 [(607, 25494, 8), (607, 25494, 16), (607, 25494, 25), (607, 25494, 33)],
  Step.prime 25523, Step.prime 25541, Step.prime 25561, Step.prime 25589,
  Step.prime 25609, Step.prime 25633, Step.prime 25657, Step.prime 25679,
  Step.prime 25703, Step.prime 25717, Step.prime 25741, Step.prime 25763,
  Step.prime 25771, Step.prime 25799, Step.prime 25819, Step.prime 25847,
  Step.prime 25873, Step.prime 25889, Step.prime 25913, Step.prime 25939,
  Step.prime 25951, Step.prime 25969, Step.prime 25997, Step.prime 26021,
  Step.prime 26041, Step.prime 26053,
  Step.gap 26054 26083 13037 26074 [(193, 26055, 67)],
  Step.prime 26083, Step.prime 26111, Step.prime 26119, Step.prime 26141,
  Step.prime 26161, Step.prime 26189, Step.prime 26209, Step.prime 26237,
  Step.prime 26263, Step.prime 26267, Step.prime 26293, Step.prime 26321,
  Step.prime 26347, Step.prime 26371, Step.prime 26399, Step.prime 26423,
  Step.prime 26449, Step.prime 26459, Step.prime 26479, Step.prime 26501,
  Step.prime 26513, Step.prime 26539, Step.prime 26561, Step.prime 26573,
  Step.prime 26597,
  Step.gap 26598 26627 13313 26626 [(397, 26599, 33)],
  Step.prime 26627, Step.prime 26647, Step.prime 26669
]
private lemma cert_chunk0 : checkChunk 25000 chunk0 26669 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 26693, Step.prime 26717, Step.prime 26737, Step.prime 26759,
  Step.prime 26783, Step.prime 26801, Step.prime 26821, Step.prime 26849,
  Step.prime 26863, Step.prime 26891, Step.prime 26903, Step.prime 26927,
  Step.prime 26953, Step.prime 26981, Step.prime 26993, Step.prime 27017,
  Step.prime 27043, Step.prime 27067, Step.prime 27091, Step.prime 27109,
  Step.prime 27127, Step.prime 27143,
  Step.gap 27150 27179 13577 27154 [(1429, 27151, 9)],
  Step.prime 27179, Step.prime 27197, Step.prime 27211, Step.prime 27239,
  Step.prime 27259, Step.prime 27283, Step.prime 27299,
  Step.gap 27300 27329 9109 27327 [(1187, 27301, 7), (1187, 27301, 15)],
  Step.prime 27329, Step.prime 27337, Step.prime 27361, Step.prime 27367,
  Step.gap 27368 27397 13697 27394 [(3041, 27369, 4)],
  Step.prime 27397, Step.prime 27409, Step.prime 27437, Step.prime 27457,
  Step.prime 27481, Step.prime 27509, Step.prime 27529, Step.prime 27551,
  Step.gap 27552 27581 13789 27578 [(467, 27553, 29)],
  Step.prime 27581, Step.prime 27583, Step.prime 27611, Step.prime 27631,
  Step.prime 27653, Step.prime 27673, Step.prime 27701,
  Step.gap 27704 27733 13859 27718 [(1847, 27705, 7)],
  Step.prime 27733, Step.prime 27751, Step.prime 27779, Step.prime 27803,
  Step.prime 27827, Step.prime 27851,
  Step.gap 27854 27883 13933 27866 [(619, 27855, 22)],
  Step.prime 27883, Step.prime 27901, Step.prime 27919, Step.prime 27947,
  Step.prime 27967, Step.prime 27983, Step.prime 28001, Step.prime 28027,
  Step.prime 28051, Step.prime 28069, Step.prime 28097, Step.prime 28123,
  Step.prime 28151, Step.prime 28163, Step.prime 28183, Step.prime 28211,
  Step.prime 28229,
  Step.gap 28248 28277 9419 28257 [(1009, 28252, 9), (1009, 28252, 18)],
  Step.prime 28277, Step.prime 28297
]
private lemma cert_chunk1 : checkChunk 26669 chunk1 28297 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 28319,
  Step.gap 28320 28349 14173 28346 [(223, 28321, 63)],
  Step.prime 28349, Step.prime 28351,
  Step.gap 28358 28387 4729 28374 [(1289, 28358, 3), (1289, 28358, 7), (137, 28359, 103), (1289, 28358, 14), (1289, 28358, 18)],
  Step.prime 28387, Step.prime 28411, Step.prime 28439, Step.prime 28463,
  Step.prime 28477, Step.prime 28499, Step.prime 28517, Step.prime 28541,
  Step.prime 28559, Step.prime 28579, Step.prime 28607, Step.prime 28631,
  Step.prime 28657, Step.prime 28669, Step.prime 28697, Step.prime 28723,
  Step.prime 28751, Step.prime 28771, Step.prime 28793, Step.prime 28817,
  Step.prime 28843, Step.prime 28871, Step.prime 28879, Step.prime 28901,
  Step.prime 28927, Step.prime 28949, Step.prime 28961, Step.prime 28979,
  Step.gap 28980 29009 14503 29006 [(397, 28981, 36)],
  Step.prime 29009, Step.prime 29033, Step.prime 29059, Step.prime 29077,
  Step.prime 29101, Step.prime 29129, Step.prime 29153, Step.prime 29179,
  Step.prime 29207, Step.prime 29231, Step.prime 29251, Step.prime 29269,
  Step.prime 29297, Step.prime 29311, Step.prime 29339, Step.prime 29363,
  Step.prime 29389, Step.prime 29411, Step.prime 29437, Step.prime 29453,
  Step.prime 29473, Step.prime 29501, Step.prime 29527, Step.prime 29537,
  Step.gap 29538 29567 14783 29566 [(271, 29539, 54)],
  Step.prime 29567, Step.prime 29587, Step.prime 29611, Step.prime 29633,
  Step.prime 29641, Step.prime 29669, Step.prime 29683,
  Step.gap 29688 29717 14851 29702 [(2699, 29689, 5)],
  Step.prime 29717, Step.prime 29741, Step.prime 29761, Step.prime 29789,
  Step.prime 29803, Step.prime 29819, Step.prime 29837, Step.prime 29863,
  Step.prime 29881,
  Step.gap 29888 29917 14951 29902 [(421, 29891, 35)],
  Step.prime 29917, Step.prime 29927, Step.prime 29947
]
private lemma cert_chunk2 : checkChunk 28297 chunk2 29947 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 29959, Step.prime 29983, Step.prime 30011, Step.prime 30029,
  Step.prime 30047, Step.prime 30071, Step.prime 30097, Step.prime 30119,
  Step.prime 30139, Step.prime 30161, Step.prime 30187, Step.prime 30211,
  Step.prime 30223, Step.prime 30241, Step.prime 30269, Step.prime 30293,
  Step.prime 30319, Step.prime 30347, Step.prime 30367, Step.prime 30391,
  Step.prime 30403, Step.prime 30431, Step.prime 30449, Step.prime 30469,
  Step.prime 30497, Step.prime 30517, Step.prime 30539, Step.prime 30559,
  Step.prime 30577, Step.prime 30593,
  Step.gap 30602 30631 15307 30614 [(101, 30603, 151)],
  Step.prime 30631, Step.prime 30649, Step.prime 30677, Step.prime 30703,
  Step.prime 30727,
  Step.gap 30728 30757 15377 30754 [(10243, 30729, 1)],
  Step.prime 30757, Step.prime 30781, Step.prime 30809, Step.prime 30829,
  Step.prime 30853, Step.prime 30881, Step.prime 30893, Step.prime 30911,
  Step.prime 30937, Step.prime 30949, Step.prime 30977, Step.prime 30983,
  Step.gap 30984 31013 15497 30994 [(6197, 30985, 2)],
  Step.prime 31013, Step.prime 31039, Step.prime 31063, Step.prime 31091,
  Step.gap 31092 31121 15559 31118 [(691, 31095, 22)],
  Step.prime 31121, Step.prime 31147, Step.prime 31159, Step.prime 31183,
  Step.prime 31193, Step.prime 31219, Step.prime 31247, Step.prime 31271,
  Step.prime 31277,
  Step.gap 31278 31307 15649 31298 [(1009, 31279, 15)],
  Step.prime 31307, Step.prime 31333, Step.prime 31357, Step.prime 31379,
  Step.prime 31397,
  Step.gap 31422 31469 5237 31422 [(491, 31424, 10), (491, 31424, 21), (419, 31425, 37), (491, 31424, 42), (491, 31424, 53)],
  Step.gap 31440 31469 4493 31451 [(1367, 31441, 3), (131, 31440, 68), (1367, 31441, 9), (1367, 31441, 13), (131, 31440, 171), (1367, 31441, 19)],
  Step.prime 31469, Step.prime 31489, Step.prime 31517, Step.prime 31543,
  Step.prime 31567, Step.prime 31583, Step.prime 31607, Step.prime 31627
]
private lemma cert_chunk3 : checkChunk 29947 chunk3 31627 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 31649, Step.prime 31667, Step.prime 31687, Step.prime 31699,
  Step.prime 31727, Step.prime 31751, Step.prime 31771, Step.prime 31799,
  Step.prime 31817,
  Step.gap 31818 31847 15923 31846 [(677, 31819, 23)],
  Step.prime 31847, Step.prime 31873, Step.prime 31891, Step.prime 31907,
  Step.gap 31927 31957 4561 31927 [(367, 31929, 12), (307, 31928, 29), (307, 31928, 44), (307, 31928, 59), (307, 31928, 74), (367, 31929, 74)],
  Step.gap 31928 31957 15973 31946 [(367, 31929, 43)],
  Step.prime 31957, Step.prime 31981, Step.prime 32009, Step.prime 32029,
  Step.prime 32057, Step.prime 32083, Step.prime 32099, Step.prime 32119,
  Step.prime 32143, Step.prime 32159, Step.prime 32183, Step.prime 32203,
  Step.prime 32213, Step.prime 32237, Step.prime 32261,
  Step.gap 32268 32297 16141 32282 [(347, 32271, 46)],
  Step.prime 32297, Step.prime 32323, Step.prime 32341, Step.prime 32369,
  Step.prime 32381, Step.prime 32401, Step.prime 32429, Step.prime 32443,
  Step.prime 32467, Step.prime 32491, Step.prime 32507, Step.prime 32533,
  Step.prime 32561, Step.prime 32587, Step.prime 32611, Step.prime 32633,
  Step.prime 32653,
  Step.gap 32658 32687 16339 32678 [(2969, 32659, 5)],
  Step.prime 32687, Step.prime 32713, Step.prime 32719,
  Step.gap 32720 32749 16369 32738 [(839, 32721, 19)],
  Step.prime 32749, Step.prime 32771, Step.prime 32797, Step.prime 32803,
  Step.prime 32831, Step.prime 32843, Step.prime 32869, Step.prime 32887,
  Step.prime 32911, Step.prime 32939, Step.prime 32957, Step.prime 32983,
  Step.prime 32999, Step.prime 33023, Step.prime 33049, Step.prime 33073,
  Step.prime 33091, Step.prime 33119,
  Step.gap 33120 33149 16573 33146 [(3011, 33121, 5)],
  Step.prime 33149, Step.prime 33161, Step.prime 33181, Step.prime 33203,
  Step.prime 33223, Step.prime 33247,
  Step.gap 33258 33287 16633 33266 [(421, 33259, 39)]
]
private lemma cert_chunk4 : checkChunk 31627 chunk4 33258 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 33287, Step.prime 33311, Step.prime 33331, Step.prime 33359,
  Step.prime 33377, Step.prime 33403, Step.prime 33427,
  Step.gap 33428 33457 11149 33447 [(137, 33428, 81), (137, 33428, 162)],
  Step.prime 33457, Step.prime 33479, Step.prime 33503, Step.prime 33529,
  Step.prime 33547, Step.prime 33569, Step.prime 33589, Step.prime 33617,
  Step.prime 33641, Step.prime 33647,
  Step.gap 33650 33679 16831 33662 [(3739, 33651, 4)],
  Step.prime 33679, Step.prime 33703, Step.prime 33721, Step.prime 33749,
  Step.prime 33773, Step.prime 33797, Step.prime 33811, Step.prime 33829,
  Step.prime 33857, Step.prime 33871, Step.prime 33893, Step.prime 33911,
  Step.prime 33937, Step.prime 33961, Step.prime 33967,
  Step.gap 33968 33997 16993 33986 [(211, 33971, 80)],
  Step.prime 33997, Step.prime 34019, Step.prime 34039, Step.prime 34061,
  Step.gap 34088 34123 4261 34088 [(1033, 34089, 4), (1033, 34089, 8), (1033, 34089, 12), (1033, 34089, 16), (1033, 34089, 20), (1033, 34089, 24), (1033, 34089, 28)],
  Step.gap 34094 34123 17053 34106 [(2273, 34095, 7)],
  Step.prime 34123, Step.prime 34147, Step.prime 34171, Step.prime 34183,
  Step.prime 34211, Step.prime 34231, Step.prime 34259, Step.prime 34283,
  Step.prime 34303, Step.prime 34327, Step.prime 34351, Step.prime 34369,
  Step.prime 34381, Step.prime 34403, Step.prime 34429, Step.prime 34457,
  Step.prime 34483, Step.prime 34511, Step.prime 34537, Step.prime 34549,
  Step.gap 34554 34583 11519 34557 [(6911, 34555, 1), (6911, 34555, 3)],
  Step.prime 34583, Step.prime 34607, Step.prime 34631, Step.prime 34651,
  Step.prime 34679, Step.prime 34703, Step.prime 34729, Step.prime 34757,
  Step.prime 34781, Step.prime 34807, Step.prime 34819, Step.prime 34847,
  Step.prime 34871, Step.prime 34897, Step.prime 34919, Step.prime 34939,
  Step.prime 34963, Step.prime 34981
]
private lemma cert_chunk5 : checkChunk 33258 chunk5 34981 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.gap 34994 35023 17497 34994 [(2333, 34995, 7)],
  Step.prime 35023, Step.prime 35051, Step.prime 35069, Step.prime 35089,
  Step.prime 35117, Step.prime 35141, Step.prime 35159, Step.prime 35171,
  Step.gap 35172 35201 17599 35198 [(2069, 35173, 8)],
  Step.prime 35201, Step.prime 35227, Step.prime 35251, Step.prime 35279,
  Step.prime 35291, Step.prime 35317, Step.prime 35339, Step.prime 35363,
  Step.prime 35381, Step.prime 35407, Step.prime 35423, Step.prime 35449,
  Step.prime 35461,
  Step.gap 35462 35491 17737 35474 [(11821, 35463, 1)],
  Step.prime 35491, Step.prime 35509, Step.prime 35537, Step.prime 35543,
  Step.prime 35569, Step.prime 35597, Step.prime 35617,
  Step.gap 35642 35671 7129 35645 [(251, 35642, 28), (457, 35646, 31), (457, 35646, 46), (251, 35642, 113)],
  Step.prime 35671, Step.prime 35677,
  Step.gap 35700 35729 17851 35702 [(1879, 35701, 9)],
  Step.prime 35729, Step.prime 35753, Step.prime 35771, Step.prime 35797,
  Step.prime 35809, Step.prime 35837, Step.prime 35863, Step.prime 35879,
  Step.prime 35899, Step.prime 35923, Step.prime 35951, Step.prime 35977,
  Step.prime 35999, Step.prime 36017, Step.prime 36037, Step.prime 36061,
  Step.prime 36083, Step.prime 36109, Step.prime 36137, Step.prime 36161,
  Step.prime 36187, Step.prime 36209, Step.prime 36229, Step.prime 36251,
  Step.prime 36277, Step.prime 36299, Step.prime 36319, Step.prime 36343,
  Step.prime 36353, Step.prime 36373, Step.prime 36389,
  Step.gap 36404 36433 9103 36412 [(809, 36405, 11), (809, 36405, 22), (809, 36405, 33)],
  Step.prime 36433, Step.prime 36457, Step.prime 36479, Step.prime 36497,
  Step.prime 36523, Step.prime 36551, Step.prime 36571, Step.prime 36599,
  Step.prime 36607, Step.prime 36629, Step.prime 36653, Step.prime 36677,
  Step.prime 36697
]
private lemma cert_chunk6 : checkChunk 34981 chunk6 36697 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 36721, Step.prime 36749, Step.prime 36767, Step.prime 36793,
  Step.prime 36821, Step.prime 36847, Step.prime 36871, Step.prime 36899,
  Step.prime 36923, Step.prime 36947, Step.prime 36973, Step.prime 36997,
  Step.prime 37021, Step.prime 37049, Step.prime 37061, Step.prime 37087,
  Step.prime 37097, Step.prime 37123, Step.prime 37139, Step.prime 37159,
  Step.prime 37181, Step.prime 37201, Step.prime 37223, Step.prime 37243,
  Step.prime 37253, Step.prime 37277,
  Step.gap 37278 37307 12433 37299 [(3389, 37279, 3), (3389, 37279, 7)],
  Step.prime 37307, Step.prime 37321, Step.prime 37339, Step.prime 37363,
  Step.prime 37379, Step.prime 37397, Step.prime 37423, Step.prime 37447,
  Step.prime 37463, Step.prime 37489, Step.prime 37517, Step.prime 37537,
  Step.prime 37561, Step.prime 37589, Step.prime 37607, Step.prime 37633,
  Step.prime 37657, Step.prime 37663, Step.prime 37691, Step.prime 37717,
  Step.gap 37718 37747 18869 37738 [(127, 37719, 148)],
  Step.prime 37747,
  Step.gap 37752 37781 12589 37767 [(1987, 37753, 6), (1987, 37753, 12)],
  Step.prime 37781, Step.prime 37799, Step.prime 37813, Step.prime 37831,
  Step.prime 37853, Step.prime 37879, Step.prime 37907,
  Step.gap 37922 37951 12641 37923 [(283, 37922, 44), (283, 37922, 89)],
  Step.prime 37951, Step.prime 37967, Step.prime 37993, Step.prime 38011,
  Step.prime 38039, Step.prime 38053, Step.prime 38069, Step.prime 38083,
  Step.gap 38084 38113 19051 38102 [(2539, 38085, 7)],
  Step.prime 38113, Step.prime 38119,
  Step.gap 38120 38149 19073 38146 [(131, 38121, 145)],
  Step.prime 38149, Step.prime 38177, Step.prime 38201, Step.prime 38219,
  Step.prime 38239, Step.prime 38261, Step.prime 38287, Step.prime 38303,
  Step.prime 38329, Step.prime 38351
]
private lemma cert_chunk7 : checkChunk 36697 chunk7 38351 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 38377, Step.prime 38393,
  Step.gap 38402 38431 19211 38422 [(251, 38403, 76)],
  Step.prime 38431, Step.prime 38459, Step.prime 38461,
  Step.gap 38472 38501 19237 38474 [(487, 38473, 39)],
  Step.prime 38501,
  Step.gap 38514 38543 19259 38518 [(7703, 38515, 2)],
  Step.prime 38543, Step.prime 38569, Step.prime 38593, Step.prime 38611,
  Step.prime 38639, Step.prime 38653, Step.prime 38677, Step.prime 38699,
  Step.prime 38723, Step.prime 38749, Step.prime 38767, Step.prime 38791,
  Step.prime 38803, Step.prime 38821, Step.prime 38839, Step.prime 38867,
  Step.prime 38891, Step.prime 38917, Step.prime 38933, Step.prime 38959,
  Step.prime 38977, Step.prime 38993, Step.prime 39019, Step.prime 39047,
  Step.gap 39050 39079 19531 39062 [(4339, 39051, 4)],
  Step.prime 39079, Step.prime 39107, Step.prime 39133, Step.prime 39161,
  Step.prime 39181, Step.prime 39209, Step.prime 39233, Step.prime 39251,
  Step.gap 39264 39293 13093 39279 [(7853, 39265, 1), (7853, 39265, 3)],
  Step.prime 39293, Step.prime 39317, Step.prime 39343, Step.prime 39371,
  Step.prime 39397, Step.prime 39419, Step.prime 39443, Step.prime 39461,
  Step.gap 39470 39499 19739 39478 [(223, 39471, 88)],
  Step.prime 39499, Step.prime 39521, Step.prime 39541, Step.prime 39569,
  Step.prime 39581, Step.prime 39607, Step.prime 39631, Step.prime 39659,
  Step.prime 39679, Step.prime 39703, Step.prime 39727, Step.prime 39749,
  Step.prime 39769, Step.prime 39791, Step.prime 39799, Step.prime 39827,
  Step.prime 39847, Step.prime 39869, Step.prime 39887, Step.prime 39901,
  Step.prime 39929, Step.prime 39953, Step.prime 39979, Step.prime 39989,
  Step.prime 40013, Step.prime 40039, Step.prime 40063, Step.prime 40087
]
private lemma cert_chunk8 : checkChunk 38351 chunk8 40087 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 40111, Step.prime 40129, Step.prime 40153, Step.prime 40177,
  Step.prime 40193, Step.prime 40213, Step.prime 40241, Step.prime 40253,
  Step.prime 40277, Step.prime 40289,
  Step.gap 40314 40343 10079 40316 [(6719, 40314, 1), (733, 40315, 27), (6719, 40314, 4)],
  Step.prime 40343, Step.prime 40361, Step.prime 40387,
  Step.gap 40394 40423 20201 40402 [(2693, 40395, 7)],
  Step.prime 40423, Step.prime 40433, Step.prime 40459, Step.prime 40487,
  Step.prime 40507, Step.prime 40531, Step.prime 40559, Step.prime 40583,
  Step.prime 40609, Step.prime 40637, Step.prime 40639,
  Step.gap 40664 40693 20333 40666 [(2711, 40665, 7)],
  Step.prime 40693, Step.prime 40709,
  Step.gap 40710 40739 20369 40738 [(3701, 40711, 5)],
  Step.prime 40739, Step.prime 40763, Step.prime 40787, Step.prime 40813,
  Step.prime 40841, Step.prime 40867, Step.prime 40883, Step.prime 40903,
  Step.prime 40927, Step.prime 40949, Step.prime 40973, Step.prime 40993,
  Step.prime 41017, Step.prime 41039, Step.prime 41057, Step.prime 41081,
  Step.gap 41084 41113 20551 41102 [(83, 41085, 247)],
  Step.prime 41113, Step.prime 41141, Step.prime 41161, Step.prime 41189,
  Step.prime 41213, Step.prime 41233, Step.prime 41257, Step.prime 41281,
  Step.prime 41299,
  Step.gap 41304 41333 20663 41326 [(751, 41305, 27)],
  Step.prime 41333, Step.prime 41357, Step.prime 41381, Step.prime 41399,
  Step.prime 41413,
  Step.gap 41414 41443 20719 41438 [(251, 41415, 82)],
  Step.prime 41443, Step.prime 41467, Step.prime 41491, Step.prime 41519,
  Step.prime 41543, Step.prime 41549,
  Step.gap 41550 41579 20789 41578 [(1123, 41551, 18)],
  Step.prime 41579, Step.prime 41603, Step.prime 41627, Step.prime 41651,
  Step.prime 41669, Step.prime 41687,
  Step.gap 41690 41719 20857 41714 [(1069, 41691, 19)],
  Step.prime 41719, Step.prime 41737, Step.prime 41761
]
private lemma cert_chunk9 : checkChunk 40087 chunk9 41761 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 41777, Step.prime 41801, Step.prime 41813,
  Step.gap 41814 41843 20921 41842 [(8363, 41815, 2)],
  Step.prime 41843, Step.prime 41863, Step.prime 41887, Step.prime 41911,
  Step.prime 41927, Step.prime 41953, Step.prime 41981, Step.prime 41999,
  Step.prime 42023, Step.prime 42043, Step.prime 42071, Step.prime 42089,
  Step.prime 42101,
  Step.gap 42102 42131 21061 42122 [(593, 42103, 35)],
  Step.prime 42131, Step.prime 42157, Step.prime 42181, Step.prime 42209,
  Step.prime 42227, Step.prime 42239, Step.prime 42257, Step.prime 42283,
  Step.prime 42307, Step.prime 42331, Step.prime 42359, Step.prime 42379,
  Step.prime 42407, Step.prime 42433, Step.prime 42461, Step.prime 42487,
  Step.prime 42509, Step.prime 42533, Step.prime 42557, Step.prime 42577,
  Step.prime 42589, Step.prime 42611,
  Step.gap 42612 42641 21319 42638 [(991, 42613, 21)],
  Step.prime 42641, Step.prime 42667, Step.prime 42689, Step.prime 42709,
  Step.prime 42737, Step.prime 42751, Step.prime 42773, Step.prime 42797,
  Step.prime 42821, Step.prime 42841, Step.prime 42863,
  Step.gap 42870 42899 14293 42879 [(997, 42871, 14), (997, 42871, 28)],
  Step.prime 42899, Step.prime 42923, Step.prime 42943, Step.prime 42967,
  Step.prime 42989, Step.prime 43013, Step.prime 43037, Step.prime 43063,
  Step.prime 43067, Step.prime 43093, Step.prime 43117, Step.prime 43133,
  Step.prime 43159, Step.prime 43177, Step.prime 43201, Step.prime 43223,
  Step.prime 43237, Step.prime 43261, Step.prime 43283, Step.prime 43291,
  Step.prime 43319, Step.prime 43331,
  Step.gap 43352 43391 5419 43352 [(4817, 43353, 1), (4817, 43353, 2), (4817, 43353, 3), (4817, 43353, 4), (4817, 43353, 5), (4817, 43353, 6), (4817, 43353, 7)],
  Step.gap 43362 43391 21683 43366 [(421, 43363, 51)],
  Step.prime 43391, Step.prime 43411, Step.prime 43427
]
private lemma cert_chunk10 : checkChunk 41761 chunk10 43427 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 43451, Step.prime 43457, Step.prime 43481, Step.prime 43499,
  Step.prime 43517, Step.prime 43543,
  Step.gap 43544 43573 21773 43546 [(2903, 43545, 7)],
  Step.prime 43573, Step.prime 43597, Step.prime 43613, Step.prime 43633,
  Step.prime 43661, Step.prime 43669, Step.prime 43691, Step.prime 43717,
  Step.prime 43721,
  Step.gap 43724 43753 21871 43742 [(599, 43727, 36)],
  Step.prime 43753, Step.prime 43781, Step.prime 43801,
  Step.gap 43824 43853 10957 43828 [(1753, 43825, 6), (1753, 43825, 12), (1753, 43825, 18)],
  Step.prime 43853, Step.prime 43867, Step.prime 43891, Step.prime 43913,
  Step.prime 43933, Step.prime 43961, Step.prime 43987, Step.prime 43997,
  Step.prime 44021, Step.prime 44041, Step.prime 44059, Step.prime 44087,
  Step.prime 44111, Step.prime 44131, Step.prime 44159, Step.prime 44179,
  Step.prime 44207, Step.prime 44221, Step.prime 44249, Step.prime 44273,
  Step.prime 44293,
  Step.gap 44317 44351 22159 44318 [(487, 44317, 45)],
  Step.gap 44322 44351 22171 44342 [(349, 44323, 63)],
  Step.prime 44351, Step.prime 44371, Step.prime 44389, Step.prime 44417,
  Step.gap 44420 44449 14813 44439 [(2221, 44420, 6), (2221, 44420, 13)],
  Step.prime 44449, Step.prime 44453,
  Step.gap 44454 44483 22229 44458 [(523, 44455, 42)],
  Step.prime 44483, Step.prime 44507, Step.prime 44533, Step.prime 44549,
  Step.prime 44563, Step.prime 44587,
  Step.gap 44588 44617 22307 44614 [(167, 44589, 133)],
  Step.prime 44617, Step.prime 44641, Step.prime 44657, Step.prime 44683,
  Step.prime 44711, Step.prime 44729, Step.prime 44753, Step.prime 44777,
  Step.prime 44797, Step.prime 44819, Step.prime 44843, Step.prime 44867,
  Step.prime 44893, Step.prime 44917, Step.prime 44939, Step.prime 44963,
  Step.prime 44987, Step.prime 45013,
  Step.gap 45024 45053 15013 45039 [(1801, 45025, 8), (1801, 45025, 16)],
  Step.prime 45053, Step.prime 45077
]
private lemma cert_chunk11 : checkChunk 43427 chunk11 45077 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 45083,
  Step.gap 45090 45119 22549 45098 [(673, 45091, 33)],
  Step.prime 45119, Step.prime 45139, Step.prime 45161, Step.prime 45181,
  Step.prime 45197,
  Step.gap 45204 45233 22613 45226 [(9041, 45205, 2)],
  Step.prime 45233, Step.prime 45259, Step.prime 45281, Step.prime 45307,
  Step.prime 45329, Step.prime 45343, Step.prime 45361, Step.prime 45389,
  Step.prime 45413, Step.prime 45439,
  Step.gap 45452 45481 22727 45454 [(139, 45453, 163)],
  Step.prime 45481, Step.prime 45503, Step.prime 45523, Step.prime 45541,
  Step.prime 45569, Step.prime 45589, Step.prime 45613, Step.prime 45641,
  Step.prime 45667, Step.prime 45691, Step.prime 45707,
  Step.gap 45708 45737 22861 45722 [(1063, 45709, 21)],
  Step.prime 45737, Step.prime 45763, Step.prime 45779,
  Step.gap 45788 45817 22901 45802 [(15263, 45789, 1)],
  Step.prime 45817, Step.prime 45841, Step.prime 45869, Step.prime 45893,
  Step.gap 45914 45943 22961 45922 [(3061, 45915, 7)],
  Step.prime 45943, Step.prime 45971, Step.prime 45989,
  Step.gap 45992 46021 23003 46006 [(15331, 45993, 1)],
  Step.prime 46021, Step.prime 46049, Step.prime 46073, Step.prime 46099,
  Step.prime 46103,
  Step.gap 46104 46133 23063 46126 [(9221, 46105, 2)],
  Step.prime 46133, Step.prime 46153, Step.prime 46181, Step.prime 46199,
  Step.prime 46219, Step.prime 46237, Step.prime 46261, Step.prime 46279,
  Step.prime 46307, Step.prime 46327, Step.prime 46351,
  Step.gap 46352 46381 23189 46378 [(15451, 46353, 1)],
  Step.prime 46381, Step.prime 46399, Step.prime 46411, Step.prime 46439,
  Step.prime 46457, Step.prime 46477, Step.prime 46499, Step.prime 46523,
  Step.prime 46549, Step.prime 46573, Step.prime 46601, Step.prime 46619,
  Step.prime 46643, Step.prime 46663, Step.prime 46691, Step.prime 46703,
  Step.prime 46727, Step.prime 46751
]
private lemma cert_chunk12 : checkChunk 45077 chunk12 46751 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 46771,
  Step.gap 46778 46807 23399 46798 [(503, 46779, 46)],
  Step.prime 46807, Step.prime 46831, Step.prime 46853, Step.prime 46877,
  Step.prime 46901, Step.prime 46919, Step.prime 46933, Step.prime 46957,
  Step.gap 46964 46993 15661 46983 [(199, 46964, 78), (199, 46964, 157)],
  Step.prime 46993, Step.prime 47017, Step.prime 47041, Step.prime 47059,
  Step.prime 47087, Step.prime 47111, Step.prime 47137, Step.prime 47161,
  Step.prime 47189, Step.prime 47207, Step.prime 47221, Step.prime 47237,
  Step.prime 47251, Step.prime 47279, Step.prime 47303, Step.prime 47317,
  Step.prime 47339, Step.prime 47363, Step.prime 47389, Step.prime 47417,
  Step.prime 47441, Step.prime 47459,
  Step.gap 47462 47491 23743 47486 [(1217, 47463, 19)],
  Step.prime 47491, Step.prime 47513, Step.prime 47533, Step.prime 47543,
  Step.prime 47569, Step.prime 47591, Step.prime 47609, Step.prime 47629,
  Step.prime 47657, Step.prime 47681, Step.prime 47701, Step.prime 47717,
  Step.prime 47743,
  Step.gap 47748 47777 23879 47758 [(3673, 47749, 6)],
  Step.prime 47777, Step.prime 47797, Step.prime 47819, Step.prime 47843,
  Step.prime 47869, Step.prime 47881, Step.prime 47903, Step.prime 47917,
  Step.prime 47939, Step.prime 47963, Step.prime 47981,
  Step.gap 47988 48017 24001 48002 [(1297, 47989, 18)],
  Step.prime 48017, Step.prime 48029, Step.prime 48049, Step.prime 48073,
  Step.prime 48091, Step.prime 48119, Step.prime 48131, Step.prime 48157,
  Step.prime 48179, Step.prime 48197, Step.prime 48221, Step.prime 48247,
  Step.prime 48271, Step.prime 48299, Step.prime 48313, Step.prime 48341,
  Step.prime 48353, Step.prime 48371, Step.prime 48397, Step.prime 48413
]
private lemma cert_chunk13 : checkChunk 46751 chunk13 48413 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 48437, Step.prime 48463, Step.prime 48491, Step.prime 48497,
  Step.prime 48523, Step.prime 48541, Step.prime 48563, Step.prime 48589,
  Step.prime 48611, Step.prime 48623, Step.prime 48649, Step.prime 48677,
  Step.prime 48679,
  Step.gap 48702 48731 8117 48702 [(431, 48703, 18), (431, 48703, 37), (431, 48703, 56), (431, 48703, 75), (431, 48703, 94)],
  Step.prime 48731, Step.prime 48757, Step.prime 48781, Step.prime 48809,
  Step.prime 48823, Step.prime 48847, Step.prime 48871, Step.prime 48889,
  Step.prime 48907,
  Step.gap 48918 48947 9787 48935 [(263, 48918, 37), (263, 48918, 74), (263, 48918, 111), (263, 48918, 148)],
  Step.prime 48947, Step.prime 48973, Step.prime 48991, Step.prime 49019,
  Step.prime 49043, Step.prime 49069, Step.prime 49081, Step.prime 49109,
  Step.prime 49123, Step.prime 49139, Step.prime 49157, Step.prime 49177,
  Step.prime 49201, Step.prime 49223,
  Step.gap 49224 49253 24623 49246 [(179, 49225, 137)],
  Step.prime 49253, Step.prime 49279, Step.prime 49307, Step.prime 49333,
  Step.prime 49339, Step.prime 49367, Step.prime 49393, Step.prime 49417,
  Step.prime 49433, Step.prime 49459, Step.prime 49481, Step.prime 49499,
  Step.prime 49523, Step.prime 49549, Step.prime 49559,
  Step.gap 49568 49597 24793 49586 [(2609, 49571, 9)],
  Step.prime 49597, Step.prime 49613, Step.prime 49639, Step.prime 49667,
  Step.prime 49681, Step.prime 49697, Step.prime 49711, Step.prime 49739,
  Step.prime 49757, Step.prime 49783, Step.prime 49811, Step.prime 49831,
  Step.prime 49853, Step.prime 49877, Step.prime 49891, Step.prime 49919,
  Step.prime 49943, Step.prime 49957,
  Step.gap 49962 49991 24989 49978 [(2939, 49963, 8)],
  Step.prime 49991, Step.prime 49999, Step.prime 50023
]
private lemma cert_chunk14 : checkChunk 48413 chunk14 50000 = true := by
  decide +kernel

private theorem erdos_677_m_25000_to_49999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 25000 ≤ m) (hm_hi : m < 50000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 26669
  · exact checkChunk_sound chunk0 25000 26669 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 28297
    · exact checkChunk_sound chunk1 26669 28297 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 29947
      · exact checkChunk_sound chunk2 28297 29947 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 31627
        · exact checkChunk_sound chunk3 29947 31627 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 33258
          · exact checkChunk_sound chunk4 31627 33258 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 34981
            · exact checkChunk_sound chunk5 33258 34981 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 36697
              · exact checkChunk_sound chunk6 34981 36697 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 38351
                · exact checkChunk_sound chunk7 36697 38351 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 40087
                  · exact checkChunk_sound chunk8 38351 40087 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 41761
                    · exact checkChunk_sound chunk9 40087 41761 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 43427
                      · exact checkChunk_sound chunk10 41761 43427 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 45077
                        · exact checkChunk_sound chunk11 43427 45077 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 46751
                          · exact checkChunk_sound chunk12 45077 46751 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 48413
                            · exact checkChunk_sound chunk13 46751 48413 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 48413 50000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H2_Proof.erdos_677_m_25000_to_49999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
