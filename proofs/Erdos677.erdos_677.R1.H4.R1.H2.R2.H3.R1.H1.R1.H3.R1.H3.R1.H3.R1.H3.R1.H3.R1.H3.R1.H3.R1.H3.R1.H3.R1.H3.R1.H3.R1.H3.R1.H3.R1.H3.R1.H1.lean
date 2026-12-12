import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [700000, 725000)` for all `29 <= k` using a 1254-step
prime-ladder and multi-witness gap certificate (1068 prime steps, 186 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 430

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 726000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 430) * (3 + 2 * 430) := by omega
    have hnodiv := noDivFrom_sound n 430 3 h (by omega) hbound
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
    decide (p2 < 726000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 726000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 726000) &&
    isPrimeFast pNext &&
    decide (p1 < 726000) && isPrimeFast p1 &&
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
  Step.prime 700027,
  Step.gap 700028 700057 233347 700041 [(175013, 700052, 1), (175013, 700052, 2)],
  Step.prime 700057, Step.prime 700081, Step.prime 700109, Step.prime 700129,
  Step.gap 700142 700171 175039 700156 [(17077, 700157, 10), (17077, 700157, 20), (17077, 700157, 30)],
  Step.prime 700171, Step.prime 700199, Step.prime 700223, Step.prime 700241,
  Step.gap 700248 700277 233423 700269 [(175067, 700268, 1), (175067, 700268, 2)],
  Step.prime 700277, Step.prime 700303, Step.prime 700331, Step.prime 700339,
  Step.prime 700367, Step.prime 700393,
  Step.gap 700394 700423 175103 700412 [(100057, 700399, 1), (100057, 700399, 3), (100057, 700399, 5)],
  Step.prime 700423, Step.prime 700433, Step.prime 700459, Step.prime 700471,
  Step.prime 700499, Step.prime 700523, Step.prime 700537, Step.prime 700561,
  Step.prime 700577, Step.prime 700597,
  Step.gap 700598 700627 140123 700615 [(63691, 700601, 2), (63691, 700601, 4), (63691, 700601, 6), (63691, 700601, 8)],
  Step.prime 700627, Step.prime 700643,
  Step.gap 700644 700673 233557 700671 [(87583, 700664, 2), (87583, 700664, 5)],
  Step.prime 700673, Step.prime 700681, Step.prime 700703, Step.prime 700717,
  Step.gap 700722 700751 116791 700746 [(63703, 700733, 1), (63703, 700733, 3), (63703, 700733, 5), (63703, 700733, 7), (63703, 700733, 9)],
  Step.prime 700751, Step.prime 700759, Step.prime 700781, Step.prime 700801,
  Step.prime 700811, Step.prime 700837, Step.prime 700849, Step.prime 700877,
  Step.prime 700897, Step.prime 700919, Step.prime 700937, Step.prime 700963,
  Step.gap 700964 700993 233663 700989 [(140197, 700985, 1), (140197, 700985, 3)],
  Step.prime 700993, Step.prime 701011, Step.prime 701033, Step.prime 701047,
  Step.gap 701060 701089 233689 701067 [(175267, 701068, 1), (175267, 701068, 2)],
  Step.prime 701089, Step.prime 701117,
  Step.gap 701118 701147 350563 701126 [(233713, 701139, 1)],
  Step.prime 701147, Step.prime 701159, Step.prime 701179,
  Step.gap 701180 701209 350593 701186 [(140237, 701185, 2)],
  Step.prime 701209, Step.prime 701227,
  Step.gap 701228 701257 350621 701242 [(233747, 701241, 1)],
  Step.prime 701257, Step.prime 701279, Step.prime 701299,
  Step.gap 701300 701329 350663 701326 [(140263, 701315, 2)],
  Step.prime 701329, Step.prime 701357, Step.prime 701383, Step.prime 701401,
  Step.prime 701419, Step.prime 701447, Step.prime 701473, Step.prime 701497,
  Step.prime 701509, Step.prime 701531, Step.prime 701549,
  Step.gap 701550 701579 350789 701578 [(233851, 701553, 1)],
  Step.prime 701579
]

private lemma cert_chunk0 : checkChunk 700000 chunk0 701579 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 701593, Step.prime 701621, Step.prime 701629, Step.prime 701653,
  Step.prime 701681, Step.prime 701699, Step.prime 701719, Step.prime 701741,
  Step.prime 701761, Step.prime 701783, Step.prime 701791, Step.prime 701819,
  Step.prime 701837, Step.prime 701863, Step.prime 701881, Step.prime 701903,
  Step.gap 701922 701951 350963 701926 [(11897, 701923, 29)],
  Step.prime 701951, Step.prime 701969,
  Step.gap 701978 702007 350989 701978 [(233993, 701979, 1)],
  Step.prime 702007, Step.prime 702017,
  Step.gap 702038 702067 351023 702046 [(17123, 702043, 20)],
  Step.prime 702067, Step.prime 702077, Step.prime 702101, Step.prime 702127,
  Step.prime 702139,
  Step.gap 702144 702173 351079 702158 [(78017, 702153, 4)],
  Step.prime 702173, Step.prime 702199, Step.prime 702211, Step.prime 702239,
  Step.prime 702257, Step.prime 702283, Step.prime 702311, Step.prime 702337,
  Step.prime 702353, Step.prime 702379, Step.prime 702407, Step.prime 702433,
  Step.prime 702451, Step.prime 702469, Step.prime 702497, Step.prime 702523,
  Step.prime 702551, Step.prime 702557,
  Step.gap 702558 702587 351293 702586 [(234193, 702579, 1)],
  Step.prime 702587, Step.prime 702613, Step.prime 702623,
  Step.gap 702642 702671 234217 702651 [(175663, 702652, 1), (175663, 702652, 2)],
  Step.prime 702671, Step.prime 702683, Step.prime 702707, Step.prime 702733,
  Step.prime 702743,
  Step.gap 702744 702773 351383 702766 [(140551, 702755, 2)],
  Step.prime 702773, Step.prime 702787, Step.prime 702809, Step.prime 702827,
  Step.prime 702853, Step.prime 702881, Step.prime 702893, Step.prime 702913,
  Step.prime 702937,
  Step.gap 702954 702983 351479 702958 [(234319, 702957, 1)],
  Step.prime 702983, Step.prime 702991, Step.prime 703013, Step.prime 703039,
  Step.gap 703052 703081 351529 703058 [(140611, 703055, 2)],
  Step.prime 703081,
  Step.gap 703088 703117 351551 703102 [(78121, 703089, 4)],
  Step.prime 703117, Step.prime 703141, Step.prime 703169, Step.prime 703193,
  Step.prime 703217, Step.prime 703243, Step.prime 703267, Step.prime 703277,
  Step.prime 703301
]

private lemma cert_chunk1 : checkChunk 701579 chunk1 703301 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 703327, Step.prime 703349, Step.prime 703357, Step.prime 703379,
  Step.prime 703393, Step.prime 703411,
  Step.gap 703412 703441 351707 703414 [(234473, 703419, 1)],
  Step.prime 703441, Step.prime 703463, Step.prime 703489, Step.prime 703499,
  Step.gap 703502 703531 351763 703526 [(100501, 703507, 3)],
  Step.prime 703531, Step.prime 703559, Step.prime 703561,
  Step.gap 703588 703631 175897 703588 [(1949, 703589, 90), (1949, 703589, 180), (1949, 703589, 270)],
  Step.gap 703602 703631 351803 703606 [(234539, 703617, 1)],
  Step.prime 703631, Step.prime 703657, Step.prime 703679, Step.prime 703699,
  Step.prime 703721, Step.prime 703733, Step.prime 703753, Step.prime 703763,
  Step.prime 703789,
  Step.gap 703790 703819 234599 703797 [(175949, 703796, 1), (175949, 703796, 2)],
  Step.prime 703819, Step.prime 703837, Step.prime 703861, Step.prime 703883,
  Step.prime 703907,
  Step.gap 703914 703943 351959 703918 [(37049, 703931, 9)],
  Step.prime 703943, Step.prime 703957, Step.prime 703981, Step.prime 704009,
  Step.prime 704029,
  Step.gap 704030 704059 352021 704042 [(234683, 704049, 1)],
  Step.prime 704059, Step.prime 704087, Step.prime 704111, Step.prime 704131,
  Step.prime 704153, Step.prime 704177, Step.prime 704189, Step.prime 704213,
  Step.prime 704233, Step.prime 704251, Step.prime 704279, Step.prime 704303,
  Step.prime 704321,
  Step.gap 704328 704357 234781 704343 [(176087, 704348, 1), (176087, 704348, 2)],
  Step.prime 704357,
  Step.gap 704364 704393 352193 704386 [(234791, 704373, 1)],
  Step.prime 704393, Step.prime 704419, Step.prime 704447, Step.prime 704461,
  Step.prime 704477,
  Step.gap 704478 704507 352249 704498 [(234833, 704499, 1)],
  Step.prime 704507, Step.prime 704527, Step.prime 704551, Step.prime 704579,
  Step.prime 704603, Step.prime 704617,
  Step.gap 704618 704647 352309 704618 [(140929, 704645, 2)],
  Step.prime 704647, Step.prime 704663, Step.prime 704687, Step.prime 704713,
  Step.prime 704731, Step.prime 704747, Step.prime 704771, Step.prime 704797,
  Step.prime 704819, Step.prime 704839, Step.prime 704867,
  Step.gap 704868 704897 352441 704882 [(234961, 704883, 1)],
  Step.prime 704897,
  Step.gap 704900 704929 352463 704926 [(234967, 704901, 1)],
  Step.prime 704929
]

private lemma cert_chunk2 : checkChunk 703301 chunk2 704929 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 704947,
  Step.gap 704954 704983 352483 704966 [(234989, 704967, 1)],
  Step.prime 704983, Step.prime 705011, Step.prime 705031, Step.prime 705053,
  Step.prime 705079, Step.prime 705097, Step.prime 705119, Step.prime 705137,
  Step.prime 705163, Step.prime 705191, Step.prime 705209,
  Step.gap 705218 705247 352619 705238 [(100747, 705229, 3)],
  Step.prime 705247, Step.prime 705269, Step.prime 705293, Step.prime 705317,
  Step.gap 705342 705389 10687 705342 [(3121, 705346, 3), (3121, 705346, 6), (3121, 705346, 10), (3121, 705346, 13), (3121, 705346, 17), (3121, 705346, 20), (3121, 705346, 23), (3121, 705346, 27), (3121, 705346, 30), (3121, 705346, 34), (3121, 705346, 37), (3121, 705346, 41), (3121, 705346, 44), (3121, 705346, 47), (3121, 705346, 51), (3121, 705346, 54), (3121, 705346, 58), (3121, 705346, 61), (3121, 705346, 65), (3121, 705346, 68), (3121, 705346, 71), (3121, 705346, 75), (3121, 705346, 78), (3121, 705346, 82), (3121, 705346, 85), (3121, 705346, 89), (3121, 705346, 92), (3121, 705346, 95), (3121, 705346, 99), (3121, 705346, 102), (3121, 705346, 106), (3121, 705346, 109), (797, 705345, 442), (3121, 705346, 116), (3121, 705346, 119), (3121, 705346, 123), (3121, 705346, 126), (3121, 705346, 130), (3121, 705346, 133), (3121, 705346, 136), (3121, 705346, 140), (3121, 705346, 143), (3121, 705346, 147), (3121, 705346, 150), (3121, 705346, 154), (3121, 705346, 157), (3121, 705346, 160), (3121, 705346, 164), (3121, 705346, 167), (3121, 705346, 171), (3121, 705346, 174), (3121, 705346, 178), (3121, 705346, 181), (3121, 705346, 184), (3121, 705346, 188), (3121, 705346, 191), (3121, 705346, 195), (3121, 705346, 198), (3121, 705346, 202), (3121, 705346, 205), (3121, 705346, 208), (3121, 705346, 212), (3121, 705346, 215), (3121, 705346, 219), (3121, 705346, 222)],
  Step.gap 705360 705389 141073 705365 [(50383, 705362, 2), (50383, 705362, 5), (50383, 705362, 8), (50383, 705362, 11)],
  Step.prime 705389, Step.prime 705409, Step.prime 705437, Step.prime 705461,
  Step.gap 705462 705491 352741 705482 [(235159, 705477, 1)],
  Step.prime 705491, Step.prime 705499, Step.prime 705521, Step.prime 705533,
  Step.prime 705559,
  Step.gap 705582 705613 39199 705582 [(8501, 705583, 4), (8501, 705583, 9), (8501, 705583, 13), (8501, 705583, 18), (8501, 705583, 23), (8501, 705583, 27), (8501, 705583, 32), (8501, 705583, 36), (8501, 705583, 41), (8501, 705583, 46), (8501, 705583, 50), (8501, 705583, 55), (8501, 705583, 59), (8501, 705583, 64), (8501, 705583, 69), (8501, 705583, 73), (8501, 705583, 78)],
  Step.gap 705584 705613 235199 705597 [(176401, 705604, 1), (176401, 705604, 2)],
  Step.prime 705613, Step.prime 705631, Step.prime 705643,
  Step.gap 705660 705689 352831 705662 [(64151, 705661, 5)],
  Step.prime 705689, Step.prime 705713, Step.prime 705737, Step.prime 705763,
  Step.prime 705787,
  Step.gap 705792 705821 352907 705814 [(141161, 705805, 2)],
  Step.prime 705821, Step.prime 705841, Step.prime 705863, Step.prime 705883,
  Step.prime 705899, Step.prime 705919, Step.prime 705937, Step.prime 705949,
  Step.prime 705973, Step.prime 706001, Step.prime 706019, Step.prime 706039,
  Step.prime 706067,
  Step.gap 706070 706099 353047 706094 [(64189, 706079, 5)],
  Step.prime 706099, Step.prime 706117, Step.prime 706141, Step.prime 706159,
  Step.prime 706183, Step.prime 706207, Step.prime 706229, Step.prime 706253,
  Step.prime 706267, Step.prime 706291, Step.prime 706313, Step.prime 706337,
  Step.prime 706357, Step.prime 706373,
  Step.gap 706374 706403 353201 706402 [(141277, 706385, 2)],
  Step.prime 706403, Step.prime 706427,
  Step.gap 706434 706463 235483 706449 [(176611, 706444, 1), (176611, 706444, 2)],
  Step.prime 706463, Step.prime 706487, Step.prime 706507, Step.prime 706523,
  Step.prime 706547, Step.prime 706561,
  Step.gap 706568 706597 353293 706586 [(235523, 706569, 1)],
  Step.prime 706597, Step.prime 706621, Step.prime 706633
]

private lemma cert_chunk3 : checkChunk 704929 chunk3 706633 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 706661, Step.prime 706679, Step.prime 706703, Step.prime 706729,
  Step.prime 706757, Step.prime 706763, Step.prime 706787, Step.prime 706801,
  Step.prime 706829, Step.prime 706847,
  Step.gap 706854 706883 353429 706858 [(235621, 706863, 1)],
  Step.prime 706883, Step.prime 706907, Step.prime 706921, Step.prime 706943,
  Step.prime 706961, Step.prime 706987, Step.prime 707011, Step.prime 707029,
  Step.prime 707053, Step.prime 707071, Step.prime 707099, Step.prime 707117,
  Step.prime 707143, Step.prime 707159, Step.prime 707177, Step.prime 707197,
  Step.prime 707219,
  Step.gap 707220 707249 353621 707242 [(235747, 707241, 1)],
  Step.prime 707249, Step.prime 707261, Step.prime 707279, Step.prime 707299,
  Step.prime 707321, Step.prime 707341, Step.prime 707359, Step.prime 707383,
  Step.prime 707407, Step.prime 707431, Step.prime 707459, Step.prime 707467,
  Step.gap 707472 707501 353747 707494 [(141499, 707495, 2)],
  Step.prime 707501, Step.prime 707527, Step.prime 707543, Step.prime 707563,
  Step.prime 707573,
  Step.gap 707598 707627 50543 707602 [(4507, 707599, 11), (4507, 707599, 22), (4507, 707599, 33), (4507, 707599, 44), (4507, 707599, 56), (4507, 707599, 67), (4507, 707599, 78), (4507, 707599, 89), (4507, 707599, 100), (4507, 707599, 112), (4507, 707599, 123), (4507, 707599, 134), (4507, 707599, 145)],
  Step.prime 707627, Step.prime 707653, Step.prime 707677, Step.prime 707689,
  Step.prime 707717, Step.prime 707723, Step.prime 707747, Step.prime 707767,
  Step.prime 707789, Step.prime 707813, Step.prime 707831, Step.prime 707857,
  Step.prime 707873, Step.prime 707887, Step.prime 707911, Step.prime 707939,
  Step.prime 707957, Step.prime 707983, Step.prime 708011, Step.prime 708031,
  Step.prime 708053, Step.prime 708061,
  Step.gap 708062 708091 354043 708086 [(236021, 708063, 1)],
  Step.prime 708091, Step.prime 708119, Step.prime 708139, Step.prime 708163,
  Step.prime 708179, Step.prime 708199, Step.prime 708223, Step.prime 708251,
  Step.prime 708269, Step.prime 708293, Step.prime 708311, Step.prime 708329,
  Step.prime 708353
]

private lemma cert_chunk4 : checkChunk 706633 chunk4 708353 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 708371,
  Step.gap 708374 708403 236129 708387 [(141679, 708395, 1), (141679, 708395, 3)],
  Step.prime 708403,
  Step.gap 708408 708437 354209 708418 [(236143, 708429, 1)],
  Step.prime 708437, Step.prime 708457, Step.prime 708481, Step.prime 708497,
  Step.prime 708517, Step.prime 708527,
  Step.gap 708530 708559 354271 708542 [(141709, 708545, 2)],
  Step.prime 708559, Step.prime 708583, Step.prime 708601,
  Step.gap 708612 708641 354313 708626 [(236209, 708627, 1)],
  Step.prime 708641, Step.prime 708667, Step.prime 708689, Step.prime 708703,
  Step.gap 708704 708733 354353 708706 [(54517, 708721, 6)],
  Step.prime 708733, Step.prime 708751,
  Step.gap 708774 708803 50627 708778 [(28351, 708775, 1), (28351, 708775, 3), (28351, 708775, 5), (28351, 708775, 7), (28351, 708775, 8), (28351, 708775, 10), (28351, 708775, 12), (28351, 708775, 14), (28351, 708775, 16), (28351, 708775, 17), (28351, 708775, 19), (28351, 708775, 21), (28351, 708775, 23)],
  Step.prime 708803, Step.prime 708823, Step.prime 708839, Step.prime 708859,
  Step.gap 708864 708893 354443 708886 [(236293, 708879, 1)],
  Step.prime 708893, Step.prime 708913, Step.prime 708937, Step.prime 708959,
  Step.prime 708979, Step.prime 708997,
  Step.gap 709014 709043 236339 709017 [(141803, 709015, 1), (141803, 709015, 3)],
  Step.prime 709043, Step.prime 709057,
  Step.gap 709068 709097 354539 709078 [(78787, 709083, 4)],
  Step.prime 709097, Step.prime 709123, Step.prime 709151, Step.prime 709157,
  Step.gap 709172 709201 354587 709174 [(78797, 709173, 4)],
  Step.prime 709201, Step.prime 709217, Step.prime 709237,
  Step.gap 709242 709271 141853 709265 [(118211, 709266, 1), (118211, 709266, 2), (118211, 709266, 3), (118211, 709266, 4)],
  Step.prime 709271, Step.prime 709283, Step.prime 709307, Step.prime 709321,
  Step.prime 709349, Step.prime 709351,
  Step.gap 709352 709381 354689 709378 [(141871, 709355, 2)],
  Step.prime 709381, Step.prime 709409, Step.prime 709433, Step.prime 709453,
  Step.prime 709469,
  Step.gap 709478 709507 354743 709486 [(64499, 709489, 5)],
  Step.prime 709507, Step.prime 709531, Step.prime 709547, Step.prime 709561,
  Step.prime 709589, Step.prime 709609,
  Step.gap 709620 709649 177409 709636 [(118273, 709638, 1), (47309, 709635, 7), (118273, 709638, 4)],
  Step.prime 709649, Step.prime 709673, Step.prime 709693, Step.prime 709703,
  Step.prime 709729, Step.prime 709741, Step.prime 709769, Step.prime 709789,
  Step.prime 709817, Step.prime 709843, Step.prime 709871, Step.prime 709879,
  Step.prime 709901, Step.prime 709927,
  Step.gap 709928 709957 354973 709946 [(141991, 709955, 2)],
  Step.prime 709957
]

private lemma cert_chunk5 : checkChunk 708353 chunk5 709957 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 709981, Step.prime 710009, Step.prime 710027, Step.prime 710053,
  Step.prime 710081, Step.prime 710089,
  Step.gap 710090 710119 355057 710114 [(236701, 710103, 1)],
  Step.prime 710119,
  Step.gap 710146 710189 355073 710146 [(13399, 710147, 26)],
  Step.gap 710160 710189 355087 710174 [(236723, 710169, 1)],
  Step.prime 710189, Step.prime 710207, Step.prime 710221,
  Step.gap 710228 710257 236749 710247 [(142049, 710245, 1), (142049, 710245, 3)],
  Step.prime 710257, Step.prime 710273, Step.prime 710299, Step.prime 710327,
  Step.prime 710351, Step.prime 710377, Step.prime 710399,
  Step.gap 710412 710441 355211 710422 [(236807, 710421, 1)],
  Step.prime 710441, Step.prime 710459, Step.prime 710483, Step.prime 710503,
  Step.prime 710531, Step.prime 710557, Step.prime 710573, Step.prime 710599,
  Step.prime 710627, Step.prime 710641, Step.prime 710663, Step.prime 710683,
  Step.prime 710693, Step.prime 710713,
  Step.gap 710741 710777 118457 710742 [(1619, 710741, 73), (1619, 710741, 146), (1619, 710741, 219), (1619, 710741, 292), (1619, 710741, 365)],
  Step.gap 710748 710777 355379 710758 [(236917, 710751, 1)],
  Step.prime 710777, Step.prime 710791, Step.prime 710813, Step.prime 710839,
  Step.prime 710867, Step.prime 710887, Step.prime 710911, Step.prime 710933,
  Step.prime 710959, Step.prime 710987, Step.prime 711001, Step.prime 711023,
  Step.prime 711049,
  Step.gap 711060 711089 101581 711067 [(88883, 711064, 1), (88883, 711064, 2), (88883, 711064, 3), (88883, 711064, 4), (88883, 711064, 5), (88883, 711064, 6)],
  Step.prime 711089, Step.prime 711097, Step.prime 711121, Step.prime 711143,
  Step.prime 711163, Step.prime 711187, Step.prime 711209, Step.prime 711223,
  Step.gap 711230 711259 177811 711244 [(22943, 711233, 7), (22943, 711233, 15), (22943, 711233, 23)],
  Step.prime 711259, Step.prime 711287, Step.prime 711307, Step.prime 711329,
  Step.prime 711353, Step.prime 711371, Step.prime 711397, Step.prime 711409,
  Step.prime 711437, Step.prime 711463, Step.prime 711479, Step.prime 711499,
  Step.prime 711523, Step.prime 711539, Step.prime 711563, Step.prime 711589,
  Step.prime 711617, Step.prime 711629, Step.prime 711653, Step.prime 711679,
  Step.prime 711707, Step.prime 711731, Step.prime 711757
]

private lemma cert_chunk6 : checkChunk 709957 chunk6 711757 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 711764 711793 355891 711782 [(237257, 711771, 1)],
  Step.prime 711793, Step.prime 711817, Step.prime 711839, Step.prime 711859,
  Step.prime 711877, Step.prime 711899, Step.prime 711923, Step.prime 711947,
  Step.prime 711973, Step.prime 711983, Step.prime 712007, Step.prime 712021,
  Step.gap 712022 712051 356023 712046 [(237343, 712029, 1)],
  Step.prime 712051, Step.prime 712067, Step.prime 712093, Step.prime 712121,
  Step.prime 712133, Step.prime 712157, Step.prime 712183, Step.prime 712199,
  Step.prime 712219, Step.prime 712237,
  Step.gap 712250 712279 356129 712258 [(142453, 712265, 2)],
  Step.prime 712279, Step.prime 712303, Step.prime 712331, Step.prime 712357,
  Step.gap 712380 712409 33923 712383 [(32381, 712382, 1), (32381, 712382, 2), (32381, 712382, 3), (32381, 712382, 4), (32381, 712382, 5), (32381, 712382, 6), (32381, 712382, 7), (32381, 712382, 8), (32381, 712382, 9), (32381, 712382, 10), (32381, 712382, 11), (32381, 712382, 12), (32381, 712382, 13), (32381, 712382, 14), (32381, 712382, 15), (32381, 712382, 16), (32381, 712382, 17), (32381, 712382, 18), (32381, 712382, 19), (32381, 712382, 20)],
  Step.prime 712409, Step.prime 712433, Step.prime 712447,
  Step.gap 712448 712477 237487 712461 [(178117, 712468, 1), (178117, 712468, 2)],
  Step.prime 712477, Step.prime 712499, Step.prime 712511, Step.prime 712531,
  Step.gap 712532 712561 118757 712542 [(89069, 712552, 1), (89069, 712552, 2), (33931, 712551, 10), (89069, 712552, 5), (89069, 712552, 6)],
  Step.prime 712561, Step.prime 712573, Step.prime 712601, Step.prime 712603,
  Step.prime 712631, Step.prime 712651, Step.prime 712669, Step.prime 712697,
  Step.prime 712717, Step.prime 712739,
  Step.gap 712752 712781 142553 712765 [(41927, 712759, 3), (41927, 712759, 6), (41927, 712759, 10), (41927, 712759, 13)],
  Step.prime 712781, Step.prime 712807, Step.prime 712819, Step.prime 712847,
  Step.gap 712854 712883 237619 712857 [(142573, 712865, 1), (142573, 712865, 3)],
  Step.prime 712883, Step.prime 712909, Step.prime 712927, Step.prime 712951,
  Step.prime 712973, Step.prime 712981,
  Step.gap 712992 713021 356501 713002 [(142601, 713005, 2)],
  Step.prime 713021, Step.prime 713039, Step.prime 713059, Step.prime 713077,
  Step.gap 713078 713107 356549 713098 [(237701, 713103, 1)],
  Step.prime 713107, Step.prime 713129, Step.prime 713149, Step.prime 713177,
  Step.prime 713191,
  Step.gap 713198 713227 237737 713211 [(178301, 713204, 1), (178301, 713204, 2)],
  Step.prime 713227, Step.prime 713243, Step.prime 713267, Step.prime 713287,
  Step.prime 713311, Step.prime 713329, Step.prime 713357, Step.prime 713381,
  Step.prime 713407, Step.prime 713417
]

private lemma cert_chunk7 : checkChunk 711757 chunk7 713417 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.gap 713438 713467 178361 713444 [(118907, 713442, 1), (47563, 713445, 7), (118907, 713442, 4)],
  Step.prime 713467, Step.prime 713491, Step.prime 713509, Step.prime 713533,
  Step.gap 713534 713563 237851 713553 [(142711, 713555, 1), (142711, 713555, 3)],
  Step.prime 713563, Step.prime 713569, Step.prime 713597, Step.prime 713611,
  Step.prime 713627, Step.prime 713653, Step.prime 713681,
  Step.gap 713708 713737 79301 713709 [(1579, 713708, 50), (1579, 713708, 100), (1579, 713708, 150), (1579, 713708, 200), (1579, 713708, 251), (1579, 713708, 301), (1579, 713708, 351), (1579, 713708, 401)],
  Step.prime 713737, Step.prime 713753, Step.prime 713771,
  Step.gap 713778 713807 356893 713786 [(237929, 713787, 1)],
  Step.prime 713807, Step.prime 713833, Step.prime 713861, Step.prime 713873,
  Step.prime 713891, Step.prime 713917, Step.prime 713941, Step.prime 713957,
  Step.prime 713981, Step.prime 713987,
  Step.gap 714000 714029 238001 714003 [(178501, 714004, 1), (178501, 714004, 2)],
  Step.prime 714029, Step.prime 714037, Step.prime 714061, Step.prime 714073,
  Step.gap 714078 714107 357047 714094 [(238031, 714093, 1)],
  Step.prime 714107, Step.prime 714113, Step.prime 714139, Step.prime 714163,
  Step.prime 714169,
  Step.gap 714170 714199 142837 714185 [(119033, 714198, 1), (119033, 714198, 2), (119033, 714198, 3), (119033, 714198, 4)],
  Step.prime 714199, Step.prime 714227, Step.prime 714247, Step.prime 714257,
  Step.prime 714283,
  Step.gap 714309 714341 238103 714309 [(2389, 714311, 99), (2389, 714311, 199)],
  Step.gap 714312 714341 357169 714338 [(238109, 714327, 1)],
  Step.prime 714341, Step.prime 714361, Step.prime 714377,
  Step.gap 714404 714443 178601 714404 [(4639, 714406, 38), (491, 714405, 727), (4639, 714406, 115)],
  Step.gap 714414 714443 357211 714422 [(238141, 714423, 1)],
  Step.prime 714443, Step.prime 714463, Step.prime 714487, Step.prime 714509,
  Step.prime 714529, Step.prime 714557, Step.prime 714577, Step.prime 714601,
  Step.prime 714619,
  Step.gap 714644 714673 25523 714644 [(21019, 714646, 1), (21019, 714646, 2), (21019, 714646, 3), (21019, 714646, 4), (21019, 714646, 6), (21019, 714646, 7), (21019, 714646, 8), (21019, 714646, 9), (21019, 714646, 10), (21019, 714646, 12), (21019, 714646, 13), (21019, 714646, 14), (21019, 714646, 15), (15881, 714645, 22), (21019, 714646, 18), (21019, 714646, 19), (21019, 714646, 20), (21019, 714646, 21), (21019, 714646, 23), (21019, 714646, 24), (21019, 714646, 25), (21019, 714646, 26), (21019, 714646, 27), (21019, 714646, 29), (21019, 714646, 30), (21019, 714646, 31), (21019, 714646, 32)],
  Step.prime 714673, Step.prime 714691, Step.prime 714719, Step.prime 714739,
  Step.prime 714751, Step.prime 714773, Step.prime 714797, Step.prime 714809,
  Step.prime 714827, Step.prime 714853, Step.prime 714881, Step.prime 714907,
  Step.prime 714919, Step.prime 714947, Step.prime 714971, Step.prime 714991,
  Step.prime 715019, Step.prime 715031, Step.prime 715049, Step.prime 715073,
  Step.prime 715087, Step.prime 715109
]

private lemma cert_chunk8 : checkChunk 713417 chunk8 715109 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 715123, Step.prime 715151, Step.prime 715171, Step.prime 715193,
  Step.gap 715194 715223 357611 715222 [(47681, 715215, 7)],
  Step.prime 715223, Step.prime 715249, Step.prime 715259,
  Step.gap 715260 715289 238423 715269 [(178819, 715276, 1), (178819, 715276, 2)],
  Step.prime 715289, Step.prime 715313, Step.prime 715339, Step.prime 715361,
  Step.prime 715373, Step.prime 715397, Step.prime 715423, Step.prime 715441,
  Step.prime 715457,
  Step.gap 715460 715489 357739 715478 [(143093, 715465, 2)],
  Step.prime 715489, Step.prime 715499, Step.prime 715523, Step.prime 715549,
  Step.prime 715577, Step.prime 715579,
  Step.gap 715584 715613 357793 715586 [(238531, 715593, 1)],
  Step.prime 715613, Step.prime 715639, Step.prime 715657, Step.prime 715681,
  Step.prime 715699, Step.prime 715727, Step.prime 715753, Step.prime 715777,
  Step.prime 715801, Step.prime 715823, Step.prime 715849, Step.prime 715877,
  Step.prime 715903, Step.prime 715927, Step.prime 715943, Step.prime 715969,
  Step.prime 715991, Step.prime 716003,
  Step.gap 716004 716033 238673 716019 [(89501, 716008, 2), (89501, 716008, 5)],
  Step.prime 716033,
  Step.gap 716034 716063 358031 716062 [(238681, 716043, 1)],
  Step.prime 716063, Step.prime 716087,
  Step.gap 716088 716117 358051 716102 [(238703, 716109, 1)],
  Step.prime 716117, Step.prime 716143, Step.prime 716171, Step.prime 716173,
  Step.gap 716198 716249 51157 716198 [(4421, 716202, 11), (4421, 716202, 23), (4421, 716202, 34), (4421, 716202, 46), (4421, 716202, 57), (4421, 716202, 69), (1973, 716199, 181), (4421, 716202, 92), (4421, 716202, 104), (4421, 716202, 115), (4421, 716202, 127), (4421, 716202, 138), (4421, 716202, 150)],
  Step.gap 716220 716249 65111 716221 [(42131, 716227, 1), (42131, 716227, 3), (42131, 716227, 4), (42131, 716227, 6), (42131, 716227, 7), (42131, 716227, 9), (42131, 716227, 10), (42131, 716227, 12), (42131, 716227, 13), (42131, 716227, 15)],
  Step.prime 716249, Step.prime 716257, Step.prime 716279, Step.prime 716299,
  Step.prime 716321,
  Step.gap 716322 716351 238781 716343 [(179083, 716332, 1), (179083, 716332, 2)],
  Step.prime 716351,
  Step.gap 716354 716383 358181 716362 [(238789, 716367, 1)],
  Step.prime 716383, Step.prime 716411, Step.prime 716413,
  Step.gap 716418 716447 358219 716438 [(143287, 716435, 2)],
  Step.prime 716447, Step.prime 716459, Step.prime 716483, Step.prime 716501,
  Step.gap 716502 716531 238841 716523 [(102359, 716513, 2), (102359, 716513, 4)],
  Step.prime 716531, Step.prime 716549, Step.prime 716563, Step.prime 716591,
  Step.gap 716592 716621 358301 716602 [(65147, 716617, 5)],
  Step.prime 716621, Step.prime 716633, Step.prime 716659, Step.prime 716687,
  Step.prime 716713, Step.prime 716741
]

private lemma cert_chunk9 : checkChunk 715109 chunk9 716741 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 716747,
  Step.gap 716754 716783 238921 716763 [(89597, 716776, 2), (89597, 716776, 5)],
  Step.prime 716783, Step.prime 716809, Step.prime 716827,
  Step.gap 716828 716857 358427 716854 [(238949, 716847, 1)],
  Step.prime 716857, Step.prime 716869, Step.prime 716897, Step.prime 716917,
  Step.prime 716929, Step.prime 716953, Step.prime 716981, Step.prime 717001,
  Step.prime 717011,
  Step.gap 717018 717047 119503 717018 [(102433, 717031, 1), (102433, 717031, 2), (102433, 717031, 3), (102433, 717031, 4), (102433, 717031, 5)],
  Step.prime 717047,
  Step.gap 717060 717089 358531 717062 [(239023, 717069, 1)],
  Step.prime 717089, Step.prime 717113, Step.prime 717139, Step.prime 717161,
  Step.gap 717162 717191 358591 717182 [(79687, 717183, 4)],
  Step.prime 717191,
  Step.gap 717200 717229 358607 717214 [(239069, 717207, 1)],
  Step.prime 717229,
  Step.gap 717230 717259 239081 717243 [(89657, 717256, 2), (89657, 717256, 5)],
  Step.prime 717259, Step.prime 717271, Step.prime 717293, Step.prime 717317,
  Step.prime 717341,
  Step.gap 717367 717397 102481 717367 [(89671, 717368, 1), (89671, 717368, 2), (89671, 717368, 3), (89671, 717368, 4), (89671, 717368, 5), (89671, 717368, 6)],
  Step.gap 717368 717397 358697 717394 [(143477, 717385, 2)],
  Step.prime 717397, Step.prime 717419, Step.prime 717443, Step.prime 717463,
  Step.prime 717491, Step.prime 717511, Step.prime 717539, Step.prime 717559,
  Step.prime 717581, Step.prime 717593,
  Step.gap 717602 717631 358811 717622 [(239201, 717603, 1)],
  Step.prime 717631, Step.prime 717659, Step.prime 717683, Step.prime 717697,
  Step.prime 717719,
  Step.gap 717722 717751 358867 717734 [(239243, 717729, 1)],
  Step.prime 717751,
  Step.gap 717768 717797 102539 717773 [(71777, 717770, 1), (71777, 717770, 2), (71777, 717770, 4), (71777, 717770, 5), (71777, 717770, 7), (71777, 717770, 8)],
  Step.prime 717797, Step.prime 717817, Step.prime 717841, Step.prime 717851,
  Step.gap 717854 717883 358931 717862 [(239287, 717861, 1)],
  Step.prime 717883, Step.prime 717887,
  Step.gap 717888 717917 358951 717902 [(239297, 717891, 1)],
  Step.prime 717917, Step.prime 717923,
  Step.gap 717938 717967 358973 717946 [(102563, 717941, 3)],
  Step.prime 717967, Step.prime 717989, Step.prime 718007,
  Step.gap 718014 718043 359017 718034 [(47869, 718035, 7)],
  Step.prime 718043, Step.prime 718051,
  Step.gap 718058 718087 239357 718071 [(179519, 718076, 1), (179519, 718076, 2)],
  Step.prime 718087, Step.prime 718093, Step.prime 718121, Step.prime 718139,
  Step.prime 718163, Step.prime 718187,
  Step.gap 718212 718241 47881 718215 [(5441, 718212, 8), (5441, 718212, 17), (5441, 718212, 26), (5441, 718212, 35), (5281, 718216, 45), (5441, 718212, 52), (5441, 718212, 61), (5441, 718212, 70), (5441, 718212, 79), (5281, 718216, 90), (5441, 718212, 96), (5441, 718212, 105), (5441, 718212, 114), (5441, 718212, 123)],
  Step.prime 718241, Step.prime 718259, Step.prime 718271,
  Step.gap 718274 718303 359147 718294 [(239431, 718293, 1)],
  Step.prime 718303
]

private lemma cert_chunk10 : checkChunk 716741 chunk10 718303 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 718331, Step.prime 718357, Step.prime 718381, Step.prime 718391,
  Step.prime 718411, Step.prime 718433, Step.prime 718457, Step.prime 718463,
  Step.gap 718464 718493 359243 718486 [(239489, 718467, 1)],
  Step.prime 718493, Step.prime 718513, Step.prime 718541, Step.prime 718559,
  Step.prime 718579, Step.prime 718603, Step.prime 718621, Step.prime 718633,
  Step.prime 718661,
  Step.gap 718662 718691 239557 718671 [(179671, 718684, 1), (179671, 718684, 2)],
  Step.prime 718691, Step.prime 718717, Step.prime 718741, Step.prime 718759,
  Step.gap 718772 718801 359389 718778 [(55291, 718783, 6)],
  Step.prime 718801, Step.prime 718813, Step.prime 718841, Step.prime 718847,
  Step.prime 718871, Step.prime 718897, Step.prime 718919, Step.prime 718943,
  Step.gap 718944 718973 359483 718966 [(143791, 718955, 2)],
  Step.prime 718973, Step.prime 718999, Step.prime 719027, Step.prime 719041,
  Step.prime 719063, Step.prime 719071,
  Step.gap 719072 719101 359549 719098 [(239699, 719097, 1)],
  Step.prime 719101, Step.prime 719119, Step.prime 719143, Step.prime 719167,
  Step.prime 719189, Step.prime 719203, Step.prime 719227, Step.prime 719239,
  Step.prime 719267, Step.prime 719281, Step.prime 719297,
  Step.gap 719304 719333 359663 719326 [(65393, 719323, 5)],
  Step.prime 719333, Step.prime 719353, Step.prime 719377, Step.prime 719393,
  Step.prime 719419, Step.prime 719447,
  Step.gap 719454 719483 359731 719462 [(55343, 719459, 6)],
  Step.prime 719483, Step.prime 719503,
  Step.gap 719504 719533 359761 719522 [(239843, 719529, 1)],
  Step.prime 719533, Step.prime 719557, Step.prime 719573, Step.prime 719599,
  Step.gap 719604 719633 239873 719619 [(179903, 719612, 1), (179903, 719612, 2)],
  Step.prime 719633, Step.prime 719659, Step.prime 719683, Step.prime 719699,
  Step.prime 719723, Step.prime 719749, Step.prime 719773, Step.prime 719801,
  Step.prime 719821, Step.prime 719839,
  Step.gap 719864 719893 89983 719864 [(51419, 719866, 1), (51419, 719866, 3), (51419, 719866, 5), (941, 719865, 382), (51419, 719866, 8), (51419, 719866, 10), (51419, 719866, 12)],
  Step.prime 719893, Step.prime 719911,
  Step.gap 719912 719941 239977 719931 [(179981, 719924, 1), (179981, 719924, 2)],
  Step.prime 719941, Step.prime 719959, Step.prime 719981
]

private lemma cert_chunk11 : checkChunk 718303 chunk11 719981 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 720007, Step.prime 720023,
  Step.gap 720024 720053 360023 720046 [(240017, 720051, 1)],
  Step.prime 720053, Step.prime 720059,
  Step.gap 720060 720089 360037 720074 [(144013, 720065, 2)],
  Step.prime 720089, Step.prime 720101, Step.prime 720127, Step.prime 720151,
  Step.prime 720179, Step.prime 720197, Step.prime 720221, Step.prime 720241,
  Step.prime 720257, Step.prime 720283, Step.prime 720311, Step.prime 720319,
  Step.gap 720330 720359 360169 720338 [(240113, 720339, 1)],
  Step.prime 720359, Step.prime 720373, Step.prime 720397, Step.prime 720413,
  Step.prime 720439,
  Step.gap 720452 720481 360233 720466 [(240151, 720453, 1)],
  Step.prime 720481, Step.prime 720497,
  Step.gap 720498 720527 360257 720514 [(240173, 720519, 1)],
  Step.prime 720527, Step.prime 720547, Step.prime 720571,
  Step.gap 720578 720607 360293 720586 [(240197, 720591, 1)],
  Step.prime 720607, Step.prime 720619,
  Step.gap 720624 720653 360323 720646 [(240209, 720627, 1)],
  Step.prime 720653, Step.prime 720677, Step.prime 720703,
  Step.gap 720714 720743 180181 720724 [(120121, 720726, 1), (65521, 720731, 5), (120121, 720726, 4)],
  Step.prime 720743, Step.prime 720767, Step.prime 720793,
  Step.gap 720800 720829 360407 720814 [(240271, 720813, 1)],
  Step.prime 720829, Step.prime 720857, Step.prime 720877, Step.prime 720901,
  Step.prime 720913, Step.prime 720931, Step.prime 720947, Step.prime 720971,
  Step.prime 720997, Step.prime 721013, Step.prime 721037, Step.prime 721057,
  Step.prime 721079, Step.prime 721087, Step.prime 721111, Step.prime 721139,
  Step.prime 721163, Step.prime 721181, Step.prime 721207, Step.prime 721229,
  Step.prime 721243, Step.prime 721267, Step.prime 721291, Step.prime 721319,
  Step.prime 721337, Step.prime 721363, Step.prime 721387, Step.prime 721397,
  Step.gap 721410 721439 240473 721419 [(15683, 721418, 15), (15683, 721418, 30)],
  Step.prime 721439, Step.prime 721451,
  Step.gap 721452 721481 240491 721473 [(103067, 721469, 2), (103067, 721469, 4)],
  Step.prime 721481, Step.prime 721499,
  Step.gap 721500 721529 240509 721527 [(180379, 721516, 1), (180379, 721516, 2)],
  Step.prime 721529, Step.prime 721547, Step.prime 721571, Step.prime 721597,
  Step.prime 721621
]

private lemma cert_chunk12 : checkChunk 719981 chunk12 721621 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 721631,
  Step.gap 721632 721661 360827 721654 [(240551, 721653, 1)],
  Step.prime 721661, Step.prime 721687, Step.prime 721709, Step.prime 721733,
  Step.prime 721739,
  Step.gap 721754 721783 240589 721767 [(19507, 721759, 12), (19507, 721759, 24)],
  Step.prime 721783, Step.prime 721793,
  Step.gap 721814 721843 360907 721814 [(240607, 721821, 1)],
  Step.prime 721843, Step.prime 721859, Step.prime 721883, Step.prime 721909,
  Step.prime 721921,
  Step.gap 721922 721951 360973 721946 [(240641, 721923, 1)],
  Step.prime 721951, Step.prime 721979, Step.prime 721997, Step.prime 722023,
  Step.prime 722047, Step.prime 722069, Step.prime 722093, Step.prime 722119,
  Step.prime 722147, Step.prime 722173,
  Step.gap 722184 722213 361093 722186 [(240733, 722199, 1)],
  Step.prime 722213, Step.prime 722237, Step.prime 722257, Step.prime 722273,
  Step.prime 722299, Step.prime 722321, Step.prime 722341, Step.prime 722369,
  Step.prime 722389, Step.prime 722417, Step.prime 722431, Step.prime 722459,
  Step.prime 722479, Step.prime 722489, Step.prime 722509, Step.prime 722537,
  Step.prime 722563, Step.prime 722581, Step.prime 722599, Step.prime 722611,
  Step.prime 722639, Step.prime 722663, Step.prime 722669,
  Step.gap 722684 722713 361349 722698 [(240899, 722697, 1)],
  Step.prime 722713, Step.prime 722737, Step.prime 722749,
  Step.gap 722754 722783 72277 722770 [(65707, 722777, 1), (65707, 722777, 2), (65707, 722777, 3), (65707, 722777, 4), (65707, 722777, 5), (65707, 722777, 6), (65707, 722777, 7), (65707, 722777, 8), (65707, 722777, 9)],
  Step.prime 722783, Step.prime 722807, Step.prime 722833, Step.prime 722849,
  Step.gap 722852 722881 361433 722866 [(240959, 722877, 1)],
  Step.prime 722881, Step.prime 722903, Step.prime 722921, Step.prime 722933,
  Step.gap 722934 722963 361481 722962 [(144589, 722945, 2)],
  Step.prime 722963, Step.prime 722983,
  Step.gap 723000 723029 180751 723004 [(38053, 723007, 4), (38053, 723007, 9), (38053, 723007, 14)],
  Step.prime 723029, Step.prime 723053, Step.prime 723071, Step.prime 723089,
  Step.prime 723113, Step.prime 723133, Step.prime 723161, Step.prime 723181,
  Step.prime 723209, Step.prime 723227,
  Step.gap 723228 723257 241079 723237 [(180811, 723244, 1), (180811, 723244, 2)],
  Step.prime 723257, Step.prime 723271, Step.prime 723293, Step.prime 723319
]

private lemma cert_chunk13 : checkChunk 721621 chunk13 723319 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 723337, Step.prime 723361, Step.prime 723379, Step.prime 723407,
  Step.prime 723421, Step.prime 723439, Step.prime 723467, Step.prime 723493,
  Step.gap 723500 723529 241169 723507 [(144701, 723505, 1), (144701, 723505, 3)],
  Step.prime 723529, Step.prime 723553, Step.prime 723563, Step.prime 723589,
  Step.prime 723617, Step.prime 723623,
  Step.gap 723632 723661 120607 723642 [(24953, 723637, 4), (24953, 723637, 9), (24953, 723637, 14), (24953, 723637, 19), (24953, 723637, 24)],
  Step.prime 723661,
  Step.gap 723688 723721 12923 723688 [(1129, 723689, 11), (1129, 723689, 22), (1129, 723689, 34), (1129, 723689, 45), (1129, 723689, 57), (1129, 723689, 68), (1129, 723689, 80), (1129, 723689, 91), (641, 723689, 181), (1129, 723689, 114), (1129, 723689, 125), (1129, 723689, 137), (1129, 723689, 148), (1129, 723689, 160), (1129, 723689, 171), (1129, 723689, 183), (1129, 723689, 194), (641, 723689, 362), (1129, 723689, 217), (1129, 723689, 228), (1129, 723689, 240), (1129, 723689, 251), (1129, 723689, 263), (1129, 723689, 274), (1129, 723689, 286), (1129, 723689, 297), (1129, 723689, 309), (1129, 723689, 320), (1129, 723689, 331), (1129, 723689, 343), (1129, 723689, 354), (1129, 723689, 366), (1129, 723689, 377), (1129, 723689, 389), (1129, 723689, 400), (1129, 723689, 412), (1129, 723689, 423), (641, 723689, 766), (1129, 723689, 446), (1129, 723689, 457), (1129, 723689, 469), (1129, 723689, 480), (1129, 723689, 492), (1129, 723689, 503), (1129, 723689, 515), (1129, 723689, 526), (641, 723689, 947), (1129, 723689, 549), (1129, 723689, 560), (1129, 723689, 572), (1129, 723689, 583), (1129, 723689, 595), (1129, 723689, 606), (1129, 723689, 618), (1129, 723689, 629)],
  Step.gap 723692 723721 120619 723714 [(103387, 723709, 1), (103387, 723709, 2), (103387, 723709, 3), (103387, 723709, 4), (103387, 723709, 5)],
  Step.prime 723721, Step.prime 723739, Step.prime 723761,
  Step.gap 723762 723791 241261 723783 [(144757, 723785, 1), (144757, 723785, 3)],
  Step.prime 723791, Step.prime 723803, Step.prime 723829, Step.prime 723857,
  Step.prime 723859,
  Step.gap 723864 723893 361943 723886 [(241291, 723873, 1)],
  Step.prime 723893, Step.prime 723917, Step.prime 723923, Step.prime 723949,
  Step.prime 723977, Step.prime 724001, Step.prime 724021,
  Step.gap 724047 724079 14197 724047 [(1609, 724050, 8), (1609, 724050, 17), (1609, 724050, 26), (1609, 724050, 35), (1609, 724050, 44), (1609, 724050, 52), (1609, 724050, 61), (1609, 724050, 70), (1609, 724050, 79), (1609, 724050, 88), (1609, 724050, 97), (1609, 724050, 105), (1609, 724050, 114), (1609, 724050, 123), (1609, 724050, 132), (1609, 724050, 141), (1451, 724049, 166), (1609, 724050, 158), (1609, 724050, 167), (1609, 724050, 176), (1609, 724050, 185), (1609, 724050, 194), (1609, 724050, 202), (1609, 724050, 211), (1609, 724050, 220), (1609, 724050, 229), (1609, 724050, 238), (1609, 724050, 247), (1609, 724050, 255), (1609, 724050, 264), (1609, 724050, 273), (1609, 724050, 282), (1609, 724050, 291), (1451, 724049, 332), (1609, 724050, 308), (1609, 724050, 317), (1609, 724050, 326), (1609, 724050, 335), (1609, 724050, 344), (1609, 724050, 352), (1609, 724050, 361), (1609, 724050, 370), (1609, 724050, 379), (1609, 724050, 388), (1609, 724050, 397), (1609, 724050, 405), (1609, 724050, 414), (1609, 724050, 423), (1609, 724050, 432), (1609, 724050, 441)],
  Step.gap 724050 724079 362027 724054 [(55697, 724061, 6)],
  Step.prime 724079, Step.prime 724099, Step.prime 724123,
  Step.gap 724124 724153 362069 724138 [(144829, 724145, 2)],
  Step.prime 724153,
  Step.gap 724158 724187 362081 724162 [(241393, 724179, 1)],
  Step.prime 724187, Step.prime 724211, Step.prime 724219,
  Step.gap 724230 724259 181061 724244 [(144847, 724235, 1), (144847, 724235, 2), (144847, 724235, 3)],
  Step.prime 724259, Step.prime 724277, Step.prime 724303, Step.prime 724331,
  Step.gap 724359 724393 241453 724359 [(199, 724360, 1213), (199, 724360, 2426)],
  Step.gap 724364 724393 362191 724382 [(103483, 724381, 3)],
  Step.prime 724393, Step.prime 724403,
  Step.gap 724404 724433 362213 724426 [(241469, 724407, 1)],
  Step.prime 724433, Step.prime 724459, Step.prime 724487, Step.prime 724513,
  Step.prime 724531, Step.prime 724553, Step.prime 724573, Step.prime 724601,
  Step.prime 724627, Step.prime 724651,
  Step.gap 724678 724721 362339 724678 [(887, 724679, 408)],
  Step.gap 724692 724721 362353 724706 [(241567, 724701, 1)],
  Step.prime 724721, Step.prime 724747, Step.prime 724769, Step.prime 724783,
  Step.prime 724807, Step.prime 724813, Step.prime 724837, Step.prime 724853,
  Step.prime 724879, Step.prime 724903,
  Step.gap 724910 724939 362459 724918 [(241643, 724929, 1)],
  Step.prime 724939, Step.prime 724967, Step.prime 724993, Step.prime 725009
]

private lemma cert_chunk14 : checkChunk 723319 chunk14 725000 = true := by
  decide +kernel

private lemma erdos_677_m_700000_to_724999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 700000 ≤ m → m < 725000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 701579
  · exact checkChunk_sound chunk0 700000 701579 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 703301
    · exact checkChunk_sound chunk1 701579 703301 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 704929
      · exact checkChunk_sound chunk2 703301 704929 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 706633
        · exact checkChunk_sound chunk3 704929 706633 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 708353
          · exact checkChunk_sound chunk4 706633 708353 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 709957
            · exact checkChunk_sound chunk5 708353 709957 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 711757
              · exact checkChunk_sound chunk6 709957 711757 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 713417
                · exact checkChunk_sound chunk7 711757 713417 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 715109
                  · exact checkChunk_sound chunk8 713417 715109 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 716741
                    · exact checkChunk_sound chunk9 715109 716741 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 718303
                      · exact checkChunk_sound chunk10 716741 718303 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 719981
                        · exact checkChunk_sound chunk11 718303 719981 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 721621
                          · exact checkChunk_sound chunk12 719981 721621 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 723319
                            · exact checkChunk_sound chunk13 721621 723319 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 723319 725000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_700000_to_724999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
