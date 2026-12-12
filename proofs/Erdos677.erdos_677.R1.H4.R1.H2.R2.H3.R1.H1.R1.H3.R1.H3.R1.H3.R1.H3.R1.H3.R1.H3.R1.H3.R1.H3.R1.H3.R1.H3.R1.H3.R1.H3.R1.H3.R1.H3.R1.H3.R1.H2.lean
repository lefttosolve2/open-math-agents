import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [775000, 800000)` for all `29 <= k` using a 1263-step
prime-ladder and multi-witness gap certificate (1066 prime steps, 197 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 450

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 801000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 450) * (3 + 2 * 450) := by omega
    have hnodiv := noDivFrom_sound n 450 3 h (by omega) hbound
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
    decide (p2 < 801000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 801000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 801000) &&
    isPrimeFast pNext &&
    decide (p1 < 801000) && isPrimeFast p1 &&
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
  Step.prime 775007,
  Step.gap 775008 775037 387509 775018 [(258337, 775011, 1)],
  Step.prime 775037, Step.prime 775063, Step.prime 775091, Step.prime 775097,
  Step.prime 775121, Step.prime 775147, Step.prime 775163, Step.prime 775189,
  Step.prime 775193,
  Step.gap 775208 775237 258407 775221 [(77521, 775210, 3), (77521, 775210, 6)],
  Step.prime 775237, Step.prime 775259, Step.prime 775273,
  Step.gap 775280 775309 387641 775282 [(86143, 775287, 4)],
  Step.prime 775309,
  Step.gap 775314 775343 387659 775318 [(258443, 775329, 1)],
  Step.prime 775343, Step.prime 775367, Step.prime 775393, Step.prime 775417,
  Step.prime 775441, Step.prime 775451, Step.prime 775477,
  Step.gap 775478 775507 387749 775498 [(258499, 775497, 1)],
  Step.prime 775507, Step.prime 775531, Step.prime 775553, Step.prime 775573,
  Step.prime 775601, Step.prime 775627, Step.prime 775639, Step.prime 775661,
  Step.prime 775681,
  Step.gap 775682 775711 387853 775706 [(258569, 775707, 1)],
  Step.prime 775711, Step.prime 775739, Step.prime 775757, Step.prime 775777,
  Step.prime 775787, Step.prime 775811, Step.prime 775823,
  Step.gap 775832 775861 387917 775834 [(258617, 775851, 1)],
  Step.prime 775861, Step.prime 775889,
  Step.gap 775890 775919 387953 775906 [(258637, 775911, 1)],
  Step.prime 775919, Step.prime 775939, Step.prime 775963, Step.prime 775987,
  Step.prime 776003, Step.prime 776029, Step.prime 776057, Step.prime 776077,
  Step.prime 776099, Step.prime 776119, Step.prime 776143, Step.prime 776159,
  Step.prime 776183, Step.prime 776201, Step.prime 776221, Step.prime 776249,
  Step.prime 776267, Step.prime 776287,
  Step.gap 776288 776317 258763 776289 [(110899, 776293, 2), (110899, 776293, 4)],
  Step.prime 776317, Step.prime 776327,
  Step.gap 776328 776357 388177 776354 [(258779, 776337, 1)],
  Step.prime 776357,
  Step.gap 776360 776389 388187 776374 [(258787, 776361, 1)],
  Step.prime 776389, Step.prime 776401, Step.prime 776429, Step.prime 776453,
  Step.prime 776471, Step.prime 776497, Step.prime 776521,
  Step.gap 776522 776551 388273 776546 [(258847, 776541, 1)],
  Step.prime 776551, Step.prime 776569,
  Step.gap 776570 776599 194149 776596 [(155317, 776585, 1), (155317, 776585, 2), (155317, 776585, 3)],
  Step.prime 776599, Step.prime 776627
]

private lemma cert_chunk0 : checkChunk 775000 chunk0 776627 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 776651,
  Step.gap 776654 776683 258887 776661 [(194167, 776668, 1), (194167, 776668, 2)],
  Step.prime 776683, Step.prime 776693, Step.prime 776719, Step.prime 776729,
  Step.prime 776753, Step.prime 776759,
  Step.gap 776772 776801 388391 776782 [(110969, 776783, 3)],
  Step.prime 776801, Step.prime 776819, Step.prime 776837, Step.prime 776861,
  Step.prime 776887, Step.prime 776899, Step.prime 776921, Step.prime 776947,
  Step.prime 776969, Step.prime 776987, Step.prime 777013, Step.prime 777041,
  Step.gap 777042 777071 388529 777058 [(259019, 777057, 1)],
  Step.prime 777071, Step.prime 777097, Step.prime 777109, Step.prime 777137,
  Step.prime 777151, Step.prime 777173, Step.prime 777199, Step.prime 777221,
  Step.prime 777247, Step.prime 777269, Step.prime 777277,
  Step.gap 777284 777313 388651 777302 [(259099, 777297, 1)],
  Step.prime 777313, Step.prime 777317,
  Step.gap 777320 777349 388673 777346 [(111049, 777343, 3)],
  Step.prime 777349, Step.prime 777373, Step.prime 777391, Step.prime 777419,
  Step.prime 777437, Step.prime 777463, Step.prime 777479,
  Step.gap 777507 777541 259169 777507 [(194377, 777508, 1), (194377, 777508, 2)],
  Step.gap 777512 777541 388757 777514 [(259177, 777531, 1)],
  Step.prime 777541, Step.prime 777551, Step.prime 777571, Step.prime 777589,
  Step.prime 777617, Step.prime 777643, Step.prime 777671, Step.prime 777683,
  Step.gap 777702 777731 97213 777704 [(23567, 777711, 4), (23567, 777711, 8), (23567, 777711, 12), (23567, 777711, 16), (23567, 777711, 20), (23567, 777711, 24), (23567, 777711, 28)],
  Step.prime 777731, Step.prime 777743, Step.prime 777769, Step.prime 777787,
  Step.gap 777788 777817 388903 777806 [(259271, 777813, 1)],
  Step.prime 777817, Step.prime 777839, Step.prime 777863, Step.prime 777877,
  Step.prime 777901, Step.prime 777919,
  Step.gap 777932 777977 194483 777932 [(29921, 777946, 6), (10957, 777947, 35), (29921, 777946, 19)],
  Step.gap 777948 777977 28813 777951 [(15559, 777950, 1), (15559, 777950, 3), (15559, 777950, 5), (15559, 777950, 7), (15559, 777950, 9), (15559, 777950, 11), (15559, 777950, 12), (15559, 777950, 14), (15559, 777950, 16), (15559, 777950, 18), (15559, 777950, 20), (15559, 777950, 22), (15559, 777950, 24), (15559, 777950, 25), (15559, 777950, 27), (15559, 777950, 29), (15559, 777950, 31), (15559, 777950, 33), (15559, 777950, 35), (15559, 777950, 37), (15559, 777950, 38), (15559, 777950, 40), (15559, 777950, 42), (15559, 777950, 44), (15559, 777950, 46), (15559, 777950, 48)],
  Step.prime 777977, Step.prime 777989, Step.prime 778013, Step.prime 778027,
  Step.prime 778051, Step.prime 778079, Step.prime 778097, Step.prime 778123,
  Step.gap 778124 778153 259381 778143 [(155627, 778135, 1), (155627, 778135, 3)],
  Step.prime 778153, Step.prime 778163, Step.prime 778187, Step.prime 778213,
  Step.prime 778241, Step.prime 778247,
  Step.gap 778272 778301 194569 778276 [(2417, 778274, 80), (1153, 778275, 337), (2417, 778274, 241)]
]

private lemma cert_chunk1 : checkChunk 776627 chunk1 778272 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 778301, Step.prime 778319, Step.prime 778333, Step.prime 778361,
  Step.prime 778363, Step.prime 778391, Step.prime 778417, Step.prime 778439,
  Step.gap 778440 778469 389231 778462 [(155693, 778465, 2)],
  Step.prime 778469,
  Step.gap 778478 778507 259499 778497 [(155699, 778495, 1), (155699, 778495, 3)],
  Step.prime 778507, Step.prime 778529, Step.prime 778553, Step.prime 778579,
  Step.prime 778597,
  Step.gap 778604 778633 389303 778606 [(259537, 778611, 1)],
  Step.prime 778633, Step.prime 778643, Step.prime 778667, Step.prime 778693,
  Step.prime 778717, Step.prime 778733, Step.prime 778759, Step.prime 778777,
  Step.prime 778793, Step.prime 778819, Step.prime 778847, Step.prime 778873,
  Step.prime 778879, Step.prime 778907, Step.prime 778933, Step.prime 778951,
  Step.prime 778979, Step.prime 779003, Step.prime 779021, Step.prime 779039,
  Step.prime 779063, Step.prime 779081, Step.prime 779101, Step.prime 779111,
  Step.prime 779137, Step.prime 779159, Step.prime 779173, Step.prime 779189,
  Step.gap 779192 779221 259733 779199 [(41011, 779209, 6), (41011, 779209, 12)],
  Step.prime 779221, Step.prime 779249, Step.prime 779267,
  Step.gap 779290 779327 77929 779290 [(21647, 779292, 3), (21647, 779292, 7), (21647, 779292, 10), (21647, 779292, 14), (4723, 779295, 82), (21647, 779292, 21), (21647, 779292, 25), (21647, 779292, 28), (21647, 779292, 32)],
  Step.gap 779298 779327 389659 779318 [(259771, 779313, 1)],
  Step.prime 779327, Step.prime 779353, Step.prime 779377,
  Step.gap 779384 779413 389699 779398 [(259801, 779403, 1)],
  Step.prime 779413,
  Step.gap 779441 779477 59957 779441 [(3511, 779442, 17), (3511, 779442, 34), (3511, 779442, 51), (3511, 779442, 68), (3511, 779442, 85), (3511, 779442, 102), (3511, 779442, 119), (3511, 779442, 136), (3511, 779442, 153), (3511, 779442, 170), (3511, 779442, 187), (3511, 779442, 204)],
  Step.gap 779448 779477 259823 779469 [(194867, 779468, 1), (194867, 779468, 2)],
  Step.prime 779477, Step.prime 779489, Step.prime 779507, Step.prime 779531,
  Step.prime 779543, Step.prime 779563, Step.prime 779591, Step.prime 779617,
  Step.prime 779621,
  Step.gap 779628 779657 389819 779638 [(86627, 779643, 4)],
  Step.prime 779657, Step.prime 779663,
  Step.gap 779664 779693 389839 779678 [(70879, 779669, 5)],
  Step.prime 779693, Step.prime 779707, Step.prime 779731, Step.prime 779749,
  Step.prime 779771, Step.prime 779797,
  Step.gap 779798 779827 389911 779822 [(259937, 779811, 1)],
  Step.prime 779827, Step.prime 779837,
  Step.gap 779840 779869 389927 779854 [(259949, 779847, 1)],
  Step.prime 779869, Step.prime 779887, Step.prime 779899
]

private lemma cert_chunk2 : checkChunk 778272 chunk2 779899 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 779927, Step.prime 779939,
  Step.gap 779942 779971 389981 779962 [(33911, 779953, 11)],
  Step.prime 779971, Step.prime 779993,
  Step.gap 780000 780029 390001 780002 [(260003, 780009, 1)],
  Step.prime 780029, Step.prime 780049, Step.prime 780061,
  Step.gap 780088 780119 97511 780088 [(26003, 780090, 3), (26003, 780090, 7), (26003, 780090, 11), (941, 780089, 414), (26003, 780090, 18), (26003, 780090, 22), (26003, 780090, 26)],
  Step.gap 780090 780119 195029 780116 [(156019, 780095, 1), (156019, 780095, 2), (156019, 780095, 3)],
  Step.prime 780119, Step.prime 780127,
  Step.gap 780134 780163 390077 780154 [(260047, 780141, 1)],
  Step.prime 780163, Step.prime 780191, Step.prime 780211, Step.prime 780233,
  Step.prime 780257,
  Step.gap 780258 780287 260089 780267 [(195071, 780284, 1), (195071, 780284, 2)],
  Step.prime 780287,
  Step.gap 780294 780323 390157 780314 [(156061, 780305, 2)],
  Step.prime 780323, Step.prime 780347, Step.prime 780371, Step.prime 780397,
  Step.prime 780421, Step.prime 780433, Step.prime 780457, Step.prime 780469,
  Step.gap 780470 780499 195121 780484 [(130079, 780474, 1), (111497, 780479, 3), (130079, 780474, 4)],
  Step.prime 780499, Step.prime 780523,
  Step.gap 780524 780553 390263 780526 [(260179, 780537, 1)],
  Step.prime 780553,
  Step.gap 780554 780583 390289 780578 [(260191, 780573, 1)],
  Step.prime 780583, Step.prime 780601, Step.prime 780613, Step.prime 780631,
  Step.prime 780649, Step.prime 780671, Step.prime 780697, Step.prime 780721,
  Step.prime 780733,
  Step.gap 780761 780799 130127 780762 [(4973, 780761, 26), (4973, 780761, 52), (4973, 780761, 78), (4973, 780761, 104), (4973, 780761, 130)],
  Step.gap 780770 780799 390391 780782 [(260263, 780789, 1)],
  Step.prime 780799, Step.prime 780823, Step.prime 780851, Step.prime 780877,
  Step.prime 780889, Step.prime 780917, Step.prime 780931, Step.prime 780953,
  Step.prime 780973, Step.prime 780991, Step.prime 781007, Step.prime 781021,
  Step.prime 781043, Step.prime 781069, Step.prime 781087, Step.prime 781111,
  Step.prime 781139, Step.prime 781163, Step.prime 781171, Step.prime 781199,
  Step.prime 781217, Step.prime 781243, Step.prime 781271, Step.prime 781283,
  Step.prime 781309, Step.prime 781327, Step.prime 781351, Step.prime 781369,
  Step.prime 781397, Step.prime 781423, Step.prime 781433, Step.prime 781453,
  Step.prime 781481, Step.prime 781493, Step.prime 781519, Step.prime 781531,
  Step.prime 781559
]

private lemma cert_chunk3 : checkChunk 779899 chunk3 781559 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 781567, Step.prime 781589, Step.prime 781607, Step.prime 781633,
  Step.prime 781661, Step.prime 781681,
  Step.gap 781692 781721 390851 781702 [(260569, 781707, 1)],
  Step.prime 781721, Step.prime 781741,
  Step.gap 781742 781771 390883 781766 [(260587, 781761, 1)],
  Step.prime 781771, Step.prime 781799, Step.prime 781819,
  Step.gap 781824 781853 260609 781827 [(195457, 781828, 1), (195457, 781828, 2)],
  Step.prime 781853, Step.prime 781867, Step.prime 781889, Step.prime 781897,
  Step.prime 781919,
  Step.gap 781922 781951 390967 781934 [(260647, 781941, 1)],
  Step.prime 781951, Step.prime 781973, Step.prime 781999, Step.prime 782011,
  Step.gap 782024 782053 391019 782038 [(260677, 782031, 1)],
  Step.prime 782053, Step.prime 782071, Step.prime 782087, Step.prime 782113,
  Step.prime 782141, Step.prime 782149,
  Step.gap 782154 782183 260723 782169 [(195541, 782164, 1), (195541, 782164, 2)],
  Step.prime 782183, Step.prime 782209, Step.prime 782231, Step.prime 782251,
  Step.prime 782267,
  Step.gap 782268 782297 260761 782283 [(97787, 782296, 2), (97787, 782296, 5)],
  Step.prime 782297, Step.prime 782311, Step.prime 782339,
  Step.gap 782342 782371 391177 782354 [(86929, 782361, 4)],
  Step.prime 782371, Step.prime 782393,
  Step.gap 782400 782429 260807 782421 [(111773, 782411, 2), (111773, 782411, 4)],
  Step.prime 782429, Step.prime 782443, Step.prime 782461, Step.prime 782489,
  Step.prime 782501, Step.prime 782519, Step.prime 782539,
  Step.gap 782552 782581 391283 782566 [(156511, 782555, 2)],
  Step.prime 782581,
  Step.gap 782582 782611 391301 782602 [(260863, 782589, 1)],
  Step.prime 782611,
  Step.gap 782612 782641 260879 782637 [(195659, 782636, 1), (195659, 782636, 2)],
  Step.prime 782641, Step.prime 782669, Step.prime 782689, Step.prime 782711,
  Step.prime 782723,
  Step.gap 782747 782777 111821 782747 [(6469, 782749, 17), (6469, 782749, 34), (6469, 782749, 51), (6469, 782749, 69), (6469, 782749, 86), (6469, 782749, 103)],
  Step.gap 782748 782777 391387 782774 [(260921, 782763, 1)],
  Step.prime 782777, Step.prime 782791,
  Step.gap 782810 782839 130469 782814 [(41201, 782819, 3), (41201, 782819, 6), (41201, 782819, 9), (41201, 782819, 12), (41201, 782819, 15)],
  Step.prime 782839, Step.prime 782861,
  Step.gap 782862 782891 391441 782882 [(260959, 782877, 1)],
  Step.prime 782891, Step.prime 782911, Step.prime 782921, Step.prime 782941,
  Step.prime 782963, Step.prime 782983, Step.prime 783011, Step.prime 783023,
  Step.prime 783043,
  Step.gap 783048 783077 261017 783051 [(97883, 783064, 2), (97883, 783064, 5)],
  Step.prime 783077, Step.prime 783089,
  Step.gap 783090 783119 391553 783106 [(261031, 783093, 1)],
  Step.prime 783119, Step.prime 783143
]

private lemma cert_chunk4 : checkChunk 781559 chunk4 783143 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 783151,
  Step.gap 783162 783191 261059 783177 [(195791, 783164, 1), (195791, 783164, 2)],
  Step.prime 783191, Step.prime 783197,
  Step.gap 783198 783227 391613 783226 [(261071, 783213, 1)],
  Step.prime 783227, Step.prime 783247, Step.prime 783269, Step.prime 783283,
  Step.gap 783288 783317 261101 783303 [(156659, 783295, 1), (156659, 783295, 3)],
  Step.prime 783317, Step.prime 783337, Step.prime 783361, Step.prime 783379,
  Step.prime 783407, Step.prime 783421,
  Step.gap 783444 783473 97931 783448 [(65287, 783444, 1), (37307, 783447, 5), (65287, 783444, 4), (37307, 783447, 10), (65287, 783444, 7), (37307, 783447, 15), (65287, 783444, 10)],
  Step.prime 783473, Step.prime 783487,
  Step.gap 783498 783527 391757 783514 [(261169, 783507, 1)],
  Step.prime 783527, Step.prime 783553, Step.prime 783571, Step.prime 783599,
  Step.prime 783619, Step.prime 783647, Step.prime 783661, Step.prime 783689,
  Step.prime 783707, Step.prime 783733, Step.prime 783749, Step.prime 783767,
  Step.prime 783793, Step.prime 783803, Step.prime 783829,
  Step.gap 783840 783869 391921 783842 [(261281, 783843, 1)],
  Step.prime 783869, Step.prime 783877,
  Step.gap 783902 783931 261301 783903 [(156781, 783905, 1), (156781, 783905, 3)],
  Step.prime 783931, Step.prime 783953,
  Step.gap 783979 784009 111997 783979 [(39199, 783980, 2), (39199, 783980, 5), (39199, 783980, 8), (39199, 783980, 11), (39199, 783980, 14), (39199, 783980, 17)],
  Step.gap 783980 784009 391999 783998 [(261329, 783987, 1)],
  Step.prime 784009,
  Step.gap 784010 784039 392011 784022 [(261337, 784011, 1)],
  Step.prime 784039, Step.prime 784061, Step.prime 784087, Step.prime 784109,
  Step.prime 784129, Step.prime 784153, Step.prime 784181, Step.prime 784183,
  Step.prime 784211, Step.prime 784229, Step.prime 784249,
  Step.gap 784254 784283 392131 784262 [(46133, 784261, 8)],
  Step.prime 784283, Step.prime 784309, Step.prime 784327, Step.prime 784351,
  Step.prime 784379, Step.prime 784387, Step.prime 784411, Step.prime 784423,
  Step.prime 784451, Step.prime 784471, Step.prime 784489, Step.prime 784513,
  Step.prime 784541, Step.prime 784561, Step.prime 784583, Step.prime 784603,
  Step.prime 784627, Step.prime 784649, Step.prime 784661, Step.prime 784687,
  Step.prime 784697, Step.prime 784723, Step.prime 784727, Step.prime 784753,
  Step.gap 784760 784789 392389 784778 [(261593, 784779, 1)],
  Step.prime 784789, Step.prime 784799
]

private lemma cert_chunk5 : checkChunk 783143 chunk5 784799 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.gap 784802 784831 261601 784803 [(196201, 784804, 1), (196201, 784804, 2)],
  Step.prime 784831, Step.prime 784859, Step.prime 784867,
  Step.gap 784868 784897 392443 784886 [(261631, 784893, 1)],
  Step.prime 784897, Step.prime 784919, Step.prime 784939, Step.prime 784961,
  Step.prime 784981, Step.prime 785003, Step.prime 785017, Step.prime 785033,
  Step.prime 785053,
  Step.gap 785064 785093 157013 785065 [(112153, 785071, 1), (112153, 785071, 2), (112153, 785071, 4), (112153, 785071, 5)],
  Step.prime 785093, Step.prime 785119, Step.prime 785143, Step.prime 785167,
  Step.gap 785174 785203 392593 785186 [(157037, 785185, 2)],
  Step.prime 785203, Step.prime 785227, Step.prime 785249, Step.prime 785269,
  Step.prime 785293, Step.prime 785321, Step.prime 785347, Step.prime 785363,
  Step.prime 785377,
  Step.gap 785384 785413 392699 785398 [(261799, 785397, 1)],
  Step.prime 785413, Step.prime 785431, Step.prime 785459, Step.prime 785483,
  Step.prime 785503, Step.prime 785527, Step.prime 785549, Step.prime 785573,
  Step.prime 785597, Step.prime 785623, Step.prime 785651, Step.prime 785671,
  Step.prime 785693, Step.prime 785717, Step.prime 785737, Step.prime 785753,
  Step.prime 785779, Step.prime 785803, Step.prime 785809,
  Step.gap 785810 785839 392911 785822 [(157163, 785815, 2)],
  Step.prime 785839, Step.prime 785861, Step.prime 785879, Step.prime 785903,
  Step.prime 785923, Step.prime 785951, Step.prime 785963,
  Step.gap 785972 786001 71453 785983 [(32749, 785976, 2), (32749, 785976, 4), (32749, 785976, 6), (32749, 785976, 8), (32749, 785976, 10), (32749, 785976, 13), (32749, 785976, 15), (32749, 785976, 17), (32749, 785976, 19), (32749, 785976, 21)],
  Step.prime 786001, Step.prime 786017, Step.prime 786031, Step.prime 786059,
  Step.prime 786077,
  Step.gap 786080 786109 262027 786081 [(196523, 786092, 1), (196523, 786092, 2)],
  Step.prime 786109, Step.prime 786127, Step.prime 786151, Step.prime 786179,
  Step.prime 786197, Step.prime 786223, Step.prime 786251, Step.prime 786271,
  Step.gap 786278 786307 393143 786286 [(157259, 786295, 2)],
  Step.prime 786307, Step.prime 786329, Step.prime 786349, Step.prime 786371,
  Step.gap 786378 786407 393191 786382 [(262133, 786399, 1)],
  Step.prime 786407, Step.prime 786433, Step.prime 786449, Step.prime 786469,
  Step.prime 786491,
  Step.gap 786516 786547 65543 786516 [(5741, 786517, 11), (5741, 786517, 22), (5741, 786517, 34), (5741, 786517, 45), (5741, 786517, 57), (5741, 786517, 68), (5741, 786517, 79), (5741, 786517, 91), (5741, 786517, 102), (5741, 786517, 114), (5741, 786517, 125)]
]

private lemma cert_chunk6 : checkChunk 784799 chunk6 786516 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 786518 786547 393271 786542 [(157307, 786535, 2)],
  Step.prime 786547, Step.prime 786553,
  Step.gap 786558 786587 393287 786574 [(262193, 786579, 1)],
  Step.prime 786587, Step.prime 786613, Step.prime 786629,
  Step.gap 786630 786659 262217 786651 [(196663, 786652, 1), (196663, 786652, 2)],
  Step.prime 786659, Step.prime 786673, Step.prime 786701, Step.prime 786719,
  Step.prime 786739, Step.prime 786763,
  Step.gap 786774 786803 262261 786783 [(112397, 786779, 2), (112397, 786779, 4)],
  Step.prime 786803, Step.prime 786829, Step.prime 786833, Step.prime 786859,
  Step.prime 786887, Step.prime 786901,
  Step.gap 786902 786931 393451 786902 [(262303, 786909, 1)],
  Step.prime 786931, Step.prime 786959, Step.prime 786983,
  Step.gap 786992 787021 262337 787011 [(196751, 787004, 1), (196751, 787004, 2)],
  Step.prime 787021, Step.prime 787043, Step.prime 787069, Step.prime 787091,
  Step.prime 787099, Step.prime 787123, Step.prime 787139, Step.prime 787153,
  Step.prime 787181, Step.prime 787207, Step.prime 787217, Step.prime 787243,
  Step.prime 787261, Step.prime 787289, Step.prime 787309, Step.prime 787337,
  Step.prime 787361,
  Step.gap 787386 787427 131231 787386 [(15439, 787389, 8), (3137, 787387, 83), (15439, 787389, 25), (3137, 787387, 167), (15439, 787389, 42)],
  Step.gap 787398 787427 262469 787407 [(196853, 787412, 1), (196853, 787412, 2)],
  Step.prime 787427, Step.prime 787447, Step.prime 787469, Step.prime 787489,
  Step.prime 787517, Step.prime 787541, Step.prime 787547, Step.prime 787573,
  Step.prime 787601, Step.prime 787621, Step.prime 787649, Step.prime 787667,
  Step.gap 787668 787697 393847 787694 [(29173, 787671, 13)],
  Step.prime 787697, Step.prime 787711,
  Step.gap 787718 787747 393863 787726 [(46337, 787729, 8)],
  Step.prime 787747, Step.prime 787771, Step.prime 787793, Step.prime 787817,
  Step.prime 787837,
  Step.gap 787850 787879 393931 787862 [(262621, 787863, 1)],
  Step.prime 787879, Step.prime 787907,
  Step.gap 787910 787939 393961 787922 [(262643, 787929, 1)],
  Step.prime 787939,
  Step.gap 787944 787973 393977 787954 [(262651, 787953, 1)],
  Step.prime 787973, Step.prime 787999, Step.prime 788027, Step.prime 788041,
  Step.gap 788042 788071 262681 788043 [(98507, 788056, 2), (98507, 788056, 5)],
  Step.prime 788071, Step.prime 788093, Step.prime 788107, Step.prime 788129,
  Step.prime 788153, Step.prime 788173, Step.prime 788189
]

private lemma cert_chunk7 : checkChunk 786516 chunk7 788189 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 788213, Step.prime 788231,
  Step.gap 788232 788261 394129 788258 [(262747, 788241, 1)],
  Step.prime 788261, Step.prime 788287, Step.prime 788309, Step.prime 788321,
  Step.gap 788322 788351 394169 788338 [(262783, 788349, 1)],
  Step.prime 788351, Step.prime 788377, Step.prime 788399, Step.prime 788419,
  Step.prime 788429, Step.prime 788449, Step.prime 788467, Step.prime 788479,
  Step.prime 788497, Step.prime 788521, Step.prime 788549, Step.prime 788569,
  Step.gap 788574 788603 394291 788582 [(60661, 788593, 6)],
  Step.prime 788603, Step.prime 788621,
  Step.gap 788622 788651 394319 788638 [(262883, 788649, 1)],
  Step.prime 788651, Step.prime 788677, Step.prime 788701, Step.prime 788719,
  Step.gap 788732 788761 394369 788738 [(157747, 788735, 2)],
  Step.prime 788761, Step.prime 788789, Step.prime 788813, Step.prime 788819,
  Step.gap 788820 788849 394411 788822 [(262949, 788847, 1)],
  Step.prime 788849, Step.prime 788873, Step.prime 788897, Step.prime 788903,
  Step.prime 788927, Step.prime 788947, Step.prime 788971, Step.prime 788999,
  Step.prime 789017, Step.prime 789031,
  Step.gap 789038 789067 394529 789058 [(87671, 789039, 4)],
  Step.prime 789067, Step.prime 789091, Step.prime 789109, Step.prime 789137,
  Step.prime 789149, Step.prime 789169, Step.prime 789181,
  Step.gap 789192 789221 394601 789202 [(157841, 789205, 2)],
  Step.prime 789221, Step.prime 789227, Step.prime 789251,
  Step.gap 789278 789311 56377 789278 [(4933, 789280, 11), (4933, 789280, 22), (4933, 789280, 34), (4933, 789280, 45), (4933, 789280, 57), (4933, 789280, 68), (227, 789279, 1738), (4933, 789280, 91), (4933, 789280, 102), (4933, 789280, 114), (4933, 789280, 125), (4933, 789280, 137), (4933, 789280, 148)],
  Step.gap 789282 789311 394643 789286 [(263101, 789303, 1)],
  Step.prime 789311, Step.prime 789331, Step.prime 789343, Step.prime 789367,
  Step.prime 789391, Step.prime 789419, Step.prime 789443,
  Step.gap 789444 789473 394733 789466 [(157889, 789445, 2)],
  Step.prime 789473, Step.prime 789493, Step.prime 789511, Step.prime 789533,
  Step.prime 789557, Step.prime 789577, Step.prime 789589, Step.prime 789611,
  Step.prime 789631, Step.prime 789653, Step.prime 789673, Step.prime 789689,
  Step.prime 789713, Step.prime 789739, Step.prime 789749,
  Step.gap 789764 789793 263257 789771 [(197441, 789764, 1), (197441, 789764, 2)],
  Step.prime 789793,
  Step.gap 789794 789823 394897 789794 [(263273, 789819, 1)]
]

private lemma cert_chunk8 : checkChunk 788189 chunk8 789794 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 789823, Step.prime 789851, Step.prime 789857, Step.prime 789883,
  Step.gap 789909 789941 263303 789909 [(307, 789911, 857), (307, 789911, 1715)],
  Step.gap 789912 789941 394969 789938 [(60763, 789919, 6)],
  Step.prime 789941, Step.prime 789967, Step.prime 789979, Step.prime 790003,
  Step.prime 790021, Step.prime 790043, Step.prime 790063, Step.prime 790087,
  Step.prime 790099, Step.prime 790121,
  Step.gap 790140 790169 263383 790149 [(158029, 790145, 1), (158029, 790145, 3)],
  Step.prime 790169, Step.prime 790189, Step.prime 790201, Step.prime 790219,
  Step.prime 790241, Step.prime 790261, Step.prime 790289, Step.prime 790291,
  Step.gap 790298 790327 395159 790318 [(263437, 790311, 1)],
  Step.prime 790327, Step.prime 790351, Step.prime 790379, Step.prime 790403,
  Step.prime 790429, Step.prime 790451, Step.prime 790459, Step.prime 790481,
  Step.prime 790501, Step.prime 790529, Step.prime 790547, Step.prime 790567,
  Step.prime 790589, Step.prime 790613, Step.prime 790637, Step.prime 790651,
  Step.gap 790664 790693 131779 790674 [(87853, 790677, 1), (71879, 790669, 3), (87853, 790677, 4), (71879, 790669, 7), (87853, 790677, 7)],
  Step.prime 790693, Step.prime 790709, Step.prime 790733, Step.prime 790753,
  Step.prime 790781, Step.prime 790793, Step.prime 790819, Step.prime 790843,
  Step.prime 790871, Step.prime 790897,
  Step.gap 790898 790927 395459 790918 [(52727, 790905, 7)],
  Step.prime 790927,
  Step.gap 790928 790957 263651 790953 [(158189, 790945, 1), (158189, 790945, 3)],
  Step.prime 790957, Step.prime 790969, Step.prime 790997, Step.prime 791017,
  Step.prime 791029, Step.prime 791053, Step.prime 791081, Step.prime 791099,
  Step.prime 791117, Step.prime 791137, Step.prime 791159,
  Step.gap 791162 791191 395581 791162 [(263729, 791187, 1)],
  Step.prime 791191, Step.prime 791209, Step.prime 791233, Step.prime 791261,
  Step.gap 791262 791291 263761 791283 [(113041, 791287, 2), (113041, 791287, 4)],
  Step.prime 791291, Step.prime 791317, Step.prime 791321, Step.prime 791347,
  Step.prime 791363, Step.prime 791387, Step.prime 791411, Step.prime 791431,
  Step.prime 791447, Step.prime 791473, Step.prime 791489,
  Step.gap 791490 791519 395749 791498 [(158303, 791515, 2)]
]

private lemma cert_chunk9 : checkChunk 789794 chunk9 791490 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 791519, Step.prime 791543, Step.prime 791569, Step.prime 791573,
  Step.prime 791599, Step.prime 791627, Step.prime 791629, Step.prime 791657,
  Step.prime 791677, Step.prime 791699,
  Step.gap 791727 791773 263909 791727 [(7069, 791728, 37), (7069, 791728, 74)],
  Step.gap 791744 791773 395873 791746 [(158351, 791755, 2)],
  Step.prime 791773, Step.prime 791801, Step.prime 791827, Step.prime 791851,
  Step.gap 791858 791887 263957 791871 [(197969, 791876, 1), (197969, 791876, 2)],
  Step.prime 791887, Step.prime 791909, Step.prime 791933, Step.prime 791951,
  Step.prime 791971, Step.prime 791993,
  Step.gap 791994 792023 396001 792002 [(264007, 792021, 1)],
  Step.prime 792023, Step.prime 792049, Step.prime 792073, Step.prime 792101,
  Step.prime 792119, Step.prime 792131, Step.prime 792151, Step.prime 792179,
  Step.gap 792194 792223 396103 792206 [(113171, 792197, 3)],
  Step.prime 792223, Step.prime 792247, Step.prime 792263, Step.prime 792283,
  Step.prime 792307, Step.prime 792317,
  Step.gap 792330 792359 396173 792346 [(264113, 792339, 1)],
  Step.prime 792359, Step.prime 792383, Step.prime 792397, Step.prime 792413,
  Step.gap 792414 792443 396217 792434 [(264139, 792417, 1)],
  Step.prime 792443, Step.prime 792461, Step.prime 792487,
  Step.gap 792492 792521 396247 792494 [(264169, 792507, 1)],
  Step.prime 792521, Step.prime 792529, Step.prime 792553, Step.prime 792581,
  Step.prime 792601, Step.prime 792629, Step.prime 792647, Step.prime 792667,
  Step.prime 792691, Step.prime 792713, Step.prime 792731, Step.prime 792751,
  Step.prime 792769, Step.prime 792797, Step.prime 792821,
  Step.gap 792842 792871 264283 792849 [(72077, 792847, 3), (72077, 792847, 7)],
  Step.prime 792871, Step.prime 792893, Step.prime 792919, Step.prime 792941,
  Step.prime 792959, Step.prime 792983, Step.prime 792991,
  Step.gap 793014 793043 396509 793018 [(13441, 793019, 29)],
  Step.prime 793043, Step.prime 793069,
  Step.gap 793070 793099 396547 793094 [(264359, 793077, 1)],
  Step.prime 793099, Step.prime 793123, Step.prime 793139, Step.prime 793159,
  Step.prime 793187, Step.prime 793207, Step.prime 793229, Step.prime 793253
]

private lemma cert_chunk10 : checkChunk 791490 chunk10 793253 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 793279, Step.prime 793301, Step.prime 793327, Step.prime 793343,
  Step.gap 793350 793379 396679 793358 [(61027, 793351, 6)],
  Step.prime 793379, Step.prime 793399,
  Step.gap 793410 793439 396713 793426 [(41759, 793421, 9)],
  Step.prime 793439, Step.prime 793453,
  Step.gap 793458 793487 396733 793466 [(264487, 793461, 1)],
  Step.prime 793487, Step.prime 793511, Step.prime 793537, Step.prime 793561,
  Step.gap 793562 793591 264529 793587 [(198397, 793588, 1), (198397, 793588, 2)],
  Step.prime 793591, Step.prime 793607, Step.prime 793633,
  Step.gap 793640 793669 264553 793659 [(198413, 793652, 1), (198413, 793652, 2)],
  Step.prime 793669, Step.prime 793691, Step.prime 793717, Step.prime 793739,
  Step.prime 793757, Step.prime 793777, Step.prime 793789, Step.prime 793813,
  Step.prime 793841, Step.prime 793867, Step.prime 793889, Step.prime 793901,
  Step.prime 793927, Step.prime 793939, Step.prime 793967, Step.prime 793981,
  Step.prime 794009, Step.prime 794033, Step.prime 794041, Step.prime 794063,
  Step.prime 794089, Step.prime 794113, Step.prime 794141, Step.prime 794161,
  Step.prime 794179, Step.prime 794207, Step.prime 794231, Step.prime 794249,
  Step.gap 794271 794327 264757 794271 [(31771, 794275, 8), (31771, 794275, 16)],
  Step.gap 794298 794327 132383 794298 [(443, 794299, 298), (443, 794299, 597), (443, 794299, 896), (443, 794299, 1195), (443, 794299, 1494)],
  Step.prime 794327, Step.prime 794341, Step.prime 794363, Step.prime 794389,
  Step.prime 794413,
  Step.gap 794420 794449 397217 794434 [(264811, 794433, 1)],
  Step.prime 794449, Step.prime 794477, Step.prime 794491, Step.prime 794509,
  Step.prime 794537, Step.prime 794557, Step.prime 794579, Step.prime 794593,
  Step.gap 794612 794641 264871 794613 [(158923, 794615, 1), (158923, 794615, 3)],
  Step.prime 794641, Step.prime 794669, Step.prime 794693, Step.prime 794711,
  Step.gap 794712 794741 397361 794722 [(52981, 794715, 7)],
  Step.prime 794741, Step.prime 794749,
  Step.gap 794750 794779 397379 794758 [(264919, 794757, 1)],
  Step.prime 794779,
  Step.gap 794802 794831 198701 794804 [(27407, 794803, 7), (27407, 794803, 14), (27407, 794803, 21)],
  Step.prime 794831,
  Step.gap 794850 794879 397429 794858 [(7717, 794851, 51)],
  Step.prime 794879, Step.prime 794887,
  Step.gap 794892 794921 158981 794905 [(113557, 794899, 1), (113557, 794899, 2), (113557, 794899, 4), (113557, 794899, 5)],
  Step.prime 794921, Step.prime 794923,
  Step.gap 794924 794953 397469 794938 [(264977, 794931, 1)],
  Step.prime 794953
]

private lemma cert_chunk11 : checkChunk 793253 chunk11 794953 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 794957,
  Step.gap 794964 794993 397493 794986 [(264991, 794973, 1)],
  Step.prime 794993, Step.prime 795007, Step.prime 795023,
  Step.gap 795042 795071 198761 795044 [(88339, 795051, 2), (88339, 795051, 4), (88339, 795051, 6)],
  Step.prime 795071, Step.prime 795097, Step.prime 795121, Step.prime 795149,
  Step.prime 795161, Step.prime 795187, Step.prime 795211, Step.prime 795239,
  Step.prime 795253,
  Step.gap 795270 795299 265093 795279 [(99409, 795272, 2), (99409, 795272, 5)],
  Step.prime 795299, Step.prime 795323, Step.prime 795349,
  Step.gap 795377 795427 72307 795377 [(6977, 795378, 10), (6977, 795378, 20), (6977, 795378, 31), (6977, 795378, 41), (6977, 795378, 51), (6977, 795378, 62), (6977, 795378, 72), (6977, 795378, 82), (6977, 795378, 93), (6977, 795378, 103)],
  Step.gap 795398 795427 198851 795404 [(44189, 795402, 4), (24103, 795399, 16), (44189, 795402, 13)],
  Step.prime 795427, Step.prime 795449, Step.prime 795467, Step.prime 795493,
  Step.prime 795517, Step.prime 795539, Step.prime 795551,
  Step.gap 795552 795581 265193 795579 [(159113, 795565, 1), (159113, 795565, 3)],
  Step.prime 795581, Step.prime 795601,
  Step.gap 795614 795643 397811 795622 [(265207, 795621, 1)],
  Step.prime 795643, Step.prime 795667, Step.prime 795679, Step.prime 795703,
  Step.prime 795727, Step.prime 795737, Step.prime 795763, Step.prime 795791,
  Step.prime 795803, Step.prime 795829,
  Step.gap 795842 795871 397921 795842 [(159169, 795845, 2)],
  Step.prime 795871, Step.prime 795877,
  Step.gap 795884 795913 397951 795902 [(159179, 795895, 2)],
  Step.prime 795913, Step.prime 795941, Step.prime 795947,
  Step.gap 795950 795979 397981 795962 [(159193, 795965, 2)],
  Step.prime 795979, Step.prime 796001, Step.prime 796009,
  Step.gap 796034 796063 72367 796037 [(53069, 796035, 1), (53069, 796035, 2), (53069, 796035, 4), (53069, 796035, 5), (53069, 796035, 6), (53069, 796035, 8), (53069, 796035, 9), (53069, 796035, 10), (53069, 796035, 12), (53069, 796035, 13)],
  Step.prime 796063, Step.prime 796091,
  Step.gap 796092 796121 398059 796118 [(159223, 796115, 2)],
  Step.prime 796121, Step.prime 796141, Step.prime 796151, Step.prime 796177,
  Step.prime 796193, Step.prime 796217,
  Step.gap 796218 796247 398119 796238 [(113749, 796243, 3)],
  Step.prime 796247, Step.prime 796267, Step.prime 796291, Step.prime 796307,
  Step.gap 796308 796337 199081 796324 [(132721, 796326, 1), (113761, 796327, 3), (132721, 796326, 4)],
  Step.prime 796337, Step.prime 796363, Step.prime 796391, Step.prime 796409,
  Step.gap 796418 796447 398219 796438 [(159287, 796435, 2)],
  Step.prime 796447, Step.prime 796459, Step.prime 796487, Step.prime 796493,
  Step.prime 796517, Step.prime 796541, Step.prime 796567, Step.prime 796591,
  Step.prime 796619, Step.prime 796633
]

private lemma cert_chunk12 : checkChunk 794953 chunk12 796633 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 796657, Step.prime 796673, Step.prime 796699, Step.prime 796711,
  Step.gap 796722 796751 398369 796738 [(265579, 796737, 1)],
  Step.prime 796751, Step.prime 796777, Step.prime 796801, Step.prime 796819,
  Step.prime 796847, Step.prime 796871, Step.prime 796889,
  Step.gap 796892 796921 398459 796918 [(113843, 796901, 3)],
  Step.prime 796921, Step.prime 796937, Step.prime 796951, Step.prime 796969,
  Step.prime 796981, Step.prime 797009, Step.prime 797033, Step.prime 797057,
  Step.prime 797077,
  Step.gap 797090 797119 398549 797098 [(159421, 797105, 2)],
  Step.prime 797119, Step.prime 797143, Step.prime 797171,
  Step.gap 797172 797201 398591 797182 [(265729, 797187, 1)],
  Step.prime 797201, Step.prime 797207,
  Step.gap 797235 797273 53149 797235 [(18119, 797236, 2), (18119, 797236, 5), (18119, 797236, 8), (18119, 797236, 11), (18119, 797236, 14), (18119, 797236, 17), (18119, 797236, 20), (18119, 797236, 23), (18119, 797236, 26), (18119, 797236, 29), (18119, 797236, 32), (18119, 797236, 35), (18119, 797236, 38), (18119, 797236, 41)],
  Step.gap 797244 797273 398627 797254 [(18541, 797263, 21)],
  Step.prime 797273, Step.prime 797287, Step.prime 797311, Step.prime 797333,
  Step.prime 797359, Step.prime 797383, Step.prime 797399, Step.prime 797417,
  Step.prime 797429,
  Step.gap 797444 797473 398729 797458 [(265819, 797457, 1)],
  Step.prime 797473, Step.prime 797497, Step.prime 797509,
  Step.gap 797510 797539 398759 797518 [(265841, 797523, 1)],
  Step.prime 797539, Step.prime 797567, Step.prime 797593, Step.prime 797611,
  Step.prime 797633, Step.prime 797647,
  Step.gap 797652 797681 398833 797666 [(265891, 797673, 1)],
  Step.prime 797681, Step.prime 797701, Step.prime 797729, Step.prime 797747,
  Step.prime 797773,
  Step.gap 797784 797813 199447 797788 [(132967, 797802, 1), (88643, 797787, 4), (132967, 797802, 4)],
  Step.prime 797813, Step.prime 797833, Step.prime 797851, Step.prime 797869,
  Step.prime 797897, Step.prime 797917, Step.prime 797933, Step.prime 797957,
  Step.prime 797977, Step.prime 797987,
  Step.gap 797994 798023 266003 798009 [(199501, 798004, 1), (199501, 798004, 2)],
  Step.prime 798023, Step.prime 798043, Step.prime 798071, Step.prime 798097,
  Step.prime 798121, Step.prime 798143, Step.prime 798151, Step.prime 798179,
  Step.prime 798199, Step.prime 798227, Step.prime 798251, Step.prime 798271,
  Step.prime 798293, Step.prime 798319, Step.prime 798331
]

private lemma cert_chunk13 : checkChunk 796633 chunk13 798331 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.gap 798344 798373 399173 798346 [(266117, 798351, 1)],
  Step.prime 798373, Step.prime 798397, Step.prime 798409,
  Step.gap 798414 798443 159683 798415 [(133073, 798438, 1), (133073, 798438, 2), (133073, 798438, 3), (133073, 798438, 4)],
  Step.prime 798443, Step.prime 798461, Step.prime 798487, Step.prime 798503,
  Step.prime 798527, Step.prime 798533,
  Step.gap 798540 798569 399281 798562 [(266183, 798549, 1)],
  Step.prime 798569,
  Step.gap 798570 798599 133097 798582 [(114083, 798581, 1), (114083, 798581, 2), (114083, 798581, 3), (114083, 798581, 4), (114083, 798581, 5)],
  Step.prime 798599, Step.prime 798613, Step.prime 798641, Step.prime 798667,
  Step.prime 798691, Step.prime 798713, Step.prime 798737, Step.prime 798757,
  Step.prime 798781, Step.prime 798799, Step.prime 798823,
  Step.gap 798842 798871 266281 798843 [(159769, 798845, 1), (159769, 798845, 3)],
  Step.prime 798871, Step.prime 798887, Step.prime 798911, Step.prime 798937,
  Step.prime 798961,
  Step.gap 798974 799003 399493 798986 [(38047, 798987, 10)],
  Step.prime 799003, Step.prime 799031,
  Step.gap 799032 799061 399527 799054 [(266353, 799059, 1)],
  Step.prime 799061, Step.prime 799063, Step.prime 799091, Step.prime 799103,
  Step.gap 799118 799147 199783 799132 [(133187, 799122, 1), (114161, 799127, 3), (133187, 799122, 4)],
  Step.prime 799147, Step.prime 799171,
  Step.gap 799188 799217 199799 799196 [(159839, 799195, 1), (159839, 799195, 2), (159839, 799195, 3)],
  Step.prime 799217, Step.prime 799223,
  Step.gap 799230 799259 399617 799234 [(266417, 799251, 1)],
  Step.prime 799259,
  Step.gap 799262 799291 399643 799286 [(159857, 799285, 2)],
  Step.prime 799291, Step.prime 799313, Step.prime 799333, Step.prime 799361,
  Step.prime 799369,
  Step.gap 799388 799417 114199 799393 [(79939, 799390, 1), (79939, 799390, 2), (79939, 799390, 4), (79939, 799390, 5), (79939, 799390, 7), (79939, 799390, 8)],
  Step.prime 799417, Step.prime 799441, Step.prime 799453, Step.prime 799481,
  Step.prime 799507, Step.prime 799529, Step.prime 799553, Step.prime 799573,
  Step.gap 799580 799609 399793 799586 [(88843, 799587, 4)],
  Step.prime 799609, Step.prime 799637, Step.prime 799661, Step.prime 799679,
  Step.gap 799694 799723 399853 799706 [(47041, 799697, 8)],
  Step.prime 799723, Step.prime 799741, Step.prime 799759,
  Step.gap 799760 799789 399887 799774 [(266587, 799761, 1)],
  Step.prime 799789, Step.prime 799817, Step.prime 799837, Step.prime 799859,
  Step.prime 799873, Step.prime 799891,
  Step.gap 799892 799921 399953 799906 [(266633, 799899, 1)],
  Step.prime 799921, Step.prime 799949, Step.prime 799961, Step.prime 799979,
  Step.prime 799999, Step.prime 800011
]

private lemma cert_chunk14 : checkChunk 798331 chunk14 800000 = true := by
  decide +kernel

private lemma erdos_677_m_775000_to_799999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 775000 ≤ m → m < 800000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 776627
  · exact checkChunk_sound chunk0 775000 776627 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 778272
    · exact checkChunk_sound chunk1 776627 778272 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 779899
      · exact checkChunk_sound chunk2 778272 779899 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 781559
        · exact checkChunk_sound chunk3 779899 781559 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 783143
          · exact checkChunk_sound chunk4 781559 783143 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 784799
            · exact checkChunk_sound chunk5 783143 784799 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 786516
              · exact checkChunk_sound chunk6 784799 786516 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 788189
                · exact checkChunk_sound chunk7 786516 788189 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 789794
                  · exact checkChunk_sound chunk8 788189 789794 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 791490
                    · exact checkChunk_sound chunk9 789794 791490 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 793253
                      · exact checkChunk_sound chunk10 791490 793253 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 794953
                        · exact checkChunk_sound chunk11 793253 794953 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 796633
                          · exact checkChunk_sound chunk12 794953 796633 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 798331
                            · exact checkChunk_sound chunk13 796633 798331 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 798331 800000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_775000_to_799999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
