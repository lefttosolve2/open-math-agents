import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [275000, 300000)` for all `29 <= k` using a 1229-step
prime-ladder and multi-witness gap certificate (1062 prime steps, 167 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 275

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 301000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 275) * (3 + 2 * 275) := by omega
    have hnodiv := noDivFrom_sound n 275 3 h (by omega) hbound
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
    decide (p2 < 301000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 301000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 301000) &&
    isPrimeFast pNext &&
    decide (p1 < 301000) && isPrimeFast p1 &&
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
  Step.prime 275027, Step.prime 275053, Step.prime 275059, Step.prime 275087,
  Step.gap 275100 275129 91703 275109 [(68777, 275108, 1), (68777, 275108, 2)],
  Step.prime 275129, Step.prime 275153, Step.prime 275167, Step.prime 275183,
  Step.prime 275207, Step.prime 275227, Step.prime 275251, Step.prime 275269,
  Step.gap 275270 275299 137639 275278 [(91757, 275271, 1)],
  Step.prime 275299, Step.prime 275323, Step.prime 275339, Step.prime 275357,
  Step.prime 275371, Step.prime 275399, Step.prime 275423, Step.prime 275449,
  Step.prime 275461, Step.prime 275489, Step.prime 275503, Step.prime 275531,
  Step.prime 275549, Step.prime 275573, Step.prime 275599, Step.prime 275623,
  Step.prime 275651, Step.prime 275677, Step.prime 275699, Step.prime 275719,
  Step.prime 275741, Step.prime 275767, Step.prime 275783,
  Step.gap 275784 275813 68947 275788 [(30643, 275787, 2), (30643, 275787, 4), (30643, 275787, 6)],
  Step.prime 275813, Step.prime 275837,
  Step.gap 275852 275881 137933 275866 [(91951, 275853, 1)],
  Step.prime 275881, Step.prime 275897, Step.prime 275923, Step.prime 275941,
  Step.prime 275969, Step.prime 275987, Step.prime 276011, Step.prime 276037,
  Step.prime 276049,
  Step.gap 276050 276079 69019 276076 [(55213, 276065, 1), (55213, 276065, 2), (55213, 276065, 3)],
  Step.prime 276079, Step.prime 276091, Step.prime 276113, Step.prime 276137,
  Step.prime 276151, Step.prime 276173, Step.prime 276191, Step.prime 276209,
  Step.prime 276229, Step.prime 276257, Step.prime 276277, Step.prime 276293,
  Step.prime 276319, Step.prime 276347, Step.prime 276373, Step.prime 276401,
  Step.gap 276410 276439 138209 276418 [(92143, 276429, 1)],
  Step.prime 276439, Step.prime 276467, Step.prime 276487, Step.prime 276503,
  Step.prime 276527, Step.prime 276553, Step.prime 276581, Step.prime 276599,
  Step.prime 276623, Step.prime 276637,
  Step.gap 276642 276671 138323 276646 [(92221, 276663, 1)],
  Step.prime 276671, Step.prime 276673,
  Step.gap 276678 276707 138349 276698 [(92233, 276699, 1)]
]
private lemma cert_chunk0 : checkChunk 275000 chunk0 276678 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 276707, Step.prime 276721, Step.prime 276739, Step.prime 276767,
  Step.prime 276781,
  Step.gap 276788 276817 138403 276806 [(92269, 276807, 1)],
  Step.prime 276817, Step.prime 276839, Step.prime 276847, Step.prime 276869,
  Step.prime 276883, Step.prime 276907, Step.prime 276929, Step.prime 276953,
  Step.prime 276977, Step.prime 277003, Step.prime 277021,
  Step.gap 277022 277051 138517 277034 [(92347, 277041, 1)],
  Step.prime 277051, Step.prime 277073, Step.prime 277099,
  Step.gap 277126 277157 138563 277126 [(12049, 277127, 11)],
  Step.gap 277128 277157 138577 277154 [(92383, 277149, 1)],
  Step.prime 277157, Step.prime 277183,
  Step.gap 277184 277213 138599 277198 [(92401, 277203, 1)],
  Step.prime 277213, Step.prime 277231, Step.prime 277259, Step.prime 277279,
  Step.prime 277301, Step.prime 277309, Step.prime 277331,
  Step.gap 277334 277363 138679 277358 [(55469, 277345, 2)],
  Step.prime 277363, Step.prime 277373,
  Step.gap 277382 277411 92467 277401 [(34673, 277384, 2), (34673, 277384, 5)],
  Step.prime 277411, Step.prime 277429,
  Step.gap 277454 277483 138727 277454 [(859, 277457, 161)],
  Step.prime 277483, Step.prime 277499, Step.prime 277513, Step.prime 277531,
  Step.prime 277549, Step.prime 277577, Step.prime 277603,
  Step.gap 277608 277637 69403 277612 [(46271, 277626, 1), (39659, 277613, 3), (46271, 277626, 4)],
  Step.prime 277637, Step.prime 277663, Step.prime 277691, Step.prime 277703,
  Step.gap 277712 277741 138863 277726 [(30859, 277731, 4)],
  Step.prime 277741, Step.prime 277757,
  Step.gap 277758 277787 138893 277786 [(92593, 277779, 1)],
  Step.prime 277787, Step.prime 277813, Step.prime 277829, Step.prime 277847,
  Step.prime 277859, Step.prime 277883, Step.prime 277903, Step.prime 277919,
  Step.gap 277932 277961 138967 277934 [(92647, 277941, 1)],
  Step.prime 277961,
  Step.gap 277964 277993 92657 277971 [(69497, 277988, 1), (69497, 277988, 2)],
  Step.prime 277993, Step.prime 278017, Step.prime 278041, Step.prime 278063,
  Step.prime 278087, Step.prime 278111, Step.prime 278123, Step.prime 278149,
  Step.prime 278177, Step.prime 278191, Step.prime 278219, Step.prime 278237,
  Step.prime 278261, Step.prime 278279,
  Step.gap 278292 278321 92767 278301 [(55661, 278305, 1), (55661, 278305, 3)]
]
private lemma cert_chunk1 : checkChunk 276678 chunk1 278292 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 278321, Step.prime 278347, Step.prime 278363, Step.prime 278387,
  Step.prime 278413, Step.prime 278437, Step.prime 278459, Step.prime 278479,
  Step.prime 278503,
  Step.gap 278514 278543 25321 278531 [(15473, 278514, 1), (15473, 278514, 3), (15473, 278514, 4), (15473, 278514, 6), (15473, 278514, 8), (15473, 278514, 9), (15473, 278514, 11), (15473, 278514, 13), (15473, 278514, 14), (15473, 278514, 16)],
  Step.prime 278543, Step.prime 278563, Step.prime 278591, Step.prime 278617,
  Step.prime 278639, Step.prime 278651, Step.prime 278671, Step.prime 278689,
  Step.prime 278717, Step.prime 278743, Step.prime 278767,
  Step.gap 278772 278801 139397 278794 [(92927, 278781, 1)],
  Step.prime 278801, Step.prime 278827, Step.prime 278849, Step.prime 278867,
  Step.prime 278891, Step.prime 278917,
  Step.gap 278918 278947 139459 278918 [(55787, 278935, 2)],
  Step.prime 278947,
  Step.gap 278952 278981 139487 278974 [(92987, 278961, 1)],
  Step.prime 278981, Step.prime 279007, Step.prime 279029, Step.prime 279047,
  Step.prime 279073,
  Step.gap 279080 279109 139547 279094 [(55819, 279095, 2)],
  Step.prime 279109, Step.prime 279137, Step.prime 279143,
  Step.gap 279144 279173 93053 279159 [(55829, 279145, 1), (55829, 279145, 3)],
  Step.prime 279173, Step.prime 279187, Step.prime 279211, Step.prime 279221,
  Step.gap 279240 279269 93083 279249 [(55849, 279245, 1), (55849, 279245, 3)],
  Step.prime 279269,
  Step.gap 279282 279311 93097 279291 [(69821, 279284, 1), (69821, 279284, 2)],
  Step.prime 279311, Step.prime 279337, Step.prime 279353,
  Step.gap 279362 279397 139681 279362 [(4049, 279381, 34)],
  Step.gap 279368 279397 69847 279388 [(21491, 279383, 3), (21491, 279383, 6), (21491, 279383, 9)],
  Step.prime 279397, Step.prime 279421, Step.prime 279443, Step.prime 279451,
  Step.prime 279479, Step.prime 279481,
  Step.gap 279482 279511 139753 279506 [(93169, 279507, 1)],
  Step.prime 279511, Step.prime 279523, Step.prime 279551, Step.prime 279577,
  Step.prime 279593, Step.prime 279619, Step.prime 279641, Step.prime 279659,
  Step.prime 279679, Step.prime 279707, Step.prime 279731, Step.prime 279751,
  Step.prime 279779,
  Step.gap 279788 279817 139901 279802 [(93263, 279789, 1)],
  Step.prime 279817, Step.prime 279823, Step.prime 279847, Step.prime 279863,
  Step.prime 279883,
  Step.gap 279884 279913 139943 279886 [(14731, 279889, 9)],
  Step.prime 279913, Step.prime 279941
]
private lemma cert_chunk2 : checkChunk 278292 chunk2 279941 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 279967, Step.prime 279991, Step.prime 280013, Step.prime 280037,
  Step.prime 280061, Step.prime 280069, Step.prime 280097, Step.prime 280121,
  Step.prime 280139,
  Step.gap 280154 280183 70039 280156 [(25469, 280159, 2), (25469, 280159, 5), (25469, 280159, 8)],
  Step.prime 280183, Step.prime 280207, Step.prime 280229, Step.prime 280253,
  Step.prime 280277, Step.prime 280303, Step.prime 280327, Step.prime 280351,
  Step.prime 280373,
  Step.gap 280380 280409 140197 280394 [(93463, 280389, 1)],
  Step.prime 280409, Step.prime 280411,
  Step.gap 280422 280451 93479 280437 [(56087, 280435, 1), (56087, 280435, 3)],
  Step.prime 280451, Step.prime 280463, Step.prime 280487, Step.prime 280513,
  Step.prime 280541, Step.prime 280561, Step.prime 280589, Step.prime 280613,
  Step.prime 280639,
  Step.gap 280644 280673 140333 280666 [(93553, 280659, 1)],
  Step.prime 280673, Step.prime 280699, Step.prime 280717, Step.prime 280729,
  Step.prime 280751, Step.prime 280771,
  Step.gap 280782 280811 70199 280796 [(21599, 280787, 3), (21599, 280787, 6), (21599, 280787, 9)],
  Step.prime 280811, Step.prime 280837, Step.prime 280859, Step.prime 280883,
  Step.prime 280909, Step.prime 280933, Step.prime 280957, Step.prime 280979,
  Step.prime 280997, Step.prime 281023, Step.prime 281033, Step.prime 281053,
  Step.prime 281081,
  Step.gap 281088 281117 140551 281102 [(93703, 281109, 1)],
  Step.prime 281117, Step.prime 281131, Step.prime 281159, Step.prime 281167,
  Step.prime 281191, Step.prime 281207, Step.prime 281233, Step.prime 281251,
  Step.prime 281279, Step.prime 281297, Step.prime 281321, Step.prime 281339,
  Step.prime 281363, Step.prime 281381,
  Step.gap 281390 281419 70351 281404 [(46901, 281406, 1), (31267, 281403, 4), (46901, 281406, 4)],
  Step.prime 281419, Step.prime 281431,
  Step.gap 281458 281509 140729 281458 [(7607, 281459, 18)],
  Step.gap 281480 281509 140741 281482 [(93827, 281481, 1)],
  Step.prime 281509, Step.prime 281531, Step.prime 281557, Step.prime 281581,
  Step.prime 281609, Step.prime 281627, Step.prime 281653, Step.prime 281669,
  Step.prime 281683
]
private lemma cert_chunk3 : checkChunk 279941 chunk3 281683 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 281688 281717 93901 281703 [(70423, 281692, 1), (70423, 281692, 2)],
  Step.prime 281717, Step.prime 281737, Step.prime 281761, Step.prime 281783,
  Step.prime 281807, Step.prime 281833, Step.prime 281857, Step.prime 281867,
  Step.prime 281893, Step.prime 281921, Step.prime 281947, Step.prime 281971,
  Step.prime 281993, Step.prime 282019,
  Step.gap 282024 282053 141023 282046 [(94009, 282027, 1)],
  Step.prime 282053, Step.prime 282071, Step.prime 282097, Step.prime 282103,
  Step.prime 282127, Step.prime 282143, Step.prime 282167,
  Step.gap 282192 282221 70549 282196 [(9103, 282193, 7), (9103, 282193, 15), (9103, 282193, 23)],
  Step.prime 282221, Step.prime 282241, Step.prime 282253, Step.prime 282281,
  Step.prime 282307, Step.prime 282313,
  Step.gap 282320 282349 141161 282322 [(94111, 282333, 1)],
  Step.prime 282349, Step.prime 282377, Step.prime 282391, Step.prime 282413,
  Step.prime 282439, Step.prime 282461, Step.prime 282487, Step.prime 282493,
  Step.gap 282521 282559 47087 282522 [(1871, 282521, 25), (1871, 282521, 50), (1871, 282521, 75), (1871, 282521, 100), (1871, 282521, 125)],
  Step.gap 282530 282559 141269 282538 [(56509, 282545, 2)],
  Step.prime 282559, Step.prime 282577, Step.prime 282599, Step.prime 282617,
  Step.gap 282632 282661 141319 282638 [(56527, 282635, 2)],
  Step.prime 282661, Step.prime 282683, Step.prime 282707, Step.prime 282713,
  Step.gap 282738 282767 141371 282742 [(1193, 282741, 118)],
  Step.prime 282767, Step.prime 282773, Step.prime 282797, Step.prime 282809,
  Step.prime 282833, Step.prime 282851, Step.prime 282869, Step.prime 282889,
  Step.prime 282917,
  Step.gap 282930 282959 11789 282936 [(9431, 282930, 1), (9431, 282930, 2), (9431, 282930, 3), (9127, 282937, 5), (9431, 282930, 6), (9431, 282930, 7), (9431, 282930, 8), (9127, 282937, 10), (9431, 282930, 11), (9431, 282930, 12), (9431, 282930, 13), (9127, 282937, 15), (9431, 282930, 16), (9431, 282930, 17), (9431, 282930, 18), (9127, 282937, 20), (9431, 282930, 21), (9431, 282930, 22), (9431, 282930, 23), (9127, 282937, 25), (9431, 282930, 26), (9431, 282930, 27), (9431, 282930, 28)],
  Step.prime 282959, Step.prime 282977, Step.prime 283001, Step.prime 283027,
  Step.prime 283051, Step.prime 283079, Step.prime 283099, Step.prime 283121,
  Step.prime 283139, Step.prime 283163, Step.prime 283183, Step.prime 283211,
  Step.gap 283238 283267 141619 283238 [(2861, 283239, 49)],
  Step.prime 283267, Step.prime 283289, Step.prime 283303,
  Step.gap 283329 283369 31481 283329 [(3373, 283332, 9), (3373, 283332, 18), (977, 283330, 96), (3373, 283332, 37), (3373, 283332, 46), (977, 283330, 193), (3373, 283332, 65), (3373, 283332, 74)],
  Step.gap 283340 283369 141679 283358 [(94447, 283341, 1)],
  Step.prime 283369, Step.prime 283397, Step.prime 283411
]
private lemma cert_chunk4 : checkChunk 281683 chunk4 283411 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.gap 283418 283447 141719 283438 [(94477, 283431, 1)],
  Step.prime 283447, Step.prime 283463, Step.prime 283489, Step.prime 283511,
  Step.prime 283519, Step.prime 283541, Step.prime 283553, Step.prime 283579,
  Step.prime 283607, Step.prime 283631, Step.prime 283639,
  Step.gap 283640 283669 141833 283666 [(94547, 283641, 1)],
  Step.prime 283669, Step.prime 283697, Step.prime 283721, Step.prime 283741,
  Step.prime 283769, Step.prime 283793, Step.prime 283817, Step.prime 283837,
  Step.prime 283861, Step.prime 283873,
  Step.gap 283880 283909 141941 283882 [(56779, 283895, 2)],
  Step.prime 283909, Step.prime 283937, Step.prime 283961, Step.prime 283979,
  Step.prime 284003, Step.prime 284023, Step.prime 284051, Step.prime 284059,
  Step.prime 284083, Step.prime 284111, Step.prime 284131, Step.prime 284159,
  Step.prime 284173, Step.prime 284201, Step.prime 284227, Step.prime 284243,
  Step.prime 284269, Step.prime 284293, Step.prime 284311,
  Step.gap 284312 284341 142169 284338 [(94777, 284331, 1)],
  Step.prime 284341, Step.prime 284369, Step.prime 284387, Step.prime 284413,
  Step.prime 284429, Step.prime 284447, Step.prime 284467, Step.prime 284489,
  Step.prime 284509, Step.prime 284527, Step.prime 284551, Step.prime 284573,
  Step.prime 284593,
  Step.gap 284594 284623 142297 284594 [(94873, 284619, 1)],
  Step.prime 284623, Step.prime 284651, Step.prime 284659, Step.prime 284681,
  Step.prime 284707, Step.prime 284731, Step.prime 284759, Step.prime 284783,
  Step.prime 284807, Step.prime 284833, Step.prime 284857, Step.prime 284881,
  Step.prime 284899, Step.prime 284927,
  Step.gap 284928 284957 142469 284938 [(56989, 284945, 2)],
  Step.prime 284957, Step.prime 284969, Step.prime 284989, Step.prime 285007,
  Step.prime 285031, Step.prime 285049, Step.prime 285071, Step.prime 285091,
  Step.prime 285119
]
private lemma cert_chunk5 : checkChunk 283411 chunk5 285119 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 285139, Step.prime 285161, Step.prime 285179, Step.prime 285199,
  Step.prime 285227, Step.prime 285251,
  Step.gap 285252 285281 95093 285279 [(71317, 285268, 1), (71317, 285268, 2)],
  Step.prime 285281, Step.prime 285301, Step.prime 285317, Step.prime 285343,
  Step.gap 285348 285377 71341 285364 [(57073, 285365, 1), (57073, 285365, 2), (57073, 285365, 3)],
  Step.prime 285377,
  Step.gap 285392 285421 142699 285398 [(95131, 285393, 1)],
  Step.prime 285421, Step.prime 285433, Step.prime 285457, Step.prime 285473,
  Step.prime 285497, Step.prime 285521, Step.prime 285539, Step.prime 285559,
  Step.prime 285569,
  Step.gap 285570 285599 142799 285598 [(95191, 285573, 1)],
  Step.prime 285599, Step.prime 285613, Step.prime 285641, Step.prime 285667,
  Step.prime 285673, Step.prime 285697, Step.prime 285721, Step.prime 285749,
  Step.prime 285773, Step.prime 285781,
  Step.gap 285794 285823 142903 285806 [(95267, 285801, 1)],
  Step.prime 285823, Step.prime 285841,
  Step.gap 285842 285871 95287 285861 [(57173, 285865, 1), (57173, 285865, 3)],
  Step.prime 285871,
  Step.gap 285898 285937 142949 285898 [(7727, 285899, 18)],
  Step.gap 285908 285937 142963 285926 [(31769, 285921, 4)],
  Step.prime 285937, Step.prime 285953, Step.prime 285979, Step.prime 286001,
  Step.prime 286019, Step.prime 286043, Step.prime 286063, Step.prime 286073,
  Step.gap 286074 286103 47681 286086 [(19073, 286095, 2), (17881, 286096, 5), (19073, 286095, 7), (17881, 286096, 10), (19073, 286095, 12)],
  Step.prime 286103, Step.prime 286129,
  Step.gap 286134 286163 95383 286149 [(71537, 286148, 1), (71537, 286148, 2)],
  Step.prime 286163, Step.prime 286171, Step.prime 286199,
  Step.gap 286214 286243 143113 286226 [(19081, 286215, 7)],
  Step.prime 286243, Step.prime 286249,
  Step.gap 286260 286289 143137 286274 [(8179, 286265, 17)],
  Step.prime 286289, Step.prime 286301,
  Step.gap 286304 286333 143159 286318 [(95443, 286329, 1)],
  Step.prime 286333,
  Step.gap 286338 286367 143177 286354 [(57271, 286355, 2)],
  Step.prime 286367, Step.prime 286393, Step.prime 286421, Step.prime 286427,
  Step.prime 286453, Step.prime 286477, Step.prime 286499, Step.prime 286519,
  Step.prime 286547, Step.prime 286553,
  Step.gap 286560 286589 143291 286582 [(95527, 286581, 1)],
  Step.prime 286589, Step.prime 286613, Step.prime 286633, Step.prime 286651,
  Step.prime 286673, Step.prime 286697
]
private lemma cert_chunk6 : checkChunk 285119 chunk6 286697 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 286721, Step.prime 286733, Step.prime 286753, Step.prime 286777,
  Step.prime 286801, Step.prime 286813, Step.prime 286831, Step.prime 286859,
  Step.prime 286873,
  Step.gap 286898 286927 95633 286899 [(3877, 286898, 24), (3877, 286898, 49)],
  Step.prime 286927,
  Step.gap 286944 286973 143477 286954 [(95651, 286953, 1)],
  Step.prime 286973, Step.prime 286999, Step.prime 287003,
  Step.gap 287018 287047 143513 287026 [(31891, 287019, 4)],
  Step.prime 287047, Step.prime 287059, Step.prime 287087, Step.prime 287107,
  Step.prime 287117, Step.prime 287141, Step.prime 287167, Step.prime 287191,
  Step.prime 287219, Step.prime 287239, Step.prime 287257, Step.prime 287281,
  Step.prime 287297, Step.prime 287321, Step.prime 287347,
  Step.gap 287354 287383 143687 287374 [(95791, 287373, 1)],
  Step.prime 287383, Step.prime 287393,
  Step.gap 287408 287437 143711 287422 [(95803, 287409, 1)],
  Step.prime 287437, Step.prime 287449,
  Step.gap 287462 287491 71867 287468 [(57493, 287465, 1), (57493, 287465, 2), (57493, 287465, 3)],
  Step.prime 287491, Step.prime 287503,
  Step.gap 287508 287537 71881 287524 [(57503, 287515, 1), (57503, 287515, 2), (57503, 287515, 3)],
  Step.prime 287537, Step.prime 287557, Step.prime 287579, Step.prime 287597,
  Step.prime 287611, Step.prime 287629,
  Step.gap 287640 287669 143827 287654 [(95881, 287643, 1)],
  Step.prime 287669, Step.prime 287689, Step.prime 287701,
  Step.gap 287702 287731 47951 287706 [(35963, 287704, 1), (35963, 287704, 2), (22133, 287729, 6), (35963, 287704, 5), (35963, 287704, 6)],
  Step.prime 287731, Step.prime 287747,
  Step.gap 287754 287783 143881 287762 [(95923, 287769, 1)],
  Step.prime 287783, Step.prime 287801, Step.prime 287821, Step.prime 287849,
  Step.prime 287873, Step.prime 287887,
  Step.gap 287892 287921 143953 287906 [(95971, 287913, 1)],
  Step.prime 287921, Step.prime 287939,
  Step.gap 287948 287977 143981 287962 [(95989, 287967, 1)],
  Step.prime 287977,
  Step.gap 287978 288007 143999 287998 [(96001, 288003, 1)],
  Step.prime 288007, Step.prime 288023, Step.prime 288049, Step.prime 288077,
  Step.prime 288089, Step.prime 288109, Step.prime 288137,
  Step.gap 288150 288179 96053 288159 [(11083, 288158, 8), (11083, 288158, 17)],
  Step.prime 288179, Step.prime 288203, Step.prime 288227, Step.prime 288247,
  Step.prime 288257, Step.prime 288283, Step.prime 288307
]
private lemma cert_chunk7 : checkChunk 286697 chunk7 288307 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 288317,
  Step.gap 288320 288349 144173 288346 [(57667, 288335, 2)],
  Step.prime 288349, Step.prime 288361, Step.prime 288389, Step.prime 288413,
  Step.prime 288433, Step.prime 288461, Step.prime 288481, Step.prime 288499,
  Step.prime 288527, Step.prime 288551, Step.prime 288577, Step.prime 288583,
  Step.gap 288607 288647 26237 288607 [(8017, 288612, 3), (8017, 288612, 6), (8017, 288612, 9), (8017, 288612, 13), (8017, 288612, 16), (8017, 288612, 19), (8017, 288612, 22), (8017, 288612, 26), (8017, 288612, 29), (8017, 288612, 32)],
  Step.gap 288618 288647 144311 288622 [(96211, 288633, 1)],
  Step.prime 288647, Step.prime 288661, Step.prime 288689, Step.prime 288697,
  Step.gap 288702 288731 48121 288726 [(28871, 288710, 1), (28871, 288710, 3), (12553, 288719, 11), (28871, 288710, 6), (28871, 288710, 8)],
  Step.prime 288731, Step.prime 288751, Step.prime 288773,
  Step.gap 288774 288803 96263 288789 [(41257, 288799, 2), (41257, 288799, 4)],
  Step.prime 288803, Step.prime 288823, Step.prime 288851, Step.prime 288877,
  Step.gap 288878 288907 144451 288902 [(96293, 288879, 1)],
  Step.prime 288907, Step.prime 288931, Step.prime 288947, Step.prime 288973,
  Step.prime 289001, Step.prime 289021, Step.prime 289049, Step.prime 289067,
  Step.gap 289070 289099 144541 289082 [(41299, 289093, 3)],
  Step.prime 289099, Step.prime 289127, Step.prime 289151, Step.prime 289171,
  Step.prime 289193, Step.prime 289213, Step.prime 289241, Step.prime 289253,
  Step.prime 289273, Step.prime 289297, Step.prime 289319, Step.prime 289343,
  Step.prime 289369, Step.prime 289397, Step.prime 289423, Step.prime 289439,
  Step.prime 289463, Step.prime 289489, Step.prime 289511,
  Step.gap 289514 289543 144763 289526 [(26321, 289531, 5)],
  Step.prime 289543, Step.prime 289559, Step.prime 289577, Step.prime 289603,
  Step.prime 289607,
  Step.gap 289608 289637 144817 289634 [(57923, 289615, 2)],
  Step.prime 289637, Step.prime 289657, Step.prime 289669,
  Step.gap 289688 289717 144847 289694 [(17041, 289697, 8)],
  Step.prime 289717, Step.prime 289741, Step.prime 289763, Step.prime 289789,
  Step.gap 289808 289837 26347 289817 [(24151, 289812, 1), (24151, 289812, 2), (24151, 289812, 3), (24151, 289812, 4), (24151, 289812, 5), (24151, 289812, 6), (24151, 289812, 7), (24151, 289812, 8), (24151, 289812, 9), (24151, 289812, 10)],
  Step.prime 289837, Step.prime 289859, Step.prime 289871, Step.prime 289897,
  Step.gap 289908 289937 144961 289922 [(32213, 289917, 4)],
  Step.prime 289937, Step.prime 289957, Step.prime 289973
]
private lemma cert_chunk8 : checkChunk 288307 chunk8 289973 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 289999, Step.prime 290027, Step.prime 290047, Step.prime 290057,
  Step.prime 290083, Step.prime 290107, Step.prime 290119, Step.prime 290141,
  Step.prime 290161, Step.prime 290189, Step.prime 290209, Step.prime 290233,
  Step.prime 290249,
  Step.gap 290277 290317 145139 290278 [(827, 290277, 175)],
  Step.gap 290288 290317 96763 290289 [(58061, 290305, 1), (58061, 290305, 3)],
  Step.prime 290317, Step.prime 290327, Step.prime 290351, Step.prime 290369,
  Step.prime 290393, Step.prime 290419, Step.prime 290447, Step.prime 290473,
  Step.prime 290497, Step.prime 290509, Step.prime 290533, Step.prime 290557,
  Step.gap 290564 290593 145289 290578 [(96857, 290571, 1)],
  Step.prime 290593, Step.prime 290621, Step.prime 290627,
  Step.gap 290628 290657 72661 290644 [(58129, 290645, 1), (58129, 290645, 2), (58129, 290645, 3)],
  Step.prime 290657, Step.prime 290677, Step.prime 290701, Step.prime 290711,
  Step.prime 290737, Step.prime 290761, Step.prime 290767, Step.prime 290791,
  Step.prime 290803, Step.prime 290827, Step.prime 290839, Step.prime 290861,
  Step.prime 290879, Step.prime 290897, Step.prime 290923,
  Step.gap 290930 290959 145471 290942 [(96979, 290937, 1)],
  Step.prime 290959, Step.prime 290987, Step.prime 291013, Step.prime 291041,
  Step.prime 291043,
  Step.gap 291048 291077 145531 291062 [(97021, 291063, 1)],
  Step.prime 291077, Step.prime 291103, Step.prime 291113,
  Step.gap 291114 291143 97039 291117 [(14557, 291140, 6), (14557, 291140, 13)],
  Step.prime 291143, Step.prime 291169, Step.prime 291191, Step.prime 291217,
  Step.gap 291224 291253 97081 291243 [(29123, 291230, 3), (29123, 291230, 6)],
  Step.prime 291253, Step.prime 291271, Step.prime 291299,
  Step.gap 291302 291331 145661 291322 [(97103, 291309, 1)],
  Step.prime 291331, Step.prime 291359, Step.prime 291377,
  Step.gap 291390 291419 145703 291406 [(32377, 291393, 4)],
  Step.prime 291419, Step.prime 291443, Step.prime 291457, Step.prime 291481,
  Step.prime 291509, Step.prime 291521, Step.prime 291547, Step.prime 291569,
  Step.gap 291590 291619 145799 291598 [(2011, 291595, 72)],
  Step.prime 291619, Step.prime 291647
]
private lemma cert_chunk9 : checkChunk 289973 chunk9 291647 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 291661, Step.prime 291689, Step.prime 291701, Step.prime 291727,
  Step.prime 291751, Step.prime 291779, Step.prime 291791, Step.prime 291817,
  Step.prime 291833, Step.prime 291857, Step.prime 291877, Step.prime 291901,
  Step.prime 291923,
  Step.gap 291942 291971 36493 291944 [(24329, 291948, 1), (19463, 291945, 3), (24329, 291948, 4), (19463, 291945, 7), (24329, 291948, 7), (19463, 291945, 11), (24329, 291948, 10)],
  Step.prime 291971, Step.prime 291997, Step.prime 292021, Step.prime 292037,
  Step.prime 292057, Step.prime 292081, Step.prime 292093,
  Step.gap 292104 292133 146059 292118 [(97373, 292119, 1)],
  Step.prime 292133, Step.prime 292157, Step.prime 292183,
  Step.gap 292194 292223 146099 292198 [(58441, 292205, 2)],
  Step.prime 292223, Step.prime 292249, Step.prime 292267, Step.prime 292283,
  Step.prime 292309, Step.prime 292319, Step.prime 292343, Step.prime 292367,
  Step.prime 292393,
  Step.gap 292398 292427 146203 292406 [(58481, 292405, 2)],
  Step.prime 292427, Step.prime 292441, Step.prime 292469, Step.prime 292493,
  Step.prime 292517, Step.prime 292541, Step.prime 292561, Step.prime 292577,
  Step.prime 292601, Step.prime 292627, Step.prime 292631,
  Step.gap 292632 292661 146323 292646 [(97553, 292659, 1)],
  Step.prime 292661, Step.prime 292679, Step.prime 292703, Step.prime 292727,
  Step.prime 292753, Step.prime 292777, Step.prime 292801, Step.prime 292819,
  Step.prime 292841, Step.prime 292867, Step.prime 292879,
  Step.gap 292880 292909 146449 292898 [(58579, 292895, 2)],
  Step.prime 292909, Step.prime 292933,
  Step.gap 292940 292969 146477 292954 [(97651, 292953, 1)],
  Step.prime 292969, Step.prime 292993, Step.prime 293021,
  Step.gap 293042 293071 146521 293042 [(32561, 293049, 4)],
  Step.prime 293071, Step.prime 293099, Step.prime 293123, Step.prime 293149,
  Step.prime 293177, Step.prime 293201, Step.prime 293221,
  Step.gap 293228 293257 146617 293234 [(10861, 293247, 13)],
  Step.prime 293257, Step.prime 293269,
  Step.gap 293282 293311 146647 293294 [(58657, 293285, 2)],
  Step.prime 293311, Step.prime 293339, Step.prime 293357,
  Step.gap 293370 293399 41911 293377 [(22567, 293371, 1), (22567, 293371, 3), (22567, 293371, 5), (22567, 293371, 7), (22567, 293371, 9), (22567, 293371, 11)]
]
private lemma cert_chunk10 : checkChunk 291647 chunk10 293370 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 293399, Step.prime 293413, Step.prime 293441, Step.prime 293467,
  Step.prime 293483, Step.prime 293507,
  Step.gap 293514 293543 146767 293534 [(97843, 293529, 1)],
  Step.prime 293543,
  Step.gap 293569 293599 15451 293569 [(3191, 293572, 4), (3191, 293572, 9), (3191, 293572, 14), (3191, 293572, 19), (3191, 293572, 24), (3191, 293572, 29), (3191, 293572, 33), (3191, 293572, 38), (3191, 293572, 43), (3191, 293572, 48), (3191, 293572, 53), (3191, 293572, 58), (3191, 293572, 62), (3191, 293572, 67), (3191, 293572, 72), (3191, 293572, 77), (3191, 293572, 82), (3191, 293572, 87)],
  Step.gap 293570 293599 97861 293583 [(41941, 293587, 2), (41941, 293587, 4)],
  Step.prime 293599, Step.prime 293621, Step.prime 293639, Step.prime 293659,
  Step.prime 293681, Step.prime 293701, Step.prime 293729, Step.prime 293749,
  Step.prime 293773, Step.prime 293791, Step.prime 293803, Step.prime 293831,
  Step.gap 293832 293861 146921 293842 [(58771, 293855, 2)],
  Step.prime 293861, Step.prime 293863,
  Step.gap 293864 293893 146941 293882 [(97961, 293883, 1)],
  Step.prime 293893, Step.prime 293899,
  Step.gap 293912 293941 97973 293919 [(36739, 293912, 2), (36739, 293912, 5)],
  Step.prime 293941, Step.prime 293957, Step.prime 293983, Step.prime 294001,
  Step.prime 294029, Step.prime 294053, Step.prime 294067,
  Step.gap 294074 294103 147047 294094 [(42013, 294091, 3)],
  Step.prime 294103, Step.prime 294131, Step.prime 294157, Step.prime 294181,
  Step.prime 294199, Step.prime 294227, Step.prime 294251, Step.prime 294277,
  Step.prime 294293, Step.prime 294319, Step.prime 294347, Step.prime 294353,
  Step.gap 294354 294383 147179 294358 [(98123, 294369, 1)],
  Step.prime 294383, Step.prime 294403, Step.prime 294431, Step.prime 294439,
  Step.prime 294467, Step.prime 294479, Step.prime 294499, Step.prime 294523,
  Step.prime 294551, Step.prime 294563,
  Step.gap 294586 294629 147293 294586 [(4993, 294587, 29)],
  Step.gap 294600 294629 73651 294604 [(58921, 294605, 1), (58921, 294605, 2), (58921, 294605, 3)],
  Step.prime 294629, Step.prime 294649, Step.prime 294673,
  Step.gap 294674 294703 147347 294694 [(98227, 294681, 1)],
  Step.prime 294703, Step.prime 294731, Step.prime 294757, Step.prime 294781,
  Step.prime 294809, Step.prime 294829,
  Step.gap 294830 294859 147419 294838 [(58967, 294835, 2)],
  Step.prime 294859, Step.prime 294887, Step.prime 294911, Step.prime 294923,
  Step.prime 294949, Step.prime 294953, Step.prime 294979, Step.prime 295007,
  Step.prime 295033
]
private lemma cert_chunk11 : checkChunk 293370 chunk11 295033 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 295049, Step.prime 295073, Step.prime 295081,
  Step.gap 295082 295111 147551 295102 [(98369, 295107, 1)],
  Step.prime 295111, Step.prime 295129, Step.prime 295153,
  Step.gap 295158 295187 147583 295166 [(98389, 295167, 1)],
  Step.prime 295187, Step.prime 295201, Step.prime 295219, Step.prime 295247,
  Step.prime 295271, Step.prime 295291, Step.prime 295319, Step.prime 295333,
  Step.prime 295357, Step.prime 295363, Step.prime 295387, Step.prime 295411,
  Step.prime 295439, Step.prime 295459,
  Step.gap 295484 295513 147743 295486 [(19699, 295485, 7)],
  Step.prime 295513, Step.prime 295541, Step.prime 295567, Step.prime 295591,
  Step.prime 295601,
  Step.gap 295628 295663 98543 295629 [(73907, 295628, 1), (73907, 295628, 2)],
  Step.gap 295634 295663 147827 295654 [(19709, 295635, 7)],
  Step.prime 295663,
  Step.gap 295664 295693 98563 295689 [(42239, 295673, 2), (42239, 295673, 4)],
  Step.prime 295693, Step.prime 295703, Step.prime 295727, Step.prime 295751,
  Step.prime 295777, Step.prime 295787,
  Step.gap 295790 295819 98597 295791 [(73951, 295804, 1), (73951, 295804, 2)],
  Step.prime 295819, Step.prime 295847, Step.prime 295873, Step.prime 295901,
  Step.prime 295909, Step.prime 295937, Step.prime 295961, Step.prime 295973,
  Step.prime 295993, Step.prime 296017, Step.prime 296041, Step.prime 296047,
  Step.prime 296071, Step.prime 296099, Step.prime 296117, Step.prime 296137,
  Step.prime 296159, Step.prime 296183, Step.prime 296201, Step.prime 296221,
  Step.prime 296249, Step.prime 296273, Step.prime 296299,
  Step.gap 296318 296347 98773 296319 [(17431, 296327, 5), (17431, 296327, 11)],
  Step.prime 296347, Step.prime 296369, Step.prime 296377,
  Step.gap 296405 296437 59281 296405 [(499, 296406, 118), (499, 296406, 237), (499, 296406, 356), (499, 296406, 475)],
  Step.gap 296408 296437 148207 296414 [(98809, 296427, 1)],
  Step.prime 296437, Step.prime 296441,
  Step.gap 296444 296473 148229 296458 [(32941, 296469, 4)],
  Step.prime 296473, Step.prime 296489, Step.prime 296509, Step.prime 296519,
  Step.gap 296522 296551 98849 296547 [(74131, 296524, 1), (74131, 296524, 2)],
  Step.prime 296551, Step.prime 296579, Step.prime 296591,
  Step.gap 296598 296627 148303 296606 [(98873, 296619, 1)],
  Step.prime 296627, Step.prime 296651
]
private lemma cert_chunk12 : checkChunk 295033 chunk12 296651 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 296669, Step.prime 296693, Step.prime 296719, Step.prime 296741,
  Step.prime 296767, Step.prime 296773, Step.prime 296801, Step.prime 296827,
  Step.prime 296843,
  Step.gap 296863 296909 42409 296863 [(9277, 296864, 4), (9277, 296864, 9), (9277, 296864, 13), (9277, 296864, 18), (9277, 296864, 22), (9277, 296864, 27)],
  Step.gap 296880 296909 98963 296889 [(59377, 296885, 1), (59377, 296885, 3)],
  Step.prime 296909, Step.prime 296929, Step.prime 296941, Step.prime 296969,
  Step.prime 296987,
  Step.gap 296990 297019 148501 297002 [(98999, 296997, 1)],
  Step.prime 297019, Step.prime 297023, Step.prime 297049, Step.prime 297067,
  Step.prime 297083, Step.prime 297097, Step.prime 297113, Step.prime 297133,
  Step.prime 297161, Step.prime 297169, Step.prime 297191,
  Step.gap 297204 297233 148609 297218 [(59443, 297215, 2)],
  Step.prime 297233, Step.prime 297257, Step.prime 297263, Step.prime 297289,
  Step.prime 297317,
  Step.gap 297330 297359 148669 297338 [(59467, 297335, 2)],
  Step.prime 297359, Step.prime 297377, Step.prime 297403, Step.prime 297421,
  Step.prime 297439, Step.prime 297467, Step.prime 297487, Step.prime 297509,
  Step.prime 297533,
  Step.gap 297552 297581 148781 297562 [(15661, 297559, 9)],
  Step.prime 297581, Step.prime 297607, Step.prime 297629, Step.prime 297641,
  Step.prime 297659, Step.prime 297683, Step.prime 297707, Step.prime 297727,
  Step.gap 297728 297757 148873 297746 [(99251, 297753, 1)],
  Step.prime 297757, Step.prime 297779, Step.prime 297797, Step.prime 297811,
  Step.prime 297833, Step.prime 297853, Step.prime 297881, Step.prime 297907,
  Step.prime 297931, Step.prime 297953, Step.prime 297971, Step.prime 297991,
  Step.prime 298013, Step.prime 298031, Step.prime 298049, Step.prime 298063,
  Step.prime 298087, Step.prime 298099,
  Step.gap 298124 298153 74531 298124 [(6481, 298126, 11), (163, 298127, 914), (6481, 298126, 34)],
  Step.prime 298153, Step.prime 298171, Step.prime 298187, Step.prime 298213,
  Step.prime 298237, Step.prime 298261, Step.prime 298283, Step.prime 298307,
  Step.prime 298327
]
private lemma cert_chunk13 : checkChunk 296651 chunk13 298327 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 298349, Step.prime 298373, Step.prime 298399, Step.prime 298427,
  Step.prime 298451, Step.prime 298477, Step.prime 298483,
  Step.gap 298484 298513 149251 298502 [(99497, 298491, 1)],
  Step.prime 298513,
  Step.gap 298530 298559 149269 298538 [(59707, 298535, 2)],
  Step.prime 298559, Step.prime 298583, Step.prime 298607, Step.prime 298631,
  Step.prime 298651, Step.prime 298679, Step.prime 298693, Step.prime 298709,
  Step.prime 298733, Step.prime 298759, Step.prime 298777, Step.prime 298801,
  Step.prime 298819, Step.prime 298847, Step.prime 298861,
  Step.gap 298868 298897 149441 298882 [(99623, 298869, 1)],
  Step.prime 298897,
  Step.gap 298908 298937 149459 298918 [(42703, 298921, 3)],
  Step.prime 298937, Step.prime 298943,
  Step.gap 298964 298993 27179 298969 [(12457, 298968, 2), (12457, 298968, 4), (12457, 298968, 6), (12457, 298968, 8), (12457, 298968, 10), (12457, 298968, 13), (12457, 298968, 15), (12457, 298968, 17), (12457, 298968, 19), (12457, 298968, 21)],
  Step.prime 298993, Step.prime 299017, Step.prime 299029, Step.prime 299053,
  Step.prime 299063, Step.prime 299087, Step.prime 299113, Step.prime 299137,
  Step.prime 299147, Step.prime 299171, Step.prime 299197, Step.prime 299213,
  Step.prime 299239, Step.prime 299261, Step.prime 299287, Step.prime 299311,
  Step.prime 299333, Step.prime 299359, Step.prime 299371, Step.prime 299393,
  Step.prime 299419, Step.prime 299447, Step.prime 299473, Step.prime 299501,
  Step.prime 299527, Step.prime 299539, Step.prime 299567, Step.prime 299569,
  Step.gap 299574 299603 149791 299582 [(99859, 299577, 1)],
  Step.prime 299603, Step.prime 299623,
  Step.gap 299624 299653 99881 299643 [(59929, 299645, 1), (59929, 299645, 3)],
  Step.prime 299653, Step.prime 299681, Step.prime 299701, Step.prime 299723,
  Step.prime 299749, Step.prime 299777,
  Step.gap 299778 299807 149899 299798 [(99929, 299787, 1)],
  Step.prime 299807,
  Step.gap 299814 299843 149911 299822 [(23063, 299819, 6)],
  Step.prime 299843, Step.prime 299861, Step.prime 299881, Step.prime 299909,
  Step.prime 299933, Step.prime 299951, Step.prime 299977, Step.prime 299993,
  Step.prime 300017
]
private lemma cert_chunk14 : checkChunk 298327 chunk14 300000 = true := by
  decide +kernel

private theorem erdos_677_m_275000_to_299999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 275000 ≤ m) (hm_hi : m < 300000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 276678
  · exact checkChunk_sound chunk0 275000 276678 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 278292
    · exact checkChunk_sound chunk1 276678 278292 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 279941
      · exact checkChunk_sound chunk2 278292 279941 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 281683
        · exact checkChunk_sound chunk3 279941 281683 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 283411
          · exact checkChunk_sound chunk4 281683 283411 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 285119
            · exact checkChunk_sound chunk5 283411 285119 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 286697
              · exact checkChunk_sound chunk6 285119 286697 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 288307
                · exact checkChunk_sound chunk7 286697 288307 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 289973
                  · exact checkChunk_sound chunk8 288307 289973 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 291647
                    · exact checkChunk_sound chunk9 289973 291647 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 293370
                      · exact checkChunk_sound chunk10 291647 293370 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 295033
                        · exact checkChunk_sound chunk11 293370 295033 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 296651
                          · exact checkChunk_sound chunk12 295033 296651 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 298327
                            · exact checkChunk_sound chunk13 296651 298327 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 298327 300000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_275000_to_299999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
