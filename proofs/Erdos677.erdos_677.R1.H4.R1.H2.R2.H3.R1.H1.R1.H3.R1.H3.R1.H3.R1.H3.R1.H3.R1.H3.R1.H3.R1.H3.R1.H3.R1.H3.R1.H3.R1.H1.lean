import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [550000, 575000)` for all `29 <= k` using a 1243-step
prime-ladder and multi-witness gap certificate (1063 prime steps, 180 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 385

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 576000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 385) * (3 + 2 * 385) := by omega
    have hnodiv := noDivFrom_sound n 385 3 h (by omega) hbound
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
    decide (p2 < 576000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 576000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 576000) &&
    isPrimeFast pNext &&
    decide (p1 < 576000) && isPrimeFast p1 &&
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
  Step.prime 550027, Step.prime 550049, Step.prime 550073,
  Step.gap 550082 550111 275047 550094 [(183361, 550083, 1)],
  Step.prime 550111, Step.prime 550139, Step.prime 550163, Step.prime 550189,
  Step.prime 550213, Step.prime 550241, Step.prime 550267, Step.prime 550289,
  Step.prime 550309, Step.prime 550337, Step.prime 550351, Step.prime 550379,
  Step.gap 550398 550427 275201 550402 [(1987, 550399, 138)],
  Step.prime 550427, Step.prime 550447, Step.prime 550471, Step.prime 550489,
  Step.prime 550513, Step.prime 550541, Step.prime 550553, Step.prime 550577,
  Step.gap 550578 550607 275299 550598 [(183527, 550581, 1)],
  Step.prime 550607, Step.prime 550631, Step.prime 550657, Step.prime 550679,
  Step.prime 550703, Step.prime 550721, Step.prime 550733, Step.prime 550757,
  Step.prime 550763, Step.prime 550789, Step.prime 550813, Step.prime 550841,
  Step.prime 550861,
  Step.gap 550874 550903 91813 550878 [(78697, 550879, 1), (78697, 550879, 2), (78697, 550879, 3), (78697, 550879, 4), (78697, 550879, 5)],
  Step.prime 550903, Step.prime 550909, Step.prime 550937, Step.prime 550961,
  Step.prime 550973, Step.prime 550997, Step.prime 551017, Step.prime 551039,
  Step.prime 551063, Step.prime 551069, Step.prime 551093, Step.prime 551113,
  Step.prime 551129, Step.prime 551143,
  Step.gap 551150 551179 275581 551162 [(110233, 551165, 2)],
  Step.prime 551179, Step.prime 551207, Step.prime 551233,
  Step.gap 551240 551269 275623 551246 [(110251, 551255, 2)],
  Step.prime 551269, Step.prime 551297, Step.prime 551321, Step.prime 551347,
  Step.prime 551363, Step.prime 551387, Step.prime 551407, Step.prime 551423,
  Step.prime 551443, Step.prime 551461, Step.prime 551489, Step.prime 551503,
  Step.prime 551519, Step.prime 551543, Step.prime 551569, Step.prime 551597,
  Step.gap 551622 551651 275813 551626 [(9043, 551623, 30)],
  Step.prime 551651, Step.prime 551671, Step.prime 551693, Step.prime 551717,
  Step.prime 551743, Step.prime 551767, Step.prime 551773
]
private lemma cert_chunk0 : checkChunk 550000 chunk0 551773 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 551801, Step.prime 551813,
  Step.gap 551814 551843 275921 551842 [(183943, 551829, 1)],
  Step.prime 551843, Step.prime 551861,
  Step.gap 551880 551909 275941 551882 [(4799, 551885, 57)],
  Step.prime 551909, Step.prime 551933, Step.prime 551959, Step.prime 551981,
  Step.prime 552001, Step.prime 552029, Step.prime 552053, Step.prime 552059,
  Step.gap 552060 552089 276043 552086 [(61343, 552087, 4)],
  Step.prime 552089, Step.prime 552113, Step.prime 552137,
  Step.gap 552150 552179 276083 552166 [(110431, 552155, 2)],
  Step.prime 552179, Step.prime 552193, Step.prime 552217, Step.prime 552241,
  Step.prime 552263, Step.prime 552283, Step.prime 552301, Step.prime 552317,
  Step.prime 552341, Step.prime 552353, Step.prime 552379, Step.prime 552403,
  Step.gap 552430 552469 55243 552430 [(50221, 552431, 1), (50221, 552431, 2), (50221, 552431, 3), (50221, 552431, 4), (50221, 552431, 5), (50221, 552431, 6), (50221, 552431, 7), (50221, 552431, 8), (50221, 552431, 9)],
  Step.gap 552440 552469 276229 552458 [(184153, 552459, 1)],
  Step.prime 552469, Step.prime 552493, Step.prime 552511, Step.prime 552527,
  Step.prime 552553, Step.prime 552581, Step.prime 552589, Step.prime 552611,
  Step.gap 552620 552649 276319 552638 [(184211, 552633, 1)],
  Step.prime 552649, Step.prime 552677, Step.prime 552703, Step.prime 552731,
  Step.prime 552757,
  Step.gap 552758 552787 276389 552778 [(184259, 552777, 1)],
  Step.prime 552787, Step.prime 552809, Step.prime 552833, Step.prime 552859,
  Step.prime 552887, Step.prime 552913, Step.prime 552917,
  Step.gap 552940 552971 27647 552940 [(4937, 552944, 5), (4937, 552944, 11), (4937, 552944, 16), (4937, 552944, 22), (3331, 552946, 41), (4937, 552944, 33), (4937, 552944, 39), (4937, 552944, 44), (4937, 552944, 50), (1277, 552941, 216), (4937, 552944, 61), (4937, 552944, 67), (4937, 552944, 72), (4937, 552944, 78), (3331, 552946, 124), (4937, 552944, 89), (4937, 552944, 95), (4937, 552944, 100), (4937, 552944, 106)],
  Step.gap 552942 552971 184321 552963 [(138241, 552964, 1), (138241, 552964, 2)],
  Step.prime 552971, Step.prime 552991, Step.prime 553013, Step.prime 553037,
  Step.prime 553057, Step.prime 553073, Step.prime 553099, Step.prime 553123,
  Step.prime 553141, Step.prime 553153, Step.prime 553181, Step.prime 553207,
  Step.prime 553229, Step.prime 553253, Step.prime 553279,
  Step.gap 553280 553309 138323 553292 [(79043, 553301, 1), (79043, 553301, 3), (79043, 553301, 5)],
  Step.prime 553309,
  Step.gap 553322 553351 184441 553323 [(55333, 553330, 3), (55333, 553330, 6)],
  Step.prime 553351, Step.prime 553369,
  Step.gap 553382 553411 184463 553389 [(138349, 553396, 1), (138349, 553396, 2)],
  Step.prime 553411, Step.prime 553439, Step.prime 553463, Step.prime 553481,
  Step.prime 553507
]
private lemma cert_chunk1 : checkChunk 551773 chunk1 553507 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 553529, Step.prime 553549, Step.prime 553573, Step.prime 553601,
  Step.prime 553627, Step.prime 553649, Step.prime 553667, Step.prime 553687,
  Step.prime 553703, Step.prime 553727, Step.prime 553747, Step.prime 553769,
  Step.prime 553789, Step.prime 553811, Step.prime 553837, Step.prime 553849,
  Step.prime 553873, Step.prime 553901, Step.prime 553921, Step.prime 553933,
  Step.prime 553961, Step.prime 553981, Step.prime 554003, Step.prime 554017,
  Step.gap 554022 554051 277021 554042 [(110807, 554035, 2)],
  Step.prime 554051, Step.prime 554077, Step.prime 554089, Step.prime 554117,
  Step.prime 554137,
  Step.gap 554138 554167 277073 554146 [(184721, 554163, 1)],
  Step.prime 554167, Step.prime 554189, Step.prime 554209, Step.prime 554237,
  Step.prime 554263, Step.prime 554269, Step.prime 554293, Step.prime 554317,
  Step.gap 554318 554347 277169 554338 [(184777, 554331, 1)],
  Step.prime 554347,
  Step.gap 554348 554377 277183 554366 [(79193, 554351, 3)],
  Step.prime 554377, Step.prime 554383,
  Step.gap 554388 554417 138599 554396 [(110881, 554405, 1), (110881, 554405, 2), (110881, 554405, 3)],
  Step.prime 554417, Step.prime 554431, Step.prime 554453, Step.prime 554467,
  Step.gap 554474 554503 277247 554494 [(184831, 554493, 1)],
  Step.prime 554503, Step.prime 554531,
  Step.gap 554540 554569 277279 554558 [(110909, 554545, 2)],
  Step.prime 554569, Step.prime 554597, Step.prime 554611, Step.prime 554639,
  Step.prime 554663, Step.prime 554677, Step.prime 554699, Step.prime 554711,
  Step.prime 554731, Step.prime 554759, Step.prime 554779, Step.prime 554803,
  Step.prime 554821, Step.prime 554849,
  Step.gap 554858 554887 277429 554858 [(184957, 554871, 1)],
  Step.prime 554887, Step.prime 554899, Step.prime 554927, Step.prime 554951,
  Step.prime 554977,
  Step.gap 555000 555029 61667 555003 [(12907, 555001, 4), (12907, 555001, 9), (12907, 555001, 14), (12907, 555001, 19), (12907, 555001, 23), (12907, 555001, 28), (12907, 555001, 33), (12907, 555001, 38)],
  Step.prime 555029, Step.prime 555053, Step.prime 555077, Step.prime 555097,
  Step.prime 555119, Step.prime 555143, Step.prime 555167,
  Step.gap 555180 555209 277597 555194 [(185063, 555189, 1)],
  Step.prime 555209
]
private lemma cert_chunk2 : checkChunk 553507 chunk2 555209 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 555221,
  Step.gap 555222 555251 185077 555231 [(111049, 555245, 1), (111049, 555245, 3)],
  Step.prime 555251, Step.prime 555277, Step.prime 555301, Step.prime 555307,
  Step.gap 555308 555337 277663 555326 [(79333, 555331, 3)],
  Step.prime 555337, Step.prime 555361, Step.prime 555383, Step.prime 555391,
  Step.prime 555419, Step.prime 555439, Step.prime 555461, Step.prime 555487,
  Step.prime 555491,
  Step.gap 555492 555521 277757 555514 [(185167, 555501, 1)],
  Step.prime 555521, Step.prime 555523,
  Step.gap 555528 555557 185183 555549 [(138883, 555532, 1), (138883, 555532, 2)],
  Step.prime 555557,
  Step.gap 555560 555589 277793 555586 [(185189, 555567, 1)],
  Step.prime 555589, Step.prime 555593,
  Step.gap 555608 555637 46301 555612 [(29243, 555617, 1), (29243, 555617, 3), (29243, 555617, 4), (29243, 555617, 6), (29243, 555617, 7), (29243, 555617, 9), (29243, 555617, 11), (29243, 555617, 12), (29243, 555617, 14), (29243, 555617, 15), (29243, 555617, 17)],
  Step.prime 555637, Step.prime 555661, Step.prime 555683, Step.prime 555707,
  Step.gap 555710 555739 277859 555718 [(185243, 555729, 1)],
  Step.prime 555739, Step.prime 555767,
  Step.gap 555794 555823 277897 555794 [(179, 555795, 1552)],
  Step.prime 555823, Step.prime 555829, Step.prime 555857, Step.prime 555871,
  Step.gap 555897 555931 185299 555897 [(8297, 555899, 22), (8297, 555899, 44)],
  Step.gap 555902 555931 277961 555922 [(185303, 555909, 1)],
  Step.prime 555931, Step.prime 555953, Step.prime 555967,
  Step.gap 555978 556007 277993 555986 [(185327, 555981, 1)],
  Step.prime 556007, Step.prime 556027, Step.prime 556051, Step.prime 556069,
  Step.prime 556093, Step.prime 556103, Step.prime 556123,
  Step.gap 556130 556159 278071 556142 [(111229, 556145, 2)],
  Step.prime 556159, Step.prime 556181,
  Step.gap 556182 556211 185401 556203 [(55621, 556210, 3), (55621, 556210, 6)],
  Step.prime 556211, Step.prime 556229, Step.prime 556253, Step.prime 556279,
  Step.prime 556289, Step.prime 556313, Step.prime 556331, Step.prime 556351,
  Step.prime 556373, Step.prime 556399, Step.prime 556403,
  Step.gap 556412 556441 278209 556418 [(185477, 556431, 1)],
  Step.prime 556441, Step.prime 556459, Step.prime 556487, Step.prime 556513,
  Step.prime 556537, Step.prime 556559, Step.prime 556583, Step.prime 556609,
  Step.prime 556627, Step.prime 556651, Step.prime 556679, Step.prime 556697,
  Step.prime 556723, Step.prime 556741, Step.prime 556769, Step.prime 556793,
  Step.prime 556819
]
private lemma cert_chunk3 : checkChunk 555209 chunk3 556819 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 556841, Step.prime 556867, Step.prime 556891,
  Step.gap 556902 556931 278459 556918 [(79559, 556913, 3)],
  Step.prime 556931, Step.prime 556957, Step.prime 556981, Step.prime 556999,
  Step.prime 557027, Step.prime 557041, Step.prime 557069, Step.prime 557093,
  Step.gap 557121 557153 278561 557122 [(185707, 557121, 1)],
  Step.gap 557124 557153 278563 557126 [(185711, 557133, 1)],
  Step.prime 557153, Step.prime 557159,
  Step.gap 557168 557197 278591 557182 [(185723, 557169, 1)],
  Step.prime 557197, Step.prime 557201,
  Step.gap 557224 557261 69653 557224 [(2843, 557228, 24), (2087, 557229, 66), (2843, 557228, 73), (2087, 557229, 133), (2843, 557228, 122), (2087, 557229, 200), (2843, 557228, 171)],
  Step.gap 557232 557261 278623 557246 [(185749, 557247, 1)],
  Step.prime 557261, Step.prime 557281, Step.prime 557309, Step.prime 557329,
  Step.prime 557339,
  Step.gap 557340 557369 278671 557342 [(185789, 557367, 1)],
  Step.prime 557369, Step.prime 557377,
  Step.gap 557394 557423 278701 557402 [(61933, 557397, 4)],
  Step.prime 557423, Step.prime 557449, Step.prime 557461, Step.prime 557489,
  Step.gap 557490 557519 278753 557506 [(185833, 557499, 1)],
  Step.prime 557519, Step.prime 557537, Step.prime 557551, Step.prime 557573,
  Step.prime 557591, Step.prime 557611, Step.prime 557639, Step.prime 557663,
  Step.prime 557671, Step.prime 557693, Step.prime 557717, Step.prime 557743,
  Step.prime 557761, Step.prime 557789, Step.prime 557803, Step.prime 557831,
  Step.prime 557857, Step.prime 557863, Step.prime 557891, Step.prime 557903,
  Step.prime 557927,
  Step.gap 557952 557981 50723 557953 [(19927, 557956, 2), (19927, 557956, 5), (19927, 557956, 7), (19927, 557956, 10), (19927, 557956, 12), (19927, 557956, 15), (19927, 557956, 17), (19927, 557956, 20), (19927, 557956, 22), (19927, 557956, 25)],
  Step.prime 557981, Step.prime 558007, Step.prime 558029, Step.prime 558053,
  Step.prime 558067, Step.prime 558091, Step.prime 558113, Step.prime 558139,
  Step.prime 558167, Step.prime 558179, Step.prime 558203, Step.prime 558223,
  Step.prime 558251, Step.prime 558253,
  Step.gap 558258 558287 279137 558274 [(111653, 558265, 2)],
  Step.prime 558287, Step.prime 558307, Step.prime 558319, Step.prime 558343,
  Step.gap 558370 558401 55837 558370 [(2207, 558371, 25), (2207, 558371, 50), (2207, 558371, 75), (2207, 558371, 101), (2207, 558371, 126), (2207, 558371, 151), (2207, 558371, 177), (2207, 558371, 202), (2207, 558371, 227)],
  Step.gap 558372 558401 279187 558374 [(79769, 558383, 3)],
  Step.prime 558401, Step.prime 558427, Step.prime 558431, Step.prime 558457,
  Step.prime 558479
]
private lemma cert_chunk4 : checkChunk 556819 chunk4 558479 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 558499, Step.prime 558521, Step.prime 558541, Step.prime 558563,
  Step.prime 558587, Step.prime 558611, Step.prime 558629, Step.prime 558643,
  Step.prime 558661, Step.prime 558683, Step.prime 558703, Step.prime 558731,
  Step.prime 558757, Step.prime 558781, Step.prime 558793,
  Step.gap 558798 558827 279407 558814 [(186271, 558813, 1)],
  Step.prime 558827, Step.prime 558829,
  Step.gap 558834 558863 279421 558842 [(186283, 558849, 1)],
  Step.prime 558863, Step.prime 558881, Step.prime 558893, Step.prime 558913,
  Step.prime 558937, Step.prime 558947, Step.prime 558973, Step.prime 559001,
  Step.gap 559020 559049 279511 559022 [(186343, 559029, 1)],
  Step.prime 559049, Step.prime 559067, Step.prime 559093, Step.prime 559099,
  Step.prime 559123, Step.prime 559133, Step.prime 559157, Step.prime 559183,
  Step.prime 559211, Step.prime 559231, Step.prime 559259, Step.prime 559277,
  Step.prime 559297, Step.prime 559319, Step.prime 559343, Step.prime 559369,
  Step.prime 559397, Step.prime 559421,
  Step.gap 559422 559451 186481 559443 [(139861, 559444, 1), (139861, 559444, 2)],
  Step.prime 559451, Step.prime 559469, Step.prime 559483, Step.prime 559511,
  Step.prime 559529, Step.prime 559549, Step.prime 559577, Step.prime 559597,
  Step.gap 559602 559631 139901 559604 [(50873, 559603, 2), (50873, 559603, 5), (50873, 559603, 8)],
  Step.prime 559631, Step.prime 559649, Step.prime 559673, Step.prime 559687,
  Step.prime 559709,
  Step.gap 559710 559739 279863 559726 [(62191, 559719, 4)],
  Step.prime 559739, Step.prime 559747,
  Step.gap 559748 559777 279883 559766 [(186587, 559761, 1)],
  Step.prime 559777, Step.prime 559799, Step.prime 559813, Step.prime 559841,
  Step.prime 559859, Step.prime 559883, Step.prime 559907, Step.prime 559913,
  Step.prime 559939, Step.prime 559967, Step.prime 559991, Step.prime 560017,
  Step.prime 560039, Step.prime 560047,
  Step.gap 560052 560081 280037 560074 [(186689, 560067, 1)],
  Step.prime 560081, Step.prime 560107, Step.prime 560123
]
private lemma cert_chunk5 : checkChunk 558479 chunk5 560123 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 560149, Step.prime 560173, Step.prime 560191, Step.prime 560213,
  Step.prime 560239, Step.prime 560249,
  Step.gap 560252 560281 280139 560278 [(186757, 560271, 1)],
  Step.prime 560281, Step.prime 560299, Step.prime 560317, Step.prime 560341,
  Step.prime 560353,
  Step.gap 560364 560393 280187 560374 [(186793, 560379, 1)],
  Step.prime 560393, Step.prime 560411, Step.prime 560437, Step.prime 560459,
  Step.prime 560479, Step.prime 560503, Step.prime 560531, Step.prime 560551,
  Step.prime 560561,
  Step.gap 560568 560597 186859 560577 [(140143, 560572, 1), (140143, 560572, 2)],
  Step.prime 560597, Step.prime 560621, Step.prime 560641, Step.prime 560669,
  Step.prime 560689, Step.prime 560701, Step.prime 560719, Step.prime 560737,
  Step.prime 560761, Step.prime 560783, Step.prime 560803, Step.prime 560827,
  Step.prime 560837, Step.prime 560863, Step.prime 560891, Step.prime 560897,
  Step.gap 560900 560929 280463 560926 [(112181, 560905, 2)],
  Step.prime 560929, Step.prime 560941, Step.prime 560969, Step.prime 560977,
  Step.gap 560990 561019 280499 560998 [(112199, 560995, 2)],
  Step.prime 561019, Step.prime 561047, Step.prime 561061, Step.prime 561083,
  Step.prime 561109,
  Step.gap 561132 561161 93523 561138 [(37409, 561135, 2), (11939, 561133, 15), (37409, 561135, 7), (11939, 561133, 31), (37409, 561135, 12)],
  Step.prime 561161, Step.prime 561181, Step.prime 561199,
  Step.gap 561200 561229 280613 561226 [(187073, 561219, 1)],
  Step.prime 561229, Step.prime 561251, Step.prime 561277,
  Step.gap 561278 561307 280639 561278 [(112261, 561305, 2)],
  Step.prime 561307, Step.prime 561313,
  Step.gap 561314 561343 187111 561333 [(140333, 561332, 1), (140333, 561332, 2)],
  Step.prime 561343, Step.prime 561367, Step.prime 561389, Step.prime 561409,
  Step.prime 561419, Step.prime 561439, Step.prime 561461,
  Step.gap 561489 561521 187163 561489 [(56149, 561490, 3), (56149, 561490, 6)],
  Step.gap 561492 561521 280759 561518 [(187171, 561513, 1)],
  Step.prime 561521, Step.prime 561529, Step.prime 561553, Step.prime 561559,
  Step.gap 561570 561599 187193 561579 [(35099, 561584, 5), (35099, 561584, 10)],
  Step.prime 561599, Step.prime 561607,
  Step.gap 561635 561667 112327 561635 [(15601, 561636, 7), (15601, 561636, 14), (15601, 561636, 21), (15601, 561636, 28)],
  Step.gap 561638 561667 187219 561657 [(140411, 561644, 1), (140411, 561644, 2)],
  Step.prime 561667,
  Step.gap 561674 561703 280843 561686 [(112339, 561695, 2)],
  Step.prime 561703
]
private lemma cert_chunk6 : checkChunk 560123 chunk6 561703 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 561713, Step.prime 561733, Step.prime 561761, Step.prime 561787,
  Step.prime 561809, Step.prime 561829, Step.prime 561839,
  Step.gap 561866 561907 280933 561866 [(479, 561867, 586)],
  Step.gap 561878 561907 280939 561878 [(29573, 561887, 9)],
  Step.prime 561907, Step.prime 561931, Step.prime 561947, Step.prime 561973,
  Step.prime 561997, Step.prime 562021, Step.prime 562043,
  Step.gap 562062 562091 281033 562066 [(13709, 562069, 20)],
  Step.prime 562091, Step.prime 562103, Step.prime 562129, Step.prime 562147,
  Step.prime 562169, Step.prime 562193, Step.prime 562201,
  Step.gap 562202 562231 187409 562227 [(140557, 562228, 1), (140557, 562228, 2)],
  Step.prime 562231, Step.prime 562259, Step.prime 562283, Step.prime 562307,
  Step.prime 562333, Step.prime 562361,
  Step.gap 562370 562399 281191 562382 [(187463, 562389, 1)],
  Step.prime 562399, Step.prime 562427, Step.prime 562439, Step.prime 562459,
  Step.prime 562477, Step.prime 562501, Step.prime 562519, Step.prime 562537,
  Step.gap 562548 562577 281279 562558 [(62507, 562563, 4)],
  Step.prime 562577, Step.prime 562591, Step.prime 562613, Step.prime 562633,
  Step.prime 562651, Step.prime 562673, Step.prime 562699, Step.prime 562721,
  Step.prime 562739, Step.prime 562763, Step.prime 562789, Step.prime 562813,
  Step.prime 562841,
  Step.gap 562842 562871 281431 562862 [(112573, 562865, 2)],
  Step.prime 562871, Step.prime 562897, Step.prime 562909, Step.prime 562931,
  Step.prime 562949, Step.prime 562973, Step.prime 562997, Step.prime 563021,
  Step.prime 563047, Step.prime 563051, Step.prime 563077, Step.prime 563099,
  Step.prime 563119, Step.prime 563131, Step.prime 563153,
  Step.gap 563154 563183 281581 563162 [(187721, 563163, 1)],
  Step.prime 563183, Step.prime 563197, Step.prime 563219,
  Step.gap 563220 563249 281623 563246 [(62581, 563229, 4)],
  Step.prime 563249, Step.prime 563263, Step.prime 563287,
  Step.gap 563298 563327 281653 563306 [(112663, 563315, 2)],
  Step.prime 563327, Step.prime 563351, Step.prime 563377, Step.prime 563401
]
private lemma cert_chunk7 : checkChunk 561703 chunk7 563401 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 563419, Step.prime 563447, Step.prime 563467, Step.prime 563489,
  Step.prime 563503,
  Step.gap 563514 563543 281761 563522 [(187843, 563529, 1)],
  Step.prime 563543, Step.prime 563561, Step.prime 563587, Step.prime 563599,
  Step.prime 563623,
  Step.gap 563628 563657 187883 563649 [(140909, 563636, 1), (140909, 563636, 2)],
  Step.prime 563657, Step.prime 563663,
  Step.gap 563691 563723 187897 563691 [(7417, 563692, 25), (7417, 563692, 50)],
  Step.gap 563694 563723 281857 563714 [(112741, 563705, 2)],
  Step.prime 563723, Step.prime 563747,
  Step.gap 563748 563777 281887 563774 [(187921, 563763, 1)],
  Step.prime 563777,
  Step.gap 563780 563809 281893 563786 [(187931, 563793, 1)],
  Step.prime 563809, Step.prime 563837, Step.prime 563851, Step.prime 563869,
  Step.prime 563897,
  Step.gap 563900 563929 281959 563918 [(187973, 563919, 1)],
  Step.prime 563929, Step.prime 563947, Step.prime 563971, Step.prime 563999,
  Step.prime 564017, Step.prime 564041, Step.prime 564061, Step.prime 564089,
  Step.prime 564103, Step.prime 564127, Step.prime 564149, Step.prime 564173,
  Step.prime 564197,
  Step.gap 564198 564227 282103 564206 [(112843, 564215, 2)],
  Step.prime 564227, Step.prime 564251, Step.prime 564271, Step.prime 564299,
  Step.prime 564323,
  Step.gap 564324 564353 282167 564334 [(80621, 564347, 3)],
  Step.prime 564353, Step.prime 564373, Step.prime 564401, Step.prime 564419,
  Step.prime 564437, Step.prime 564463, Step.prime 564491, Step.prime 564497,
  Step.prime 564523, Step.prime 564533,
  Step.gap 564561 564593 282281 564562 [(421, 564561, 670)],
  Step.gap 564564 564593 282287 564574 [(188189, 564567, 1)],
  Step.prime 564593, Step.prime 564617, Step.prime 564643, Step.prime 564671,
  Step.prime 564679, Step.prime 564703, Step.prime 564713,
  Step.gap 564732 564761 80677 564739 [(43441, 564733, 1), (43441, 564733, 3), (43441, 564733, 5), (43441, 564733, 7), (43441, 564733, 9), (43441, 564733, 11)],
  Step.prime 564761, Step.prime 564779, Step.prime 564797,
  Step.gap 564798 564827 282413 564826 [(188273, 564819, 1)],
  Step.prime 564827,
  Step.gap 564842 564871 282427 564854 [(188281, 564843, 1)],
  Step.prime 564871, Step.prime 564899, Step.prime 564923, Step.prime 564937,
  Step.prime 564959, Step.prime 564983, Step.prime 564997, Step.prime 565013,
  Step.prime 565039, Step.prime 565057
]
private lemma cert_chunk8 : checkChunk 563401 chunk8 565057 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 565069,
  Step.gap 565080 565109 113017 565085 [(20929, 565083, 5), (20929, 565083, 10), (20929, 565083, 16), (20929, 565083, 21)],
  Step.prime 565109, Step.prime 565127,
  Step.gap 565134 565163 282577 565154 [(113027, 565135, 2)],
  Step.prime 565163, Step.prime 565189, Step.prime 565207,
  Step.gap 565208 565237 282617 565234 [(188407, 565221, 1)],
  Step.prime 565237, Step.prime 565261, Step.prime 565289, Step.prime 565303,
  Step.prime 565319, Step.prime 565343, Step.prime 565361, Step.prime 565387,
  Step.prime 565393,
  Step.gap 565398 565427 282707 565414 [(188473, 565419, 1)],
  Step.prime 565427, Step.prime 565451, Step.prime 565469, Step.prime 565489,
  Step.prime 565517, Step.prime 565519,
  Step.gap 565520 565549 282773 565546 [(80789, 565523, 3)],
  Step.prime 565549, Step.prime 565571, Step.prime 565597, Step.prime 565613,
  Step.prime 565637, Step.prime 565661, Step.prime 565667,
  Step.gap 565694 565723 282847 565694 [(967, 565695, 292)],
  Step.prime 565723, Step.prime 565727,
  Step.gap 565740 565769 141439 565756 [(113149, 565745, 1), (113149, 565745, 2), (113149, 565745, 3)],
  Step.prime 565769, Step.prime 565793, Step.prime 565813,
  Step.gap 565820 565849 282917 565834 [(188609, 565827, 1)],
  Step.prime 565849, Step.prime 565867, Step.prime 565891, Step.prime 565919,
  Step.prime 565937,
  Step.gap 565944 565973 282977 565954 [(188653, 565959, 1)],
  Step.prime 565973, Step.prime 565997, Step.prime 566023, Step.prime 566047,
  Step.prime 566057, Step.prime 566077, Step.prime 566101, Step.prime 566107,
  Step.prime 566131, Step.prime 566149, Step.prime 566173, Step.prime 566201,
  Step.prime 566227, Step.prime 566233,
  Step.gap 566244 566273 188753 566259 [(29803, 566257, 6), (29803, 566257, 12)],
  Step.prime 566273,
  Step.gap 566282 566311 188767 566301 [(56629, 566290, 3), (56629, 566290, 6)],
  Step.prime 566311, Step.prime 566323, Step.prime 566347,
  Step.gap 566358 566387 283183 566366 [(188791, 566373, 1)],
  Step.prime 566387, Step.prime 566413, Step.prime 566441, Step.prime 566453,
  Step.gap 566481 566521 188827 566481 [(941, 566482, 200), (941, 566482, 401)],
  Step.gap 566492 566521 188833 566499 [(141623, 566492, 1), (141623, 566492, 2)],
  Step.prime 566521, Step.prime 566549, Step.prime 566567,
  Step.gap 566588 566617 188863 566589 [(141649, 566596, 1), (141649, 566596, 2)],
  Step.prime 566617, Step.prime 566639, Step.prime 566659, Step.prime 566681,
  Step.prime 566707
]
private lemma cert_chunk9 : checkChunk 565057 chunk9 566707 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 566723, Step.prime 566737, Step.prime 566759, Step.prime 566767,
  Step.prime 566791,
  Step.gap 566792 566821 283403 566806 [(188939, 566817, 1)],
  Step.prime 566821, Step.prime 566833, Step.prime 566857, Step.prime 566879,
  Step.gap 566882 566911 283447 566894 [(113381, 566905, 2)],
  Step.prime 566911, Step.prime 566939, Step.prime 566963, Step.prime 566987,
  Step.prime 567013, Step.prime 567031, Step.prime 567059, Step.prime 567067,
  Step.gap 567068 567097 283541 567082 [(113417, 567085, 2)],
  Step.prime 567097, Step.prime 567121, Step.prime 567143,
  Step.gap 567150 567179 283583 567166 [(81023, 567161, 3)],
  Step.prime 567179, Step.prime 567187, Step.prime 567209,
  Step.gap 567228 567257 47269 567228 [(43633, 567229, 1), (43633, 567229, 2), (43633, 567229, 3), (43633, 567229, 4), (43633, 567229, 5), (43633, 567229, 6), (43633, 567229, 7), (43633, 567229, 8), (43633, 567229, 9), (43633, 567229, 10), (43633, 567229, 11)],
  Step.prime 567257, Step.prime 567277,
  Step.gap 567290 567319 81043 567301 [(70913, 567304, 1), (70913, 567304, 2), (70913, 567304, 3), (70913, 567304, 4), (70913, 567304, 5), (70913, 567304, 6)],
  Step.prime 567319, Step.prime 567323,
  Step.gap 567338 567367 283669 567338 [(81049, 567343, 3)],
  Step.prime 567367, Step.prime 567389, Step.prime 567407,
  Step.gap 567410 567439 189139 567417 [(141853, 567412, 1), (141853, 567412, 2)],
  Step.prime 567439, Step.prime 567467, Step.prime 567493, Step.prime 567499,
  Step.prime 567527, Step.prime 567533,
  Step.gap 567540 567569 283771 567542 [(189187, 567561, 1)],
  Step.prime 567569,
  Step.gap 567572 567601 283799 567598 [(189199, 567597, 1)],
  Step.prime 567601, Step.prime 567607, Step.prime 567631, Step.prime 567659,
  Step.prime 567673, Step.prime 567689,
  Step.gap 567690 567719 283859 567718 [(189239, 567717, 1)],
  Step.prime 567719, Step.prime 567737, Step.prime 567761, Step.prime 567779,
  Step.prime 567793, Step.prime 567811, Step.prime 567829, Step.prime 567857,
  Step.prime 567883, Step.prime 567899,
  Step.gap 567908 567937 283961 567922 [(189307, 567921, 1)],
  Step.prime 567937, Step.prime 567961, Step.prime 567979, Step.prime 567997,
  Step.prime 568019, Step.prime 568033, Step.prime 568049, Step.prime 568069,
  Step.prime 568097, Step.prime 568109, Step.prime 568133, Step.prime 568153,
  Step.prime 568177, Step.prime 568201, Step.prime 568207, Step.prime 568231,
  Step.prime 568241,
  Step.gap 568244 568273 284131 568262 [(189421, 568263, 1)]
]
private lemma cert_chunk10 : checkChunk 566707 chunk10 568244 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 568273, Step.prime 568289, Step.prime 568303,
  Step.gap 568320 568349 284161 568322 [(43717, 568321, 6)],
  Step.prime 568349, Step.prime 568367, Step.prime 568391,
  Step.gap 568404 568433 189473 568419 [(113683, 568415, 1), (113683, 568415, 3)],
  Step.prime 568433, Step.prime 568453, Step.prime 568481, Step.prime 568493,
  Step.gap 568494 568523 284261 568522 [(51683, 568513, 5)],
  Step.prime 568523, Step.prime 568549, Step.prime 568577,
  Step.gap 568580 568609 284293 568586 [(189529, 568587, 1)],
  Step.prime 568609, Step.prime 568627, Step.prime 568643, Step.prime 568669,
  Step.prime 568691, Step.prime 568709, Step.prime 568723, Step.prime 568751,
  Step.gap 568754 568783 284387 568774 [(189593, 568779, 1)],
  Step.prime 568783, Step.prime 568807, Step.prime 568831, Step.prime 568853,
  Step.prime 568877, Step.prime 568903, Step.prime 568921,
  Step.gap 568934 568963 284467 568934 [(18353, 568943, 15)],
  Step.prime 568963, Step.prime 568991, Step.prime 569011, Step.prime 569021,
  Step.prime 569047, Step.prime 569071, Step.prime 569083, Step.prime 569111,
  Step.prime 569137, Step.prime 569161, Step.prime 569189, Step.prime 569213,
  Step.prime 569237, Step.prime 569263, Step.prime 569269,
  Step.gap 569292 569321 47441 569292 [(5869, 569293, 8), (5869, 569293, 16), (5869, 569293, 24), (5869, 569293, 32), (5869, 569293, 40), (5869, 569293, 48), (5869, 569293, 56), (5869, 569293, 64), (5869, 569293, 72), (5869, 569293, 80), (5869, 569293, 88)],
  Step.prime 569321, Step.prime 569323,
  Step.gap 569336 569369 71167 569336 [(16267, 569345, 4), (16267, 569345, 8), (16267, 569345, 13), (16267, 569345, 17), (16267, 569345, 21), (16267, 569345, 26), (16267, 569345, 30)],
  Step.gap 569340 569369 284681 569362 [(37957, 569355, 7)],
  Step.prime 569369,
  Step.gap 569388 569417 189799 569397 [(16747, 569398, 11), (16747, 569398, 22)],
  Step.prime 569417, Step.prime 569431, Step.prime 569447, Step.prime 569461,
  Step.prime 569479, Step.prime 569507, Step.prime 569533,
  Step.gap 569544 569573 284777 569554 [(189853, 569559, 1)],
  Step.prime 569573, Step.prime 569599, Step.prime 569623,
  Step.gap 569630 569659 284819 569638 [(189881, 569643, 1)],
  Step.prime 569659, Step.prime 569683, Step.prime 569711, Step.prime 569731,
  Step.prime 569759, Step.prime 569773, Step.prime 569797, Step.prime 569819,
  Step.prime 569843, Step.prime 569869, Step.prime 569897, Step.prime 569903,
  Step.prime 569927, Step.prime 569939, Step.prime 569957
]
private lemma cert_chunk11 : checkChunk 568244 chunk11 569957 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 569983, Step.prime 570001, Step.prime 570029, Step.prime 570049,
  Step.prime 570077, Step.prime 570091, Step.prime 570113, Step.prime 570139,
  Step.prime 570161, Step.prime 570181, Step.prime 570191, Step.prime 570217,
  Step.prime 570233, Step.prime 570253,
  Step.gap 570279 570329 190093 570279 [(15413, 570281, 12), (15413, 570281, 24)],
  Step.gap 570300 570329 285151 570302 [(63367, 570303, 4)],
  Step.prime 570329,
  Step.gap 570330 570359 285179 570358 [(114067, 570335, 2)],
  Step.prime 570359, Step.prime 570379, Step.prime 570407, Step.prime 570421,
  Step.gap 570432 570461 285221 570442 [(190147, 570441, 1)],
  Step.prime 570461, Step.prime 570487, Step.prime 570511, Step.prime 570539,
  Step.prime 570553, Step.prime 570569, Step.prime 570587, Step.prime 570613,
  Step.prime 570637, Step.prime 570659, Step.prime 570683, Step.prime 570697,
  Step.prime 570719, Step.prime 570743,
  Step.gap 570752 570781 285377 570754 [(63419, 570771, 4)],
  Step.prime 570781,
  Step.gap 570792 570821 142699 570796 [(114161, 570805, 1), (114161, 570805, 2), (114161, 570805, 3)],
  Step.prime 570821, Step.prime 570841, Step.prime 570859, Step.prime 570887,
  Step.prime 570901, Step.prime 570919, Step.prime 570937, Step.prime 570961,
  Step.prime 570967, Step.prime 570991, Step.prime 571019, Step.prime 571037,
  Step.prime 571049, Step.prime 571069, Step.prime 571093, Step.prime 571111,
  Step.prime 571133, Step.prime 571157, Step.prime 571163,
  Step.gap 571170 571199 190391 571173 [(71399, 571192, 2), (71399, 571192, 5)],
  Step.prime 571199, Step.prime 571223, Step.prime 571231,
  Step.gap 571232 571261 285629 571258 [(63473, 571257, 4)],
  Step.prime 571261, Step.prime 571279, Step.prime 571303, Step.prime 571331,
  Step.prime 571339,
  Step.gap 571340 571369 285673 571346 [(114269, 571345, 2)],
  Step.prime 571369, Step.prime 571397, Step.prime 571409, Step.prime 571433,
  Step.prime 571453, Step.prime 571477,
  Step.gap 571498 571531 285749 571498 [(10391, 571505, 27)],
  Step.gap 571502 571531 285763 571526 [(190507, 571521, 1)],
  Step.prime 571531, Step.prime 571541,
  Step.gap 571550 571579 285781 571562 [(190523, 571569, 1)],
  Step.prime 571579, Step.prime 571603
]
private lemma cert_chunk12 : checkChunk 569957 chunk12 571603 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 571604 571633 190543 571629 [(142907, 571628, 1), (142907, 571628, 2)],
  Step.prime 571633, Step.prime 571657, Step.prime 571679, Step.prime 571699,
  Step.prime 571721, Step.prime 571741, Step.prime 571759, Step.prime 571783,
  Step.prime 571811,
  Step.gap 571812 571841 190613 571839 [(81689, 571823, 2), (81689, 571823, 4)],
  Step.prime 571841, Step.prime 571867, Step.prime 571877, Step.prime 571903,
  Step.gap 571904 571933 285953 571906 [(190639, 571917, 1)],
  Step.prime 571933, Step.prime 571939,
  Step.gap 571940 571969 285983 571966 [(190649, 571947, 1)],
  Step.prime 571969, Step.prime 571973,
  Step.gap 571994 572023 286001 572002 [(190667, 572001, 1)],
  Step.prime 572023, Step.prime 572051, Step.prime 572069, Step.prime 572093,
  Step.prime 572107,
  Step.gap 572108 572137 286063 572126 [(190711, 572133, 1)],
  Step.prime 572137, Step.prime 572161, Step.prime 572183, Step.prime 572207,
  Step.prime 572233, Step.prime 572251, Step.prime 572269, Step.prime 572281,
  Step.prime 572303, Step.prime 572329, Step.prime 572357,
  Step.gap 572358 572387 190793 572379 [(143093, 572372, 1), (143093, 572372, 2)],
  Step.prime 572387, Step.prime 572399, Step.prime 572423, Step.prime 572449,
  Step.prime 572471, Step.prime 572497, Step.prime 572521, Step.prime 572549,
  Step.prime 572573, Step.prime 572599, Step.prime 572609, Step.prime 572633,
  Step.prime 572659, Step.prime 572687, Step.prime 572711,
  Step.gap 572720 572749 286369 572738 [(190913, 572739, 1)],
  Step.prime 572749, Step.prime 572777, Step.prime 572801, Step.prime 572827,
  Step.prime 572843, Step.prime 572867, Step.prime 572881, Step.prime 572909,
  Step.prime 572933, Step.prime 572941, Step.prime 572969, Step.prime 572993,
  Step.prime 573007, Step.prime 573031, Step.prime 573047,
  Step.gap 573065 573101 114613 573065 [(11939, 573072, 9), (11939, 573072, 19), (11939, 573072, 28), (11939, 573072, 38)],
  Step.gap 573072 573101 286547 573094 [(191027, 573081, 1)],
  Step.prime 573101, Step.prime 573119, Step.prime 573143, Step.prime 573163,
  Step.prime 573179, Step.prime 573197,
  Step.gap 573218 573247 286613 573226 [(63691, 573219, 4)],
  Step.prime 573247, Step.prime 573263
]
private lemma cert_chunk13 : checkChunk 571603 chunk13 573263 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 573289, Step.prime 573317, Step.prime 573343, Step.prime 573371,
  Step.prime 573383, Step.prime 573409, Step.prime 573437, Step.prime 573457,
  Step.prime 573481, Step.prime 573509, Step.prime 573527,
  Step.gap 573528 573557 286777 573554 [(63727, 573543, 4)],
  Step.prime 573557, Step.prime 573571,
  Step.gap 573598 573637 44123 573599 [(4861, 573598, 9), (4861, 573598, 18), (4861, 573598, 27), (4861, 573598, 36), (4861, 573598, 45), (4861, 573598, 54), (4861, 573598, 63), (4861, 573598, 72), (4861, 573598, 81), (4861, 573598, 90), (4861, 573598, 99), (4861, 573598, 108)],
  Step.gap 573608 573637 286813 573626 [(52147, 573617, 5)],
  Step.prime 573637, Step.prime 573647, Step.prime 573673, Step.prime 573691,
  Step.prime 573719, Step.prime 573739, Step.prime 573763, Step.prime 573791,
  Step.prime 573817, Step.prime 573829, Step.prime 573851, Step.prime 573871,
  Step.prime 573899, Step.prime 573901, Step.prime 573929, Step.prime 573953,
  Step.prime 573977, Step.prime 574003, Step.prime 574031, Step.prime 574051,
  Step.prime 574061, Step.prime 574081, Step.prime 574109, Step.prime 574127,
  Step.gap 574128 574157 143537 574148 [(114827, 574135, 1), (114827, 574135, 2), (114827, 574135, 3)],
  Step.prime 574157, Step.prime 574183, Step.prime 574201, Step.prime 574219,
  Step.gap 574232 574261 287117 574234 [(191413, 574239, 1)],
  Step.prime 574261, Step.prime 574289, Step.prime 574309,
  Step.gap 574334 574363 287167 574334 [(12763, 574335, 22)],
  Step.prime 574363, Step.prime 574373, Step.prime 574393,
  Step.gap 574394 574423 191473 574419 [(114883, 574415, 1), (114883, 574415, 3)],
  Step.prime 574423, Step.prime 574439,
  Step.gap 574448 574477 287233 574466 [(52223, 574453, 5)],
  Step.prime 574477, Step.prime 574501, Step.prime 574529, Step.prime 574547,
  Step.gap 574568 574597 71821 574568 [(63841, 574569, 1), (63841, 574569, 2), (63841, 574569, 3), (63841, 574569, 4), (63841, 574569, 5), (63841, 574569, 6), (63841, 574569, 7)],
  Step.prime 574597, Step.prime 574621, Step.prime 574643, Step.prime 574667,
  Step.prime 574687, Step.prime 574711, Step.prime 574733, Step.prime 574741,
  Step.gap 574760 574789 287383 574766 [(63863, 574767, 4)],
  Step.prime 574789, Step.prime 574817,
  Step.gap 574830 574859 143711 574844 [(114967, 574835, 1), (114967, 574835, 2), (114967, 574835, 3)],
  Step.prime 574859,
  Step.gap 574878 574907 191627 574881 [(71861, 574888, 2), (71861, 574888, 5)],
  Step.prime 574907, Step.prime 574933, Step.prime 574949, Step.prime 574969,
  Step.gap 574980 575009 287491 574982 [(114997, 574985, 2)],
  Step.prime 575009
]
private lemma cert_chunk14 : checkChunk 573263 chunk14 575000 = true := by
  decide +kernel

private theorem erdos_677_m_550000_to_574999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 550000 ≤ m) (hm_hi : m < 575000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 551773
  · exact checkChunk_sound chunk0 550000 551773 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 553507
    · exact checkChunk_sound chunk1 551773 553507 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 555209
      · exact checkChunk_sound chunk2 553507 555209 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 556819
        · exact checkChunk_sound chunk3 555209 556819 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 558479
          · exact checkChunk_sound chunk4 556819 558479 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 560123
            · exact checkChunk_sound chunk5 558479 560123 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 561703
              · exact checkChunk_sound chunk6 560123 561703 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 563401
                · exact checkChunk_sound chunk7 561703 563401 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 565057
                  · exact checkChunk_sound chunk8 563401 565057 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 566707
                    · exact checkChunk_sound chunk9 565057 566707 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 568244
                      · exact checkChunk_sound chunk10 566707 568244 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 569957
                        · exact checkChunk_sound chunk11 568244 569957 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 571603
                          · exact checkChunk_sound chunk12 569957 571603 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 573263
                            · exact checkChunk_sound chunk13 571603 573263 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 573263 575000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_550000_to_574999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
