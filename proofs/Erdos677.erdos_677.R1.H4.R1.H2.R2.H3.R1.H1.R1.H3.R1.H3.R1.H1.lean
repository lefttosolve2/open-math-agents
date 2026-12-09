import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1`.
Covers `m in [100000, 125000)` for all `29 <= k` using a 1225-step
prime-ladder and multi-witness gap certificate (1089 prime steps, 136 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 180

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 126000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 180) * (3 + 2 * 180) := by omega
    have hnodiv := noDivFrom_sound n 180 3 h (by omega) hbound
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
    decide (p2 < 126000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 126000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 126000) &&
    isPrimeFast pNext &&
    decide (p1 < 126000) && isPrimeFast p1 &&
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
  Step.prime 100019, Step.prime 100043, Step.prime 100069,
  Step.gap 100074 100103 50047 100094 [(33359, 100077, 1)],
  Step.prime 100103, Step.prime 100129, Step.prime 100153, Step.prime 100169,
  Step.prime 100193, Step.prime 100213, Step.prime 100237,
  Step.gap 100238 100267 50131 100262 [(33413, 100239, 1)],
  Step.prime 100267, Step.prime 100291, Step.prime 100313, Step.prime 100333,
  Step.prime 100361, Step.prime 100379, Step.prime 100403, Step.prime 100417,
  Step.gap 100418 100447 50221 100442 [(33479, 100437, 1)],
  Step.prime 100447, Step.prime 100469, Step.prime 100493, Step.prime 100519,
  Step.prime 100547, Step.prime 100559,
  Step.gap 100562 100591 50291 100582 [(33529, 100587, 1)],
  Step.prime 100591, Step.prime 100613, Step.prime 100621, Step.prime 100649,
  Step.prime 100673, Step.prime 100699, Step.prime 100703,
  Step.gap 100704 100733 50363 100726 [(33577, 100731, 1)],
  Step.prime 100733, Step.prime 100747, Step.prime 100769, Step.prime 100787,
  Step.prime 100811, Step.prime 100829, Step.prime 100853,
  Step.gap 100878 100907 50441 100882 [(1019, 100881, 49)],
  Step.prime 100907, Step.prime 100931, Step.prime 100957, Step.prime 100981,
  Step.prime 101009, Step.prime 101027, Step.prime 101051, Step.prime 101063,
  Step.prime 101089, Step.prime 101117, Step.prime 101141, Step.prime 101161,
  Step.prime 101183, Step.prime 101209, Step.prime 101221,
  Step.gap 101238 101267 33749 101247 [(20249, 101245, 1), (20249, 101245, 3)],
  Step.prime 101267, Step.prime 101293,
  Step.gap 101294 101323 50651 101302 [(33773, 101319, 1)],
  Step.prime 101323, Step.prime 101347, Step.prime 101363, Step.prime 101383,
  Step.prime 101411, Step.prime 101429, Step.prime 101449, Step.prime 101477,
  Step.prime 101503, Step.prime 101531, Step.prime 101537, Step.prime 101561,
  Step.prime 101581, Step.prime 101603, Step.prime 101627, Step.prime 101653,
  Step.prime 101681, Step.prime 101701
]
private lemma cert_chunk0 : checkChunk 100000 chunk0 101701 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 101723, Step.prime 101749, Step.prime 101771, Step.prime 101797,
  Step.prime 101807, Step.prime 101833, Step.prime 101839, Step.prime 101863,
  Step.prime 101891, Step.prime 101917, Step.prime 101939, Step.prime 101963,
  Step.prime 101987, Step.prime 102013, Step.prime 102031, Step.prime 102059,
  Step.prime 102079, Step.prime 102107, Step.prime 102121, Step.prime 102149,
  Step.prime 102161, Step.prime 102181, Step.prime 102203, Step.prime 102229,
  Step.prime 102253, Step.prime 102259,
  Step.gap 102264 102293 51137 102274 [(7867, 102271, 6)],
  Step.prime 102293, Step.prime 102317, Step.prime 102337, Step.prime 102359,
  Step.prime 102367,
  Step.gap 102368 102397 51197 102394 [(34129, 102387, 1)],
  Step.prime 102397, Step.prime 102409, Step.prime 102437, Step.prime 102461,
  Step.prime 102481, Step.prime 102503, Step.prime 102523, Step.prime 102551,
  Step.prime 102563, Step.prime 102587, Step.prime 102611,
  Step.gap 102614 102643 51307 102614 [(34213, 102639, 1)],
  Step.prime 102643, Step.prime 102667, Step.prime 102679, Step.prime 102701,
  Step.gap 102728 102761 12841 102728 [(10273, 102730, 1), (10273, 102730, 2), (10273, 102730, 3), (283, 102729, 181), (10273, 102730, 6), (10273, 102730, 7), (10273, 102730, 8)],
  Step.gap 102732 102761 20551 102755 [(17123, 102738, 1), (17123, 102738, 2), (17123, 102738, 3), (17123, 102738, 4)],
  Step.prime 102761, Step.prime 102769, Step.prime 102797, Step.prime 102811,
  Step.prime 102829, Step.prime 102841, Step.prime 102859, Step.prime 102881,
  Step.gap 102882 102911 51449 102898 [(34303, 102909, 1)],
  Step.prime 102911, Step.prime 102931, Step.prime 102953, Step.prime 102967,
  Step.prime 102983, Step.prime 103007,
  Step.gap 103014 103043 51517 103034 [(14717, 103019, 3)],
  Step.prime 103043, Step.prime 103069, Step.prime 103093, Step.prime 103099,
  Step.prime 103123, Step.prime 103141,
  Step.gap 103142 103171 51581 103162 [(34381, 103143, 1)],
  Step.prime 103171, Step.prime 103183,
  Step.gap 103188 103217 51599 103198 [(34403, 103209, 1)],
  Step.prime 103217, Step.prime 103237,
  Step.gap 103260 103289 51631 103262 [(34421, 103263, 1)],
  Step.prime 103289, Step.prime 103307
]
private lemma cert_chunk1 : checkChunk 101701 chunk1 103307 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 103333, Step.prime 103357,
  Step.gap 103358 103387 51691 103382 [(34457, 103371, 1)],
  Step.prime 103387, Step.prime 103409, Step.prime 103423, Step.prime 103451,
  Step.prime 103471, Step.prime 103483, Step.prime 103511, Step.prime 103529,
  Step.prime 103553, Step.prime 103577, Step.prime 103591, Step.prime 103619,
  Step.prime 103643, Step.prime 103669, Step.prime 103687, Step.prime 103703,
  Step.prime 103723,
  Step.gap 103740 103769 51871 103742 [(34583, 103749, 1)],
  Step.prime 103769, Step.prime 103787, Step.prime 103813, Step.prime 103841,
  Step.prime 103867, Step.prime 103889, Step.prime 103913, Step.prime 103919,
  Step.gap 103922 103951 51973 103946 [(34649, 103947, 1)],
  Step.prime 103951, Step.prime 103979, Step.prime 104003, Step.prime 104021,
  Step.prime 104047, Step.prime 104059, Step.prime 104087, Step.prime 104113,
  Step.prime 104123, Step.prime 104149, Step.prime 104173, Step.prime 104183,
  Step.prime 104207, Step.prime 104233, Step.prime 104243,
  Step.gap 104252 104281 52127 104254 [(34757, 104271, 1)],
  Step.prime 104281, Step.prime 104309, Step.prime 104327, Step.prime 104347,
  Step.prime 104369, Step.prime 104393, Step.prime 104417,
  Step.gap 104430 104459 52223 104446 [(20887, 104435, 2)],
  Step.prime 104459, Step.prime 104479, Step.prime 104491, Step.prime 104513,
  Step.prime 104537, Step.prime 104561, Step.prime 104579, Step.prime 104597,
  Step.prime 104623, Step.prime 104651, Step.prime 104677, Step.prime 104701,
  Step.prime 104729, Step.prime 104743, Step.prime 104761, Step.prime 104789,
  Step.prime 104803, Step.prime 104831, Step.prime 104851, Step.prime 104879,
  Step.prime 104891, Step.prime 104917, Step.prime 104933, Step.prime 104959,
  Step.prime 104987, Step.prime 104999, Step.prime 105023, Step.prime 105037
]
private lemma cert_chunk2 : checkChunk 103307 chunk2 105037 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 105042 105071 52529 105058 [(21013, 105065, 2)],
  Step.prime 105071, Step.prime 105097, Step.prime 105107,
  Step.gap 105108 105137 52567 105134 [(21023, 105115, 2)],
  Step.prime 105137, Step.prime 105143, Step.prime 105167, Step.prime 105173,
  Step.prime 105199, Step.prime 105227, Step.prime 105253, Step.prime 105277,
  Step.gap 105290 105319 35099 105297 [(21061, 105305, 1), (21061, 105305, 3)],
  Step.prime 105319, Step.prime 105341, Step.prime 105367, Step.prime 105389,
  Step.prime 105407,
  Step.gap 105408 105437 52711 105422 [(35141, 105423, 1)],
  Step.prime 105437, Step.prime 105449, Step.prime 105467, Step.prime 105491,
  Step.prime 105517, Step.prime 105541, Step.prime 105563,
  Step.gap 105572 105601 26393 105572 [(17597, 105582, 1), (15083, 105581, 3), (17597, 105582, 4)],
  Step.prime 105601, Step.prime 105619,
  Step.gap 105620 105649 52817 105634 [(15091, 105637, 3)],
  Step.prime 105649, Step.prime 105673, Step.prime 105701, Step.prime 105727,
  Step.prime 105751, Step.prime 105769,
  Step.gap 105788 105817 26449 105796 [(2351, 105795, 11), (2351, 105795, 22), (2351, 105795, 33)],
  Step.prime 105817, Step.prime 105829,
  Step.gap 105834 105863 52919 105838 [(35281, 105843, 1)],
  Step.prime 105863, Step.prime 105883, Step.prime 105907, Step.prime 105929,
  Step.prime 105953, Step.prime 105977, Step.prime 105997, Step.prime 106019,
  Step.prime 106033,
  Step.gap 106058 106087 35353 106059 [(5303, 106060, 6), (5303, 106060, 13)],
  Step.prime 106087, Step.prime 106109, Step.prime 106129,
  Step.gap 106134 106163 53077 106154 [(35381, 106143, 1)],
  Step.prime 106163, Step.prime 106189, Step.prime 106217, Step.prime 106243,
  Step.prime 106261, Step.prime 106279, Step.prime 106307, Step.prime 106331,
  Step.prime 106357, Step.prime 106373, Step.prime 106397, Step.prime 106417,
  Step.prime 106441, Step.prime 106453,
  Step.gap 106458 106487 53239 106478 [(35491, 106473, 1)],
  Step.prime 106487, Step.prime 106501,
  Step.gap 106502 106531 35509 106527 [(26627, 106508, 1), (26627, 106508, 2)],
  Step.prime 106531, Step.prime 106543,
  Step.gap 106562 106591 53281 106562 [(35521, 106563, 1)],
  Step.prime 106591, Step.prime 106619, Step.prime 106637, Step.prime 106663,
  Step.prime 106681
]
private lemma cert_chunk3 : checkChunk 105037 chunk3 106681 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 106703, Step.prime 106727, Step.prime 106753, Step.prime 106781,
  Step.prime 106801, Step.prime 106823,
  Step.gap 106824 106853 53419 106838 [(35617, 106851, 1)],
  Step.prime 106853, Step.prime 106877, Step.prime 106903, Step.prime 106921,
  Step.prime 106949, Step.prime 106963, Step.prime 106979, Step.prime 106993,
  Step.prime 107021, Step.prime 107033, Step.prime 107057, Step.prime 107077,
  Step.prime 107101, Step.prime 107123, Step.prime 107137,
  Step.gap 107142 107171 21433 107165 [(15307, 107149, 1), (15307, 107149, 2), (15307, 107149, 4), (15307, 107149, 5)],
  Step.prime 107171, Step.prime 107197, Step.prime 107209, Step.prime 107227,
  Step.prime 107251, Step.prime 107279,
  Step.gap 107280 107309 53653 107306 [(15329, 107303, 3)],
  Step.prime 107309, Step.prime 107323, Step.prime 107351, Step.prime 107377,
  Step.gap 107404 107441 21481 107405 [(2441, 107404, 8), (2441, 107404, 17), (2441, 107404, 26), (2441, 107404, 35)],
  Step.gap 107412 107441 35809 107427 [(8263, 107419, 4), (8263, 107419, 8)],
  Step.prime 107441, Step.prime 107467, Step.prime 107473,
  Step.gap 107478 107507 35831 107493 [(21499, 107495, 1), (21499, 107495, 3)],
  Step.prime 107507, Step.prime 107509,
  Step.gap 107534 107563 17923 107538 [(7681, 107534, 2), (7681, 107534, 4), (2029, 107537, 26), (7681, 107534, 9), (7681, 107534, 11)],
  Step.prime 107563, Step.prime 107581, Step.prime 107609, Step.prime 107621,
  Step.prime 107647, Step.prime 107671, Step.prime 107699, Step.prime 107719,
  Step.prime 107747, Step.prime 107773, Step.prime 107791,
  Step.gap 107798 107827 53899 107798 [(35933, 107799, 1)],
  Step.prime 107827, Step.prime 107843, Step.prime 107867, Step.prime 107881,
  Step.prime 107903, Step.prime 107927, Step.prime 107951, Step.prime 107971,
  Step.prime 107999, Step.prime 108023, Step.prime 108041, Step.prime 108061,
  Step.prime 108089, Step.prime 108109, Step.prime 108131, Step.prime 108139,
  Step.prime 108161, Step.prime 108187, Step.prime 108211, Step.prime 108233,
  Step.prime 108247, Step.prime 108271, Step.prime 108293, Step.prime 108301,
  Step.gap 108314 108343 54163 108326 [(36109, 108327, 1)],
  Step.prime 108343, Step.prime 108359
]
private lemma cert_chunk4 : checkChunk 106681 chunk4 108359 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 108379, Step.prime 108401, Step.prime 108421, Step.prime 108439,
  Step.prime 108463,
  Step.gap 108468 108497 36161 108483 [(15497, 108479, 2), (15497, 108479, 4)],
  Step.prime 108497, Step.prime 108517, Step.prime 108541, Step.prime 108557,
  Step.prime 108571, Step.prime 108587,
  Step.gap 108602 108631 13577 108616 [(10861, 108610, 1), (10861, 108610, 2), (10861, 108610, 3), (6389, 108613, 8), (10861, 108610, 6), (10861, 108610, 7), (10861, 108610, 8)],
  Step.prime 108631, Step.prime 108649, Step.prime 108677,
  Step.gap 108678 108707 54347 108694 [(36229, 108687, 1)],
  Step.prime 108707, Step.prime 108727, Step.prime 108751, Step.prime 108769,
  Step.prime 108793, Step.prime 108821, Step.prime 108827,
  Step.gap 108834 108863 54421 108842 [(21767, 108835, 2)],
  Step.prime 108863, Step.prime 108887, Step.prime 108907, Step.prime 108929,
  Step.prime 108949, Step.prime 108971, Step.prime 108991, Step.prime 109013,
  Step.prime 109037, Step.prime 109063, Step.prime 109073, Step.prime 109097,
  Step.prime 109121, Step.prime 109147, Step.prime 109171, Step.prime 109199,
  Step.prime 109211, Step.prime 109229, Step.prime 109253, Step.prime 109279,
  Step.prime 109303, Step.prime 109331, Step.prime 109357, Step.prime 109379,
  Step.prime 109397, Step.prime 109423, Step.prime 109451, Step.prime 109471,
  Step.prime 109481, Step.prime 109507, Step.prime 109519, Step.prime 109547,
  Step.prime 109567, Step.prime 109589, Step.prime 109609, Step.prime 109621,
  Step.prime 109639, Step.prime 109663, Step.prime 109673,
  Step.gap 109688 109717 54851 109702 [(36563, 109689, 1)],
  Step.prime 109717, Step.prime 109741, Step.prime 109751,
  Step.gap 109760 109789 54881 109762 [(36587, 109761, 1)],
  Step.prime 109789, Step.prime 109807, Step.prime 109831, Step.prime 109859,
  Step.prime 109883, Step.prime 109903, Step.prime 109919, Step.prime 109943,
  Step.prime 109961, Step.prime 109987,
  Step.gap 109988 110017 55001 110002 [(36671, 110013, 1)],
  Step.prime 110017, Step.prime 110039
]
private lemma cert_chunk5 : checkChunk 108359 chunk5 110039 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 110063, Step.prime 110083,
  Step.gap 110090 110119 55051 110102 [(36697, 110091, 1)],
  Step.prime 110119, Step.prime 110129,
  Step.gap 110132 110161 55079 110158 [(36713, 110139, 1)],
  Step.prime 110161, Step.prime 110183,
  Step.gap 110192 110221 55103 110206 [(22039, 110195, 2)],
  Step.prime 110221, Step.prime 110237, Step.prime 110261, Step.prime 110281,
  Step.prime 110291, Step.prime 110311, Step.prime 110339, Step.prime 110359,
  Step.gap 110386 110419 9199 110388 [(569, 110386, 16), (661, 110387, 27), (661, 110387, 41), (661, 110387, 55), (661, 110387, 69), (661, 110387, 83), (661, 110387, 97), (661, 110387, 111), (661, 110387, 125), (661, 110387, 139), (569, 110386, 177)],
  Step.gap 110390 110419 55207 110414 [(22079, 110395, 2)],
  Step.prime 110419, Step.prime 110441, Step.prime 110459, Step.prime 110479,
  Step.prime 110503, Step.prime 110527, Step.prime 110543, Step.prime 110569,
  Step.prime 110597, Step.prime 110623, Step.prime 110651,
  Step.gap 110652 110681 55339 110678 [(36887, 110661, 1)],
  Step.prime 110681,
  Step.gap 110682 110711 55351 110702 [(36901, 110703, 1)],
  Step.prime 110711, Step.prime 110731, Step.prime 110753, Step.prime 110777,
  Step.gap 110778 110807 55399 110798 [(36931, 110793, 1)],
  Step.prime 110807, Step.prime 110821, Step.prime 110849, Step.prime 110863,
  Step.prime 110881, Step.prime 110909, Step.prime 110933, Step.prime 110951,
  Step.prime 110977, Step.prime 110989,
  Step.gap 111000 111029 55501 111002 [(37003, 111009, 1)],
  Step.prime 111029, Step.prime 111053,
  Step.gap 111062 111091 55541 111082 [(37021, 111063, 1)],
  Step.prime 111091, Step.prime 111119, Step.prime 111143, Step.prime 111149,
  Step.gap 111158 111187 55589 111178 [(37057, 111171, 1)],
  Step.prime 111187, Step.prime 111211, Step.prime 111229, Step.prime 111253,
  Step.prime 111271,
  Step.gap 111272 111301 55639 111278 [(37097, 111291, 1)],
  Step.prime 111301, Step.prime 111323, Step.prime 111347, Step.prime 111373,
  Step.gap 111380 111409 55697 111394 [(22279, 111395, 2)],
  Step.prime 111409, Step.prime 111431, Step.prime 111443, Step.prime 111467,
  Step.prime 111493, Step.prime 111521, Step.prime 111539,
  Step.gap 111548 111577 37189 111567 [(15937, 111559, 2), (15937, 111559, 4)],
  Step.prime 111577, Step.prime 111599, Step.prime 111623, Step.prime 111641,
  Step.prime 111667
]
private lemma cert_chunk6 : checkChunk 110039 chunk6 111667 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 111668 111697 55843 111686 [(37223, 111669, 1)],
  Step.prime 111697, Step.prime 111721, Step.prime 111733, Step.prime 111751,
  Step.prime 111779, Step.prime 111799, Step.prime 111827, Step.prime 111847,
  Step.prime 111871, Step.prime 111893, Step.prime 111919,
  Step.gap 111920 111949 55967 111934 [(37313, 111939, 1)],
  Step.prime 111949, Step.prime 111977, Step.prime 111997, Step.prime 112019,
  Step.prime 112031,
  Step.gap 112032 112061 22409 112045 [(16007, 112049, 1), (16007, 112049, 2), (16007, 112049, 4), (16007, 112049, 5)],
  Step.prime 112061, Step.prime 112087, Step.prime 112111, Step.prime 112139,
  Step.prime 112163, Step.prime 112181, Step.prime 112207, Step.prime 112223,
  Step.prime 112249, Step.prime 112261, Step.prime 112289, Step.prime 112303,
  Step.prime 112331, Step.prime 112349, Step.prime 112363,
  Step.gap 112368 112397 37463 112389 [(28097, 112388, 1), (28097, 112388, 2)],
  Step.prime 112397, Step.prime 112403, Step.prime 112429,
  Step.gap 112430 112459 37483 112449 [(28111, 112444, 1), (28111, 112444, 2)],
  Step.prime 112459, Step.prime 112481, Step.prime 112507,
  Step.gap 112514 112543 56267 112534 [(37511, 112533, 1)],
  Step.prime 112543, Step.prime 112571, Step.prime 112589, Step.prime 112603,
  Step.prime 112621, Step.prime 112643, Step.prime 112663, Step.prime 112691,
  Step.gap 112712 112741 56359 112718 [(37573, 112719, 1)],
  Step.prime 112741, Step.prime 112759, Step.prime 112787, Step.prime 112807,
  Step.prime 112831, Step.prime 112859, Step.prime 112877, Step.prime 112901,
  Step.prime 112927, Step.prime 112951, Step.prime 112979, Step.prime 112997,
  Step.prime 113023, Step.prime 113051, Step.prime 113063, Step.prime 113089,
  Step.prime 113117, Step.prime 113143, Step.prime 113171, Step.prime 113189,
  Step.prime 113213, Step.prime 113233,
  Step.gap 113250 113279 56629 113258 [(22651, 113255, 2)],
  Step.prime 113279, Step.prime 113287,
  Step.gap 113298 113327 16187 113309 [(12589, 113301, 1), (12589, 113301, 2), (12589, 113301, 3), (12589, 113301, 5), (12589, 113301, 6), (12589, 113301, 7)],
  Step.prime 113327, Step.prime 113341, Step.prime 113363, Step.prime 113383
]
private lemma cert_chunk7 : checkChunk 111667 chunk7 113383 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.gap 113388 113417 56701 113402 [(37799, 113397, 1)],
  Step.prime 113417, Step.prime 113437, Step.prime 113453, Step.prime 113467,
  Step.prime 113489, Step.prime 113513, Step.prime 113539, Step.prime 113567,
  Step.prime 113591,
  Step.gap 113592 113621 56809 113618 [(37871, 113613, 1)],
  Step.prime 113621, Step.prime 113647, Step.prime 113657, Step.prime 113683,
  Step.gap 113688 113717 37897 113691 [(22741, 113705, 1), (22741, 113705, 3)],
  Step.prime 113717, Step.prime 113731, Step.prime 113759, Step.prime 113783,
  Step.prime 113809, Step.prime 113837, Step.prime 113843,
  Step.gap 113862 113891 37957 113871 [(16267, 113869, 2), (16267, 113869, 4)],
  Step.prime 113891, Step.prime 113909, Step.prime 113933, Step.prime 113957,
  Step.prime 113983, Step.prime 114001, Step.prime 114013, Step.prime 114041,
  Step.prime 114067, Step.prime 114089, Step.prime 114113,
  Step.gap 114114 114143 57059 114118 [(38047, 114141, 1)],
  Step.prime 114143, Step.prime 114167, Step.prime 114193, Step.prime 114221,
  Step.prime 114229,
  Step.gap 114230 114259 57119 114238 [(38083, 114249, 1)],
  Step.prime 114259, Step.prime 114281, Step.prime 114299, Step.prime 114319,
  Step.prime 114343, Step.prime 114371, Step.prime 114377,
  Step.gap 114378 114407 57203 114406 [(22877, 114385, 2)],
  Step.prime 114407, Step.prime 114419,
  Step.gap 114422 114451 57223 114446 [(38149, 114447, 1)],
  Step.prime 114451, Step.prime 114479, Step.prime 114493,
  Step.gap 114518 114547 57259 114518 [(647, 114519, 88)],
  Step.prime 114547, Step.prime 114571, Step.prime 114599, Step.prime 114617,
  Step.prime 114643, Step.prime 114671, Step.prime 114691, Step.prime 114713,
  Step.gap 114714 114743 57367 114734 [(38239, 114717, 1)],
  Step.prime 114743, Step.prime 114769, Step.prime 114797, Step.prime 114809,
  Step.prime 114833, Step.prime 114859, Step.prime 114883, Step.prime 114901,
  Step.prime 114913, Step.prime 114941, Step.prime 114967, Step.prime 114973,
  Step.prime 115001, Step.prime 115021,
  Step.gap 115028 115057 28759 115036 [(16433, 115031, 1), (16433, 115031, 3), (16433, 115031, 5)],
  Step.prime 115057
]
private lemma cert_chunk8 : checkChunk 113383 chunk8 115057 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 115079, Step.prime 115099, Step.prime 115127, Step.prime 115153,
  Step.prime 115163, Step.prime 115183, Step.prime 115211, Step.prime 115237,
  Step.prime 115259, Step.prime 115279, Step.prime 115303, Step.prime 115331,
  Step.prime 115343, Step.prime 115363,
  Step.gap 115370 115399 57689 115378 [(38461, 115383, 1)],
  Step.prime 115399, Step.prime 115421, Step.prime 115429,
  Step.gap 115430 115459 57727 115454 [(23087, 115435, 2)],
  Step.prime 115459, Step.prime 115471, Step.prime 115499, Step.prime 115523,
  Step.prime 115547, Step.prime 115571, Step.prime 115597, Step.prime 115613,
  Step.prime 115637, Step.prime 115663, Step.prime 115679, Step.prime 115693,
  Step.gap 115698 115727 57859 115718 [(38569, 115707, 1)],
  Step.prime 115727, Step.prime 115751, Step.prime 115777, Step.prime 115793,
  Step.prime 115811, Step.prime 115837, Step.prime 115861, Step.prime 115883,
  Step.prime 115903, Step.prime 115931, Step.prime 115933,
  Step.gap 115934 115963 57977 115954 [(38653, 115959, 1)],
  Step.prime 115963, Step.prime 115987, Step.prime 116009, Step.prime 116027,
  Step.prime 116047,
  Step.gap 116060 116089 58031 116062 [(5527, 116067, 10)],
  Step.prime 116089, Step.prime 116113, Step.prime 116141, Step.prime 116167,
  Step.prime 116191, Step.prime 116201,
  Step.gap 116210 116239 58111 116222 [(38737, 116211, 1)],
  Step.prime 116239, Step.prime 116257, Step.prime 116279, Step.prime 116293,
  Step.gap 116300 116329 58153 116306 [(38767, 116301, 1)],
  Step.prime 116329, Step.prime 116351, Step.prime 116371, Step.prime 116387,
  Step.prime 116411, Step.prime 116437, Step.prime 116461, Step.prime 116483,
  Step.prime 116507, Step.prime 116533, Step.prime 116549,
  Step.gap 116550 116579 38851 116553 [(23311, 116555, 1), (23311, 116555, 3)],
  Step.prime 116579, Step.prime 116593,
  Step.gap 116610 116639 58309 116618 [(38873, 116619, 1)],
  Step.prime 116639, Step.prime 116663, Step.prime 116689, Step.prime 116707
]
private lemma cert_chunk9 : checkChunk 115057 chunk9 116707 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 116731, Step.prime 116747,
  Step.gap 116760 116789 38923 116769 [(29191, 116764, 1), (29191, 116764, 2)],
  Step.prime 116789, Step.prime 116803, Step.prime 116827, Step.prime 116849,
  Step.prime 116867, Step.prime 116881, Step.prime 116903, Step.prime 116929,
  Step.prime 116953, Step.prime 116981, Step.prime 116993, Step.prime 117017,
  Step.prime 117043, Step.prime 117071,
  Step.gap 117072 117101 58549 117098 [(23417, 117085, 2)],
  Step.prime 117101, Step.prime 117127, Step.prime 117133,
  Step.gap 117134 117163 58579 117158 [(39047, 117141, 1)],
  Step.prime 117163, Step.prime 117191, Step.prime 117209, Step.prime 117223,
  Step.prime 117251, Step.prime 117269, Step.prime 117281, Step.prime 117307,
  Step.prime 117331, Step.prime 117353, Step.prime 117373, Step.prime 117389,
  Step.prime 117413, Step.prime 117437, Step.prime 117443,
  Step.gap 117468 117497 39157 117471 [(3671, 117472, 10), (3671, 117472, 21)],
  Step.prime 117497, Step.prime 117517, Step.prime 117541, Step.prime 117563,
  Step.prime 117577,
  Step.gap 117588 117617 39199 117597 [(29401, 117604, 1), (29401, 117604, 2)],
  Step.prime 117617, Step.prime 117643, Step.prime 117671, Step.prime 117679,
  Step.prime 117703, Step.prime 117731, Step.prime 117757, Step.prime 117779,
  Step.prime 117797, Step.prime 117811, Step.prime 117839, Step.prime 117851,
  Step.prime 117877, Step.prime 117899, Step.prime 117917, Step.prime 117937,
  Step.prime 117959, Step.prime 117979, Step.prime 117991,
  Step.gap 118004 118033 59009 118018 [(23603, 118015, 2)],
  Step.prime 118033, Step.prime 118061, Step.prime 118081, Step.prime 118093,
  Step.gap 118098 118127 59053 118106 [(39373, 118119, 1)],
  Step.prime 118127, Step.prime 118147, Step.prime 118171, Step.prime 118189,
  Step.prime 118213, Step.prime 118219, Step.prime 118247, Step.prime 118273,
  Step.prime 118297,
  Step.gap 118314 118343 59159 118318 [(39439, 118317, 1)],
  Step.prime 118343, Step.prime 118369, Step.prime 118387
]
private lemma cert_chunk10 : checkChunk 116707 chunk10 118387 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 118411, Step.prime 118429, Step.prime 118457, Step.prime 118471,
  Step.prime 118493,
  Step.gap 118500 118529 39503 118509 [(29629, 118516, 1), (29629, 118516, 2)],
  Step.prime 118529, Step.prime 118549, Step.prime 118571, Step.prime 118589,
  Step.prime 118603, Step.prime 118621, Step.prime 118633, Step.prime 118661,
  Step.prime 118687, Step.prime 118709, Step.prime 118717, Step.prime 118739,
  Step.prime 118757,
  Step.gap 118758 118787 59393 118786 [(23753, 118765, 2)],
  Step.prime 118787, Step.prime 118801, Step.prime 118819, Step.prime 118843,
  Step.prime 118861, Step.prime 118873, Step.prime 118901, Step.prime 118927,
  Step.prime 118931,
  Step.gap 118938 118967 59473 118946 [(23789, 118945, 2)],
  Step.prime 118967, Step.prime 118973,
  Step.gap 118998 119027 39667 119001 [(937, 118999, 42), (937, 118999, 84)],
  Step.prime 119027, Step.prime 119047, Step.prime 119069, Step.prime 119089,
  Step.prime 119107, Step.prime 119131, Step.prime 119159, Step.prime 119183,
  Step.prime 119191,
  Step.gap 119198 119227 39733 119199 [(29803, 119212, 1), (29803, 119212, 2)],
  Step.prime 119227, Step.prime 119243, Step.prime 119267, Step.prime 119293,
  Step.prime 119321,
  Step.gap 119330 119359 59671 119342 [(39779, 119337, 1)],
  Step.prime 119359, Step.prime 119363, Step.prime 119389, Step.prime 119417,
  Step.prime 119429, Step.prime 119447,
  Step.gap 119460 119489 39821 119463 [(29867, 119468, 1), (29867, 119468, 2)],
  Step.prime 119489, Step.prime 119513, Step.prime 119533, Step.prime 119557,
  Step.prime 119569, Step.prime 119591, Step.prime 119617, Step.prime 119633,
  Step.prime 119659, Step.prime 119687, Step.prime 119701, Step.prime 119723,
  Step.prime 119747, Step.prime 119773, Step.prime 119797, Step.prime 119813,
  Step.prime 119839, Step.prime 119851, Step.prime 119869, Step.prime 119891,
  Step.gap 119892 119921 59957 119914 [(39971, 119913, 1)],
  Step.prime 119921, Step.prime 119929, Step.prime 119953, Step.prime 119981,
  Step.prime 119993
]
private lemma cert_chunk11 : checkChunk 118387 chunk11 119993 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 120017, Step.prime 120041, Step.prime 120067, Step.prime 120091,
  Step.prime 120103, Step.prime 120121,
  Step.gap 120128 120157 24029 120145 [(20023, 120138, 1), (20023, 120138, 2), (20023, 120138, 3), (20023, 120138, 4)],
  Step.prime 120157, Step.prime 120181, Step.prime 120209, Step.prime 120233,
  Step.prime 120247,
  Step.gap 120248 120277 60133 120266 [(40087, 120261, 1)],
  Step.prime 120277, Step.prime 120299, Step.prime 120319, Step.prime 120331,
  Step.prime 120349, Step.prime 120371, Step.prime 120397, Step.prime 120413,
  Step.prime 120431,
  Step.gap 120444 120473 60223 120446 [(40153, 120459, 1)],
  Step.prime 120473,
  Step.gap 120474 120503 60251 120502 [(40163, 120489, 1)],
  Step.prime 120503, Step.prime 120511, Step.prime 120539, Step.prime 120563,
  Step.prime 120587, Step.prime 120607, Step.prime 120623, Step.prime 120647,
  Step.prime 120671, Step.prime 120691, Step.prime 120713, Step.prime 120739,
  Step.prime 120767, Step.prime 120779,
  Step.gap 120782 120811 60397 120794 [(17257, 120799, 3)],
  Step.prime 120811, Step.prime 120833, Step.prime 120851, Step.prime 120877,
  Step.prime 120899, Step.prime 120919, Step.prime 120947,
  Step.gap 120948 120977 30241 120964 [(20161, 120966, 1), (13441, 120969, 4), (20161, 120966, 4)],
  Step.prime 120977, Step.prime 121001, Step.prime 121021, Step.prime 121039,
  Step.prime 121067, Step.prime 121081,
  Step.gap 121094 121123 20183 121098 [(15137, 121096, 1), (15137, 121096, 2), (1459, 121097, 41), (15137, 121096, 5), (15137, 121096, 6)],
  Step.prime 121123, Step.prime 121151, Step.prime 121171, Step.prime 121189,
  Step.gap 121200 121229 60607 121214 [(8081, 121215, 7)],
  Step.prime 121229,
  Step.gap 121230 121259 60623 121246 [(24251, 121255, 2)],
  Step.prime 121259, Step.prime 121283, Step.prime 121309, Step.prime 121333,
  Step.prime 121357, Step.prime 121379, Step.prime 121403, Step.prime 121421,
  Step.prime 121447, Step.prime 121469, Step.prime 121493, Step.prime 121507,
  Step.prime 121531, Step.prime 121559, Step.prime 121579, Step.prime 121607,
  Step.prime 121633, Step.prime 121661, Step.prime 121687
]
private lemma cert_chunk12 : checkChunk 119993 chunk12 121687 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 121711, Step.prime 121727,
  Step.gap 121734 121763 60869 121738 [(40583, 121749, 1)],
  Step.prime 121763, Step.prime 121789,
  Step.gap 121814 121843 15227 121816 [(2707, 121815, 5), (2707, 121815, 11), (2707, 121815, 16), (2707, 121815, 22), (2707, 121815, 28), (2707, 121815, 33), (2707, 121815, 39)],
  Step.prime 121843, Step.prime 121867, Step.prime 121889, Step.prime 121909,
  Step.prime 121937, Step.prime 121963, Step.prime 121967, Step.prime 121993,
  Step.prime 122021, Step.prime 122041, Step.prime 122069, Step.prime 122081,
  Step.prime 122099, Step.prime 122117, Step.prime 122131, Step.prime 122149,
  Step.prime 122173, Step.prime 122201, Step.prime 122219, Step.prime 122231,
  Step.prime 122251, Step.prime 122279, Step.prime 122299, Step.prime 122327,
  Step.prime 122347, Step.prime 122363, Step.prime 122389, Step.prime 122401,
  Step.gap 122414 122443 61211 122422 [(17489, 122423, 3)],
  Step.prime 122443, Step.prime 122471, Step.prime 122497, Step.prime 122509,
  Step.prime 122533, Step.prime 122561, Step.prime 122579, Step.prime 122599,
  Step.prime 122611,
  Step.gap 122622 122651 40879 122637 [(24527, 122635, 1), (24527, 122635, 3)],
  Step.prime 122651, Step.prime 122663,
  Step.gap 122664 122693 61343 122686 [(40897, 122691, 1)],
  Step.prime 122693, Step.prime 122719, Step.prime 122743, Step.prime 122761,
  Step.prime 122789,
  Step.gap 122790 122819 61409 122818 [(40939, 122817, 1)],
  Step.prime 122819, Step.prime 122839, Step.prime 122867, Step.prime 122891,
  Step.gap 122892 122921 40973 122919 [(30727, 122908, 1), (30727, 122908, 2)],
  Step.prime 122921, Step.prime 122939, Step.prime 122963, Step.prime 122971,
  Step.gap 122972 123001 61493 122986 [(40993, 122979, 1)],
  Step.prime 123001, Step.prime 123017, Step.prime 123031, Step.prime 123059,
  Step.prime 123083, Step.prime 123091, Step.prime 123113, Step.prime 123127,
  Step.prime 123143, Step.prime 123169, Step.prime 123191, Step.prime 123217,
  Step.prime 123239, Step.prime 123259, Step.prime 123269, Step.prime 123289,
  Step.prime 123311, Step.prime 123323
]
private lemma cert_chunk13 : checkChunk 121687 chunk13 123323 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 123341,
  Step.gap 123344 123373 61681 123362 [(41117, 123351, 1)],
  Step.prime 123373, Step.prime 123401, Step.prime 123427, Step.prime 123449,
  Step.prime 123457, Step.prime 123479, Step.prime 123503, Step.prime 123527,
  Step.prime 123553, Step.prime 123581, Step.prime 123601, Step.prime 123619,
  Step.prime 123637, Step.prime 123661, Step.prime 123677, Step.prime 123701,
  Step.prime 123727, Step.prime 123737, Step.prime 123757,
  Step.gap 123758 123787 61879 123758 [(41257, 123771, 1)],
  Step.prime 123787, Step.prime 123803, Step.prime 123829, Step.prime 123853,
  Step.prime 123863, Step.prime 123887, Step.prime 123911, Step.prime 123931,
  Step.prime 123953, Step.prime 123979, Step.prime 124001, Step.prime 124021,
  Step.gap 124038 124067 24809 124045 [(10337, 124044, 2), (10337, 124044, 4), (10337, 124044, 7), (10337, 124044, 9)],
  Step.prime 124067, Step.prime 124087, Step.prime 124097, Step.prime 124123,
  Step.prime 124147, Step.prime 124171, Step.prime 124199, Step.prime 124213,
  Step.prime 124231, Step.prime 124249, Step.prime 124277, Step.prime 124303,
  Step.prime 124309, Step.prime 124337, Step.prime 124363, Step.prime 124367,
  Step.gap 124386 124427 20731 124386 [(8293, 124395, 2), (6547, 124393, 6), (8293, 124395, 7), (6547, 124393, 12), (8293, 124395, 12)],
  Step.gap 124398 124427 62207 124414 [(41467, 124401, 1)],
  Step.prime 124427, Step.prime 124447, Step.prime 124471, Step.prime 124493,
  Step.prime 124513, Step.prime 124541, Step.prime 124567, Step.prime 124577,
  Step.prime 124601,
  Step.gap 124604 124633 62311 124622 [(41543, 124629, 1)],
  Step.prime 124633, Step.prime 124643, Step.prime 124669, Step.prime 124693,
  Step.prime 124721, Step.prime 124739, Step.prime 124759, Step.prime 124783,
  Step.prime 124799, Step.prime 124823, Step.prime 124847, Step.prime 124853,
  Step.gap 124868 124897 41627 124881 [(31219, 124876, 1), (31219, 124876, 2)],
  Step.prime 124897, Step.prime 124919,
  Step.gap 124922 124951 62473 124946 [(41647, 124941, 1)],
  Step.prime 124951, Step.prime 124979, Step.prime 125003
]
private lemma cert_chunk14 : checkChunk 123323 chunk14 125000 = true := by
  decide +kernel

private theorem erdos_677_m_100000_to_124999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 100000 ≤ m) (hm_hi : m < 125000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 101701
  · exact checkChunk_sound chunk0 100000 101701 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 103307
    · exact checkChunk_sound chunk1 101701 103307 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 105037
      · exact checkChunk_sound chunk2 103307 105037 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 106681
        · exact checkChunk_sound chunk3 105037 106681 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 108359
          · exact checkChunk_sound chunk4 106681 108359 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 110039
            · exact checkChunk_sound chunk5 108359 110039 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 111667
              · exact checkChunk_sound chunk6 110039 111667 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 113383
                · exact checkChunk_sound chunk7 111667 113383 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 115057
                  · exact checkChunk_sound chunk8 113383 115057 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 116707
                    · exact checkChunk_sound chunk9 115057 116707 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 118387
                      · exact checkChunk_sound chunk10 116707 118387 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 119993
                        · exact checkChunk_sound chunk11 118387 119993 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 121687
                          · exact checkChunk_sound chunk12 119993 121687 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 123323
                            · exact checkChunk_sound chunk13 121687 123323 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 123323 125000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_100000_to_124999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
