import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [350000, 375000)` for all `29 <= k` using a 1240-step
prime-ladder and multi-witness gap certificate (1060 prime steps, 180 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 310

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 376000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 310) * (3 + 2 * 310) := by omega
    have hnodiv := noDivFrom_sound n 310 3 h (by omega) hbound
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
    decide (p2 < 376000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 376000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 376000) &&
    isPrimeFast pNext &&
    decide (p1 < 376000) && isPrimeFast p1 &&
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
  Step.prime 350029, Step.prime 350039,
  Step.gap 350058 350087 116689 350067 [(87517, 350068, 1), (87517, 350068, 2)],
  Step.prime 350087, Step.prime 350111, Step.prime 350137, Step.prime 350159,
  Step.prime 350179, Step.prime 350191, Step.prime 350219, Step.prime 350237,
  Step.prime 350257, Step.prime 350281, Step.prime 350293,
  Step.gap 350318 350347 8147 350321 [(6869, 350319, 1), (6869, 350319, 2), (6869, 350319, 3), (6869, 350319, 4), (6869, 350319, 5), (6869, 350319, 7), (6869, 350319, 8), (6869, 350319, 9), (6869, 350319, 10), (6869, 350319, 11), (6869, 350319, 13), (6869, 350319, 14), (6869, 350319, 15), (6869, 350319, 16), (6869, 350319, 17), (6869, 350319, 18), (6869, 350319, 20), (6869, 350319, 21), (6869, 350319, 22), (6869, 350319, 23), (6869, 350319, 24), (6869, 350319, 26), (6869, 350319, 27), (6869, 350319, 28), (6869, 350319, 29), (6869, 350319, 30), (6869, 350319, 32), (6869, 350319, 33), (6869, 350319, 34), (6869, 350319, 35), (6869, 350319, 36), (6869, 350319, 37), (6869, 350319, 39), (6869, 350319, 40), (6869, 350319, 41), (6869, 350319, 42), (6869, 350319, 43), (6869, 350319, 45), (6869, 350319, 46), (6869, 350319, 47), (6869, 350319, 48), (6869, 350319, 49)],
  Step.prime 350347, Step.prime 350351, Step.prime 350377, Step.prime 350381,
  Step.gap 350382 350411 116803 350409 [(70079, 350395, 1), (70079, 350395, 3)],
  Step.prime 350411, Step.prime 350437, Step.prime 350459,
  Step.gap 350474 350503 116827 350481 [(50069, 350483, 2), (50069, 350483, 4)],
  Step.prime 350503, Step.prime 350521, Step.prime 350549, Step.prime 350563,
  Step.prime 350587, Step.prime 350593, Step.prime 350621, Step.prime 350629,
  Step.prime 350657, Step.prime 350677, Step.prime 350699, Step.prime 350719,
  Step.prime 350747, Step.prime 350771, Step.prime 350789, Step.prime 350809,
  Step.gap 350814 350843 175411 350822 [(70163, 350815, 2)],
  Step.prime 350843, Step.prime 350869, Step.prime 350891, Step.prime 350899,
  Step.gap 350912 350941 175463 350926 [(70183, 350915, 2)],
  Step.prime 350941, Step.prime 350963, Step.prime 350989, Step.prime 351011,
  Step.prime 351037, Step.prime 351061, Step.prime 351079, Step.prime 351097,
  Step.prime 351121, Step.prime 351133, Step.prime 351157, Step.prime 351179,
  Step.gap 351188 351217 175601 351202 [(70241, 351205, 2)],
  Step.prime 351217, Step.prime 351229, Step.prime 351257, Step.prime 351269,
  Step.prime 351293, Step.prime 351311,
  Step.gap 351312 351341 175663 351326 [(117109, 351327, 1)],
  Step.prime 351341, Step.prime 351361, Step.prime 351383, Step.prime 351401,
  Step.prime 351427, Step.prime 351437, Step.prime 351457, Step.prime 351479,
  Step.prime 351503, Step.prime 351529, Step.prime 351551, Step.prime 351563,
  Step.prime 351587, Step.prime 351599,
  Step.gap 351614 351643 175811 351622 [(117209, 351627, 1)],
  Step.prime 351643
]
private lemma cert_chunk0 : checkChunk 350000 chunk0 351643 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 351667, Step.prime 351691, Step.prime 351707, Step.prime 351733,
  Step.prime 351751, Step.prime 351779, Step.prime 351803, Step.prime 351829,
  Step.prime 351851, Step.prime 351863, Step.prime 351887, Step.prime 351913,
  Step.prime 351931, Step.prime 351959, Step.prime 351971, Step.prime 351991,
  Step.prime 352007, Step.prime 352021, Step.prime 352049, Step.prime 352073,
  Step.prime 352097, Step.prime 352123, Step.prime 352133,
  Step.gap 352152 352181 176081 352162 [(13043, 352161, 13)],
  Step.prime 352181, Step.prime 352201, Step.prime 352229, Step.prime 352249,
  Step.prime 352273, Step.prime 352301, Step.prime 352327, Step.prime 352349,
  Step.prime 352369, Step.prime 352381, Step.prime 352409, Step.prime 352423,
  Step.prime 352441, Step.prime 352463, Step.prime 352489, Step.prime 352511,
  Step.prime 352523, Step.prime 352549,
  Step.gap 352550 352579 117517 352551 [(44071, 352568, 2), (44071, 352568, 5)],
  Step.prime 352579, Step.prime 352607, Step.prime 352633, Step.prime 352661,
  Step.gap 352662 352691 176333 352666 [(117563, 352689, 1)],
  Step.prime 352691, Step.prime 352711, Step.prime 352739, Step.prime 352757,
  Step.prime 352771,
  Step.gap 352784 352813 39199 352791 [(35279, 352790, 1), (35279, 352790, 2), (35279, 352790, 3), (35279, 352790, 4), (35279, 352790, 5), (35279, 352790, 6), (35279, 352790, 7), (35279, 352790, 8)],
  Step.prime 352813, Step.prime 352841, Step.prime 352867, Step.prime 352883,
  Step.prime 352909, Step.prime 352931, Step.prime 352951, Step.prime 352973,
  Step.prime 352991, Step.prime 353011, Step.prime 353021, Step.prime 353047,
  Step.prime 353069, Step.prime 353081, Step.prime 353099, Step.prime 353123,
  Step.prime 353149, Step.prime 353173, Step.prime 353201, Step.prime 353203,
  Step.gap 353208 353237 176611 353222 [(50461, 353227, 3)],
  Step.prime 353237, Step.prime 353263,
  Step.gap 353264 353293 176641 353282 [(117763, 353289, 1)],
  Step.prime 353293, Step.prime 353321, Step.prime 353341, Step.prime 353359,
  Step.gap 353360 353389 117787 353361 [(44171, 353368, 2), (44171, 353368, 5)]
]
private lemma cert_chunk1 : checkChunk 351643 chunk1 353360 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 353389, Step.prime 353411, Step.prime 353429, Step.prime 353453,
  Step.prime 353473, Step.prime 353501, Step.prime 353527, Step.prime 353531,
  Step.prime 353557, Step.prime 353567,
  Step.gap 353574 353603 176797 353594 [(70717, 353585, 2)],
  Step.prime 353603, Step.prime 353629, Step.prime 353657, Step.prime 353681,
  Step.prime 353699, Step.prime 353711, Step.prime 353737, Step.prime 353747,
  Step.prime 353767, Step.prime 353783, Step.prime 353807, Step.prime 353833,
  Step.gap 353838 353867 176927 353854 [(70769, 353845, 2)],
  Step.prime 353867, Step.prime 353891, Step.prime 353917, Step.prime 353939,
  Step.prime 353963,
  Step.gap 353972 354001 176989 353978 [(117991, 353973, 1)],
  Step.prime 354001, Step.prime 354023, Step.prime 354047, Step.prime 354073,
  Step.prime 354097, Step.prime 354121, Step.prime 354149, Step.prime 354169,
  Step.prime 354181, Step.prime 354209,
  Step.gap 354218 354247 177113 354226 [(39359, 354231, 4)],
  Step.prime 354247, Step.prime 354271,
  Step.gap 354272 354301 118093 354279 [(27253, 354289, 4), (27253, 354289, 8)],
  Step.prime 354301, Step.prime 354329, Step.prime 354353, Step.prime 354377,
  Step.prime 354401, Step.prime 354421, Step.prime 354443, Step.prime 354469,
  Step.prime 354479,
  Step.gap 354504 354533 118169 354507 [(70901, 354505, 1), (70901, 354505, 3)],
  Step.prime 354533, Step.prime 354553, Step.prime 354581, Step.prime 354587,
  Step.gap 354590 354619 177301 354602 [(70921, 354605, 2)],
  Step.prime 354619, Step.prime 354647, Step.prime 354667, Step.prime 354689,
  Step.prime 354703, Step.prime 354727, Step.prime 354751, Step.prime 354779,
  Step.prime 354799,
  Step.gap 354800 354829 177409 354818 [(118273, 354819, 1)],
  Step.prime 354829, Step.prime 354847, Step.prime 354869, Step.prime 354883,
  Step.prime 354911,
  Step.gap 354924 354953 177467 354934 [(14197, 354925, 12)],
  Step.prime 354953, Step.prime 354979, Step.prime 355007, Step.prime 355031,
  Step.prime 355057, Step.prime 355073, Step.prime 355099, Step.prime 355127
]
private lemma cert_chunk2 : checkChunk 353360 chunk2 355127 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 355139,
  Step.gap 355142 355171 118387 355161 [(88789, 355156, 1), (88789, 355156, 2)],
  Step.prime 355171, Step.prime 355193, Step.prime 355211,
  Step.gap 355232 355261 118411 355233 [(9601, 355237, 12), (9601, 355237, 24)],
  Step.prime 355261,
  Step.gap 355268 355297 118429 355287 [(88819, 355276, 1), (88819, 355276, 2)],
  Step.prime 355297, Step.prime 355321, Step.prime 355343, Step.prime 355363,
  Step.prime 355379,
  Step.gap 355388 355417 118463 355389 [(71081, 355405, 1), (71081, 355405, 3)],
  Step.prime 355417, Step.prime 355441, Step.prime 355463, Step.prime 355483,
  Step.prime 355507, Step.prime 355529, Step.prime 355549, Step.prime 355573,
  Step.prime 355591, Step.prime 355609, Step.prime 355633, Step.prime 355651,
  Step.prime 355679, Step.prime 355697, Step.prime 355723,
  Step.gap 355724 355753 118583 355749 [(88937, 355748, 1), (88937, 355748, 2)],
  Step.prime 355753, Step.prime 355777, Step.prime 355799, Step.prime 355819,
  Step.prime 355847, Step.prime 355867, Step.prime 355891, Step.prime 355913,
  Step.prime 355939, Step.prime 355967, Step.prime 355969,
  Step.gap 355994 356023 59333 355998 [(1459, 355996, 40), (1459, 355996, 81), (487, 355997, 365), (1459, 355996, 162), (1459, 355996, 203)],
  Step.prime 356023, Step.prime 356039,
  Step.gap 356048 356077 118687 356061 [(89017, 356068, 1), (89017, 356068, 2)],
  Step.prime 356077, Step.prime 356101, Step.prime 356129, Step.prime 356143,
  Step.prime 356171, Step.prime 356197, Step.prime 356219, Step.prime 356243,
  Step.prime 356263, Step.prime 356287, Step.prime 356311, Step.prime 356333,
  Step.prime 356351,
  Step.gap 356358 356387 178187 356374 [(118787, 356361, 1)],
  Step.prime 356387, Step.prime 356399,
  Step.gap 356412 356441 178207 356414 [(23761, 356415, 7)],
  Step.prime 356441, Step.prime 356467, Step.prime 356479, Step.prime 356501,
  Step.prime 356509, Step.prime 356533, Step.prime 356561, Step.prime 356579,
  Step.prime 356591,
  Step.gap 356592 356621 178307 356614 [(118873, 356619, 1)],
  Step.prime 356621, Step.prime 356647, Step.prime 356663,
  Step.gap 356664 356693 178333 356666 [(118897, 356691, 1)],
  Step.prime 356693, Step.prime 356701,
  Step.gap 356702 356731 178361 356722 [(118907, 356721, 1)],
  Step.prime 356731, Step.prime 356749, Step.prime 356761
]
private lemma cert_chunk3 : checkChunk 355127 chunk3 356761 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 356774 356803 178393 356786 [(118927, 356781, 1)],
  Step.prime 356803, Step.prime 356831,
  Step.gap 356840 356869 89213 356852 [(32441, 356851, 2), (32441, 356851, 5), (32441, 356851, 8)],
  Step.prime 356869, Step.prime 356893,
  Step.gap 356898 356927 118973 356919 [(89227, 356908, 1), (89227, 356908, 2)],
  Step.prime 356927, Step.prime 356947, Step.prime 356969, Step.prime 356989,
  Step.prime 356999,
  Step.gap 357002 357031 178513 357026 [(51001, 357007, 3)],
  Step.prime 357031, Step.prime 357047, Step.prime 357073, Step.prime 357083,
  Step.prime 357109, Step.prime 357131, Step.prime 357139,
  Step.gap 357140 357169 178571 357142 [(119047, 357141, 1)],
  Step.prime 357169, Step.prime 357197, Step.prime 357211, Step.prime 357239,
  Step.prime 357263, Step.prime 357283, Step.prime 357293, Step.prime 357319,
  Step.prime 357347, Step.prime 357359, Step.prime 357377, Step.prime 357389,
  Step.gap 357392 357421 178697 357394 [(119131, 357393, 1)],
  Step.prime 357421, Step.prime 357437,
  Step.gap 357444 357473 89363 357452 [(23831, 357465, 3), (23831, 357465, 7), (23831, 357465, 11)],
  Step.prime 357473,
  Step.gap 357474 357503 119159 357477 [(89371, 357484, 1), (89371, 357484, 2)],
  Step.prime 357503, Step.prime 357517,
  Step.gap 357522 357551 119179 357537 [(89381, 357524, 1), (89381, 357524, 2)],
  Step.prime 357551, Step.prime 357571, Step.prime 357593, Step.prime 357619,
  Step.gap 357620 357649 178819 357638 [(71527, 357635, 2)],
  Step.prime 357649, Step.prime 357677, Step.prime 357703, Step.prime 357727,
  Step.prime 357739, Step.prime 357767, Step.prime 357793, Step.prime 357817,
  Step.prime 357839, Step.prime 357859, Step.prime 357883,
  Step.gap 357884 357913 178951 357902 [(119299, 357897, 1)],
  Step.prime 357913,
  Step.gap 357938 357967 18839 357941 [(1627, 357940, 11), (1627, 357940, 23), (1627, 357940, 34), (1627, 357940, 46), (1627, 357940, 57), (1627, 357940, 69), (1627, 357940, 81), (1627, 357940, 92), (1627, 357940, 104), (1627, 357940, 115), (1627, 357940, 127), (1627, 357940, 138), (1627, 357940, 150), (1627, 357940, 162), (1627, 357940, 173), (1627, 357940, 185), (1627, 357940, 196), (1627, 357940, 208)],
  Step.prime 357967, Step.prime 357989, Step.prime 357997,
  Step.gap 358002 358031 89501 358004 [(59671, 358026, 1), (39779, 358011, 4), (59671, 358026, 4)],
  Step.prime 358031, Step.prime 358051, Step.prime 358079, Step.prime 358103,
  Step.prime 358109,
  Step.gap 358124 358153 89533 358132 [(8527, 358134, 10), (4651, 358127, 38), (8527, 358134, 31)],
  Step.prime 358153, Step.prime 358181, Step.prime 358201, Step.prime 358229,
  Step.prime 358243,
  Step.gap 358244 358273 119419 358257 [(89567, 358268, 1), (89567, 358268, 2)],
  Step.prime 358273, Step.prime 358301, Step.prime 358327, Step.prime 358349,
  Step.prime 358373,
  Step.gap 358388 358417 89599 358396 [(51199, 358393, 1), (51199, 358393, 3), (51199, 358393, 5)]
]
private lemma cert_chunk4 : checkChunk 356761 chunk4 358388 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 358417, Step.prime 358441, Step.prime 358459, Step.prime 358487,
  Step.prime 358499,
  Step.gap 358502 358531 179261 358522 [(119503, 358509, 1)],
  Step.prime 358531, Step.prime 358541,
  Step.gap 358542 358571 179281 358562 [(71713, 358565, 2)],
  Step.prime 358571, Step.prime 358597, Step.prime 358613, Step.prime 358637,
  Step.gap 358638 358667 179327 358654 [(119551, 358653, 1)],
  Step.prime 358667, Step.prime 358691, Step.prime 358711, Step.prime 358733,
  Step.prime 358753, Step.prime 358769, Step.prime 358793, Step.prime 358811,
  Step.prime 358829, Step.prime 358847, Step.prime 358867, Step.prime 358879,
  Step.prime 358907, Step.prime 358931, Step.prime 358951, Step.prime 358979,
  Step.prime 359003, Step.prime 359027, Step.prime 359041, Step.prime 359069,
  Step.gap 359072 359101 179549 359098 [(119699, 359097, 1)],
  Step.prime 359101, Step.prime 359129, Step.prime 359153, Step.prime 359171,
  Step.gap 359178 359207 179593 359186 [(71837, 359185, 2)],
  Step.prime 359207, Step.prime 359231, Step.prime 359243, Step.prime 359267,
  Step.prime 359291, Step.prime 359311, Step.prime 359327, Step.prime 359353,
  Step.prime 359377, Step.prime 359389, Step.prime 359417, Step.prime 359441,
  Step.prime 359449, Step.prime 359477, Step.prime 359501, Step.prime 359509,
  Step.gap 359510 359539 119839 359517 [(51361, 359527, 2), (51361, 359527, 4)],
  Step.prime 359539, Step.prime 359563, Step.prime 359587, Step.prime 359599,
  Step.prime 359621, Step.prime 359641, Step.prime 359663,
  Step.gap 359672 359701 119891 359673 [(89923, 359692, 1), (89923, 359692, 2)],
  Step.prime 359701, Step.prime 359719, Step.prime 359747, Step.prime 359767,
  Step.prime 359783,
  Step.gap 359808 359837 39979 359811 [(3911, 359812, 10), (3911, 359812, 20), (3911, 359812, 30), (3911, 359812, 40), (3911, 359812, 51), (3911, 359812, 61), (3911, 359812, 71), (3911, 359812, 81)],
  Step.prime 359837, Step.prime 359851, Step.prime 359869, Step.prime 359897,
  Step.prime 359911, Step.prime 359929,
  Step.gap 359952 359981 89989 359956 [(27689, 359957, 3), (27689, 359957, 6), (27689, 359957, 9)],
  Step.prime 359981, Step.prime 360007, Step.prime 360023, Step.prime 360049,
  Step.prime 360071
]
private lemma cert_chunk5 : checkChunk 358388 chunk5 360071 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 360091,
  Step.gap 360118 360163 16369 360118 [(3001, 360120, 5), (3001, 360120, 10), (3001, 360120, 16), (3001, 360120, 21), (3001, 360120, 27), (3001, 360120, 32), (3001, 360120, 38), (3001, 360120, 43), (3001, 360120, 49), (3001, 360120, 54), (2749, 360119, 65), (3001, 360120, 65), (3001, 360120, 70), (3001, 360120, 76), (3001, 360120, 81), (3001, 360120, 87), (3001, 360120, 92), (3001, 360120, 98), (3001, 360120, 103), (3001, 360120, 109), (3001, 360120, 114)],
  Step.gap 360134 360163 180073 360146 [(120049, 360147, 1)],
  Step.prime 360163, Step.prime 360187, Step.prime 360197, Step.prime 360223,
  Step.prime 360233, Step.prime 360257, Step.prime 360277, Step.prime 360293,
  Step.prime 360317, Step.prime 360337,
  Step.gap 360362 360391 180181 360362 [(120121, 360363, 1)],
  Step.prime 360391, Step.prime 360407, Step.prime 360421, Step.prime 360439,
  Step.prime 360461,
  Step.gap 360468 360497 180241 360482 [(120163, 360489, 1)],
  Step.prime 360497, Step.prime 360511,
  Step.gap 360512 360541 180263 360526 [(72103, 360515, 2)],
  Step.prime 360541, Step.prime 360551,
  Step.gap 360560 360589 180289 360578 [(120193, 360579, 1)],
  Step.prime 360589, Step.prime 360611, Step.prime 360637, Step.prime 360653,
  Step.gap 360679 360749 32789 360679 [(25763, 360682, 1), (25763, 360682, 2), (25763, 360682, 3), (25763, 360682, 5), (25763, 360682, 6), (25763, 360682, 7), (25763, 360682, 8), (25763, 360682, 10), (25763, 360682, 11), (25763, 360682, 12)],
  Step.gap 360707 360749 30059 360708 [(1831, 360707, 16), (1831, 360707, 32), (1831, 360707, 49), (1831, 360707, 65), (1831, 360707, 82), (1831, 360707, 98), (1831, 360707, 114), (1831, 360707, 131), (1831, 360707, 147), (1831, 360707, 164), (1831, 360707, 180)],
  Step.gap 360720 360749 180361 360722 [(24049, 360735, 7)],
  Step.prime 360749, Step.prime 360769, Step.prime 360781, Step.prime 360803,
  Step.prime 360827, Step.prime 360853, Step.prime 360869,
  Step.gap 360872 360901 180437 360874 [(120299, 360897, 1)],
  Step.prime 360901, Step.prime 360907,
  Step.gap 360918 360947 180463 360926 [(27763, 360919, 6)],
  Step.prime 360947, Step.prime 360973, Step.prime 361001, Step.prime 361013,
  Step.prime 361033,
  Step.gap 361040 361069 120349 361047 [(90263, 361052, 1), (90263, 361052, 2)],
  Step.prime 361069, Step.prime 361093, Step.prime 361111,
  Step.gap 361130 361159 180569 361138 [(72227, 361135, 2)],
  Step.prime 361159, Step.prime 361183, Step.prime 361211, Step.prime 361237,
  Step.prime 361241,
  Step.gap 361242 361271 180629 361258 [(72253, 361265, 2)],
  Step.prime 361271, Step.prime 361279,
  Step.gap 361284 361313 180647 361294 [(120431, 361293, 1)],
  Step.prime 361313, Step.prime 361337, Step.prime 361363, Step.prime 361373,
  Step.gap 361380 361409 180701 361402 [(72277, 361385, 2)],
  Step.prime 361409, Step.prime 361433, Step.prime 361451, Step.prime 361469,
  Step.prime 361481, Step.prime 361507, Step.prime 361531, Step.prime 361549,
  Step.prime 361577,
  Step.gap 361605 361637 24107 361605 [(1123, 361606, 21), (1123, 361606, 42), (1123, 361606, 64), (1123, 361606, 85), (1123, 361606, 107), (1123, 361606, 128), (1123, 361606, 150), (1123, 361606, 171), (1123, 361606, 193), (1123, 361606, 214), (1123, 361606, 236), (1123, 361606, 257), (1123, 361606, 279), (1123, 361606, 300)],
  Step.gap 361608 361637 180811 361622 [(120539, 361617, 1)],
  Step.prime 361637, Step.prime 361663, Step.prime 361687
]
private lemma cert_chunk6 : checkChunk 360071 chunk6 361687 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 361694 361723 180847 361694 [(120569, 361707, 1)],
  Step.prime 361723, Step.prime 361747, Step.prime 361769, Step.prime 361793,
  Step.prime 361807,
  Step.gap 361814 361843 180907 361814 [(120607, 361821, 1)],
  Step.prime 361843, Step.prime 361871, Step.prime 361877, Step.prime 361903,
  Step.prime 361927, Step.prime 361943, Step.prime 361967, Step.prime 361993,
  Step.prime 362003, Step.prime 362027, Step.prime 362053, Step.prime 362081,
  Step.prime 362107,
  Step.gap 362108 362137 181063 362126 [(120709, 362127, 1)],
  Step.prime 362137, Step.prime 362161, Step.prime 362177, Step.prime 362203,
  Step.prime 362221, Step.prime 362237,
  Step.gap 362252 362281 32933 362263 [(24151, 362265, 1), (24151, 362265, 2), (24151, 362265, 4), (24151, 362265, 5), (24151, 362265, 6), (24151, 362265, 8), (24151, 362265, 9), (24151, 362265, 10), (24151, 362265, 12), (24151, 362265, 13)],
  Step.prime 362281, Step.prime 362309, Step.prime 362333, Step.prime 362357,
  Step.prime 362381, Step.prime 362407, Step.prime 362431, Step.prime 362459,
  Step.prime 362473,
  Step.gap 362492 362521 120833 362499 [(19079, 362501, 6), (19079, 362501, 12)],
  Step.prime 362521,
  Step.gap 362532 362561 181273 362546 [(120847, 362541, 1)],
  Step.prime 362561, Step.prime 362581, Step.prime 362599,
  Step.gap 362600 362629 181303 362606 [(120871, 362613, 1)],
  Step.prime 362629, Step.prime 362657,
  Step.gap 362664 362693 120889 362667 [(72533, 362665, 1), (72533, 362665, 3)],
  Step.prime 362693, Step.prime 362717, Step.prime 362743, Step.prime 362759,
  Step.gap 362772 362801 181387 362774 [(120929, 362787, 1)],
  Step.prime 362801,
  Step.gap 362822 362851 120943 362829 [(4903, 362822, 24), (4903, 362822, 49)],
  Step.prime 362851, Step.prime 362867,
  Step.gap 362868 362897 181439 362878 [(72577, 362885, 2)],
  Step.prime 362897, Step.prime 362911, Step.prime 362927, Step.prime 362953,
  Step.prime 362977, Step.prime 362987,
  Step.gap 362988 363017 181501 363002 [(121001, 363003, 1)],
  Step.prime 363017, Step.prime 363043, Step.prime 363067,
  Step.gap 363087 363119 40343 363087 [(2557, 363094, 15), (2557, 363094, 31), (2557, 363094, 47), (2557, 363094, 63), (2557, 363094, 78), (2557, 363094, 94), (2557, 363094, 110), (2557, 363094, 126)],
  Step.gap 363090 363119 181553 363106 [(72623, 363115, 2)],
  Step.prime 363119,
  Step.gap 363120 363149 90787 363148 [(60521, 363126, 1), (33013, 363143, 5), (60521, 363126, 4)],
  Step.prime 363149, Step.prime 363173, Step.prime 363199, Step.prime 363217,
  Step.gap 363228 363257 181619 363238 [(121081, 363243, 1)],
  Step.prime 363257, Step.prime 363277,
  Step.gap 363284 363313 90823 363292 [(72661, 363305, 1), (72661, 363305, 2), (72661, 363305, 3)],
  Step.prime 363313, Step.prime 363329, Step.prime 363343, Step.prime 363371
]
private lemma cert_chunk7 : checkChunk 361687 chunk7 363371 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 363397, Step.prime 363403, Step.prime 363431, Step.prime 363439,
  Step.prime 363463, Step.prime 363491, Step.prime 363497, Step.prime 363523,
  Step.prime 363551, Step.prime 363577, Step.prime 363589, Step.prime 363611,
  Step.prime 363619,
  Step.gap 363630 363659 90911 363644 [(72727, 363635, 1), (72727, 363635, 2), (72727, 363635, 3)],
  Step.prime 363659, Step.prime 363683, Step.prime 363691, Step.prime 363719,
  Step.prime 363731, Step.prime 363757, Step.prime 363773, Step.prime 363799,
  Step.prime 363809, Step.prime 363833, Step.prime 363841,
  Step.gap 363842 363871 181931 363862 [(121283, 363849, 1)],
  Step.prime 363871, Step.prime 363889, Step.prime 363917, Step.prime 363941,
  Step.prime 363967, Step.prime 363989,
  Step.gap 363998 364027 182009 364018 [(121333, 363999, 1)],
  Step.prime 364027, Step.prime 364031,
  Step.gap 364040 364069 182029 364058 [(121351, 364053, 1)],
  Step.prime 364069, Step.prime 364079, Step.prime 364103, Step.prime 364129,
  Step.prime 364141,
  Step.gap 364142 364171 52021 364147 [(30347, 364164, 1), (30347, 364164, 3), (30347, 364164, 5), (30347, 364164, 6), (30347, 364164, 8), (30347, 364164, 10)],
  Step.prime 364171, Step.prime 364193, Step.prime 364213, Step.prime 364241,
  Step.prime 364267, Step.prime 364291, Step.prime 364313, Step.prime 364337,
  Step.prime 364349, Step.prime 364373, Step.prime 364393, Step.prime 364417,
  Step.prime 364433, Step.prime 364459, Step.prime 364471, Step.prime 364499,
  Step.prime 364523, Step.prime 364543, Step.prime 364571, Step.prime 364583,
  Step.prime 364607, Step.prime 364627, Step.prime 364643, Step.prime 364669,
  Step.prime 364691, Step.prime 364717, Step.prime 364739, Step.prime 364759,
  Step.gap 364772 364801 182389 364778 [(121591, 364773, 1)],
  Step.prime 364801, Step.prime 364829, Step.prime 364853, Step.prime 364879,
  Step.prime 364891, Step.prime 364919, Step.prime 364943, Step.prime 364961,
  Step.prime 364979, Step.prime 365003, Step.prime 365021, Step.prime 365039
]
private lemma cert_chunk8 : checkChunk 363371 chunk8 365039 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 365063, Step.prime 365089, Step.prime 365107, Step.prime 365129,
  Step.prime 365147, Step.prime 365173, Step.prime 365201, Step.prime 365213,
  Step.prime 365231, Step.prime 365257,
  Step.gap 365262 365291 182641 365282 [(52183, 365281, 3)],
  Step.prime 365291, Step.prime 365303, Step.prime 365327, Step.prime 365333,
  Step.prime 365357, Step.prime 365377,
  Step.gap 365382 365411 182701 365402 [(73079, 365395, 2)],
  Step.prime 365411, Step.prime 365423, Step.prime 365441, Step.prime 365467,
  Step.prime 365489, Step.prime 365513, Step.prime 365537, Step.prime 365557,
  Step.prime 365569, Step.prime 365591, Step.prime 365611, Step.prime 365639,
  Step.prime 365641, Step.prime 365669, Step.prime 365689, Step.prime 365699,
  Step.gap 365718 365747 121909 365727 [(15901, 365723, 7), (15901, 365723, 15)],
  Step.prime 365747, Step.prime 365773, Step.prime 365797, Step.prime 365809,
  Step.prime 365837, Step.prime 365851,
  Step.gap 365874 365903 4517 365877 [(4111, 365879, 1), (4111, 365879, 2), (4111, 365879, 3), (4111, 365879, 4), (4111, 365879, 5), (4111, 365879, 6), (4111, 365879, 7), (4111, 365879, 8), (4111, 365879, 9), (4111, 365879, 10), (4111, 365879, 12), (4111, 365879, 13), (4111, 365879, 14), (4111, 365879, 15), (4111, 365879, 16), (4111, 365879, 17), (4111, 365879, 18), (4111, 365879, 19), (4111, 365879, 20), (4111, 365879, 21), (4111, 365879, 23), (4111, 365879, 24), (4111, 365879, 25), (4111, 365879, 26), (4111, 365879, 27), (4111, 365879, 28), (4111, 365879, 29), (4111, 365879, 30), (4111, 365879, 31), (4111, 365879, 32), (4111, 365879, 34), (4111, 365879, 35), (4111, 365879, 36), (4111, 365879, 37), (4111, 365879, 38), (4111, 365879, 39), (4111, 365879, 40), (4111, 365879, 41), (4111, 365879, 42), (4111, 365879, 43), (4111, 365879, 45), (4111, 365879, 46), (4111, 365879, 47), (4111, 365879, 48), (4111, 365879, 49), (4111, 365879, 50), (4111, 365879, 51), (4111, 365879, 52), (4111, 365879, 53), (4111, 365879, 54), (4111, 365879, 56), (4111, 365879, 57), (4111, 365879, 58), (4111, 365879, 59), (4111, 365879, 60), (4111, 365879, 61), (4111, 365879, 62), (4111, 365879, 63), (4111, 365879, 64), (4111, 365879, 65), (4111, 365879, 67), (4111, 365879, 68), (4111, 365879, 69), (4111, 365879, 70), (4111, 365879, 71), (4111, 365879, 72), (4111, 365879, 73), (4111, 365879, 74), (4111, 365879, 75), (4111, 365879, 76), (3049, 365880, 105), (4111, 365879, 79), (4111, 365879, 80), (4111, 365879, 81), (4111, 365879, 82), (4111, 365879, 83), (4111, 365879, 84), (4111, 365879, 85), (4111, 365879, 86), (4111, 365879, 87)],
  Step.prime 365903, Step.prime 365929, Step.prime 365941, Step.prime 365969,
  Step.prime 365983, Step.prime 366001, Step.prime 366029, Step.prime 366053,
  Step.prime 366077, Step.prime 366103, Step.prime 366127, Step.prime 366139,
  Step.prime 366167, Step.prime 366193, Step.prime 366221, Step.prime 366239,
  Step.prime 366259, Step.prime 366287, Step.prime 366313, Step.prime 366341,
  Step.prime 366347,
  Step.gap 366354 366383 91591 366364 [(36637, 366370, 2), (7477, 366373, 24), (36637, 366370, 7)],
  Step.prime 366383, Step.prime 366409, Step.prime 366437, Step.prime 366463,
  Step.prime 366479, Step.prime 366497, Step.prime 366521, Step.prime 366547,
  Step.gap 366564 366593 183283 366566 [(21563, 366571, 8)],
  Step.prime 366593, Step.prime 366607, Step.prime 366631,
  Step.gap 366648 366677 183329 366658 [(122219, 366657, 1)],
  Step.prime 366677, Step.prime 366703, Step.prime 366727, Step.prime 366733,
  Step.gap 366758 366787 40751 366759 [(11831, 366761, 3), (11831, 366761, 6), (11831, 366761, 10), (11831, 366761, 13), (11831, 366761, 17), (11831, 366761, 20), (11831, 366761, 24), (11831, 366761, 27)]
]
private lemma cert_chunk9 : checkChunk 365039 chunk9 366758 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 366787, Step.prime 366811, Step.prime 366829, Step.prime 366853,
  Step.prime 366881, Step.prime 366907, Step.prime 366923, Step.prime 366941,
  Step.prime 366967, Step.prime 366983, Step.prime 367007, Step.prime 367033,
  Step.prime 367049, Step.prime 367069, Step.prime 367097, Step.prime 367123,
  Step.prime 367139, Step.prime 367163, Step.prime 367189, Step.prime 367207,
  Step.prime 367231, Step.prime 367259, Step.prime 367277,
  Step.gap 367278 367307 91823 367292 [(73459, 367295, 1), (73459, 367295, 2), (73459, 367295, 3)],
  Step.prime 367307, Step.prime 367321,
  Step.gap 367328 367357 122449 367347 [(91837, 367348, 1), (91837, 367348, 2)],
  Step.prime 367357, Step.prime 367369, Step.prime 367397,
  Step.gap 367398 367427 183713 367426 [(122471, 367413, 1)],
  Step.prime 367427, Step.prime 367453, Step.prime 367469,
  Step.gap 367472 367501 122497 367491 [(91873, 367492, 1), (91873, 367492, 2)],
  Step.prime 367501, Step.prime 367519, Step.prime 367547, Step.prime 367573,
  Step.prime 367597, Step.prime 367621, Step.prime 367649, Step.prime 367673,
  Step.prime 367699, Step.prime 367721, Step.prime 367739, Step.prime 367751,
  Step.prime 367777, Step.prime 367789,
  Step.gap 367790 367819 183907 367814 [(122599, 367797, 1)],
  Step.prime 367819, Step.prime 367841, Step.prime 367867, Step.prime 367889,
  Step.prime 367909,
  Step.gap 367920 367949 52561 367927 [(36793, 367930, 1), (36793, 367930, 2), (36793, 367930, 4), (36793, 367930, 5), (36793, 367930, 7), (36793, 367930, 8)],
  Step.prime 367949, Step.prime 367957,
  Step.gap 367985 368021 73597 367985 [(61331, 367986, 1), (61331, 367986, 2), (61331, 367986, 3), (61331, 367986, 4)],
  Step.gap 367992 368021 184007 368014 [(52571, 367997, 3)],
  Step.prime 368021, Step.prime 368047, Step.prime 368059, Step.prime 368083,
  Step.prime 368111, Step.prime 368129, Step.prime 368153, Step.prime 368171,
  Step.prime 368197,
  Step.gap 368198 368227 184111 368222 [(122741, 368223, 1)],
  Step.prime 368227, Step.prime 368243,
  Step.gap 368244 368273 184133 368266 [(122753, 368259, 1)],
  Step.prime 368273, Step.prime 368293,
  Step.gap 368294 368323 184157 368314 [(17539, 368319, 10)],
  Step.prime 368323, Step.prime 368327,
  Step.gap 368330 368359 122777 368331 [(92083, 368332, 1), (92083, 368332, 2)],
  Step.prime 368359, Step.prime 368369,
  Step.gap 368370 368399 184199 368398 [(73679, 368395, 2)],
  Step.prime 368399
]
private lemma cert_chunk10 : checkChunk 366758 chunk10 368399 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 368411,
  Step.gap 368414 368443 184211 368422 [(52631, 368417, 3)],
  Step.prime 368443, Step.prime 368471, Step.prime 368491, Step.prime 368513,
  Step.prime 368539, Step.prime 368551, Step.prime 368579, Step.prime 368597,
  Step.prime 368609, Step.prime 368633, Step.prime 368653,
  Step.gap 368660 368689 184337 368674 [(122891, 368673, 1)],
  Step.prime 368689, Step.prime 368717, Step.prime 368743,
  Step.gap 368744 368773 122921 368763 [(92189, 368756, 1), (92189, 368756, 2)],
  Step.prime 368773, Step.prime 368801, Step.prime 368803,
  Step.gap 368804 368833 184409 368818 [(122939, 368817, 1)],
  Step.prime 368833, Step.prime 368857, Step.prime 368881, Step.prime 368899,
  Step.prime 368911, Step.prime 368939, Step.prime 368957,
  Step.gap 368978 369007 184489 368978 [(9461, 368979, 19)],
  Step.prime 369007, Step.prime 369029,
  Step.gap 369038 369067 184523 369046 [(123017, 369051, 1)],
  Step.prime 369067, Step.prime 369079, Step.prime 369097, Step.prime 369119,
  Step.prime 369143, Step.prime 369169, Step.prime 369197, Step.prime 369211,
  Step.gap 369218 369247 184609 369218 [(123077, 369231, 1)],
  Step.prime 369247, Step.prime 369269, Step.prime 369293, Step.prime 369319,
  Step.prime 369331, Step.prime 369353, Step.prime 369361,
  Step.gap 369378 369407 184693 369386 [(123127, 369381, 1)],
  Step.prime 369407, Step.prime 369419,
  Step.gap 369440 369469 184721 369442 [(9473, 369447, 19)],
  Step.prime 369469, Step.prime 369491,
  Step.gap 369510 369539 41057 369513 [(6263, 369517, 6), (6263, 369517, 13), (6263, 369517, 19), (6263, 369517, 26), (6263, 369517, 32), (6263, 369517, 39), (6263, 369517, 45), (6263, 369517, 52)],
  Step.prime 369539, Step.prime 369557, Step.prime 369581,
  Step.gap 369608 369637 123203 369609 [(1607, 369610, 76), (1607, 369610, 153)],
  Step.prime 369637, Step.prime 369661, Step.prime 369673,
  Step.gap 369674 369703 184843 369686 [(123229, 369687, 1)],
  Step.prime 369703, Step.prime 369731, Step.prime 369751,
  Step.gap 369762 369791 123259 369777 [(21751, 369767, 5), (21751, 369767, 11)],
  Step.prime 369791, Step.prime 369793, Step.prime 369821, Step.prime 369841,
  Step.prime 369851, Step.prime 369877, Step.prime 369893, Step.prime 369917,
  Step.gap 369918 369947 184969 369938 [(123311, 369933, 1)],
  Step.prime 369947, Step.prime 369961, Step.prime 369983, Step.prime 370009,
  Step.prime 370033, Step.prime 370061
]
private lemma cert_chunk11 : checkChunk 368399 chunk11 370061 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 370081, Step.prime 370103, Step.prime 370121, Step.prime 370147,
  Step.prime 370169, Step.prime 370193, Step.prime 370217, Step.prime 370241,
  Step.prime 370261,
  Step.gap 370288 370373 23143 370288 [(12343, 370290, 1), (12343, 370290, 3), (12343, 370290, 5), (12343, 370290, 7), (12343, 370290, 9), (12343, 370290, 11), (12343, 370290, 13), (1061, 370289, 174), (12343, 370290, 16), (12343, 370290, 18), (12343, 370290, 20), (12343, 370290, 22), (12343, 370290, 24), (12343, 370290, 26), (12343, 370290, 28)],
  Step.gap 370316 370373 123439 370317 [(2153, 370316, 57), (2153, 370316, 114)],
  Step.gap 370343 370373 6277 370343 [(4357, 370345, 1), (4357, 370345, 2), (4357, 370345, 4), (4357, 370345, 5), (4357, 370345, 7), (4357, 370345, 8), (4357, 370345, 10), (4357, 370345, 11), (4357, 370345, 12), (4357, 370345, 14), (4357, 370345, 15), (4357, 370345, 17), (4357, 370345, 18), (4357, 370345, 20), (4357, 370345, 21), (4357, 370345, 23), (4357, 370345, 24), (4357, 370345, 25), (4357, 370345, 27), (4357, 370345, 28), (4357, 370345, 30), (4357, 370345, 31), (4357, 370345, 33), (4357, 370345, 34), (4357, 370345, 36), (4357, 370345, 37), (4357, 370345, 38), (4357, 370345, 40), (4357, 370345, 41), (4357, 370345, 43), (4357, 370345, 44), (4357, 370345, 46), (4357, 370345, 47), (4357, 370345, 48), (4357, 370345, 50), (4357, 370345, 51), (4357, 370345, 53), (4357, 370345, 54), (4357, 370345, 56), (4357, 370345, 57), (4357, 370345, 59), (4357, 370345, 60), (4357, 370345, 61), (4357, 370345, 63), (4357, 370345, 64), (4357, 370345, 66), (4357, 370345, 67), (4357, 370345, 69), (4357, 370345, 70), (4357, 370345, 72), (4357, 370345, 73), (4357, 370345, 74), (4357, 370345, 76), (4357, 370345, 77), (4357, 370345, 79), (4357, 370345, 80), (4357, 370345, 82), (4357, 370345, 83)],
  Step.gap 370344 370373 185183 370366 [(123457, 370371, 1)],
  Step.prime 370373, Step.prime 370399, Step.prime 370427, Step.prime 370451,
  Step.prime 370477, Step.prime 370493, Step.prime 370511, Step.prime 370537,
  Step.prime 370561, Step.prime 370571, Step.prime 370597, Step.prime 370619,
  Step.prime 370631,
  Step.gap 370632 370661 185327 370654 [(123553, 370659, 1)],
  Step.prime 370661, Step.prime 370687, Step.prime 370693,
  Step.gap 370694 370723 185359 370718 [(74143, 370715, 2)],
  Step.prime 370723,
  Step.gap 370730 370759 185371 370742 [(123583, 370749, 1)],
  Step.prime 370759,
  Step.gap 370764 370793 123593 370779 [(92693, 370772, 1), (92693, 370772, 2)],
  Step.prime 370793, Step.prime 370813, Step.prime 370837,
  Step.gap 370842 370871 185429 370858 [(123619, 370857, 1)],
  Step.prime 370871, Step.prime 370897, Step.prime 370919,
  Step.gap 370920 370949 185467 370934 [(74189, 370945, 2)],
  Step.prime 370949,
  Step.gap 370976 371027 11593 370976 [(3989, 370977, 2), (3989, 370977, 5), (3989, 370977, 8), (3989, 370977, 11), (3989, 370977, 14), (3989, 370977, 17), (3989, 370977, 20), (3989, 370977, 23), (3989, 370977, 26), (3989, 370977, 29), (3989, 370977, 31), (3989, 370977, 34), (3989, 370977, 37), (3989, 370977, 40), (3989, 370977, 43), (3989, 370977, 46), (3989, 370977, 49), (3989, 370977, 52), (3989, 370977, 55), (3989, 370977, 58), (3989, 370977, 61), (3989, 370977, 63), (3989, 370977, 66), (3989, 370977, 69), (3989, 370977, 72), (3989, 370977, 75), (3989, 370977, 78), (3989, 370977, 81), (3989, 370977, 84), (3989, 370977, 87), (3989, 370977, 90)],
  Step.gap 370998 371027 123667 371001 [(74201, 371005, 1), (74201, 371005, 3)],
  Step.prime 371027, Step.prime 371029, Step.prime 371057, Step.prime 371083,
  Step.prime 371099,
  Step.gap 371102 371131 185557 371114 [(123707, 371121, 1)],
  Step.prime 371131, Step.prime 371153, Step.prime 371179, Step.prime 371191,
  Step.prime 371213, Step.prime 371237, Step.prime 371257, Step.prime 371281,
  Step.prime 371303, Step.prime 371321, Step.prime 371341, Step.prime 371359,
  Step.prime 371387, Step.prime 371389, Step.prime 371417,
  Step.gap 371418 371447 185723 371446 [(74287, 371435, 2)],
  Step.prime 371447, Step.prime 371471, Step.prime 371491, Step.prime 371513,
  Step.gap 371520 371549 185767 371534 [(53077, 371539, 3)],
  Step.prime 371549, Step.prime 371573, Step.prime 371587,
  Step.gap 371588 371617 185797 371594 [(123863, 371589, 1)],
  Step.prime 371617, Step.prime 371639, Step.prime 371663, Step.prime 371669,
  Step.gap 371670 371699 185849 371698 [(41299, 371691, 4)]
]
private lemma cert_chunk12 : checkChunk 370061 chunk12 371670 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 371699, Step.prime 371719, Step.prime 371737,
  Step.gap 371750 371779 92941 371764 [(74353, 371765, 1), (74353, 371765, 2), (74353, 371765, 3)],
  Step.prime 371779, Step.prime 371797,
  Step.gap 371802 371831 185903 371806 [(123941, 371823, 1)],
  Step.prime 371831, Step.prime 371857, Step.prime 371873, Step.prime 371897,
  Step.gap 371898 371927 185959 371918 [(123973, 371919, 1)],
  Step.prime 371927, Step.prime 371951, Step.prime 371971, Step.prime 371999,
  Step.prime 372023, Step.prime 372049, Step.prime 372067,
  Step.gap 372078 372107 186041 372082 [(74419, 372095, 2)],
  Step.prime 372107, Step.prime 372131, Step.prime 372149, Step.prime 372173,
  Step.prime 372179,
  Step.gap 372194 372223 186103 372206 [(124067, 372201, 1)],
  Step.prime 372223, Step.prime 372241, Step.prime 372269, Step.prime 372293,
  Step.prime 372313,
  Step.gap 372324 372353 186163 372326 [(12011, 372341, 15)],
  Step.prime 372353, Step.prime 372377, Step.prime 372401, Step.prime 372413,
  Step.gap 372414 372443 186211 372422 [(124147, 372441, 1)],
  Step.prime 372443, Step.prime 372461, Step.prime 372481, Step.prime 372497,
  Step.prime 372523, Step.prime 372539,
  Step.gap 372566 372607 186283 372566 [(233, 372567, 799)],
  Step.gap 372578 372607 124193 372579 [(46573, 372584, 2), (46573, 372584, 5)],
  Step.prime 372607, Step.prime 372629, Step.prime 372653, Step.prime 372677,
  Step.prime 372689, Step.prime 372709, Step.prime 372733, Step.prime 372751,
  Step.prime 372773, Step.prime 372797, Step.prime 372817, Step.prime 372839,
  Step.prime 372859, Step.prime 372881, Step.prime 372901, Step.prime 372917,
  Step.prime 372943, Step.prime 372971, Step.prime 372979, Step.prime 373007,
  Step.prime 373019,
  Step.gap 373020 373049 124349 373047 [(93257, 373028, 1), (93257, 373028, 2)],
  Step.prime 373049, Step.prime 373073, Step.prime 373091,
  Step.gap 373098 373127 186551 373102 [(124367, 373101, 1)],
  Step.prime 373127, Step.prime 373151, Step.prime 373171, Step.prime 373199,
  Step.prime 373213, Step.prime 373231,
  Step.gap 373244 373273 186629 373258 [(5113, 373249, 36)],
  Step.prime 373273, Step.prime 373301, Step.prime 373327, Step.prime 373349,
  Step.prime 373363
]
private lemma cert_chunk13 : checkChunk 371670 chunk13 373363 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 373379, Step.prime 373393,
  Step.gap 373418 373447 186709 373418 [(41491, 373419, 4)],
  Step.prime 373447, Step.prime 373463, Step.prime 373489, Step.prime 373517,
  Step.gap 373524 373553 186773 373546 [(124513, 373539, 1)],
  Step.prime 373553, Step.prime 373567,
  Step.gap 373584 373613 186793 373586 [(124529, 373587, 1)],
  Step.prime 373613, Step.prime 373631, Step.prime 373657, Step.prime 373669,
  Step.prime 373693, Step.prime 373721,
  Step.gap 373724 373753 186871 373742 [(124577, 373731, 1)],
  Step.prime 373753, Step.prime 373777, Step.prime 373783,
  Step.gap 373794 373823 124601 373803 [(74761, 373805, 1), (74761, 373805, 3)],
  Step.prime 373823, Step.prime 373837, Step.prime 373861,
  Step.gap 373874 373903 53411 373877 [(41543, 373887, 1), (41543, 373887, 2), (41543, 373887, 3), (41543, 373887, 5), (41543, 373887, 6), (41543, 373887, 7)],
  Step.prime 373903, Step.prime 373909, Step.prime 373937, Step.prime 373963,
  Step.prime 373987, Step.prime 374009, Step.prime 374029, Step.prime 374047,
  Step.prime 374069, Step.prime 374093, Step.prime 374117, Step.prime 374137,
  Step.prime 374159, Step.prime 374177, Step.prime 374203, Step.prime 374219,
  Step.prime 374239,
  Step.gap 374258 374287 187133 374266 [(124753, 374259, 1)],
  Step.prime 374287, Step.prime 374299, Step.prime 374321, Step.prime 374347,
  Step.prime 374359,
  Step.gap 374360 374389 187193 374386 [(124793, 374379, 1)],
  Step.prime 374389, Step.prime 374399,
  Step.gap 374412 374441 187211 374422 [(41603, 374427, 4)],
  Step.prime 374441, Step.prime 374461, Step.prime 374483, Step.prime 374501,
  Step.gap 374502 374531 93629 374516 [(74903, 374515, 1), (74903, 374515, 2), (74903, 374515, 3)],
  Step.prime 374531, Step.prime 374557,
  Step.gap 374558 374587 124853 374559 [(28813, 374569, 4), (28813, 374569, 8)],
  Step.prime 374587, Step.prime 374603,
  Step.gap 374610 374639 74923 374615 [(46829, 374632, 1), (46829, 374632, 3), (46829, 374632, 4), (46829, 374632, 6)],
  Step.prime 374639, Step.prime 374653, Step.prime 374681, Step.prime 374701,
  Step.prime 374729, Step.prime 374753, Step.prime 374771, Step.prime 374797,
  Step.prime 374819, Step.prime 374839, Step.prime 374849,
  Step.gap 374850 374879 187433 374866 [(124951, 374853, 1)],
  Step.prime 374879, Step.prime 374903, Step.prime 374929, Step.prime 374953,
  Step.prime 374981, Step.prime 374993, Step.prime 375019
]
private lemma cert_chunk14 : checkChunk 373363 chunk14 375000 = true := by
  decide +kernel

private theorem erdos_677_m_350000_to_374999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 350000 ≤ m) (hm_hi : m < 375000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 351643
  · exact checkChunk_sound chunk0 350000 351643 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 353360
    · exact checkChunk_sound chunk1 351643 353360 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 355127
      · exact checkChunk_sound chunk2 353360 355127 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 356761
        · exact checkChunk_sound chunk3 355127 356761 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 358388
          · exact checkChunk_sound chunk4 356761 358388 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 360071
            · exact checkChunk_sound chunk5 358388 360071 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 361687
              · exact checkChunk_sound chunk6 360071 361687 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 363371
                · exact checkChunk_sound chunk7 361687 363371 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 365039
                  · exact checkChunk_sound chunk8 363371 365039 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 366758
                    · exact checkChunk_sound chunk9 365039 366758 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 368399
                      · exact checkChunk_sound chunk10 366758 368399 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 370061
                        · exact checkChunk_sound chunk11 368399 370061 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 371670
                          · exact checkChunk_sound chunk12 370061 371670 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 373363
                            · exact checkChunk_sound chunk13 371670 373363 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 373363 375000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_350000_to_374999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
