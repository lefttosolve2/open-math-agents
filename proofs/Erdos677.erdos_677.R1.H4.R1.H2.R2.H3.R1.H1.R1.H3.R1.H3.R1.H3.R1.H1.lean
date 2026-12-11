import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [150000, 175000)` for all `29 <= k` using a 1225-step
prime-ladder and multi-witness gap certificate (1084 prime steps, 141 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 210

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 176000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 210) * (3 + 2 * 210) := by omega
    have hnodiv := noDivFrom_sound n 210 3 h (by omega) hbound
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
    decide (p2 < 176000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 176000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 176000) &&
    isPrimeFast pNext &&
    decide (p1 < 176000) && isPrimeFast p1 &&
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
  Step.prime 150011,
  Step.gap 150012 150041 75017 150034 [(21433, 150031, 3)],
  Step.prime 150041, Step.prime 150067, Step.prime 150091, Step.prime 150107,
  Step.prime 150131, Step.prime 150151, Step.prime 150169, Step.prime 150197,
  Step.prime 150223, Step.prime 150247,
  Step.gap 150258 150287 75133 150266 [(50087, 150261, 1)],
  Step.prime 150287, Step.prime 150301, Step.prime 150329, Step.prime 150343,
  Step.gap 150344 150373 75181 150362 [(50123, 150369, 1)],
  Step.prime 150373, Step.prime 150401, Step.prime 150427, Step.prime 150439,
  Step.gap 150444 150473 75227 150454 [(50153, 150459, 1)],
  Step.prime 150473, Step.prime 150497, Step.prime 150523, Step.prime 150551,
  Step.prime 150571, Step.prime 150589, Step.prime 150617,
  Step.gap 150620 150649 75323 150646 [(50207, 150621, 1)],
  Step.prime 150649, Step.prime 150659,
  Step.gap 150668 150697 75337 150674 [(50227, 150681, 1)],
  Step.prime 150697, Step.prime 150721, Step.prime 150743, Step.prime 150769,
  Step.prime 150797,
  Step.gap 150798 150827 75407 150814 [(50273, 150819, 1)],
  Step.prime 150827, Step.prime 150847, Step.prime 150869, Step.prime 150893,
  Step.prime 150919, Step.prime 150929,
  Step.gap 150930 150959 75479 150958 [(50311, 150933, 1)],
  Step.prime 150959, Step.prime 150979, Step.prime 151007, Step.prime 151027,
  Step.prime 151051, Step.prime 151057,
  Step.gap 151062 151091 75541 151082 [(50359, 151077, 1)],
  Step.prime 151091,
  Step.gap 151092 151121 75557 151114 [(30223, 151115, 2)],
  Step.prime 151121, Step.prime 151141, Step.prime 151169, Step.prime 151189,
  Step.prime 151213, Step.prime 151241, Step.prime 151253, Step.prime 151279,
  Step.prime 151303,
  Step.gap 151308 151337 75659 151318 [(50441, 151323, 1)],
  Step.prime 151337, Step.prime 151357, Step.prime 151381, Step.prime 151397,
  Step.prime 151423, Step.prime 151451, Step.prime 151477, Step.prime 151499,
  Step.prime 151523, Step.prime 151549, Step.prime 151573, Step.prime 151597,
  Step.prime 151609, Step.prime 151637, Step.prime 151651
]
private lemma cert_chunk0 : checkChunk 150000 chunk0 151651 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 151673, Step.prime 151693, Step.prime 151717, Step.prime 151733,
  Step.gap 151740 151769 50587 151761 [(5233, 151757, 9), (5233, 151757, 19)],
  Step.prime 151769, Step.prime 151787, Step.prime 151813, Step.prime 151841,
  Step.prime 151849, Step.prime 151871, Step.prime 151897, Step.prime 151909,
  Step.prime 151937, Step.prime 151939, Step.prime 151967, Step.prime 151969,
  Step.gap 151974 152003 75997 151994 [(21713, 151991, 3)],
  Step.prime 152003, Step.prime 152029, Step.prime 152041, Step.prime 152063,
  Step.prime 152083, Step.prime 152111, Step.prime 152123, Step.prime 152147,
  Step.gap 152154 152183 76081 152162 [(50723, 152169, 1)],
  Step.prime 152183, Step.prime 152203, Step.prime 152231, Step.prime 152249,
  Step.prime 152267, Step.prime 152293, Step.prime 152311,
  Step.gap 152334 152363 30467 152335 [(9521, 152336, 3), (9521, 152336, 6), (9521, 152336, 9), (9521, 152336, 12)],
  Step.prime 152363, Step.prime 152389, Step.prime 152417, Step.prime 152443,
  Step.prime 152461,
  Step.gap 152472 152501 76243 152486 [(30497, 152485, 2)],
  Step.prime 152501, Step.prime 152519, Step.prime 152539, Step.prime 152567,
  Step.gap 152568 152597 76289 152578 [(50857, 152571, 1)],
  Step.prime 152597, Step.prime 152623, Step.prime 152641, Step.prime 152657,
  Step.prime 152681,
  Step.gap 152688 152717 38177 152708 [(30539, 152695, 1), (30539, 152695, 2), (30539, 152695, 3)],
  Step.prime 152717, Step.prime 152729, Step.prime 152753, Step.prime 152777,
  Step.prime 152791, Step.prime 152819, Step.prime 152843, Step.prime 152857,
  Step.prime 152879, Step.prime 152899, Step.prime 152909,
  Step.gap 152910 152939 76463 152926 [(50971, 152913, 1)],
  Step.prime 152939, Step.prime 152959, Step.prime 152981, Step.prime 153001,
  Step.gap 153025 153059 6121 153025 [(5101, 153030, 1), (5101, 153030, 2), (5101, 153030, 3), (5101, 153030, 4), (4027, 153026, 7), (5101, 153030, 7), (5101, 153030, 8), (5101, 153030, 9), (5101, 153030, 10), (4027, 153026, 15), (5101, 153030, 13), (5101, 153030, 14), (5101, 153030, 15), (5101, 153030, 16), (4027, 153026, 22), (5101, 153030, 19), (5101, 153030, 20), (5101, 153030, 21), (5101, 153030, 22), (4027, 153026, 30), (5101, 153030, 25), (5101, 153030, 26), (5101, 153030, 27), (5101, 153030, 28)],
  Step.gap 153030 153059 76519 153038 [(21863, 153041, 3)],
  Step.prime 153059, Step.prime 153077, Step.prime 153089, Step.prime 153113,
  Step.prime 153137, Step.prime 153151,
  Step.gap 153162 153191 51059 153177 [(21881, 153167, 2), (21881, 153167, 4)],
  Step.prime 153191,
  Step.gap 153215 153247 30643 153215 [(4643, 153219, 6), (4643, 153219, 13), (4643, 153219, 19), (4643, 153219, 26)],
  Step.gap 153218 153247 25537 153222 [(17027, 153243, 1), (13931, 153241, 3), (17027, 153243, 4), (13931, 153241, 7), (17027, 153243, 7)],
  Step.prime 153247, Step.prime 153271
]
private lemma cert_chunk1 : checkChunk 151651 chunk1 153271 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 153287, Step.prime 153313, Step.prime 153337, Step.prime 153359,
  Step.prime 153379, Step.prime 153407, Step.prime 153427, Step.prime 153449,
  Step.prime 153469, Step.prime 153487, Step.prime 153511, Step.prime 153533,
  Step.prime 153557, Step.prime 153563, Step.prime 153589, Step.prime 153611,
  Step.prime 153623, Step.prime 153649,
  Step.gap 153660 153689 76837 153674 [(11821, 153673, 6)],
  Step.prime 153689, Step.prime 153701, Step.prime 153719, Step.prime 153743,
  Step.prime 153763,
  Step.gap 153788 153817 51263 153789 [(38447, 153788, 1), (38447, 153788, 2)],
  Step.prime 153817, Step.prime 153841,
  Step.gap 153842 153871 51287 153861 [(38461, 153844, 1), (38461, 153844, 2)],
  Step.prime 153871, Step.prime 153889, Step.prime 153913, Step.prime 153941,
  Step.prime 153953,
  Step.gap 153962 153991 76991 153982 [(21997, 153979, 3)],
  Step.prime 153991, Step.prime 154001, Step.prime 154027, Step.prime 154043,
  Step.prime 154067, Step.prime 154087, Step.prime 154111, Step.prime 154127,
  Step.prime 154153, Step.prime 154181, Step.prime 154183, Step.prime 154211,
  Step.prime 154229, Step.prime 154247, Step.prime 154267, Step.prime 154291,
  Step.prime 154313, Step.prime 154339, Step.prime 154351, Step.prime 154373,
  Step.prime 154387, Step.prime 154409, Step.prime 154423, Step.prime 154439,
  Step.prime 154459, Step.prime 154487, Step.prime 154501, Step.prime 154523,
  Step.prime 154543, Step.prime 154571, Step.prime 154591, Step.prime 154619,
  Step.prime 154643, Step.prime 154669, Step.prime 154691, Step.prime 154699,
  Step.prime 154727, Step.prime 154753, Step.prime 154769, Step.prime 154789,
  Step.prime 154807, Step.prime 154823, Step.prime 154849, Step.prime 154877,
  Step.prime 154897,
  Step.gap 154898 154927 51637 154911 [(38729, 154916, 1), (38729, 154916, 2)],
  Step.prime 154927, Step.prime 154943
]
private lemma cert_chunk2 : checkChunk 153271 chunk2 154943 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 154952 154981 77479 154958 [(14087, 154957, 5)],
  Step.prime 154981, Step.prime 155009, Step.prime 155027, Step.prime 155047,
  Step.prime 155069, Step.prime 155087,
  Step.gap 155090 155119 77557 155114 [(31019, 155095, 2)],
  Step.prime 155119, Step.prime 155137, Step.prime 155161, Step.prime 155171,
  Step.prime 155191, Step.prime 155219, Step.prime 155231, Step.prime 155251,
  Step.prime 155269, Step.prime 155291, Step.prime 155317, Step.prime 155333,
  Step.gap 155342 155371 77681 155362 [(51787, 155361, 1)],
  Step.prime 155371, Step.prime 155399, Step.prime 155423, Step.prime 155443,
  Step.prime 155461, Step.prime 155473, Step.prime 155501, Step.prime 155521,
  Step.prime 155539, Step.prime 155557, Step.prime 155581, Step.prime 155609,
  Step.prime 155627, Step.prime 155653, Step.prime 155671, Step.prime 155699,
  Step.prime 155723, Step.prime 155747, Step.prime 155773, Step.prime 155801,
  Step.prime 155821, Step.prime 155849, Step.prime 155863, Step.prime 155891,
  Step.prime 155893, Step.prime 155921,
  Step.gap 155947 156007 14177 155947 [(3119, 155950, 4), (3119, 155950, 9), (3119, 155950, 13), (3119, 155950, 18), (3119, 155950, 22), (3119, 155950, 27), (3119, 155950, 31), (3119, 155950, 36), (3119, 155950, 40), (3119, 155950, 45)],
  Step.gap 155973 156007 51991 155973 [(857, 155974, 60), (857, 155974, 121)],
  Step.gap 155978 156007 77999 155998 [(22283, 155981, 3)],
  Step.prime 156007, Step.prime 156019, Step.prime 156041, Step.prime 156061,
  Step.prime 156089, Step.prime 156109, Step.prime 156131, Step.prime 156157,
  Step.gap 156185 156217 31237 156185 [(8677, 156186, 3), (8677, 156186, 7), (8677, 156186, 10), (8677, 156186, 14)],
  Step.gap 156188 156217 78101 156202 [(52069, 156207, 1)],
  Step.prime 156217, Step.prime 156241, Step.prime 156269,
  Step.gap 156278 156307 78139 156278 [(31259, 156295, 2)],
  Step.prime 156307, Step.prime 156329, Step.prime 156353, Step.prime 156371,
  Step.gap 156390 156419 17377 156393 [(13033, 156396, 1), (13033, 156396, 2), (11171, 156394, 4), (13033, 156396, 5), (13033, 156396, 6), (11171, 156394, 9), (13033, 156396, 9), (13033, 156396, 10)],
  Step.prime 156419, Step.prime 156437,
  Step.gap 156438 156467 78233 156466 [(52153, 156459, 1)],
  Step.prime 156467, Step.prime 156493, Step.prime 156521, Step.prime 156539,
  Step.gap 156548 156577 78283 156566 [(52189, 156567, 1)],
  Step.prime 156577, Step.prime 156601, Step.prime 156623, Step.prime 156641
]
private lemma cert_chunk3 : checkChunk 154943 chunk3 156641 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 156659, Step.prime 156683, Step.prime 156707, Step.prime 156733,
  Step.prime 156749,
  Step.gap 156752 156781 52259 156777 [(39191, 156764, 1), (39191, 156764, 2)],
  Step.prime 156781, Step.prime 156799, Step.prime 156823, Step.prime 156841,
  Step.gap 156858 156887 52289 156867 [(39217, 156868, 1), (39217, 156868, 2)],
  Step.prime 156887, Step.prime 156913, Step.prime 156941, Step.prime 156967,
  Step.prime 156979, Step.prime 157007, Step.prime 157019, Step.prime 157037,
  Step.prime 157061, Step.prime 157081, Step.prime 157109, Step.prime 157133,
  Step.prime 157141, Step.prime 157163, Step.prime 157189, Step.prime 157217,
  Step.prime 157243, Step.prime 157271, Step.prime 157291, Step.prime 157307,
  Step.prime 157327, Step.prime 157351, Step.prime 157363,
  Step.gap 157364 157393 78691 157382 [(52457, 157371, 1)],
  Step.prime 157393, Step.prime 157411, Step.prime 157433, Step.prime 157457,
  Step.prime 157483, Step.prime 157489, Step.prime 157513, Step.prime 157523,
  Step.prime 157543, Step.prime 157571, Step.prime 157579,
  Step.gap 157598 157627 78803 157606 [(911, 157603, 86)],
  Step.prime 157627, Step.prime 157649, Step.prime 157669, Step.prime 157679,
  Step.gap 157692 157721 78853 157706 [(52567, 157701, 1)],
  Step.prime 157721, Step.prime 157747, Step.prime 157771, Step.prime 157799,
  Step.prime 157823, Step.prime 157841, Step.prime 157867, Step.prime 157889,
  Step.prime 157907, Step.prime 157933, Step.prime 157951,
  Step.gap 157962 157991 78989 157978 [(22567, 157969, 3)],
  Step.prime 157991, Step.prime 158017, Step.prime 158029, Step.prime 158047,
  Step.prime 158071, Step.prime 158077,
  Step.gap 158084 158113 79043 158086 [(52697, 158091, 1)],
  Step.prime 158113, Step.prime 158141, Step.prime 158161, Step.prime 158189,
  Step.prime 158209, Step.prime 158233, Step.prime 158261, Step.prime 158269,
  Step.prime 158293, Step.prime 158303, Step.prime 158329
]
private lemma cert_chunk4 : checkChunk 156641 chunk4 158329 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 158357, Step.prime 158371, Step.prime 158393, Step.prime 158419,
  Step.prime 158443, Step.prime 158449,
  Step.gap 158460 158489 79231 158462 [(22639, 158473, 3)],
  Step.prime 158489, Step.prime 158507, Step.prime 158527, Step.prime 158551,
  Step.prime 158573, Step.prime 158597, Step.prime 158621, Step.prime 158647,
  Step.prime 158663,
  Step.gap 158670 158699 79337 158674 [(22669, 158683, 3)],
  Step.prime 158699,
  Step.gap 158702 158731 79357 158714 [(52903, 158709, 1)],
  Step.prime 158731, Step.prime 158759, Step.prime 158777, Step.prime 158803,
  Step.gap 158814 158843 79411 158822 [(9343, 158831, 8)],
  Step.prime 158843, Step.prime 158867, Step.prime 158881, Step.prime 158909,
  Step.prime 158927, Step.prime 158941, Step.prime 158959, Step.prime 158981,
  Step.prime 158993, Step.prime 159017, Step.prime 159023,
  Step.gap 159030 159059 53017 159051 [(39761, 159044, 1), (39761, 159044, 2)],
  Step.prime 159059, Step.prime 159079, Step.prime 159097, Step.prime 159119,
  Step.gap 159128 159157 53047 159141 [(19891, 159128, 2), (19891, 159128, 5)],
  Step.prime 159157, Step.prime 159179, Step.prime 159199, Step.prime 159227,
  Step.prime 159233,
  Step.gap 159258 159287 79631 159262 [(53087, 159261, 1)],
  Step.prime 159287, Step.prime 159311, Step.prime 159337, Step.prime 159361,
  Step.prime 159389, Step.prime 159407, Step.prime 159431, Step.prime 159457,
  Step.prime 159473, Step.prime 159499, Step.prime 159521, Step.prime 159541,
  Step.prime 159569, Step.prime 159589, Step.prime 159617, Step.prime 159631,
  Step.gap 159638 159667 79829 159658 [(22807, 159649, 3)],
  Step.prime 159667, Step.prime 159683, Step.prime 159707, Step.prime 159721,
  Step.prime 159739, Step.prime 159763, Step.prime 159791, Step.prime 159811,
  Step.prime 159839, Step.prime 159857, Step.prime 159871, Step.prime 159899,
  Step.prime 159911, Step.prime 159937,
  Step.gap 159948 159977 79979 159958 [(31991, 159955, 2)],
  Step.prime 159977, Step.prime 160001, Step.prime 160019
]
private lemma cert_chunk5 : checkChunk 158329 chunk5 160019 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 160033, Step.prime 160049, Step.prime 160073, Step.prime 160093,
  Step.prime 160117, Step.prime 160141, Step.prime 160169, Step.prime 160183,
  Step.prime 160207, Step.prime 160231, Step.prime 160253,
  Step.gap 160280 160309 80141 160282 [(1619, 160281, 49)],
  Step.prime 160309, Step.prime 160319, Step.prime 160343, Step.prime 160367,
  Step.prime 160387, Step.prime 160409, Step.prime 160423, Step.prime 160441,
  Step.prime 160453, Step.prime 160481, Step.prime 160507,
  Step.gap 160512 160541 80263 160526 [(53507, 160521, 1)],
  Step.prime 160541, Step.prime 160553, Step.prime 160579, Step.prime 160603,
  Step.prime 160627, Step.prime 160651, Step.prime 160669, Step.prime 160697,
  Step.prime 160723, Step.prime 160751, Step.prime 160757, Step.prime 160781,
  Step.prime 160807, Step.prime 160829, Step.prime 160841, Step.prime 160861,
  Step.prime 160883, Step.prime 160907, Step.prime 160933,
  Step.gap 160938 160967 80473 160946 [(53653, 160959, 1)],
  Step.prime 160967, Step.prime 160981, Step.prime 161009, Step.prime 161033,
  Step.prime 161059, Step.prime 161087, Step.prime 161093,
  Step.gap 161094 161123 80557 161114 [(53699, 161097, 1)],
  Step.prime 161123, Step.prime 161149, Step.prime 161167,
  Step.gap 161172 161201 53731 161193 [(32237, 161185, 1), (32237, 161185, 3)],
  Step.prime 161201, Step.prime 161221, Step.prime 161237, Step.prime 161263,
  Step.prime 161281, Step.prime 161309, Step.prime 161333, Step.prime 161341,
  Step.prime 161363, Step.prime 161387, Step.prime 161411,
  Step.gap 161424 161453 80713 161426 [(53813, 161439, 1)],
  Step.prime 161453, Step.prime 161471,
  Step.gap 161474 161503 80749 161498 [(53831, 161493, 1)],
  Step.prime 161503, Step.prime 161531, Step.prime 161543, Step.prime 161569,
  Step.prime 161591, Step.prime 161611, Step.prime 161639, Step.prime 161659,
  Step.prime 161683,
  Step.gap 161688 161717 80849 161698 [(53899, 161697, 1)]
]
private lemma cert_chunk6 : checkChunk 160019 chunk6 161688 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 161717, Step.prime 161743, Step.prime 161771, Step.prime 161783,
  Step.prime 161807, Step.prime 161831, Step.prime 161839,
  Step.gap 161840 161869 80933 161866 [(53951, 161853, 1)],
  Step.prime 161869, Step.prime 161881,
  Step.gap 161882 161911 80953 161906 [(32381, 161905, 2)],
  Step.prime 161911, Step.prime 161923, Step.prime 161947, Step.prime 161971,
  Step.prime 161999, Step.prime 162017,
  Step.gap 162024 162053 81023 162046 [(54013, 162039, 1)],
  Step.prime 162053, Step.prime 162079, Step.prime 162091, Step.prime 162119,
  Step.prime 162143,
  Step.gap 162171 162209 40543 162172 [(487, 162171, 83), (487, 162171, 166), (487, 162171, 249)],
  Step.gap 162180 162209 81097 162194 [(7723, 162183, 10)],
  Step.prime 162209, Step.prime 162229, Step.prime 162257, Step.prime 162277,
  Step.prime 162293,
  Step.gap 162314 162343 81157 162314 [(8543, 162317, 9)],
  Step.prime 162343, Step.prime 162359,
  Step.gap 162360 162389 81181 162362 [(54121, 162363, 1)],
  Step.prime 162389, Step.prime 162413, Step.prime 162439, Step.prime 162457,
  Step.prime 162473, Step.prime 162499, Step.prime 162527, Step.prime 162553,
  Step.prime 162577, Step.prime 162601, Step.prime 162629, Step.prime 162649,
  Step.prime 162677, Step.prime 162703, Step.prime 162731, Step.prime 162751,
  Step.prime 162779, Step.prime 162791,
  Step.gap 162792 162821 81409 162818 [(54269, 162807, 1)],
  Step.prime 162821, Step.prime 162847, Step.prime 162859, Step.prime 162881,
  Step.prime 162907, Step.prime 162917, Step.prime 162937, Step.prime 162947,
  Step.prime 162973, Step.prime 162997, Step.prime 163021, Step.prime 163027,
  Step.gap 163032 163061 81527 163054 [(54347, 163041, 1)],
  Step.prime 163061, Step.prime 163063,
  Step.gap 163080 163109 54361 163083 [(40771, 163084, 1), (40771, 163084, 2)],
  Step.prime 163109, Step.prime 163129, Step.prime 163151, Step.prime 163171,
  Step.prime 163199, Step.prime 163223, Step.prime 163249, Step.prime 163259,
  Step.gap 163278 163307 20411 163288 [(18143, 163287, 1), (18143, 163287, 2), (18143, 163287, 3), (18143, 163287, 4), (18143, 163287, 5), (18143, 163287, 6), (18143, 163287, 7)],
  Step.prime 163307, Step.prime 163327, Step.prime 163351, Step.prime 163367
]
private lemma cert_chunk7 : checkChunk 161688 chunk7 163367 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 163393, Step.prime 163417, Step.prime 163433,
  Step.gap 163440 163469 81727 163454 [(2239, 163447, 36)],
  Step.prime 163469, Step.prime 163487,
  Step.gap 163488 163517 81749 163498 [(54503, 163509, 1)],
  Step.prime 163517, Step.prime 163543, Step.prime 163567, Step.prime 163573,
  Step.prime 163601, Step.prime 163627, Step.prime 163643, Step.prime 163661,
  Step.prime 163679, Step.prime 163697,
  Step.gap 163700 163729 81853 163706 [(18191, 163719, 4)],
  Step.prime 163729, Step.prime 163753, Step.prime 163781, Step.prime 163789,
  Step.prime 163811, Step.prime 163819, Step.prime 163847, Step.prime 163871,
  Step.prime 163883, Step.prime 163909, Step.prime 163927,
  Step.gap 163944 163973 81973 163946 [(32789, 163945, 2)],
  Step.prime 163973, Step.prime 163997, Step.prime 164023, Step.prime 164051,
  Step.prime 164071, Step.prime 164093, Step.prime 164117,
  Step.gap 164118 164147 82073 164146 [(54713, 164139, 1)],
  Step.prime 164147, Step.prime 164173, Step.prime 164201, Step.prime 164209,
  Step.prime 164233, Step.prime 164251, Step.prime 164279, Step.prime 164299,
  Step.prime 164321, Step.prime 164341, Step.prime 164363, Step.prime 164387,
  Step.prime 164413, Step.prime 164431, Step.prime 164449, Step.prime 164477,
  Step.prime 164503, Step.prime 164531,
  Step.gap 164540 164569 82279 164558 [(54851, 164553, 1)],
  Step.prime 164569, Step.prime 164587, Step.prime 164599, Step.prime 164627,
  Step.prime 164653, Step.prime 164677, Step.prime 164701, Step.prime 164729,
  Step.prime 164743, Step.prime 164771, Step.prime 164789, Step.prime 164809,
  Step.prime 164837, Step.prime 164839,
  Step.gap 164852 164881 41213 164852 [(32971, 164855, 1), (32971, 164855, 2), (32971, 164855, 3)],
  Step.prime 164881, Step.prime 164893, Step.prime 164911,
  Step.gap 164924 164953 82469 164938 [(54979, 164937, 1)],
  Step.prime 164953, Step.prime 164963, Step.prime 164987, Step.prime 165001,
  Step.gap 165008 165037 82507 165014 [(55009, 165027, 1)],
  Step.prime 165037
]
private lemma cert_chunk8 : checkChunk 163367 chunk8 165037 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 165059, Step.prime 165083, Step.prime 165103,
  Step.gap 165104 165133 82561 165122 [(33023, 165115, 2)],
  Step.prime 165133, Step.prime 165161, Step.prime 165181, Step.prime 165203,
  Step.prime 165229, Step.prime 165247,
  Step.gap 165258 165287 82633 165266 [(33053, 165265, 2)],
  Step.prime 165287, Step.prime 165313, Step.prime 165331, Step.prime 165349,
  Step.prime 165367, Step.prime 165391, Step.prime 165397,
  Step.gap 165408 165437 33083 165415 [(18379, 165411, 1), (18379, 165411, 3), (18379, 165411, 5), (18379, 165411, 7)],
  Step.prime 165437, Step.prime 165463, Step.prime 165479,
  Step.gap 165482 165511 55163 165489 [(11821, 165494, 4), (11821, 165494, 9)],
  Step.prime 165511, Step.prime 165533, Step.prime 165559, Step.prime 165587,
  Step.prime 165611, Step.prime 165617,
  Step.gap 165624 165653 82813 165626 [(55213, 165639, 1)],
  Step.prime 165653, Step.prime 165673, Step.prime 165701, Step.prime 165721,
  Step.prime 165749,
  Step.gap 165750 165779 82889 165778 [(55259, 165777, 1)],
  Step.prime 165779, Step.prime 165799, Step.prime 165817, Step.prime 165833,
  Step.prime 165857, Step.prime 165883, Step.prime 165901,
  Step.gap 165902 165931 82963 165926 [(33181, 165905, 2)],
  Step.prime 165931, Step.prime 165947, Step.prime 165961, Step.prime 165983,
  Step.gap 165984 166013 83003 166006 [(55337, 166011, 1)],
  Step.prime 166013, Step.prime 166031, Step.prime 166043, Step.prime 166063,
  Step.prime 166081, Step.prime 166099,
  Step.gap 166118 166147 83063 166126 [(55373, 166119, 1)],
  Step.prime 166147, Step.prime 166169, Step.prime 166189, Step.prime 166207,
  Step.prime 166219, Step.prime 166247, Step.prime 166273, Step.prime 166301,
  Step.prime 166319,
  Step.gap 166320 166349 55441 166323 [(23761, 166327, 2), (23761, 166327, 4)],
  Step.prime 166349, Step.prime 166363,
  Step.gap 166364 166393 55457 166371 [(41597, 166388, 1), (41597, 166388, 2)],
  Step.prime 166393, Step.prime 166417, Step.prime 166429, Step.prime 166457,
  Step.prime 166471, Step.prime 166487,
  Step.gap 166512 166541 83257 166514 [(2281, 166513, 36)],
  Step.prime 166541, Step.prime 166567, Step.prime 166571, Step.prime 166597,
  Step.prime 166619
]
private lemma cert_chunk9 : checkChunk 165037 chunk9 166619 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 166643, Step.prime 166669, Step.prime 166693, Step.prime 166703,
  Step.prime 166723, Step.prime 166741,
  Step.gap 166752 166781 83383 166766 [(55589, 166767, 1)],
  Step.prime 166781, Step.prime 166807, Step.prime 166823, Step.prime 166849,
  Step.prime 166871,
  Step.gap 166880 166909 83449 166898 [(55633, 166899, 1)],
  Step.prime 166909, Step.prime 166931, Step.prime 166949, Step.prime 166973,
  Step.prime 166987, Step.prime 167009, Step.prime 167033, Step.prime 167051,
  Step.prime 167077, Step.prime 167099, Step.prime 167119,
  Step.gap 167120 167149 83563 167126 [(55711, 167133, 1)],
  Step.prime 167149, Step.prime 167177, Step.prime 167197, Step.prime 167221,
  Step.prime 167249, Step.prime 167269,
  Step.gap 167280 167309 83641 167282 [(55763, 167289, 1)],
  Step.prime 167309, Step.prime 167329, Step.prime 167341,
  Step.gap 167352 167381 55787 167361 [(23909, 167363, 2), (23909, 167363, 4)],
  Step.prime 167381, Step.prime 167407, Step.prime 167429, Step.prime 167449,
  Step.prime 167471, Step.prime 167491,
  Step.gap 167492 167521 55837 167511 [(41879, 167516, 1), (41879, 167516, 2)],
  Step.prime 167521, Step.prime 167543,
  Step.gap 167564 167593 41893 167572 [(11969, 167566, 3), (11171, 167565, 7), (11969, 167566, 10)],
  Step.prime 167593, Step.prime 167621, Step.prime 167641, Step.prime 167663,
  Step.prime 167683, Step.prime 167711, Step.prime 167729, Step.prime 167747,
  Step.prime 167771, Step.prime 167779, Step.prime 167801, Step.prime 167809,
  Step.gap 167832 167861 41959 167836 [(3571, 167837, 11), (3571, 167837, 23), (3571, 167837, 35)],
  Step.prime 167861, Step.prime 167887, Step.prime 167911, Step.prime 167917,
  Step.gap 167924 167953 83969 167938 [(33589, 167945, 2)],
  Step.prime 167953, Step.prime 167971, Step.prime 167987, Step.prime 168013,
  Step.prime 168037, Step.prime 168043, Step.prime 168071, Step.prime 168089,
  Step.prime 168109, Step.prime 168127, Step.prime 168151,
  Step.gap 168164 168193 84089 168178 [(15289, 168179, 5)],
  Step.prime 168193, Step.prime 168211, Step.prime 168227, Step.prime 168253,
  Step.prime 168281, Step.prime 168293
]
private lemma cert_chunk10 : checkChunk 166619 chunk10 168293 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.gap 168294 168323 56101 168303 [(24043, 168301, 2), (24043, 168301, 4)],
  Step.prime 168323, Step.prime 168347, Step.prime 168353,
  Step.gap 168362 168391 84191 168382 [(56123, 168369, 1)],
  Step.prime 168391, Step.prime 168409, Step.prime 168433, Step.prime 168457,
  Step.prime 168481, Step.prime 168499, Step.prime 168527, Step.prime 168541,
  Step.prime 168559,
  Step.gap 168570 168599 28097 168582 [(24083, 168581, 1), (24083, 168581, 2), (24083, 168581, 3), (24083, 168581, 4), (24083, 168581, 5)],
  Step.prime 168599, Step.prime 168617, Step.prime 168643,
  Step.gap 168644 168673 28111 168666 [(12973, 168649, 2), (12973, 168649, 4), (12973, 168649, 6), (12973, 168649, 8), (12973, 168649, 10)],
  Step.prime 168673, Step.prime 168697, Step.prime 168719, Step.prime 168743,
  Step.prime 168769, Step.prime 168781, Step.prime 168803,
  Step.gap 168822 168851 16883 168830 [(9931, 168827, 1), (9931, 168827, 3), (9931, 168827, 5), (9931, 168827, 6), (9931, 168827, 8), (9931, 168827, 10), (9931, 168827, 11), (9931, 168827, 13), (9931, 168827, 15)],
  Step.prime 168851, Step.prime 168869, Step.prime 168893, Step.prime 168913,
  Step.prime 168937, Step.prime 168943,
  Step.gap 168948 168977 84481 168962 [(33791, 168955, 2)],
  Step.prime 168977, Step.prime 169003, Step.prime 169019,
  Step.gap 169020 169049 84523 169046 [(33809, 169045, 2)],
  Step.prime 169049, Step.prime 169069, Step.prime 169097, Step.prime 169111,
  Step.prime 169129, Step.prime 169151, Step.prime 169177, Step.prime 169199,
  Step.prime 169219, Step.prime 169243, Step.prime 169259, Step.prime 169283,
  Step.prime 169307, Step.prime 169327, Step.prime 169343, Step.prime 169369,
  Step.prime 169373, Step.prime 169399, Step.prime 169427,
  Step.gap 169428 169457 84719 169438 [(56479, 169437, 1)],
  Step.prime 169457, Step.prime 169483, Step.prime 169501, Step.prime 169523,
  Step.prime 169531, Step.prime 169553, Step.prime 169567, Step.prime 169591,
  Step.prime 169607, Step.prime 169633, Step.prime 169661, Step.prime 169681,
  Step.prime 169709, Step.prime 169733, Step.prime 169753, Step.prime 169777,
  Step.prime 169789, Step.prime 169817, Step.prime 169843, Step.prime 169859,
  Step.gap 169860 169889 56629 169887 [(42467, 169868, 1), (42467, 169868, 2)],
  Step.prime 169889, Step.prime 169913, Step.prime 169937
]
private lemma cert_chunk11 : checkChunk 168293 chunk11 169937 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 169957,
  Step.gap 169958 169987 84991 169982 [(56659, 169977, 1)],
  Step.prime 169987, Step.prime 170003, Step.prime 170029, Step.prime 170057,
  Step.prime 170081, Step.prime 170101, Step.prime 170123, Step.prime 170141,
  Step.prime 170167, Step.prime 170189, Step.prime 170213, Step.prime 170239,
  Step.prime 170267, Step.prime 170293, Step.prime 170299, Step.prime 170327,
  Step.prime 170353, Step.prime 170371, Step.prime 170393, Step.prime 170413,
  Step.prime 170441, Step.prime 170447, Step.prime 170473, Step.prime 170497,
  Step.prime 170509, Step.prime 170537, Step.prime 170557, Step.prime 170579,
  Step.prime 170603, Step.prime 170627, Step.prime 170647, Step.prime 170669,
  Step.prime 170689, Step.prime 170711,
  Step.gap 170712 170741 85369 170738 [(56911, 170733, 1)],
  Step.prime 170741, Step.prime 170767, Step.prime 170777, Step.prime 170801,
  Step.prime 170827, Step.prime 170851, Step.prime 170873, Step.prime 170899,
  Step.prime 170927, Step.prime 170953, Step.prime 170971,
  Step.gap 170978 171007 56999 170997 [(17099, 170990, 3), (17099, 170990, 6)],
  Step.prime 171007, Step.prime 171029, Step.prime 171053, Step.prime 171079,
  Step.prime 171103, Step.prime 171131,
  Step.gap 171132 171161 85577 171154 [(57047, 171141, 1)],
  Step.prime 171161, Step.prime 171179, Step.prime 171203,
  Step.gap 171204 171233 85607 171214 [(57077, 171231, 1)],
  Step.prime 171233, Step.prime 171253, Step.prime 171271, Step.prime 171299,
  Step.prime 171317, Step.prime 171341,
  Step.gap 171354 171383 57119 171357 [(42841, 171364, 1), (42841, 171364, 2)],
  Step.prime 171383, Step.prime 171403, Step.prime 171427, Step.prime 171449,
  Step.prime 171473, Step.prime 171491, Step.prime 171517, Step.prime 171541,
  Step.prime 171559, Step.prime 171583,
  Step.gap 171588 171617 57203 171609 [(42901, 171604, 1), (42901, 171604, 2)],
  Step.prime 171617, Step.prime 171641, Step.prime 171659
]
private lemma cert_chunk12 : checkChunk 169937 chunk12 171659 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 171679, Step.prime 171707, Step.prime 171733, Step.prime 171761,
  Step.prime 171763,
  Step.gap 171764 171793 85889 171778 [(57259, 171777, 1)],
  Step.prime 171793, Step.prime 171811, Step.prime 171827, Step.prime 171851,
  Step.prime 171877, Step.prime 171889, Step.prime 171917, Step.prime 171937,
  Step.prime 171947,
  Step.gap 171972 172001 7817 171974 [(3659, 171973, 2), (3659, 171973, 4), (3659, 171973, 6), (3659, 171973, 8), (3659, 171973, 10), (3659, 171973, 12), (3659, 171973, 14), (3659, 171973, 17), (3659, 171973, 19), (3659, 171973, 21), (3659, 171973, 23), (3659, 171973, 25), (3659, 171973, 27), (3659, 171973, 29), (3659, 171973, 32), (3659, 171973, 34), (3659, 171973, 36), (3659, 171973, 38), (3659, 171973, 40), (3659, 171973, 42), (3659, 171973, 44)],
  Step.prime 172001, Step.prime 172027, Step.prime 172049, Step.prime 172069,
  Step.prime 172097,
  Step.gap 172098 172127 57373 172119 [(34421, 172105, 1), (34421, 172105, 3)],
  Step.prime 172127, Step.prime 172153, Step.prime 172181, Step.prime 172199,
  Step.prime 172223, Step.prime 172243, Step.prime 172259, Step.prime 172283,
  Step.prime 172307, Step.prime 172331, Step.prime 172357, Step.prime 172373,
  Step.prime 172399, Step.prime 172427, Step.prime 172441,
  Step.gap 172460 172489 57487 172461 [(43117, 172468, 1), (43117, 172468, 2)],
  Step.prime 172489, Step.prime 172517, Step.prime 172541, Step.prime 172561,
  Step.prime 172589, Step.prime 172607, Step.prime 172633, Step.prime 172657,
  Step.prime 172681, Step.prime 172709, Step.prime 172721, Step.prime 172741,
  Step.prime 172759, Step.prime 172787, Step.prime 172807, Step.prime 172829,
  Step.prime 172853, Step.prime 172877, Step.prime 172883,
  Step.gap 172904 172933 86453 172906 [(57637, 172911, 1)],
  Step.prime 172933,
  Step.gap 172940 172969 86477 172954 [(57653, 172959, 1)],
  Step.prime 172969, Step.prime 172993, Step.prime 173021, Step.prime 173039,
  Step.prime 173059, Step.prime 173087, Step.prime 173099,
  Step.gap 173108 173137 86561 173122 [(57709, 173127, 1)],
  Step.prime 173137, Step.prime 173149, Step.prime 173177, Step.prime 173191,
  Step.prime 173219,
  Step.gap 173220 173249 34649 173245 [(28871, 173226, 1), (28871, 173226, 2), (28871, 173226, 3), (28871, 173226, 4)],
  Step.prime 173249, Step.prime 173273, Step.prime 173297, Step.prime 173309,
  Step.gap 173318 173347 57773 173319 [(43331, 173324, 1), (43331, 173324, 2)],
  Step.prime 173347, Step.prime 173359,
  Step.gap 173387 173429 14449 173388 [(2089, 173387, 6), (2089, 173387, 13), (2089, 173387, 20), (2089, 173387, 27), (2089, 173387, 34), (2089, 173387, 41), (2089, 173387, 48), (2089, 173387, 55), (2089, 173387, 62), (2089, 173387, 69), (2089, 173387, 76)]
]
private lemma cert_chunk13 : checkChunk 171659 chunk13 173387 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.gap 173400 173429 57803 173409 [(17341, 173410, 3), (17341, 173410, 6)],
  Step.prime 173429, Step.prime 173431,
  Step.gap 173444 173473 86729 173458 [(19273, 173457, 4)],
  Step.prime 173473, Step.prime 173501,
  Step.gap 173502 173531 86753 173506 [(57839, 173517, 1)],
  Step.prime 173531, Step.prime 173549, Step.prime 173573, Step.prime 173599,
  Step.prime 173617, Step.prime 173629, Step.prime 173651, Step.prime 173671,
  Step.prime 173699, Step.prime 173713, Step.prime 173741, Step.prime 173743,
  Step.gap 173744 173773 57923 173769 [(43441, 173764, 1), (43441, 173764, 2)],
  Step.prime 173773, Step.prime 173783, Step.prime 173807, Step.prime 173827,
  Step.prime 173851, Step.prime 173867, Step.prime 173891, Step.prime 173917,
  Step.prime 173933,
  Step.gap 173940 173969 86981 173962 [(24851, 173957, 3)],
  Step.prime 173969, Step.prime 173993, Step.prime 174019, Step.prime 174047,
  Step.prime 174071, Step.prime 174091, Step.prime 174101, Step.prime 174121,
  Step.prime 174149, Step.prime 174169, Step.prime 174197, Step.prime 174221,
  Step.prime 174241, Step.prime 174263, Step.prime 174289, Step.prime 174311,
  Step.prime 174337, Step.prime 174347, Step.prime 174367, Step.prime 174389,
  Step.prime 174413, Step.prime 174431, Step.prime 174457, Step.prime 174481,
  Step.prime 174491,
  Step.gap 174498 174527 87257 174514 [(58171, 174513, 1)],
  Step.prime 174527, Step.prime 174533,
  Step.gap 174540 174569 87281 174562 [(9187, 174553, 9)],
  Step.prime 174569, Step.prime 174583, Step.prime 174599, Step.prime 174617,
  Step.prime 174637, Step.prime 174659, Step.prime 174679, Step.prime 174703,
  Step.prime 174721, Step.prime 174749, Step.prime 174773, Step.prime 174799,
  Step.prime 174821, Step.prime 174829, Step.prime 174851, Step.prime 174877,
  Step.prime 174901, Step.prime 174929, Step.prime 174943, Step.prime 174959,
  Step.gap 174960 174989 87491 174982 [(58321, 174963, 1)],
  Step.prime 174989, Step.prime 175013
]
private lemma cert_chunk14 : checkChunk 173387 chunk14 175000 = true := by
  decide +kernel

private theorem erdos_677_m_150000_to_174999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 150000 ≤ m) (hm_hi : m < 175000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 151651
  · exact checkChunk_sound chunk0 150000 151651 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 153271
    · exact checkChunk_sound chunk1 151651 153271 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 154943
      · exact checkChunk_sound chunk2 153271 154943 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 156641
        · exact checkChunk_sound chunk3 154943 156641 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 158329
          · exact checkChunk_sound chunk4 156641 158329 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 160019
            · exact checkChunk_sound chunk5 158329 160019 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 161688
              · exact checkChunk_sound chunk6 160019 161688 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 163367
                · exact checkChunk_sound chunk7 161688 163367 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 165037
                  · exact checkChunk_sound chunk8 163367 165037 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 166619
                    · exact checkChunk_sound chunk9 165037 166619 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 168293
                      · exact checkChunk_sound chunk10 166619 168293 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 169937
                        · exact checkChunk_sound chunk11 168293 169937 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 171659
                          · exact checkChunk_sound chunk12 169937 171659 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 173387
                            · exact checkChunk_sound chunk13 171659 173387 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 173387 175000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_150000_to_174999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
