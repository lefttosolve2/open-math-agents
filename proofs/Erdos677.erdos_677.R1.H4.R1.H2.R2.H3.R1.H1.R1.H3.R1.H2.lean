import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2`.
Covers `m in [75000, 100000)` for all `29 <= k` using a 1212-step
prime-ladder and multi-witness gap certificate (1098 prime steps, 114 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 160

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 101000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 160) * (3 + 2 * 160) := by omega
    have hnodiv := noDivFrom_sound n 160 3 h (by omega) hbound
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
    decide (p2 < 101000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 101000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 101000) &&
    isPrimeFast pNext &&
    decide (p1 < 101000) && isPrimeFast p1 &&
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
  Step.prime 75029, Step.prime 75041,
  Step.gap 75050 75079 37529 75058 [(15013, 75065, 2)],
  Step.prime 75079, Step.prime 75083, Step.prime 75109, Step.prime 75133,
  Step.prime 75161, Step.prime 75181, Step.prime 75209, Step.prime 75227,
  Step.prime 75253, Step.prime 75277, Step.prime 75289, Step.prime 75307,
  Step.prime 75329, Step.prime 75353, Step.prime 75377, Step.prime 75403,
  Step.prime 75431, Step.prime 75437,
  Step.gap 75450 75479 25153 75459 [(15091, 75455, 1), (15091, 75455, 3)],
  Step.prime 75479, Step.prime 75503, Step.prime 75527, Step.prime 75553,
  Step.prime 75577, Step.prime 75583, Step.prime 75611, Step.prime 75629,
  Step.prime 75653, Step.prime 75679, Step.prime 75707, Step.prime 75731,
  Step.prime 75743, Step.prime 75767, Step.prime 75793, Step.prime 75821,
  Step.prime 75833, Step.prime 75853, Step.prime 75869, Step.prime 75883,
  Step.gap 75884 75913 37951 75902 [(25303, 75909, 1)],
  Step.prime 75913, Step.prime 75941, Step.prime 75967, Step.prime 75991,
  Step.prime 76003, Step.prime 76031, Step.prime 76039,
  Step.gap 76050 76079 19013 76052 [(5851, 76063, 3), (5851, 76063, 6), (5851, 76063, 9)],
  Step.prime 76079, Step.prime 76103, Step.prime 76129, Step.prime 76157,
  Step.prime 76163,
  Step.gap 76178 76207 12697 76182 [(10883, 76181, 1), (10883, 76181, 2), (10883, 76181, 3), (10883, 76181, 4), (10883, 76181, 5)],
  Step.prime 76207, Step.prime 76231, Step.prime 76259, Step.prime 76283,
  Step.prime 76303,
  Step.gap 76304 76333 38153 76306 [(25439, 76317, 1)],
  Step.prime 76333, Step.prime 76343, Step.prime 76369, Step.prime 76387,
  Step.prime 76403, Step.prime 76423, Step.prime 76441, Step.prime 76463,
  Step.prime 76487, Step.prime 76511, Step.prime 76537, Step.prime 76561,
  Step.prime 76579, Step.prime 76607, Step.prime 76631, Step.prime 76651,
  Step.prime 76679
]
private lemma cert_chunk0 : checkChunk 75000 chunk0 76679 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 76697, Step.prime 76717, Step.prime 76733, Step.prime 76757,
  Step.prime 76781, Step.prime 76801, Step.prime 76829, Step.prime 76847,
  Step.prime 76873, Step.prime 76883, Step.prime 76907, Step.prime 76919,
  Step.prime 76943, Step.prime 76963, Step.prime 76991, Step.prime 77017,
  Step.prime 77041, Step.prime 77069, Step.prime 77093, Step.prime 77101,
  Step.gap 77108 77137 38561 77122 [(25703, 77109, 1)],
  Step.prime 77137, Step.prime 77153, Step.prime 77171, Step.prime 77191,
  Step.prime 77213, Step.prime 77239, Step.prime 77267, Step.prime 77291,
  Step.prime 77317, Step.prime 77339, Step.prime 77359, Step.prime 77383,
  Step.gap 77388 77417 38699 77398 [(25801, 77403, 1)],
  Step.prime 77417, Step.prime 77431, Step.prime 77447, Step.prime 77471,
  Step.prime 77491, Step.prime 77513, Step.prime 77527, Step.prime 77551,
  Step.prime 77573, Step.prime 77591, Step.prime 77617, Step.prime 77641,
  Step.prime 77659, Step.prime 77687, Step.prime 77713, Step.prime 77731,
  Step.prime 77747, Step.prime 77773, Step.prime 77801, Step.prime 77813,
  Step.prime 77839, Step.prime 77867, Step.prime 77893, Step.prime 77899,
  Step.gap 77900 77929 38959 77918 [(25969, 77907, 1)],
  Step.prime 77929, Step.prime 77951, Step.prime 77977, Step.prime 77999,
  Step.prime 78017, Step.prime 78041, Step.prime 78059, Step.prime 78079,
  Step.prime 78101, Step.prime 78121, Step.prime 78139, Step.prime 78167,
  Step.prime 78193, Step.prime 78203, Step.prime 78229, Step.prime 78241,
  Step.prime 78259, Step.prime 78283, Step.prime 78311, Step.prime 78317,
  Step.prime 78341, Step.prime 78367
]
private lemma cert_chunk1 : checkChunk 76679 chunk1 78367 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 78372 78401 39191 78382 [(15679, 78395, 2)],
  Step.prime 78401, Step.prime 78427, Step.prime 78439, Step.prime 78467,
  Step.prime 78487, Step.prime 78511, Step.prime 78539, Step.prime 78553,
  Step.prime 78577, Step.prime 78593, Step.prime 78607, Step.prime 78623,
  Step.prime 78649, Step.prime 78653,
  Step.gap 78662 78691 39341 78682 [(26227, 78681, 1)],
  Step.prime 78691, Step.prime 78713, Step.prime 78737,
  Step.gap 78750 78779 39383 78766 [(26251, 78753, 1)],
  Step.prime 78779, Step.prime 78803, Step.prime 78823, Step.prime 78839,
  Step.prime 78857, Step.prime 78877, Step.prime 78901, Step.prime 78929,
  Step.prime 78941,
  Step.gap 78948 78977 26321 78963 [(19739, 78956, 1), (19739, 78956, 2)],
  Step.prime 78977, Step.prime 78989,
  Step.gap 79002 79031 39509 79018 [(26339, 79017, 1)],
  Step.prime 79031, Step.prime 79043, Step.prime 79063, Step.prime 79087,
  Step.prime 79111, Step.prime 79139, Step.prime 79159, Step.prime 79187,
  Step.prime 79201, Step.prime 79229, Step.prime 79241, Step.prime 79259,
  Step.prime 79283, Step.prime 79309, Step.prime 79337, Step.prime 79357,
  Step.prime 79379, Step.prime 79399, Step.prime 79427, Step.prime 79451,
  Step.gap 79452 79481 39733 79466 [(26489, 79467, 1)],
  Step.prime 79481, Step.prime 79493,
  Step.gap 79502 79531 39761 79522 [(26501, 79503, 1)],
  Step.prime 79531, Step.prime 79559, Step.prime 79579, Step.prime 79601,
  Step.prime 79627, Step.prime 79633, Step.prime 79657, Step.prime 79669,
  Step.prime 79697, Step.prime 79699,
  Step.gap 79726 79757 39863 79726 [(1307, 79727, 30)],
  Step.gap 79728 79757 39877 79754 [(11393, 79751, 3)],
  Step.prime 79757, Step.prime 79777, Step.prime 79801, Step.prime 79829,
  Step.prime 79847, Step.prime 79873, Step.prime 79901, Step.prime 79907,
  Step.gap 79910 79939 26641 79923 [(19979, 79916, 1), (19979, 79916, 2)],
  Step.prime 79939, Step.prime 79967, Step.prime 79987
]
private lemma cert_chunk2 : checkChunk 78367 chunk2 79987 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 79999, Step.prime 80021, Step.prime 80039, Step.prime 80051,
  Step.prime 80077,
  Step.gap 80078 80107 40039 80078 [(26701, 80103, 1)],
  Step.prime 80107, Step.prime 80111,
  Step.gap 80112 80141 40063 80126 [(26713, 80139, 1)],
  Step.prime 80141, Step.prime 80167, Step.prime 80191, Step.prime 80209,
  Step.prime 80233, Step.prime 80251, Step.prime 80279, Step.prime 80287,
  Step.prime 80309, Step.prime 80329, Step.prime 80347, Step.prime 80369,
  Step.prime 80387, Step.prime 80407, Step.prime 80429, Step.prime 80449,
  Step.prime 80473, Step.prime 80491, Step.prime 80513, Step.prime 80537,
  Step.prime 80557, Step.prime 80567,
  Step.gap 80570 80599 40289 80578 [(26863, 80589, 1)],
  Step.prime 80599, Step.prime 80627, Step.prime 80651, Step.prime 80677,
  Step.prime 80701, Step.prime 80713, Step.prime 80737, Step.prime 80761,
  Step.prime 80789, Step.prime 80809, Step.prime 80833, Step.prime 80849,
  Step.prime 80863,
  Step.gap 80868 80897 26959 80877 [(20219, 80876, 1), (20219, 80876, 2)],
  Step.prime 80897, Step.prime 80923, Step.prime 80933, Step.prime 80953,
  Step.prime 80963, Step.prime 80989, Step.prime 81017, Step.prime 81043,
  Step.prime 81071, Step.prime 81097, Step.prime 81119, Step.prime 81131,
  Step.prime 81157, Step.prime 81181, Step.prime 81203, Step.prime 81223,
  Step.prime 81239,
  Step.gap 81252 81281 40627 81254 [(16253, 81265, 2)],
  Step.prime 81281, Step.prime 81307, Step.prime 81331, Step.prime 81359,
  Step.prime 81373, Step.prime 81401, Step.prime 81421, Step.prime 81439,
  Step.prime 81463,
  Step.gap 81480 81509 6791 81492 [(4793, 81481, 1), (4793, 81481, 2), (4793, 81481, 4), (4793, 81481, 5), (4793, 81481, 7), (4793, 81481, 8), (4793, 81481, 9), (4793, 81481, 11), (4793, 81481, 12), (4793, 81481, 14), (4793, 81481, 15)],
  Step.prime 81509, Step.prime 81533, Step.prime 81559, Step.prime 81569,
  Step.gap 81582 81611 27197 81591 [(20399, 81596, 1), (20399, 81596, 2)],
  Step.prime 81611, Step.prime 81637
]
private lemma cert_chunk3 : checkChunk 79987 chunk3 81637 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 81649, Step.prime 81677, Step.prime 81703, Step.prime 81727,
  Step.prime 81749, Step.prime 81773, Step.prime 81799, Step.prime 81817,
  Step.prime 81839, Step.prime 81853, Step.prime 81869, Step.prime 81883,
  Step.prime 81901, Step.prime 81929, Step.prime 81953, Step.prime 81973,
  Step.gap 81974 82003 40993 81986 [(27329, 81987, 1)],
  Step.prime 82003, Step.prime 82031, Step.prime 82051, Step.prime 82073,
  Step.gap 82100 82129 41051 82102 [(27367, 82101, 1)],
  Step.prime 82129, Step.prime 82153, Step.prime 82171, Step.prime 82193,
  Step.prime 82219, Step.prime 82241, Step.prime 82267, Step.prime 82279,
  Step.prime 82307,
  Step.gap 82310 82339 41161 82322 [(27437, 82311, 1)],
  Step.prime 82339, Step.prime 82361, Step.prime 82387, Step.prime 82393,
  Step.prime 82421,
  Step.gap 82428 82457 41221 82442 [(27481, 82443, 1)],
  Step.prime 82457, Step.prime 82483, Step.prime 82507, Step.prime 82531,
  Step.prime 82559, Step.prime 82571, Step.prime 82591, Step.prime 82619,
  Step.prime 82633, Step.prime 82657,
  Step.gap 82670 82699 41341 82682 [(9187, 82683, 4)],
  Step.prime 82699, Step.prime 82727, Step.prime 82729, Step.prime 82757,
  Step.prime 82781, Step.prime 82799, Step.prime 82813, Step.prime 82837,
  Step.prime 82847,
  Step.gap 82854 82883 20719 82876 [(16573, 82865, 1), (16573, 82865, 2), (16573, 82865, 3)],
  Step.prime 82883, Step.prime 82903, Step.prime 82913, Step.prime 82939,
  Step.prime 82963, Step.prime 82981, Step.prime 83009, Step.prime 83023,
  Step.prime 83047, Step.prime 83071, Step.prime 83093, Step.prime 83117,
  Step.prime 83137,
  Step.gap 83148 83177 41579 83158 [(16633, 83165, 2)],
  Step.prime 83177, Step.prime 83203, Step.prime 83231, Step.prime 83257,
  Step.prime 83273, Step.prime 83299, Step.prime 83311, Step.prime 83339
]
private lemma cert_chunk4 : checkChunk 81637 chunk4 83339 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 83357, Step.prime 83383, Step.prime 83407, Step.prime 83431,
  Step.prime 83459, Step.prime 83477, Step.prime 83497,
  Step.gap 83508 83537 41761 83522 [(16703, 83515, 2)],
  Step.prime 83537, Step.prime 83563, Step.prime 83591, Step.prime 83617,
  Step.prime 83641, Step.prime 83663, Step.prime 83689, Step.prime 83717,
  Step.prime 83737, Step.prime 83761, Step.prime 83777, Step.prime 83791,
  Step.prime 83813, Step.prime 83833, Step.prime 83857, Step.prime 83873,
  Step.prime 83891, Step.prime 83911, Step.prime 83939,
  Step.gap 83940 83969 41983 83966 [(27983, 83949, 1)],
  Step.prime 83969, Step.prime 83987, Step.prime 84011, Step.prime 84017,
  Step.gap 84018 84047 42023 84046 [(9337, 84033, 4)],
  Step.prime 84047, Step.prime 84067, Step.prime 84089,
  Step.gap 84092 84121 28031 84093 [(21023, 84092, 1), (21023, 84092, 2)],
  Step.prime 84121, Step.prime 84143, Step.prime 84163, Step.prime 84191,
  Step.prime 84211, Step.prime 84239, Step.prime 84263,
  Step.gap 84270 84299 42139 84278 [(28097, 84291, 1)],
  Step.prime 84299, Step.prime 84319, Step.prime 84347, Step.prime 84349,
  Step.prime 84377, Step.prime 84401, Step.prime 84421, Step.prime 84449,
  Step.prime 84467, Step.prime 84481, Step.prime 84509, Step.prime 84533,
  Step.prime 84559,
  Step.gap 84560 84589 42293 84586 [(9397, 84573, 4)],
  Step.prime 84589,
  Step.gap 84600 84629 42307 84614 [(28201, 84603, 1)],
  Step.prime 84629, Step.prime 84653, Step.prime 84673, Step.prime 84701,
  Step.prime 84719, Step.prime 84737, Step.prime 84761, Step.prime 84787,
  Step.prime 84811, Step.prime 84827,
  Step.gap 84828 84857 28283 84849 [(21211, 84844, 1), (21211, 84844, 2)],
  Step.prime 84857, Step.prime 84871,
  Step.gap 84884 84913 42443 84886 [(28297, 84891, 1)],
  Step.prime 84913, Step.prime 84919, Step.prime 84947, Step.prime 84967,
  Step.prime 84991
]
private lemma cert_chunk5 : checkChunk 83339 chunk5 84991 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 85009, Step.prime 85037, Step.prime 85061, Step.prime 85087,
  Step.prime 85109, Step.prime 85133, Step.prime 85159,
  Step.gap 85164 85193 42589 85178 [(28393, 85179, 1)],
  Step.prime 85193, Step.prime 85213, Step.prime 85237, Step.prime 85259,
  Step.gap 85268 85297 42643 85286 [(28429, 85287, 1)],
  Step.prime 85297, Step.prime 85313, Step.prime 85333, Step.prime 85361,
  Step.prime 85381,
  Step.gap 85382 85411 42703 85406 [(28463, 85389, 1)],
  Step.prime 85411, Step.prime 85439, Step.prime 85453, Step.prime 85469,
  Step.prime 85487, Step.prime 85513, Step.prime 85531, Step.prime 85549,
  Step.prime 85577, Step.prime 85601, Step.prime 85627, Step.prime 85643,
  Step.prime 85669, Step.prime 85691, Step.prime 85717, Step.prime 85733,
  Step.prime 85751,
  Step.gap 85752 85781 28591 85773 [(12253, 85771, 2), (12253, 85771, 4)],
  Step.prime 85781, Step.prime 85793, Step.prime 85819, Step.prime 85847,
  Step.prime 85853,
  Step.gap 85860 85889 42937 85874 [(28627, 85881, 1)],
  Step.prime 85889, Step.prime 85909, Step.prime 85933,
  Step.gap 85961 85991 14327 85962 [(1283, 85961, 11), (1283, 85961, 22), (1283, 85961, 33), (1283, 85961, 44), (1283, 85961, 55)],
  Step.gap 85962 85991 42989 85978 [(28663, 85989, 1)],
  Step.prime 85991, Step.prime 86017, Step.prime 86029,
  Step.gap 86040 86069 17209 86045 [(14341, 86046, 1), (14341, 86046, 2), (14341, 86046, 3), (14341, 86046, 4)],
  Step.prime 86069, Step.prime 86083, Step.prime 86111, Step.prime 86137,
  Step.prime 86161, Step.prime 86183, Step.prime 86209,
  Step.gap 86210 86239 43117 86234 [(5749, 86235, 7)],
  Step.prime 86239, Step.prime 86263, Step.prime 86291, Step.prime 86311,
  Step.prime 86323, Step.prime 86351, Step.prime 86371, Step.prime 86399,
  Step.prime 86423, Step.prime 86441, Step.prime 86467, Step.prime 86491,
  Step.prime 86509, Step.prime 86533, Step.prime 86561, Step.prime 86587,
  Step.prime 86599, Step.prime 86627, Step.prime 86629,
  Step.gap 86648 86677 12379 86653 [(10831, 86648, 1), (10831, 86648, 2), (10831, 86648, 3), (10831, 86648, 4), (10831, 86648, 5), (10831, 86648, 6)],
  Step.prime 86677
]
private lemma cert_chunk6 : checkChunk 84991 chunk6 86677 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 86693, Step.prime 86719, Step.prime 86743, Step.prime 86771,
  Step.prime 86783,
  Step.gap 86784 86813 43403 86806 [(28933, 86799, 1)],
  Step.prime 86813, Step.prime 86837, Step.prime 86861, Step.prime 86869,
  Step.gap 86891 86923 12413 86891 [(5431, 86896, 2), (5431, 86896, 4), (5431, 86896, 6), (5431, 86896, 9), (5431, 86896, 11), (5431, 86896, 13)],
  Step.gap 86894 86923 43457 86914 [(17383, 86915, 2)],
  Step.prime 86923, Step.prime 86951, Step.prime 86969, Step.prime 86993,
  Step.prime 87013, Step.prime 87041, Step.prime 87049, Step.prime 87071,
  Step.prime 87083, Step.prime 87107, Step.prime 87133, Step.prime 87151,
  Step.prime 87179, Step.prime 87187, Step.prime 87211, Step.prime 87223,
  Step.prime 87251, Step.prime 87277, Step.prime 87299, Step.prime 87323,
  Step.prime 87337, Step.prime 87359, Step.prime 87383, Step.prime 87407,
  Step.prime 87433, Step.prime 87443,
  Step.gap 87444 87473 29153 87459 [(21863, 87452, 1), (21863, 87452, 2)],
  Step.prime 87473, Step.prime 87491, Step.prime 87517, Step.prime 87541,
  Step.prime 87559, Step.prime 87587, Step.prime 87613, Step.prime 87641,
  Step.prime 87649, Step.prime 87671, Step.prime 87697, Step.prime 87721,
  Step.prime 87743, Step.prime 87767, Step.prime 87793, Step.prime 87811,
  Step.prime 87833, Step.prime 87853, Step.prime 87881, Step.prime 87887,
  Step.prime 87911, Step.prime 87931, Step.prime 87959, Step.prime 87977,
  Step.prime 88003, Step.prime 88019, Step.prime 88037,
  Step.gap 88040 88069 44029 88058 [(29347, 88041, 1)],
  Step.prime 88069, Step.prime 88093, Step.prime 88117, Step.prime 88129,
  Step.gap 88140 88169 44071 88142 [(29383, 88149, 1)],
  Step.prime 88169, Step.prime 88177,
  Step.gap 88182 88211 44101 88202 [(29401, 88203, 1)],
  Step.prime 88211, Step.prime 88237, Step.prime 88261, Step.prime 88289,
  Step.prime 88301, Step.prime 88327
]
private lemma cert_chunk7 : checkChunk 86677 chunk7 88327 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 88339,
  Step.gap 88350 88379 44179 88358 [(29453, 88359, 1)],
  Step.prime 88379, Step.prime 88397, Step.prime 88423, Step.prime 88427,
  Step.gap 88434 88463 44221 88442 [(29483, 88449, 1)],
  Step.prime 88463, Step.prime 88471, Step.prime 88499, Step.prime 88523,
  Step.prime 88547,
  Step.gap 88560 88589 44281 88562 [(17713, 88565, 2)],
  Step.prime 88589, Step.prime 88609,
  Step.gap 88614 88643 22159 88636 [(14771, 88626, 1), (3853, 88619, 11), (14771, 88626, 4)],
  Step.prime 88643, Step.prime 88667, Step.prime 88681,
  Step.gap 88692 88721 44351 88702 [(29569, 88707, 1)],
  Step.prime 88721, Step.prime 88747, Step.prime 88771, Step.prime 88799,
  Step.prime 88819, Step.prime 88843, Step.prime 88867, Step.prime 88883,
  Step.prime 88903, Step.prime 88919, Step.prime 88937, Step.prime 88951,
  Step.prime 88969, Step.prime 88997, Step.prime 89021, Step.prime 89041,
  Step.prime 89069, Step.prime 89087, Step.prime 89113, Step.prime 89137,
  Step.prime 89153,
  Step.gap 89160 89189 44587 89174 [(29723, 89169, 1)],
  Step.prime 89189, Step.prime 89213, Step.prime 89237, Step.prime 89261,
  Step.prime 89273, Step.prime 89293, Step.prime 89317, Step.prime 89329,
  Step.gap 89334 89363 14891 89346 [(12763, 89341, 1), (12763, 89341, 2), (12763, 89341, 3), (12763, 89341, 4), (12763, 89341, 5)],
  Step.prime 89363, Step.prime 89387, Step.prime 89413, Step.prime 89431,
  Step.prime 89459, Step.prime 89477, Step.prime 89501, Step.prime 89527,
  Step.prime 89533, Step.prime 89561, Step.prime 89567, Step.prime 89591,
  Step.prime 89611, Step.prime 89633, Step.prime 89659, Step.prime 89681,
  Step.prime 89689,
  Step.gap 89710 89753 8971 89710 [(5981, 89715, 1), (2039, 89716, 8), (5981, 89715, 4), (2039, 89716, 17), (5981, 89715, 7), (2039, 89716, 26), (5981, 89715, 10), (2039, 89716, 35), (5981, 89715, 13)],
  Step.gap 89724 89753 44867 89734 [(4723, 89737, 9)],
  Step.prime 89753, Step.prime 89779, Step.prime 89797, Step.prime 89821,
  Step.prime 89849, Step.prime 89867, Step.prime 89891, Step.prime 89917,
  Step.prime 89939, Step.prime 89963, Step.prime 89989
]
private lemma cert_chunk8 : checkChunk 88327 chunk8 89989 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 90017, Step.prime 90031, Step.prime 90059, Step.prime 90073,
  Step.prime 90089, Step.prime 90107, Step.prime 90127, Step.prime 90149,
  Step.prime 90173, Step.prime 90199, Step.prime 90227, Step.prime 90247,
  Step.prime 90271, Step.prime 90289, Step.prime 90313,
  Step.gap 90324 90353 30113 90339 [(6949, 90337, 4), (6949, 90337, 8)],
  Step.prime 90353, Step.prime 90379, Step.prime 90407,
  Step.gap 90408 90437 30139 90417 [(12919, 90433, 2), (12919, 90433, 4)],
  Step.prime 90437, Step.prime 90439,
  Step.gap 90440 90469 45233 90466 [(18089, 90445, 2)],
  Step.prime 90469, Step.prime 90481, Step.prime 90499, Step.prime 90527,
  Step.prime 90547,
  Step.gap 90554 90583 45281 90562 [(30187, 90561, 1)],
  Step.prime 90583, Step.prime 90599, Step.prime 90619, Step.prime 90647,
  Step.prime 90659, Step.prime 90679, Step.prime 90703, Step.prime 90731,
  Step.prime 90749,
  Step.gap 90758 90787 45389 90778 [(30259, 90777, 1)],
  Step.prime 90787, Step.prime 90803, Step.prime 90823, Step.prime 90847,
  Step.prime 90863, Step.prime 90887, Step.prime 90911, Step.prime 90931,
  Step.prime 90947, Step.prime 90971, Step.prime 90997, Step.prime 91019,
  Step.prime 91033,
  Step.gap 91050 91079 18211 91055 [(5059, 91062, 3), (5059, 91062, 7), (5059, 91062, 10), (5059, 91062, 14)],
  Step.prime 91079, Step.prime 91099, Step.prime 91127, Step.prime 91153,
  Step.prime 91163, Step.prime 91183, Step.prime 91199,
  Step.gap 91200 91229 45613 91226 [(30403, 91209, 1)],
  Step.prime 91229, Step.prime 91253,
  Step.gap 91254 91283 45641 91282 [(30427, 91281, 1)],
  Step.prime 91283, Step.prime 91309, Step.prime 91331,
  Step.gap 91338 91367 45677 91354 [(30449, 91347, 1)],
  Step.prime 91367, Step.prime 91393, Step.prime 91411, Step.prime 91433,
  Step.prime 91459, Step.prime 91463,
  Step.gap 91464 91493 45737 91474 [(30497, 91491, 1)],
  Step.prime 91493, Step.prime 91513, Step.prime 91541,
  Step.gap 91542 91571 45779 91558 [(30517, 91551, 1)],
  Step.prime 91571, Step.prime 91591
]
private lemma cert_chunk9 : checkChunk 89989 chunk9 91591 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.gap 91592 91621 30539 91617 [(22901, 91604, 1), (22901, 91604, 2)],
  Step.prime 91621, Step.prime 91639,
  Step.gap 91644 91673 45833 91666 [(30553, 91659, 1)],
  Step.prime 91673, Step.prime 91691, Step.prime 91711, Step.prime 91733,
  Step.prime 91757, Step.prime 91781, Step.prime 91807, Step.prime 91823,
  Step.prime 91841, Step.prime 91867, Step.prime 91873,
  Step.gap 91880 91909 45949 91898 [(30631, 91893, 1)],
  Step.prime 91909, Step.prime 91921, Step.prime 91943, Step.prime 91969,
  Step.prime 91997, Step.prime 92009, Step.prime 92033, Step.prime 92051,
  Step.prime 92077, Step.prime 92083, Step.prime 92111, Step.prime 92119,
  Step.prime 92143, Step.prime 92153, Step.prime 92179, Step.prime 92203,
  Step.prime 92227, Step.prime 92251, Step.prime 92269, Step.prime 92297,
  Step.prime 92317, Step.prime 92333, Step.prime 92357, Step.prime 92383,
  Step.prime 92401, Step.prime 92419, Step.prime 92431, Step.prime 92459,
  Step.prime 92479, Step.prime 92507,
  Step.gap 92522 92551 46261 92522 [(30841, 92523, 1)],
  Step.prime 92551, Step.prime 92569, Step.prime 92593,
  Step.gap 92594 92623 46309 92618 [(30871, 92613, 1)],
  Step.prime 92623, Step.prime 92647, Step.prime 92671, Step.prime 92699,
  Step.prime 92723, Step.prime 92737, Step.prime 92761, Step.prime 92789,
  Step.prime 92809, Step.prime 92831, Step.prime 92857, Step.prime 92867,
  Step.prime 92893, Step.prime 92921, Step.prime 92941, Step.prime 92959,
  Step.prime 92987, Step.prime 93001,
  Step.gap 93018 93047 46511 93022 [(2819, 93027, 16)],
  Step.prime 93047, Step.prime 93059, Step.prime 93083, Step.prime 93103,
  Step.prime 93131, Step.prime 93151, Step.prime 93179, Step.prime 93199,
  Step.gap 93200 93229 46601 93202 [(31069, 93207, 1)],
  Step.prime 93229
]
private lemma cert_chunk10 : checkChunk 91591 chunk10 93229 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 93257, Step.prime 93283, Step.prime 93307, Step.prime 93329,
  Step.prime 93337,
  Step.gap 93342 93371 46681 93362 [(31121, 93363, 1)],
  Step.prime 93371, Step.prime 93383, Step.prime 93407, Step.prime 93427,
  Step.gap 93434 93463 46727 93454 [(31151, 93453, 1)],
  Step.prime 93463, Step.prime 93491, Step.prime 93503, Step.prime 93529,
  Step.prime 93557, Step.prime 93581, Step.prime 93607, Step.prime 93629,
  Step.prime 93637,
  Step.gap 93654 93683 46831 93662 [(31219, 93657, 1)],
  Step.prime 93683, Step.prime 93703, Step.prime 93719, Step.prime 93739,
  Step.prime 93763, Step.prime 93787, Step.prime 93811, Step.prime 93827,
  Step.prime 93851, Step.prime 93871, Step.prime 93893, Step.prime 93913,
  Step.prime 93941, Step.prime 93967, Step.prime 93983, Step.prime 94009,
  Step.prime 94033, Step.prime 94057, Step.prime 94079, Step.prime 94099,
  Step.prime 94121,
  Step.gap 94122 94151 31379 94137 [(23537, 94148, 1), (23537, 94148, 2)],
  Step.prime 94151, Step.prime 94169,
  Step.gap 94172 94201 47093 94186 [(31397, 94191, 1)],
  Step.prime 94201, Step.prime 94229, Step.prime 94253, Step.prime 94273,
  Step.prime 94291, Step.prime 94309, Step.prime 94331, Step.prime 94351,
  Step.prime 94379, Step.prime 94399, Step.prime 94427, Step.prime 94447,
  Step.prime 94463, Step.prime 94483,
  Step.gap 94484 94513 47251 94502 [(18899, 94495, 2)],
  Step.prime 94513, Step.prime 94541, Step.prime 94561, Step.prime 94583,
  Step.prime 94603, Step.prime 94621, Step.prime 94649, Step.prime 94651,
  Step.gap 94658 94687 47339 94678 [(13523, 94661, 3)],
  Step.prime 94687, Step.prime 94709, Step.prime 94727, Step.prime 94747,
  Step.prime 94771, Step.prime 94793, Step.prime 94819, Step.prime 94847,
  Step.prime 94873, Step.prime 94889, Step.prime 94907
]
private lemma cert_chunk11 : checkChunk 93229 chunk11 94907 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 94933, Step.prime 94961,
  Step.gap 94964 94993 47491 94982 [(31663, 94989, 1)],
  Step.prime 94993, Step.prime 95021, Step.prime 95027,
  Step.gap 95034 95063 47527 95054 [(19009, 95045, 2)],
  Step.prime 95063, Step.prime 95089, Step.prime 95111, Step.prime 95131,
  Step.prime 95153, Step.prime 95177, Step.prime 95203, Step.prime 95231,
  Step.prime 95257, Step.prime 95279, Step.prime 95287, Step.prime 95311,
  Step.prime 95339,
  Step.gap 95340 95369 47681 95362 [(19073, 95365, 2)],
  Step.prime 95369, Step.prime 95393, Step.prime 95419, Step.prime 95443,
  Step.prime 95471, Step.prime 95483, Step.prime 95507, Step.prime 95531,
  Step.prime 95549, Step.prime 95569, Step.prime 95597, Step.prime 95621,
  Step.prime 95633, Step.prime 95651,
  Step.gap 95672 95701 47837 95674 [(31891, 95673, 1)],
  Step.prime 95701, Step.prime 95723, Step.prime 95747, Step.prime 95773,
  Step.prime 95801, Step.prime 95819,
  Step.gap 95828 95857 47917 95834 [(13691, 95837, 3)],
  Step.prime 95857, Step.prime 95881, Step.prime 95891, Step.prime 95917,
  Step.prime 95929, Step.prime 95957, Step.prime 95971, Step.prime 95989,
  Step.prime 96017, Step.prime 96043, Step.prime 96059, Step.prime 96079,
  Step.prime 96097,
  Step.gap 96108 96137 24029 96116 [(7393, 96109, 3), (7393, 96109, 6), (7393, 96109, 9)],
  Step.prime 96137, Step.prime 96157, Step.prime 96181, Step.prime 96199,
  Step.prime 96223, Step.prime 96233, Step.prime 96259, Step.prime 96281,
  Step.prime 96293,
  Step.gap 96294 96323 48157 96314 [(32099, 96297, 1)],
  Step.prime 96323, Step.prime 96337, Step.prime 96353, Step.prime 96377,
  Step.prime 96401, Step.prime 96419, Step.prime 96443, Step.prime 96469,
  Step.prime 96497, Step.prime 96517, Step.prime 96527, Step.prime 96553,
  Step.prime 96581, Step.prime 96601
]
private lemma cert_chunk12 : checkChunk 94907 chunk12 96601 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 96614 96643 48313 96626 [(7433, 96629, 6)],
  Step.prime 96643, Step.prime 96671, Step.prime 96697, Step.prime 96703,
  Step.prime 96731, Step.prime 96757, Step.prime 96779, Step.prime 96799,
  Step.prime 96827, Step.prime 96851, Step.prime 96857,
  Step.gap 96864 96893 48437 96874 [(19373, 96865, 2)],
  Step.prime 96893, Step.prime 96911, Step.prime 96931, Step.prime 96959,
  Step.prime 96979, Step.prime 97007, Step.prime 97021, Step.prime 97039,
  Step.gap 97044 97073 48533 97066 [(32353, 97059, 1)],
  Step.prime 97073, Step.prime 97081, Step.prime 97103, Step.prime 97127,
  Step.prime 97151, Step.prime 97177, Step.prime 97187, Step.prime 97213,
  Step.prime 97241, Step.prime 97259, Step.prime 97283, Step.prime 97303,
  Step.prime 97327,
  Step.gap 97338 97367 48677 97354 [(19471, 97355, 2)],
  Step.prime 97367, Step.prime 97387, Step.prime 97397, Step.prime 97423,
  Step.prime 97441, Step.prime 97463,
  Step.gap 97470 97499 32497 97491 [(24373, 97492, 1), (24373, 97492, 2)],
  Step.prime 97499, Step.prime 97523, Step.prime 97549, Step.prime 97577,
  Step.prime 97583, Step.prime 97609, Step.prime 97613,
  Step.gap 97620 97649 48821 97642 [(10847, 97623, 4)],
  Step.prime 97649, Step.prime 97673, Step.prime 97687, Step.prime 97711,
  Step.prime 97729,
  Step.gap 97742 97771 48871 97742 [(10861, 97749, 4)],
  Step.prime 97771, Step.prime 97789, Step.prime 97813, Step.prime 97841,
  Step.prime 97861, Step.prime 97883,
  Step.gap 97890 97919 48953 97906 [(32633, 97899, 1)],
  Step.prime 97919, Step.prime 97943, Step.prime 97967, Step.prime 97987,
  Step.prime 98011, Step.prime 98017, Step.prime 98041, Step.prime 98057,
  Step.prime 98081, Step.prime 98101, Step.prime 98129, Step.prime 98143,
  Step.gap 98150 98179 49081 98162 [(32719, 98157, 1)],
  Step.prime 98179, Step.prime 98207, Step.prime 98227, Step.prime 98251
]
private lemma cert_chunk13 : checkChunk 96601 chunk13 98251 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 98269, Step.prime 98297, Step.prime 98323, Step.prime 98347,
  Step.prime 98369, Step.prime 98389, Step.prime 98411, Step.prime 98429,
  Step.prime 98453, Step.prime 98479, Step.prime 98507, Step.prime 98533,
  Step.prime 98561, Step.prime 98573, Step.prime 98597, Step.prime 98621,
  Step.prime 98641, Step.prime 98669, Step.prime 98689, Step.prime 98717,
  Step.prime 98737,
  Step.gap 98744 98773 32917 98751 [(24691, 98764, 1), (24691, 98764, 2)],
  Step.prime 98773, Step.prime 98801, Step.prime 98809, Step.prime 98837,
  Step.prime 98849, Step.prime 98873, Step.prime 98899, Step.prime 98927,
  Step.prime 98953, Step.prime 98981, Step.prime 98999, Step.prime 99023,
  Step.prime 99041, Step.prime 99053, Step.prime 99079, Step.prime 99103,
  Step.prime 99131, Step.prime 99149, Step.prime 99173, Step.prime 99191,
  Step.gap 99194 99223 49603 99206 [(33073, 99219, 1)],
  Step.prime 99223, Step.prime 99251, Step.prime 99277, Step.prime 99289,
  Step.prime 99317,
  Step.gap 99318 99347 49669 99338 [(33113, 99339, 1)],
  Step.prime 99347, Step.prime 99371, Step.prime 99397, Step.prime 99409,
  Step.prime 99431, Step.prime 99439,
  Step.gap 99440 99469 49727 99454 [(33151, 99453, 1)],
  Step.prime 99469, Step.prime 99497, Step.prime 99523, Step.prime 99551,
  Step.prime 99577, Step.prime 99581, Step.prime 99607, Step.prime 99623,
  Step.prime 99643, Step.prime 99667, Step.prime 99689, Step.prime 99713,
  Step.prime 99733, Step.prime 99761, Step.prime 99787, Step.prime 99809,
  Step.prime 99833, Step.prime 99859, Step.prime 99881, Step.prime 99907,
  Step.prime 99929,
  Step.gap 99932 99961 33317 99951 [(24989, 99956, 1), (24989, 99956, 2)],
  Step.prime 99961, Step.prime 99989, Step.prime 100003
]
private lemma cert_chunk14 : checkChunk 98251 chunk14 100000 = true := by
  decide +kernel

private theorem erdos_677_m_75000_to_99999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 75000 ≤ m) (hm_hi : m < 100000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 76679
  · exact checkChunk_sound chunk0 75000 76679 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 78367
    · exact checkChunk_sound chunk1 76679 78367 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 79987
      · exact checkChunk_sound chunk2 78367 79987 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 81637
        · exact checkChunk_sound chunk3 79987 81637 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 83339
          · exact checkChunk_sound chunk4 81637 83339 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 84991
            · exact checkChunk_sound chunk5 83339 84991 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 86677
              · exact checkChunk_sound chunk6 84991 86677 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 88327
                · exact checkChunk_sound chunk7 86677 88327 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 89989
                  · exact checkChunk_sound chunk8 88327 89989 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 91591
                    · exact checkChunk_sound chunk9 89989 91591 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 93229
                      · exact checkChunk_sound chunk10 91591 93229 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 94907
                        · exact checkChunk_sound chunk11 93229 94907 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 96601
                          · exact checkChunk_sound chunk12 94907 96601 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 98251
                            · exact checkChunk_sound chunk13 96601 98251 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 98251 100000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_Proof.erdos_677_m_75000_to_99999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
