import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [875000, 900000)` for all `29 <= k` using a 1251-step
prime-ladder and multi-witness gap certificate (1065 prime steps, 186 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 480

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
    · have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
      omega
    · rw [if_neg hlt] at h
      by_cases hdiv : n % d = 0
      · rw [if_pos hdiv] at h; cases h
      · rw [if_neg hdiv] at h
        by_cases hjeq : j = d
        · subst hjeq
          exact hdiv
        · have hdj2 : d + 2 ≤ j := by omega
          have hbound' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [heq]
            exact hbound
          exact noDivFrom_sound n fuel (d + 2) h (by omega) hbound' j hdj2 hjn hj_odd

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 901000) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast] at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h; cases h
  · rw [if_neg hlt2] at h
    by_cases heq2 : n = 2
    · subst heq2; exact Nat.prime_two
    · rw [if_neg heq2] at h
      by_cases heven : n % 2 = 0
      · rw [if_pos heven] at h; cases h
      · rw [if_neg heven] at h
        have hn3 : 3 ≤ n := by omega
        have hbound : n < (3 + 2 * 480) * (3 + 2 * 480) := by omega
        have hnodiv := noDivFrom_sound n 480 3 h (by omega) hbound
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
    decide (p2 < 901000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 901000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 901000) &&
    isPrimeFast pNext &&
    decide (p1 < 901000) && isPrimeFast p1 &&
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
  Step.prime 875027, Step.prime 875033,
  Step.gap 875060 875089 43753 875060 [(8839, 875061, 4), (8839, 875061, 9), (8839, 875061, 14), (8839, 875061, 19), (8839, 875061, 24), (8839, 875061, 29), (8839, 875061, 34), (8839, 875061, 39), (8839, 875061, 44), (8839, 875061, 49), (8839, 875061, 54), (8839, 875061, 59), (8839, 875061, 64), (8839, 875061, 69), (8839, 875061, 74), (8839, 875061, 79), (8839, 875061, 84), (8839, 875061, 89), (8839, 875061, 94)],
  Step.prime 875089, Step.prime 875117, Step.prime 875141,
  Step.gap 875154 875183 291721 875163 [(87517, 875170, 3), (87517, 875170, 6)],
  Step.prime 875183, Step.prime 875209, Step.prime 875233, Step.prime 875261,
  Step.prime 875269, Step.prime 875297, Step.prime 875323, Step.prime 875341,
  Step.prime 875363, Step.prime 875389, Step.prime 875417, Step.prime 875443,
  Step.prime 875447,
  Step.gap 875448 875477 437729 875458 [(291817, 875451, 1)],
  Step.prime 875477, Step.prime 875503, Step.prime 875521, Step.prime 875543,
  Step.gap 875550 875579 291857 875571 [(87557, 875570, 3), (87557, 875570, 6)],
  Step.prime 875579, Step.prime 875593, Step.prime 875621, Step.prime 875647,
  Step.prime 875663, Step.prime 875689, Step.prime 875717, Step.prime 875741,
  Step.prime 875761, Step.prime 875783, Step.prime 875803, Step.prime 875821,
  Step.prime 875837, Step.prime 875851,
  Step.gap 875864 875893 218969 875876 [(87587, 875870, 2), (58391, 875865, 7), (87587, 875870, 7)],
  Step.prime 875893,
  Step.gap 875894 875923 437959 875918 [(291971, 875913, 1)],
  Step.prime 875923, Step.prime 875947, Step.prime 875969, Step.prime 875983,
  Step.prime 876011, Step.prime 876023, Step.prime 876041, Step.prime 876067,
  Step.prime 876079, Step.prime 876107, Step.prime 876131, Step.prime 876149,
  Step.gap 876152 876181 292057 876171 [(219041, 876164, 1), (219041, 876164, 2)],
  Step.prime 876181, Step.prime 876203, Step.prime 876229, Step.prime 876257,
  Step.prime 876263, Step.prime 876287, Step.prime 876311, Step.prime 876331,
  Step.prime 876349, Step.prime 876373,
  Step.gap 876399 876431 292133 876399 [(1663, 876401, 175), (1663, 876401, 351)],
  Step.gap 876402 876431 438211 876422 [(292141, 876423, 1)],
  Step.prime 876431, Step.prime 876443,
  Step.gap 876450 876479 438233 876466 [(292157, 876471, 1)],
  Step.prime 876479, Step.prime 876497, Step.prime 876523, Step.prime 876529,
  Step.gap 876540 876569 438271 876542 [(292183, 876549, 1)],
  Step.prime 876569, Step.prime 876593, Step.prime 876619, Step.prime 876647,
  Step.prime 876661, Step.prime 876677,
  Step.gap 876690 876719 292231 876693 [(125243, 876701, 2), (125243, 876701, 4)],
  Step.prime 876719
]

private lemma cert_chunk0 : checkChunk 875000 chunk0 876719 = true := by
  decide +kernel
private def chunk1 : List Step := [
  Step.prime 876731, Step.prime 876751, Step.prime 876769, Step.prime 876797,
  Step.prime 876823, Step.prime 876851, Step.prime 876871, Step.prime 876893,
  Step.prime 876913, Step.prime 876929, Step.prime 876947, Step.prime 876971,
  Step.gap 876974 877003 438499 876998 [(41761, 876981, 10)],
  Step.prime 877003, Step.prime 877027, Step.prime 877043, Step.prime 877057,
  Step.prime 877073, Step.prime 877091, Step.prime 877117, Step.prime 877133,
  Step.gap 877140 877169 292381 877143 [(62653, 877142, 4), (62653, 877142, 9)],
  Step.prime 877169, Step.prime 877187, Step.prime 877213, Step.prime 877237,
  Step.gap 877238 877267 438631 877262 [(175453, 877265, 2)],
  Step.prime 877267, Step.prime 877291, Step.prime 877313, Step.prime 877333,
  Step.prime 877361, Step.prime 877379, Step.prime 877403, Step.prime 877423,
  Step.gap 877434 877463 438721 877442 [(292483, 877449, 1)],
  Step.prime 877463, Step.prime 877469,
  Step.gap 877495 877531 175499 877495 [(1619, 877498, 108), (1619, 877498, 216), (1619, 877498, 325), (1619, 877498, 433)],
  Step.gap 877502 877531 438761 877522 [(97501, 877509, 4)],
  Step.prime 877531, Step.prime 877543, Step.prime 877567, Step.prime 877577,
  Step.prime 877601, Step.prime 877621,
  Step.gap 877622 877651 292549 877647 [(219409, 877636, 1), (219409, 877636, 2)],
  Step.prime 877651, Step.prime 877661,
  Step.gap 877670 877699 292561 877683 [(125383, 877681, 2), (125383, 877681, 4)],
  Step.prime 877699,
  Step.gap 877710 877739 292573 877719 [(175543, 877715, 1), (175543, 877715, 3)],
  Step.prime 877739,
  Step.gap 877742 877771 438877 877754 [(15959, 877745, 27)],
  Step.prime 877771, Step.prime 877783,
  Step.gap 877788 877817 438899 877798 [(292601, 877803, 1)],
  Step.prime 877817, Step.prime 877843, Step.prime 877871, Step.prime 877883,
  Step.prime 877909, Step.prime 877937, Step.prime 877949,
  Step.gap 877968 877997 438989 877978 [(97553, 877977, 4)],
  Step.prime 877997, Step.prime 878023, Step.prime 878041,
  Step.gap 878048 878077 219517 878068 [(97561, 878049, 2), (97561, 878049, 4), (97561, 878049, 6)],
  Step.prime 878077, Step.prime 878099, Step.prime 878113, Step.prime 878131,
  Step.prime 878159, Step.prime 878183, Step.prime 878201, Step.prime 878221,
  Step.prime 878239,
  Step.gap 878250 878279 439133 878266 [(292753, 878259, 1)],
  Step.prime 878279, Step.prime 878299, Step.prime 878309,
  Step.gap 878330 878359 292777 878331 [(87833, 878330, 3), (87833, 878330, 6)],
  Step.prime 878359
]

private lemma cert_chunk1 : checkChunk 876719 chunk1 878359 = true := by
  decide +kernel
private def chunk2 : List Step := [
  Step.prime 878387, Step.prime 878413, Step.prime 878419, Step.prime 878443,
  Step.prime 878467, Step.prime 878489, Step.prime 878513, Step.prime 878539,
  Step.prime 878567, Step.prime 878593, Step.prime 878621, Step.prime 878641,
  Step.prime 878663, Step.prime 878681, Step.prime 878699, Step.prime 878719,
  Step.prime 878743, Step.prime 878749, Step.prime 878777, Step.prime 878797,
  Step.prime 878821, Step.prime 878837, Step.prime 878863, Step.prime 878873,
  Step.prime 878893,
  Step.gap 878900 878929 439459 878918 [(292973, 878919, 1)],
  Step.prime 878929, Step.prime 878957,
  Step.gap 878958 878987 439493 878986 [(292993, 878979, 1)],
  Step.prime 878987, Step.prime 879007, Step.prime 879031,
  Step.gap 879032 879061 439519 879038 [(175811, 879055, 2)],
  Step.prime 879061, Step.prime 879089, Step.prime 879113, Step.prime 879133,
  Step.prime 879143, Step.prime 879169, Step.prime 879181, Step.prime 879199,
  Step.prime 879227, Step.prime 879247, Step.prime 879271, Step.prime 879299,
  Step.gap 879302 879331 439661 879322 [(293107, 879321, 1)],
  Step.prime 879331, Step.prime 879353, Step.prime 879371, Step.prime 879391,
  Step.prime 879413,
  Step.gap 879420 879449 293147 879441 [(87943, 879430, 3), (87943, 879430, 6)],
  Step.prime 879449, Step.prime 879457,
  Step.gap 879464 879493 219871 879484 [(175897, 879485, 1), (175897, 879485, 2), (175897, 879485, 3)],
  Step.prime 879493,
  Step.gap 879494 879523 439759 879518 [(293173, 879519, 1)],
  Step.prime 879523, Step.prime 879539, Step.prime 879553, Step.prime 879581,
  Step.prime 879607, Step.prime 879629, Step.prime 879653, Step.prime 879679,
  Step.prime 879707, Step.prime 879721, Step.prime 879743,
  Step.gap 879768 879797 293257 879771 [(219943, 879772, 1), (219943, 879772, 2)],
  Step.prime 879797, Step.prime 879821, Step.prime 879839, Step.prime 879863,
  Step.prime 879881,
  Step.gap 879888 879917 439949 879898 [(175979, 879895, 2)],
  Step.prime 879917, Step.prime 879941, Step.prime 879961, Step.prime 879979,
  Step.prime 880007, Step.prime 880031, Step.prime 880057, Step.prime 880069,
  Step.prime 880097
]

private lemma cert_chunk2 : checkChunk 878359 chunk2 880097 = true := by
  decide +kernel
private def chunk3 : List Step := [
  Step.prime 880109, Step.prime 880133, Step.prime 880153,
  Step.gap 880170 880199 440087 880174 [(16607, 880171, 26)],
  Step.prime 880199, Step.prime 880223, Step.prime 880249, Step.prime 880259,
  Step.prime 880283, Step.prime 880303, Step.prime 880331, Step.prime 880349,
  Step.prime 880367,
  Step.gap 880380 880409 58693 880395 [(36683, 880392, 1), (36683, 880392, 3), (36683, 880392, 4), (36683, 880392, 6), (19139, 880394, 15), (36683, 880392, 9), (36683, 880392, 11), (36683, 880392, 12), (36683, 880392, 14), (19139, 880394, 30), (36683, 880392, 17), (36683, 880392, 19), (36683, 880392, 20), (36683, 880392, 22)],
  Step.prime 880409, Step.prime 880427,
  Step.gap 880454 880483 440227 880454 [(743, 880455, 592)],
  Step.prime 880483, Step.prime 880487, Step.prime 880513, Step.prime 880541,
  Step.prime 880559, Step.prime 880573, Step.prime 880589, Step.prime 880603,
  Step.gap 880629 880661 293543 880629 [(46349, 880631, 6), (46349, 880631, 12)],
  Step.gap 880632 880661 440329 880658 [(176129, 880645, 2)],
  Step.prime 880661, Step.prime 880687, Step.prime 880709, Step.prime 880729,
  Step.prime 880751,
  Step.gap 880764 880793 440389 880778 [(176153, 880765, 2)],
  Step.prime 880793, Step.prime 880819, Step.prime 880823,
  Step.gap 880824 880853 293617 880851 [(80077, 880847, 3), (80077, 880847, 7)],
  Step.prime 880853, Step.prime 880871, Step.prime 880883, Step.prime 880909,
  Step.gap 880910 880939 293639 880917 [(88093, 880930, 3), (88093, 880930, 6)],
  Step.prime 880939, Step.prime 880961, Step.prime 880981, Step.prime 881009,
  Step.prime 881029, Step.prime 881057, Step.prime 881077, Step.prime 881099,
  Step.prime 881119, Step.prime 881147, Step.prime 881173, Step.prime 881197,
  Step.prime 881219, Step.prime 881233, Step.prime 881249, Step.prime 881273,
  Step.gap 881282 881311 440651 881302 [(293767, 881301, 1)],
  Step.prime 881311, Step.prime 881333, Step.prime 881357, Step.prime 881369,
  Step.prime 881393, Step.prime 881417, Step.prime 881437, Step.prime 881449,
  Step.prime 881477, Step.prime 881479,
  Step.gap 881480 881509 440753 881506 [(293831, 881493, 1)],
  Step.prime 881509, Step.prime 881537, Step.prime 881539,
  Step.gap 881562 881591 220391 881564 [(62969, 881566, 3), (58771, 881565, 7), (62969, 881566, 10)],
  Step.prime 881591, Step.prime 881611,
  Step.gap 881612 881641 440809 881618 [(176327, 881635, 2)],
  Step.prime 881641, Step.prime 881669, Step.prime 881681, Step.prime 881707,
  Step.prime 881729, Step.prime 881743,
  Step.gap 881750 881779 176353 881765 [(110221, 881768, 1), (110221, 881768, 3), (110221, 881768, 4), (110221, 881768, 6)]
]

private lemma cert_chunk3 : checkChunk 880097 chunk3 881750 = true := by
  decide +kernel
private def chunk4 : List Step := [
  Step.prime 881779,
  Step.gap 881784 881813 440903 881806 [(176357, 881785, 2)],
  Step.prime 881813, Step.prime 881833, Step.prime 881849,
  Step.gap 881868 881897 440939 881878 [(293957, 881871, 1)],
  Step.prime 881897, Step.prime 881917, Step.prime 881939, Step.prime 881963,
  Step.prime 881987,
  Step.gap 881988 882017 294001 882003 [(176401, 882005, 1), (176401, 882005, 3)],
  Step.prime 882017, Step.prime 882031, Step.prime 882047, Step.prime 882071,
  Step.prime 882083, Step.prime 882103,
  Step.gap 882110 882139 294043 882129 [(220529, 882116, 1), (220529, 882116, 2)],
  Step.prime 882139, Step.prime 882157, Step.prime 882179, Step.prime 882199,
  Step.gap 882210 882239 441113 882226 [(126031, 882217, 3)],
  Step.prime 882239, Step.prime 882263, Step.prime 882289, Step.prime 882313,
  Step.gap 882330 882359 441169 882338 [(176467, 882335, 2)],
  Step.prime 882359, Step.prime 882377, Step.prime 882391,
  Step.gap 882404 882433 88241 882410 [(63029, 882406, 1), (63029, 882406, 2), (63029, 882406, 4), (63029, 882406, 5), (51907, 882419, 8), (63029, 882406, 8), (63029, 882406, 9), (63029, 882406, 11), (63029, 882406, 12)],
  Step.prime 882433, Step.prime 882461, Step.prime 882481, Step.prime 882491,
  Step.prime 882517, Step.prime 882529, Step.prime 882551, Step.prime 882577,
  Step.prime 882599, Step.prime 882617, Step.prime 882631, Step.prime 882659,
  Step.gap 882668 882697 294227 882681 [(220667, 882668, 1), (220667, 882668, 2)],
  Step.prime 882697, Step.prime 882719, Step.prime 882733, Step.prime 882751,
  Step.prime 882779,
  Step.gap 882794 882823 441403 882806 [(294269, 882807, 1)],
  Step.prime 882823, Step.prime 882851, Step.prime 882877, Step.prime 882883,
  Step.prime 882907, Step.prime 882923, Step.prime 882943, Step.prime 882967,
  Step.prime 882979,
  Step.gap 882984 883013 441499 882998 [(176599, 882995, 2)],
  Step.prime 883013,
  Step.gap 883020 883049 441517 883034 [(294347, 883041, 1)],
  Step.prime 883049, Step.prime 883073, Step.prime 883093, Step.prime 883121,
  Step.gap 883134 883163 441569 883138 [(294383, 883149, 1)],
  Step.prime 883163, Step.prime 883187, Step.prime 883213, Step.prime 883241,
  Step.prime 883249, Step.prime 883273, Step.prime 883279, Step.prime 883307,
  Step.prime 883331, Step.prime 883357,
  Step.gap 883362 883391 294461 883383 [(220841, 883364, 1), (220841, 883364, 2)],
  Step.prime 883391, Step.prime 883411, Step.prime 883433, Step.prime 883451
]

private lemma cert_chunk4 : checkChunk 881750 chunk4 883451 = true := by
  decide +kernel
private def chunk5 : List Step := [
  Step.prime 883471, Step.prime 883489, Step.prime 883517, Step.prime 883537,
  Step.prime 883549, Step.prime 883577, Step.prime 883579,
  Step.gap 883584 883613 441799 883598 [(294529, 883587, 1)],
  Step.prime 883613, Step.prime 883639, Step.prime 883667, Step.prime 883691,
  Step.prime 883703, Step.prime 883721, Step.prime 883739, Step.prime 883763,
  Step.prime 883783, Step.prime 883807,
  Step.gap 883834 883871 63131 883834 [(24551, 883836, 2), (24551, 883836, 5), (24551, 883836, 7), (24551, 883836, 10), (24551, 883836, 12), (24551, 883836, 15), (3761, 883835, 117), (24551, 883836, 20), (24551, 883836, 23), (24551, 883836, 25), (24551, 883836, 28), (24551, 883836, 30), (24551, 883836, 33)],
  Step.gap 883842 883871 441923 883846 [(98207, 883863, 4)],
  Step.prime 883871, Step.prime 883889,
  Step.gap 883892 883921 441953 883906 [(176779, 883895, 2)],
  Step.prime 883921, Step.prime 883933,
  Step.gap 883934 883963 441971 883942 [(294649, 883947, 1)],
  Step.prime 883963, Step.prime 883991, Step.prime 884011, Step.prime 884029,
  Step.prime 884057, Step.prime 884077, Step.prime 884087, Step.prime 884111,
  Step.prime 884131, Step.prime 884159, Step.prime 884183, Step.prime 884201,
  Step.prime 884227, Step.prime 884251, Step.prime 884269, Step.prime 884293,
  Step.prime 884321, Step.prime 884341, Step.prime 884369, Step.prime 884371,
  Step.gap 884388 884417 294799 884397 [(9613, 884396, 30), (9613, 884396, 61)],
  Step.prime 884417, Step.prime 884441, Step.prime 884453,
  Step.gap 884454 884483 442237 884474 [(294821, 884463, 1)],
  Step.prime 884483, Step.prime 884501,
  Step.gap 884508 884537 176903 884515 [(147419, 884514, 1), (147419, 884514, 2), (147419, 884514, 3), (147419, 884514, 4)],
  Step.prime 884537,
  Step.gap 884544 884573 442283 884566 [(38459, 884557, 11)],
  Step.prime 884573, Step.prime 884593, Step.prime 884617,
  Step.gap 884622 884651 442319 884638 [(176927, 884635, 2)],
  Step.prime 884651, Step.prime 884669, Step.prime 884693, Step.prime 884717,
  Step.prime 884743,
  Step.gap 884760 884789 294923 884769 [(68059, 884767, 4), (68059, 884767, 8)],
  Step.prime 884789, Step.prime 884813, Step.prime 884831, Step.prime 884857,
  Step.prime 884881, Step.prime 884899, Step.prime 884921,
  Step.gap 884922 884951 442469 884938 [(294979, 884937, 1)],
  Step.prime 884951, Step.prime 884977, Step.prime 884999, Step.prime 885023,
  Step.prime 885041, Step.prime 885061, Step.prime 885083, Step.prime 885107,
  Step.prime 885133, Step.prime 885161
]

private lemma cert_chunk5 : checkChunk 883451 chunk5 885161 = true := by
  decide +kernel
private def chunk6 : List Step := [
  Step.prime 885187,
  Step.gap 885188 885217 442601 885202 [(177043, 885215, 2)],
  Step.prime 885217, Step.prime 885239, Step.prime 885263, Step.prime 885289,
  Step.prime 885307, Step.prime 885331, Step.prime 885359, Step.prime 885383,
  Step.prime 885403, Step.prime 885427, Step.prime 885449, Step.prime 885473,
  Step.prime 885497, Step.prime 885517, Step.prime 885529, Step.prime 885553,
  Step.gap 885560 885589 442789 885578 [(295187, 885561, 1)],
  Step.prime 885589, Step.prime 885611, Step.prime 885623,
  Step.gap 885650 885679 221413 885652 [(22709, 885651, 9), (22709, 885651, 19), (22709, 885651, 29)],
  Step.prime 885679,
  Step.gap 885684 885713 442843 885686 [(98411, 885699, 4)],
  Step.prime 885713, Step.prime 885737,
  Step.gap 885740 885769 442879 885758 [(295247, 885741, 1)],
  Step.prime 885769, Step.prime 885793, Step.prime 885821, Step.prime 885839,
  Step.gap 885840 885869 295283 885849 [(221461, 885844, 1), (221461, 885844, 2)],
  Step.prime 885869, Step.prime 885893, Step.prime 885919, Step.prime 885947,
  Step.prime 885971, Step.prime 885991, Step.prime 886019, Step.prime 886043,
  Step.prime 886069, Step.prime 886097, Step.prime 886117, Step.prime 886129,
  Step.gap 886134 886163 443077 886154 [(59077, 886155, 7)],
  Step.prime 886163, Step.prime 886189, Step.prime 886199,
  Step.gap 886212 886241 147703 886218 [(110777, 886216, 1), (110777, 886216, 2), (68171, 886223, 6), (110777, 886216, 5), (110777, 886216, 6)],
  Step.prime 886241, Step.prime 886247, Step.prime 886271, Step.prime 886283,
  Step.prime 886307, Step.prime 886313, Step.prime 886339, Step.prime 886367,
  Step.prime 886387,
  Step.gap 886392 886421 443203 886406 [(177283, 886415, 2)],
  Step.prime 886421, Step.prime 886433, Step.prime 886453, Step.prime 886471,
  Step.prime 886493, Step.prime 886519, Step.prime 886547, Step.prime 886549,
  Step.gap 886554 886583 443281 886562 [(126653, 886571, 3)],
  Step.prime 886583, Step.prime 886609, Step.prime 886619, Step.prime 886643,
  Step.prime 886667,
  Step.gap 886694 886741 443347 886694 [(59113, 886695, 7)],
  Step.gap 886712 886741 295571 886713 [(80611, 886721, 3), (80611, 886721, 7)],
  Step.prime 886741, Step.prime 886759, Step.prime 886777, Step.prime 886799,
  Step.prime 886819,
  Step.gap 886830 886859 443423 886846 [(126691, 886837, 3)],
  Step.prime 886859, Step.prime 886867
]

private lemma cert_chunk6 : checkChunk 885161 chunk6 886867 = true := by
  decide +kernel
private def chunk7 : List Step := [
  Step.prime 886891, Step.prime 886913,
  Step.gap 886938 886967 63353 886942 [(46681, 886939, 1), (46681, 886939, 2), (46681, 886939, 4), (46681, 886939, 5), (46681, 886939, 6), (46681, 886939, 8), (46681, 886939, 9), (46681, 886939, 10), (46681, 886939, 12), (46681, 886939, 13), (46681, 886939, 14), (46681, 886939, 16), (46681, 886939, 17)],
  Step.prime 886967, Step.prime 886993, Step.prime 887017,
  Step.gap 887028 887057 177409 887045 [(126719, 887033, 1), (126719, 887033, 2), (126719, 887033, 4), (126719, 887033, 5)],
  Step.prime 887057, Step.prime 887069, Step.prime 887093, Step.prime 887113,
  Step.prime 887141, Step.prime 887153, Step.prime 887177, Step.prime 887203,
  Step.gap 887204 887233 443609 887218 [(80657, 887227, 5)],
  Step.prime 887233, Step.prime 887261, Step.prime 887269, Step.prime 887291,
  Step.prime 887311, Step.prime 887333,
  Step.gap 887348 887377 295787 887361 [(80669, 887359, 3), (80669, 887359, 7)],
  Step.prime 887377, Step.prime 887401, Step.prime 887423, Step.prime 887449,
  Step.prime 887459, Step.prime 887483, Step.prime 887503,
  Step.gap 887504 887533 443761 887522 [(295843, 887529, 1)],
  Step.prime 887533, Step.prime 887543, Step.prime 887569, Step.prime 887581,
  Step.prime 887599, Step.prime 887617, Step.prime 887641, Step.prime 887669,
  Step.prime 887693, Step.prime 887717, Step.prime 887743, Step.prime 887759,
  Step.gap 887786 887819 443893 887786 [(251, 887787, 1768)],
  Step.gap 887790 887819 443899 887798 [(295937, 887811, 1)],
  Step.prime 887819, Step.prime 887839, Step.prime 887867,
  Step.gap 887874 887903 443941 887882 [(295961, 887883, 1)],
  Step.prime 887903, Step.prime 887923, Step.prime 887947,
  Step.gap 887958 887987 443987 887974 [(98663, 887967, 4)],
  Step.prime 887987, Step.prime 888011,
  Step.gap 888018 888047 296011 888033 [(222007, 888028, 1), (222007, 888028, 2)],
  Step.prime 888047, Step.prime 888061, Step.prime 888077, Step.prime 888103,
  Step.prime 888109, Step.prime 888133, Step.prime 888161, Step.prime 888179,
  Step.prime 888203, Step.prime 888211,
  Step.gap 888218 888247 444113 888226 [(177647, 888235, 2)],
  Step.prime 888247, Step.prime 888271, Step.prime 888287, Step.prime 888313,
  Step.prime 888323,
  Step.gap 888330 888359 444173 888346 [(296117, 888351, 1)],
  Step.prime 888359, Step.prime 888373, Step.prime 888397, Step.prime 888413,
  Step.prime 888431, Step.prime 888457, Step.prime 888479, Step.prime 888499,
  Step.gap 888504 888533 444253 888506 [(20663, 888509, 21)],
  Step.prime 888533, Step.prime 888557
]

private lemma cert_chunk7 : checkChunk 886867 chunk7 888557 = true := by
  decide +kernel
private def chunk8 : List Step := [
  Step.gap 888585 888623 444293 888586 [(59239, 888585, 7)],
  Step.gap 888594 888623 444307 888614 [(296201, 888603, 1)],
  Step.prime 888623, Step.prime 888637, Step.prime 888661, Step.prime 888689,
  Step.prime 888691,
  Step.gap 888692 888721 444349 888698 [(296237, 888711, 1)],
  Step.prime 888721, Step.prime 888737, Step.prime 888761, Step.prime 888781,
  Step.prime 888809, Step.prime 888827,
  Step.gap 888828 888857 444421 888842 [(296279, 888837, 1)],
  Step.prime 888857, Step.prime 888871, Step.prime 888887,
  Step.gap 888888 888917 444449 888898 [(296299, 888897, 1)],
  Step.prime 888917, Step.prime 888931, Step.prime 888959, Step.prime 888983,
  Step.prime 889001, Step.prime 889027, Step.prime 889051, Step.prime 889069,
  Step.prime 889087,
  Step.gap 889094 889123 444557 889114 [(296369, 889107, 1)],
  Step.prime 889123, Step.prime 889139,
  Step.gap 889142 889171 222289 889156 [(148193, 889158, 1), (80833, 889163, 5), (148193, 889158, 4)],
  Step.prime 889171, Step.prime 889177,
  Step.gap 889182 889211 177841 889205 [(148201, 889206, 1), (148201, 889206, 2), (148201, 889206, 3), (148201, 889206, 4)],
  Step.prime 889211, Step.prime 889237, Step.prime 889261, Step.prime 889289,
  Step.prime 889313, Step.prime 889337, Step.prime 889363, Step.prime 889391,
  Step.prime 889411, Step.prime 889439, Step.prime 889453, Step.prime 889481,
  Step.prime 889501, Step.prime 889519,
  Step.gap 889539 889579 42359 889539 [(15077, 889543, 2), (15077, 889543, 5), (15077, 889543, 8), (15077, 889543, 11), (15077, 889543, 14), (15077, 889543, 16), (15077, 889543, 19), (15077, 889543, 22), (15077, 889543, 25), (15077, 889543, 28), (15077, 889543, 30), (15077, 889543, 33), (15077, 889543, 36), (15077, 889543, 39), (15077, 889543, 42), (15077, 889543, 44), (15077, 889543, 47), (15077, 889543, 50), (15077, 889543, 53), (15077, 889543, 56)],
  Step.gap 889550 889579 296519 889557 [(222389, 889556, 1), (222389, 889556, 2)],
  Step.prime 889579, Step.prime 889597,
  Step.gap 889602 889631 444811 889622 [(28697, 889607, 15)],
  Step.prime 889631, Step.prime 889657, Step.prime 889673, Step.prime 889699,
  Step.prime 889727, Step.prime 889747, Step.prime 889769, Step.prime 889783,
  Step.gap 889800 889829 444901 889802 [(98867, 889803, 4)],
  Step.prime 889829,
  Step.gap 889842 889871 444929 889858 [(98873, 889857, 4)],
  Step.prime 889871, Step.prime 889891, Step.prime 889909, Step.prime 889937,
  Step.prime 889963,
  Step.gap 889968 889997 296663 889989 [(222493, 889972, 1), (222493, 889972, 2)],
  Step.prime 889997, Step.prime 890011, Step.prime 890027, Step.prime 890053,
  Step.prime 890063, Step.prime 890083, Step.prime 890111, Step.prime 890129,
  Step.prime 890147, Step.prime 890161, Step.prime 890177,
  Step.gap 890192 890221 445103 890206 [(296731, 890193, 1)],
  Step.prime 890221
]

private lemma cert_chunk8 : checkChunk 888557 chunk8 890221 = true := by
  decide +kernel
private def chunk9 : List Step := [
  Step.prime 890237,
  Step.gap 890258 890287 296753 890259 [(80933, 890263, 3), (80933, 890263, 7)],
  Step.prime 890287, Step.prime 890303, Step.prime 890317, Step.prime 890333,
  Step.gap 890342 890371 222587 890348 [(178069, 890345, 1), (178069, 890345, 2), (178069, 890345, 3)],
  Step.prime 890371, Step.prime 890377,
  Step.gap 890390 890419 445199 890398 [(296801, 890403, 1)],
  Step.prime 890419, Step.prime 890441, Step.prime 890467,
  Step.gap 890472 890501 296831 890493 [(222619, 890476, 1), (222619, 890476, 2)],
  Step.prime 890501,
  Step.gap 890502 890531 445261 890522 [(296843, 890529, 1)],
  Step.prime 890531, Step.prime 890551, Step.prime 890563,
  Step.gap 890568 890597 222647 890588 [(178117, 890585, 1), (178117, 890585, 2), (178117, 890585, 3)],
  Step.prime 890597, Step.prime 890609,
  Step.gap 890624 890653 222659 890636 [(178127, 890635, 1), (178127, 890635, 2), (178127, 890635, 3)],
  Step.prime 890653, Step.prime 890671, Step.prime 890683, Step.prime 890711,
  Step.prime 890737, Step.prime 890761, Step.prime 890789, Step.prime 890809,
  Step.prime 890833, Step.prime 890861, Step.prime 890887, Step.prime 890893,
  Step.gap 890898 890927 445453 890906 [(296971, 890913, 1)],
  Step.prime 890927, Step.prime 890941, Step.prime 890969, Step.prime 890993,
  Step.prime 891017,
  Step.gap 891018 891047 178207 891035 [(127291, 891037, 1), (127291, 891037, 2), (127291, 891037, 4), (127291, 891037, 5)],
  Step.prime 891047, Step.prime 891067, Step.prime 891091, Step.prime 891103,
  Step.gap 891104 891133 222779 891116 [(178223, 891115, 1), (178223, 891115, 2), (178223, 891115, 3)],
  Step.prime 891133, Step.prime 891161, Step.prime 891179,
  Step.gap 891194 891223 445597 891194 [(297067, 891201, 1)],
  Step.prime 891223, Step.prime 891251, Step.prime 891277, Step.prime 891287,
  Step.prime 891311, Step.prime 891329, Step.prime 891349, Step.prime 891377,
  Step.prime 891391, Step.prime 891409, Step.prime 891427, Step.prime 891439,
  Step.gap 891452 891481 297151 891453 [(222863, 891452, 1), (222863, 891452, 2)],
  Step.prime 891481, Step.prime 891509, Step.prime 891523, Step.prime 891551,
  Step.prime 891577, Step.prime 891601, Step.prime 891629, Step.prime 891647,
  Step.prime 891661, Step.prime 891679, Step.prime 891707,
  Step.gap 891714 891743 222931 891724 [(46933, 891727, 4), (46933, 891727, 9), (46933, 891727, 14)],
  Step.prime 891743, Step.prime 891767,
  Step.gap 891768 891797 445891 891782 [(297263, 891789, 1)],
  Step.prime 891797, Step.prime 891823, Step.prime 891851, Step.prime 891859,
  Step.prime 891887
]

private lemma cert_chunk9 : checkChunk 890221 chunk9 891887 = true := by
  decide +kernel
private def chunk10 : List Step := [
  Step.prime 891907, Step.prime 891929,
  Step.gap 891938 891967 445969 891938 [(297317, 891951, 1)],
  Step.prime 891967, Step.prime 891991, Step.prime 892019, Step.prime 892027,
  Step.prime 892049, Step.prime 892057, Step.prime 892079, Step.prime 892103,
  Step.prime 892123, Step.prime 892141, Step.prime 892169, Step.prime 892189,
  Step.gap 892190 892219 297403 892209 [(223051, 892204, 1), (223051, 892204, 2)],
  Step.prime 892219, Step.prime 892237, Step.prime 892261, Step.prime 892271,
  Step.prime 892291,
  Step.gap 892292 892321 297439 892317 [(111539, 892312, 2), (111539, 892312, 5)],
  Step.prime 892321,
  Step.gap 892322 892351 223087 892348 [(178469, 892345, 1), (178469, 892345, 2), (178469, 892345, 3)],
  Step.prime 892351, Step.prime 892357,
  Step.gap 892358 892387 446191 892382 [(297457, 892371, 1)],
  Step.prime 892387, Step.prime 892391,
  Step.gap 892392 892421 446197 892394 [(297469, 892407, 1)],
  Step.prime 892421, Step.prime 892439, Step.prime 892457, Step.prime 892481,
  Step.gap 892484 892513 297503 892509 [(178501, 892505, 1), (178501, 892505, 3)],
  Step.prime 892513, Step.prime 892531, Step.prime 892559, Step.prime 892579,
  Step.prime 892603, Step.prime 892627, Step.prime 892643, Step.prime 892667,
  Step.gap 892680 892709 178537 892685 [(148781, 892686, 1), (148781, 892686, 2), (148781, 892686, 3), (148781, 892686, 4)],
  Step.prime 892709, Step.prime 892733, Step.prime 892757, Step.prime 892783,
  Step.gap 892788 892817 446401 892802 [(297601, 892803, 1)],
  Step.prime 892817, Step.prime 892841, Step.prime 892861, Step.prime 892877,
  Step.prime 892901, Step.prime 892919, Step.prime 892933, Step.prime 892951,
  Step.prime 892973, Step.prime 892999, Step.prime 893023, Step.prime 893051,
  Step.prime 893059,
  Step.gap 893064 893093 446533 893066 [(297691, 893073, 1)],
  Step.prime 893093, Step.prime 893119, Step.prime 893147, Step.prime 893161,
  Step.prime 893183,
  Step.gap 893184 893213 446603 893206 [(178639, 893195, 2)],
  Step.prime 893213, Step.prime 893237, Step.prime 893261, Step.prime 893281,
  Step.gap 893288 893317 446647 893294 [(38839, 893297, 11)],
  Step.prime 893317, Step.prime 893341, Step.prime 893363, Step.prime 893383,
  Step.prime 893407, Step.prime 893429, Step.prime 893449,
  Step.gap 893450 893479 446731 893462 [(178693, 893465, 2)],
  Step.prime 893479, Step.prime 893489
]

private lemma cert_chunk10 : checkChunk 891887 chunk10 893489 = true := by
  decide +kernel
private def chunk11 : List Step := [
  Step.prime 893509, Step.prime 893521, Step.prime 893549, Step.prime 893567,
  Step.prime 893591, Step.prime 893609,
  Step.gap 893624 893653 446819 893638 [(81239, 893629, 5)],
  Step.prime 893653, Step.prime 893681, Step.prime 893701, Step.prime 893723,
  Step.prime 893743,
  Step.gap 893748 893777 446881 893762 [(178753, 893765, 2)],
  Step.prime 893777, Step.prime 893797, Step.prime 893821, Step.prime 893839,
  Step.prime 893863, Step.prime 893881, Step.prime 893903, Step.prime 893929,
  Step.prime 893939,
  Step.gap 893960 893989 446983 893966 [(297989, 893967, 1)],
  Step.prime 893989, Step.prime 894011, Step.prime 894037, Step.prime 894059,
  Step.prime 894073, Step.prime 894097, Step.prime 894119, Step.prime 894139,
  Step.prime 894167, Step.prime 894193, Step.prime 894221, Step.prime 894247,
  Step.prime 894259, Step.prime 894287, Step.prime 894301, Step.prime 894329,
  Step.prime 894343, Step.prime 894371, Step.prime 894391, Step.prime 894419,
  Step.prime 894431, Step.prime 894451,
  Step.gap 894474 894503 298159 894477 [(34403, 894478, 8), (34403, 894478, 17)],
  Step.prime 894503, Step.prime 894527, Step.prime 894547, Step.prime 894559,
  Step.prime 894581, Step.prime 894589, Step.prime 894613, Step.prime 894637,
  Step.prime 894643, Step.prime 894667, Step.prime 894689, Step.prime 894713,
  Step.prime 894731, Step.prime 894749, Step.prime 894763, Step.prime 894791,
  Step.prime 894811,
  Step.gap 894839 894869 81349 894839 [(7457, 894840, 10), (7457, 894840, 21), (7457, 894840, 32), (7457, 894840, 43), (7457, 894840, 54), (7457, 894840, 65), (7457, 894840, 76), (7457, 894840, 87), (7457, 894840, 98), (7457, 894840, 109)],
  Step.gap 894840 894869 447427 894854 [(298283, 894849, 1)],
  Step.prime 894869, Step.prime 894893, Step.prime 894917, Step.prime 894923,
  Step.prime 894947, Step.prime 894973, Step.prime 894997, Step.prime 895009,
  Step.gap 895010 895039 447509 895018 [(298343, 895029, 1)],
  Step.prime 895039, Step.prime 895051, Step.prime 895079, Step.prime 895087,
  Step.gap 895098 895127 298369 895107 [(179021, 895105, 1), (179021, 895105, 3)],
  Step.prime 895127, Step.prime 895151, Step.prime 895171, Step.prime 895189,
  Step.prime 895211
]

private lemma cert_chunk11 : checkChunk 893489 chunk11 895211 = true := by
  decide +kernel
private def chunk12 : List Step := [
  Step.prime 895231, Step.prime 895253, Step.prime 895277, Step.prime 895291,
  Step.prime 895319, Step.prime 895343, Step.prime 895361, Step.prime 895387,
  Step.prime 895393, Step.prime 895421, Step.prime 895423,
  Step.gap 895428 895457 298483 895449 [(179089, 895445, 1), (179089, 895445, 3)],
  Step.prime 895457, Step.prime 895471,
  Step.gap 895478 895507 447749 895498 [(179099, 895495, 2)],
  Step.prime 895507, Step.prime 895529, Step.prime 895553, Step.prime 895579,
  Step.prime 895591, Step.prime 895613, Step.prime 895633, Step.prime 895651,
  Step.prime 895673, Step.prime 895691, Step.prime 895709, Step.prime 895729,
  Step.prime 895757, Step.prime 895777, Step.prime 895801, Step.prime 895823,
  Step.prime 895841, Step.prime 895861, Step.prime 895889, Step.prime 895913,
  Step.prime 895933, Step.prime 895957,
  Step.gap 895958 895987 447991 895982 [(127997, 895979, 3)],
  Step.prime 895987, Step.prime 896009,
  Step.gap 896018 896047 448013 896026 [(298679, 896037, 1)],
  Step.prime 896047, Step.prime 896069,
  Step.gap 896072 896101 298693 896079 [(81463, 896093, 3), (81463, 896093, 7)],
  Step.prime 896101, Step.prime 896123, Step.prime 896143, Step.prime 896167,
  Step.prime 896191, Step.prime 896201,
  Step.gap 896228 896263 224057 896228 [(99581, 896229, 2), (99581, 896229, 4), (99581, 896229, 6)],
  Step.gap 896234 896263 448121 896242 [(52721, 896257, 8)],
  Step.prime 896263, Step.prime 896281, Step.prime 896299, Step.prime 896327,
  Step.prime 896353, Step.prime 896381,
  Step.gap 896388 896417 448199 896398 [(298801, 896403, 1)],
  Step.prime 896417, Step.prime 896443, Step.prime 896453, Step.prime 896479,
  Step.prime 896491, Step.prime 896509, Step.prime 896537, Step.prime 896561,
  Step.prime 896587,
  Step.gap 896588 896617 448303 896606 [(179321, 896605, 2)],
  Step.prime 896617, Step.prime 896633, Step.prime 896647, Step.prime 896669,
  Step.prime 896681,
  Step.gap 896688 896717 448351 896702 [(298897, 896691, 1)],
  Step.prime 896717, Step.prime 896723,
  Step.gap 896742 896771 448373 896746 [(18301, 896749, 24)],
  Step.prime 896771, Step.prime 896783, Step.prime 896803,
  Step.gap 896808 896837 298943 896829 [(112103, 896824, 2), (112103, 896824, 5)],
  Step.prime 896837,
  Step.gap 896838 896867 448421 896842 [(179369, 896845, 2)]
]

private lemma cert_chunk12 : checkChunk 895211 chunk12 896838 = true := by
  decide +kernel
private def chunk13 : List Step := [
  Step.prime 896867, Step.prime 896879, Step.prime 896897, Step.prime 896921,
  Step.prime 896947, Step.prime 896963, Step.prime 896983, Step.prime 897011,
  Step.prime 897019,
  Step.gap 897020 897049 448519 897038 [(299011, 897033, 1)],
  Step.prime 897049, Step.prime 897077, Step.prime 897103, Step.prime 897119,
  Step.prime 897137, Step.prime 897163, Step.prime 897191,
  Step.gap 897194 897223 448607 897214 [(179441, 897205, 2)],
  Step.prime 897223, Step.prime 897251, Step.prime 897271,
  Step.gap 897272 897301 299099 897297 [(64091, 897274, 4), (64091, 897274, 9)],
  Step.prime 897301, Step.prime 897329, Step.prime 897349, Step.prime 897373,
  Step.prime 897401,
  Step.gap 897404 897433 448703 897406 [(299137, 897411, 1)],
  Step.prime 897433, Step.prime 897461, Step.prime 897473, Step.prime 897499,
  Step.prime 897527, Step.prime 897553, Step.prime 897581, Step.prime 897607,
  Step.prime 897629, Step.prime 897649, Step.prime 897671, Step.prime 897691,
  Step.prime 897709, Step.prime 897727, Step.prime 897751, Step.prime 897779,
  Step.prime 897781,
  Step.gap 897788 897817 224449 897796 [(128257, 897799, 1), (128257, 897799, 3), (128257, 897799, 5)],
  Step.prime 897817, Step.prime 897829, Step.prime 897847,
  Step.gap 897848 897877 448927 897854 [(299287, 897861, 1)],
  Step.prime 897877, Step.prime 897899, Step.prime 897907, Step.prime 897931,
  Step.prime 897947, Step.prime 897971, Step.prime 897983,
  Step.gap 897984 898013 449003 898006 [(299333, 897999, 1)],
  Step.prime 898013, Step.prime 898033,
  Step.gap 898034 898063 224513 898052 [(128291, 898037, 1), (128291, 898037, 3), (128291, 898037, 5)],
  Step.prime 898063, Step.prime 898091, Step.prime 898109, Step.prime 898133,
  Step.prime 898153, Step.prime 898181, Step.prime 898199, Step.prime 898223,
  Step.prime 898243, Step.prime 898259, Step.prime 898283, Step.prime 898307,
  Step.prime 898327,
  Step.gap 898332 898361 449173 898346 [(299447, 898341, 1)],
  Step.prime 898361, Step.prime 898369,
  Step.gap 898380 898409 149731 898386 [(128341, 898387, 1), (128341, 898387, 2), (128341, 898387, 3), (128341, 898387, 4), (128341, 898387, 5)],
  Step.prime 898409, Step.prime 898427, Step.prime 898439, Step.prime 898459,
  Step.prime 898483, Step.prime 898493
]

private lemma cert_chunk13 : checkChunk 896838 chunk13 898493 = true := by
  decide +kernel
private def chunk14 : List Step := [
  Step.prime 898519, Step.prime 898543, Step.prime 898561,
  Step.gap 898578 898607 299527 898581 [(179717, 898585, 1), (179717, 898585, 3)],
  Step.prime 898607, Step.prime 898621,
  Step.gap 898632 898661 449321 898642 [(128377, 898639, 3)],
  Step.prime 898661, Step.prime 898673, Step.prime 898691, Step.prime 898717,
  Step.prime 898727, Step.prime 898753, Step.prime 898769, Step.prime 898787,
  Step.prime 898813, Step.prime 898823,
  Step.gap 898824 898853 449419 898838 [(299617, 898851, 1)],
  Step.prime 898853, Step.prime 898873, Step.prime 898897, Step.prime 898921,
  Step.prime 898927, Step.prime 898951,
  Step.gap 898952 898981 299653 898959 [(224743, 898972, 1), (224743, 898972, 2)],
  Step.prime 898981, Step.prime 899009,
  Step.gap 899022 899051 224759 899036 [(179807, 899035, 1), (179807, 899035, 2), (179807, 899035, 3)],
  Step.prime 899051, Step.prime 899069,
  Step.gap 899094 899123 449549 899098 [(299699, 899097, 1)],
  Step.prime 899123, Step.prime 899149, Step.prime 899177, Step.prime 899189,
  Step.prime 899209, Step.prime 899237, Step.prime 899263, Step.prime 899291,
  Step.prime 899309, Step.prime 899321,
  Step.gap 899344 899387 56209 899344 [(27253, 899349, 2), (27253, 899349, 4), (27253, 899349, 6), (27253, 899349, 8), (27253, 899349, 10), (27253, 899349, 12), (27253, 899349, 14), (27253, 899349, 16), (27253, 899349, 18), (27253, 899349, 20), (27253, 899349, 22), (27253, 899349, 24), (27253, 899349, 26), (27253, 899349, 28), (27253, 899349, 30)],
  Step.gap 899358 899387 449681 899362 [(99929, 899361, 4)],
  Step.prime 899387, Step.prime 899413, Step.prime 899429, Step.prime 899447,
  Step.prime 899473, Step.prime 899491, Step.prime 899519, Step.prime 899537,
  Step.gap 899565 899611 449783 899566 [(59971, 899565, 7)],
  Step.gap 899582 899611 449797 899594 [(299861, 899583, 1)],
  Step.prime 899611, Step.prime 899617,
  Step.gap 899630 899659 449821 899642 [(299881, 899643, 1)],
  Step.prime 899659, Step.prime 899687, Step.prime 899711, Step.prime 899719,
  Step.gap 899720 899749 299909 899727 [(179947, 899735, 1), (179947, 899735, 3)],
  Step.prime 899749, Step.prime 899761, Step.prime 899779, Step.prime 899807,
  Step.prime 899831, Step.prime 899851, Step.prime 899863, Step.prime 899891,
  Step.prime 899917, Step.prime 899939,
  Step.gap 899942 899971 449971 899942 [(299983, 899949, 1)],
  Step.prime 899971, Step.prime 899981, Step.prime 900007
]

private lemma cert_chunk14 : checkChunk 898493 chunk14 900000 = true := by
  decide +kernel

private lemma erdos_677_m_875000_to_899999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 875000 ≤ m → m < 900000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 876719
  · exact checkChunk_sound chunk0 875000 876719 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 878359
    · exact checkChunk_sound chunk1 876719 878359 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 880097
      · exact checkChunk_sound chunk2 878359 880097 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 881750
        · exact checkChunk_sound chunk3 880097 881750 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 883451
          · exact checkChunk_sound chunk4 881750 883451 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 885161
            · exact checkChunk_sound chunk5 883451 885161 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 886867
              · exact checkChunk_sound chunk6 885161 886867 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 888557
                · exact checkChunk_sound chunk7 886867 888557 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 890221
                  · exact checkChunk_sound chunk8 888557 890221 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 891887
                    · exact checkChunk_sound chunk9 890221 891887 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 893489
                      · exact checkChunk_sound chunk10 891887 893489 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 895211
                        · exact checkChunk_sound chunk11 893489 895211 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 896838
                          · exact checkChunk_sound chunk12 895211 896838 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 898493
                            · exact checkChunk_sound chunk13 896838 898493 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 898493 900000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_875000_to_899999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
