import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [575000, 600000)` for all `29 <= k` using a 1264-step
prime-ladder and multi-witness gap certificate (1073 prime steps, 191 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 390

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 601000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 390) * (3 + 2 * 390) := by omega
    have hnodiv := noDivFrom_sound n 390 3 h (by omega) hbound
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
    decide (p2 < 601000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 601000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 601000) &&
    isPrimeFast pNext &&
    decide (p1 < 601000) && isPrimeFast p1 &&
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
  Step.prime 575027, Step.prime 575053, Step.prime 575077, Step.prime 575087,
  Step.gap 575090 575119 287557 575114 [(191699, 575097, 1)],
  Step.prime 575119, Step.prime 575137, Step.prime 575153, Step.prime 575177,
  Step.prime 575203, Step.prime 575231, Step.prime 575257, Step.prime 575261,
  Step.gap 575274 575303 143821 575284 [(115057, 575285, 1), (115057, 575285, 2), (115057, 575285, 3)],
  Step.prime 575303, Step.prime 575317,
  Step.gap 575330 575359 287671 575342 [(115067, 575335, 2)],
  Step.prime 575359, Step.prime 575371,
  Step.gap 575372 575401 287689 575378 [(191791, 575373, 1)],
  Step.prime 575401, Step.prime 575429, Step.prime 575441,
  Step.gap 575444 575473 287731 575462 [(82207, 575449, 3)],
  Step.prime 575473, Step.prime 575489, Step.prime 575513,
  Step.gap 575522 575551 143881 575524 [(95923, 575538, 1), (82219, 575533, 3), (95923, 575538, 4)],
  Step.prime 575551, Step.prime 575579, Step.prime 575593, Step.prime 575611,
  Step.prime 575623, Step.prime 575651, Step.prime 575677, Step.prime 575699,
  Step.prime 575723, Step.prime 575747, Step.prime 575753, Step.prime 575777,
  Step.prime 575791,
  Step.gap 575792 575821 143953 575812 [(115163, 575815, 1), (115163, 575815, 2), (115163, 575815, 3)],
  Step.prime 575821, Step.prime 575849, Step.prime 575867, Step.prime 575893,
  Step.prime 575921, Step.prime 575941, Step.prime 575963, Step.prime 575987,
  Step.prime 576013, Step.prime 576041, Step.prime 576049,
  Step.gap 576060 576089 96013 576078 [(64007, 576063, 1), (30319, 576061, 6), (64007, 576063, 4), (30319, 576061, 12), (64007, 576063, 7)],
  Step.prime 576089, Step.prime 576101, Step.prime 576119, Step.prime 576131,
  Step.prime 576151, Step.prime 576179, Step.prime 576203, Step.prime 576227,
  Step.gap 576254 576287 41161 576254 [(2251, 576256, 18), (2251, 576256, 36), (2251, 576256, 54), (2251, 576256, 73), (2251, 576256, 91), (2251, 576256, 109), (937, 576255, 307), (2251, 576256, 146), (2251, 576256, 164), (2251, 576256, 182), (2251, 576256, 201), (2251, 576256, 219), (2251, 576256, 237)],
  Step.gap 576258 576287 288137 576274 [(192091, 576273, 1)],
  Step.prime 576287, Step.prime 576313, Step.prime 576341,
  Step.gap 576348 576377 288181 576362 [(192121, 576363, 1)],
  Step.prime 576377, Step.prime 576391,
  Step.gap 576392 576421 288209 576418 [(192133, 576399, 1)],
  Step.prime 576421, Step.prime 576439, Step.prime 576461, Step.prime 576473,
  Step.prime 576493, Step.prime 576509, Step.prime 576533, Step.prime 576553,
  Step.prime 576581,
  Step.gap 576584 576613 288293 576586 [(115321, 576605, 2)],
  Step.prime 576613, Step.prime 576637, Step.prime 576659, Step.prime 576683
]
private lemma cert_chunk0 : checkChunk 575000 chunk0 576683 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 576703, Step.prime 576731, Step.prime 576757, Step.prime 576769,
  Step.prime 576791,
  Step.gap 576817 576881 64091 576819 [(809, 576817, 79), (809, 576817, 158), (809, 576817, 237), (809, 576817, 316), (809, 576817, 396), (809, 576817, 475), (809, 576817, 554), (809, 576817, 633)],
  Step.gap 576842 576881 41203 576842 [(3259, 576843, 12), (3259, 576843, 25), (3259, 576843, 37), (3259, 576843, 50), (3259, 576843, 63), (3259, 576843, 75), (3259, 576843, 88), (3259, 576843, 101), (3259, 576843, 113), (3259, 576843, 126), (3259, 576843, 139), (3259, 576843, 151), (3259, 576843, 164)],
  Step.gap 576852 576881 288433 576866 [(11311, 576861, 25)],
  Step.prime 576881, Step.prime 576899,
  Step.gap 576914 576943 288461 576922 [(192307, 576921, 1)],
  Step.prime 576943, Step.prime 576967, Step.prime 576977,
  Step.gap 576978 577007 288499 576998 [(115399, 576995, 2)],
  Step.prime 577007, Step.prime 577033, Step.prime 577043, Step.prime 577069,
  Step.prime 577097, Step.prime 577123, Step.prime 577151, Step.prime 577177,
  Step.prime 577193, Step.prime 577219,
  Step.gap 577220 577249 192407 577221 [(144311, 577244, 1), (144311, 577244, 2)],
  Step.prime 577249, Step.prime 577271, Step.prime 577279, Step.prime 577307,
  Step.prime 577333, Step.prime 577351, Step.prime 577363, Step.prime 577387,
  Step.prime 577399, Step.prime 577427, Step.prime 577453, Step.prime 577471,
  Step.prime 577483,
  Step.gap 577484 577513 288751 577502 [(192499, 577497, 1)],
  Step.prime 577513, Step.prime 577537, Step.prime 577559, Step.prime 577573,
  Step.prime 577601, Step.prime 577627, Step.prime 577639, Step.prime 577667,
  Step.gap 577689 577721 27509 577689 [(25117, 577691, 1), (25117, 577691, 2), (25117, 577691, 3), (25117, 577691, 4), (25117, 577691, 5), (25117, 577691, 6), (25117, 577691, 7), (25117, 577691, 8), (25117, 577691, 9), (25117, 577691, 10), (25117, 577691, 12), (25117, 577691, 13), (25117, 577691, 14), (25117, 577691, 15), (25117, 577691, 16), (25117, 577691, 17), (25117, 577691, 18), (25117, 577691, 19), (25117, 577691, 20), (25117, 577691, 21)],
  Step.gap 577692 577721 288853 577706 [(192571, 577713, 1)],
  Step.prime 577721, Step.prime 577739, Step.prime 577757, Step.prime 577781,
  Step.prime 577807, Step.prime 577831, Step.prime 577849, Step.prime 577873,
  Step.prime 577901, Step.prime 577919, Step.prime 577939, Step.prime 577957,
  Step.prime 577981,
  Step.gap 577992 578021 289001 578002 [(192667, 578001, 1)],
  Step.prime 578021, Step.prime 578047, Step.prime 578063, Step.prime 578077,
  Step.prime 578093, Step.prime 578117, Step.prime 578131,
  Step.gap 578138 578167 144539 578156 [(115631, 578155, 1), (115631, 578155, 2), (115631, 578155, 3)],
  Step.prime 578167, Step.prime 578191, Step.prime 578213,
  Step.gap 578222 578251 289111 578222 [(192743, 578229, 1)],
  Step.prime 578251, Step.prime 578267,
  Step.gap 578268 578297 289141 578282 [(192757, 578271, 1)],
  Step.prime 578297, Step.prime 578317, Step.prime 578327, Step.prime 578353,
  Step.prime 578371, Step.prime 578399
]
private lemma cert_chunk1 : checkChunk 576683 chunk1 578399 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 578419, Step.prime 578441, Step.prime 578467, Step.prime 578489,
  Step.prime 578509, Step.prime 578537, Step.prime 578563, Step.prime 578587,
  Step.prime 578609, Step.prime 578621, Step.prime 578647, Step.prime 578659,
  Step.prime 578687, Step.prime 578701, Step.prime 578729, Step.prime 578741,
  Step.gap 578748 578777 289381 578762 [(192923, 578769, 1)],
  Step.prime 578777, Step.prime 578803, Step.prime 578827, Step.prime 578843,
  Step.prime 578861, Step.prime 578881,
  Step.gap 578888 578917 289453 578906 [(115781, 578905, 2)],
  Step.prime 578917, Step.prime 578923,
  Step.gap 578928 578957 289469 578938 [(192979, 578937, 1)],
  Step.prime 578957, Step.prime 578971, Step.prime 578999, Step.prime 579023,
  Step.gap 579024 579053 193013 579039 [(144763, 579052, 1), (144763, 579052, 2)],
  Step.prime 579053, Step.prime 579079, Step.prime 579107, Step.prime 579133,
  Step.gap 579150 579179 289577 579154 [(193051, 579153, 1)],
  Step.prime 579179, Step.prime 579199,
  Step.gap 579210 579239 289607 579214 [(193073, 579219, 1)],
  Step.prime 579239, Step.prime 579263, Step.prime 579287, Step.prime 579311,
  Step.prime 579331, Step.prime 579353, Step.prime 579379, Step.prime 579407,
  Step.prime 579433, Step.prime 579451, Step.prime 579473, Step.prime 579499,
  Step.prime 579521, Step.prime 579541, Step.prime 579569, Step.prime 579587,
  Step.prime 579613, Step.prime 579641, Step.prime 579653, Step.prime 579673,
  Step.prime 579701, Step.prime 579721, Step.prime 579737, Step.prime 579763,
  Step.prime 579779,
  Step.gap 579780 579809 289897 579794 [(193261, 579783, 1)],
  Step.prime 579809, Step.prime 579829, Step.prime 579851, Step.prime 579877,
  Step.prime 579893, Step.prime 579907,
  Step.gap 579918 579947 289967 579934 [(115987, 579935, 2)],
  Step.prime 579947, Step.prime 579973, Step.prime 580001,
  Step.gap 580002 580031 290011 580022 [(193337, 580011, 1)],
  Step.prime 580031, Step.prime 580033,
  Step.gap 580050 580079 290027 580054 [(64451, 580059, 4)],
  Step.prime 580079, Step.prime 580093,
  Step.gap 580104 580133 290057 580114 [(193373, 580119, 1)],
  Step.prime 580133,
  Step.gap 580134 580163 193387 580161 [(145037, 580148, 1), (145037, 580148, 2)]
]
private lemma cert_chunk2 : checkChunk 578399 chunk2 580134 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 580163, Step.prime 580187, Step.prime 580213, Step.prime 580231,
  Step.prime 580259,
  Step.gap 580262 580291 290141 580282 [(193423, 580269, 1)],
  Step.prime 580291, Step.prime 580303, Step.prime 580331, Step.prime 580357,
  Step.prime 580381, Step.prime 580409, Step.prime 580417,
  Step.gap 580442 580471 116089 580445 [(4919, 580442, 23), (4919, 580442, 47), (4919, 580442, 70), (4919, 580442, 94)],
  Step.prime 580471, Step.prime 580487, Step.prime 580513, Step.prime 580529,
  Step.prime 580553, Step.prime 580577,
  Step.gap 580578 580607 96763 580578 [(38707, 580605, 2), (30557, 580583, 6), (38707, 580605, 7), (30557, 580583, 12), (38707, 580605, 12)],
  Step.prime 580607, Step.prime 580633, Step.prime 580639, Step.prime 580663,
  Step.prime 580691, Step.prime 580717, Step.prime 580733, Step.prime 580759,
  Step.prime 580787, Step.prime 580813, Step.prime 580837, Step.prime 580859,
  Step.prime 580871, Step.prime 580891, Step.prime 580919, Step.prime 580939,
  Step.gap 580940 580969 290473 580946 [(193649, 580947, 1)],
  Step.prime 580969, Step.prime 580997,
  Step.gap 581000 581029 290509 581018 [(116201, 581005, 2)],
  Step.prime 581029, Step.prime 581047, Step.prime 581071, Step.prime 581099,
  Step.prime 581101,
  Step.gap 581108 581137 290557 581114 [(193703, 581109, 1)],
  Step.prime 581137, Step.prime 581149, Step.prime 581177, Step.prime 581201,
  Step.prime 581227, Step.prime 581239, Step.prime 581263,
  Step.gap 581264 581293 193763 581289 [(116257, 581285, 1), (116257, 581285, 3)],
  Step.prime 581293, Step.prime 581311, Step.prime 581333, Step.prime 581353,
  Step.prime 581377, Step.prime 581393, Step.prime 581411, Step.prime 581429,
  Step.prime 581447, Step.prime 581473, Step.prime 581491,
  Step.gap 581492 581521 83071 581497 [(72689, 581512, 1), (72689, 581512, 2), (72689, 581512, 3), (72689, 581512, 4), (72689, 581512, 5), (72689, 581512, 6)],
  Step.prime 581521, Step.prime 581549, Step.prime 581573, Step.prime 581599,
  Step.prime 581617, Step.prime 581639, Step.prime 581663, Step.prime 581687,
  Step.prime 581701, Step.prime 581729, Step.prime 581753, Step.prime 581773,
  Step.prime 581797, Step.prime 581821, Step.prime 581843, Step.prime 581869,
  Step.prime 581891, Step.prime 581909
]
private lemma cert_chunk3 : checkChunk 580134 chunk3 581909 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 581921, Step.prime 581947, Step.prime 581953, Step.prime 581981,
  Step.prime 581983, Step.prime 582011, Step.prime 582037,
  Step.gap 582038 582067 194017 582051 [(145513, 582052, 1), (145513, 582052, 2)],
  Step.prime 582067, Step.prime 582083,
  Step.gap 582090 582119 72763 582104 [(64679, 582111, 1), (64679, 582111, 2), (64679, 582111, 3), (64679, 582111, 4), (64679, 582111, 5), (64679, 582111, 6), (64679, 582111, 7)],
  Step.prime 582119, Step.prime 582139, Step.prime 582167, Step.prime 582181,
  Step.prime 582209, Step.prime 582227, Step.prime 582251,
  Step.gap 582270 582299 194093 582279 [(23291, 582275, 8), (23291, 582275, 16)],
  Step.prime 582299, Step.prime 582319,
  Step.gap 582342 582371 291173 582346 [(15739, 582343, 18)],
  Step.prime 582371, Step.prime 582391, Step.prime 582419, Step.prime 582433,
  Step.prime 582457, Step.prime 582469,
  Step.gap 582470 582499 97081 582486 [(38833, 582495, 2), (14207, 582487, 13), (38833, 582495, 7), (14207, 582487, 27), (38833, 582495, 12)],
  Step.prime 582499, Step.prime 582511,
  Step.gap 582512 582541 291257 582514 [(194179, 582537, 1)],
  Step.prime 582541, Step.prime 582563, Step.prime 582587, Step.prime 582601,
  Step.prime 582623, Step.prime 582649, Step.prime 582677, Step.prime 582691,
  Step.prime 582719, Step.prime 582737, Step.prime 582763, Step.prime 582781,
  Step.prime 582809, Step.prime 582821,
  Step.gap 582822 582851 291419 582838 [(21587, 582849, 13)],
  Step.prime 582851, Step.prime 582859, Step.prime 582887, Step.prime 582899,
  Step.gap 582902 582931 291457 582914 [(194309, 582927, 1)],
  Step.prime 582931, Step.prime 582949, Step.prime 582973, Step.prime 582983,
  Step.prime 583007, Step.prime 583031,
  Step.gap 583040 583069 291521 583042 [(194353, 583059, 1)],
  Step.prime 583069, Step.prime 583087,
  Step.gap 583098 583127 194371 583113 [(145777, 583108, 1), (145777, 583108, 2)],
  Step.prime 583127, Step.prime 583153, Step.prime 583181, Step.prime 583207,
  Step.prime 583229, Step.prime 583249, Step.prime 583273, Step.prime 583301,
  Step.gap 583308 583337 291661 583322 [(194443, 583329, 1)],
  Step.prime 583337, Step.prime 583351, Step.prime 583367, Step.prime 583391,
  Step.prime 583417, Step.prime 583421, Step.prime 583447, Step.prime 583469,
  Step.prime 583493, Step.prime 583519, Step.prime 583543,
  Step.gap 583548 583577 291779 583558 [(194521, 583563, 1)],
  Step.prime 583577
]
private lemma cert_chunk4 : checkChunk 581909 chunk4 583577 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 583603, Step.prime 583631, Step.prime 583657, Step.prime 583673,
  Step.prime 583697,
  Step.gap 583698 583727 291857 583714 [(194569, 583707, 1)],
  Step.prime 583727, Step.prime 583753, Step.prime 583777, Step.prime 583801,
  Step.gap 583812 583841 194609 583827 [(72977, 583816, 2), (72977, 583816, 5)],
  Step.prime 583841, Step.prime 583861, Step.prime 583879, Step.prime 583903,
  Step.prime 583909, Step.prime 583937,
  Step.gap 583940 583969 291983 583966 [(194653, 583959, 1)],
  Step.prime 583969, Step.prime 583997, Step.prime 584011, Step.prime 584033,
  Step.prime 584057, Step.prime 584081, Step.prime 584099,
  Step.gap 584112 584141 292057 584114 [(194707, 584121, 1)],
  Step.prime 584141, Step.prime 584167, Step.prime 584183, Step.prime 584203,
  Step.gap 584220 584249 146057 584228 [(23369, 584225, 6), (23369, 584225, 12), (23369, 584225, 18)],
  Step.prime 584249, Step.prime 584261, Step.prime 584281, Step.prime 584303,
  Step.gap 584318 584347 97387 584322 [(41737, 584318, 2), (41737, 584318, 4), (20149, 584321, 14), (41737, 584318, 9), (41737, 584318, 11)],
  Step.prime 584347, Step.prime 584359, Step.prime 584387, Step.prime 584411,
  Step.prime 584429, Step.prime 584447, Step.prime 584473,
  Step.gap 584480 584509 292249 584498 [(194827, 584481, 1)],
  Step.prime 584509, Step.prime 584531, Step.prime 584557, Step.prime 584561,
  Step.prime 584587, Step.prime 584609, Step.prime 584627,
  Step.gap 584630 584659 292319 584638 [(116929, 584645, 2)],
  Step.prime 584659, Step.prime 584677, Step.prime 584699, Step.prime 584723,
  Step.prime 584737,
  Step.gap 584738 584767 292381 584762 [(194917, 584751, 1)],
  Step.prime 584767, Step.prime 584791, Step.prime 584809,
  Step.gap 584820 584849 44987 584831 [(32491, 584838, 1), (32491, 584838, 2), (32491, 584838, 4), (32491, 584838, 5), (32491, 584838, 6), (32491, 584838, 8), (32491, 584838, 9), (32491, 584838, 11), (32491, 584838, 12), (32491, 584838, 13), (32491, 584838, 15), (32491, 584838, 16)],
  Step.prime 584849, Step.prime 584873, Step.prime 584897, Step.prime 584923,
  Step.prime 584951, Step.prime 584971, Step.prime 584999, Step.prime 585023,
  Step.prime 585049, Step.prime 585077,
  Step.gap 585078 585107 292549 585098 [(195029, 585087, 1)],
  Step.prime 585107, Step.prime 585131, Step.prime 585149, Step.prime 585163,
  Step.gap 585170 585199 146297 585188 [(117037, 585185, 1), (117037, 585185, 2), (117037, 585185, 3)],
  Step.prime 585199, Step.prime 585217,
  Step.gap 585222 585251 195077 585231 [(146309, 585236, 1), (146309, 585236, 2)],
  Step.prime 585251, Step.prime 585271, Step.prime 585289
]
private lemma cert_chunk5 : checkChunk 583577 chunk5 585289 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 585317, Step.prime 585341, Step.prime 585367, Step.prime 585391,
  Step.prime 585413, Step.prime 585437, Step.prime 585461, Step.prime 585467,
  Step.prime 585493, Step.prime 585517,
  Step.gap 585518 585547 292759 585518 [(117109, 585545, 2)],
  Step.prime 585547, Step.prime 585569, Step.prime 585593, Step.prime 585619,
  Step.prime 585643, Step.prime 585671, Step.prime 585691,
  Step.gap 585692 585721 292849 585698 [(39047, 585705, 7)],
  Step.prime 585721, Step.prime 585749, Step.prime 585757, Step.prime 585779,
  Step.prime 585799,
  Step.gap 585810 585839 292909 585818 [(195271, 585813, 1)],
  Step.prime 585839, Step.prime 585863, Step.prime 585889, Step.prime 585917,
  Step.prime 585919,
  Step.gap 585924 585953 292973 585946 [(195311, 585933, 1)],
  Step.prime 585953,
  Step.gap 585960 585989 117193 585965 [(34469, 585973, 3), (34469, 585973, 6), (34469, 585973, 10), (34469, 585973, 13)],
  Step.prime 585989, Step.prime 586009, Step.prime 586037, Step.prime 586057,
  Step.prime 586073, Step.prime 586087, Step.prime 586111, Step.prime 586139,
  Step.prime 586153,
  Step.gap 586160 586189 293087 586174 [(195389, 586167, 1)],
  Step.prime 586189, Step.prime 586213, Step.prime 586237,
  Step.gap 586244 586273 293129 586258 [(117251, 586255, 2)],
  Step.prime 586273, Step.prime 586301, Step.prime 586319,
  Step.gap 586320 586349 293173 586346 [(195443, 586329, 1)],
  Step.prime 586349, Step.prime 586367, Step.prime 586387, Step.prime 586403,
  Step.prime 586429, Step.prime 586457, Step.prime 586471, Step.prime 586499,
  Step.prime 586501,
  Step.gap 586512 586541 293263 586526 [(34501, 586517, 8)],
  Step.prime 586541, Step.prime 586567, Step.prime 586589, Step.prime 586609,
  Step.prime 586633,
  Step.gap 586638 586667 293329 586658 [(117331, 586655, 2)],
  Step.prime 586667, Step.prime 586693, Step.prime 586711, Step.prime 586723,
  Step.prime 586741, Step.prime 586769, Step.prime 586793, Step.prime 586819,
  Step.prime 586841, Step.prime 586849, Step.prime 586871, Step.prime 586897,
  Step.prime 586921, Step.prime 586939, Step.prime 586961, Step.prime 586981,
  Step.gap 586988 587017 146749 586996 [(83857, 586999, 1), (83857, 586999, 3), (83857, 586999, 5)]
]
private lemma cert_chunk6 : checkChunk 585289 chunk6 586988 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 587017, Step.prime 587033, Step.prime 587057, Step.prime 587063,
  Step.prime 587087, Step.prime 587107, Step.prime 587131, Step.prime 587149,
  Step.prime 587173, Step.prime 587201, Step.prime 587219,
  Step.gap 587234 587263 293621 587242 [(83891, 587237, 3)],
  Step.prime 587263, Step.prime 587287, Step.prime 587303,
  Step.gap 587312 587341 293659 587318 [(83903, 587321, 3)],
  Step.prime 587341,
  Step.gap 587342 587371 293681 587362 [(195787, 587361, 1)],
  Step.prime 587371, Step.prime 587387, Step.prime 587413, Step.prime 587441,
  Step.prime 587467, Step.prime 587473, Step.prime 587497, Step.prime 587519,
  Step.prime 587539, Step.prime 587563, Step.prime 587579, Step.prime 587603,
  Step.prime 587623, Step.prime 587633, Step.prime 587659, Step.prime 587687,
  Step.prime 587711, Step.prime 587737, Step.prime 587753, Step.prime 587773,
  Step.prime 587789, Step.prime 587813, Step.prime 587833, Step.prime 587849,
  Step.prime 587863, Step.prime 587891, Step.prime 587897,
  Step.gap 587898 587927 293957 587914 [(195973, 587919, 1)],
  Step.prime 587927, Step.prime 587947, Step.prime 587971, Step.prime 587999,
  Step.prime 588019, Step.prime 588043, Step.prime 588061, Step.prime 588083,
  Step.prime 588097, Step.prime 588121, Step.prime 588131, Step.prime 588151,
  Step.prime 588173, Step.prime 588199,
  Step.gap 588200 588229 294103 588206 [(196073, 588219, 1)],
  Step.prime 588229, Step.prime 588257, Step.prime 588277, Step.prime 588293,
  Step.prime 588311,
  Step.gap 588318 588347 294169 588338 [(196111, 588333, 1)],
  Step.prime 588347, Step.prime 588361, Step.prime 588389, Step.prime 588403,
  Step.gap 588404 588433 294211 588422 [(196139, 588417, 1)],
  Step.prime 588433, Step.prime 588437, Step.prime 588463, Step.prime 588481,
  Step.prime 588509, Step.prime 588529,
  Step.gap 588540 588569 294277 588554 [(196181, 588543, 1)],
  Step.prime 588569, Step.prime 588571,
  Step.gap 588590 588619 36787 588592 [(6329, 588597, 5), (6329, 588597, 11), (6329, 588597, 17), (6329, 588597, 23), (6329, 588597, 29), (6329, 588597, 34), (6329, 588597, 40), (6329, 588597, 46), (6329, 588597, 52), (6329, 588597, 58), (6329, 588597, 63), (6329, 588597, 69), (6329, 588597, 75), (6329, 588597, 81), (6329, 588597, 87)],
  Step.prime 588619, Step.prime 588647
]
private lemma cert_chunk7 : checkChunk 586988 chunk7 588647 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 588673, Step.prime 588683, Step.prime 588703,
  Step.gap 588704 588733 294353 588706 [(65413, 588717, 4)],
  Step.prime 588733, Step.prime 588743, Step.prime 588767, Step.prime 588779,
  Step.gap 588782 588811 294403 588806 [(117757, 588785, 2)],
  Step.prime 588811, Step.prime 588839,
  Step.gap 588842 588871 294431 588862 [(117773, 588865, 2)],
  Step.prime 588871, Step.prime 588893, Step.prime 588911, Step.prime 588937,
  Step.prime 588953, Step.prime 588977,
  Step.gap 588992 589021 294499 588998 [(196331, 588993, 1)],
  Step.prime 589021, Step.prime 589049, Step.prime 589063,
  Step.gap 589080 589109 58909 589090 [(17851, 589083, 3), (17851, 589083, 6), (17851, 589083, 9), (17851, 589083, 13), (17851, 589083, 16), (17851, 589083, 19), (17851, 589083, 23), (17851, 589083, 26), (17851, 589083, 29)],
  Step.prime 589109, Step.prime 589123, Step.prime 589139, Step.prime 589163,
  Step.prime 589189, Step.prime 589213, Step.prime 589241, Step.prime 589243,
  Step.gap 589244 589273 294629 589258 [(117851, 589255, 2)],
  Step.prime 589273, Step.prime 589297,
  Step.gap 589298 589327 294659 589318 [(196439, 589317, 1)],
  Step.prime 589327, Step.prime 589349, Step.prime 589357,
  Step.gap 589358 589387 196459 589377 [(147341, 589364, 1), (147341, 589364, 2)],
  Step.prime 589387, Step.prime 589409,
  Step.gap 589410 589439 196477 589431 [(147353, 589412, 1), (147353, 589412, 2)],
  Step.prime 589439, Step.prime 589453, Step.prime 589481, Step.prime 589507,
  Step.prime 589531,
  Step.gap 589550 589579 196519 589557 [(117911, 589555, 1), (117911, 589555, 3)],
  Step.prime 589579, Step.prime 589607, Step.prime 589609,
  Step.gap 589610 589639 294809 589618 [(196543, 589629, 1)],
  Step.prime 589639, Step.prime 589643,
  Step.gap 589652 589681 294829 589658 [(65519, 589671, 4)],
  Step.prime 589681,
  Step.gap 589682 589711 196561 589683 [(117937, 589685, 1), (117937, 589685, 3)],
  Step.prime 589711, Step.prime 589717,
  Step.gap 589722 589751 294869 589738 [(196579, 589737, 1)],
  Step.prime 589751, Step.prime 589763, Step.prime 589783, Step.prime 589811,
  Step.prime 589829, Step.prime 589847, Step.prime 589873, Step.prime 589877,
  Step.prime 589903, Step.prime 589921, Step.prime 589933,
  Step.gap 589961 589993 98327 589962 [(19031, 589961, 5), (19031, 589961, 10), (19031, 589961, 15), (19031, 589961, 20), (19031, 589961, 25)],
  Step.gap 589964 589993 294991 589982 [(196663, 589989, 1)],
  Step.prime 589993, Step.prime 590021, Step.prime 590041,
  Step.gap 590042 590071 295033 590066 [(196687, 590061, 1)],
  Step.prime 590071, Step.prime 590099, Step.prime 590123, Step.prime 590141,
  Step.prime 590153, Step.prime 590171,
  Step.gap 590172 590201 196727 590181 [(147547, 590188, 1), (147547, 590188, 2)]
]
private lemma cert_chunk8 : checkChunk 588647 chunk8 590172 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 590201, Step.prime 590207,
  Step.gap 590214 590243 295111 590222 [(196739, 590217, 1)],
  Step.prime 590243, Step.prime 590269, Step.prime 590279,
  Step.gap 590280 590309 295153 590306 [(196769, 590307, 1)],
  Step.prime 590309, Step.prime 590327,
  Step.gap 590328 590357 147583 590332 [(98389, 590334, 1), (28111, 590331, 10), (98389, 590334, 4)],
  Step.prime 590357, Step.prime 590383, Step.prime 590407, Step.prime 590431,
  Step.prime 590437,
  Step.gap 590460 590489 118093 590465 [(98411, 590466, 1), (98411, 590466, 2), (98411, 590466, 3), (98411, 590466, 4)],
  Step.prime 590489,
  Step.gap 590508 590537 295259 590518 [(196837, 590511, 1)],
  Step.prime 590537, Step.prime 590543, Step.prime 590567, Step.prime 590593,
  Step.prime 590609, Step.prime 590627, Step.prime 590647, Step.prime 590669,
  Step.gap 590684 590713 147673 590692 [(65633, 590697, 2), (65633, 590697, 4), (65633, 590697, 6)],
  Step.prime 590713, Step.prime 590741, Step.prime 590753, Step.prime 590771,
  Step.prime 590797, Step.prime 590819, Step.prime 590839, Step.prime 590867,
  Step.gap 590870 590899 295441 590882 [(196961, 590883, 1)],
  Step.prime 590899, Step.prime 590923, Step.prime 590929,
  Step.gap 590930 590959 147739 590956 [(118189, 590945, 1), (118189, 590945, 2), (118189, 590945, 3)],
  Step.prime 590959, Step.prime 590987,
  Step.gap 590994 591023 197003 591009 [(73877, 591016, 2), (73877, 591016, 5)],
  Step.prime 591023,
  Step.gap 591024 591053 295517 591034 [(197009, 591027, 1)],
  Step.prime 591053, Step.prime 591079, Step.prime 591091, Step.prime 591113,
  Step.prime 591137, Step.prime 591163, Step.prime 591181, Step.prime 591193,
  Step.gap 591202 591233 295601 591202 [(4583, 591207, 64)],
  Step.gap 591204 591233 197077 591231 [(59123, 591230, 3), (59123, 591230, 6)],
  Step.prime 591233, Step.prime 591259, Step.prime 591287, Step.prime 591301,
  Step.prime 591319, Step.prime 591341,
  Step.gap 591348 591377 197123 591369 [(118273, 591365, 1), (118273, 591365, 3)],
  Step.prime 591377, Step.prime 591403, Step.prime 591431, Step.prime 591457,
  Step.prime 591469,
  Step.gap 591470 591499 197161 591483 [(118297, 591485, 1), (118297, 591485, 3)],
  Step.prime 591499, Step.prime 591523,
  Step.gap 591524 591553 295769 591538 [(53777, 591547, 5)],
  Step.prime 591553, Step.prime 591581, Step.prime 591601, Step.prime 591623,
  Step.prime 591649, Step.prime 591673, Step.prime 591691, Step.prime 591709,
  Step.gap 591710 591739 295861 591722 [(197243, 591729, 1)],
  Step.prime 591739, Step.prime 591757, Step.prime 591779, Step.prime 591791
]
private lemma cert_chunk9 : checkChunk 590172 chunk9 591791 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.gap 591798 591827 295909 591818 [(197273, 591819, 1)],
  Step.prime 591827, Step.prime 591847, Step.prime 591863, Step.prime 591887,
  Step.prime 591901,
  Step.gap 591908 591937 295961 591922 [(84559, 591913, 3)],
  Step.prime 591937, Step.prime 591959, Step.prime 591973,
  Step.gap 591990 592019 118399 591995 [(73999, 591992, 1), (73999, 591992, 3), (73999, 591992, 4), (73999, 591992, 6)],
  Step.prime 592019, Step.prime 592027, Step.prime 592049, Step.prime 592073,
  Step.prime 592099, Step.prime 592121, Step.prime 592139, Step.prime 592157,
  Step.gap 592170 592199 42299 592186 [(25747, 592181, 1), (25747, 592181, 3), (25747, 592181, 4), (25747, 592181, 6), (25747, 592181, 8), (25747, 592181, 9), (25747, 592181, 11), (25747, 592181, 13), (25747, 592181, 14), (25747, 592181, 16), (25747, 592181, 18), (25747, 592181, 19), (25747, 592181, 21)],
  Step.prime 592199, Step.prime 592223, Step.prime 592237, Step.prime 592261,
  Step.prime 592289, Step.prime 592309, Step.prime 592337, Step.prime 592357,
  Step.prime 592369, Step.prime 592393,
  Step.gap 592400 592429 296201 592402 [(84631, 592417, 3)],
  Step.prime 592429, Step.prime 592453, Step.prime 592469, Step.prime 592489,
  Step.prime 592517, Step.prime 592531, Step.prime 592547, Step.prime 592561,
  Step.prime 592589, Step.prime 592609, Step.prime 592621, Step.prime 592649,
  Step.prime 592663, Step.prime 592681, Step.prime 592693,
  Step.gap 592694 592723 296353 592706 [(197573, 592719, 1)],
  Step.prime 592723, Step.prime 592747, Step.prime 592763,
  Step.gap 592764 592793 197597 592791 [(148193, 592772, 1), (148193, 592772, 2)],
  Step.prime 592793,
  Step.gap 592814 592843 39521 592815 [(29641, 592820, 1), (29641, 592820, 2), (8011, 592814, 14), (29641, 592820, 5), (29641, 592820, 6), (8011, 592814, 29), (29641, 592820, 9), (29641, 592820, 10), (8011, 592814, 44), (29641, 592820, 13), (29641, 592820, 14), (8011, 592814, 59), (29641, 592820, 17), (29641, 592820, 18)],
  Step.prime 592843, Step.prime 592861, Step.prime 592877, Step.prime 592903,
  Step.prime 592931, Step.prime 592939, Step.prime 592967, Step.prime 592993,
  Step.prime 593003, Step.prime 593029, Step.prime 593051, Step.prime 593071,
  Step.prime 593083, Step.prime 593111, Step.prime 593119, Step.prime 593143,
  Step.prime 593171, Step.prime 593183, Step.prime 593209, Step.prime 593233,
  Step.prime 593261, Step.prime 593273, Step.prime 593297, Step.prime 593323,
  Step.gap 593324 593353 296669 593338 [(197779, 593337, 1)],
  Step.prime 593353, Step.prime 593381, Step.prime 593407, Step.prime 593429,
  Step.prime 593449, Step.prime 593473
]
private lemma cert_chunk10 : checkChunk 591791 chunk10 593473 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 593501, Step.prime 593519, Step.prime 593539,
  Step.gap 593544 593573 296773 593546 [(118709, 593545, 2)],
  Step.prime 593573, Step.prime 593597, Step.prime 593603, Step.prime 593629,
  Step.prime 593651,
  Step.gap 593660 593689 296833 593666 [(197893, 593679, 1)],
  Step.prime 593689, Step.prime 593711,
  Step.gap 593735 593767 118747 593735 [(6121, 593737, 19), (6121, 593737, 38), (6121, 593737, 58), (6121, 593737, 77)],
  Step.gap 593738 593767 197921 593763 [(148439, 593756, 1), (148439, 593756, 2)],
  Step.prime 593767, Step.prime 593783,
  Step.gap 593807 593839 31253 593807 [(7331, 593811, 4), (7331, 593811, 8), (7331, 593811, 12), (7331, 593811, 17), (7331, 593811, 21), (7331, 593811, 25), (7331, 593811, 29), (7331, 593811, 34), (7331, 593811, 38), (7331, 593811, 42), (7331, 593811, 46), (7331, 593811, 51), (7331, 593811, 55), (7331, 593811, 59), (7331, 593811, 63), (7331, 593811, 68), (7331, 593811, 72), (7331, 593811, 76)],
  Step.gap 593810 593839 296911 593822 [(65981, 593829, 4)],
  Step.prime 593839, Step.prime 593863, Step.prime 593869,
  Step.gap 593870 593899 296941 593882 [(197963, 593889, 1)],
  Step.prime 593899, Step.prime 593903,
  Step.gap 593904 593933 197971 593913 [(148483, 593932, 1), (148483, 593932, 2)],
  Step.prime 593933, Step.prime 593951, Step.prime 593977, Step.prime 593993,
  Step.gap 593994 594023 148501 594004 [(118801, 594005, 1), (118801, 594005, 2), (118801, 594005, 3)],
  Step.prime 594023, Step.prime 594047,
  Step.gap 594062 594091 148517 594068 [(59407, 594070, 2), (31267, 594073, 9), (59407, 594070, 7)],
  Step.prime 594091, Step.prime 594119, Step.prime 594137, Step.prime 594163,
  Step.prime 594179, Step.prime 594203, Step.prime 594227, Step.prime 594241,
  Step.gap 594242 594271 297133 594266 [(198083, 594249, 1)],
  Step.prime 594271, Step.prime 594299, Step.prime 594313, Step.prime 594329,
  Step.gap 594330 594359 297169 594338 [(66037, 594333, 4)],
  Step.prime 594359, Step.prime 594379, Step.prime 594403, Step.prime 594427,
  Step.prime 594449, Step.prime 594469,
  Step.gap 594470 594499 297247 594494 [(118897, 594485, 2)],
  Step.prime 594499, Step.prime 594523, Step.prime 594551, Step.prime 594577,
  Step.gap 594588 594617 198197 594591 [(5557, 594599, 35), (5557, 594599, 71)],
  Step.prime 594617, Step.prime 594641, Step.prime 594667, Step.prime 594679,
  Step.prime 594697, Step.prime 594721, Step.prime 594749, Step.prime 594773,
  Step.prime 594793, Step.prime 594821, Step.prime 594829, Step.prime 594857,
  Step.gap 594860 594889 297439 594878 [(118973, 594865, 2)],
  Step.prime 594889, Step.prime 594917, Step.prime 594931, Step.prime 594959,
  Step.prime 594977, Step.prime 595003,
  Step.gap 595008 595037 297509 595018 [(198337, 595011, 1)],
  Step.prime 595037, Step.prime 595057, Step.prime 595081, Step.prime 595097,
  Step.prime 595123
]
private lemma cert_chunk11 : checkChunk 593473 chunk11 595123 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 595141, Step.prime 595159, Step.prime 595183, Step.prime 595207,
  Step.prime 595229, Step.prime 595253, Step.prime 595277, Step.prime 595303,
  Step.prime 595319, Step.prime 595339, Step.prime 595363, Step.prime 595381,
  Step.gap 595382 595411 297691 595382 [(198469, 595407, 1)],
  Step.prime 595411,
  Step.gap 595422 595451 297719 595438 [(198479, 595437, 1)],
  Step.prime 595451, Step.prime 595453, Step.prime 595481,
  Step.gap 595484 595513 198503 595509 [(148873, 595492, 1), (148873, 595492, 2)],
  Step.prime 595513, Step.prime 595523, Step.prime 595549, Step.prime 595577,
  Step.prime 595579,
  Step.gap 595584 595613 297797 595594 [(198533, 595599, 1)],
  Step.prime 595613, Step.prime 595627,
  Step.gap 595655 595687 119131 595655 [(8273, 595656, 14), (8273, 595656, 28), (8273, 595656, 43), (8273, 595656, 57)],
  Step.gap 595658 595687 297841 595682 [(198553, 595659, 1)],
  Step.prime 595687, Step.prime 595711, Step.prime 595733, Step.prime 595741,
  Step.gap 595768 595801 74471 595768 [(25903, 595769, 2), (25903, 595769, 5), (25903, 595769, 8), (25903, 595769, 11), (25903, 595769, 14), (25903, 595769, 17), (25903, 595769, 20)],
  Step.gap 595772 595801 297893 595786 [(198599, 595797, 1)],
  Step.prime 595801, Step.prime 595817, Step.prime 595843,
  Step.gap 595844 595873 297931 595862 [(198623, 595869, 1)],
  Step.prime 595873, Step.prime 595877,
  Step.gap 595898 595927 297953 595906 [(39727, 595905, 7)],
  Step.prime 595927, Step.prime 595951, Step.prime 595967, Step.prime 595981,
  Step.prime 596009, Step.prime 596027, Step.prime 596053, Step.prime 596081,
  Step.prime 596093, Step.prime 596119, Step.prime 596147, Step.prime 596159,
  Step.prime 596179,
  Step.gap 596180 596209 298099 596198 [(198733, 596199, 1)],
  Step.prime 596209, Step.prime 596231, Step.prime 596257, Step.prime 596279,
  Step.prime 596293, Step.prime 596317, Step.prime 596341, Step.prime 596369,
  Step.gap 596370 596399 298187 596374 [(85199, 596393, 3)],
  Step.prime 596399, Step.prime 596423,
  Step.gap 596432 596461 298223 596446 [(198817, 596451, 1)],
  Step.prime 596461, Step.prime 596489, Step.prime 596507,
  Step.gap 596508 596537 298261 596522 [(198841, 596523, 1)],
  Step.prime 596537,
  Step.gap 596540 596569 298283 596566 [(198851, 596553, 1)],
  Step.prime 596569, Step.prime 596593, Step.prime 596611, Step.prime 596633,
  Step.prime 596653, Step.prime 596671, Step.prime 596693, Step.prime 596707,
  Step.gap 596708 596737 149183 596732 [(85247, 596729, 1), (85247, 596729, 3), (85247, 596729, 5)],
  Step.prime 596737
]
private lemma cert_chunk12 : checkChunk 595123 chunk12 596737 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 596749, Step.prime 596767, Step.prime 596789, Step.prime 596803,
  Step.prime 596831, Step.prime 596857, Step.prime 596879, Step.prime 596899,
  Step.prime 596927, Step.prime 596941, Step.prime 596963, Step.prime 596987,
  Step.gap 597002 597031 149251 597004 [(42643, 597002, 3), (28429, 597009, 10), (42643, 597002, 10)],
  Step.prime 597031, Step.prime 597059, Step.prime 597073,
  Step.gap 597098 597127 199033 597099 [(6709, 597101, 29), (6709, 597101, 59)],
  Step.prime 597127, Step.prime 597137,
  Step.gap 597140 597169 298583 597166 [(199049, 597147, 1)],
  Step.prime 597169,
  Step.gap 597180 597209 149297 597188 [(85313, 597191, 1), (85313, 597191, 3), (85313, 597191, 5)],
  Step.prime 597209, Step.prime 597221, Step.prime 597239, Step.prime 597263,
  Step.prime 597271,
  Step.gap 597272 597301 149323 597292 [(59729, 597290, 2), (25969, 597287, 11), (59729, 597290, 7)],
  Step.prime 597301, Step.prime 597307,
  Step.gap 597320 597349 298667 597334 [(199109, 597327, 1)],
  Step.prime 597349, Step.prime 597367, Step.prime 597391, Step.prime 597419,
  Step.prime 597437, Step.prime 597451, Step.prime 597473, Step.prime 597497,
  Step.prime 597523, Step.prime 597551, Step.prime 597577, Step.prime 597599,
  Step.prime 597613, Step.prime 597637, Step.prime 597659, Step.prime 597679,
  Step.prime 597697,
  Step.gap 597723 597757 28463 597723 [(23909, 597725, 1), (23909, 597725, 2), (23909, 597725, 3), (23909, 597725, 4), (23909, 597725, 5), (23909, 597725, 7), (23909, 597725, 8), (23909, 597725, 9), (23909, 597725, 10), (23909, 597725, 11), (23909, 597725, 13), (23909, 597725, 14), (23909, 597725, 15), (23909, 597725, 16), (23909, 597725, 17), (23909, 597725, 19), (23909, 597725, 20), (23909, 597725, 21), (23909, 597725, 22), (23909, 597725, 23)],
  Step.gap 597728 597757 199247 597741 [(119549, 597745, 1), (119549, 597745, 3)],
  Step.prime 597757, Step.prime 597781, Step.prime 597803, Step.prime 597827,
  Step.prime 597853, Step.prime 597869, Step.prime 597889, Step.prime 597901,
  Step.prime 597929,
  Step.gap 597938 597967 199313 597939 [(149489, 597956, 1), (149489, 597956, 2)],
  Step.prime 597967,
  Step.gap 597968 597997 298993 597986 [(85427, 597989, 3)],
  Step.prime 597997, Step.prime 598007,
  Step.gap 598020 598049 299017 598034 [(199343, 598029, 1)],
  Step.prime 598049, Step.prime 598057, Step.prime 598079, Step.prime 598099,
  Step.prime 598127, Step.prime 598151, Step.prime 598163, Step.prime 598189,
  Step.prime 598193, Step.prime 598219, Step.prime 598229,
  Step.gap 598232 598261 199417 598251 [(149563, 598252, 1), (149563, 598252, 2)],
  Step.prime 598261,
  Step.gap 598274 598303 299137 598274 [(199429, 598287, 1)],
  Step.prime 598303, Step.prime 598307, Step.prime 598333,
  Step.gap 598334 598363 299179 598358 [(199453, 598359, 1)],
  Step.prime 598363
]
private lemma cert_chunk13 : checkChunk 596737 chunk13 598363 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 598387, Step.prime 598399, Step.prime 598427, Step.prime 598447,
  Step.prime 598463, Step.prime 598489, Step.prime 598501,
  Step.gap 598508 598537 299261 598522 [(39901, 598515, 7)],
  Step.prime 598537, Step.prime 598541,
  Step.gap 598542 598571 299281 598562 [(199523, 598569, 1)],
  Step.prime 598571,
  Step.gap 598584 598613 85513 598591 [(20641, 598589, 4), (20641, 598589, 8), (20641, 598589, 12), (20641, 598589, 16), (20641, 598589, 20), (20641, 598589, 24)],
  Step.prime 598613,
  Step.gap 598614 598643 299317 598634 [(119723, 598615, 2)],
  Step.prime 598643, Step.prime 598669, Step.prime 598691, Step.prime 598711,
  Step.prime 598729,
  Step.gap 598748 598777 199583 598749 [(149689, 598756, 1), (149689, 598756, 2)],
  Step.prime 598777, Step.prime 598799, Step.prime 598817, Step.prime 598841,
  Step.prime 598867, Step.prime 598891, Step.prime 598903, Step.prime 598931,
  Step.prime 598933,
  Step.gap 598934 598963 299479 598958 [(54449, 598939, 5)],
  Step.prime 598963, Step.prime 598987, Step.prime 599009, Step.prime 599023,
  Step.gap 599040 599069 299521 599042 [(119809, 599045, 2)],
  Step.prime 599069, Step.prime 599087,
  Step.gap 599088 599117 199697 599091 [(74887, 599096, 2), (74887, 599096, 5)],
  Step.prime 599117, Step.prime 599143, Step.prime 599153,
  Step.gap 599162 599191 199721 599163 [(149791, 599164, 1), (149791, 599164, 2)],
  Step.prime 599191, Step.prime 599213, Step.prime 599231, Step.prime 599251,
  Step.prime 599273, Step.prime 599281, Step.prime 599309, Step.prime 599321,
  Step.prime 599341, Step.prime 599359, Step.prime 599387, Step.prime 599413,
  Step.prime 599429,
  Step.gap 599448 599477 199819 599457 [(119891, 599455, 1), (119891, 599455, 3)],
  Step.prime 599477, Step.prime 599491, Step.prime 599519, Step.prime 599537,
  Step.prime 599561,
  Step.gap 599562 599591 149893 599572 [(99929, 599574, 1), (39971, 599565, 7), (99929, 599574, 4)],
  Step.prime 599591, Step.prime 599611, Step.prime 599629, Step.prime 599657,
  Step.prime 599681, Step.prime 599701, Step.prime 599719, Step.prime 599741,
  Step.prime 599759, Step.prime 599783, Step.prime 599803, Step.prime 599831,
  Step.prime 599857, Step.prime 599869, Step.prime 599891, Step.prime 599899,
  Step.prime 599927, Step.prime 599941, Step.prime 599959, Step.prime 599983,
  Step.prime 600011
]
private lemma cert_chunk14 : checkChunk 598363 chunk14 600000 = true := by
  decide +kernel

private theorem erdos_677_m_575000_to_599999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 575000 ≤ m) (hm_hi : m < 600000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 576683
  · exact checkChunk_sound chunk0 575000 576683 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 578399
    · exact checkChunk_sound chunk1 576683 578399 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 580134
      · exact checkChunk_sound chunk2 578399 580134 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 581909
        · exact checkChunk_sound chunk3 580134 581909 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 583577
          · exact checkChunk_sound chunk4 581909 583577 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 585289
            · exact checkChunk_sound chunk5 583577 585289 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 586988
              · exact checkChunk_sound chunk6 585289 586988 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 588647
                · exact checkChunk_sound chunk7 586988 588647 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 590172
                  · exact checkChunk_sound chunk8 588647 590172 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 591791
                    · exact checkChunk_sound chunk9 590172 591791 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 593473
                      · exact checkChunk_sound chunk10 591791 593473 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 595123
                        · exact checkChunk_sound chunk11 593473 595123 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 596737
                          · exact checkChunk_sound chunk12 595123 596737 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 598363
                            · exact checkChunk_sound chunk13 596737 598363 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 598363 600000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_575000_to_599999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
