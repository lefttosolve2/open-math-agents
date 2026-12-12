import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [650000, 675000)` for all `29 <= k` using a 1256-step
prime-ladder and multi-witness gap certificate (1081 prime steps, 175 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 415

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 676000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 415) * (3 + 2 * 415) := by omega
    have hnodiv := noDivFrom_sound n 415 3 h (by omega) hbound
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
    decide (p2 < 676000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 676000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 676000) &&
    isPrimeFast pNext &&
    decide (p1 < 676000) && isPrimeFast p1 &&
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
  Step.prime 650017,
  Step.gap 650030 650059 325021 650042 [(216679, 650037, 1)],
  Step.prime 650059, Step.prime 650081, Step.prime 650107,
  Step.gap 650134 650179 130027 650135 [(1879, 650134, 69), (1879, 650134, 138), (1879, 650134, 207), (1879, 650134, 276)],
  Step.gap 650150 650179 325081 650162 [(216719, 650157, 1)],
  Step.prime 650179, Step.prime 650189, Step.prime 650213, Step.prime 650227,
  Step.gap 650232 650261 216751 650253 [(162563, 650252, 1), (162563, 650252, 2)],
  Step.prime 650261, Step.prime 650281, Step.prime 650291, Step.prime 650317,
  Step.prime 650329, Step.prime 650347, Step.prime 650359, Step.prime 650387,
  Step.prime 650413,
  Step.gap 650420 650449 325219 650438 [(130087, 650435, 2)],
  Step.prime 650449, Step.prime 650477, Step.prime 650483,
  Step.gap 650490 650519 325249 650498 [(130099, 650495, 2)],
  Step.prime 650519, Step.prime 650543, Step.prime 650567, Step.prime 650591,
  Step.prime 650609, Step.prime 650627,
  Step.gap 650640 650669 81331 650648 [(38273, 650641, 2), (38273, 650641, 4), (38273, 650641, 6), (38273, 650641, 8), (38273, 650641, 10), (38273, 650641, 12), (38273, 650641, 14)],
  Step.prime 650669,
  Step.gap 650672 650701 325349 650698 [(216899, 650697, 1)],
  Step.prime 650701,
  Step.gap 650726 650759 19139 650726 [(6257, 650728, 3), (6257, 650728, 6), (6257, 650728, 9), (6257, 650728, 12), (6257, 650728, 15), (6257, 650728, 18), (6257, 650728, 21), (6257, 650728, 24), (6257, 650728, 27), (6257, 650728, 30), (6257, 650728, 33), (6257, 650728, 36), (6257, 650728, 39), (6257, 650728, 42), (6257, 650728, 45), (6257, 650728, 48), (1249, 650729, 260), (6257, 650728, 55), (6257, 650728, 58), (6257, 650728, 61), (6257, 650728, 64), (6257, 650728, 67), (6257, 650728, 70), (6257, 650728, 73), (6257, 650728, 76), (6257, 650728, 79), (6257, 650728, 82), (6257, 650728, 85), (6257, 650728, 88), (6257, 650728, 91), (6257, 650728, 94), (6257, 650728, 97), (6257, 650728, 100)],
  Step.gap 650730 650759 216917 650751 [(162683, 650732, 1), (162683, 650732, 2)],
  Step.prime 650759, Step.prime 650779,
  Step.gap 650784 650813 81349 650792 [(34253, 650807, 2), (34253, 650807, 4), (34253, 650807, 7), (34253, 650807, 9), (34253, 650807, 11), (34253, 650807, 14), (34253, 650807, 16)],
  Step.prime 650813, Step.prime 650833, Step.prime 650861, Step.prime 650873,
  Step.gap 650882 650911 325447 650894 [(216967, 650901, 1)],
  Step.prime 650911, Step.prime 650933, Step.prime 650953, Step.prime 650971,
  Step.prime 650987,
  Step.gap 650988 651017 217003 651009 [(162751, 651004, 1), (162751, 651004, 2)],
  Step.prime 651017, Step.prime 651043, Step.prime 651071, Step.prime 651097,
  Step.prime 651109, Step.prime 651127, Step.prime 651143, Step.prime 651169,
  Step.prime 651193, Step.prime 651221, Step.prime 651247, Step.prime 651271,
  Step.prime 651293,
  Step.gap 651294 651323 162829 651316 [(130261, 651305, 1), (130261, 651305, 2), (130261, 651305, 3)],
  Step.prime 651323, Step.prime 651347, Step.prime 651361,
  Step.gap 651368 651397 325693 651386 [(93053, 651371, 3)],
  Step.prime 651397, Step.prime 651401,
  Step.gap 651408 651437 325709 651418 [(93059, 651413, 3)],
  Step.prime 651437, Step.prime 651461, Step.prime 651487, Step.prime 651509,
  Step.prime 651517,
  Step.gap 651542 651587 19163 651542 [(7489, 651543, 2), (7489, 651543, 5), (7489, 651543, 7), (7489, 651543, 10), (7489, 651543, 12), (7489, 651543, 15), (7489, 651543, 17), (7489, 651543, 20), (7489, 651543, 23), (7489, 651543, 25), (7489, 651543, 28), (7489, 651543, 30), (7489, 651543, 33), (7489, 651543, 35), (7489, 651543, 38), (7489, 651543, 40), (7489, 651543, 43), (7489, 651543, 46), (7489, 651543, 48), (7489, 651543, 51), (7489, 651543, 53), (7489, 651543, 56), (7489, 651543, 58), (7489, 651543, 61), (7489, 651543, 63), (7489, 651543, 66), (7489, 651543, 69), (7489, 651543, 71), (7489, 651543, 74), (7489, 651543, 76), (7489, 651543, 79), (7489, 651543, 81), (7489, 651543, 84)],
  Step.gap 651558 651587 325783 651566 [(59233, 651563, 5)],
  Step.prime 651587,
  Step.gap 651588 651617 325807 651614 [(217201, 651603, 1)],
  Step.prime 651617
]

private lemma cert_chunk0 : checkChunk 650000 chunk0 651617 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 651641, Step.prime 651667, Step.prime 651689, Step.prime 651697,
  Step.gap 651698 651727 325861 651722 [(217241, 651723, 1)],
  Step.prime 651727, Step.prime 651733,
  Step.gap 651738 651767 325877 651754 [(217253, 651759, 1)],
  Step.prime 651767, Step.prime 651793, Step.prime 651821, Step.prime 651841,
  Step.prime 651869, Step.prime 651881, Step.prime 651901, Step.prime 651913,
  Step.gap 651914 651943 325957 651914 [(217313, 651939, 1)],
  Step.prime 651943, Step.prime 651971, Step.prime 651997, Step.prime 652019,
  Step.prime 652039, Step.prime 652063, Step.prime 652087,
  Step.gap 652088 652117 326057 652114 [(217369, 652107, 1)],
  Step.prime 652117, Step.prime 652121,
  Step.gap 652124 652153 326063 652126 [(72461, 652149, 4)],
  Step.prime 652153,
  Step.gap 652160 652189 326087 652174 [(217387, 652161, 1)],
  Step.prime 652189, Step.prime 652217, Step.prime 652243, Step.prime 652261,
  Step.prime 652283, Step.prime 652291, Step.prime 652319, Step.prime 652343,
  Step.prime 652369, Step.prime 652381,
  Step.gap 652382 652411 326203 652406 [(217463, 652389, 1)],
  Step.prime 652411, Step.prime 652429, Step.prime 652453,
  Step.gap 652464 652493 217489 652467 [(163117, 652468, 1), (163117, 652468, 2)],
  Step.prime 652493, Step.prime 652507,
  Step.gap 652512 652541 326257 652514 [(72503, 652527, 4)],
  Step.prime 652541, Step.prime 652567, Step.prime 652591, Step.prime 652609,
  Step.prime 652627, Step.prime 652651, Step.prime 652667,
  Step.gap 652670 652699 217561 652683 [(163171, 652684, 1), (163171, 652684, 2)],
  Step.prime 652699, Step.prime 652727, Step.prime 652753, Step.prime 652759,
  Step.prime 652787, Step.prime 652811, Step.prime 652837, Step.prime 652853,
  Step.prime 652871,
  Step.gap 652874 652903 326449 652898 [(130579, 652895, 2)],
  Step.prime 652903, Step.prime 652931, Step.prime 652957, Step.prime 652969,
  Step.prime 652997, Step.prime 652999,
  Step.gap 653004 653033 326503 653006 [(93287, 653009, 3)],
  Step.prime 653033, Step.prime 653057, Step.prime 653083, Step.prime 653111,
  Step.prime 653117, Step.prime 653143, Step.prime 653153,
  Step.gap 653168 653197 217727 653181 [(81647, 653176, 2), (81647, 653176, 5)],
  Step.prime 653197, Step.prime 653209,
  Step.gap 653214 653243 326617 653234 [(217739, 653217, 1)]
]

private lemma cert_chunk1 : checkChunk 651617 chunk1 653214 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 653243, Step.prime 653267, Step.prime 653281,
  Step.gap 653282 653311 163327 653308 [(130657, 653285, 1), (130657, 653285, 2), (130657, 653285, 3)],
  Step.prime 653311, Step.prime 653339, Step.prime 653363,
  Step.gap 653389 653431 59399 653389 [(3821, 653391, 15), (3821, 653391, 31), (3821, 653391, 46), (3821, 653391, 62), (3821, 653391, 77), (3821, 653391, 93), (3821, 653391, 108), (3821, 653391, 124), (3821, 653391, 139), (3821, 653391, 155)],
  Step.gap 653402 653431 326707 653414 [(130681, 653405, 2)],
  Step.prime 653431,
  Step.gap 653432 653461 163363 653452 [(130687, 653435, 1), (130687, 653435, 2), (130687, 653435, 3)],
  Step.prime 653461, Step.prime 653473, Step.prime 653501, Step.prime 653519,
  Step.prime 653539, Step.prime 653563, Step.prime 653579, Step.prime 653593,
  Step.prime 653621, Step.prime 653647, Step.prime 653659, Step.prime 653687,
  Step.prime 653713,
  Step.gap 653714 653743 326869 653738 [(217909, 653727, 1)],
  Step.prime 653743, Step.prime 653761, Step.prime 653789, Step.prime 653801,
  Step.prime 653819, Step.prime 653831,
  Step.gap 653850 653879 59441 653851 [(32693, 653860, 1), (32693, 653860, 3), (32693, 653860, 5), (32693, 653860, 7), (32693, 653860, 9), (32693, 653860, 10), (32693, 653860, 12), (32693, 653860, 14), (32693, 653860, 16), (32693, 653860, 18)],
  Step.prime 653879, Step.prime 653903, Step.prime 653929, Step.prime 653951,
  Step.prime 653977, Step.prime 654001, Step.prime 654029, Step.prime 654053,
  Step.prime 654067, Step.prime 654089, Step.prime 654107, Step.prime 654127,
  Step.prime 654149, Step.prime 654169, Step.prime 654191, Step.prime 654209,
  Step.prime 654233, Step.prime 654257,
  Step.gap 654264 654293 327133 654266 [(50329, 654277, 6)],
  Step.prime 654293, Step.prime 654307, Step.prime 654323, Step.prime 654349,
  Step.prime 654371, Step.prime 654397, Step.prime 654421, Step.prime 654439,
  Step.gap 654462 654491 59497 654467 [(54539, 654468, 1), (54539, 654468, 2), (54539, 654468, 3), (54539, 654468, 4), (54539, 654468, 5), (54539, 654468, 6), (54539, 654468, 7), (54539, 654468, 8), (54539, 654468, 9), (54539, 654468, 10)],
  Step.prime 654491, Step.prime 654509, Step.prime 654529, Step.prime 654553,
  Step.prime 654571, Step.prime 654593, Step.prime 654613, Step.prime 654629,
  Step.gap 654642 654671 163661 654644 [(72739, 654651, 2), (72739, 654651, 4), (72739, 654651, 6)],
  Step.prime 654671, Step.prime 654697, Step.prime 654701, Step.prime 654727,
  Step.prime 654749, Step.prime 654767, Step.prime 654781, Step.prime 654803,
  Step.prime 654827, Step.prime 654853, Step.prime 654877, Step.prime 654889,
  Step.prime 654917, Step.prime 654943, Step.prime 654967
]

private lemma cert_chunk2 : checkChunk 653214 chunk2 654967 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 654991, Step.prime 655013, Step.prime 655037, Step.prime 655043,
  Step.prime 655069, Step.prime 655087, Step.prime 655111, Step.prime 655121,
  Step.gap 655128 655157 327571 655142 [(218381, 655143, 1)],
  Step.prime 655157, Step.prime 655181,
  Step.gap 655182 655211 327599 655198 [(218401, 655203, 1)],
  Step.prime 655211, Step.prime 655229, Step.prime 655243, Step.prime 655267,
  Step.prime 655289, Step.prime 655301,
  Step.gap 655302 655331 327661 655322 [(218437, 655311, 1)],
  Step.prime 655331, Step.prime 655357, Step.prime 655379, Step.prime 655399,
  Step.gap 655410 655439 327707 655414 [(50417, 655421, 6)],
  Step.prime 655439, Step.prime 655453, Step.prime 655471, Step.prime 655489,
  Step.prime 655517, Step.prime 655541, Step.prime 655561, Step.prime 655583,
  Step.prime 655601,
  Step.gap 655608 655637 327809 655618 [(21149, 655619, 15)],
  Step.prime 655637, Step.prime 655657,
  Step.gap 655658 655687 327839 655678 [(43711, 655665, 7)],
  Step.prime 655687, Step.prime 655693, Step.prime 655717, Step.prime 655727,
  Step.gap 655728 655757 327871 655742 [(218579, 655737, 1)],
  Step.prime 655757,
  Step.gap 655778 655807 327889 655778 [(93683, 655781, 3)],
  Step.prime 655807,
  Step.gap 655818 655847 327917 655834 [(218611, 655833, 1)],
  Step.prime 655847, Step.prime 655859, Step.prime 655883, Step.prime 655909,
  Step.prime 655927, Step.prime 655943, Step.prime 655961, Step.prime 655987,
  Step.gap 655994 656023 328007 656014 [(131203, 656015, 2)],
  Step.prime 656023, Step.prime 656039, Step.prime 656063, Step.prime 656077,
  Step.gap 656084 656113 328051 656102 [(131221, 656105, 2)],
  Step.prime 656113, Step.prime 656141, Step.prime 656153, Step.prime 656171,
  Step.gap 656192 656221 72911 656199 [(10253, 656192, 7), (10253, 656192, 14), (10253, 656192, 21), (10253, 656192, 28), (10253, 656192, 35), (10253, 656192, 42), (10253, 656192, 49), (10253, 656192, 56)],
  Step.prime 656221, Step.prime 656237, Step.prime 656263, Step.prime 656291,
  Step.prime 656311, Step.prime 656333, Step.prime 656347, Step.prime 656371,
  Step.prime 656389, Step.prime 656407, Step.prime 656429,
  Step.gap 656430 656459 218819 656457 [(164113, 656452, 1), (164113, 656452, 2)],
  Step.prime 656459, Step.prime 656483,
  Step.gap 656490 656519 328249 656498 [(218833, 656499, 1)],
  Step.prime 656519, Step.prime 656527,
  Step.gap 656532 656561 328277 656554 [(218849, 656547, 1)]
]

private lemma cert_chunk3 : checkChunk 654967 chunk3 656532 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 656561, Step.prime 656587, Step.prime 656609,
  Step.gap 656622 656651 72959 656631 [(59693, 656623, 1), (59693, 656623, 2), (59693, 656623, 3), (59693, 656623, 4), (59693, 656623, 6), (59693, 656623, 7), (59693, 656623, 8), (59693, 656623, 9)],
  Step.prime 656651, Step.prime 656671, Step.prime 656687, Step.prime 656707,
  Step.gap 656708 656737 328357 656714 [(43781, 656715, 7)],
  Step.prime 656737, Step.prime 656753, Step.prime 656771, Step.prime 656791,
  Step.prime 656819, Step.prime 656839,
  Step.gap 656862 656891 46919 656866 [(38639, 656863, 1), (38639, 656863, 2), (38639, 656863, 3), (38639, 656863, 4), (38639, 656863, 6), (38639, 656863, 7), (38639, 656863, 8), (38639, 656863, 9), (38639, 656863, 10), (38639, 656863, 12), (38639, 656863, 13), (38639, 656863, 14), (38639, 656863, 15)],
  Step.prime 656891, Step.prime 656917, Step.prime 656939, Step.prime 656959,
  Step.prime 656977, Step.prime 656993, Step.prime 657017, Step.prime 657029,
  Step.prime 657049, Step.prime 657071, Step.prime 657091, Step.prime 657113,
  Step.prime 657131,
  Step.gap 657158 657187 328579 657158 [(219053, 657159, 1)],
  Step.prime 657187, Step.prime 657197,
  Step.gap 657204 657233 219071 657213 [(131441, 657205, 1), (131441, 657205, 3)],
  Step.prime 657233, Step.prime 657257, Step.prime 657281, Step.prime 657299,
  Step.prime 657323, Step.prime 657347, Step.prime 657361, Step.prime 657383,
  Step.prime 657403, Step.prime 657431, Step.prime 657451, Step.prime 657473,
  Step.prime 657499, Step.prime 657523, Step.prime 657539, Step.prime 657557,
  Step.prime 657583, Step.prime 657607, Step.prime 657617,
  Step.gap 657620 657649 328813 657626 [(93949, 657643, 3)],
  Step.prime 657649, Step.prime 657661,
  Step.gap 657674 657703 328837 657674 [(50591, 657683, 6)],
  Step.prime 657703, Step.prime 657719, Step.prime 657743,
  Step.gap 657750 657779 328883 657766 [(219251, 657753, 1)],
  Step.prime 657779, Step.prime 657793, Step.prime 657809, Step.prime 657827,
  Step.prime 657841, Step.prime 657863,
  Step.gap 657864 657893 219293 657879 [(164471, 657884, 1), (164471, 657884, 2)],
  Step.prime 657893, Step.prime 657911, Step.prime 657931, Step.prime 657959,
  Step.prime 657983, Step.prime 658001,
  Step.gap 658014 658043 329009 658018 [(38707, 658019, 8)],
  Step.prime 658043, Step.prime 658069, Step.prime 658079,
  Step.gap 658082 658111 329053 658106 [(219361, 658083, 1)],
  Step.prime 658111, Step.prime 658139, Step.prime 658159, Step.prime 658187,
  Step.prime 658211, Step.prime 658219
]

private lemma cert_chunk4 : checkChunk 656532 chunk4 658219 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 658247, Step.prime 658261, Step.prime 658279, Step.prime 658303,
  Step.prime 658327, Step.prime 658351, Step.prime 658379, Step.prime 658403,
  Step.prime 658417, Step.prime 658433, Step.prime 658453, Step.prime 658477,
  Step.prime 658487, Step.prime 658507,
  Step.gap 658518 658547 329267 658534 [(131707, 658535, 2)],
  Step.prime 658547, Step.prime 658573, Step.prime 658601, Step.prime 658613,
  Step.prime 658639, Step.prime 658663, Step.prime 658681, Step.prime 658703,
  Step.gap 658722 658751 219577 658731 [(164683, 658732, 1), (164683, 658732, 2)],
  Step.prime 658751, Step.prime 658753,
  Step.gap 658754 658783 329387 658774 [(219587, 658761, 1)],
  Step.prime 658783, Step.prime 658807, Step.prime 658831, Step.prime 658841,
  Step.gap 658842 658871 329431 658862 [(219619, 658857, 1)],
  Step.prime 658871, Step.prime 658897, Step.prime 658919, Step.prime 658943,
  Step.prime 658969, Step.prime 658997, Step.prime 659023, Step.prime 659047,
  Step.prime 659069, Step.prime 659077, Step.prime 659101,
  Step.gap 659108 659137 329557 659114 [(219707, 659121, 1)],
  Step.prime 659137, Step.prime 659159, Step.prime 659177, Step.prime 659189,
  Step.gap 659192 659221 329603 659206 [(219731, 659193, 1)],
  Step.prime 659221, Step.prime 659237, Step.prime 659251, Step.prime 659279,
  Step.prime 659299, Step.prime 659327, Step.prime 659353, Step.prime 659371,
  Step.gap 659390 659419 219799 659397 [(50723, 659399, 4), (50723, 659399, 8)],
  Step.prime 659419, Step.prime 659437, Step.prime 659453, Step.prime 659473,
  Step.prime 659501, Step.prime 659521, Step.prime 659539, Step.prime 659563,
  Step.prime 659591, Step.prime 659611, Step.prime 659639, Step.prime 659657,
  Step.prime 659671, Step.prime 659693, Step.prime 659713, Step.prime 659741,
  Step.prime 659761, Step.prime 659783,
  Step.gap 659790 659819 329899 659798 [(219937, 659811, 1)],
  Step.prime 659819, Step.prime 659843, Step.prime 659863, Step.prime 659881,
  Step.prime 659899, Step.prime 659917, Step.prime 659941
]

private lemma cert_chunk5 : checkChunk 658219 chunk5 659941 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 659963, Step.prime 659983, Step.prime 660001, Step.prime 660029,
  Step.prime 660053, Step.prime 660073, Step.prime 660097, Step.prime 660119,
  Step.prime 660137, Step.prime 660157, Step.prime 660181, Step.prime 660199,
  Step.prime 660227, Step.prime 660251, Step.prime 660277, Step.prime 660299,
  Step.gap 660300 660329 165079 660316 [(110051, 660306, 1), (94331, 660317, 3), (110051, 660306, 4)],
  Step.prime 660329, Step.prime 660349, Step.prime 660377, Step.prime 660403,
  Step.prime 660409,
  Step.gap 660420 660449 330217 660434 [(220141, 660423, 1)],
  Step.prime 660449,
  Step.gap 660464 660493 330233 660466 [(38851, 660467, 8)],
  Step.prime 660493, Step.prime 660521, Step.prime 660547, Step.prime 660563,
  Step.prime 660589, Step.prime 660617, Step.prime 660643, Step.prime 660661,
  Step.prime 660683,
  Step.gap 660690 660719 330347 660694 [(22783, 660707, 14)],
  Step.prime 660719, Step.prime 660733, Step.prime 660757, Step.prime 660769,
  Step.prime 660791, Step.prime 660817, Step.prime 660833, Step.prime 660853,
  Step.gap 660858 660887 330439 660878 [(220291, 660873, 1)],
  Step.prime 660887, Step.prime 660901, Step.prime 660923, Step.prime 660949,
  Step.prime 660973, Step.prime 660983, Step.prime 661009, Step.prime 661027,
  Step.prime 661049, Step.prime 661061,
  Step.gap 661062 661091 220361 661083 [(94441, 661087, 2), (94441, 661087, 4)],
  Step.prime 661091, Step.prime 661117, Step.prime 661139,
  Step.gap 661154 661183 132233 661165 [(5851, 661163, 22), (5851, 661163, 45), (5851, 661163, 67), (5851, 661163, 90)],
  Step.prime 661183, Step.prime 661201, Step.prime 661217, Step.prime 661237,
  Step.prime 661259, Step.prime 661267,
  Step.gap 661292 661321 73477 661293 [(6961, 661295, 10), (6961, 661295, 21), (6961, 661295, 31), (6961, 661295, 42), (6961, 661295, 52), (6961, 661295, 63), (6961, 661295, 73), (6961, 661295, 84)],
  Step.prime 661321, Step.prime 661343, Step.prime 661361, Step.prime 661373,
  Step.prime 661393, Step.prime 661421, Step.prime 661439, Step.prime 661459,
  Step.prime 661483,
  Step.gap 661484 661513 330749 661498 [(132299, 661495, 2)],
  Step.prime 661513, Step.prime 661541, Step.prime 661553,
  Step.gap 661574 661603 330791 661582 [(8821, 661575, 37)],
  Step.prime 661603, Step.prime 661621,
  Step.gap 661634 661663 330823 661646 [(132329, 661645, 2)],
  Step.prime 661663
]

private lemma cert_chunk6 : checkChunk 659941 chunk6 661663 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 661679, Step.prime 661697, Step.prime 661721, Step.prime 661741,
  Step.prime 661769, Step.prime 661777,
  Step.gap 661794 661823 330899 661798 [(132361, 661805, 2)],
  Step.prime 661823, Step.prime 661849, Step.prime 661877, Step.prime 661897,
  Step.prime 661909, Step.prime 661931, Step.prime 661951, Step.prime 661961,
  Step.prime 661987, Step.prime 662003, Step.prime 662029, Step.prime 662047,
  Step.prime 662063, Step.prime 662083, Step.prime 662111,
  Step.gap 662112 662141 331063 662126 [(220709, 662127, 1)],
  Step.prime 662141, Step.prime 662149, Step.prime 662177, Step.prime 662203,
  Step.prime 662231, Step.prime 662251, Step.prime 662267, Step.prime 662287,
  Step.prime 662309, Step.prime 662327, Step.prime 662353, Step.prime 662369,
  Step.gap 662372 662401 220793 662379 [(82799, 662392, 2), (82799, 662392, 5)],
  Step.prime 662401, Step.prime 662407,
  Step.gap 662414 662443 331217 662434 [(220811, 662433, 1)],
  Step.prime 662443, Step.prime 662449, Step.prime 662477, Step.prime 662491,
  Step.prime 662513, Step.prime 662539, Step.prime 662567, Step.prime 662591,
  Step.prime 662617, Step.prime 662639, Step.prime 662657, Step.prime 662681,
  Step.prime 662693, Step.prime 662719, Step.prime 662743, Step.prime 662771,
  Step.prime 662797, Step.prime 662819, Step.prime 662843, Step.prime 662867,
  Step.gap 662868 662897 331447 662894 [(38993, 662881, 8)],
  Step.prime 662897, Step.prime 662917, Step.prime 662941, Step.prime 662957,
  Step.gap 662970 662999 331489 662978 [(60271, 662981, 5)],
  Step.prime 662999, Step.prime 663007, Step.prime 663031, Step.prime 663053,
  Step.prime 663071, Step.prime 663097,
  Step.gap 663098 663127 331553 663106 [(132623, 663115, 2)],
  Step.prime 663127, Step.prime 663149, Step.prime 663167, Step.prime 663191,
  Step.prime 663209,
  Step.gap 663210 663239 331613 663226 [(221077, 663231, 1)],
  Step.prime 663239, Step.prime 663263, Step.prime 663283, Step.prime 663301,
  Step.prime 663319
]

private lemma cert_chunk7 : checkChunk 661663 chunk7 663319 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 663331, Step.prime 663359, Step.prime 663371,
  Step.gap 663378 663407 331697 663394 [(132679, 663395, 2)],
  Step.prime 663407, Step.prime 663409, Step.prime 663437, Step.prime 663463,
  Step.gap 663488 663517 73721 663489 [(55291, 663492, 1), (55291, 663492, 2), (1543, 663490, 143), (55291, 663492, 5), (55291, 663492, 6), (1543, 663490, 286), (55291, 663492, 9), (55291, 663492, 10)],
  Step.prime 663517, Step.prime 663541, Step.prime 663569, Step.prime 663589,
  Step.prime 663601,
  Step.gap 663602 663631 331801 663602 [(221209, 663627, 1)],
  Step.prime 663631, Step.prime 663659, Step.prime 663683, Step.prime 663709,
  Step.prime 663737, Step.prime 663763, Step.prime 663787, Step.prime 663797,
  Step.prime 663823, Step.prime 663827, Step.prime 663853, Step.prime 663881,
  Step.prime 663907,
  Step.gap 663908 663937 331967 663934 [(221311, 663933, 1)],
  Step.prime 663937, Step.prime 663961, Step.prime 663983, Step.prime 664009,
  Step.prime 664019, Step.prime 664043, Step.prime 664067, Step.prime 664091,
  Step.prime 664117, Step.prime 664141, Step.prime 664151, Step.prime 664177,
  Step.prime 664199, Step.prime 664211,
  Step.gap 664214 664243 332117 664234 [(221413, 664239, 1)],
  Step.prime 664243, Step.prime 664271, Step.prime 664289,
  Step.gap 664290 664319 332159 664318 [(132863, 664315, 2)],
  Step.prime 664319, Step.prime 664331, Step.prime 664357, Step.prime 664381,
  Step.prime 664403, Step.prime 664427, Step.prime 664441, Step.prime 664459,
  Step.prime 664471,
  Step.gap 664478 664507 221497 664491 [(66449, 664490, 3), (66449, 664490, 6)],
  Step.prime 664507, Step.prime 664529, Step.prime 664549, Step.prime 664571,
  Step.prime 664597, Step.prime 664621, Step.prime 664633, Step.prime 664661,
  Step.prime 664687, Step.prime 664711, Step.prime 664739, Step.prime 664757,
  Step.prime 664777, Step.prime 664799,
  Step.gap 664814 664843 332411 664822 [(39107, 664819, 8)],
  Step.prime 664843, Step.prime 664849,
  Step.gap 664850 664879 221623 664869 [(166219, 664876, 1), (166219, 664876, 2)],
  Step.prime 664879, Step.prime 664891,
  Step.gap 664904 664933 110819 664914 [(66491, 664910, 1), (66491, 664910, 3), (28909, 664907, 11), (66491, 664910, 6), (66491, 664910, 8)],
  Step.prime 664933, Step.prime 664949, Step.prime 664973, Step.prime 664997,
  Step.prime 665017
]

private lemma cert_chunk8 : checkChunk 663319 chunk8 665017 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 665039, Step.prime 665053, Step.prime 665069, Step.prime 665089,
  Step.prime 665117, Step.prime 665141, Step.prime 665153, Step.prime 665179,
  Step.prime 665207, Step.prime 665233, Step.prime 665251, Step.prime 665279,
  Step.prime 665303, Step.prime 665311,
  Step.gap 665322 665351 66533 665330 [(15473, 665339, 4), (15473, 665339, 8), (15473, 665339, 12), (15473, 665339, 17), (15473, 665339, 21), (15473, 665339, 25), (15473, 665339, 30), (15473, 665339, 34), (15473, 665339, 38)],
  Step.prime 665351, Step.prime 665369, Step.prime 665387,
  Step.gap 665390 665419 332699 665398 [(221797, 665391, 1)],
  Step.prime 665419, Step.prime 665447,
  Step.gap 665450 665479 332729 665458 [(73939, 665451, 4)],
  Step.prime 665479, Step.prime 665507, Step.prime 665527, Step.prime 665549,
  Step.prime 665573, Step.prime 665591, Step.prime 665617, Step.prime 665633,
  Step.prime 665659, Step.prime 665677,
  Step.gap 665684 665713 332851 665702 [(4931, 665685, 67)],
  Step.prime 665713, Step.prime 665723, Step.prime 665747, Step.prime 665773,
  Step.prime 665801, Step.prime 665813,
  Step.gap 665814 665843 332921 665842 [(221941, 665823, 1)],
  Step.prime 665843, Step.prime 665857,
  Step.gap 665868 665897 221957 665871 [(166471, 665884, 1), (166471, 665884, 2)],
  Step.prime 665897, Step.prime 665923, Step.prime 665947, Step.prime 665953,
  Step.prime 665981, Step.prime 665993, Step.prime 666019, Step.prime 666041,
  Step.prime 666067, Step.prime 666091, Step.prime 666119, Step.prime 666143,
  Step.prime 666167, Step.prime 666191, Step.prime 666203, Step.prime 666229,
  Step.prime 666233,
  Step.gap 666240 666269 333131 666262 [(74027, 666243, 4)],
  Step.prime 666269, Step.prime 666277, Step.prime 666301, Step.prime 666329,
  Step.prime 666353,
  Step.gap 666374 666403 333187 666374 [(222127, 666381, 1)],
  Step.prime 666403, Step.prime 666431, Step.prime 666439, Step.prime 666467,
  Step.prime 666493, Step.prime 666511, Step.prime 666529, Step.prime 666557,
  Step.prime 666559,
  Step.gap 666570 666599 333287 666574 [(222193, 666579, 1)],
  Step.prime 666599, Step.prime 666607,
  Step.gap 666608 666637 166657 666628 [(133327, 666635, 1), (133327, 666635, 2), (133327, 666635, 3)],
  Step.prime 666637, Step.prime 666649, Step.prime 666671, Step.prime 666697
]

private lemma cert_chunk9 : checkChunk 665017 chunk9 666697 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 666707, Step.prime 666733, Step.prime 666751, Step.prime 666773,
  Step.gap 666782 666811 333397 666794 [(95257, 666799, 3)],
  Step.prime 666811, Step.prime 666829, Step.prime 666857, Step.prime 666871,
  Step.prime 666889, Step.prime 666901, Step.prime 666929, Step.prime 666937,
  Step.prime 666959, Step.prime 666983, Step.prime 666989, Step.prime 667013,
  Step.prime 667021,
  Step.gap 667047 667081 222349 667047 [(2791, 667049, 79), (2791, 667049, 159)],
  Step.gap 667052 667081 333533 667066 [(39239, 667063, 8)],
  Step.prime 667081, Step.prime 667103, Step.prime 667129, Step.prime 667141,
  Step.gap 667142 667171 333581 667162 [(222389, 667167, 1)],
  Step.prime 667171, Step.prime 667181,
  Step.gap 667182 667211 222403 667209 [(166799, 667196, 1), (166799, 667196, 2)],
  Step.prime 667211, Step.prime 667229, Step.prime 667243,
  Step.gap 667244 667273 333631 667262 [(222419, 667257, 1)],
  Step.prime 667273, Step.prime 667283, Step.prime 667309, Step.prime 667333,
  Step.prime 667361, Step.prime 667379,
  Step.gap 667388 667417 333701 667402 [(133481, 667405, 2)],
  Step.prime 667417, Step.prime 667441, Step.prime 667463, Step.prime 667487,
  Step.prime 667507, Step.prime 667531, Step.prime 667559, Step.prime 667577,
  Step.gap 667602 667631 333803 667606 [(44507, 667605, 7)],
  Step.prime 667631, Step.prime 667657, Step.prime 667673, Step.prime 667699,
  Step.prime 667727, Step.prime 667753, Step.prime 667781, Step.prime 667801,
  Step.prime 667829, Step.prime 667837, Step.prime 667861, Step.prime 667883,
  Step.prime 667903, Step.prime 667921, Step.prime 667949, Step.prime 667963,
  Step.prime 667991, Step.prime 668009, Step.prime 668033, Step.prime 668051,
  Step.prime 668069, Step.prime 668093, Step.prime 668111,
  Step.gap 668112 668141 334069 668138 [(222713, 668139, 1)],
  Step.prime 668141, Step.prime 668159, Step.prime 668179, Step.prime 668203,
  Step.prime 668221, Step.prime 668243,
  Step.gap 668244 668273 334133 668266 [(133649, 668245, 2)],
  Step.prime 668273,
  Step.gap 668274 668303 167071 668284 [(133657, 668285, 1), (133657, 668285, 2), (133657, 668285, 3)],
  Step.prime 668303,
  Step.gap 668318 668347 222773 668319 [(167081, 668324, 1), (167081, 668324, 2)],
  Step.prime 668347
]

private lemma cert_chunk10 : checkChunk 666697 chunk10 668347 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.gap 668374 668407 47741 668374 [(9283, 668376, 5), (9283, 668376, 10), (9283, 668376, 15), (9283, 668376, 20), (9283, 668376, 25), (9283, 668376, 30), (5347, 668375, 62), (9283, 668376, 41), (9283, 668376, 46), (9283, 668376, 51), (9283, 668376, 56), (9283, 668376, 61), (9283, 668376, 66)],
  Step.gap 668378 668407 334199 668398 [(222799, 668397, 1)],
  Step.prime 668407, Step.prime 668417,
  Step.gap 668442 668471 44563 668445 [(23873, 668444, 1), (23873, 668444, 3), (23873, 668444, 5), (23873, 668444, 7), (23873, 668444, 9), (23873, 668444, 11), (23873, 668444, 13), (23873, 668444, 14), (23873, 668444, 16), (23873, 668444, 18), (23873, 668444, 20), (23873, 668444, 22), (23873, 668444, 24), (23873, 668444, 26)],
  Step.prime 668471,
  Step.gap 668480 668509 334247 668494 [(133697, 668485, 2)],
  Step.prime 668509, Step.prime 668533, Step.prime 668543, Step.prime 668567,
  Step.prime 668581, Step.prime 668609, Step.prime 668623,
  Step.gap 668642 668671 222883 668649 [(25717, 668642, 8), (25717, 668642, 17)],
  Step.prime 668671, Step.prime 668699, Step.prime 668719, Step.prime 668747,
  Step.prime 668761,
  Step.gap 668762 668791 334393 668786 [(95539, 668773, 3)],
  Step.prime 668791, Step.prime 668813, Step.prime 668821,
  Step.gap 668822 668851 334423 668846 [(222947, 668841, 1)],
  Step.prime 668851, Step.prime 668879, Step.prime 668903, Step.prime 668929,
  Step.prime 668947, Step.prime 668963, Step.prime 668989, Step.prime 668999,
  Step.prime 669023, Step.prime 669049, Step.prime 669077, Step.prime 669091,
  Step.prime 669113, Step.prime 669133,
  Step.gap 669138 669167 223051 669153 [(133831, 669155, 1), (133831, 669155, 3)],
  Step.prime 669167, Step.prime 669181,
  Step.gap 669208 669241 22307 669210 [(3637, 669208, 6), (3637, 669208, 12), (3637, 669208, 18), (3637, 669208, 24), (3637, 669208, 30), (3637, 669208, 36), (3637, 669208, 42), (3637, 669208, 49), (3637, 669208, 55), (3637, 669208, 61), (3637, 669208, 67), (3637, 669208, 73), (3637, 669208, 79), (3637, 669208, 85), (197, 669209, 1698), (3637, 669208, 98), (3637, 669208, 104), (3637, 669208, 110), (3637, 669208, 116), (3637, 669208, 122), (3637, 669208, 128), (3637, 669208, 134), (3637, 669208, 141), (3637, 669208, 147), (3637, 669208, 153), (3637, 669208, 159), (3637, 669208, 165), (3637, 669208, 171), (3637, 669208, 177)],
  Step.gap 669212 669241 167309 669236 [(133843, 669215, 1), (133843, 669215, 2), (133843, 669215, 3)],
  Step.prime 669241, Step.prime 669247, Step.prime 669271, Step.prime 669289,
  Step.prime 669311, Step.prime 669329,
  Step.gap 669330 669359 334667 669334 [(95621, 669347, 3)],
  Step.prime 669359, Step.prime 669379, Step.prime 669401, Step.prime 669419,
  Step.prime 669437, Step.prime 669463, Step.prime 669481,
  Step.gap 669498 669527 334753 669506 [(10627, 669501, 31)],
  Step.prime 669527, Step.prime 669551, Step.prime 669577,
  Step.gap 669578 669607 334793 669586 [(133919, 669595, 2)],
  Step.prime 669607, Step.prime 669611, Step.prime 669637, Step.prime 669661,
  Step.prime 669689, Step.prime 669707, Step.prime 669733,
  Step.gap 669734 669763 334877 669754 [(223253, 669759, 1)],
  Step.prime 669763, Step.prime 669791,
  Step.gap 669810 669839 223273 669819 [(133963, 669815, 1), (133963, 669815, 3)],
  Step.prime 669839, Step.prime 669863, Step.prime 669887, Step.prime 669913,
  Step.prime 669937, Step.prime 669947, Step.prime 669971, Step.prime 669989,
  Step.prime 670001
]

private lemma cert_chunk11 : checkChunk 668347 chunk11 670001 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.gap 670002 670031 335009 670018 [(223339, 670017, 1)],
  Step.prime 670031, Step.prime 670051,
  Step.gap 670068 670097 74453 670077 [(35267, 670073, 2), (35267, 670073, 4), (35267, 670073, 6), (35267, 670073, 8), (35267, 670073, 10), (35267, 670073, 12), (35267, 670073, 14), (35267, 670073, 16)],
  Step.prime 670097, Step.prime 670099,
  Step.gap 670100 670129 335057 670114 [(223367, 670101, 1)],
  Step.prime 670129, Step.prime 670147,
  Step.gap 670148 670177 335081 670162 [(134033, 670165, 2)],
  Step.prime 670177, Step.prime 670199, Step.prime 670223, Step.prime 670249,
  Step.prime 670261, Step.prime 670279, Step.prime 670303, Step.prime 670321,
  Step.prime 670349, Step.prime 670363, Step.prime 670379, Step.prime 670399,
  Step.prime 670409,
  Step.gap 670418 670447 335213 670426 [(134087, 670435, 2)],
  Step.prime 670447, Step.prime 670471, Step.prime 670493, Step.prime 670517,
  Step.prime 670543, Step.prime 670559, Step.prime 670583, Step.prime 670597,
  Step.prime 670619, Step.prime 670639,
  Step.gap 670640 670669 335323 670646 [(223549, 670647, 1)],
  Step.prime 670669, Step.prime 670693, Step.prime 670711, Step.prime 670739,
  Step.prime 670763, Step.prime 670781,
  Step.gap 670782 670811 134161 670805 [(111799, 670794, 1), (111799, 670794, 2), (111799, 670794, 3), (111799, 670794, 4)],
  Step.prime 670811, Step.prime 670823, Step.prime 670849, Step.prime 670877,
  Step.prime 670903, Step.prime 670931, Step.prime 670951, Step.prime 670963,
  Step.prime 670991, Step.prime 671017, Step.prime 671039, Step.prime 671063,
  Step.prime 671087, Step.prime 671093,
  Step.gap 671094 671123 335557 671114 [(134219, 671095, 2)],
  Step.prime 671123, Step.prime 671141, Step.prime 671161, Step.prime 671189,
  Step.prime 671201, Step.prime 671219, Step.prime 671233, Step.prime 671261,
  Step.prime 671287, Step.prime 671303, Step.prime 671323, Step.prime 671339,
  Step.prime 671357, Step.prime 671383, Step.prime 671401, Step.prime 671417,
  Step.prime 671443, Step.prime 671471, Step.prime 671477, Step.prime 671501,
  Step.prime 671519, Step.prime 671537, Step.prime 671557, Step.prime 671581,
  Step.prime 671609, Step.prime 671633, Step.prime 671651
]

private lemma cert_chunk12 : checkChunk 670001 chunk12 671651 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 671652 671681 335833 671666 [(134333, 671665, 2)],
  Step.prime 671681, Step.prime 671701, Step.prime 671729, Step.prime 671753,
  Step.prime 671779, Step.prime 671791,
  Step.gap 671802 671831 223939 671817 [(167953, 671812, 1), (167953, 671812, 2)],
  Step.prime 671831, Step.prime 671851,
  Step.gap 671858 671887 111977 671862 [(83983, 671864, 1), (83983, 671864, 2), (74653, 671877, 4), (83983, 671864, 5), (83983, 671864, 6)],
  Step.prime 671887, Step.prime 671911, Step.prime 671939, Step.prime 671947,
  Step.prime 671971, Step.prime 671999, Step.prime 672019, Step.prime 672043,
  Step.prime 672059, Step.prime 672079, Step.prime 672107, Step.prime 672131,
  Step.prime 672151, Step.prime 672169, Step.prime 672193, Step.prime 672209,
  Step.prime 672229, Step.prime 672251, Step.prime 672271, Step.prime 672293,
  Step.prime 672317, Step.prime 672341, Step.prime 672349, Step.prime 672377,
  Step.prime 672379,
  Step.gap 672406 672439 48029 672406 [(1873, 672407, 25), (1873, 672407, 51), (1873, 672407, 76), (1873, 672407, 102), (1873, 672407, 128), (1873, 672407, 153), (1873, 672407, 179), (1873, 672407, 205), (1873, 672407, 230), (1873, 672407, 256), (1873, 672407, 282), (1873, 672407, 307), (1873, 672407, 333)],
  Step.gap 672410 672439 336211 672422 [(96059, 672413, 3)],
  Step.prime 672439, Step.prime 672443,
  Step.gap 672444 672473 336227 672454 [(224153, 672459, 1)],
  Step.prime 672473, Step.prime 672499, Step.prime 672521,
  Step.gap 672528 672557 224177 672531 [(134507, 672535, 1), (134507, 672535, 3)],
  Step.prime 672557, Step.prime 672577, Step.prime 672593,
  Step.gap 672600 672629 336307 672614 [(224201, 672603, 1)],
  Step.prime 672629, Step.prime 672653, Step.prime 672667,
  Step.gap 672674 672703 96097 672679 [(61153, 672683, 1), (61153, 672683, 3), (61153, 672683, 4), (61153, 672683, 6), (61153, 672683, 7), (61153, 672683, 9)],
  Step.prime 672703,
  Step.gap 672714 672743 336361 672722 [(224239, 672717, 1)],
  Step.prime 672743, Step.prime 672767, Step.prime 672787, Step.prime 672811,
  Step.prime 672827,
  Step.gap 672834 672863 336419 672838 [(74761, 672849, 4)],
  Step.prime 672863, Step.prime 672883, Step.prime 672901, Step.prime 672913,
  Step.prime 672937, Step.prime 672953, Step.prime 672977, Step.prime 672983,
  Step.gap 672990 673019 336503 673006 [(74779, 673011, 4)],
  Step.prime 673019, Step.prime 673039, Step.prime 673063, Step.prime 673091,
  Step.prime 673117, Step.prime 673129, Step.prime 673157,
  Step.gap 673164 673193 336593 673186 [(96167, 673169, 3)],
  Step.prime 673193, Step.prime 673207, Step.prime 673223, Step.prime 673247,
  Step.prime 673273, Step.prime 673297
]

private lemma cert_chunk13 : checkChunk 671651 chunk13 673297 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 673313, Step.prime 673339, Step.prime 673349,
  Step.gap 673352 673381 336689 673378 [(51797, 673361, 6)],
  Step.prime 673381, Step.prime 673403, Step.prime 673429, Step.prime 673457,
  Step.prime 673469, Step.prime 673487, Step.prime 673513, Step.prime 673529,
  Step.prime 673553, Step.prime 673579,
  Step.gap 673580 673609 336803 673606 [(224527, 673581, 1)],
  Step.prime 673609, Step.prime 673637, Step.prime 673649, Step.prime 673669,
  Step.gap 673694 673747 48121 673694 [(2389, 673698, 20), (2389, 673698, 40), (2389, 673698, 60), (2389, 673698, 80), (2389, 673698, 100), (2389, 673698, 120), (1759, 673697, 191), (2389, 673698, 161), (2389, 673698, 181), (2389, 673698, 201), (2389, 673698, 221), (2389, 673698, 241), (2389, 673698, 261)],
  Step.gap 673718 673747 16843 673720 [(5347, 673722, 3), (5347, 673722, 6), (5347, 673722, 9), (5347, 673722, 12), (5347, 673722, 15), (5347, 673722, 18), (5347, 673722, 22), (5347, 673722, 25), (5347, 673722, 28), (5347, 673722, 31), (5347, 673722, 34), (5347, 673722, 37), (5347, 673722, 40), (5347, 673722, 44), (5347, 673722, 47), (5347, 673722, 50), (5347, 673722, 53), (5347, 673722, 56), (5347, 673722, 59), (3163, 673719, 106), (5347, 673722, 66), (5347, 673722, 69), (5347, 673722, 72), (5347, 673722, 75), (5347, 673722, 78), (5347, 673722, 81), (5347, 673722, 85), (5347, 673722, 88), (5347, 673722, 91), (5347, 673722, 94), (5347, 673722, 97), (5347, 673722, 100), (5347, 673722, 103), (5347, 673722, 107), (5347, 673722, 110), (5347, 673722, 113), (5347, 673722, 116), (5347, 673722, 119), (5347, 673722, 122)],
  Step.prime 673747, Step.prime 673769, Step.prime 673793, Step.prime 673817,
  Step.prime 673837,
  Step.gap 673850 673879 336929 673858 [(224617, 673851, 1)],
  Step.prime 673879, Step.prime 673891,
  Step.gap 673892 673921 224633 673899 [(84239, 673912, 2), (84239, 673912, 5)],
  Step.prime 673921, Step.prime 673943, Step.prime 673961, Step.prime 673979,
  Step.prime 673991, Step.prime 674017,
  Step.gap 674028 674057 337021 674042 [(224677, 674031, 1)],
  Step.prime 674057, Step.prime 674083, Step.prime 674099, Step.prime 674123,
  Step.prime 674131, Step.prime 674159, Step.prime 674183, Step.prime 674189,
  Step.gap 674198 674227 224737 674211 [(67421, 674210, 3), (67421, 674210, 6)],
  Step.prime 674227, Step.prime 674249, Step.prime 674273, Step.prime 674299,
  Step.prime 674321, Step.prime 674347, Step.prime 674371, Step.prime 674393,
  Step.prime 674419, Step.prime 674431, Step.prime 674449, Step.prime 674461,
  Step.prime 674483, Step.prime 674501,
  Step.gap 674504 674533 337261 674522 [(29327, 674521, 11)],
  Step.prime 674533, Step.prime 674551, Step.prime 674563,
  Step.gap 674574 674603 337291 674582 [(224863, 674589, 1)],
  Step.prime 674603,
  Step.gap 674618 674647 337313 674626 [(74959, 674631, 4)],
  Step.prime 674647, Step.prime 674669, Step.prime 674693, Step.prime 674719,
  Step.prime 674741, Step.prime 674767, Step.prime 674789, Step.prime 674813,
  Step.prime 674837, Step.prime 674857, Step.prime 674879, Step.prime 674903,
  Step.prime 674929, Step.prime 674957, Step.prime 674977, Step.prime 674987,
  Step.gap 675000 675029 112501 675006 [(84377, 675016, 1), (84377, 675016, 2), (35527, 675013, 9), (84377, 675016, 5), (84377, 675016, 6)]
]

private lemma cert_chunk14 : checkChunk 673297 chunk14 675000 = true := by
  decide +kernel

private lemma erdos_677_m_650000_to_674999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 650000 ≤ m → m < 675000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 651617
  · exact checkChunk_sound chunk0 650000 651617 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 653214
    · exact checkChunk_sound chunk1 651617 653214 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 654967
      · exact checkChunk_sound chunk2 653214 654967 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 656532
        · exact checkChunk_sound chunk3 654967 656532 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 658219
          · exact checkChunk_sound chunk4 656532 658219 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 659941
            · exact checkChunk_sound chunk5 658219 659941 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 661663
              · exact checkChunk_sound chunk6 659941 661663 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 663319
                · exact checkChunk_sound chunk7 661663 663319 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 665017
                  · exact checkChunk_sound chunk8 663319 665017 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 666697
                    · exact checkChunk_sound chunk9 665017 666697 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 668347
                      · exact checkChunk_sound chunk10 666697 668347 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 670001
                        · exact checkChunk_sound chunk11 668347 670001 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 671651
                          · exact checkChunk_sound chunk12 670001 671651 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 673297
                            · exact checkChunk_sound chunk13 671651 673297 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 673297 675000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_650000_to_674999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
