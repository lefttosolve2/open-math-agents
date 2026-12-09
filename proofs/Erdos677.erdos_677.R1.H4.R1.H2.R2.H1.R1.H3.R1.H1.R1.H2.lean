import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H2`.
Covers `m in [600, 1200)` for all `7 <= k <= 16` using a 119-step
prime-power ladder and multi-witness gap certificate (76 prime-power steps,
43 gap windows, 4 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H2_Proof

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

private lemma primePow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ^ e ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ^ e ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have he_le : e ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hdvd
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hpy : p ^ e ∣ y :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr
        (by rw [← hy_eq]; exact he_le)
    exact ⟨y, hy_mem, hpy⟩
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
  else noDivFrom n 3 18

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 1300) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 18) * (3 + 2 * 18) := by omega
    have hnodiv := noDivFrom_sound n 18 3 h (by omega) hbound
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
  | pow (b p e : ℕ)
  | gap (b pNext eNext p1 e1 a1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ))

private def stepEnd : Step → ℕ
  | Step.pow b _ _ => b
  | Step.gap b _ _ _ _ _ _ => b

private def checkWitnesses (a b D pe1 : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | c, [] => decide (b ≤ c * pe1)
  | c, (p2, e2, a2, q) :: rest =>
    decide (p2 < 1300) && isPrimeFast p2 &&
    decide (b ≤ a2) && decide (a2 ≤ a + 7) &&
    decide (a2 % (p2 ^ e2) = 0) &&
    decide (q * (p2 ^ e2) + D ≤ c * pe1) &&
    decide (c * pe1 + D ≤ (q + 1) * (p2 ^ e2)) &&
    checkWitnesses a b D pe1 (c + 1) rest

private lemma checkWitnesses_sound {a b D pe1 m n k c1 : ℕ} :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ),
      checkWitnesses a b D pe1 c ws = true →
      c ≤ c1 →
      7 ≤ k → n + k ≤ m → a ≤ m → m < b → k ≤ D →
      Finset.lcmInterval m k = Finset.lcmInterval n k →
      n < c1 * pe1 → c1 * pe1 ≤ n + k → False
  | [], c, h, hc_le, _, hm, _, hmb, _, _, _, hc1_hi => by
    simp only [checkWitnesses, decide_eq_true_eq] at h
    have hmul : c * pe1 ≤ c1 * pe1 := Nat.mul_le_mul_right pe1 hc_le
    omega
  | (p2, e2, a2, q) :: rest, c, h, hc_le, hk7, hm, ham, hmb, hkD, heq, hc1_lo, hc1_hi => by
    simp only [checkWitnesses, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨hp2_lt, hp2_b, ha2_lo, ha2_hi, hdvd2, hq_lo, hq_hi, hrest⟩
    by_cases hceq : c1 = c
    · subst hceq
      have hp2 : p2.Prime := isPrimeFast_sound hp2_lt hp2_b
      have ha2_mem : a2 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp2_dvd : p2 ^ e2 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (primePow_dvd_lcmInterval_iff (by omega) hp2).mpr
          ⟨a2, ha2_mem, Nat.dvd_of_mod_eq_zero hdvd2⟩
      obtain ⟨y2, hy2_mem, hp2_y2⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp2).mp hp2_dvd
      have hy2_bounds : n < y2 ∧ y2 ≤ n + k := Finset.mem_Ioc.mp hy2_mem
      rcases hp2_y2 with ⟨c2, hc2⟩
      have hle_q : c2 ≤ q := by
        by_contra hgt
        have h1 : (q + 1) * (p2 ^ e2) ≤ (p2 ^ e2) * c2 := by
          calc (q + 1) * (p2 ^ e2) = (p2 ^ e2) * (q + 1) := Nat.mul_comm (q + 1) (p2 ^ e2)
            _ ≤ (p2 ^ e2) * c2 := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
        omega
      have hgt_q : q < c2 := by
        by_contra hle
        have h1 : (p2 ^ e2) * c2 ≤ q * (p2 ^ e2) := by
          calc (p2 ^ e2) * c2 ≤ (p2 ^ e2) * q := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
            _ = q * (p2 ^ e2) := Nat.mul_comm (p2 ^ e2) q
        omega
      omega
    · exact checkWitnesses_sound rest (c + 1) hrest (by omega)
        hk7 hm ham hmb hkD heq hc1_lo hc1_hi

private def checkStep (a : ℕ) : Step → Bool
  | Step.pow b p e =>
    decide (a < b) && decide (b ≤ a + 7) &&
    decide (p < 1300) && isPrimeFast p &&
    decide (p ^ e = b)
  | Step.gap b pNext eNext p1 e1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext ^ eNext) &&
    decide (pNext < 1300) && isPrimeFast pNext &&
    decide (p1 < 1300) && isPrimeFast p1 &&
    decide (b ≤ a1) && decide (a1 ≤ a + 7) && decide (a1 % (p1 ^ e1) = 0) &&
    checkWitnesses a b (min (pNext ^ eNext - a - 1) 16) (p1 ^ e1) 1 ws

private lemma checkStep_sound {a m n k : ℕ} {s : Step}
    (h : checkStep a s = true)
    (hk7 : 7 ≤ k) (hk16 : k ≤ 16) (hm : n + k ≤ m) (ham : a ≤ m) (hmb : m < stepEnd s) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  cases s with
  | pow b p e =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hb_k, hp_lt, hp_b, hpeq⟩
    have hp : p.Prime := isPrimeFast_sound hp_lt hp_b
    intro heq
    have hb_mem : b ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmb, by omega⟩
    have hpe_dvd_m : p ^ e ∣ Finset.lcmInterval m k :=
      (primePow_dvd_lcmInterval_iff (by omega) hp).mpr ⟨b, hb_mem, hpeq ▸ dvd_refl b⟩
    have hpe_dvd_n : p ^ e ∣ Finset.lcmInterval n k := heq ▸ hpe_dvd_m
    obtain ⟨y, hy_mem, hpy⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp).mp hpe_dvd_n
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hy_bounds : n < y ∧ y ≤ n + k := Finset.mem_Ioc.mp hy_mem
    have hle : p ^ e ≤ y := Nat.le_of_dvd hy_pos hpy
    omega
  | gap b pNext eNext p1 e1 a1 ws =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hbp, hpNext_lt, hpNext_b, hp1_lt, hp1_b, ha1_lo, ha1_hi, hdvd1, hws⟩
    have hpNext : pNext.Prime := isPrimeFast_sound hpNext_lt hpNext_b
    intro heq
    by_cases hpk : pNext ^ eNext ≤ m + k
    · have hq_mem : pNext ^ eNext ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, hpk⟩
      have hq_dvd_m : pNext ^ eNext ∣ Finset.lcmInterval m k :=
        (primePow_dvd_lcmInterval_iff (by omega) hpNext).mpr
          ⟨pNext ^ eNext, hq_mem, dvd_refl (pNext ^ eNext)⟩
      have hq_dvd_n : pNext ^ eNext ∣ Finset.lcmInterval n k := heq ▸ hq_dvd_m
      obtain ⟨y, hy_mem, hpy⟩ := (primePow_dvd_lcmInterval_iff (by omega) hpNext).mp hq_dvd_n
      have hy_pos : 0 < y := mem_Ioc_pos hy_mem
      have hy_bounds : n < y ∧ y ≤ n + k := Finset.mem_Ioc.mp hy_mem
      have hle : pNext ^ eNext ≤ y := Nat.le_of_dvd hy_pos hpy
      omega
    · have hp1 : p1.Prime := isPrimeFast_sound hp1_lt hp1_b
      have ha1_mem : a1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp1_dvd : p1 ^ e1 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (primePow_dvd_lcmInterval_iff (by omega) hp1).mpr
          ⟨a1, ha1_mem, Nat.dvd_of_mod_eq_zero hdvd1⟩
      obtain ⟨y1, hy1_mem, hp1_y1⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp1).mp hp1_dvd
      have hy1_bounds : n < y1 ∧ y1 ≤ n + k := Finset.mem_Ioc.mp hy1_mem
      rcases hp1_y1 with ⟨c1, hc1⟩
      have hc1_pos : 1 ≤ c1 := by
        by_contra hc0
        have h0 : c1 = 0 := by omega
        subst h0
        simp at hc1
        omega
      have hc1_lo : n < c1 * (p1 ^ e1) := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.1
      have hc1_hi : c1 * (p1 ^ e1) ≤ n + k := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.2
      exact checkWitnesses_sound ws 1 hws hc1_pos hk7 hm ham hmb
        (Nat.le_min.mpr ⟨by omega, hk16⟩) heq hc1_lo hc1_hi

private def checkChunk : ℕ → List Step → ℕ → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, s :: rest, target => checkStep cur s && checkChunk (stepEnd s) rest target

private lemma checkChunk_sound :
    ∀ (xs : List Step) (cur target : ℕ),
      checkChunk cur xs target = true →
      ∀ (m n k : ℕ),
        7 ≤ k → k ≤ 16 → n + k ≤ m → cur ≤ m → m < target →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, _, hcur, htarget => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | s :: rest, cur, target, h, m, n, k, hk7, hk16, hm, hcur, htarget => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < stepEnd s
    · exact checkStep_sound h.1 hk7 hk16 hm hcur hmb
    · exact checkChunk_sound rest (stepEnd s) target h.2 m n k hk7 hk16 hm (by omega) htarget

private def chunk0 : List Step := [
  Step.pow 607 607 1, Step.pow 613 613 1, Step.pow 619 619 1, Step.pow 625 5 4,
  Step.pow 631 631 1,
  Step.gap 635 641 1 127 1 635 [(53, 1, 636, 2), (53, 1, 636, 4), (53, 1, 636, 7), (53, 1, 636, 9)],
  Step.pow 641 641 1, Step.pow 647 647 1, Step.pow 653 653 1, Step.pow 659 659 1,
  Step.pow 661 661 1,
  Step.gap 662 673 1 331 1 662 [(29, 1, 667, 11)],
  Step.gap 668 673 1 223 1 669 [(167, 1, 668, 1), (167, 1, 668, 2)],
  Step.pow 673 673 1, Step.pow 677 677 1, Step.pow 683 683 1,
  Step.gap 688 691 1 43 1 688 [(53, 1, 689, 0), (53, 1, 689, 1), (53, 1, 689, 2), (53, 1, 689, 3), (23, 1, 690, 9), (53, 1, 689, 4), (53, 1, 689, 5), (53, 1, 689, 6), (53, 1, 689, 7), (23, 1, 690, 18), (23, 1, 690, 20), (53, 1, 689, 9), (53, 1, 689, 10), (53, 1, 689, 11), (53, 1, 689, 12)],
  Step.pow 691 691 1,
  Step.gap 697 701 1 349 1 698 [(41, 1, 697, 8)],
  Step.pow 701 701 1,
  Step.gap 707 709 1 101 1 707 [(59, 1, 708, 1), (59, 1, 708, 3), (59, 1, 708, 5), (59, 1, 708, 6), (59, 1, 708, 8), (59, 1, 708, 10)],
  Step.pow 709 709 1,
  Step.gap 711 719 1 179 1 716 [(79, 1, 711, 2), (79, 1, 711, 4), (79, 1, 711, 6)],
  Step.gap 717 719 1 359 1 718 [(239, 1, 717, 1)],
  Step.pow 719 719 1,
  Step.gap 722 727 1 19 2 722 [(241, 1, 723, 1)],
  Step.pow 729 3 6, Step.pow 733 733 1, Step.pow 739 739 1, Step.pow 743 743 1,
  Step.gap 749 751 1 5 3 750 [(107, 1, 749, 1), (107, 1, 749, 2), (107, 1, 749, 3), (107, 1, 749, 4), (107, 1, 749, 5)]
]
private lemma cert_chunk0 : checkChunk 600 chunk0 749 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.pow 751 751 1, Step.pow 757 757 1, Step.pow 761 761 1,
  Step.gap 767 769 1 2 8 768 [(59, 1, 767, 4), (59, 1, 767, 8)],
  Step.pow 773 773 1,
  Step.gap 778 787 1 389 1 778 [(41, 1, 779, 9)],
  Step.gap 784 787 1 157 1 785 [(7, 2, 784, 3), (7, 2, 784, 6), (7, 2, 784, 9), (7, 2, 784, 12)],
  Step.pow 787 787 1,
  Step.gap 793 797 1 397 1 794 [(61, 1, 793, 6)],
  Step.pow 797 797 1,
  Step.gap 802 809 1 401 1 802 [(73, 1, 803, 5)],
  Step.pow 809 809 1, Step.pow 811 811 1,
  Step.gap 817 821 1 409 1 818 [(43, 1, 817, 9)],
  Step.pow 823 823 1, Step.pow 829 829 1,
  Step.gap 834 839 1 167 1 835 [(139, 1, 834, 1), (139, 1, 834, 2), (139, 1, 834, 3), (139, 1, 834, 4)],
  Step.pow 841 29 2,
  Step.gap 846 853 1 11 2 847 [(53, 1, 848, 2), (53, 1, 848, 4), (47, 1, 846, 7), (47, 1, 846, 10), (53, 1, 848, 11), (53, 1, 848, 13)],
  Step.pow 853 853 1, Step.pow 859 859 1, Step.pow 863 863 1,
  Step.gap 867 877 1 17 2 867 [(79, 1, 869, 3), (79, 1, 869, 7)],
  Step.gap 872 877 1 109 1 872 [(97, 1, 873, 1), (97, 1, 873, 2), (97, 1, 873, 3), (97, 1, 873, 4), (97, 1, 873, 5), (97, 1, 873, 6), (97, 1, 873, 7)],
  Step.pow 877 877 1, Step.pow 883 883 1, Step.pow 887 887 1,
  Step.gap 892 907 1 223 1 892 [(149, 1, 894, 1), (47, 1, 893, 9), (149, 1, 894, 4)],
  Step.gap 898 907 1 449 1 898 [(31, 1, 899, 14)],
  Step.gap 904 907 1 181 1 905 [(113, 1, 904, 1), (113, 1, 904, 3), (113, 1, 904, 4), (113, 1, 904, 6)],
  Step.pow 911 911 1
]
private lemma cert_chunk1 : checkChunk 749 chunk1 911 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 916 919 1 229 1 916 [(131, 1, 917, 1), (131, 1, 917, 3), (131, 1, 917, 5)],
  Step.pow 919 919 1,
  Step.gap 925 929 1 463 1 926 [(37, 1, 925, 12)],
  Step.pow 929 929 1,
  Step.gap 934 937 1 467 1 934 [(17, 1, 935, 27)],
  Step.pow 941 941 1, Step.pow 947 947 1, Step.pow 953 953 1,
  Step.gap 959 31 2 137 1 959 [(2, 6, 960, 2), (2, 6, 960, 4), (2, 6, 960, 6), (2, 6, 960, 8), (2, 6, 960, 10), (2, 6, 960, 12)],
  Step.pow 961 31 2, Step.pow 967 967 1, Step.pow 971 971 1, Step.pow 977 977 1,
  Step.pow 983 983 1,
  Step.gap 987 991 1 47 1 987 [(19, 1, 988, 2), (43, 1, 989, 2), (43, 1, 989, 3), (43, 1, 989, 4), (43, 1, 989, 5), (43, 1, 989, 6), (43, 1, 989, 7), (43, 1, 989, 8), (43, 1, 989, 9), (23, 1, 989, 20), (23, 1, 989, 22), (23, 1, 989, 24), (43, 1, 989, 14), (43, 1, 989, 15), (43, 1, 989, 16), (43, 1, 989, 17), (43, 1, 989, 18), (43, 1, 989, 19), (43, 1, 989, 20), (19, 1, 988, 49)],
  Step.pow 991 991 1, Step.pow 997 997 1,
  Step.gap 1003 1009 1 251 1 1004 [(59, 1, 1003, 4), (59, 1, 1003, 8), (59, 1, 1003, 12)],
  Step.pow 1009 1009 1, Step.pow 1013 1013 1, Step.pow 1019 1019 1, Step.pow 1024 2 10,
  Step.pow 1031 1031 1, Step.pow 1033 1033 1, Step.pow 1039 1039 1,
  Step.gap 1045 1049 1 523 1 1046 [(19, 1, 1045, 27)],
  Step.pow 1051 1051 1,
  Step.gap 1057 1061 1 23 2 1058 [(151, 1, 1057, 3)],
  Step.pow 1063 1063 1, Step.pow 1069 1069 1,
  Step.gap 1074 1087 1 269 1 1076 [(179, 1, 1074, 1), (43, 1, 1075, 12), (179, 1, 1074, 4)]
]
private lemma cert_chunk2 : checkChunk 911 chunk2 1074 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 1077 1087 1 359 1 1077 [(83, 1, 1079, 4), (83, 1, 1079, 8)],
  Step.gap 1083 1087 1 19 2 1083 [(271, 1, 1084, 1), (271, 1, 1084, 2)],
  Step.pow 1087 1087 1, Step.pow 1093 1093 1, Step.pow 1097 1097 1, Step.pow 1103 1103 1,
  Step.pow 1109 1109 1,
  Step.gap 1114 1117 1 557 1 1114 [(223, 1, 1115, 2)],
  Step.pow 1117 1117 1, Step.pow 1123 1123 1, Step.pow 1129 1129 1,
  Step.gap 1134 1151 1 227 1 1135 [(3, 4, 1134, 2), (3, 4, 1134, 5), (3, 4, 1134, 8), (3, 4, 1134, 11)],
  Step.gap 1138 1151 1 569 1 1138 [(163, 1, 1141, 3)],
  Step.gap 1143 1151 1 229 1 1145 [(127, 1, 1143, 1), (127, 1, 1143, 3), (127, 1, 1143, 5), (127, 1, 1143, 7)],
  Step.gap 1149 1151 1 383 1 1149 [(5, 2, 1150, 15), (5, 2, 1150, 30)],
  Step.pow 1153 1153 1,
  Step.gap 1158 1163 1 193 1 1158 [(61, 1, 1159, 3), (61, 1, 1159, 6), (61, 1, 1159, 9), (61, 1, 1159, 12), (61, 1, 1159, 15)],
  Step.pow 1163 1163 1,
  Step.gap 1168 1171 1 167 1 1169 [(73, 1, 1168, 2), (73, 1, 1168, 4), (73, 1, 1168, 6), (73, 1, 1168, 9), (73, 1, 1168, 11), (73, 1, 1168, 13)],
  Step.pow 1171 1171 1,
  Step.gap 1175 1181 1 107 1 1177 [(7, 2, 1176, 2), (7, 2, 1176, 4), (7, 2, 1176, 6), (7, 2, 1176, 8), (47, 1, 1175, 11), (47, 1, 1175, 13), (7, 2, 1176, 15), (7, 2, 1176, 17), (7, 2, 1176, 19), (47, 1, 1175, 22)],
  Step.pow 1181 1181 1, Step.pow 1187 1187 1, Step.pow 1193 1193 1,
  Step.gap 1198 1201 1 599 1 1198 [(109, 1, 1199, 5)],
  Step.pow 1201 1201 1
]
private lemma cert_chunk3 : checkChunk 1074 chunk3 1200 = true := by
  decide +kernel

private theorem erdos_677_k7_16_m_600_to_1199 (m n k : ℕ)
    (hk7 : 7 ≤ k) (hk16 : k ≤ 16) (hm_lo : 600 ≤ m) (hm_hi : m < 1200)
    (hm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 749
  · exact checkChunk_sound chunk0 600 749 cert_chunk0
      m n k hk7 hk16 hm (by omega) hlt0
  ·
    by_cases hlt1 : m < 911
    · exact checkChunk_sound chunk1 749 911 cert_chunk1
        m n k hk7 hk16 hm (by omega) hlt1
    ·
      by_cases hlt2 : m < 1074
      · exact checkChunk_sound chunk2 911 1074 cert_chunk2
          m n k hk7 hk16 hm (by omega) hlt2
      ·
        exact checkChunk_sound chunk3 1074 1200 cert_chunk3
          m n k hk7 hk16 hm (by omega) hm_hi

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H2
  try dsimp only
  intro m n k hk7 hk16 _hn_lt hm_lo hm_hi hm _hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H2_Proof.erdos_677_k7_16_m_600_to_1199 m n k hk7 hk16 hm_lo hm_hi hm
