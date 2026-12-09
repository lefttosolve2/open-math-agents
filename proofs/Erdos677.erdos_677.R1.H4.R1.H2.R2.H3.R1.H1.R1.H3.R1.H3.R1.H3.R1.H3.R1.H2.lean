import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [225000, 250000)` for all `29 <= k` using a 1232-step
prime-ladder and multi-witness gap certificate (1093 prime steps, 139 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 252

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 251000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 252) * (3 + 2 * 252) := by omega
    have hnodiv := noDivFrom_sound n 252 3 h (by omega) hbound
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
    decide (p2 < 251000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 251000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 251000) &&
    isPrimeFast pNext &&
    decide (p1 < 251000) && isPrimeFast p1 &&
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
  Step.prime 225023, Step.prime 225037, Step.prime 225061, Step.prime 225089,
  Step.prime 225109, Step.prime 225133, Step.prime 225161, Step.prime 225167,
  Step.gap 225188 225217 56299 225196 [(15013, 225195, 3), (15013, 225195, 7), (15013, 225195, 11)],
  Step.prime 225217, Step.prime 225241, Step.prime 225263, Step.prime 225289,
  Step.prime 225307,
  Step.gap 225312 225341 112663 225326 [(75109, 225327, 1)],
  Step.prime 225341, Step.prime 225353, Step.prime 225373, Step.prime 225383,
  Step.gap 225398 225427 75133 225399 [(22541, 225410, 3), (22541, 225410, 6)],
  Step.prime 225427, Step.prime 225431, Step.prime 225457, Step.prime 225479,
  Step.prime 225503, Step.prime 225529,
  Step.gap 225540 225569 112771 225542 [(75181, 225543, 1)],
  Step.prime 225569, Step.prime 225583, Step.prime 225611, Step.prime 225637,
  Step.gap 225642 225671 112831 225662 [(75217, 225651, 1)],
  Step.prime 225671, Step.prime 225697, Step.prime 225721, Step.prime 225749,
  Step.prime 225769, Step.prime 225781, Step.prime 225809, Step.prime 225829,
  Step.prime 225839, Step.prime 225859, Step.prime 225871, Step.prime 225889,
  Step.gap 225890 225919 112951 225902 [(45181, 225905, 2)],
  Step.prime 225919, Step.prime 225943, Step.prime 225961, Step.prime 225989,
  Step.prime 226013, Step.prime 226027,
  Step.gap 226034 226063 113027 226054 [(75347, 226041, 1)],
  Step.prime 226063, Step.prime 226087, Step.prime 226103, Step.prime 226129,
  Step.prime 226141, Step.prime 226169, Step.prime 226189, Step.prime 226217,
  Step.prime 226241, Step.prime 226267, Step.prime 226283, Step.prime 226307,
  Step.prime 226313, Step.prime 226337, Step.prime 226357, Step.prime 226381,
  Step.prime 226409, Step.prime 226433, Step.prime 226453, Step.prime 226463,
  Step.prime 226487, Step.prime 226511, Step.prime 226531, Step.prime 226553,
  Step.prime 226571,
  Step.gap 226572 226601 113287 226574 [(75533, 226599, 1)],
  Step.prime 226601, Step.prime 226621, Step.prime 226649, Step.prime 226669
]
private lemma cert_chunk0 : checkChunk 225000 chunk0 226669 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 226697,
  Step.gap 226712 226741 113363 226726 [(75571, 226713, 1)],
  Step.prime 226741, Step.prime 226769, Step.prime 226789, Step.prime 226817,
  Step.prime 226843, Step.prime 226871,
  Step.gap 226872 226901 113437 226874 [(75629, 226887, 1)],
  Step.prime 226901, Step.prime 226913, Step.prime 226937, Step.prime 226943,
  Step.gap 226962 226991 25219 226971 [(22697, 226970, 1), (22697, 226970, 2), (22697, 226970, 3), (22697, 226970, 4), (22697, 226970, 5), (22697, 226970, 6), (22697, 226970, 7), (22697, 226970, 8)],
  Step.prime 226991, Step.prime 227011, Step.prime 227027, Step.prime 227053,
  Step.prime 227081, Step.prime 227093, Step.prime 227113, Step.prime 227131,
  Step.prime 227159, Step.prime 227177, Step.prime 227191, Step.prime 227219,
  Step.prime 227233, Step.prime 227257, Step.prime 227281, Step.prime 227303,
  Step.gap 227319 227363 75773 227319 [(10333, 227326, 7), (10333, 227326, 14)],
  Step.gap 227334 227363 75781 227343 [(5167, 227348, 14), (5167, 227348, 29)],
  Step.prime 227363, Step.prime 227387, Step.prime 227407, Step.prime 227431,
  Step.prime 227459, Step.prime 227473, Step.prime 227501, Step.prime 227519,
  Step.prime 227537, Step.prime 227561, Step.prime 227581, Step.prime 227609,
  Step.prime 227629, Step.prime 227653, Step.prime 227671, Step.prime 227699,
  Step.prime 227719, Step.prime 227743,
  Step.gap 227760 227789 56941 227764 [(45553, 227765, 1), (45553, 227765, 2), (45553, 227765, 3)],
  Step.prime 227789, Step.prime 227797,
  Step.gap 227798 227827 113909 227818 [(75941, 227823, 1)],
  Step.prime 227827, Step.prime 227849, Step.prime 227873, Step.prime 227893,
  Step.gap 227918 227947 37987 227922 [(2017, 227921, 18), (2017, 227921, 37), (2017, 227921, 56), (2017, 227921, 75), (2017, 227921, 94)],
  Step.prime 227947, Step.prime 227951, Step.prime 227977, Step.prime 227993,
  Step.prime 228013, Step.prime 228023, Step.prime 228049, Step.prime 228077,
  Step.prime 228103, Step.prime 228131, Step.prime 228139,
  Step.gap 228152 228181 114083 228166 [(45631, 228155, 2)],
  Step.prime 228181, Step.prime 228203, Step.prime 228223, Step.prime 228251,
  Step.prime 228257, Step.prime 228281, Step.prime 228307, Step.prime 228331,
  Step.prime 228359, Step.prime 228383, Step.prime 228409
]
private lemma cert_chunk1 : checkChunk 226669 chunk1 228409 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 228427, Step.prime 228451, Step.prime 228479,
  Step.gap 228480 228509 76163 228489 [(45697, 228485, 1), (45697, 228485, 3)],
  Step.prime 228509, Step.prime 228523, Step.prime 228539, Step.prime 228559,
  Step.prime 228587, Step.prime 228611, Step.prime 228637, Step.prime 228647,
  Step.gap 228648 228677 114329 228658 [(13451, 228667, 8)],
  Step.prime 228677,
  Step.gap 228678 228707 114343 228686 [(76231, 228693, 1)],
  Step.prime 228707, Step.prime 228733, Step.prime 228757, Step.prime 228773,
  Step.prime 228799,
  Step.gap 228800 228829 114407 228814 [(45763, 228815, 2)],
  Step.prime 228829, Step.prime 228853, Step.prime 228881, Step.prime 228901,
  Step.prime 228929, Step.prime 228953, Step.prime 228961, Step.prime 228989,
  Step.prime 229003, Step.prime 229027, Step.prime 229037,
  Step.gap 229052 229081 38177 229062 [(16361, 229054, 2), (16361, 229054, 4), (15271, 229065, 7), (16361, 229054, 9), (16361, 229054, 11)],
  Step.prime 229081, Step.prime 229093,
  Step.gap 229094 229123 114553 229106 [(76369, 229107, 1)],
  Step.prime 229123, Step.prime 229139, Step.prime 229157, Step.prime 229181,
  Step.prime 229199, Step.prime 229223, Step.prime 229249, Step.prime 229267,
  Step.prime 229283, Step.prime 229309, Step.prime 229321, Step.prime 229343,
  Step.prime 229351, Step.prime 229373, Step.prime 229399, Step.prime 229423,
  Step.prime 229433, Step.prime 229459, Step.prime 229487, Step.prime 229507,
  Step.prime 229529, Step.prime 229553, Step.prime 229561, Step.prime 229589,
  Step.prime 229613, Step.prime 229639,
  Step.gap 229652 229681 114833 229666 [(2767, 229661, 41)],
  Step.prime 229681, Step.prime 229703, Step.prime 229727, Step.prime 229753,
  Step.prime 229781, Step.prime 229799, Step.prime 229819, Step.prime 229847,
  Step.prime 229849,
  Step.gap 229868 229897 57467 229868 [(32839, 229873, 1), (32839, 229873, 3), (32839, 229873, 5)],
  Step.prime 229897, Step.prime 229903,
  Step.gap 229908 229937 38321 229926 [(22993, 229930, 1), (22993, 229930, 3), (12101, 229919, 9), (22993, 229930, 6), (22993, 229930, 8)],
  Step.prime 229937, Step.prime 229963, Step.prime 229981, Step.prime 230003,
  Step.prime 230017,
  Step.gap 230018 230047 115021 230042 [(76679, 230037, 1)]
]
private lemma cert_chunk2 : checkChunk 228409 chunk2 230018 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 230047, Step.prime 230063, Step.prime 230089, Step.prime 230117,
  Step.prime 230143, Step.prime 230149,
  Step.gap 230160 230189 28771 230168 [(23017, 230170, 1), (23017, 230170, 2), (23017, 230170, 3), (10007, 230161, 11), (23017, 230170, 6), (23017, 230170, 7), (23017, 230170, 8)],
  Step.prime 230189, Step.prime 230213, Step.prime 230239, Step.prime 230257,
  Step.prime 230281, Step.prime 230309, Step.prime 230327, Step.prime 230353,
  Step.prime 230369, Step.prime 230393,
  Step.gap 230402 230431 115211 230422 [(76801, 230403, 1)],
  Step.prime 230431, Step.prime 230453, Step.prime 230479, Step.prime 230507,
  Step.gap 230510 230539 115259 230518 [(76837, 230511, 1)],
  Step.prime 230539, Step.prime 230567,
  Step.gap 230568 230597 57649 230596 [(38431, 230586, 1), (32941, 230587, 3), (38431, 230586, 4)],
  Step.prime 230597, Step.prime 230611,
  Step.gap 230618 230647 115319 230638 [(76873, 230619, 1)],
  Step.prime 230647, Step.prime 230663, Step.prime 230683, Step.prime 230693,
  Step.prime 230719, Step.prime 230743, Step.prime 230771, Step.prime 230779,
  Step.prime 230807, Step.prime 230833, Step.prime 230861, Step.prime 230873,
  Step.prime 230891,
  Step.gap 230900 230929 115459 230918 [(46183, 230915, 2)],
  Step.prime 230929, Step.prime 230941, Step.prime 230969, Step.prime 230977,
  Step.prime 231001, Step.prime 231019, Step.prime 231041, Step.prime 231067,
  Step.prime 231079, Step.prime 231107, Step.prime 231131,
  Step.gap 231140 231169 115571 231142 [(77047, 231141, 1)],
  Step.prime 231169, Step.prime 231197, Step.prime 231223, Step.prime 231241,
  Step.prime 231269, Step.prime 231293, Step.prime 231317, Step.prime 231331,
  Step.prime 231359, Step.prime 231379,
  Step.gap 231380 231409 115693 231386 [(46279, 231395, 2)],
  Step.prime 231409, Step.prime 231433, Step.prime 231461, Step.prime 231481,
  Step.prime 231503, Step.prime 231529, Step.prime 231551, Step.prime 231571,
  Step.prime 231599, Step.prime 231613, Step.prime 231631, Step.prime 231643,
  Step.prime 231661, Step.prime 231677, Step.prime 231701, Step.prime 231719
]
private lemma cert_chunk3 : checkChunk 230018 chunk3 231719 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 231747 231779 77249 231747 [(229, 231748, 337), (229, 231748, 674)],
  Step.gap 231750 231779 115883 231766 [(46351, 231755, 2)],
  Step.prime 231779, Step.prime 231799, Step.prime 231827, Step.prime 231841,
  Step.prime 231859, Step.prime 231877, Step.prime 231901, Step.prime 231923,
  Step.prime 231947, Step.prime 231967,
  Step.gap 231974 232003 115987 231974 [(46399, 231995, 2)],
  Step.prime 232003, Step.prime 232013,
  Step.gap 232020 232049 77347 232041 [(23203, 232030, 3), (23203, 232030, 6)],
  Step.prime 232049, Step.prime 232073, Step.prime 232091, Step.prime 232117,
  Step.prime 232129, Step.prime 232153, Step.prime 232171, Step.prime 232189,
  Step.prime 232217,
  Step.gap 232230 232259 58061 232244 [(46447, 232235, 1), (46447, 232235, 2), (46447, 232235, 3)],
  Step.prime 232259,
  Step.gap 232274 232303 116141 232282 [(46457, 232285, 2)],
  Step.prime 232303, Step.prime 232307, Step.prime 232333, Step.prime 232357,
  Step.prime 232381, Step.prime 232409, Step.prime 232433, Step.prime 232459,
  Step.prime 232487, Step.prime 232513, Step.prime 232523, Step.prime 232549,
  Step.prime 232571, Step.prime 232597, Step.prime 232621, Step.prime 232643,
  Step.prime 232669, Step.prime 232681, Step.prime 232709, Step.prime 232711,
  Step.gap 232712 232741 116359 232718 [(77573, 232719, 1)],
  Step.prime 232741, Step.prime 232753, Step.prime 232777, Step.prime 232801,
  Step.prime 232823, Step.prime 232847, Step.prime 232871, Step.prime 232891,
  Step.prime 232919, Step.prime 232937, Step.prime 232963, Step.prime 232987,
  Step.gap 232992 233021 116507 233014 [(46601, 233005, 2)],
  Step.prime 233021,
  Step.gap 233040 233069 77681 233043 [(29131, 233048, 2), (29131, 233048, 5)],
  Step.prime 233069, Step.prime 233083,
  Step.gap 233084 233113 116549 233098 [(77699, 233097, 1)],
  Step.prime 233113, Step.prime 233141, Step.prime 233161, Step.prime 233183,
  Step.prime 233201, Step.prime 233221, Step.prime 233239, Step.prime 233267,
  Step.prime 233293, Step.prime 233297, Step.prime 233323, Step.prime 233347,
  Step.prime 233371,
  Step.gap 233378 233407 116689 233378 [(77797, 233391, 1)],
  Step.prime 233407
]
private lemma cert_chunk4 : checkChunk 231719 chunk4 233407 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 233423, Step.prime 233437,
  Step.gap 233448 233477 116731 233462 [(46691, 233455, 2)],
  Step.prime 233477, Step.prime 233489, Step.prime 233509,
  Step.gap 233520 233549 38923 233538 [(29191, 233528, 1), (29191, 233528, 2), (15569, 233535, 7), (29191, 233528, 5), (29191, 233528, 6)],
  Step.prime 233549, Step.prime 233557,
  Step.gap 233562 233591 116791 233582 [(9343, 233575, 12)],
  Step.prime 233591, Step.prime 233617, Step.prime 233641, Step.prime 233669,
  Step.prime 233693, Step.prime 233713,
  Step.gap 233714 233743 116867 233734 [(46747, 233735, 2)],
  Step.prime 233743, Step.prime 233759, Step.prime 233777,
  Step.gap 233801 233837 116903 233806 [(809, 233801, 144)],
  Step.gap 233808 233837 116911 233822 [(33403, 233821, 3)],
  Step.prime 233837, Step.prime 233861, Step.prime 233881,
  Step.gap 233882 233911 116953 233906 [(77969, 233907, 1)],
  Step.prime 233911, Step.prime 233939, Step.prime 233941, Step.prime 233969,
  Step.prime 233993, Step.prime 234007, Step.prime 234029, Step.prime 234043,
  Step.prime 234067, Step.prime 234089, Step.prime 234103, Step.prime 234131,
  Step.prime 234149, Step.prime 234167, Step.prime 234193, Step.prime 234217,
  Step.prime 234239, Step.prime 234259, Step.prime 234287, Step.prime 234293,
  Step.prime 234319, Step.prime 234343, Step.prime 234361, Step.prime 234383,
  Step.gap 234402 234431 117203 234406 [(78137, 234411, 1)],
  Step.prime 234431, Step.prime 234457, Step.prime 234473, Step.prime 234499,
  Step.prime 234527, Step.prime 234547, Step.prime 234571, Step.prime 234599,
  Step.prime 234613, Step.prime 234629, Step.prime 234653, Step.prime 234673,
  Step.prime 234683,
  Step.gap 234684 234713 117353 234706 [(78233, 234699, 1)],
  Step.prime 234713, Step.prime 234733, Step.prime 234749, Step.prime 234769,
  Step.prime 234791, Step.prime 234811, Step.prime 234833, Step.prime 234851,
  Step.prime 234869, Step.prime 234893, Step.prime 234917, Step.prime 234931,
  Step.prime 234959, Step.prime 234979, Step.prime 235007, Step.prime 235013,
  Step.gap 235014 235043 117517 235034 [(78347, 235041, 1)]
]
private lemma cert_chunk5 : checkChunk 233407 chunk5 235014 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 235043, Step.prime 235069, Step.prime 235091, Step.prime 235117,
  Step.gap 235130 235159 117571 235142 [(11197, 235137, 10)],
  Step.prime 235159, Step.prime 235181, Step.prime 235199, Step.prime 235211,
  Step.prime 235231, Step.prime 235243,
  Step.gap 235244 235273 47051 235255 [(39209, 235254, 1), (39209, 235254, 2), (39209, 235254, 3), (39209, 235254, 4)],
  Step.prime 235273, Step.prime 235289, Step.prime 235309, Step.prime 235337,
  Step.prime 235349, Step.prime 235369, Step.prime 235397,
  Step.gap 235410 235439 117709 235418 [(21401, 235411, 5)],
  Step.prime 235439, Step.prime 235447,
  Step.gap 235454 235483 117731 235462 [(78487, 235461, 1)],
  Step.prime 235483, Step.prime 235493, Step.prime 235519, Step.prime 235541,
  Step.prime 235559, Step.prime 235577, Step.prime 235601, Step.prime 235621,
  Step.gap 235632 235661 58909 235636 [(47129, 235645, 1), (47129, 235645, 2), (47129, 235645, 3)],
  Step.prime 235661, Step.prime 235679, Step.prime 235699, Step.prime 235723,
  Step.prime 235751,
  Step.gap 235754 235783 117889 235778 [(78593, 235779, 1)],
  Step.prime 235783, Step.prime 235811, Step.prime 235813,
  Step.gap 235820 235849 117917 235834 [(78607, 235821, 1)],
  Step.prime 235849, Step.prime 235877, Step.prime 235901, Step.prime 235927,
  Step.prime 235951, Step.prime 235979, Step.prime 235997, Step.prime 236021,
  Step.gap 236024 236053 59011 236044 [(47207, 236035, 1), (47207, 236035, 2), (47207, 236035, 3)],
  Step.prime 236053, Step.prime 236077, Step.prime 236087, Step.prime 236111,
  Step.prime 236129, Step.prime 236153, Step.prime 236167,
  Step.gap 236178 236207 118093 236186 [(47237, 236185, 2)],
  Step.prime 236207, Step.prime 236231,
  Step.gap 236232 236261 118127 236254 [(47251, 236255, 2)],
  Step.prime 236261, Step.prime 236287, Step.prime 236297, Step.prime 236323,
  Step.prime 236339,
  Step.gap 236348 236377 78787 236361 [(21487, 236357, 3), (21487, 236357, 7)],
  Step.prime 236377, Step.prime 236399, Step.prime 236407, Step.prime 236429,
  Step.prime 236449, Step.prime 236477, Step.prime 236503, Step.prime 236527,
  Step.prime 236549, Step.prime 236573,
  Step.gap 236580 236609 118297 236594 [(47317, 236585, 2)],
  Step.prime 236609, Step.prime 236627, Step.prime 236653
]
private lemma cert_chunk6 : checkChunk 235014 chunk6 236653 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 236681, Step.prime 236707, Step.prime 236729, Step.prime 236749,
  Step.prime 236773, Step.prime 236783, Step.prime 236807, Step.prime 236813,
  Step.gap 236836 236867 59209 236836 [(7177, 236841, 8), (7177, 236841, 16), (7177, 236841, 24)],
  Step.gap 236838 236867 118429 236858 [(26317, 236853, 4)],
  Step.prime 236867, Step.prime 236893, Step.prime 236917,
  Step.gap 236918 236947 118471 236942 [(78979, 236937, 1)],
  Step.prime 236947,
  Step.gap 236952 236981 78989 236967 [(59243, 236972, 1), (59243, 236972, 2)],
  Step.prime 236981, Step.prime 236993, Step.prime 237019, Step.prime 237043,
  Step.prime 237071, Step.prime 237091,
  Step.gap 237108 237137 79039 237117 [(16937, 237118, 4), (16937, 237118, 9)],
  Step.prime 237137, Step.prime 237163, Step.prime 237179, Step.prime 237203,
  Step.prime 237217, Step.prime 237233, Step.prime 237257, Step.prime 237283,
  Step.prime 237301, Step.prime 237319, Step.prime 237343, Step.prime 237361,
  Step.prime 237379, Step.prime 237401, Step.prime 237409,
  Step.gap 237436 237467 59359 237436 [(4397, 237438, 13), (839, 237437, 141), (4397, 237438, 40)],
  Step.gap 237438 237467 79153 237459 [(47491, 237455, 1), (47491, 237455, 3)],
  Step.prime 237467, Step.prime 237487, Step.prime 237509,
  Step.gap 237518 237547 47507 237535 [(26393, 237537, 1), (26393, 237537, 3), (26393, 237537, 5), (26393, 237537, 7)],
  Step.prime 237547, Step.prime 237571, Step.prime 237581, Step.prime 237607,
  Step.prime 237631,
  Step.gap 237642 237673 39607 237642 [(11317, 237657, 3), (10333, 237659, 7), (11317, 237657, 10), (10333, 237659, 15), (11317, 237657, 17)],
  Step.gap 237644 237673 118831 237662 [(47533, 237665, 2)],
  Step.prime 237673, Step.prime 237701, Step.prime 237707, Step.prime 237733,
  Step.prime 237749, Step.prime 237767, Step.prime 237791,
  Step.gap 237792 237821 118907 237814 [(79273, 237819, 1)],
  Step.prime 237821,
  Step.gap 237822 237851 118913 237826 [(79283, 237849, 1)],
  Step.prime 237851, Step.prime 237877, Step.prime 237901, Step.prime 237929,
  Step.gap 237930 237959 118973 237946 [(79319, 237957, 1)],
  Step.prime 237959, Step.prime 237977, Step.prime 238001, Step.prime 238019,
  Step.prime 238039,
  Step.gap 238050 238079 119033 238066 [(8209, 238061, 14)],
  Step.prime 238079, Step.prime 238103, Step.prime 238109,
  Step.gap 238112 238141 119069 238138 [(79379, 238137, 1)],
  Step.prime 238141, Step.prime 238163, Step.prime 238181, Step.prime 238207,
  Step.prime 238229, Step.prime 238247, Step.prime 238267
]
private lemma cert_chunk7 : checkChunk 236653 chunk7 238267 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 238291, Step.prime 238313, Step.prime 238339, Step.prime 238363,
  Step.prime 238373, Step.prime 238397, Step.prime 238423, Step.prime 238451,
  Step.prime 238477, Step.prime 238499, Step.prime 238519, Step.prime 238547,
  Step.prime 238573, Step.prime 238591,
  Step.gap 238598 238627 119299 238598 [(79537, 238611, 1)],
  Step.prime 238627, Step.prime 238649, Step.prime 238673, Step.prime 238691,
  Step.prime 238709, Step.prime 238729, Step.prime 238747, Step.prime 238759,
  Step.prime 238781, Step.prime 238801, Step.prime 238829, Step.prime 238853,
  Step.prime 238879, Step.prime 238897, Step.prime 238921, Step.prime 238949,
  Step.prime 238967, Step.prime 238991, Step.prime 239017, Step.prime 239027,
  Step.prime 239053, Step.prime 239081, Step.prime 239087,
  Step.gap 239090 239119 119557 239114 [(79699, 239097, 1)],
  Step.prime 239119, Step.prime 239147, Step.prime 239171, Step.prime 239179,
  Step.prime 239201,
  Step.gap 239202 239231 119611 239222 [(47843, 239215, 2)],
  Step.prime 239231, Step.prime 239251, Step.prime 239273, Step.prime 239297,
  Step.gap 239300 239329 119659 239318 [(79769, 239307, 1)],
  Step.prime 239329, Step.prime 239357, Step.prime 239383, Step.prime 239389,
  Step.prime 239417, Step.prime 239441, Step.prime 239461, Step.prime 239489,
  Step.prime 239509, Step.prime 239531, Step.prime 239557, Step.prime 239579,
  Step.prime 239597, Step.prime 239623, Step.prime 239641,
  Step.gap 239642 239671 119831 239662 [(79889, 239667, 1)],
  Step.prime 239671, Step.prime 239699, Step.prime 239713, Step.prime 239737,
  Step.prime 239753, Step.prime 239779, Step.prime 239807, Step.prime 239831,
  Step.prime 239857, Step.prime 239879, Step.prime 239893,
  Step.gap 239900 239929 119953 239906 [(79973, 239919, 1)],
  Step.prime 239929, Step.prime 239957, Step.prime 239977, Step.prime 239999
]
private lemma cert_chunk8 : checkChunk 238267 chunk8 239999 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 240017, Step.prime 240043, Step.prime 240059, Step.prime 240073,
  Step.prime 240101, Step.prime 240113, Step.prime 240139, Step.prime 240151,
  Step.prime 240173, Step.prime 240197, Step.prime 240209,
  Step.gap 240228 240257 80077 240231 [(34319, 240233, 2), (34319, 240233, 4)],
  Step.prime 240257, Step.prime 240283, Step.prime 240287,
  Step.gap 240290 240319 120157 240314 [(26701, 240309, 4)],
  Step.prime 240319, Step.prime 240347, Step.prime 240371, Step.prime 240379,
  Step.gap 240392 240421 120199 240398 [(48079, 240395, 2)],
  Step.prime 240421, Step.prime 240437,
  Step.gap 240444 240473 120233 240466 [(80153, 240459, 1)],
  Step.prime 240473, Step.prime 240491, Step.prime 240517,
  Step.gap 240522 240551 80177 240531 [(60133, 240532, 1), (60133, 240532, 2)],
  Step.prime 240551, Step.prime 240571, Step.prime 240599, Step.prime 240623,
  Step.prime 240641, Step.prime 240659, Step.prime 240677, Step.prime 240701,
  Step.prime 240727, Step.prime 240743, Step.prime 240769, Step.prime 240797,
  Step.prime 240811, Step.prime 240829, Step.prime 240853, Step.prime 240881,
  Step.prime 240899, Step.prime 240913,
  Step.gap 240914 240943 80309 240927 [(48187, 240935, 1), (48187, 240935, 3)],
  Step.prime 240943, Step.prime 240967,
  Step.gap 240968 240997 80329 240987 [(48197, 240985, 1), (48197, 240985, 3)],
  Step.prime 240997, Step.prime 241013, Step.prime 241037, Step.prime 241061,
  Step.prime 241079, Step.prime 241093, Step.prime 241117, Step.prime 241141,
  Step.prime 241169, Step.prime 241183, Step.prime 241207, Step.prime 241229,
  Step.prime 241253, Step.prime 241271, Step.prime 241291, Step.prime 241313,
  Step.prime 241337, Step.prime 241363, Step.prime 241391, Step.prime 241393,
  Step.prime 241421, Step.prime 241441, Step.prime 241469, Step.prime 241489,
  Step.prime 241517, Step.prime 241543, Step.prime 241567, Step.prime 241589,
  Step.prime 241603,
  Step.gap 241610 241639 120811 241622 [(80537, 241611, 1)],
  Step.prime 241639, Step.prime 241667
]
private lemma cert_chunk9 : checkChunk 239999 chunk9 241667 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 241691, Step.prime 241711, Step.prime 241739,
  Step.gap 241742 241771 120877 241754 [(48353, 241765, 2)],
  Step.prime 241771, Step.prime 241793, Step.prime 241817, Step.prime 241823,
  Step.prime 241847, Step.prime 241873, Step.prime 241883, Step.prime 241907,
  Step.prime 241931, Step.prime 241951, Step.prime 241979, Step.prime 241993,
  Step.prime 242009,
  Step.gap 242028 242057 121019 242038 [(80677, 242031, 1)],
  Step.prime 242057, Step.prime 242083, Step.prime 242101, Step.prime 242129,
  Step.prime 242147, Step.prime 242173, Step.prime 242201, Step.prime 242227,
  Step.prime 242243, Step.prime 242261, Step.prime 242279,
  Step.gap 242280 242309 121151 242302 [(80761, 242283, 1)],
  Step.prime 242309, Step.prime 242329, Step.prime 242357, Step.prime 242377,
  Step.prime 242399, Step.prime 242419, Step.prime 242447, Step.prime 242467,
  Step.prime 242491, Step.prime 242519, Step.prime 242533, Step.prime 242551,
  Step.gap 242562 242591 121283 242566 [(26953, 242577, 4)],
  Step.prime 242591, Step.prime 242617, Step.prime 242639, Step.prime 242659,
  Step.prime 242681, Step.prime 242689, Step.prime 242713, Step.prime 242731,
  Step.prime 242747, Step.prime 242773, Step.prime 242797, Step.prime 242819,
  Step.gap 242834 242863 121421 242842 [(16189, 242835, 7)],
  Step.prime 242863, Step.prime 242887, Step.prime 242911, Step.prime 242927,
  Step.gap 242942 242971 60737 242948 [(48589, 242945, 1), (48589, 242945, 2), (48589, 242945, 3)],
  Step.prime 242971, Step.prime 242999, Step.prime 243011, Step.prime 243031,
  Step.gap 243044 243073 121523 243046 [(81019, 243057, 1)],
  Step.prime 243073, Step.prime 243101, Step.prime 243121, Step.prime 243149,
  Step.prime 243167,
  Step.gap 243168 243197 121591 243182 [(34739, 243173, 3)],
  Step.prime 243197, Step.prime 243209, Step.prime 243233, Step.prime 243259,
  Step.prime 243263,
  Step.gap 243272 243301 121637 243274 [(81097, 243291, 1)],
  Step.prime 243301, Step.prime 243311,
  Step.gap 243314 243343 121661 243322 [(11587, 243327, 10)],
  Step.prime 243343
]
private lemma cert_chunk10 : checkChunk 241667 chunk10 243343 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 243367, Step.prime 243391, Step.prime 243403, Step.prime 243431,
  Step.prime 243437, Step.prime 243461, Step.prime 243487,
  Step.gap 243488 243517 81163 243489 [(18731, 243503, 4), (18731, 243503, 8)],
  Step.prime 243517, Step.prime 243539, Step.prime 243553, Step.prime 243577,
  Step.prime 243589, Step.prime 243613, Step.prime 243631, Step.prime 243647,
  Step.prime 243673, Step.prime 243701, Step.prime 243709,
  Step.gap 243736 243769 30467 243736 [(18749, 243737, 1), (18749, 243737, 3), (18749, 243737, 4), (18749, 243737, 6), (18749, 243737, 8), (18749, 243737, 9), (18749, 243737, 11)],
  Step.gap 243740 243769 60937 243748 [(48751, 243755, 1), (48751, 243755, 2), (48751, 243755, 3)],
  Step.prime 243769, Step.prime 243787, Step.prime 243809, Step.prime 243829,
  Step.prime 243857, Step.prime 243871, Step.prime 243889, Step.prime 243917,
  Step.prime 243931, Step.prime 243953, Step.prime 243973, Step.prime 243989,
  Step.prime 244009, Step.prime 244033, Step.prime 244043,
  Step.gap 244058 244087 122033 244066 [(81353, 244059, 1)],
  Step.prime 244087, Step.prime 244109, Step.prime 244129, Step.prime 244157,
  Step.prime 244177, Step.prime 244199, Step.prime 244219, Step.prime 244247,
  Step.prime 244261,
  Step.gap 244262 244291 122131 244262 [(81421, 244263, 1)],
  Step.prime 244291, Step.prime 244313, Step.prime 244339, Step.prime 244367,
  Step.prime 244393, Step.prime 244411, Step.prime 244429, Step.prime 244457,
  Step.prime 244481, Step.prime 244507, Step.prime 244529, Step.prime 244553,
  Step.prime 244567, Step.prime 244589, Step.prime 244603, Step.prime 244619,
  Step.prime 244639, Step.prime 244667, Step.prime 244691, Step.prime 244711,
  Step.prime 244733, Step.prime 244759, Step.prime 244787, Step.prime 244813,
  Step.prime 244841, Step.prime 244861, Step.prime 244889, Step.prime 244901,
  Step.gap 244910 244939 81637 244911 [(61231, 244924, 1), (61231, 244924, 2)],
  Step.prime 244939, Step.prime 244957,
  Step.gap 244968 244997 122489 244978 [(22271, 244981, 5)],
  Step.prime 244997, Step.prime 245023, Step.prime 245039
]
private lemma cert_chunk11 : checkChunk 243343 chunk11 245039 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.gap 245042 245071 122533 245066 [(81689, 245067, 1)],
  Step.prime 245071, Step.prime 245087, Step.prime 245107, Step.prime 245131,
  Step.prime 245149, Step.prime 245177, Step.prime 245183, Step.prime 245209,
  Step.gap 245222 245251 122611 245222 [(16349, 245235, 7)],
  Step.prime 245251, Step.prime 245279, Step.prime 245299, Step.prime 245321,
  Step.prime 245339,
  Step.gap 245354 245383 61339 245356 [(35051, 245357, 1), (35051, 245357, 3), (35051, 245357, 5)],
  Step.prime 245383, Step.prime 245411, Step.prime 245437,
  Step.gap 245442 245471 81817 245451 [(61363, 245452, 1), (61363, 245452, 2)],
  Step.prime 245471, Step.prime 245477, Step.prime 245501, Step.prime 245527,
  Step.prime 245533, Step.prime 245561, Step.prime 245587, Step.prime 245593,
  Step.prime 245621, Step.prime 245639, Step.prime 245653, Step.prime 245681,
  Step.prime 245683, Step.prime 245711, Step.prime 245723, Step.prime 245747,
  Step.prime 245771, Step.prime 245789,
  Step.gap 245792 245821 81937 245811 [(30727, 245816, 2), (30727, 245816, 5)],
  Step.prime 245821, Step.prime 245849, Step.prime 245863, Step.prime 245881,
  Step.prime 245909, Step.prime 245911,
  Step.gap 245912 245941 122963 245926 [(81973, 245919, 1)],
  Step.prime 245941, Step.prime 245963, Step.prime 245989, Step.prime 246017,
  Step.gap 246020 246049 123017 246034 [(82013, 246039, 1)],
  Step.prime 246049, Step.prime 246073, Step.prime 246097, Step.prime 246121,
  Step.prime 246133, Step.prime 246151, Step.prime 246173, Step.prime 246193,
  Step.prime 246217, Step.prime 246241, Step.prime 246251, Step.prime 246277,
  Step.prime 246289, Step.prime 246317, Step.prime 246343, Step.prime 246371,
  Step.prime 246391, Step.prime 246403,
  Step.gap 246410 246439 123209 246418 [(82141, 246423, 1)],
  Step.prime 246439,
  Step.gap 246440 246469 123229 246458 [(82153, 246459, 1)],
  Step.prime 246469, Step.prime 246497, Step.prime 246523, Step.prime 246539,
  Step.prime 246557, Step.prime 246577, Step.prime 246599, Step.prime 246613,
  Step.prime 246641, Step.prime 246661
]
private lemma cert_chunk12 : checkChunk 245039 chunk12 246661 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 246689, Step.prime 246713, Step.prime 246739,
  Step.gap 246740 246769 123379 246758 [(35251, 246757, 3)],
  Step.prime 246769, Step.prime 246793, Step.prime 246817, Step.prime 246839,
  Step.gap 246860 246889 123433 246866 [(5741, 246863, 21)],
  Step.prime 246889, Step.prime 246913, Step.prime 246941, Step.prime 246947,
  Step.prime 246971, Step.prime 246979, Step.prime 247007, Step.prime 247031,
  Step.gap 247038 247067 123527 247054 [(82351, 247053, 1)],
  Step.prime 247067, Step.prime 247087, Step.prime 247099,
  Step.gap 247112 247141 82373 247119 [(61781, 247124, 1), (61781, 247124, 2)],
  Step.prime 247141,
  Step.gap 247154 247183 123583 247166 [(82387, 247161, 1)],
  Step.prime 247183, Step.prime 247201, Step.prime 247229, Step.prime 247249,
  Step.prime 247259, Step.prime 247279, Step.prime 247301, Step.prime 247309,
  Step.prime 247337, Step.prime 247363, Step.prime 247391, Step.prime 247409,
  Step.prime 247433, Step.prime 247451, Step.prime 247463,
  Step.gap 247472 247501 123737 247474 [(82493, 247479, 1)],
  Step.prime 247501, Step.prime 247529, Step.prime 247553, Step.prime 247579,
  Step.prime 247607, Step.prime 247633, Step.prime 247651,
  Step.gap 247662 247691 123833 247666 [(82559, 247677, 1)],
  Step.prime 247691, Step.prime 247717, Step.prime 247739, Step.prime 247759,
  Step.prime 247781, Step.prime 247799, Step.prime 247813, Step.prime 247829,
  Step.prime 247853, Step.prime 247879, Step.prime 247901, Step.prime 247913,
  Step.prime 247939, Step.prime 247957,
  Step.gap 247962 247991 123989 247978 [(82657, 247971, 1)],
  Step.prime 247991, Step.prime 247999, Step.prime 248021, Step.prime 248041,
  Step.prime 248063, Step.prime 248089, Step.prime 248117, Step.prime 248141,
  Step.prime 248167, Step.prime 248189, Step.prime 248203, Step.prime 248231,
  Step.prime 248257, Step.prime 248267, Step.prime 248293, Step.prime 248317,
  Step.prime 248323, Step.prime 248351, Step.prime 248371
]
private lemma cert_chunk13 : checkChunk 246661 chunk13 248371 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 248389, Step.prime 248407, Step.prime 248431, Step.prime 248447,
  Step.prime 248473, Step.prime 248483, Step.prime 248509, Step.prime 248537,
  Step.prime 248543, Step.prime 248569, Step.prime 248597, Step.prime 248621,
  Step.prime 248641, Step.prime 248657, Step.prime 248683, Step.prime 248707,
  Step.prime 248723, Step.prime 248749, Step.prime 248753, Step.prime 248779,
  Step.prime 248797, Step.prime 248821, Step.prime 248839, Step.prime 248867,
  Step.prime 248893, Step.prime 248909,
  Step.gap 248935 248971 49787 248935 [(6551, 248938, 7), (6551, 248938, 15), (6551, 248938, 22), (6551, 248938, 30)],
  Step.gap 248942 248971 124477 248954 [(82981, 248943, 1)],
  Step.prime 248971, Step.prime 248987,
  Step.gap 248988 249017 83003 249009 [(49801, 249005, 1), (49801, 249005, 3)],
  Step.prime 249017, Step.prime 249037, Step.prime 249059, Step.prime 249079,
  Step.prime 249107, Step.prime 249133, Step.prime 249143,
  Step.gap 249152 249181 124577 249154 [(49831, 249155, 2)],
  Step.prime 249181, Step.prime 249199, Step.prime 249217, Step.prime 249233,
  Step.prime 249257,
  Step.gap 249258 249287 124643 249286 [(83093, 249279, 1)],
  Step.prime 249287, Step.prime 249311, Step.prime 249329, Step.prime 249341,
  Step.prime 249367, Step.prime 249383, Step.prime 249397, Step.prime 249421,
  Step.prime 249449, Step.prime 249463,
  Step.gap 249468 249497 124739 249478 [(22679, 249469, 5)],
  Step.prime 249497, Step.prime 249521, Step.prime 249541, Step.prime 249563,
  Step.prime 249589, Step.prime 249607,
  Step.gap 249618 249647 83207 249621 [(49927, 249635, 1), (49927, 249635, 3)],
  Step.prime 249647, Step.prime 249671, Step.prime 249677, Step.prime 249703,
  Step.prime 249727, Step.prime 249749, Step.prime 249763, Step.prime 249779,
  Step.prime 249797, Step.prime 249811, Step.prime 249833, Step.prime 249859,
  Step.prime 249881,
  Step.gap 249882 249911 124951 249902 [(83299, 249897, 1)],
  Step.prime 249911, Step.prime 249923, Step.prime 249947, Step.prime 249973,
  Step.prime 249989, Step.prime 250013
]
private lemma cert_chunk14 : checkChunk 248371 chunk14 250000 = true := by
  decide +kernel

private theorem erdos_677_m_225000_to_249999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 225000 ≤ m) (hm_hi : m < 250000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 226669
  · exact checkChunk_sound chunk0 225000 226669 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 228409
    · exact checkChunk_sound chunk1 226669 228409 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 230018
      · exact checkChunk_sound chunk2 228409 230018 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 231719
        · exact checkChunk_sound chunk3 230018 231719 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 233407
          · exact checkChunk_sound chunk4 231719 233407 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 235014
            · exact checkChunk_sound chunk5 233407 235014 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 236653
              · exact checkChunk_sound chunk6 235014 236653 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 238267
                · exact checkChunk_sound chunk7 236653 238267 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 239999
                  · exact checkChunk_sound chunk8 238267 239999 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 241667
                    · exact checkChunk_sound chunk9 239999 241667 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 243343
                      · exact checkChunk_sound chunk10 241667 243343 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 245039
                        · exact checkChunk_sound chunk11 243343 245039 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 246661
                          · exact checkChunk_sound chunk12 245039 246661 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 248371
                            · exact checkChunk_sound chunk13 246661 248371 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 248371 250000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_225000_to_249999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
