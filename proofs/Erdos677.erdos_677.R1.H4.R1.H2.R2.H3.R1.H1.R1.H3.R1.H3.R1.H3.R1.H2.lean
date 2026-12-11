import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [175000, 200000)` for all `29 <= k` using a 1235-step
prime-ladder and multi-witness gap certificate (1087 prime steps, 148 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 225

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 201000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 225) * (3 + 2 * 225) := by omega
    have hnodiv := noDivFrom_sound n 225 3 h (by omega) hbound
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
    decide (p2 < 201000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 201000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 201000) &&
    isPrimeFast pNext &&
    decide (p1 < 201000) && isPrimeFast p1 &&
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
  Step.prime 175013, Step.prime 175039, Step.prime 175067, Step.prime 175081,
  Step.prime 175103, Step.prime 175129, Step.prime 175141,
  Step.gap 175167 175211 19463 175167 [(5839, 175170, 3), (5839, 175170, 6), (3727, 175169, 15), (5839, 175170, 13), (5839, 175170, 16), (3727, 175169, 31), (5839, 175170, 23), (5839, 175170, 26)],
  Step.gap 175182 175211 17519 175190 [(10949, 175184, 1), (10949, 175184, 3), (10949, 175184, 4), (10949, 175184, 6), (4273, 175193, 20), (10949, 175184, 9), (10949, 175184, 11), (10949, 175184, 12), (10949, 175184, 14)],
  Step.prime 175211, Step.prime 175229,
  Step.gap 175232 175261 87629 175258 [(58417, 175251, 1)],
  Step.prime 175261, Step.prime 175277, Step.prime 175303, Step.prime 175327,
  Step.prime 175349, Step.prime 175361,
  Step.gap 175362 175391 87691 175382 [(6047, 175363, 14)],
  Step.prime 175391, Step.prime 175411, Step.prime 175433, Step.prime 175453,
  Step.prime 175481, Step.prime 175499, Step.prime 175523, Step.prime 175543,
  Step.gap 175544 175573 43891 175564 [(35111, 175555, 1), (35111, 175555, 2), (35111, 175555, 3)],
  Step.prime 175573, Step.prime 175601, Step.prime 175621, Step.prime 175649,
  Step.prime 175673, Step.prime 175699, Step.prime 175727, Step.prime 175753,
  Step.prime 175781, Step.prime 175783, Step.prime 175811, Step.prime 175837,
  Step.prime 175859, Step.prime 175873, Step.prime 175897, Step.prime 175919,
  Step.prime 175939, Step.prime 175963, Step.prime 175991, Step.prime 176017,
  Step.prime 176041, Step.prime 176063, Step.prime 176089,
  Step.gap 176094 176123 58699 176097 [(44029, 176116, 1), (44029, 176116, 2)],
  Step.prime 176123, Step.prime 176129, Step.prime 176153, Step.prime 176179,
  Step.prime 176207, Step.prime 176227, Step.prime 176243, Step.prime 176261,
  Step.gap 176270 176299 58763 176289 [(44071, 176284, 1), (44071, 176284, 2)],
  Step.prime 176299, Step.prime 176327, Step.prime 176353, Step.prime 176369,
  Step.prime 176389, Step.prime 176417, Step.prime 176431, Step.prime 176459,
  Step.prime 176467, Step.prime 176489, Step.prime 176509, Step.prime 176537,
  Step.prime 176557, Step.prime 176573, Step.prime 176599, Step.prime 176611,
  Step.prime 176629, Step.prime 176651, Step.prime 176677, Step.prime 176699,
  Step.prime 176713
]
private lemma cert_chunk0 : checkChunk 175000 chunk0 176713 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 176741, Step.prime 176753, Step.prime 176779, Step.prime 176807,
  Step.prime 176819,
  Step.gap 176820 176849 88423 176846 [(58943, 176829, 1)],
  Step.prime 176849, Step.prime 176857,
  Step.gap 176858 176887 44221 176884 [(8423, 176883, 5), (8423, 176883, 10), (8423, 176883, 15)],
  Step.prime 176887, Step.prime 176903, Step.prime 176927, Step.prime 176951,
  Step.prime 176977, Step.prime 176989, Step.prime 177013, Step.prime 177019,
  Step.prime 177043,
  Step.gap 177062 177091 59023 177069 [(44267, 177068, 1), (44267, 177068, 2)],
  Step.prime 177091, Step.prime 177113, Step.prime 177131,
  Step.gap 177138 177167 59053 177159 [(25307, 177149, 2), (25307, 177149, 4)],
  Step.prime 177167, Step.prime 177173,
  Step.gap 177180 177209 88591 177182 [(59063, 177189, 1)],
  Step.prime 177209, Step.prime 177223, Step.prime 177239, Step.prime 177257,
  Step.prime 177283, Step.prime 177301, Step.prime 177323, Step.prime 177347,
  Step.gap 177350 177379 88681 177362 [(59123, 177369, 1)],
  Step.prime 177379, Step.prime 177383, Step.prime 177409, Step.prime 177433,
  Step.gap 177438 177467 88729 177458 [(59149, 177447, 1)],
  Step.prime 177467, Step.prime 177493, Step.prime 177511, Step.prime 177539,
  Step.prime 177553,
  Step.gap 177560 177589 88789 177578 [(25367, 177569, 3)],
  Step.prime 177589, Step.prime 177601, Step.prime 177623, Step.prime 177647,
  Step.gap 177648 177677 59221 177663 [(44417, 177668, 1), (44417, 177668, 2)],
  Step.prime 177677, Step.prime 177691,
  Step.gap 177710 177739 59239 177717 [(35543, 177715, 1), (35543, 177715, 3)],
  Step.prime 177739, Step.prime 177763, Step.prime 177791, Step.prime 177811,
  Step.prime 177839, Step.prime 177841,
  Step.gap 177854 177883 35573 177865 [(25409, 177863, 1), (25409, 177863, 2), (25409, 177863, 4), (25409, 177863, 5)],
  Step.prime 177883, Step.prime 177907, Step.prime 177929, Step.prime 177953,
  Step.prime 177979, Step.prime 178001, Step.prime 178021, Step.prime 178039,
  Step.prime 178067, Step.prime 178093, Step.prime 178117, Step.prime 178141,
  Step.prime 178169, Step.prime 178187, Step.prime 178207, Step.prime 178231,
  Step.prime 178259, Step.prime 178261, Step.prime 178289, Step.prime 178307,
  Step.prime 178333
]
private lemma cert_chunk1 : checkChunk 176713 chunk1 178333 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 178361,
  Step.gap 178364 178393 89189 178378 [(35677, 178385, 2)],
  Step.prime 178393, Step.prime 178417, Step.prime 178441, Step.prime 178469,
  Step.prime 178489, Step.prime 178513, Step.prime 178537, Step.prime 178561,
  Step.prime 178571, Step.prime 178597, Step.prime 178621, Step.prime 178643,
  Step.gap 178652 178681 89329 178658 [(59557, 178671, 1)],
  Step.prime 178681, Step.prime 178697,
  Step.gap 178724 178753 89363 178726 [(2383, 178725, 37)],
  Step.prime 178753, Step.prime 178781, Step.prime 178807, Step.prime 178831,
  Step.prime 178859, Step.prime 178877, Step.prime 178903, Step.prime 178931,
  Step.prime 178951, Step.prime 178973, Step.prime 178987,
  Step.gap 178992 179021 89501 179002 [(59671, 179013, 1)],
  Step.prime 179021, Step.prime 179041, Step.prime 179057, Step.prime 179083,
  Step.prime 179111, Step.prime 179119, Step.prime 179143, Step.prime 179167,
  Step.prime 179173,
  Step.gap 179174 179203 89599 179198 [(59729, 179187, 1)],
  Step.prime 179203, Step.prime 179213, Step.prime 179233, Step.prime 179261,
  Step.prime 179287,
  Step.gap 179288 179317 89657 179314 [(59771, 179313, 1)],
  Step.prime 179317, Step.prime 179327, Step.prime 179351, Step.prime 179369,
  Step.prime 179393, Step.prime 179411, Step.prime 179437, Step.prime 179461,
  Step.prime 179483, Step.prime 179497, Step.prime 179519, Step.prime 179533,
  Step.prime 179549, Step.prime 179573, Step.prime 179593, Step.prime 179603,
  Step.prime 179623, Step.prime 179651, Step.prime 179671, Step.prime 179693,
  Step.prime 179719, Step.prime 179743, Step.prime 179749,
  Step.gap 179750 179779 59921 179763 [(44939, 179756, 1), (44939, 179756, 2)],
  Step.prime 179779, Step.prime 179807, Step.prime 179833, Step.prime 179849,
  Step.gap 179868 179897 89939 179878 [(59957, 179871, 1)],
  Step.prime 179897, Step.prime 179923, Step.prime 179951, Step.prime 179969,
  Step.prime 179989, Step.prime 180007, Step.prime 180023, Step.prime 180043
]
private lemma cert_chunk2 : checkChunk 178333 chunk2 180043 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 180071, Step.prime 180097,
  Step.gap 180108 180137 90059 180118 [(60041, 180123, 1)],
  Step.prime 180137, Step.prime 180161, Step.prime 180181,
  Step.gap 180182 180211 36037 180185 [(25741, 180187, 1), (25741, 180187, 2), (25741, 180187, 4), (25741, 180187, 5)],
  Step.prime 180211, Step.prime 180239, Step.prime 180263, Step.prime 180289,
  Step.prime 180317, Step.prime 180337, Step.prime 180361, Step.prime 180379,
  Step.prime 180391, Step.prime 180419, Step.prime 180437, Step.prime 180463,
  Step.prime 180491, Step.prime 180511, Step.prime 180539, Step.prime 180563,
  Step.prime 180569,
  Step.gap 180588 180617 25799 180593 [(18059, 180590, 1), (18059, 180590, 2), (18059, 180590, 4), (18059, 180590, 5), (18059, 180590, 7), (18059, 180590, 8)],
  Step.prime 180617, Step.prime 180629, Step.prime 180647, Step.prime 180667,
  Step.prime 180679, Step.prime 180701,
  Step.gap 180702 180731 90359 180718 [(13901, 180713, 6)],
  Step.prime 180731, Step.prime 180751, Step.prime 180779, Step.prime 180799,
  Step.prime 180811,
  Step.gap 180818 180847 30139 180834 [(12917, 180838, 2), (12917, 180838, 4), (2699, 180833, 33), (12917, 180838, 9), (12917, 180838, 11)],
  Step.prime 180847, Step.prime 180871, Step.prime 180883, Step.prime 180907,
  Step.gap 180920 180949 45233 180932 [(36187, 180935, 1), (36187, 180935, 2), (36187, 180935, 3)],
  Step.prime 180949, Step.prime 180959,
  Step.gap 180972 181001 45247 180988 [(16453, 180983, 2), (16453, 180983, 5), (16453, 180983, 8)],
  Step.prime 181001, Step.prime 181019, Step.prime 181039, Step.prime 181063,
  Step.prime 181087,
  Step.gap 181094 181123 90547 181094 [(25873, 181111, 3)],
  Step.prime 181123, Step.prime 181141, Step.prime 181157, Step.prime 181183,
  Step.prime 181211, Step.prime 181219, Step.prime 181243, Step.prime 181253,
  Step.prime 181277, Step.prime 181303,
  Step.gap 181330 181361 18133 181330 [(4217, 181331, 4), (4217, 181331, 8), (4217, 181331, 12), (4217, 181331, 17), (4217, 181331, 21), (4217, 181331, 25), (4217, 181331, 30), (4217, 181331, 34), (4217, 181331, 38)],
  Step.gap 181332 181361 90679 181358 [(60449, 181347, 1)],
  Step.prime 181361, Step.prime 181387, Step.prime 181409, Step.prime 181421,
  Step.prime 181439, Step.prime 181459,
  Step.gap 181470 181499 60493 181479 [(2927, 181474, 20), (2927, 181474, 41)],
  Step.prime 181499, Step.prime 181523, Step.prime 181549, Step.prime 181553,
  Step.gap 181574 181603 90787 181574 [(60527, 181581, 1)],
  Step.prime 181603, Step.prime 181619, Step.prime 181639, Step.prime 181667,
  Step.prime 181693, Step.prime 181721
]
private lemma cert_chunk3 : checkChunk 180043 chunk3 181721 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 181739, Step.prime 181763, Step.prime 181789, Step.prime 181813,
  Step.prime 181837,
  Step.gap 181842 181871 90931 181862 [(60617, 181851, 1)],
  Step.prime 181871, Step.prime 181891, Step.prime 181919, Step.prime 181943,
  Step.prime 181967, Step.prime 181981, Step.prime 182009, Step.prime 182029,
  Step.prime 182057, Step.prime 182059,
  Step.gap 182060 182089 91033 182066 [(60689, 182067, 1)],
  Step.prime 182089, Step.prime 182111, Step.prime 182131, Step.prime 182159,
  Step.prime 182179, Step.prime 182201, Step.prime 182209, Step.prime 182233,
  Step.prime 182261, Step.prime 182279, Step.prime 182297, Step.prime 182309,
  Step.prime 182333, Step.prime 182353,
  Step.gap 182358 182387 91183 182366 [(60793, 182379, 1)],
  Step.prime 182387, Step.prime 182389, Step.prime 182417, Step.prime 182443,
  Step.prime 182471, Step.prime 182489, Step.prime 182509, Step.prime 182537,
  Step.prime 182561, Step.prime 182587, Step.prime 182603, Step.prime 182627,
  Step.prime 182653, Step.prime 182681, Step.prime 182701, Step.prime 182713,
  Step.gap 182718 182747 91369 182738 [(60913, 182739, 1)],
  Step.prime 182747, Step.prime 182773, Step.prime 182789, Step.prime 182813,
  Step.prime 182839, Step.prime 182867, Step.prime 182893, Step.prime 182921,
  Step.prime 182933, Step.prime 182957, Step.prime 182981, Step.prime 182999,
  Step.prime 183023, Step.prime 183047, Step.prime 183067, Step.prime 183091,
  Step.prime 183119,
  Step.gap 183122 183151 91573 183146 [(61043, 183129, 1)],
  Step.prime 183151, Step.prime 183167, Step.prime 183191, Step.prime 183203,
  Step.gap 183218 183247 20359 183231 [(16657, 183227, 1), (16657, 183227, 2), (16657, 183227, 3), (16657, 183227, 4), (16657, 183227, 6), (16657, 183227, 7), (16657, 183227, 8), (16657, 183227, 9)],
  Step.prime 183247, Step.prime 183263, Step.prime 183289, Step.prime 183317,
  Step.prime 183343, Step.prime 183361, Step.prime 183389, Step.prime 183397,
  Step.gap 183408 183437 91711 183422 [(61141, 183423, 1)],
  Step.prime 183437
]
private lemma cert_chunk4 : checkChunk 181721 chunk4 183437 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 183461, Step.prime 183487, Step.prime 183511, Step.prime 183527,
  Step.gap 183540 183569 91771 183542 [(36709, 183545, 2)],
  Step.prime 183569, Step.prime 183593, Step.prime 183611, Step.prime 183637,
  Step.prime 183661, Step.prime 183683, Step.prime 183709, Step.prime 183713,
  Step.gap 183732 183761 91867 183734 [(16703, 183733, 5)],
  Step.prime 183761, Step.prime 183763,
  Step.gap 183768 183797 61261 183783 [(45943, 183772, 1), (45943, 183772, 2)],
  Step.prime 183797, Step.prime 183823, Step.prime 183829,
  Step.gap 183842 183871 91921 183842 [(61283, 183849, 1)],
  Step.prime 183871, Step.prime 183881, Step.prime 183907, Step.prime 183919,
  Step.prime 183943, Step.prime 183971, Step.prime 183979, Step.prime 184007,
  Step.prime 184031, Step.prime 184057, Step.prime 184081, Step.prime 184087,
  Step.prime 184111, Step.prime 184133, Step.prime 184157, Step.prime 184181,
  Step.prime 184199, Step.prime 184211, Step.prime 184231, Step.prime 184259,
  Step.prime 184279, Step.prime 184291, Step.prime 184309, Step.prime 184337,
  Step.prime 184351, Step.prime 184369,
  Step.gap 184380 184409 61463 184389 [(46099, 184396, 1), (46099, 184396, 2)],
  Step.prime 184409, Step.prime 184417, Step.prime 184441, Step.prime 184463,
  Step.prime 184489, Step.prime 184517, Step.prime 184523,
  Step.gap 184524 184553 92269 184538 [(61511, 184533, 1)],
  Step.prime 184553, Step.prime 184577,
  Step.gap 184578 184607 92297 184594 [(36919, 184595, 2)],
  Step.prime 184607, Step.prime 184633, Step.prime 184651, Step.prime 184669,
  Step.prime 184693, Step.prime 184721, Step.prime 184733, Step.prime 184753,
  Step.prime 184777,
  Step.gap 184794 184823 92401 184802 [(20533, 184797, 4)],
  Step.prime 184823, Step.prime 184843, Step.prime 184859, Step.prime 184879,
  Step.prime 184903, Step.prime 184913,
  Step.gap 184920 184949 92467 184934 [(61643, 184929, 1)],
  Step.prime 184949, Step.prime 184969, Step.prime 184997, Step.prime 185021,
  Step.prime 185027, Step.prime 185051, Step.prime 185077
]
private lemma cert_chunk5 : checkChunk 183437 chunk5 185077 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 185099, Step.prime 185123, Step.prime 185149, Step.prime 185177,
  Step.prime 185189,
  Step.gap 185192 185221 46301 185204 [(37039, 185195, 1), (37039, 185195, 2), (37039, 185195, 3)],
  Step.prime 185221, Step.prime 185243, Step.prime 185267, Step.prime 185291,
  Step.prime 185309, Step.prime 185327,
  Step.gap 185330 185359 92671 185342 [(61781, 185343, 1)],
  Step.prime 185359, Step.prime 185371,
  Step.gap 185372 185401 92699 185398 [(20599, 185391, 4)],
  Step.prime 185401, Step.prime 185429, Step.prime 185441, Step.prime 185467,
  Step.prime 185491, Step.prime 185519, Step.prime 185543, Step.prime 185569,
  Step.prime 185593, Step.prime 185621, Step.prime 185641, Step.prime 185651,
  Step.prime 185677, Step.prime 185699, Step.prime 185723, Step.prime 185749,
  Step.prime 185767, Step.prime 185789, Step.prime 185813, Step.prime 185833,
  Step.prime 185849, Step.prime 185873, Step.prime 185897, Step.prime 185923,
  Step.prime 185951, Step.prime 185971, Step.prime 185993, Step.prime 186019,
  Step.prime 186041, Step.prime 186049, Step.prime 186071, Step.prime 186097,
  Step.prime 186119,
  Step.gap 186120 186149 62047 186141 [(26591, 186137, 2), (26591, 186137, 4)],
  Step.prime 186149, Step.prime 186163, Step.prime 186191, Step.prime 186211,
  Step.prime 186239, Step.prime 186259, Step.prime 186283, Step.prime 186311,
  Step.prime 186317, Step.prime 186343,
  Step.gap 186348 186377 93179 186358 [(62119, 186357, 1)],
  Step.prime 186377, Step.prime 186397, Step.prime 186419, Step.prime 186437,
  Step.prime 186451, Step.prime 186479, Step.prime 186481,
  Step.gap 186506 186551 93253 186506 [(4549, 186509, 20)],
  Step.gap 186522 186551 93263 186526 [(37307, 186535, 2)],
  Step.prime 186551, Step.prime 186569, Step.prime 186587, Step.prime 186601,
  Step.prime 186629, Step.prime 186653, Step.prime 186679, Step.prime 186707,
  Step.prime 186733, Step.prime 186761, Step.prime 186773, Step.prime 186799
]
private lemma cert_chunk6 : checkChunk 185077 chunk6 186799 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 186812 186841 93407 186814 [(62273, 186819, 1)],
  Step.prime 186841, Step.prime 186869, Step.prime 186889, Step.prime 186917,
  Step.gap 186918 186947 93463 186926 [(62311, 186933, 1)],
  Step.prime 186947, Step.prime 186959,
  Step.gap 186974 187003 93493 186986 [(62327, 186981, 1)],
  Step.prime 187003, Step.prime 187027, Step.prime 187049, Step.prime 187073,
  Step.prime 187091, Step.prime 187111, Step.prime 187139, Step.prime 187163,
  Step.prime 187189, Step.prime 187217, Step.prime 187237,
  Step.gap 187244 187273 93629 187258 [(62417, 187251, 1)],
  Step.prime 187273, Step.prime 187277, Step.prime 187303,
  Step.gap 187308 187337 46831 187324 [(37463, 187315, 1), (37463, 187315, 2), (37463, 187315, 3)],
  Step.prime 187337, Step.prime 187361, Step.prime 187387, Step.prime 187409,
  Step.prime 187433, Step.prime 187441, Step.prime 187469, Step.prime 187477,
  Step.gap 187478 187507 93739 187478 [(62501, 187503, 1)],
  Step.prime 187507, Step.prime 187531, Step.prime 187559, Step.prime 187573,
  Step.prime 187597,
  Step.gap 187602 187631 93811 187622 [(62539, 187617, 1)],
  Step.prime 187631, Step.prime 187651, Step.prime 187669, Step.prime 187687,
  Step.prime 187711, Step.prime 187721,
  Step.gap 187722 187751 93871 187742 [(62581, 187743, 1)],
  Step.prime 187751, Step.prime 187763, Step.prime 187787, Step.prime 187793,
  Step.gap 187794 187823 93911 187822 [(62603, 187809, 1)],
  Step.prime 187823, Step.prime 187843, Step.prime 187871, Step.prime 187897,
  Step.prime 187921, Step.prime 187931, Step.prime 187951, Step.prime 187973,
  Step.prime 187987, Step.prime 188011, Step.prime 188029,
  Step.gap 188052 188107 15671 188052 [(5531, 188054, 2), (5531, 188054, 5), (5531, 188054, 8), (5531, 188054, 11), (5531, 188054, 14), (2113, 188057, 44), (5531, 188054, 19), (5531, 188054, 22), (5531, 188054, 25), (5531, 188054, 28), (5531, 188054, 31)],
  Step.gap 188075 188107 7523 188075 [(6067, 188077, 1), (6067, 188077, 2), (6067, 188077, 3), (6067, 188077, 4), (6067, 188077, 6), (6067, 188077, 7), (6067, 188077, 8), (6067, 188077, 9), (6067, 188077, 11), (6067, 188077, 12), (6067, 188077, 13), (6067, 188077, 14), (6067, 188077, 16), (6067, 188077, 17), (6067, 188077, 18), (6067, 188077, 19), (6067, 188077, 21), (6067, 188077, 22), (6067, 188077, 23), (6067, 188077, 24), (6067, 188077, 26), (6067, 188077, 27), (6067, 188077, 28), (6067, 188077, 29)],
  Step.gap 188078 188107 94049 188098 [(62701, 188103, 1)],
  Step.prime 188107,
  Step.gap 188108 188137 94063 188126 [(20903, 188127, 4)],
  Step.prime 188137, Step.prime 188159, Step.prime 188179, Step.prime 188197,
  Step.gap 188220 188249 94111 188222 [(8963, 188223, 10)],
  Step.prime 188249, Step.prime 188273, Step.prime 188299, Step.prime 188323,
  Step.prime 188351, Step.prime 188369, Step.prime 188389, Step.prime 188417,
  Step.prime 188443
]
private lemma cert_chunk7 : checkChunk 186799 chunk7 188443 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 188459, Step.prime 188483, Step.prime 188491, Step.prime 188519,
  Step.prime 188533,
  Step.gap 188534 188563 94273 188546 [(62851, 188553, 1)],
  Step.prime 188563, Step.prime 188579, Step.prime 188603, Step.prime 188621,
  Step.prime 188633, Step.prime 188653, Step.prime 188681, Step.prime 188707,
  Step.prime 188729, Step.prime 188753, Step.prime 188779, Step.prime 188801,
  Step.prime 188827, Step.prime 188843, Step.prime 188869, Step.prime 188891,
  Step.prime 188911, Step.prime 188939, Step.prime 188957, Step.prime 188983,
  Step.prime 189011, Step.prime 189019, Step.prime 189043, Step.prime 189067,
  Step.gap 189094 189127 94547 189094 [(641, 189095, 147)],
  Step.gap 189098 189127 94561 189122 [(27017, 189119, 3)],
  Step.prime 189127, Step.prime 189151, Step.prime 189169, Step.prime 189187,
  Step.prime 189199, Step.prime 189223, Step.prime 189251, Step.prime 189271,
  Step.gap 189278 189307 94649 189298 [(63097, 189291, 1)],
  Step.prime 189307, Step.prime 189311, Step.prime 189337, Step.prime 189361,
  Step.prime 189389, Step.prime 189407, Step.prime 189433, Step.prime 189439,
  Step.prime 189467, Step.prime 189493, Step.prime 189517, Step.prime 189529,
  Step.prime 189547, Step.prime 189559, Step.prime 189583, Step.prime 189599,
  Step.prime 189619, Step.prime 189643, Step.prime 189671, Step.prime 189697,
  Step.prime 189713, Step.prime 189733, Step.prime 189757, Step.prime 189767,
  Step.gap 189768 189797 94889 189778 [(37957, 189785, 2)],
  Step.prime 189797, Step.prime 189823, Step.prime 189851, Step.prime 189877,
  Step.prime 189901, Step.prime 189929, Step.prime 189949, Step.prime 189977,
  Step.prime 189997,
  Step.gap 189998 190027 95009 190018 [(63337, 190011, 1)],
  Step.prime 190027, Step.prime 190051, Step.prime 190063,
  Step.gap 190064 190093 63361 190083 [(47521, 190084, 1), (47521, 190084, 2)],
  Step.prime 190093, Step.prime 190121, Step.prime 190147
]
private lemma cert_chunk8 : checkChunk 188443 chunk8 190147 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 190159, Step.prime 190181, Step.prime 190207,
  Step.gap 190214 190243 95111 190222 [(63409, 190227, 1)],
  Step.prime 190243, Step.prime 190271, Step.prime 190297, Step.prime 190321,
  Step.prime 190339, Step.prime 190367, Step.prime 190391, Step.prime 190409,
  Step.gap 190437 190471 95219 190438 [(257, 190437, 370)],
  Step.gap 190442 190471 95233 190466 [(63487, 190461, 1)],
  Step.prime 190471,
  Step.gap 190478 190507 95239 190478 [(63499, 190497, 1)],
  Step.prime 190507, Step.prime 190529, Step.prime 190543,
  Step.gap 190544 190573 95279 190558 [(63521, 190563, 1)],
  Step.prime 190573, Step.prime 190591, Step.prime 190613, Step.prime 190639,
  Step.prime 190667, Step.prime 190669,
  Step.gap 190670 190699 95339 190678 [(63559, 190677, 1)],
  Step.prime 190699, Step.prime 190717,
  Step.gap 190724 190753 95369 190738 [(63577, 190731, 1)],
  Step.prime 190753, Step.prime 190769, Step.prime 190793, Step.prime 190811,
  Step.prime 190837, Step.prime 190843, Step.prime 190871, Step.prime 190891,
  Step.prime 190913, Step.prime 190921,
  Step.gap 190948 190979 47737 190948 [(17359, 190949, 2), (17359, 190949, 5), (17359, 190949, 8)],
  Step.gap 190950 190979 95483 190966 [(63659, 190977, 1)],
  Step.prime 190979, Step.prime 190997, Step.prime 191021, Step.prime 191047,
  Step.prime 191071, Step.prime 191099, Step.prime 191123, Step.prime 191143,
  Step.prime 191161, Step.prime 191189,
  Step.gap 191198 191227 95603 191206 [(63737, 191211, 1)],
  Step.prime 191227, Step.prime 191251,
  Step.gap 191252 191281 95633 191266 [(17389, 191279, 5)],
  Step.prime 191281, Step.prime 191299,
  Step.gap 191310 191339 63773 191319 [(17393, 191323, 3), (17393, 191323, 7)],
  Step.prime 191339, Step.prime 191353,
  Step.gap 191379 191413 63793 191379 [(1973, 191381, 32), (1973, 191381, 64)],
  Step.gap 191384 191413 95701 191402 [(63799, 191397, 1)],
  Step.prime 191413, Step.prime 191441, Step.prime 191467, Step.prime 191491,
  Step.prime 191519, Step.prime 191537, Step.prime 191563, Step.prime 191579,
  Step.prime 191599, Step.prime 191627,
  Step.gap 191628 191657 95819 191638 [(38329, 191645, 2)],
  Step.prime 191657, Step.prime 191677, Step.prime 191699, Step.prime 191717,
  Step.gap 191718 191747 95873 191746 [(63913, 191739, 1)],
  Step.prime 191747, Step.prime 191773, Step.prime 191801
]
private lemma cert_chunk9 : checkChunk 190147 chunk9 191801 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 191827, Step.prime 191837, Step.prime 191861,
  Step.gap 191870 191899 47969 191876 [(38377, 191885, 1), (38377, 191885, 2), (38377, 191885, 3)],
  Step.prime 191899, Step.prime 191911, Step.prime 191929, Step.prime 191953,
  Step.prime 191977, Step.prime 191999, Step.prime 192013, Step.prime 192037,
  Step.prime 192053,
  Step.gap 192062 192091 48017 192068 [(21341, 192069, 2), (21341, 192069, 4), (21341, 192069, 6)],
  Step.prime 192091, Step.prime 192113, Step.prime 192133, Step.prime 192161,
  Step.prime 192187, Step.prime 192193,
  Step.gap 192200 192229 64067 192201 [(13729, 192206, 4), (13729, 192206, 9)],
  Step.prime 192229, Step.prime 192251, Step.prime 192271,
  Step.gap 192278 192307 96149 192298 [(38459, 192295, 2)],
  Step.prime 192307, Step.prime 192323, Step.prime 192347, Step.prime 192373,
  Step.prime 192391, Step.prime 192407, Step.prime 192431,
  Step.gap 192432 192461 96223 192446 [(64153, 192459, 1)],
  Step.prime 192461, Step.prime 192463,
  Step.gap 192468 192497 64157 192471 [(48121, 192484, 1), (48121, 192484, 2)],
  Step.prime 192497, Step.prime 192499,
  Step.gap 192500 192529 96263 192526 [(64171, 192513, 1)],
  Step.prime 192529, Step.prime 192557, Step.prime 192583, Step.prime 192611,
  Step.prime 192637,
  Step.gap 192638 192667 96331 192662 [(64217, 192651, 1)],
  Step.prime 192667, Step.prime 192677, Step.prime 192697,
  Step.gap 192708 192737 64237 192711 [(48179, 192716, 1), (48179, 192716, 2)],
  Step.prime 192737, Step.prime 192757, Step.prime 192781, Step.prime 192799,
  Step.prime 192817, Step.prime 192833, Step.prime 192859, Step.prime 192887,
  Step.prime 192889, Step.prime 192917, Step.prime 192931, Step.prime 192949,
  Step.prime 192977, Step.prime 193003, Step.prime 193031, Step.prime 193057,
  Step.prime 193073, Step.prime 193093,
  Step.gap 193104 193133 96557 193114 [(64373, 193119, 1)],
  Step.prime 193133, Step.prime 193153, Step.prime 193181, Step.prime 193201,
  Step.gap 193214 193243 32203 193218 [(9661, 193220, 3), (9661, 193220, 6), (4111, 193217, 23), (9661, 193220, 13), (9661, 193220, 16)],
  Step.prime 193243, Step.prime 193261, Step.prime 193283, Step.prime 193301,
  Step.prime 193327, Step.prime 193337, Step.prime 193357, Step.prime 193381,
  Step.prime 193393
]
private lemma cert_chunk10 : checkChunk 191801 chunk10 193393 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.gap 193394 193423 96703 193406 [(27631, 193417, 3)],
  Step.prime 193423, Step.prime 193451, Step.prime 193469, Step.prime 193493,
  Step.prime 193513, Step.prime 193541, Step.prime 193559, Step.prime 193577,
  Step.prime 193603, Step.prime 193619,
  Step.gap 193620 193649 96823 193646 [(38729, 193645, 2)],
  Step.prime 193649, Step.prime 193663, Step.prime 193679, Step.prime 193703,
  Step.prime 193727, Step.prime 193751, Step.prime 193771, Step.prime 193799,
  Step.prime 193813, Step.prime 193841, Step.prime 193861, Step.prime 193883,
  Step.prime 193891,
  Step.gap 193908 193937 96959 193918 [(38783, 193915, 2)],
  Step.prime 193937, Step.prime 193957, Step.prime 193979, Step.prime 194003,
  Step.prime 194027,
  Step.gap 194028 194057 97021 194042 [(64679, 194037, 1)],
  Step.prime 194057, Step.prime 194083, Step.prime 194101, Step.prime 194119,
  Step.prime 194141, Step.prime 194167, Step.prime 194179, Step.prime 194203,
  Step.gap 194210 194239 32371 194226 [(19423, 194230, 1), (19423, 194230, 3), (17657, 194227, 5), (19423, 194230, 6), (19423, 194230, 8)],
  Step.prime 194239, Step.prime 194267, Step.prime 194269,
  Step.gap 194280 194309 64763 194289 [(48571, 194284, 1), (48571, 194284, 2)],
  Step.prime 194309, Step.prime 194323,
  Step.gap 194324 194353 97171 194342 [(64783, 194349, 1)],
  Step.prime 194353, Step.prime 194377,
  Step.gap 194384 194413 32401 194406 [(21599, 194391, 1), (12149, 194384, 5), (21599, 194391, 4), (12149, 194384, 10), (21599, 194391, 7)],
  Step.prime 194413, Step.prime 194431, Step.prime 194443, Step.prime 194471,
  Step.prime 194483, Step.prime 194507, Step.prime 194527, Step.prime 194543,
  Step.prime 194569, Step.prime 194591, Step.prime 194609,
  Step.gap 194618 194647 64879 194637 [(27803, 194621, 2), (27803, 194621, 4)],
  Step.prime 194647, Step.prime 194671, Step.prime 194687, Step.prime 194713,
  Step.prime 194729, Step.prime 194749, Step.prime 194771,
  Step.gap 194780 194809 97397 194794 [(64927, 194781, 1)],
  Step.prime 194809, Step.prime 194827, Step.prime 194839, Step.prime 194867,
  Step.prime 194891, Step.prime 194917, Step.prime 194933,
  Step.gap 194934 194963 32491 194946 [(27851, 194957, 1), (27851, 194957, 2), (27851, 194957, 3), (27851, 194957, 4), (27851, 194957, 5)],
  Step.prime 194963, Step.prime 194989,
  Step.gap 194994 195023 97501 195002 [(65003, 195009, 1)],
  Step.prime 195023
]
private lemma cert_chunk11 : checkChunk 193393 chunk11 195023 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 195049, Step.prime 195077, Step.prime 195103, Step.prime 195131,
  Step.prime 195157, Step.prime 195163,
  Step.gap 195164 195193 97583 195166 [(65063, 195189, 1)],
  Step.prime 195193, Step.prime 195203, Step.prime 195229, Step.prime 195253,
  Step.prime 195281,
  Step.gap 195282 195311 97651 195302 [(65101, 195303, 1)],
  Step.prime 195311, Step.prime 195329, Step.prime 195353, Step.prime 195359,
  Step.gap 195360 195389 97687 195374 [(65129, 195387, 1)],
  Step.prime 195389, Step.prime 195413, Step.prime 195427, Step.prime 195443,
  Step.prime 195469, Step.prime 195497, Step.prime 195511, Step.prime 195539,
  Step.prime 195541,
  Step.gap 195552 195581 97777 195554 [(39113, 195565, 2)],
  Step.prime 195581, Step.prime 195599,
  Step.gap 195627 195659 48907 195628 [(1069, 195627, 45), (1069, 195627, 91), (1069, 195627, 137)],
  Step.gap 195630 195659 65213 195639 [(12227, 195632, 5), (12227, 195632, 10)],
  Step.prime 195659, Step.prime 195677, Step.prime 195697, Step.prime 195709,
  Step.prime 195737, Step.prime 195761, Step.prime 195787, Step.prime 195809,
  Step.prime 195817,
  Step.gap 195834 195863 97919 195838 [(2251, 195837, 43)],
  Step.prime 195863, Step.prime 195887, Step.prime 195913, Step.prime 195931,
  Step.gap 195938 195967 97973 195946 [(39191, 195955, 2)],
  Step.prime 195967, Step.prime 195991, Step.prime 196003,
  Step.gap 196004 196033 98011 196022 [(28001, 196007, 3)],
  Step.prime 196033, Step.prime 196051, Step.prime 196073, Step.prime 196087,
  Step.prime 196111, Step.prime 196139, Step.prime 196159, Step.prime 196187,
  Step.prime 196201,
  Step.gap 196218 196247 65407 196221 [(49057, 196228, 1), (49057, 196228, 2)],
  Step.prime 196247, Step.prime 196271, Step.prime 196291, Step.prime 196307,
  Step.prime 196331, Step.prime 196337,
  Step.gap 196350 196379 98179 196358 [(28051, 196357, 3)],
  Step.prime 196379, Step.prime 196387,
  Step.gap 196400 196429 98207 196414 [(10337, 196403, 9)],
  Step.prime 196429, Step.prime 196453, Step.prime 196477, Step.prime 196501,
  Step.prime 196523, Step.prime 196549, Step.prime 196561, Step.prime 196583,
  Step.prime 196597, Step.prime 196613,
  Step.gap 196614 196643 98321 196642 [(65543, 196629, 1)]
]
private lemma cert_chunk12 : checkChunk 195023 chunk12 196614 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 196643, Step.prime 196663, Step.prime 196687, Step.prime 196709,
  Step.prime 196727, Step.prime 196751, Step.prime 196771, Step.prime 196799,
  Step.prime 196817, Step.prime 196837, Step.prime 196853, Step.prime 196879,
  Step.prime 196907, Step.prime 196927,
  Step.gap 196932 196961 98473 196946 [(65651, 196953, 1)],
  Step.prime 196961,
  Step.gap 196962 196991 98491 196982 [(65657, 196971, 1)],
  Step.prime 196991, Step.prime 197009, Step.prime 197033, Step.prime 197059,
  Step.prime 197083, Step.prime 197101, Step.prime 197123, Step.prime 197147,
  Step.prime 197161,
  Step.gap 197174 197203 65729 197187 [(49297, 197188, 1), (49297, 197188, 2)],
  Step.prime 197203, Step.prime 197221, Step.prime 197243, Step.prime 197269,
  Step.prime 197297, Step.prime 197311, Step.prime 197339, Step.prime 197359,
  Step.prime 197383, Step.prime 197389,
  Step.gap 197390 197419 28201 197407 [(24677, 197416, 1), (24677, 197416, 2), (24677, 197416, 3), (24677, 197416, 4), (24677, 197416, 5), (24677, 197416, 6)],
  Step.prime 197419, Step.prime 197441, Step.prime 197453, Step.prime 197479,
  Step.prime 197507, Step.prime 197521, Step.prime 197539, Step.prime 197567,
  Step.prime 197573, Step.prime 197599, Step.prime 197621, Step.prime 197647,
  Step.prime 197651, Step.prime 197677, Step.prime 197699, Step.prime 197713,
  Step.prime 197741, Step.prime 197767, Step.prime 197779, Step.prime 197807,
  Step.prime 197831, Step.prime 197837,
  Step.gap 197858 197887 98929 197858 [(4397, 197865, 22)],
  Step.prime 197887, Step.prime 197909, Step.prime 197933, Step.prime 197959,
  Step.prime 197971,
  Step.gap 197984 198013 98999 197998 [(7333, 197991, 13)],
  Step.prime 198013, Step.prime 198031, Step.prime 198047, Step.prime 198073,
  Step.prime 198097, Step.prime 198109, Step.prime 198127, Step.prime 198139,
  Step.gap 198144 198173 99083 198166 [(39631, 198155, 2)],
  Step.prime 198173, Step.prime 198197, Step.prime 198223, Step.prime 198251,
  Step.prime 198277, Step.prime 198301
]
private lemma cert_chunk13 : checkChunk 196614 chunk13 198301 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 198323, Step.prime 198349, Step.prime 198377, Step.prime 198397,
  Step.prime 198413, Step.prime 198439, Step.prime 198463, Step.prime 198491,
  Step.prime 198503, Step.prime 198529, Step.prime 198553, Step.prime 198571,
  Step.prime 198599, Step.prime 198623, Step.prime 198647, Step.prime 198673,
  Step.prime 198701, Step.prime 198719, Step.prime 198733, Step.prime 198761,
  Step.prime 198769,
  Step.gap 198782 198811 99397 198794 [(10463, 198797, 9)],
  Step.prime 198811, Step.prime 198839, Step.prime 198859,
  Step.gap 198870 198899 99439 198878 [(66293, 198879, 1)],
  Step.prime 198899, Step.prime 198901, Step.prime 198929, Step.prime 198953,
  Step.prime 198977, Step.prime 198997, Step.prime 199021, Step.prime 199049,
  Step.gap 199052 199081 99529 199058 [(66359, 199077, 1)],
  Step.prime 199081, Step.prime 199109,
  Step.gap 199122 199151 99563 199126 [(66377, 199131, 1)],
  Step.prime 199151, Step.prime 199153, Step.prime 199181, Step.prime 199207,
  Step.prime 199211,
  Step.gap 199218 199247 99611 199222 [(66413, 199239, 1)],
  Step.prime 199247, Step.prime 199267, Step.prime 199289, Step.prime 199313,
  Step.prime 199337, Step.prime 199357, Step.prime 199379, Step.prime 199403,
  Step.prime 199429, Step.prime 199457, Step.prime 199483, Step.prime 199501,
  Step.prime 199523,
  Step.gap 199530 199559 99767 199534 [(22171, 199539, 4)],
  Step.prime 199559, Step.prime 199583, Step.prime 199603, Step.prime 199621,
  Step.prime 199637, Step.prime 199657, Step.prime 199679, Step.prime 199697,
  Step.prime 199721, Step.prime 199741, Step.prime 199753, Step.prime 199777,
  Step.prime 199799, Step.prime 199819, Step.prime 199831, Step.prime 199853,
  Step.prime 199877, Step.prime 199889, Step.prime 199909, Step.prime 199933,
  Step.prime 199961, Step.prime 199967,
  Step.gap 199970 199999 99991 199982 [(18181, 199991, 5)],
  Step.prime 199999, Step.prime 200023
]
private lemma cert_chunk14 : checkChunk 198301 chunk14 200000 = true := by
  decide +kernel

private theorem erdos_677_m_175000_to_199999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 175000 ≤ m) (hm_hi : m < 200000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 176713
  · exact checkChunk_sound chunk0 175000 176713 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 178333
    · exact checkChunk_sound chunk1 176713 178333 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 180043
      · exact checkChunk_sound chunk2 178333 180043 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 181721
        · exact checkChunk_sound chunk3 180043 181721 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 183437
          · exact checkChunk_sound chunk4 181721 183437 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 185077
            · exact checkChunk_sound chunk5 183437 185077 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 186799
              · exact checkChunk_sound chunk6 185077 186799 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 188443
                · exact checkChunk_sound chunk7 186799 188443 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 190147
                  · exact checkChunk_sound chunk8 188443 190147 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 191801
                    · exact checkChunk_sound chunk9 190147 191801 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 193393
                      · exact checkChunk_sound chunk10 191801 193393 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 195023
                        · exact checkChunk_sound chunk11 193393 195023 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 196614
                          · exact checkChunk_sound chunk12 195023 196614 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 198301
                            · exact checkChunk_sound chunk13 196614 198301 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 198301 200000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_175000_to_199999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
