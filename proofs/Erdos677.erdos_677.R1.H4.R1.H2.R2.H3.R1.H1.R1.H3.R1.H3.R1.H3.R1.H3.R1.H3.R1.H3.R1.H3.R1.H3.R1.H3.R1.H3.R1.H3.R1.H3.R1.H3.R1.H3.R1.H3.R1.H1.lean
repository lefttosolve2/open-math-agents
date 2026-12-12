import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [750000, 775000)` for all `29 <= k` using a 1256-step
prime-ladder and multi-witness gap certificate (1086 prime steps, 170 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 445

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 776000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 445) * (3 + 2 * 445) := by omega
    have hnodiv := noDivFrom_sound n 445 3 h (by omega) hbound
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
    decide (p2 < 776000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 776000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 776000) &&
    isPrimeFast pNext &&
    decide (p1 < 776000) && isPrimeFast p1 &&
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
  Step.prime 750019, Step.prime 750037, Step.prime 750059, Step.prime 750083,
  Step.prime 750097, Step.prime 750121, Step.prime 750137, Step.prime 750163,
  Step.prime 750179, Step.prime 750203, Step.prime 750229,
  Step.gap 750254 750287 375127 750254 [(10567, 750257, 35)],
  Step.gap 750258 750287 250091 750273 [(150053, 750265, 1), (150053, 750265, 3)],
  Step.prime 750287, Step.prime 750313,
  Step.gap 750324 750353 375169 750338 [(250109, 750327, 1)],
  Step.prime 750353,
  Step.gap 750354 750383 250123 750369 [(107197, 750379, 2), (107197, 750379, 4)],
  Step.prime 750383, Step.prime 750401, Step.prime 750419, Step.prime 750437,
  Step.prime 750457, Step.prime 750473, Step.prime 750487, Step.prime 750509,
  Step.prime 750521,
  Step.gap 750524 750553 187637 750548 [(150107, 750535, 1), (150107, 750535, 2), (150107, 750535, 3)],
  Step.prime 750553, Step.prime 750571, Step.prime 750599, Step.prime 750613,
  Step.prime 750641, Step.prime 750667, Step.prime 750691, Step.prime 750719,
  Step.prime 750721, Step.prime 750749, Step.prime 750769, Step.prime 750797,
  Step.prime 750817, Step.prime 750829, Step.prime 750857, Step.prime 750863,
  Step.gap 750886 750917 375443 750886 [(2399, 750887, 156)],
  Step.gap 750888 750917 375457 750914 [(250301, 750903, 1)],
  Step.prime 750917, Step.prime 750943, Step.prime 750961, Step.prime 750983,
  Step.prime 751007, Step.prime 751027,
  Step.gap 751028 751057 375527 751054 [(250343, 751029, 1)],
  Step.prime 751057, Step.prime 751061, Step.prime 751087, Step.prime 751103,
  Step.prime 751123, Step.prime 751151,
  Step.gap 751152 751181 187793 751172 [(107309, 751163, 1), (107309, 751163, 3), (107309, 751163, 5)],
  Step.prime 751181, Step.prime 751207, Step.prime 751217, Step.prime 751237,
  Step.prime 751259, Step.prime 751277, Step.prime 751301, Step.prime 751327,
  Step.prime 751351, Step.prime 751379,
  Step.gap 751382 751411 375703 751406 [(50093, 751395, 7)],
  Step.prime 751411, Step.prime 751423, Step.prime 751447, Step.prime 751463,
  Step.prime 751481,
  Step.gap 751494 751523 250501 751503 [(187877, 751508, 1), (187877, 751508, 2)],
  Step.prime 751523, Step.prime 751549, Step.prime 751567, Step.prime 751579,
  Step.gap 751580 751609 375799 751598 [(14737, 751587, 25)],
  Step.prime 751609
]

private lemma cert_chunk0 : checkChunk 750000 chunk0 751609 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 751637, Step.prime 751661, Step.prime 751669, Step.prime 751691,
  Step.prime 751717, Step.prime 751739, Step.prime 751763, Step.prime 751787,
  Step.prime 751813, Step.prime 751841, Step.prime 751867, Step.prime 751879,
  Step.prime 751901, Step.prime 751921, Step.prime 751943, Step.prime 751969,
  Step.prime 751997, Step.prime 752023, Step.prime 752033, Step.prime 752053,
  Step.gap 752054 752083 376039 752078 [(250693, 752079, 1)],
  Step.prime 752083, Step.prime 752111, Step.prime 752137, Step.prime 752149,
  Step.prime 752177, Step.prime 752203, Step.prime 752207,
  Step.gap 752222 752251 250741 752223 [(75223, 752230, 3), (75223, 752230, 6)],
  Step.prime 752251, Step.prime 752273, Step.prime 752299, Step.prime 752303,
  Step.gap 752322 752351 250777 752331 [(16007, 752329, 15), (16007, 752329, 31)],
  Step.prime 752351, Step.prime 752359, Step.prime 752383,
  Step.gap 752384 752413 376199 752398 [(250799, 752397, 1)],
  Step.prime 752413, Step.prime 752431, Step.prime 752459, Step.prime 752483,
  Step.prime 752503, Step.prime 752527,
  Step.gap 752540 752569 188137 752548 [(107507, 752549, 1), (107507, 752549, 3), (107507, 752549, 5)],
  Step.prime 752569, Step.prime 752593, Step.prime 752603, Step.prime 752627,
  Step.prime 752651,
  Step.gap 752652 752681 250889 752667 [(150533, 752665, 1), (150533, 752665, 3)],
  Step.prime 752681, Step.prime 752707,
  Step.gap 752718 752747 125453 752718 [(30109, 752725, 4), (30109, 752725, 8), (30109, 752725, 12), (30109, 752725, 16), (30109, 752725, 20)],
  Step.prime 752747, Step.prime 752771, Step.prime 752797, Step.prime 752821,
  Step.prime 752833, Step.prime 752861, Step.prime 752881, Step.prime 752903,
  Step.prime 752929, Step.prime 752933,
  Step.gap 752948 752977 376477 752954 [(22817, 752961, 16)],
  Step.prime 752977, Step.prime 753001, Step.prime 753023, Step.prime 753031,
  Step.gap 753050 753079 376529 753058 [(150611, 753055, 2)],
  Step.prime 753079, Step.prime 753091,
  Step.gap 753098 753127 251033 753099 [(25969, 753101, 9), (25969, 753101, 19)],
  Step.prime 753127, Step.prime 753143, Step.prime 753161, Step.prime 753187,
  Step.prime 753197,
  Step.gap 753200 753229 376609 753218 [(251071, 753213, 1)],
  Step.prime 753229, Step.prime 753257,
  Step.gap 753278 753307 376639 753278 [(20359, 753283, 18)],
  Step.prime 753307, Step.prime 753329
]

private lemma cert_chunk1 : checkChunk 751609 chunk1 753329 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 753353, Step.prime 753373, Step.prime 753383, Step.prime 753409,
  Step.prime 753437, Step.prime 753463,
  Step.gap 753468 753497 251159 753477 [(188369, 753476, 1), (188369, 753476, 2)],
  Step.prime 753497, Step.prime 753499, Step.prime 753527, Step.prime 753547,
  Step.prime 753569, Step.prime 753589, Step.prime 753617, Step.prime 753631,
  Step.prime 753659, Step.prime 753679, Step.prime 753707, Step.prime 753721,
  Step.prime 753743, Step.prime 753751, Step.prime 753773, Step.prime 753799,
  Step.prime 753821, Step.prime 753847, Step.prime 753859,
  Step.gap 753886 753931 53849 753886 [(7853, 753888, 6), (7853, 753888, 13), (7853, 753888, 20), (7853, 753888, 27), (7853, 753888, 34), (7853, 753888, 41), (1447, 753887, 260), (7853, 753888, 54), (7853, 753888, 61), (7853, 753888, 68), (7853, 753888, 75), (7853, 753888, 82), (7853, 753888, 89)],
  Step.gap 753902 753931 125651 753906 [(75391, 753910, 1), (75391, 753910, 3), (50261, 753915, 7), (75391, 753910, 6), (75391, 753910, 8)],
  Step.prime 753931, Step.prime 753959, Step.prime 753983, Step.prime 754003,
  Step.prime 754027, Step.prime 754043, Step.prime 754067, Step.prime 754093,
  Step.prime 754121, Step.prime 754133, Step.prime 754157, Step.prime 754183,
  Step.prime 754211, Step.prime 754223, Step.prime 754249, Step.prime 754267,
  Step.prime 754289, Step.prime 754301,
  Step.gap 754304 754333 251443 754329 [(188579, 754316, 1), (188579, 754316, 2)],
  Step.prime 754333, Step.prime 754343, Step.prime 754367, Step.prime 754381,
  Step.prime 754399, Step.prime 754427, Step.prime 754451, Step.prime 754463,
  Step.prime 754489, Step.prime 754513, Step.prime 754531, Step.prime 754549,
  Step.prime 754577, Step.prime 754597,
  Step.gap 754598 754627 251539 754617 [(188653, 754612, 1), (188653, 754612, 2)],
  Step.prime 754627, Step.prime 754651,
  Step.gap 754674 754703 377339 754678 [(30187, 754675, 12)],
  Step.prime 754703, Step.prime 754723, Step.prime 754751, Step.prime 754771,
  Step.prime 754781,
  Step.gap 754782 754811 377393 754786 [(150961, 754805, 2)],
  Step.prime 754811, Step.prime 754829,
  Step.gap 754832 754861 251611 754833 [(188711, 754844, 1), (188711, 754844, 2)],
  Step.prime 754861, Step.prime 754877, Step.prime 754903, Step.prime 754931,
  Step.prime 754939, Step.prime 754967, Step.prime 754993, Step.prime 755009,
  Step.prime 755033, Step.prime 755057
]

private lemma cert_chunk2 : checkChunk 753329 chunk2 755057 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 755081, Step.prime 755107,
  Step.gap 755108 755137 377563 755126 [(251707, 755121, 1)],
  Step.prime 755137, Step.prime 755147, Step.prime 755173,
  Step.gap 755174 755203 377599 755198 [(83911, 755199, 4)],
  Step.prime 755203, Step.prime 755213, Step.prime 755239, Step.prime 755267,
  Step.prime 755273,
  Step.gap 755280 755309 251761 755283 [(151057, 755285, 1), (151057, 755285, 3)],
  Step.prime 755309, Step.prime 755333, Step.prime 755357, Step.prime 755371,
  Step.prime 755399, Step.prime 755413, Step.prime 755441, Step.prime 755449,
  Step.prime 755473, Step.prime 755483, Step.prime 755509,
  Step.gap 755510 755539 377761 755522 [(251843, 755529, 1)],
  Step.prime 755539, Step.prime 755567, Step.prime 755593, Step.prime 755617,
  Step.prime 755627,
  Step.gap 755634 755663 377827 755654 [(251879, 755637, 1)],
  Step.prime 755663, Step.prime 755681, Step.prime 755707, Step.prime 755719,
  Step.prime 755737, Step.prime 755759, Step.prime 755771, Step.prime 755791,
  Step.prime 755813,
  Step.gap 755832 755861 251947 755841 [(5683, 755839, 44), (5683, 755839, 88)],
  Step.prime 755861, Step.prime 755879, Step.prime 755903,
  Step.gap 755930 755959 188983 755932 [(22907, 755931, 8), (22907, 755931, 16), (22907, 755931, 24)],
  Step.prime 755959, Step.prime 755977,
  Step.gap 755982 756011 377999 755998 [(252001, 756003, 1)],
  Step.prime 756011, Step.prime 756023, Step.prime 756043, Step.prime 756053,
  Step.gap 756068 756097 378041 756082 [(108011, 756077, 3)],
  Step.prime 756097, Step.prime 756101, Step.prime 756127, Step.prime 756149,
  Step.prime 756167, Step.prime 756191, Step.prime 756199, Step.prime 756227,
  Step.prime 756253, Step.prime 756281, Step.prime 756293, Step.prime 756319,
  Step.prime 756331,
  Step.gap 756344 756373 378179 756358 [(50423, 756345, 7)],
  Step.prime 756373,
  Step.gap 756374 756403 378193 756386 [(151279, 756395, 2)],
  Step.prime 756403, Step.prime 756421, Step.prime 756443, Step.prime 756467,
  Step.gap 756489 756527 252163 756489 [(18451, 756491, 13), (18451, 756491, 27)],
  Step.gap 756498 756527 378253 756506 [(252169, 756507, 1)],
  Step.prime 756527, Step.prime 756541, Step.prime 756563, Step.prime 756571,
  Step.prime 756593, Step.prime 756607, Step.prime 756629, Step.prime 756649
]

private lemma cert_chunk3 : checkChunk 755057 chunk3 756649 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 756673, Step.prime 756689, Step.prime 756709, Step.prime 756727,
  Step.prime 756739,
  Step.gap 756744 756773 378379 756758 [(252253, 756759, 1)],
  Step.prime 756773, Step.prime 756799,
  Step.gap 756800 756829 378407 756814 [(84089, 756801, 4)],
  Step.prime 756829, Step.prime 756853, Step.prime 756881, Step.prime 756887,
  Step.gap 756890 756919 378449 756898 [(151381, 756905, 2)],
  Step.prime 756919, Step.prime 756923,
  Step.gap 756932 756961 378467 756934 [(252313, 756939, 1)],
  Step.prime 756961, Step.prime 756971,
  Step.gap 756986 757019 378493 756986 [(24419, 756989, 15)],
  Step.gap 756990 757019 378503 757006 [(68819, 757009, 5)],
  Step.prime 757019, Step.prime 757039, Step.prime 757067,
  Step.gap 757080 757109 189271 757084 [(84121, 757089, 2), (84121, 757089, 4), (84121, 757089, 6)],
  Step.prime 757109, Step.prime 757111,
  Step.gap 757122 757151 378569 757138 [(108161, 757127, 3)],
  Step.prime 757151, Step.prime 757171, Step.prime 757181, Step.prime 757201,
  Step.gap 757212 757241 252409 757227 [(189307, 757228, 1), (189307, 757228, 2)],
  Step.prime 757241, Step.prime 757259, Step.prime 757271, Step.prime 757297,
  Step.prime 757319, Step.prime 757343, Step.prime 757363, Step.prime 757387,
  Step.prime 757409, Step.prime 757433, Step.prime 757457, Step.prime 757481,
  Step.prime 757507, Step.prime 757517, Step.prime 757543, Step.prime 757553,
  Step.prime 757579, Step.prime 757607, Step.prime 757633, Step.prime 757661,
  Step.gap 757664 757693 252559 757677 [(189421, 757684, 1), (189421, 757684, 2)],
  Step.prime 757693, Step.prime 757711, Step.prime 757727, Step.prime 757753,
  Step.prime 757763,
  Step.gap 757764 757793 378893 757786 [(252589, 757767, 1)],
  Step.prime 757793, Step.prime 757819, Step.prime 757829,
  Step.gap 757850 757879 378929 757858 [(252617, 757851, 1)],
  Step.prime 757879, Step.prime 757903, Step.prime 757927, Step.prime 757951,
  Step.gap 757964 757993 189493 757972 [(75797, 757970, 2), (44587, 757979, 8), (75797, 757970, 7)],
  Step.prime 757993, Step.prime 758003, Step.prime 758029, Step.prime 758053,
  Step.prime 758071, Step.prime 758099, Step.prime 758111, Step.prime 758137,
  Step.prime 758159, Step.prime 758179, Step.prime 758203, Step.prime 758231,
  Step.prime 758243, Step.prime 758269, Step.prime 758279
]

private lemma cert_chunk4 : checkChunk 756649 chunk4 758279 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 758299, Step.prime 758323, Step.prime 758341, Step.prime 758363,
  Step.prime 758383, Step.prime 758411, Step.prime 758431, Step.prime 758453,
  Step.gap 758462 758491 252827 758481 [(189619, 758476, 1), (189619, 758476, 2)],
  Step.prime 758491, Step.prime 758519, Step.prime 758521,
  Step.gap 758522 758551 379273 758546 [(30341, 758525, 12)],
  Step.prime 758551, Step.prime 758579, Step.prime 758599, Step.prime 758617,
  Step.prime 758633,
  Step.gap 758642 758671 252887 758661 [(189661, 758644, 1), (189661, 758644, 2)],
  Step.prime 758671, Step.prime 758699, Step.prime 758713, Step.prime 758741,
  Step.prime 758767, Step.prime 758789,
  Step.gap 758790 758819 379399 758798 [(252937, 758811, 1)],
  Step.prime 758819, Step.prime 758837, Step.prime 758851, Step.prime 758867,
  Step.prime 758893, Step.prime 758899,
  Step.gap 758900 758929 379459 758918 [(252971, 758913, 1)],
  Step.prime 758929, Step.prime 758957, Step.prime 758971, Step.prime 758987,
  Step.prime 759001, Step.prime 759029, Step.prime 759053,
  Step.gap 759060 759089 379541 759082 [(151813, 759065, 2)],
  Step.prime 759089, Step.prime 759113, Step.prime 759131, Step.prime 759149,
  Step.prime 759173, Step.prime 759193,
  Step.gap 759194 759223 379607 759214 [(151841, 759205, 2)],
  Step.prime 759223, Step.prime 759229,
  Step.gap 759234 759263 253081 759243 [(151849, 759245, 1), (151849, 759245, 3)],
  Step.prime 759263, Step.prime 759287, Step.prime 759313, Step.prime 759329,
  Step.gap 759330 759359 379679 759358 [(151871, 759355, 2)],
  Step.prime 759359, Step.prime 759377, Step.prime 759401,
  Step.gap 759402 759431 379703 759406 [(151883, 759415, 2)],
  Step.prime 759431, Step.prime 759457, Step.prime 759467, Step.prime 759491,
  Step.prime 759503, Step.prime 759523, Step.prime 759547, Step.prime 759571,
  Step.prime 759599, Step.prime 759623, Step.prime 759641, Step.prime 759659,
  Step.prime 759673, Step.prime 759701, Step.prime 759727, Step.prime 759739,
  Step.prime 759763,
  Step.gap 759768 759797 379889 759778 [(108541, 759787, 3)],
  Step.prime 759797, Step.prime 759821, Step.prime 759833,
  Step.gap 759852 759881 379931 759862 [(1487, 759857, 255)],
  Step.prime 759881, Step.prime 759893
]

private lemma cert_chunk5 : checkChunk 758279 chunk5 759893 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 759911, Step.prime 759929, Step.prime 759953, Step.prime 759973,
  Step.gap 759978 760007 379999 759998 [(108571, 759997, 3)],
  Step.prime 760007,
  Step.gap 760014 760043 253343 760029 [(152003, 760015, 1), (152003, 760015, 3)],
  Step.prime 760043, Step.prime 760063, Step.prime 760079, Step.prime 760103,
  Step.prime 760129, Step.prime 760153, Step.prime 760169, Step.prime 760187,
  Step.prime 760211, Step.prime 760237, Step.prime 760261, Step.prime 760289,
  Step.prime 760301, Step.prime 760321, Step.prime 760343, Step.prime 760367,
  Step.prime 760373,
  Step.gap 760382 760411 380201 760402 [(152077, 760385, 2)],
  Step.prime 760411, Step.prime 760433, Step.prime 760457, Step.prime 760477,
  Step.prime 760499, Step.prime 760519, Step.prime 760537, Step.prime 760561,
  Step.prime 760579, Step.prime 760607, Step.prime 760621, Step.prime 760649,
  Step.prime 760657,
  Step.gap 760664 760693 380333 760666 [(33073, 760679, 11)],
  Step.prime 760693,
  Step.gap 760694 760723 253573 760719 [(95089, 760712, 2), (95089, 760712, 5)],
  Step.prime 760723, Step.prime 760729,
  Step.gap 760730 760759 380377 760754 [(152147, 760735, 2)],
  Step.prime 760759, Step.prime 760783, Step.prime 760807, Step.prime 760813,
  Step.prime 760841, Step.prime 760847, Step.prime 760871, Step.prime 760897,
  Step.prime 760913, Step.prime 760939, Step.prime 760961,
  Step.gap 760964 760993 380483 760966 [(253661, 760983, 1)],
  Step.prime 760993, Step.prime 761009, Step.prime 761023, Step.prime 761051,
  Step.prime 761069, Step.prime 761087, Step.prime 761113, Step.prime 761129,
  Step.prime 761153, Step.prime 761179, Step.prime 761207, Step.prime 761227,
  Step.prime 761251, Step.prime 761263, Step.prime 761291, Step.prime 761297,
  Step.gap 761318 761347 190331 761324 [(10151, 761325, 18), (10151, 761325, 37), (10151, 761325, 56)],
  Step.prime 761347, Step.prime 761363, Step.prime 761389, Step.prime 761417,
  Step.prime 761443, Step.prime 761471, Step.prime 761489,
  Step.gap 761492 761521 380753 761506 [(50767, 761505, 7)],
  Step.prime 761521, Step.prime 761543, Step.prime 761567
]

private lemma cert_chunk6 : checkChunk 759893 chunk6 761567 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 761591, Step.prime 761611, Step.prime 761633,
  Step.gap 761640 761669 126943 761658 [(84629, 761661, 1), (54403, 761642, 4), (84629, 761661, 4), (54403, 761642, 9), (84629, 761661, 7)],
  Step.prime 761669, Step.prime 761689, Step.prime 761713, Step.prime 761731,
  Step.gap 761744 761773 380879 761758 [(253919, 761757, 1)],
  Step.prime 761773, Step.prime 761779, Step.prime 761807, Step.prime 761833,
  Step.prime 761861, Step.prime 761879, Step.prime 761897,
  Step.gap 761898 761927 380957 761914 [(253969, 761907, 1)],
  Step.prime 761927, Step.prime 761939, Step.prime 761963, Step.prime 761983,
  Step.prime 762007, Step.prime 762031, Step.prime 762053, Step.prime 762061,
  Step.gap 762072 762101 381037 762074 [(254027, 762081, 1)],
  Step.prime 762101, Step.prime 762121,
  Step.gap 762148 762187 190537 762148 [(5081, 762150, 37), (641, 762149, 594), (5081, 762150, 112)],
  Step.gap 762158 762187 254053 762159 [(190543, 762172, 1), (190543, 762172, 2)],
  Step.prime 762187, Step.prime 762211, Step.prime 762239, Step.prime 762257,
  Step.prime 762277,
  Step.gap 762290 762319 190573 762292 [(152461, 762305, 1), (152461, 762305, 2), (152461, 762305, 3)],
  Step.prime 762319, Step.prime 762329,
  Step.gap 762338 762367 381169 762338 [(254119, 762357, 1)],
  Step.prime 762367, Step.prime 762389, Step.prime 762409,
  Step.gap 762430 762479 76243 762430 [(16943, 762435, 4), (8111, 762434, 18), (16943, 762435, 13), (8111, 762434, 37), (16943, 762435, 22), (8111, 762434, 56), (16943, 762435, 31), (8111, 762434, 75), (16943, 762435, 40)],
  Step.gap 762450 762479 190613 762452 [(40129, 762451, 4), (40129, 762451, 9), (40129, 762451, 14)],
  Step.prime 762479, Step.prime 762499,
  Step.gap 762500 762529 381253 762506 [(152501, 762505, 2)],
  Step.prime 762529, Step.prime 762557, Step.prime 762583, Step.prime 762599,
  Step.gap 762618 762647 254209 762627 [(190657, 762628, 1), (190657, 762628, 2)],
  Step.prime 762647, Step.prime 762667,
  Step.gap 762692 762721 381347 762694 [(152539, 762695, 2)],
  Step.prime 762721, Step.prime 762743, Step.prime 762761, Step.prime 762779,
  Step.prime 762791, Step.prime 762809, Step.prime 762823, Step.prime 762847,
  Step.prime 762871, Step.prime 762899, Step.prime 762919,
  Step.gap 762930 762959 381467 762934 [(108991, 762937, 3)],
  Step.prime 762959, Step.prime 762973, Step.prime 763001, Step.prime 763027,
  Step.prime 763043, Step.prime 763067, Step.prime 763093, Step.prime 763111,
  Step.prime 763123, Step.prime 763141, Step.prime 763159, Step.prime 763183,
  Step.prime 763201, Step.prime 763223, Step.prime 763237, Step.prime 763261
]

private lemma cert_chunk7 : checkChunk 761567 chunk7 763261 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 763271,
  Step.gap 763274 763303 381637 763274 [(152657, 763285, 2)],
  Step.prime 763303, Step.prime 763307,
  Step.gap 763310 763339 381659 763318 [(254437, 763311, 1)],
  Step.prime 763339, Step.prime 763349, Step.prime 763369, Step.prime 763391,
  Step.prime 763417, Step.prime 763429, Step.prime 763457, Step.prime 763481,
  Step.prime 763493, Step.prime 763513, Step.prime 763523, Step.prime 763549,
  Step.prime 763573, Step.prime 763601, Step.prime 763627, Step.prime 763649,
  Step.prime 763673, Step.prime 763699,
  Step.gap 763710 763739 381859 763718 [(109103, 763721, 3)],
  Step.prime 763739, Step.prime 763757, Step.prime 763771, Step.prime 763787,
  Step.prime 763811, Step.prime 763823, Step.prime 763843, Step.prime 763859,
  Step.prime 763883, Step.prime 763907, Step.prime 763927, Step.prime 763943,
  Step.prime 763967,
  Step.gap 763970 763999 381991 763982 [(254663, 763989, 1)],
  Step.prime 763999, Step.prime 764021, Step.prime 764041, Step.prime 764059,
  Step.prime 764081, Step.prime 764089, Step.prime 764111, Step.prime 764131,
  Step.prime 764149, Step.prime 764171, Step.prime 764189, Step.prime 764209,
  Step.prime 764233, Step.prime 764261, Step.prime 764273, Step.prime 764293,
  Step.prime 764321, Step.prime 764341, Step.prime 764369, Step.prime 764381,
  Step.prime 764399,
  Step.gap 764402 764431 254803 764409 [(109201, 764407, 2), (109201, 764407, 4)],
  Step.prime 764431, Step.prime 764459, Step.prime 764471,
  Step.gap 764472 764501 382241 764482 [(254833, 764499, 1)],
  Step.prime 764501, Step.prime 764521, Step.prime 764539, Step.prime 764563,
  Step.prime 764591, Step.prime 764611, Step.prime 764629, Step.prime 764657,
  Step.prime 764683, Step.prime 764689, Step.prime 764717, Step.prime 764723,
  Step.gap 764746 764783 382373 764746 [(19609, 764751, 19)],
  Step.gap 764754 764783 191189 764756 [(152953, 764765, 1), (152953, 764765, 2), (152953, 764765, 3)],
  Step.prime 764783, Step.prime 764809, Step.prime 764837, Step.prime 764857,
  Step.gap 764858 764887 382429 764858 [(254959, 764877, 1)],
  Step.prime 764887
]

private lemma cert_chunk8 : checkChunk 763261 chunk8 764887 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 764903,
  Step.gap 764918 764947 382463 764926 [(254977, 764931, 1)],
  Step.prime 764947, Step.prime 764971, Step.prime 764999, Step.prime 765007,
  Step.prime 765031, Step.prime 765059,
  Step.gap 765062 765091 382541 765082 [(255023, 765069, 1)],
  Step.prime 765091, Step.prime 765109, Step.prime 765137, Step.prime 765151,
  Step.prime 765169, Step.prime 765181, Step.prime 765209, Step.prime 765229,
  Step.prime 765257, Step.prime 765283, Step.prime 765307, Step.prime 765329,
  Step.prime 765353, Step.prime 765379, Step.prime 765389, Step.prime 765409,
  Step.prime 765437, Step.prime 765461, Step.prime 765487, Step.prime 765503,
  Step.prime 765521, Step.prime 765539,
  Step.gap 765548 765577 382777 765554 [(153113, 765565, 2)],
  Step.prime 765577, Step.prime 765587, Step.prime 765613, Step.prime 765623,
  Step.prime 765649, Step.prime 765673,
  Step.gap 765678 765707 382847 765694 [(153137, 765685, 2)],
  Step.prime 765707, Step.prime 765727, Step.prime 765749, Step.prime 765773,
  Step.prime 765781,
  Step.gap 765794 765823 191449 765796 [(36467, 765807, 5), (36467, 765807, 10), (36467, 765807, 15)],
  Step.prime 765823, Step.prime 765851, Step.prime 765859, Step.prime 765881,
  Step.prime 765907, Step.prime 765931, Step.prime 765953, Step.prime 765971,
  Step.prime 765991,
  Step.gap 765992 766021 382999 765998 [(12983, 765997, 29)],
  Step.prime 766021, Step.prime 766049, Step.prime 766067, Step.prime 766091,
  Step.prime 766111, Step.prime 766127,
  Step.gap 766134 766163 383077 766154 [(255383, 766149, 1)],
  Step.prime 766163, Step.prime 766187, Step.prime 766211, Step.prime 766237,
  Step.prime 766261, Step.prime 766277, Step.prime 766301, Step.prime 766321,
  Step.prime 766333, Step.prime 766361, Step.prime 766387, Step.prime 766399,
  Step.prime 766421, Step.prime 766439, Step.prime 766457, Step.prime 766477,
  Step.prime 766501, Step.prime 766511, Step.prime 766531, Step.prime 766559,
  Step.prime 766583, Step.prime 766609
]

private lemma cert_chunk9 : checkChunk 764887 chunk9 766609 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 766637, Step.prime 766651, Step.prime 766679, Step.prime 766687,
  Step.gap 766692 766721 383347 766694 [(255571, 766713, 1)],
  Step.prime 766721, Step.prime 766739, Step.prime 766763, Step.prime 766769,
  Step.prime 766793, Step.prime 766817,
  Step.gap 766832 766861 383419 766838 [(255613, 766839, 1)],
  Step.prime 766861, Step.prime 766877, Step.prime 766901, Step.prime 766907,
  Step.gap 766908 766937 383459 766918 [(255641, 766923, 1)],
  Step.prime 766937, Step.prime 766957, Step.prime 766967,
  Step.gap 766970 766999 383489 766978 [(255659, 766977, 1)],
  Step.prime 766999, Step.prime 767017, Step.prime 767029, Step.prime 767051,
  Step.prime 767071, Step.prime 767093, Step.prime 767111, Step.prime 767131,
  Step.prime 767153, Step.prime 767167,
  Step.gap 767174 767203 383587 767174 [(153437, 767185, 2)],
  Step.prime 767203,
  Step.gap 767214 767243 383611 767222 [(255743, 767229, 1)],
  Step.prime 767243,
  Step.gap 767250 767279 383633 767266 [(255757, 767271, 1)],
  Step.prime 767279, Step.prime 767293, Step.prime 767321, Step.prime 767339,
  Step.prime 767359, Step.prime 767381, Step.prime 767399, Step.prime 767423,
  Step.prime 767443, Step.prime 767471, Step.prime 767489, Step.prime 767513,
  Step.prime 767539, Step.prime 767551,
  Step.gap 767558 767587 255859 767577 [(95947, 767576, 2), (95947, 767576, 5)],
  Step.prime 767587, Step.prime 767603, Step.prime 767623, Step.prime 767647,
  Step.gap 767648 767677 383837 767674 [(255887, 767661, 1)],
  Step.prime 767677, Step.prime 767681, Step.prime 767707, Step.prime 767729,
  Step.prime 767749, Step.prime 767773, Step.prime 767783,
  Step.gap 767784 767813 191953 767812 [(153557, 767785, 1), (153557, 767785, 2), (153557, 767785, 3)],
  Step.prime 767813, Step.prime 767831, Step.prime 767857, Step.prime 767881,
  Step.prime 767909,
  Step.gap 767922 767951 383969 767938 [(255977, 767931, 1)],
  Step.prime 767951, Step.prime 767957,
  Step.gap 767984 768013 51199 767985 [(6857, 767984, 7), (6857, 767984, 14), (6857, 767984, 22), (6857, 767984, 29), (6857, 767984, 37), (6857, 767984, 44), (6857, 767984, 52), (6857, 767984, 59), (6857, 767984, 67), (6857, 767984, 74), (6857, 767984, 82), (6857, 767984, 89), (6857, 767984, 97), (6857, 767984, 104)],
  Step.prime 768013, Step.prime 768041, Step.prime 768059, Step.prime 768073,
  Step.prime 768101, Step.prime 768127, Step.prime 768139, Step.prime 768167,
  Step.prime 768193, Step.prime 768221, Step.prime 768241
]

private lemma cert_chunk10 : checkChunk 766609 chunk10 768241 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 768263,
  Step.gap 768272 768301 384143 768286 [(256093, 768279, 1)],
  Step.prime 768301, Step.prime 768329, Step.prime 768353, Step.prime 768377,
  Step.prime 768401, Step.prime 768419, Step.prime 768437, Step.prime 768461,
  Step.prime 768479, Step.prime 768503,
  Step.gap 768512 768541 384259 768518 [(109789, 768523, 3)],
  Step.prime 768541, Step.prime 768563, Step.prime 768589, Step.prime 768613,
  Step.prime 768641, Step.prime 768653, Step.prime 768671,
  Step.gap 768698 768727 85411 768699 [(54907, 768698, 1), (54907, 768698, 3), (54907, 768698, 4), (54907, 768698, 6), (54907, 768698, 7), (54907, 768698, 9), (54907, 768698, 10), (54907, 768698, 12)],
  Step.prime 768727, Step.prime 768751, Step.prime 768773, Step.prime 768799,
  Step.prime 768811,
  Step.gap 768812 768841 384407 768814 [(256279, 768837, 1)],
  Step.prime 768841, Step.prime 768869, Step.prime 768881,
  Step.gap 768894 768923 256301 768903 [(109843, 768901, 2), (109843, 768901, 4)],
  Step.prime 768923, Step.prime 768941, Step.prime 768953, Step.prime 768979,
  Step.prime 769007, Step.prime 769033, Step.prime 769057, Step.prime 769081,
  Step.prime 769091, Step.prime 769117, Step.prime 769123, Step.prime 769151,
  Step.prime 769169,
  Step.gap 769178 769207 384599 769198 [(256393, 769179, 1)],
  Step.prime 769207, Step.prime 769231, Step.prime 769259, Step.prime 769273,
  Step.prime 769297, Step.prime 769319, Step.prime 769339, Step.prime 769357,
  Step.gap 769358 769387 384691 769382 [(153877, 769385, 2)],
  Step.prime 769387, Step.prime 769411, Step.prime 769429, Step.prime 769453,
  Step.prime 769469, Step.prime 769487,
  Step.gap 769512 769541 384757 769514 [(241, 769513, 1596)],
  Step.prime 769541, Step.prime 769553, Step.prime 769579, Step.prime 769597,
  Step.prime 769619, Step.prime 769627,
  Step.gap 769632 769661 384827 769654 [(153929, 769645, 2)],
  Step.prime 769661, Step.prime 769687,
  Step.gap 769694 769723 384851 769702 [(256567, 769701, 1)],
  Step.prime 769723, Step.prime 769751,
  Step.gap 769752 769781 384889 769778 [(256589, 769767, 1)],
  Step.prime 769781, Step.prime 769807,
  Step.gap 769808 769837 384913 769826 [(256609, 769827, 1)],
  Step.prime 769837,
  Step.gap 769842 769871 192463 769852 [(128311, 769866, 1), (59219, 769847, 6), (128311, 769866, 4)],
  Step.prime 769871,
  Step.gap 769874 769903 384941 769882 [(21997, 769895, 17)],
  Step.prime 769903, Step.prime 769927
]

private lemma cert_chunk11 : checkChunk 768241 chunk11 769927 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 769943, Step.prime 769963, Step.prime 769987, Step.prime 769999,
  Step.prime 770027, Step.prime 770053, Step.prime 770069,
  Step.gap 770072 770101 385039 770078 [(256699, 770097, 1)],
  Step.prime 770101, Step.prime 770129,
  Step.gap 770138 770167 385079 770158 [(85571, 770139, 4)],
  Step.prime 770167, Step.prime 770191, Step.prime 770207, Step.prime 770233,
  Step.prime 770261, Step.prime 770281, Step.prime 770309, Step.prime 770311,
  Step.gap 770324 770353 192583 770332 [(154067, 770335, 1), (154067, 770335, 2), (154067, 770335, 3)],
  Step.prime 770353, Step.prime 770359, Step.prime 770387, Step.prime 770401,
  Step.prime 770417, Step.prime 770437, Step.prime 770459,
  Step.gap 770474 770503 154097 770485 [(128413, 770478, 1), (128413, 770478, 2), (128413, 770478, 3), (128413, 770478, 4)],
  Step.prime 770503, Step.prime 770527, Step.prime 770551, Step.prime 770579,
  Step.prime 770597, Step.prime 770611, Step.prime 770639, Step.prime 770663,
  Step.prime 770669,
  Step.gap 770696 770741 96337 770696 [(4507, 770697, 21), (4507, 770697, 42), (4507, 770697, 64), (4507, 770697, 85), (4507, 770697, 106), (4507, 770697, 128), (4507, 770697, 149)],
  Step.gap 770712 770741 55051 770714 [(30829, 770725, 1), (30829, 770725, 3), (30829, 770725, 5), (30829, 770725, 7), (30829, 770725, 8), (30829, 770725, 10), (30829, 770725, 12), (30829, 770725, 14), (30829, 770725, 16), (30829, 770725, 17), (30829, 770725, 19), (30829, 770725, 21), (30829, 770725, 23)],
  Step.prime 770741, Step.prime 770767, Step.prime 770789, Step.prime 770813,
  Step.prime 770839, Step.prime 770867, Step.prime 770881, Step.prime 770909,
  Step.prime 770929, Step.prime 770951, Step.prime 770971, Step.prime 770993,
  Step.prime 771019, Step.prime 771047, Step.prime 771073, Step.prime 771091,
  Step.prime 771109,
  Step.gap 771114 771143 385559 771118 [(110161, 771127, 3)],
  Step.prime 771143, Step.prime 771163, Step.prime 771181, Step.prime 771209,
  Step.prime 771233,
  Step.gap 771240 771269 385631 771262 [(33533, 771259, 11)],
  Step.prime 771269, Step.prime 771293, Step.prime 771301,
  Step.gap 771320 771349 385663 771326 [(257107, 771321, 1)],
  Step.prime 771349, Step.prime 771359,
  Step.gap 771360 771389 257123 771369 [(192847, 771388, 1), (192847, 771388, 2)],
  Step.prime 771389, Step.prime 771403, Step.prime 771431, Step.prime 771439,
  Step.prime 771461, Step.prime 771481, Step.prime 771509, Step.prime 771527,
  Step.prime 771553, Step.prime 771569, Step.prime 771587, Step.prime 771607,
  Step.prime 771629, Step.prime 771653
]

private lemma cert_chunk12 : checkChunk 769927 chunk12 771653 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 771679, Step.prime 771703,
  Step.gap 771710 771739 385859 771718 [(257239, 771717, 1)],
  Step.prime 771739, Step.prime 771763, Step.prime 771781, Step.prime 771809,
  Step.gap 771824 771853 110261 771827 [(96479, 771832, 1), (96479, 771832, 2), (96479, 771832, 3), (96479, 771832, 4), (96479, 771832, 5), (96479, 771832, 6)],
  Step.prime 771853, Step.prime 771877, Step.prime 771899, Step.prime 771917,
  Step.prime 771941, Step.prime 771961, Step.prime 771973, Step.prime 772001,
  Step.prime 772019,
  Step.gap 772032 772061 386017 772034 [(154409, 772045, 2)],
  Step.prime 772061, Step.prime 772081, Step.prime 772097,
  Step.gap 772098 772127 386051 772102 [(257371, 772113, 1)],
  Step.prime 772127, Step.prime 772147, Step.prime 772169, Step.prime 772181,
  Step.prime 772207, Step.prime 772231,
  Step.gap 772244 772273 386129 772258 [(110321, 772247, 3)],
  Step.prime 772273, Step.prime 772297, Step.prime 772313, Step.prime 772339,
  Step.prime 772367, Step.prime 772393, Step.prime 772403,
  Step.gap 772410 772439 257473 772419 [(96553, 772424, 2), (96553, 772424, 5)],
  Step.prime 772439, Step.prime 772459, Step.prime 772477, Step.prime 772493,
  Step.prime 772517, Step.prime 772537,
  Step.gap 772538 772567 386279 772558 [(257519, 772557, 1)],
  Step.prime 772567, Step.prime 772591, Step.prime 772619, Step.prime 772631,
  Step.prime 772657, Step.prime 772669, Step.prime 772697, Step.prime 772721,
  Step.gap 772728 772757 386371 772742 [(70249, 772739, 5)],
  Step.prime 772757, Step.prime 772771, Step.prime 772789,
  Step.gap 772814 772843 55201 772814 [(51521, 772815, 1), (51521, 772815, 2), (51521, 772815, 3), (51521, 772815, 4), (51521, 772815, 5), (51521, 772815, 6), (51521, 772815, 7), (51521, 772815, 8), (51521, 772815, 9), (51521, 772815, 10), (51521, 772815, 11), (51521, 772815, 12), (51521, 772815, 13)],
  Step.prime 772843, Step.prime 772867,
  Step.gap 772874 772903 386437 772874 [(257627, 772881, 1)],
  Step.prime 772903, Step.prime 772921, Step.prime 772949, Step.prime 772963,
  Step.prime 772991,
  Step.gap 772992 773021 386501 773002 [(257671, 773013, 1)],
  Step.prime 773021, Step.prime 773039, Step.prime 773063, Step.prime 773083,
  Step.prime 773093, Step.prime 773117,
  Step.gap 773118 773147 386569 773138 [(257713, 773139, 1)],
  Step.prime 773147, Step.prime 773159,
  Step.gap 773178 773207 85909 773181 [(70289, 773179, 1), (70289, 773179, 2), (70289, 773179, 3), (70289, 773179, 4), (70289, 773179, 6), (70289, 773179, 7), (70289, 773179, 8), (70289, 773179, 9)],
  Step.prime 773207, Step.prime 773231, Step.prime 773251, Step.prime 773273,
  Step.prime 773299, Step.prime 773317, Step.prime 773341, Step.prime 773363
]

private lemma cert_chunk13 : checkChunk 771653 chunk13 773363 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 773387, Step.prime 773407, Step.prime 773417,
  Step.gap 773418 773447 386723 773446 [(110491, 773437, 3)],
  Step.prime 773447, Step.prime 773473, Step.prime 773501,
  Step.gap 773504 773533 257837 773511 [(193381, 773524, 1), (193381, 773524, 2)],
  Step.prime 773533, Step.prime 773561, Step.prime 773579, Step.prime 773603,
  Step.prime 773611,
  Step.gap 773628 773657 257879 773637 [(154727, 773635, 1), (154727, 773635, 3)],
  Step.prime 773657, Step.prime 773683, Step.prime 773693, Step.prime 773719,
  Step.prime 773723,
  Step.gap 773735 773767 154747 773735 [(33641, 773743, 4), (33641, 773743, 9), (33641, 773743, 13), (33641, 773743, 18)],
  Step.gap 773738 773767 257921 773763 [(193441, 773764, 1), (193441, 773764, 2)],
  Step.prime 773767, Step.prime 773779, Step.prime 773803, Step.prime 773831,
  Step.prime 773849, Step.prime 773869, Step.prime 773897, Step.prime 773909,
  Step.prime 773933, Step.prime 773953,
  Step.gap 773958 773987 386989 773978 [(257993, 773979, 1)],
  Step.prime 773987, Step.prime 774001, Step.prime 774023, Step.prime 774047,
  Step.prime 774073, Step.prime 774083, Step.prime 774107, Step.prime 774133,
  Step.prime 774161, Step.prime 774181, Step.prime 774199, Step.prime 774223,
  Step.prime 774239,
  Step.gap 774254 774283 110609 774263 [(86029, 774261, 1), (86029, 774261, 2), (86029, 774261, 3), (86029, 774261, 5), (86029, 774261, 6), (86029, 774261, 7)],
  Step.prime 774283, Step.prime 774289, Step.prime 774317, Step.prime 774343,
  Step.gap 774348 774377 258119 774357 [(154873, 774365, 1), (154873, 774365, 3)],
  Step.prime 774377,
  Step.gap 774398 774427 387203 774406 [(110629, 774403, 3)],
  Step.prime 774427, Step.prime 774439, Step.prime 774467, Step.prime 774491,
  Step.prime 774511, Step.prime 774523, Step.prime 774551, Step.prime 774577,
  Step.prime 774601, Step.prime 774629, Step.prime 774643, Step.prime 774671,
  Step.prime 774691, Step.prime 774703,
  Step.gap 774704 774733 258241 774723 [(193679, 774716, 1), (193679, 774716, 2)],
  Step.prime 774733, Step.prime 774757, Step.prime 774779, Step.prime 774803,
  Step.prime 774821, Step.prime 774833, Step.prime 774857, Step.prime 774863,
  Step.gap 774872 774901 387437 774874 [(51659, 774885, 7)],
  Step.prime 774901, Step.prime 774929, Step.prime 774931, Step.prime 774959,
  Step.gap 774968 774997 387493 774986 [(258329, 774987, 1)],
  Step.prime 774997, Step.prime 775007
]

private lemma cert_chunk14 : checkChunk 773363 chunk14 775000 = true := by
  decide +kernel

private lemma erdos_677_m_750000_to_774999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 750000 ≤ m → m < 775000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 751609
  · exact checkChunk_sound chunk0 750000 751609 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 753329
    · exact checkChunk_sound chunk1 751609 753329 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 755057
      · exact checkChunk_sound chunk2 753329 755057 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 756649
        · exact checkChunk_sound chunk3 755057 756649 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 758279
          · exact checkChunk_sound chunk4 756649 758279 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 759893
            · exact checkChunk_sound chunk5 758279 759893 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 761567
              · exact checkChunk_sound chunk6 759893 761567 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 763261
                · exact checkChunk_sound chunk7 761567 763261 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 764887
                  · exact checkChunk_sound chunk8 763261 764887 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 766609
                    · exact checkChunk_sound chunk9 764887 766609 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 768241
                      · exact checkChunk_sound chunk10 766609 768241 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 769927
                        · exact checkChunk_sound chunk11 768241 769927 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 771653
                          · exact checkChunk_sound chunk12 769927 771653 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 773363
                            · exact checkChunk_sound chunk13 771653 773363 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 773363 775000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_750000_to_774999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
