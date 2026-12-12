import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [725000, 750000)` for all `29 <= k` using a 1254-step
prime-ladder and multi-witness gap certificate (1056 prime steps, 198 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 435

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 751000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 435) * (3 + 2 * 435) := by omega
    have hnodiv := noDivFrom_sound n 435 3 h (by omega) hbound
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
    decide (p2 < 751000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 751000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 751000) &&
    isPrimeFast pNext &&
    decide (p1 < 751000) && isPrimeFast p1 &&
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
  Step.prime 725009,
  Step.gap 725012 725041 241679 725037 [(181253, 725012, 1), (181253, 725012, 2)],
  Step.prime 725041, Step.prime 725057, Step.prime 725077, Step.prime 725099,
  Step.prime 725119, Step.prime 725147, Step.prime 725161, Step.prime 725189,
  Step.prime 725209,
  Step.gap 725231 725273 55787 725231 [(7883, 725236, 7), (7883, 725236, 14), (7883, 725236, 21), (7883, 725236, 28), (7883, 725236, 35), (7883, 725236, 42), (7883, 725236, 49), (7883, 725236, 56), (7883, 725236, 63), (7883, 725236, 70), (7883, 725236, 77), (7883, 725236, 84)],
  Step.gap 725244 725273 362629 725258 [(26861, 725247, 13)],
  Step.prime 725273, Step.prime 725293, Step.prime 725321, Step.prime 725341,
  Step.prime 725359, Step.prime 725381, Step.prime 725399, Step.prime 725423,
  Step.prime 725449,
  Step.gap 725450 725479 241823 725469 [(145091, 725455, 1), (145091, 725455, 3)],
  Step.prime 725479, Step.prime 725507, Step.prime 725531, Step.prime 725537,
  Step.gap 725550 725579 103651 725557 [(48371, 725565, 2), (48371, 725565, 4), (48371, 725565, 6), (48371, 725565, 8), (48371, 725565, 10), (48371, 725565, 12)],
  Step.prime 725579, Step.prime 725603,
  Step.gap 725610 725639 241877 725631 [(90703, 725624, 2), (90703, 725624, 5)],
  Step.prime 725639, Step.prime 725663, Step.prime 725687,
  Step.gap 725694 725723 362851 725702 [(241903, 725709, 1)],
  Step.prime 725723, Step.prime 725749,
  Step.gap 725760 725789 241921 725763 [(103681, 725767, 2), (103681, 725767, 4)],
  Step.prime 725789, Step.prime 725807, Step.prime 725827,
  Step.gap 725832 725861 362927 725854 [(241951, 725853, 1)],
  Step.prime 725861, Step.prime 725867, Step.prime 725891, Step.prime 725909,
  Step.prime 725929, Step.prime 725953, Step.prime 725981, Step.prime 726007,
  Step.prime 726023, Step.prime 726043, Step.prime 726071, Step.prime 726097,
  Step.prime 726109, Step.prime 726137, Step.prime 726163, Step.prime 726191,
  Step.gap 726192 726221 242069 726207 [(181553, 726212, 1), (181553, 726212, 2)],
  Step.prime 726221,
  Step.gap 726248 726287 242083 726249 [(3947, 726248, 61), (3947, 726248, 122)],
  Step.gap 726258 726287 145253 726265 [(9949, 726277, 14), (9949, 726277, 29), (9949, 726277, 43), (9949, 726277, 58)],
  Step.prime 726287, Step.prime 726307, Step.prime 726331, Step.prime 726337,
  Step.gap 726338 726367 363179 726358 [(242119, 726357, 1)],
  Step.prime 726367, Step.prime 726391, Step.prime 726419, Step.prime 726431,
  Step.prime 726457, Step.prime 726469, Step.prime 726497, Step.prime 726521,
  Step.prime 726533, Step.prime 726559,
  Step.gap 726560 726589 90823 726584 [(51899, 726586, 1), (51899, 726586, 3), (51899, 726586, 5), (29063, 726575, 12), (51899, 726586, 8), (51899, 726586, 10), (51899, 726586, 12)],
  Step.prime 726589, Step.prime 726611, Step.prime 726629, Step.prime 726647,
  Step.prime 726659
]

private lemma cert_chunk0 : checkChunk 725000 chunk0 726659 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 726679, Step.prime 726707,
  Step.gap 726722 726751 363367 726734 [(242243, 726729, 1)],
  Step.prime 726751, Step.prime 726779, Step.prime 726797, Step.prime 726811,
  Step.prime 726839, Step.prime 726853,
  Step.gap 726864 726893 363439 726878 [(34613, 726873, 10)],
  Step.prime 726893, Step.prime 726917, Step.prime 726941, Step.prime 726953,
  Step.gap 726954 726983 363491 726982 [(145391, 726955, 2)],
  Step.prime 726983, Step.prime 727009, Step.prime 727021, Step.prime 727049,
  Step.prime 727063, Step.prime 727079,
  Step.gap 727092 727121 363551 727102 [(80789, 727101, 4)],
  Step.prime 727121, Step.prime 727123,
  Step.gap 727128 727157 363569 727138 [(242377, 727131, 1)],
  Step.prime 727157, Step.prime 727183, Step.prime 727211,
  Step.gap 727212 727241 363619 727238 [(242413, 727239, 1)],
  Step.prime 727241, Step.prime 727267, Step.prime 727289, Step.prime 727313,
  Step.prime 727327, Step.prime 727351, Step.prime 727369,
  Step.gap 727370 727399 363691 727382 [(145477, 727385, 2)],
  Step.prime 727399, Step.prime 727427, Step.prime 727451, Step.prime 727471,
  Step.prime 727499, Step.prime 727501,
  Step.gap 727512 727541 363761 727522 [(242509, 727527, 1)],
  Step.prime 727541, Step.prime 727561, Step.prime 727589, Step.prime 727613,
  Step.prime 727633,
  Step.gap 727638 727667 363829 727658 [(242551, 727653, 1)],
  Step.prime 727667, Step.prime 727691, Step.prime 727717, Step.prime 727733,
  Step.prime 727759, Step.prime 727781, Step.prime 727807, Step.prime 727823,
  Step.prime 727847,
  Step.gap 727848 727877 242621 727863 [(181967, 727868, 1), (181967, 727868, 2)],
  Step.prime 727877, Step.prime 727891,
  Step.gap 727904 727933 363959 727918 [(242639, 727917, 1)],
  Step.prime 727933, Step.prime 727949,
  Step.gap 727952 727981 363989 727978 [(242659, 727977, 1)],
  Step.prime 727981, Step.prime 728003, Step.prime 728027, Step.prime 728047,
  Step.prime 728069, Step.prime 728087, Step.prime 728113, Step.prime 728131,
  Step.gap 728144 728173 364079 728158 [(104021, 728147, 3)],
  Step.prime 728173, Step.prime 728191, Step.prime 728209,
  Step.gap 728232 728261 182059 728236 [(16183, 728235, 11), (16183, 728235, 22), (16183, 728235, 33)],
  Step.prime 728261, Step.prime 728281, Step.prime 728303, Step.prime 728317,
  Step.prime 728333
]

private lemma cert_chunk1 : checkChunk 726659 chunk1 728333 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 728340 728369 364171 728342 [(80929, 728361, 4)],
  Step.prime 728369, Step.prime 728383,
  Step.gap 728388 728417 242797 728391 [(182101, 728404, 1), (182101, 728404, 2)],
  Step.prime 728417, Step.prime 728437,
  Step.gap 728442 728471 364223 728446 [(242819, 728457, 1)],
  Step.prime 728471, Step.prime 728489,
  Step.gap 728492 728521 182129 728516 [(145703, 728515, 1), (145703, 728515, 2), (145703, 728515, 3)],
  Step.prime 728521, Step.prime 728537, Step.prime 728561, Step.prime 728579,
  Step.gap 728598 728627 364303 728606 [(242867, 728601, 1)],
  Step.prime 728627, Step.prime 728647, Step.prime 728659, Step.prime 728687,
  Step.prime 728713, Step.prime 728731, Step.prime 728747, Step.prime 728771,
  Step.gap 728780 728809 364393 728786 [(242927, 728781, 1)],
  Step.prime 728809, Step.prime 728837, Step.prime 728851, Step.prime 728873,
  Step.prime 728899, Step.prime 728927, Step.prime 728953, Step.prime 728971,
  Step.prime 728993, Step.prime 729019, Step.prime 729041, Step.prime 729059,
  Step.prime 729073,
  Step.gap 729101 729139 11047 729102 [(6689, 729101, 1), (6689, 729101, 3), (6689, 729101, 4), (6689, 729101, 6), (6689, 729101, 8), (6689, 729101, 9), (6689, 729101, 11), (6689, 729101, 13), (6689, 729101, 14), (6689, 729101, 16), (6689, 729101, 18), (6689, 729101, 19), (6689, 729101, 21), (6689, 729101, 23), (6689, 729101, 24), (6689, 729101, 26), (6689, 729101, 28), (6689, 729101, 29), (6689, 729101, 31), (6689, 729101, 33), (6689, 729101, 34), (6689, 729101, 36), (6689, 729101, 37), (6689, 729101, 39), (6689, 729101, 41), (6689, 729101, 42), (6689, 729101, 44), (6689, 729101, 46), (6689, 729101, 47), (6689, 729101, 49), (6689, 729101, 51), (6689, 729101, 52), (6689, 729101, 54), (6689, 729101, 56), (6689, 729101, 57), (6689, 729101, 59), (6689, 729101, 61), (6689, 729101, 62), (6689, 729101, 64), (6689, 729101, 66), (6689, 729101, 67), (6689, 729101, 69), (6689, 729101, 71), (6689, 729101, 72), (6689, 729101, 74), (6689, 729101, 75), (6689, 729101, 77), (6689, 729101, 79), (6689, 729101, 80), (6689, 729101, 82), (6689, 729101, 84), (6689, 729101, 85), (6689, 729101, 87), (6689, 729101, 89), (6689, 729101, 90), (6689, 729101, 92), (6689, 729101, 94), (6689, 729101, 95), (6689, 729101, 97), (6689, 729101, 99), (6689, 729101, 100), (6689, 729101, 102), (6689, 729101, 104), (6689, 729101, 105), (6689, 729101, 107)],
  Step.gap 729110 729139 182279 729116 [(145823, 729115, 1), (145823, 729115, 2), (145823, 729115, 3)],
  Step.prime 729139, Step.prime 729143,
  Step.gap 729144 729173 364583 729166 [(145829, 729145, 2)],
  Step.prime 729173, Step.prime 729199, Step.prime 729217,
  Step.gap 729228 729257 364621 729242 [(243077, 729231, 1)],
  Step.prime 729257, Step.prime 729271, Step.prime 729293, Step.prime 729301,
  Step.prime 729329, Step.prime 729331, Step.prime 729359, Step.prime 729373,
  Step.prime 729389, Step.prime 729413,
  Step.gap 729422 729451 364717 729434 [(81049, 729441, 4)],
  Step.prime 729451, Step.prime 729473, Step.prime 729497, Step.prime 729511,
  Step.prime 729527, Step.prime 729551, Step.prime 729577, Step.prime 729601,
  Step.prime 729613, Step.prime 729637, Step.prime 729661, Step.prime 729689,
  Step.prime 729713, Step.prime 729737, Step.prime 729761, Step.prime 729787,
  Step.prime 729791,
  Step.gap 729792 729821 364909 729818 [(145963, 729815, 2)],
  Step.prime 729821,
  Step.gap 729822 729851 364921 729842 [(145969, 729845, 2)],
  Step.prime 729851, Step.prime 729877,
  Step.gap 729878 729907 364943 729886 [(243301, 729903, 1)],
  Step.prime 729907, Step.prime 729931, Step.prime 729947
]

private lemma cert_chunk2 : checkChunk 728333 chunk2 729947 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.gap 729948 729977 364979 729958 [(145991, 729955, 2)],
  Step.prime 729977, Step.prime 730003, Step.prime 730021, Step.prime 730049,
  Step.prime 730069, Step.prime 730091, Step.prime 730111, Step.prime 730139,
  Step.prime 730157,
  Step.gap 730158 730187 365089 730178 [(243391, 730173, 1)],
  Step.prime 730187, Step.prime 730199, Step.prime 730217, Step.prime 730237,
  Step.prime 730253, Step.prime 730277, Step.prime 730297, Step.prime 730321,
  Step.prime 730339, Step.prime 730363,
  Step.gap 730368 730397 243461 730383 [(182593, 730372, 1), (182593, 730372, 2)],
  Step.prime 730397, Step.prime 730421, Step.prime 730447, Step.prime 730469,
  Step.prime 730487,
  Step.gap 730508 730537 365257 730514 [(18731, 730509, 19)],
  Step.prime 730537, Step.prime 730559, Step.prime 730573, Step.prime 730591,
  Step.prime 730619, Step.prime 730637, Step.prime 730663, Step.prime 730679,
  Step.gap 730698 730727 146141 730705 [(16993, 730699, 8), (16993, 730699, 17), (16993, 730699, 25), (16993, 730699, 34)],
  Step.prime 730727, Step.prime 730753, Step.prime 730781, Step.prime 730799,
  Step.prime 730823, Step.prime 730843, Step.prime 730867, Step.prime 730889,
  Step.prime 730913,
  Step.gap 730914 730943 365471 730942 [(243647, 730941, 1)],
  Step.prime 730943, Step.prime 730969, Step.prime 730993, Step.prime 730999,
  Step.gap 731004 731033 365513 731026 [(243673, 731019, 1)],
  Step.prime 731033, Step.prime 731057,
  Step.gap 731083 731113 19759 731083 [(8501, 731086, 2), (8501, 731086, 4), (8501, 731086, 6), (8501, 731086, 9), (8501, 731086, 11), (8501, 731086, 13), (8501, 731086, 16), (8501, 731086, 18), (8501, 731086, 20), (8501, 731086, 23), (8501, 731086, 25), (8501, 731086, 27), (8501, 731086, 30), (8501, 731086, 32), (8501, 731086, 34), (8501, 731086, 37), (8501, 731086, 39), (8501, 731086, 41), (8501, 731086, 44), (8501, 731086, 46), (8501, 731086, 48), (8501, 731086, 51), (8501, 731086, 53), (8501, 731086, 55), (8501, 731086, 58), (8501, 731086, 60), (8501, 731086, 62), (8501, 731086, 65), (8501, 731086, 67), (8501, 731086, 69), (8501, 731086, 72), (8501, 731086, 74), (8501, 731086, 76), (8501, 731086, 79), (8501, 731086, 81), (8501, 731086, 83)],
  Step.gap 731084 731113 243703 731109 [(182773, 731092, 1), (182773, 731092, 2)],
  Step.prime 731113, Step.prime 731141,
  Step.gap 731144 731173 182789 731156 [(81239, 731151, 2), (81239, 731151, 4), (81239, 731151, 6)],
  Step.prime 731173, Step.prime 731201, Step.prime 731219, Step.prime 731243,
  Step.prime 731267, Step.prime 731287, Step.prime 731299, Step.prime 731327,
  Step.prime 731333, Step.prime 731359, Step.prime 731369, Step.prime 731389,
  Step.prime 731413,
  Step.gap 731418 731447 243809 731427 [(182857, 731428, 1), (182857, 731428, 2)],
  Step.prime 731447,
  Step.gap 731454 731483 182867 731468 [(146291, 731455, 1), (146291, 731455, 2), (146291, 731455, 3)],
  Step.prime 731483, Step.prime 731509, Step.prime 731531, Step.prime 731539,
  Step.prime 731567, Step.prime 731593, Step.prime 731611, Step.prime 731639,
  Step.prime 731651
]

private lemma cert_chunk3 : checkChunk 729947 chunk3 731651 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 731652 731681 365839 731678 [(243889, 731667, 1)],
  Step.prime 731681, Step.prime 731683, Step.prime 731711, Step.prime 731737,
  Step.prime 731761, Step.prime 731779, Step.prime 731807, Step.prime 731831,
  Step.prime 731851, Step.prime 731869, Step.prime 731893, Step.prime 731921,
  Step.prime 731933, Step.prime 731957, Step.prime 731981, Step.prime 731999,
  Step.prime 732023, Step.prime 732041,
  Step.gap 732044 732073 366031 732062 [(244021, 732063, 1)],
  Step.prime 732073, Step.prime 732101,
  Step.gap 732104 732133 366053 732106 [(244043, 732129, 1)],
  Step.prime 732133, Step.prime 732157, Step.prime 732181, Step.prime 732209,
  Step.prime 732233, Step.prime 732257, Step.prime 732283, Step.prime 732311,
  Step.prime 732331,
  Step.gap 732344 732373 366173 732346 [(81373, 732357, 4)],
  Step.prime 732373,
  Step.gap 732400 732439 15583 732401 [(1831, 732400, 8), (137, 732402, 227), (1831, 732400, 25), (1831, 732400, 34), (1831, 732400, 42), (1831, 732400, 51), (1831, 732400, 59), (1831, 732400, 68), (1831, 732400, 76), (1831, 732400, 85), (1831, 732400, 93), (1831, 732400, 102), (1831, 732400, 110), (1831, 732400, 119), (1831, 732400, 127), (1831, 732400, 136), (1831, 732400, 144), (1831, 732400, 153), (1831, 732400, 161), (1831, 732400, 170), (1831, 732400, 178), (1831, 732400, 187), (1831, 732400, 195), (1831, 732400, 204), (1831, 732400, 212), (1831, 732400, 221), (1831, 732400, 229), (1831, 732400, 238), (1831, 732400, 246), (1831, 732400, 255), (1831, 732400, 263), (1831, 732400, 272), (1831, 732400, 280), (1831, 732400, 289), (1831, 732400, 297), (1831, 732400, 306), (1831, 732400, 314), (1831, 732400, 323), (1831, 732400, 331), (1831, 732400, 340), (1831, 732400, 348), (1831, 732400, 357), (1831, 732400, 365), (1831, 732400, 374), (137, 732402, 5118), (1831, 732400, 391)],
  Step.gap 732410 732439 366211 732422 [(244141, 732423, 1)],
  Step.prime 732439, Step.prime 732467, Step.prime 732493, Step.prime 732521,
  Step.prime 732541,
  Step.gap 732569 732601 25261 732569 [(24419, 732570, 1), (24419, 732570, 2), (24419, 732570, 3), (24419, 732570, 4), (24419, 732570, 5), (24419, 732570, 6), (24419, 732570, 7), (24419, 732570, 8), (24419, 732570, 9), (24419, 732570, 10), (24419, 732570, 11), (24419, 732570, 12), (24419, 732570, 13), (24419, 732570, 14), (24419, 732570, 15), (24419, 732570, 16), (24419, 732570, 17), (24419, 732570, 18), (24419, 732570, 19), (24419, 732570, 20), (24419, 732570, 21), (24419, 732570, 22), (24419, 732570, 23), (24419, 732570, 24), (24419, 732570, 25), (24419, 732570, 26), (24419, 732570, 27), (24419, 732570, 28)],
  Step.gap 732572 732601 366293 732586 [(244199, 732597, 1)],
  Step.prime 732601, Step.prime 732617, Step.prime 732631, Step.prime 732653,
  Step.prime 732673, Step.prime 732689, Step.prime 732713, Step.prime 732731,
  Step.prime 732749, Step.prime 732769,
  Step.gap 732770 732799 366397 732794 [(244261, 732783, 1)],
  Step.prime 732799, Step.prime 732827, Step.prime 732841, Step.prime 732863,
  Step.prime 732889, Step.prime 732911, Step.prime 732923, Step.prime 732943,
  Step.prime 732971, Step.prime 732997, Step.prime 733009,
  Step.gap 733036 733067 183259 733036 [(122173, 733038, 1), (197, 733037, 1860), (122173, 733038, 4)],
  Step.gap 733038 733067 366521 733042 [(244351, 733053, 1)],
  Step.prime 733067,
  Step.gap 733068 733097 366547 733094 [(244357, 733071, 1)],
  Step.prime 733097, Step.prime 733123, Step.prime 733147, Step.prime 733169,
  Step.prime 733189,
  Step.gap 733208 733237 366607 733214 [(244403, 733209, 1)],
  Step.prime 733237, Step.prime 733241,
  Step.gap 733244 733273 366631 733262 [(244423, 733269, 1)],
  Step.prime 733273, Step.prime 733301, Step.prime 733321, Step.prime 733339,
  Step.prime 733351, Step.prime 733373
]

private lemma cert_chunk4 : checkChunk 731651 chunk4 733373 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 733399, Step.prime 733427, Step.prime 733433, Step.prime 733459,
  Step.prime 733477, Step.prime 733489, Step.prime 733517, Step.prime 733519,
  Step.gap 733530 733559 183383 733532 [(33343, 733546, 5), (17891, 733531, 20), (33343, 733546, 16)],
  Step.prime 733559, Step.prime 733561,
  Step.gap 733562 733591 366791 733582 [(244529, 733587, 1)],
  Step.prime 733591, Step.prime 733619, Step.prime 733639, Step.prime 733651,
  Step.gap 733658 733687 366829 733658 [(244553, 733659, 1)],
  Step.prime 733687, Step.prime 733697,
  Step.gap 733712 733741 366859 733718 [(146743, 733715, 2)],
  Step.prime 733741, Step.prime 733757,
  Step.gap 733764 733793 366889 733778 [(244589, 733767, 1)],
  Step.prime 733793, Step.prime 733813, Step.prime 733841, Step.prime 733867,
  Step.prime 733883,
  Step.gap 733890 733919 366953 733906 [(244637, 733911, 1)],
  Step.prime 733919, Step.prime 733939, Step.prime 733963, Step.prime 733991,
  Step.prime 734017, Step.prime 734021, Step.prime 734047, Step.prime 734057,
  Step.gap 734058 734087 367033 734066 [(244691, 734073, 1)],
  Step.prime 734087, Step.prime 734113, Step.prime 734131, Step.prime 734159,
  Step.prime 734177, Step.prime 734203, Step.prime 734221, Step.prime 734233,
  Step.gap 734234 734263 367127 734254 [(244753, 734259, 1)],
  Step.prime 734263, Step.prime 734291, Step.prime 734303, Step.prime 734329,
  Step.prime 734347,
  Step.gap 734352 734381 367181 734362 [(244787, 734361, 1)],
  Step.prime 734381, Step.prime 734401, Step.prime 734429, Step.prime 734443,
  Step.prime 734471, Step.prime 734497,
  Step.gap 734508 734537 367261 734522 [(244841, 734523, 1)],
  Step.prime 734537, Step.prime 734557, Step.prime 734567,
  Step.gap 734595 734627 48973 734595 [(1783, 734596, 27), (1783, 734596, 54), (1783, 734596, 82), (1783, 734596, 109), (1783, 734596, 137), (1783, 734596, 164), (1783, 734596, 192), (1783, 734596, 219), (1783, 734596, 247), (1783, 734596, 274), (1783, 734596, 302), (1783, 734596, 329), (1783, 734596, 357), (1783, 734596, 384)],
  Step.gap 734598 734627 367309 734618 [(244873, 734619, 1)],
  Step.prime 734627, Step.prime 734653, Step.prime 734663, Step.prime 734687,
  Step.prime 734707, Step.prime 734729, Step.prime 734743, Step.prime 734771,
  Step.gap 734774 734803 367397 734794 [(104971, 734797, 3)],
  Step.prime 734803, Step.prime 734819, Step.prime 734837, Step.prime 734849,
  Step.prime 734869, Step.prime 734897, Step.prime 734911, Step.prime 734933,
  Step.prime 734959
]

private lemma cert_chunk5 : checkChunk 733373 chunk5 734959 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 734971,
  Step.gap 734972 735001 244997 734991 [(104999, 734993, 2), (104999, 734993, 4)],
  Step.prime 735001, Step.prime 735019, Step.prime 735043, Step.prime 735071,
  Step.prime 735083, Step.prime 735109, Step.prime 735113, Step.prime 735139,
  Step.prime 735157, Step.prime 735181, Step.prime 735209, Step.prime 735211,
  Step.prime 735239, Step.prime 735263, Step.prime 735283, Step.prime 735311,
  Step.prime 735337, Step.prime 735359, Step.prime 735373, Step.prime 735391,
  Step.prime 735419, Step.prime 735443, Step.prime 735467, Step.prime 735491,
  Step.gap 735500 735529 367751 735502 [(245173, 735519, 1)],
  Step.prime 735529, Step.prime 735557, Step.prime 735571,
  Step.gap 735588 735617 122599 735594 [(21017, 735595, 5), (21017, 735595, 11), (21017, 735595, 17), (21017, 735595, 23), (21017, 735595, 29)],
  Step.prime 735617,
  Step.gap 735620 735649 367823 735646 [(245209, 735627, 1)],
  Step.prime 735649, Step.prime 735673, Step.prime 735697, Step.prime 735719,
  Step.prime 735739, Step.prime 735751,
  Step.gap 735752 735781 367889 735778 [(245257, 735771, 1)],
  Step.prime 735781, Step.prime 735809, Step.prime 735829, Step.prime 735853,
  Step.prime 735877, Step.prime 735901, Step.prime 735919, Step.prime 735937,
  Step.prime 735953, Step.prime 735979, Step.prime 736007, Step.prime 736027,
  Step.prime 736051, Step.prime 736063, Step.prime 736091, Step.prime 736111,
  Step.prime 736121, Step.prime 736147, Step.prime 736159, Step.prime 736187,
  Step.gap 736214 736243 368107 736214 [(49081, 736215, 7)],
  Step.prime 736243, Step.prime 736259, Step.prime 736279,
  Step.gap 736306 736357 368153 736306 [(271, 736307, 1358)],
  Step.gap 736328 736357 92041 736328 [(16363, 736335, 5), (16363, 736335, 11), (16363, 736335, 16), (16363, 736335, 22), (16363, 736335, 28), (16363, 736335, 33), (16363, 736335, 39)],
  Step.prime 736357, Step.prime 736381, Step.prime 736409, Step.prime 736433,
  Step.prime 736447, Step.prime 736471,
  Step.gap 736482 736511 368243 736486 [(147299, 736495, 2)],
  Step.prime 736511,
  Step.gap 736539 736577 245513 736539 [(5261, 736540, 46), (5261, 736540, 93)],
  Step.gap 736548 736577 368279 736558 [(245521, 736563, 1)],
  Step.prime 736577,
  Step.gap 736578 736607 368293 736586 [(245533, 736599, 1)],
  Step.prime 736607,
  Step.gap 736610 736639 184157 736628 [(81847, 736623, 2), (81847, 736623, 4), (81847, 736623, 6)],
  Step.prime 736639, Step.prime 736657, Step.prime 736679, Step.prime 736699
]

private lemma cert_chunk6 : checkChunk 734959 chunk6 736699 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 736721, Step.prime 736741,
  Step.gap 736758 736787 245587 736761 [(147353, 736765, 1), (147353, 736765, 3)],
  Step.prime 736787, Step.prime 736793, Step.prime 736817, Step.prime 736843,
  Step.prime 736871, Step.prime 736889, Step.prime 736903, Step.prime 736927,
  Step.prime 736951, Step.prime 736973, Step.prime 736993, Step.prime 737017,
  Step.prime 737041, Step.prime 737059, Step.prime 737083, Step.prime 737111,
  Step.prime 737131, Step.prime 737159, Step.prime 737183, Step.prime 737207,
  Step.gap 737222 737251 245741 737223 [(184309, 737236, 1), (184309, 737236, 2)],
  Step.prime 737251, Step.prime 737279, Step.prime 737293, Step.prime 737309,
  Step.prime 737327, Step.prime 737353,
  Step.gap 737379 737411 81931 737379 [(2371, 737381, 34), (2371, 737381, 69), (2371, 737381, 103), (2371, 737381, 138), (2371, 737381, 172), (2371, 737381, 207), (2371, 737381, 241), (2371, 737381, 276)],
  Step.gap 737382 737411 184351 737404 [(147481, 737405, 1), (147481, 737405, 2), (147481, 737405, 3)],
  Step.prime 737411, Step.prime 737431,
  Step.gap 737450 737479 368729 737458 [(35117, 737457, 10)],
  Step.prime 737479, Step.prime 737507, Step.prime 737533, Step.prime 737537,
  Step.prime 737563, Step.prime 737591, Step.prime 737617, Step.prime 737641,
  Step.prime 737663, Step.prime 737687,
  Step.gap 737688 737717 368857 737714 [(245899, 737697, 1)],
  Step.prime 737717, Step.prime 737729, Step.prime 737753, Step.prime 737773,
  Step.prime 737801, Step.prime 737819, Step.prime 737843, Step.prime 737861,
  Step.prime 737887, Step.prime 737897, Step.prime 737921, Step.prime 737929,
  Step.gap 737940 737969 245983 737949 [(184489, 737956, 1), (184489, 737956, 2)],
  Step.prime 737969, Step.prime 737981, Step.prime 737999, Step.prime 738011,
  Step.prime 738029, Step.prime 738053, Step.prime 738071, Step.prime 738083,
  Step.prime 738109, Step.prime 738121,
  Step.gap 738122 738151 369071 738142 [(246049, 738147, 1)],
  Step.prime 738151, Step.prime 738173, Step.prime 738197, Step.prime 738223,
  Step.prime 738247, Step.prime 738263,
  Step.gap 738272 738301 369143 738286 [(246097, 738291, 1)],
  Step.prime 738301, Step.prime 738319, Step.prime 738341, Step.prime 738349,
  Step.prime 738373, Step.prime 738401
]

private lemma cert_chunk7 : checkChunk 736699 chunk7 738401 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 738421, Step.prime 738443, Step.prime 738469, Step.prime 738487,
  Step.prime 738509, Step.prime 738523, Step.prime 738547,
  Step.gap 738552 738581 369283 738566 [(246187, 738561, 1)],
  Step.prime 738581, Step.prime 738589,
  Step.gap 738594 738623 369301 738602 [(246203, 738609, 1)],
  Step.prime 738623, Step.prime 738643,
  Step.gap 738648 738677 369331 738662 [(246223, 738669, 1)],
  Step.prime 738677,
  Step.gap 738678 738707 369353 738706 [(147739, 738695, 2)],
  Step.prime 738707, Step.prime 738721, Step.prime 738743, Step.prime 738757,
  Step.prime 738781, Step.prime 738797, Step.prime 738811, Step.prime 738839,
  Step.prime 738863, Step.prime 738889, Step.prime 738917, Step.prime 738937,
  Step.prime 738961, Step.prime 738989, Step.prime 739003, Step.prime 739031,
  Step.prime 739051, Step.prime 739069, Step.prime 739087, Step.prime 739111,
  Step.prime 739121,
  Step.gap 739124 739153 147827 739135 [(123191, 739146, 1), (123191, 739146, 2), (123191, 739146, 3), (123191, 739146, 4)],
  Step.prime 739153, Step.prime 739171, Step.prime 739199, Step.prime 739217,
  Step.prime 739241, Step.prime 739253, Step.prime 739273, Step.prime 739301,
  Step.prime 739327, Step.prime 739351, Step.prime 739379, Step.prime 739399,
  Step.gap 739404 739433 369709 739418 [(246473, 739419, 1)],
  Step.prime 739433, Step.prime 739439, Step.prime 739463, Step.prime 739469,
  Step.prime 739493, Step.prime 739513, Step.prime 739523, Step.prime 739549,
  Step.prime 739553, Step.prime 739579, Step.prime 739603, Step.prime 739631,
  Step.prime 739649,
  Step.gap 739664 739693 369833 739666 [(246557, 739671, 1)],
  Step.prime 739693, Step.prime 739699, Step.prime 739723, Step.prime 739751,
  Step.prime 739777, Step.prime 739799, Step.prime 739813, Step.prime 739829,
  Step.prime 739853, Step.prime 739861,
  Step.gap 739880 739909 147977 739885 [(61657, 739884, 2), (61657, 739884, 4), (61657, 739884, 7), (61657, 739884, 9)],
  Step.prime 739909, Step.prime 739931, Step.prime 739957, Step.prime 739969,
  Step.gap 739982 740011 369997 739994 [(246661, 739983, 1)],
  Step.prime 740011, Step.prime 740023, Step.prime 740041
]

private lemma cert_chunk8 : checkChunk 738401 chunk8 740041 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 740059, Step.prime 740087, Step.prime 740099, Step.prime 740123,
  Step.prime 740143, Step.prime 740171, Step.prime 740191,
  Step.gap 740198 740227 370103 740206 [(246739, 740217, 1)],
  Step.prime 740227, Step.prime 740237,
  Step.gap 740250 740279 370133 740266 [(105751, 740257, 3)],
  Step.prime 740279, Step.prime 740303, Step.prime 740329, Step.prime 740351,
  Step.prime 740371, Step.prime 740387,
  Step.gap 740394 740423 370207 740414 [(246803, 740409, 1)],
  Step.prime 740423, Step.prime 740429,
  Step.gap 740432 740461 370217 740434 [(246817, 740451, 1)],
  Step.prime 740461, Step.prime 740483,
  Step.gap 740484 740513 370247 740494 [(246833, 740499, 1)],
  Step.prime 740513, Step.prime 740533, Step.prime 740561, Step.prime 740581,
  Step.prime 740603,
  Step.gap 740622 740651 12553 740627 [(8513, 740631, 1), (8513, 740631, 2), (8513, 740631, 4), (8513, 740631, 5), (8513, 740631, 7), (8513, 740631, 8), (8513, 740631, 10), (8513, 740631, 11), (8513, 740631, 13), (8513, 740631, 14), (8513, 740631, 16), (8513, 740631, 17), (8513, 740631, 19), (8513, 740631, 20), (8513, 740631, 22), (8513, 740631, 23), (8513, 740631, 25), (8513, 740631, 26), (8513, 740631, 28), (8513, 740631, 29), (8513, 740631, 30), (8513, 740631, 32), (8513, 740631, 33), (8513, 740631, 35), (8513, 740631, 36), (8513, 740631, 38), (8513, 740631, 39), (8513, 740631, 41), (8513, 740631, 42), (8513, 740631, 44), (8513, 740631, 45), (8513, 740631, 47), (8513, 740631, 48), (8513, 740631, 50), (8513, 740631, 51), (8513, 740631, 53), (8513, 740631, 54), (8513, 740631, 56), (8513, 740631, 57), (8513, 740631, 58), (8513, 740631, 60), (8513, 740631, 61), (8513, 740631, 63), (8513, 740631, 64), (8513, 740631, 66), (8513, 740631, 67), (8513, 740631, 69), (8513, 740631, 70), (8513, 740631, 72), (8513, 740631, 73), (8513, 740631, 75), (8513, 740631, 76), (8513, 740631, 78), (8513, 740631, 79), (8513, 740631, 81), (8513, 740631, 82), (8513, 740631, 84), (8513, 740631, 85)],
  Step.prime 740651, Step.prime 740671, Step.prime 740693, Step.prime 740717,
  Step.prime 740737, Step.prime 740749,
  Step.gap 740772 740801 370387 740774 [(67343, 740773, 5)],
  Step.prime 740801,
  Step.gap 740820 740849 370411 740822 [(246941, 740823, 1)],
  Step.prime 740849,
  Step.gap 740862 740891 370439 740878 [(49391, 740865, 7)],
  Step.prime 740891, Step.prime 740903, Step.prime 740923, Step.prime 740951,
  Step.prime 740969, Step.prime 740989, Step.prime 741011, Step.prime 741031,
  Step.prime 741053, Step.prime 741079, Step.prime 741101, Step.prime 741127,
  Step.prime 741137, Step.prime 741163, Step.prime 741187, Step.prime 741193,
  Step.gap 741198 741227 370609 741218 [(247073, 741219, 1)],
  Step.prime 741227, Step.prime 741253,
  Step.gap 741254 741283 370631 741262 [(247087, 741261, 1)],
  Step.prime 741283,
  Step.gap 741308 741337 185327 741308 [(74131, 741310, 2), (2267, 741309, 163), (74131, 741310, 7)],
  Step.prime 741337, Step.prime 741347, Step.prime 741373, Step.prime 741401,
  Step.prime 741413, Step.prime 741431, Step.prime 741457, Step.prime 741479,
  Step.prime 741493, Step.prime 741509,
  Step.gap 741512 741541 370759 741518 [(148303, 741515, 2)],
  Step.prime 741541, Step.prime 741569, Step.prime 741593, Step.prime 741599,
  Step.gap 741612 741641 370813 741626 [(11069, 741623, 33)],
  Step.prime 741641, Step.prime 741667, Step.prime 741691, Step.prime 741709,
  Step.prime 741721
]

private lemma cert_chunk9 : checkChunk 740041 chunk9 741721 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.gap 741747 741781 247249 741747 [(1609, 741749, 153), (1609, 741749, 307)],
  Step.gap 741752 741781 370883 741766 [(105967, 741769, 3)],
  Step.prime 741781, Step.prime 741809, Step.prime 741833, Step.prime 741859,
  Step.prime 741883,
  Step.gap 741884 741913 370949 741898 [(247301, 741903, 1)],
  Step.prime 741913, Step.prime 741941, Step.prime 741967, Step.prime 741991,
  Step.prime 742009, Step.prime 742037, Step.prime 742057, Step.prime 742073,
  Step.gap 742082 742111 247363 742089 [(106013, 742091, 2), (106013, 742091, 4)],
  Step.prime 742111, Step.prime 742127, Step.prime 742153,
  Step.gap 742164 742193 371087 742174 [(247393, 742179, 1)],
  Step.prime 742193, Step.prime 742219, Step.prime 742243, Step.prime 742253,
  Step.prime 742277, Step.prime 742289, Step.prime 742307, Step.prime 742333,
  Step.prime 742351, Step.prime 742369, Step.prime 742393, Step.prime 742409,
  Step.gap 742410 742439 371213 742426 [(148483, 742415, 2)],
  Step.prime 742439, Step.prime 742457,
  Step.gap 742470 742499 371237 742474 [(49499, 742485, 7)],
  Step.prime 742499, Step.prime 742519, Step.prime 742541, Step.prime 742559,
  Step.prime 742579, Step.prime 742607, Step.prime 742619,
  Step.gap 742628 742657 371321 742642 [(247547, 742641, 1)],
  Step.prime 742657, Step.prime 742681, Step.prime 742699, Step.prime 742723,
  Step.gap 742728 742757 247579 742737 [(185683, 742732, 1), (185683, 742732, 2)],
  Step.prime 742757, Step.prime 742783, Step.prime 742801, Step.prime 742817,
  Step.gap 742845 742891 49523 742845 [(28571, 742846, 1), (28571, 742846, 3), (28571, 742846, 5), (28571, 742846, 6), (28571, 742846, 8), (28571, 742846, 10), (28571, 742846, 12), (28571, 742846, 13), (28571, 742846, 15), (28571, 742846, 17), (28571, 742846, 19), (28571, 742846, 20), (28571, 742846, 22), (28571, 742846, 24)],
  Step.gap 742862 742891 148573 742865 [(33767, 742874, 4), (33767, 742874, 8), (33767, 742874, 13), (33767, 742874, 17)],
  Step.prime 742891, Step.prime 742913,
  Step.gap 742914 742943 371471 742942 [(82549, 742941, 4)],
  Step.prime 742943, Step.prime 742967, Step.prime 742993, Step.prime 742999,
  Step.prime 743027, Step.prime 743047, Step.prime 743069, Step.prime 743089,
  Step.prime 743111, Step.prime 743137, Step.prime 743161, Step.prime 743179,
  Step.prime 743203, Step.prime 743221,
  Step.gap 743222 743251 371617 743234 [(67567, 743237, 5)],
  Step.prime 743251, Step.prime 743279, Step.prime 743297, Step.prime 743321,
  Step.prime 743339, Step.prime 743363, Step.prime 743377, Step.prime 743401,
  Step.prime 743423
]

private lemma cert_chunk10 : checkChunk 741721 chunk10 743423 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 743447,
  Step.gap 743475 743507 185869 743476 [(431, 743475, 431), (431, 743475, 862), (431, 743475, 1293)],
  Step.gap 743478 743507 247829 743487 [(185873, 743492, 1), (185873, 743492, 2)],
  Step.prime 743507,
  Step.gap 743520 743549 106219 743533 [(92941, 743528, 1), (92941, 743528, 2), (92941, 743528, 3), (92941, 743528, 4), (92941, 743528, 5), (92941, 743528, 6)],
  Step.prime 743549, Step.prime 743573, Step.prime 743591, Step.prime 743609,
  Step.gap 743628 743657 247879 743637 [(148727, 743635, 1), (148727, 743635, 3)],
  Step.prime 743657, Step.prime 743671, Step.prime 743693, Step.prime 743711,
  Step.prime 743731, Step.prime 743747,
  Step.gap 743748 743777 74377 743770 [(61981, 743772, 1), (61981, 743772, 2), (61981, 743772, 3), (61981, 743772, 4), (14033, 743749, 26), (61981, 743772, 7), (61981, 743772, 8), (61981, 743772, 9), (61981, 743772, 10)],
  Step.prime 743777, Step.prime 743803, Step.prime 743819, Step.prime 743837,
  Step.prime 743851,
  Step.gap 743852 743881 371939 743878 [(247957, 743871, 1)],
  Step.prime 743881, Step.prime 743891, Step.prime 743917, Step.prime 743933,
  Step.prime 743947,
  Step.gap 743958 743987 371981 743962 [(247991, 743973, 1)],
  Step.prime 743987, Step.prime 743989,
  Step.gap 743990 744019 371999 743998 [(247999, 743997, 1)],
  Step.prime 744019, Step.prime 744043, Step.prime 744071, Step.prime 744083,
  Step.gap 744084 744113 372049 744098 [(248033, 744099, 1)],
  Step.prime 744113, Step.prime 744137,
  Step.gap 744150 744179 248051 744153 [(186041, 744164, 1), (186041, 744164, 2)],
  Step.prime 744179, Step.prime 744203, Step.prime 744221, Step.prime 744239,
  Step.prime 744253,
  Step.gap 744254 744283 372137 744274 [(248089, 744267, 1)],
  Step.prime 744283, Step.prime 744301, Step.prime 744313,
  Step.gap 744324 744353 372167 744334 [(148867, 744335, 2)],
  Step.prime 744353, Step.prime 744377, Step.prime 744397, Step.prime 744409,
  Step.prime 744431, Step.prime 744451,
  Step.gap 744464 744493 186119 744476 [(67679, 744469, 2), (67679, 744469, 5), (67679, 744469, 8)],
  Step.prime 744493, Step.prime 744511, Step.prime 744539, Step.prime 744559,
  Step.gap 744570 744599 372293 744586 [(49639, 744585, 7)],
  Step.prime 744599, Step.prime 744607,
  Step.gap 744608 744637 372313 744626 [(248203, 744609, 1)],
  Step.prime 744637, Step.prime 744661, Step.prime 744677, Step.prime 744701,
  Step.prime 744727, Step.prime 744739, Step.prime 744767, Step.prime 744791,
  Step.prime 744817, Step.prime 744833, Step.prime 744859,
  Step.gap 744864 744893 372443 744886 [(248293, 744879, 1)],
  Step.prime 744893, Step.prime 744917, Step.prime 744941, Step.prime 744959,
  Step.prime 744977, Step.prime 745001, Step.prime 745027
]

private lemma cert_chunk11 : checkChunk 743423 chunk11 745027 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 745051, Step.prime 745067,
  Step.gap 745074 745103 372539 745078 [(106441, 745087, 3)],
  Step.prime 745103, Step.prime 745117, Step.prime 745141,
  Step.gap 745152 745181 248389 745167 [(149033, 745165, 1), (149033, 745165, 3)],
  Step.prime 745181, Step.prime 745201,
  Step.gap 745202 745231 372613 745226 [(248407, 745221, 1)],
  Step.prime 745231, Step.prime 745249, Step.prime 745273, Step.prime 745301,
  Step.prime 745307,
  Step.gap 745308 745337 372667 745334 [(248441, 745323, 1)],
  Step.prime 745337, Step.prime 745357, Step.prime 745379, Step.prime 745397,
  Step.gap 745424 745471 46589 745424 [(3313, 745425, 14), (3313, 745425, 28), (3313, 745425, 42), (3313, 745425, 56), (3313, 745425, 70), (3313, 745425, 84), (3313, 745425, 98), (3313, 745425, 112), (3313, 745425, 126), (3313, 745425, 140), (3313, 745425, 154), (3313, 745425, 168), (3313, 745425, 182), (3313, 745425, 196), (3313, 745425, 210)],
  Step.gap 745442 745471 248483 745449 [(32411, 745453, 7), (32411, 745453, 15)],
  Step.prime 745471, Step.prime 745477,
  Step.gap 745488 745517 372751 745502 [(149101, 745505, 2)],
  Step.prime 745517, Step.prime 745543, Step.prime 745567, Step.prime 745573,
  Step.prime 745601, Step.prime 745621, Step.prime 745649, Step.prime 745673,
  Step.prime 745699, Step.prime 745727, Step.prime 745753, Step.prime 745757,
  Step.gap 745785 745817 16573 745785 [(6113, 745786, 2), (6113, 745786, 5), (6113, 745786, 8), (6113, 745786, 10), (6113, 745786, 13), (6113, 745786, 16), (6113, 745786, 18), (6113, 745786, 21), (6113, 745786, 24), (6113, 745786, 27), (6113, 745786, 29), (6113, 745786, 32), (6113, 745786, 35), (6113, 745786, 37), (6113, 745786, 40), (6113, 745786, 43), (6113, 745786, 46), (6113, 745786, 48), (6113, 745786, 51), (6113, 745786, 54), (6113, 745786, 56), (6113, 745786, 59), (6113, 745786, 62), (6113, 745786, 65), (6113, 745786, 67), (6113, 745786, 70), (6113, 745786, 73), (6113, 745786, 75), (6113, 745786, 78), (6113, 745786, 81), (6113, 745786, 84), (6113, 745786, 86), (6113, 745786, 89), (6113, 745786, 92), (6113, 745786, 94), (6113, 745786, 97), (6113, 745786, 100), (6113, 745786, 103), (6113, 745786, 105), (6113, 745786, 108), (6113, 745786, 111), (6113, 745786, 113), (6113, 745786, 116), (6113, 745786, 119)],
  Step.gap 745788 745817 372901 745802 [(248597, 745791, 1)],
  Step.prime 745817, Step.prime 745837, Step.prime 745859, Step.prime 745873,
  Step.gap 745874 745903 372943 745886 [(248627, 745881, 1)],
  Step.prime 745903, Step.prime 745931, Step.prime 745951, Step.prime 745973,
  Step.prime 745999, Step.prime 746023, Step.prime 746047, Step.prime 746069,
  Step.gap 746070 746099 373049 746098 [(49739, 746085, 7)],
  Step.prime 746099, Step.prime 746117, Step.prime 746129, Step.prime 746153,
  Step.prime 746177, Step.prime 746203, Step.prime 746231, Step.prime 746243,
  Step.prime 746267, Step.prime 746287, Step.prime 746309, Step.prime 746329,
  Step.prime 746353, Step.prime 746371,
  Step.gap 746382 746411 373199 746398 [(248797, 746391, 1)],
  Step.prime 746411, Step.prime 746429,
  Step.gap 746448 746477 373229 746458 [(82939, 746451, 4)],
  Step.prime 746477, Step.prime 746503, Step.prime 746531, Step.prime 746533,
  Step.prime 746561, Step.prime 746563,
  Step.gap 746568 746597 373291 746582 [(248861, 746583, 1)],
  Step.prime 746597,
  Step.gap 746623 746653 16231 746626 [(1187, 746623, 13), (1187, 746623, 27), (307, 746624, 158), (1187, 746623, 54), (1187, 746623, 68), (307, 746624, 317), (1187, 746623, 95), (1187, 746623, 109), (1187, 746623, 123), (1187, 746623, 136), (1187, 746623, 150), (1187, 746623, 164), (1187, 746623, 177), (1187, 746623, 191), (1187, 746623, 205), (1187, 746623, 218), (1187, 746623, 232), (1187, 746623, 246), (1187, 746623, 259), (1187, 746623, 273), (1187, 746623, 287), (1187, 746623, 300), (1187, 746623, 314), (1187, 746623, 328), (1187, 746623, 341), (1187, 746623, 355), (1187, 746623, 369), (1187, 746623, 382), (1187, 746623, 396), (1187, 746623, 410), (1187, 746623, 423), (1187, 746623, 437), (1187, 746623, 451), (1187, 746623, 464), (1187, 746623, 478), (1187, 746623, 492), (1187, 746623, 505), (1187, 746623, 519), (1187, 746623, 533), (307, 746624, 2114), (1187, 746623, 560), (1187, 746623, 574), (307, 746624, 2273), (1187, 746623, 601), (1187, 746623, 615)],
  Step.gap 746624 746653 248879 746637 [(106663, 746641, 2), (106663, 746641, 4)],
  Step.prime 746653, Step.prime 746677
]

private lemma cert_chunk12 : checkChunk 745027 chunk12 746677 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 746694 746723 373349 746698 [(149341, 746705, 2)],
  Step.prime 746723, Step.prime 746749, Step.prime 746777, Step.prime 746797,
  Step.prime 746813, Step.prime 746839, Step.prime 746843, Step.prime 746869,
  Step.prime 746891, Step.prime 746903,
  Step.gap 746910 746939 373463 746926 [(248971, 746913, 1)],
  Step.prime 746939, Step.prime 746959, Step.prime 746981, Step.prime 746989,
  Step.gap 747008 747037 93377 747016 [(49801, 747015, 1), (49801, 747015, 3), (49801, 747015, 5), (49801, 747015, 7), (49801, 747015, 9), (49801, 747015, 11), (49801, 747015, 13)],
  Step.prime 747037, Step.prime 747053, Step.prime 747073,
  Step.gap 747078 747107 186773 747092 [(149419, 747095, 1), (149419, 747095, 2), (149419, 747095, 3)],
  Step.prime 747107, Step.prime 747113, Step.prime 747139, Step.prime 747161,
  Step.gap 747170 747199 249059 747177 [(186793, 747172, 1), (186793, 747172, 2)],
  Step.prime 747199, Step.prime 747223, Step.prime 747239, Step.prime 747259,
  Step.prime 747287,
  Step.gap 747290 747319 373657 747314 [(249103, 747309, 1)],
  Step.prime 747319, Step.prime 747343, Step.prime 747361, Step.prime 747377,
  Step.prime 747401, Step.prime 747427, Step.prime 747451, Step.prime 747463,
  Step.gap 747464 747493 186871 747484 [(149497, 747485, 1), (149497, 747485, 2), (149497, 747485, 3)],
  Step.prime 747493, Step.prime 747521, Step.prime 747547, Step.prime 747563,
  Step.prime 747587, Step.prime 747611, Step.prime 747619, Step.prime 747647,
  Step.prime 747673, Step.prime 747679,
  Step.gap 747684 747713 249233 747699 [(93463, 747704, 2), (93463, 747704, 5)],
  Step.prime 747713, Step.prime 747737, Step.prime 747763, Step.prime 747781,
  Step.gap 747782 747811 373903 747806 [(149561, 747805, 2)],
  Step.prime 747811, Step.prime 747839, Step.prime 747863, Step.prime 747889,
  Step.prime 747917, Step.prime 747941, Step.prime 747953, Step.prime 747979,
  Step.prime 748003, Step.prime 748021, Step.prime 748039, Step.prime 748057,
  Step.gap 748062 748091 374041 748082 [(106867, 748069, 3)],
  Step.prime 748091, Step.prime 748093,
  Step.gap 748104 748133 187027 748108 [(149623, 748115, 1), (149623, 748115, 2), (149623, 748115, 3)],
  Step.prime 748133,
  Step.gap 748140 748169 249383 748149 [(149629, 748145, 1), (149629, 748145, 3)],
  Step.prime 748169, Step.prime 748183, Step.prime 748211, Step.prime 748219,
  Step.gap 748220 748249 374123 748246 [(83137, 748233, 4)],
  Step.prime 748249, Step.prime 748273, Step.prime 748301,
  Step.gap 748302 748331 374159 748318 [(249439, 748317, 1)]
]

private lemma cert_chunk13 : checkChunk 746677 chunk13 748302 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 748331, Step.prime 748343, Step.prime 748361, Step.prime 748387,
  Step.gap 748412 748441 26729 748412 [(9127, 748414, 2), (9127, 748414, 5), (9127, 748414, 8), (9127, 748414, 11), (9127, 748414, 14), (9127, 748414, 17), (9127, 748414, 20), (9127, 748414, 23), (9127, 748414, 26), (9127, 748414, 29), (9127, 748414, 32), (9127, 748414, 35), (9127, 748414, 38), (523, 748413, 715), (9127, 748414, 43), (9127, 748414, 46), (9127, 748414, 49), (9127, 748414, 52), (9127, 748414, 55), (9127, 748414, 58), (9127, 748414, 61), (9127, 748414, 64), (9127, 748414, 67), (9127, 748414, 70), (9127, 748414, 73), (9127, 748414, 76), (9127, 748414, 79)],
  Step.prime 748441, Step.prime 748463, Step.prime 748487, Step.prime 748513,
  Step.prime 748541, Step.prime 748567, Step.prime 748589, Step.prime 748613,
  Step.prime 748639,
  Step.gap 748640 748669 374333 748666 [(149731, 748655, 2)],
  Step.prime 748669, Step.prime 748691, Step.prime 748717, Step.prime 748729,
  Step.gap 748734 748763 249583 748749 [(187189, 748756, 1), (187189, 748756, 2)],
  Step.prime 748763, Step.prime 748789, Step.prime 748817, Step.prime 748831,
  Step.prime 748849, Step.prime 748877, Step.prime 748889,
  Step.gap 748892 748921 374447 748894 [(49927, 748905, 7)],
  Step.prime 748921, Step.prime 748933,
  Step.gap 748934 748963 249647 748941 [(187237, 748948, 1), (187237, 748948, 2)],
  Step.prime 748963, Step.prime 748987, Step.prime 749011, Step.prime 749027,
  Step.prime 749051, Step.prime 749069, Step.prime 749093,
  Step.gap 749100 749129 374557 749114 [(249703, 749109, 1)],
  Step.prime 749129, Step.prime 749153, Step.prime 749171, Step.prime 749197,
  Step.prime 749219, Step.prime 749237, Step.prime 749257, Step.prime 749279,
  Step.prime 749299, Step.prime 749323, Step.prime 749351,
  Step.gap 749354 749383 374687 749374 [(149873, 749365, 2)],
  Step.prime 749383, Step.prime 749401, Step.prime 749429, Step.prime 749453,
  Step.prime 749471,
  Step.gap 749499 749543 249833 749499 [(1499, 749500, 166), (1499, 749500, 333)],
  Step.gap 749514 749543 374761 749522 [(7727, 749519, 48)],
  Step.prime 749543, Step.prime 749557,
  Step.gap 749558 749587 374789 749578 [(249859, 749577, 1)],
  Step.prime 749587,
  Step.gap 749612 749641 374807 749614 [(249871, 749613, 1)],
  Step.prime 749641, Step.prime 749659, Step.prime 749677, Step.prime 749701,
  Step.prime 749729, Step.prime 749747, Step.prime 749773, Step.prime 749779,
  Step.prime 749807, Step.prime 749809,
  Step.gap 749814 749843 374909 749818 [(249943, 749829, 1)],
  Step.prime 749843, Step.prime 749863, Step.prime 749891, Step.prime 749909,
  Step.prime 749927, Step.prime 749941,
  Step.gap 749942 749971 374981 749962 [(249989, 749967, 1)],
  Step.prime 749971, Step.prime 749993, Step.prime 750019
]

private lemma cert_chunk14 : checkChunk 748302 chunk14 750000 = true := by
  decide +kernel

private lemma erdos_677_m_725000_to_749999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 725000 ≤ m → m < 750000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 726659
  · exact checkChunk_sound chunk0 725000 726659 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 728333
    · exact checkChunk_sound chunk1 726659 728333 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 729947
      · exact checkChunk_sound chunk2 728333 729947 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 731651
        · exact checkChunk_sound chunk3 729947 731651 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 733373
          · exact checkChunk_sound chunk4 731651 733373 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 734959
            · exact checkChunk_sound chunk5 733373 734959 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 736699
              · exact checkChunk_sound chunk6 734959 736699 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 738401
                · exact checkChunk_sound chunk7 736699 738401 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 740041
                  · exact checkChunk_sound chunk8 738401 740041 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 741721
                    · exact checkChunk_sound chunk9 740041 741721 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 743423
                      · exact checkChunk_sound chunk10 741721 743423 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 745027
                        · exact checkChunk_sound chunk11 743423 745027 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 746677
                          · exact checkChunk_sound chunk12 745027 746677 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 748302
                            · exact checkChunk_sound chunk13 746677 748302 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 748302 750000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_725000_to_749999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
