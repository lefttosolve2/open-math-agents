import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [375000, 400000)` for all `29 <= k` using a 1248-step
prime-ladder and multi-witness gap certificate (1085 prime steps, 163 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 320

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 401000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 320) * (3 + 2 * 320) := by omega
    have hnodiv := noDivFrom_sound n 320 3 h (by omega) hbound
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
    decide (p2 < 401000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 401000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 401000) &&
    isPrimeFast pNext &&
    decide (p1 < 401000) && isPrimeFast p1 &&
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
  Step.prime 375029, Step.prime 375049, Step.prime 375059, Step.prime 375083,
  Step.prime 375103, Step.prime 375127, Step.prime 375149, Step.prime 375169,
  Step.gap 375174 375203 187597 375194 [(125063, 375189, 1)],
  Step.prime 375203, Step.prime 375227, Step.prime 375253, Step.prime 375281,
  Step.prime 375283, Step.prime 375311,
  Step.gap 375312 375341 187669 375338 [(125113, 375339, 1)],
  Step.prime 375341, Step.prime 375367, Step.prime 375391, Step.prime 375413,
  Step.gap 375414 375443 187721 375442 [(125141, 375423, 1)],
  Step.prime 375443, Step.prime 375467, Step.prime 375481, Step.prime 375509,
  Step.prime 375533, Step.prime 375559, Step.prime 375569, Step.prime 375593,
  Step.prime 375607, Step.prime 375631, Step.prime 375647, Step.prime 375673,
  Step.gap 375674 375703 187843 375686 [(125231, 375693, 1)],
  Step.prime 375703, Step.prime 375709,
  Step.gap 375714 375743 187861 375722 [(125243, 375729, 1)],
  Step.prime 375743, Step.prime 375761, Step.prime 375787, Step.prime 375799,
  Step.gap 375804 375833 187909 375818 [(125269, 375807, 1)],
  Step.prime 375833, Step.prime 375857,
  Step.gap 375870 375899 93971 375884 [(34171, 375881, 2), (34171, 375881, 5), (34171, 375881, 8)],
  Step.prime 375899, Step.prime 375923, Step.prime 375931,
  Step.gap 375938 375967 187973 375946 [(41771, 375939, 4)],
  Step.prime 375967, Step.prime 375983, Step.prime 376009, Step.prime 376021,
  Step.prime 376049, Step.prime 376063, Step.prime 376081, Step.prime 376099,
  Step.prime 376127, Step.prime 376153, Step.prime 376171, Step.prime 376199,
  Step.gap 376202 376231 188107 376214 [(125407, 376221, 1)],
  Step.prime 376231, Step.prime 376241,
  Step.gap 376254 376283 125423 376269 [(75253, 376265, 1), (75253, 376265, 3)],
  Step.prime 376283, Step.prime 376307,
  Step.gap 376322 376351 125441 376323 [(47041, 376328, 2), (47041, 376328, 5)],
  Step.prime 376351, Step.prime 376373, Step.prime 376399, Step.prime 376417,
  Step.gap 376434 376463 94111 376444 [(75289, 376445, 1), (75289, 376445, 2), (75289, 376445, 3)],
  Step.prime 376463, Step.prime 376483, Step.prime 376511, Step.prime 376531,
  Step.prime 376547, Step.prime 376573, Step.prime 376589, Step.prime 376609,
  Step.prime 376633, Step.prime 376657
]
private lemma cert_chunk0 : checkChunk 375000 chunk0 376657 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 376679, Step.prime 376699, Step.prime 376721, Step.prime 376729,
  Step.prime 376757, Step.prime 376769, Step.prime 376793, Step.prime 376819,
  Step.prime 376847, Step.prime 376853,
  Step.gap 376860 376889 188437 376874 [(125627, 376881, 1)],
  Step.prime 376889, Step.prime 376897, Step.prime 376921, Step.prime 376949,
  Step.prime 376969,
  Step.gap 376982 377011 188491 376982 [(41887, 376983, 4)],
  Step.prime 377011, Step.prime 377021,
  Step.gap 377022 377051 188519 377038 [(125683, 377049, 1)],
  Step.prime 377051, Step.prime 377071, Step.prime 377099, Step.prime 377123,
  Step.prime 377147, Step.prime 377173, Step.prime 377197, Step.prime 377219,
  Step.prime 377231, Step.prime 377257, Step.prime 377263, Step.prime 377291,
  Step.prime 377297,
  Step.gap 377298 377327 188653 377306 [(34301, 377311, 5)],
  Step.prime 377327, Step.prime 377353, Step.prime 377371, Step.prime 377393,
  Step.gap 377421 377459 188711 377422 [(11437, 377421, 16)],
  Step.gap 377430 377459 188719 377438 [(125813, 377439, 1)],
  Step.prime 377459, Step.prime 377477, Step.prime 377491, Step.prime 377513,
  Step.prime 377537, Step.prime 377563, Step.prime 377581, Step.prime 377599,
  Step.prime 377623, Step.prime 377633, Step.prime 377653, Step.prime 377681,
  Step.prime 377687, Step.prime 377711, Step.prime 377737, Step.prime 377761,
  Step.prime 377789, Step.prime 377809, Step.prime 377831, Step.prime 377851,
  Step.prime 377873, Step.prime 377887, Step.prime 377911,
  Step.gap 377934 377963 62989 377934 [(857, 377937, 73), (827, 377939, 152), (857, 377937, 220), (827, 377939, 304), (857, 377937, 367)],
  Step.prime 377963, Step.prime 377981, Step.prime 377999, Step.prime 378023,
  Step.prime 378041,
  Step.gap 378042 378071 126023 378069 [(94513, 378052, 1), (94513, 378052, 2)],
  Step.prime 378071, Step.prime 378089, Step.prime 378101, Step.prime 378127,
  Step.prime 378151, Step.prime 378179, Step.prime 378193,
  Step.gap 378194 378223 126067 378201 [(75641, 378205, 1), (75641, 378205, 3)],
  Step.prime 378223, Step.prime 378241, Step.prime 378269, Step.prime 378289,
  Step.prime 378317
]
private lemma cert_chunk1 : checkChunk 376657 chunk1 378317 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 378324 378353 189169 378338 [(54049, 378343, 3)],
  Step.prime 378353, Step.prime 378379, Step.prime 378407,
  Step.gap 378410 378439 126143 378429 [(94603, 378412, 1), (94603, 378412, 2)],
  Step.prime 378439, Step.prime 378467, Step.prime 378493, Step.prime 378509,
  Step.prime 378533, Step.prime 378559, Step.prime 378583, Step.prime 378601,
  Step.prime 378629,
  Step.gap 378632 378661 126211 378633 [(75731, 378655, 1), (75731, 378655, 3)],
  Step.prime 378661, Step.prime 378683, Step.prime 378691, Step.prime 378713,
  Step.prime 378739, Step.prime 378761, Step.prime 378779, Step.prime 378793,
  Step.prime 378821, Step.prime 378823,
  Step.gap 378840 378869 189421 378842 [(54121, 378847, 3)],
  Step.prime 378869, Step.prime 378893, Step.prime 378919, Step.prime 378941,
  Step.prime 378967, Step.prime 378977, Step.prime 378997, Step.prime 379013,
  Step.prime 379039,
  Step.gap 379044 379073 189529 379058 [(126349, 379047, 1)],
  Step.prime 379073, Step.prime 379097, Step.prime 379123, Step.prime 379147,
  Step.prime 379163, Step.prime 379189, Step.prime 379207,
  Step.gap 379234 379273 189617 379234 [(1039, 379235, 182)],
  Step.gap 379244 379273 126421 379263 [(94811, 379244, 1), (94811, 379244, 2)],
  Step.prime 379273, Step.prime 379289, Step.prime 379307, Step.prime 379333,
  Step.prime 379343, Step.prime 379369, Step.prime 379397, Step.prime 379417,
  Step.prime 379441, Step.prime 379459,
  Step.gap 379470 379499 189743 379486 [(126493, 379479, 1)],
  Step.prime 379499, Step.prime 379513, Step.prime 379541, Step.prime 379549,
  Step.prime 379573, Step.prime 379597, Step.prime 379607, Step.prime 379633,
  Step.prime 379649, Step.prime 379667, Step.prime 379693, Step.prime 379721,
  Step.prime 379727, Step.prime 379751, Step.prime 379777, Step.prime 379787,
  Step.prime 379811, Step.prime 379837, Step.prime 379859, Step.prime 379877,
  Step.prime 379903, Step.prime 379931,
  Step.gap 379934 379963 189977 379954 [(126653, 379959, 1)],
  Step.prime 379963, Step.prime 379979, Step.prime 379999,
  Step.gap 380012 380041 95003 380012 [(76003, 380015, 1), (76003, 380015, 2), (76003, 380015, 3)]
]
private lemma cert_chunk2 : checkChunk 378317 chunk2 380012 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 380041, Step.prime 380059, Step.prime 380071,
  Step.gap 380088 380117 8263 380098 [(8087, 380089, 1), (8087, 380089, 2), (8087, 380089, 3), (8087, 380089, 4), (8087, 380089, 5), (8087, 380089, 6), (8087, 380089, 7), (8087, 380089, 8), (8087, 380089, 9), (8087, 380089, 10), (8087, 380089, 11), (8087, 380089, 12), (8087, 380089, 13), (8087, 380089, 14), (8087, 380089, 15), (8087, 380089, 16), (8087, 380089, 17), (8087, 380089, 18), (8087, 380089, 19), (8087, 380089, 20), (8087, 380089, 21), (8087, 380089, 22), (8087, 380089, 23), (8087, 380089, 24), (8087, 380089, 25), (8087, 380089, 26), (8087, 380089, 27), (8087, 380089, 28), (8087, 380089, 29), (8087, 380089, 30), (8087, 380089, 31), (8087, 380089, 32), (8087, 380089, 33), (8087, 380089, 34), (8087, 380089, 35), (8087, 380089, 36), (8087, 380089, 37), (8087, 380089, 38), (8087, 380089, 39), (8087, 380089, 40), (8087, 380089, 41), (8087, 380089, 42), (8087, 380089, 43), (8087, 380089, 44), (8087, 380089, 45)],
  Step.prime 380117, Step.prime 380141, Step.prime 380147,
  Step.gap 380150 380179 126719 380157 [(76031, 380155, 1), (76031, 380155, 3)],
  Step.prime 380179, Step.prime 380207, Step.prime 380231, Step.prime 380251,
  Step.prime 380269, Step.prime 380291, Step.prime 380311, Step.prime 380333,
  Step.gap 380334 380363 190181 380362 [(126781, 380343, 1)],
  Step.prime 380363, Step.prime 380383,
  Step.gap 380388 380417 95101 380404 [(76081, 380405, 1), (76081, 380405, 2), (76081, 380405, 3)],
  Step.prime 380417, Step.prime 380441, Step.prime 380461, Step.prime 380483,
  Step.prime 380503,
  Step.gap 380504 380533 190261 380522 [(126839, 380517, 1)],
  Step.prime 380533, Step.prime 380557, Step.prime 380563, Step.prime 380591,
  Step.gap 380592 380621 190301 380602 [(76123, 380615, 2)],
  Step.prime 380621, Step.prime 380641, Step.prime 380657,
  Step.gap 380678 380707 190339 380678 [(13127, 380683, 14)],
  Step.prime 380707, Step.prime 380729, Step.prime 380753, Step.prime 380777,
  Step.prime 380803, Step.prime 380819, Step.prime 380843, Step.prime 380869,
  Step.prime 380881, Step.prime 380909, Step.prime 380929, Step.prime 380957,
  Step.prime 380983, Step.prime 381011, Step.prime 381037, Step.prime 381061,
  Step.prime 381077, Step.prime 381103,
  Step.gap 381130 381167 38113 381130 [(3529, 381132, 10), (3529, 381132, 21), (3529, 381132, 32), (3529, 381132, 43), (1483, 381131, 128), (3529, 381132, 64), (3529, 381132, 75), (3529, 381132, 86), (3529, 381132, 97)],
  Step.gap 381138 381167 190579 381158 [(127051, 381153, 1)],
  Step.prime 381167, Step.prime 381181, Step.prime 381209, Step.prime 381233,
  Step.prime 381253,
  Step.gap 381258 381287 190639 381278 [(76253, 381265, 2)],
  Step.prime 381287, Step.prime 381301, Step.prime 381323, Step.prime 381347,
  Step.prime 381373, Step.prime 381401, Step.prime 381419, Step.prime 381443,
  Step.prime 381467, Step.prime 381487, Step.prime 381509, Step.prime 381533,
  Step.prime 381559, Step.prime 381569,
  Step.gap 381578 381607 190793 381586 [(25439, 381585, 7)],
  Step.prime 381607, Step.prime 381631, Step.prime 381659, Step.prime 381673,
  Step.prime 381697, Step.prime 381713, Step.prime 381739
]
private lemma cert_chunk3 : checkChunk 380012 chunk3 381739 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 381761,
  Step.gap 381762 381791 190891 381782 [(127261, 381783, 1)],
  Step.prime 381791, Step.prime 381817, Step.prime 381841, Step.prime 381859,
  Step.gap 381882 381911 95471 381884 [(63647, 381882, 1), (3637, 381885, 52), (63647, 381882, 4)],
  Step.prime 381911, Step.prime 381937, Step.prime 381949, Step.prime 381977,
  Step.prime 382003, Step.prime 382021, Step.prime 382037, Step.prime 382061,
  Step.prime 382087, Step.prime 382103, Step.prime 382117,
  Step.gap 382134 382163 191071 382142 [(8887, 382141, 21)],
  Step.prime 382163, Step.prime 382189,
  Step.gap 382200 382229 127403 382209 [(76441, 382205, 1), (76441, 382205, 3)],
  Step.prime 382229, Step.prime 382253, Step.prime 382271,
  Step.gap 382274 382303 191143 382286 [(14159, 382293, 13)],
  Step.prime 382303, Step.prime 382331, Step.prime 382357, Step.prime 382373,
  Step.prime 382391,
  Step.gap 382398 382427 95603 382412 [(76481, 382405, 1), (76481, 382405, 2), (76481, 382405, 3)],
  Step.prime 382427, Step.prime 382429, Step.prime 382457, Step.prime 382463,
  Step.gap 382464 382493 191237 382474 [(127493, 382479, 1)],
  Step.prime 382493, Step.prime 382519, Step.prime 382541, Step.prime 382567,
  Step.prime 382589, Step.prime 382601, Step.prime 382621, Step.prime 382649,
  Step.prime 382663,
  Step.gap 382664 382693 191341 382682 [(76537, 382685, 2)],
  Step.prime 382693, Step.prime 382709, Step.prime 382729, Step.prime 382751,
  Step.prime 382777, Step.prime 382801, Step.prime 382813,
  Step.gap 382814 382843 191413 382826 [(127609, 382827, 1)],
  Step.prime 382843, Step.prime 382871, Step.prime 382883,
  Step.gap 382890 382919 191453 382906 [(127637, 382911, 1)],
  Step.prime 382919, Step.prime 382939, Step.prime 382961, Step.prime 382979,
  Step.prime 382999, Step.prime 383023, Step.prime 383051, Step.prime 383077,
  Step.prime 383101, Step.prime 383113,
  Step.gap 383114 383143 191563 383126 [(127711, 383133, 1)],
  Step.prime 383143, Step.prime 383171, Step.prime 383179,
  Step.gap 383190 383219 191599 383198 [(127733, 383199, 1)],
  Step.prime 383219, Step.prime 383221,
  Step.gap 383232 383261 191621 383242 [(127747, 383241, 1)],
  Step.prime 383261, Step.prime 383281, Step.prime 383303, Step.prime 383321,
  Step.prime 383347, Step.prime 383371, Step.prime 383399
]
private lemma cert_chunk4 : checkChunk 381739 chunk4 383399 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 383419, Step.prime 383429,
  Step.gap 383430 383459 191717 383434 [(127819, 383457, 1)],
  Step.prime 383459, Step.prime 383483, Step.prime 383489,
  Step.gap 383490 383519 191749 383498 [(127837, 383511, 1)],
  Step.prime 383519, Step.prime 383533, Step.prime 383557, Step.prime 383573,
  Step.prime 383587, Step.prime 383611, Step.prime 383633, Step.prime 383659,
  Step.prime 383683, Step.prime 383693,
  Step.gap 383694 383723 191861 383722 [(34883, 383713, 5)],
  Step.prime 383723, Step.prime 383729, Step.prime 383753, Step.prime 383777,
  Step.prime 383797, Step.prime 383821, Step.prime 383839,
  Step.gap 383840 383869 191929 383858 [(127951, 383853, 1)],
  Step.prime 383869, Step.prime 383891, Step.prime 383917, Step.prime 383941,
  Step.prime 383969, Step.prime 383987, Step.prime 384001, Step.prime 384029,
  Step.prime 384049, Step.prime 384067, Step.prime 384089, Step.prime 384113,
  Step.prime 384133, Step.prime 384157, Step.prime 384173, Step.prime 384193,
  Step.prime 384203, Step.prime 384227, Step.prime 384253, Step.prime 384277,
  Step.prime 384301, Step.prime 384317, Step.prime 384343, Step.prime 384367,
  Step.prime 384383, Step.prime 384407,
  Step.gap 384408 384437 76883 384415 [(54919, 384433, 1), (54919, 384433, 2), (54919, 384433, 4), (54919, 384433, 5)],
  Step.prime 384437,
  Step.gap 384440 384469 192233 384466 [(128153, 384459, 1)],
  Step.prime 384469, Step.prime 384497, Step.prime 384509, Step.prime 384533,
  Step.prime 384547,
  Step.gap 384548 384577 128189 384567 [(96137, 384548, 1), (96137, 384548, 2)],
  Step.prime 384577, Step.prime 384599, Step.prime 384623, Step.prime 384641,
  Step.gap 384644 384673 192323 384646 [(128221, 384663, 1)],
  Step.prime 384673, Step.prime 384701, Step.prime 384719, Step.prime 384737,
  Step.prime 384757, Step.prime 384779,
  Step.gap 384788 384817 96199 384796 [(76961, 384805, 1), (76961, 384805, 2), (76961, 384805, 3)],
  Step.prime 384817, Step.prime 384841, Step.prime 384851,
  Step.gap 384860 384889 192431 384862 [(128291, 384873, 1)],
  Step.prime 384889, Step.prime 384913, Step.prime 384941, Step.prime 384961,
  Step.prime 384973, Step.prime 385001
]
private lemma cert_chunk5 : checkChunk 383399 chunk5 385001 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 385027, Step.prime 385039, Step.prime 385057, Step.prime 385081,
  Step.prime 385109, Step.prime 385129, Step.prime 385153, Step.prime 385171,
  Step.prime 385199, Step.prime 385223, Step.prime 385249, Step.prime 385267,
  Step.prime 385291,
  Step.gap 385292 385321 128437 385311 [(96329, 385316, 1), (96329, 385316, 2)],
  Step.prime 385321, Step.prime 385331, Step.prime 385351, Step.prime 385379,
  Step.prime 385403, Step.prime 385417, Step.prime 385433,
  Step.gap 385442 385471 128483 385449 [(24091, 385456, 5), (24091, 385456, 10)],
  Step.prime 385471, Step.prime 385493, Step.prime 385519, Step.prime 385537,
  Step.prime 385559, Step.prime 385579, Step.prime 385607, Step.prime 385631,
  Step.prime 385657, Step.prime 385663,
  Step.gap 385680 385709 128563 385689 [(77137, 385685, 1), (77137, 385685, 3)],
  Step.prime 385709,
  Step.gap 385710 385739 192859 385718 [(55103, 385721, 3)],
  Step.prime 385739, Step.prime 385741,
  Step.gap 385742 385771 192883 385766 [(77153, 385765, 2)],
  Step.prime 385771, Step.prime 385793, Step.prime 385817, Step.prime 385843,
  Step.prime 385859, Step.prime 385877, Step.prime 385901, Step.prime 385927,
  Step.prime 385943, Step.prime 385967, Step.prime 385991, Step.prime 386017,
  Step.prime 386041, Step.prime 386051,
  Step.gap 386054 386083 193031 386062 [(128693, 386079, 1)],
  Step.prime 386083, Step.prime 386093, Step.prime 386119, Step.prime 386143,
  Step.prime 386161, Step.prime 386173,
  Step.gap 386190 386219 77239 386195 [(55171, 386197, 1), (55171, 386197, 2), (55171, 386197, 4), (55171, 386197, 5)],
  Step.prime 386219, Step.prime 386237, Step.prime 386263, Step.prime 386279,
  Step.prime 386303, Step.prime 386329, Step.prime 386339, Step.prime 386363,
  Step.prime 386383, Step.prime 386411, Step.prime 386437,
  Step.gap 386442 386471 128819 386457 [(77291, 386455, 1), (77291, 386455, 3)],
  Step.prime 386471, Step.prime 386489, Step.prime 386501, Step.prime 386521,
  Step.prime 386549, Step.prime 386569, Step.prime 386587, Step.prime 386611,
  Step.prime 386629, Step.prime 386651, Step.prime 386677
]
private lemma cert_chunk6 : checkChunk 385001 chunk6 386677 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 386693, Step.prime 386719, Step.prime 386747,
  Step.gap 386748 386777 193387 386774 [(128923, 386769, 1)],
  Step.prime 386777,
  Step.gap 386780 386809 193393 386786 [(77359, 386795, 2)],
  Step.prime 386809,
  Step.gap 386810 386839 128941 386823 [(96703, 386812, 1), (96703, 386812, 2)],
  Step.prime 386839, Step.prime 386851,
  Step.gap 386858 386887 193433 386866 [(128959, 386877, 1)],
  Step.prime 386887, Step.prime 386891,
  Step.gap 386892 386921 193451 386902 [(128971, 386913, 1)],
  Step.prime 386921, Step.prime 386927,
  Step.gap 386934 386963 193469 386938 [(128983, 386949, 1)],
  Step.prime 386963, Step.prime 386989, Step.prime 387017, Step.prime 387031,
  Step.prime 387047, Step.prime 387071, Step.prime 387089, Step.prime 387109,
  Step.prime 387137, Step.prime 387161, Step.prime 387187, Step.prime 387203,
  Step.prime 387227, Step.prime 387253, Step.prime 387281, Step.prime 387307,
  Step.prime 387329, Step.prime 387341,
  Step.gap 387342 387371 193679 387358 [(129121, 387363, 1)],
  Step.prime 387371, Step.prime 387397, Step.prime 387403,
  Step.gap 387404 387433 193703 387406 [(35221, 387431, 5)],
  Step.prime 387433, Step.prime 387449, Step.prime 387463,
  Step.gap 387464 387493 193741 387482 [(20393, 387467, 9)],
  Step.prime 387493, Step.prime 387509, Step.prime 387529, Step.prime 387551,
  Step.prime 387577, Step.prime 387587, Step.prime 387613, Step.prime 387641,
  Step.prime 387659, Step.prime 387683, Step.prime 387707, Step.prime 387727,
  Step.prime 387749, Step.prime 387763, Step.prime 387791, Step.prime 387799,
  Step.gap 387810 387839 96953 387812 [(77563, 387815, 1), (77563, 387815, 2), (77563, 387815, 3)],
  Step.prime 387839, Step.prime 387857,
  Step.gap 387882 387911 193943 387886 [(2143, 387883, 90)],
  Step.prime 387911, Step.prime 387917,
  Step.gap 387924 387953 129313 387939 [(77587, 387935, 1), (77587, 387935, 3)],
  Step.prime 387953, Step.prime 387977,
  Step.gap 387980 388009 194003 388006 [(25867, 388005, 7)],
  Step.prime 388009,
  Step.gap 388022 388051 194017 388034 [(129341, 388023, 1)],
  Step.prime 388051, Step.prime 388067, Step.prime 388081, Step.prime 388109,
  Step.prime 388133, Step.prime 388159, Step.prime 388187, Step.prime 388211,
  Step.prime 388237, Step.prime 388259, Step.prime 388277
]
private lemma cert_chunk7 : checkChunk 386677 chunk7 388277 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 388301, Step.prime 388319,
  Step.gap 388322 388351 194167 388334 [(129449, 388347, 1)],
  Step.prime 388351, Step.prime 388373, Step.prime 388391, Step.prime 388403,
  Step.gap 388430 388459 43159 388431 [(2207, 388432, 19), (2207, 388432, 39), (2207, 388432, 58), (2207, 388432, 78), (2207, 388432, 97), (2207, 388432, 117), (2207, 388432, 136), (2207, 388432, 156)],
  Step.prime 388459, Step.prime 388483, Step.prime 388499, Step.prime 388519,
  Step.prime 388541, Step.prime 388567, Step.prime 388573,
  Step.gap 388592 388621 129533 388599 [(77719, 388595, 1), (77719, 388595, 3)],
  Step.prime 388621,
  Step.gap 388622 388651 194323 388646 [(22861, 388637, 8)],
  Step.prime 388651, Step.prime 388673, Step.prime 388699, Step.prime 388727,
  Step.gap 388728 388757 194377 388754 [(129581, 388743, 1)],
  Step.prime 388757, Step.prime 388781, Step.prime 388793, Step.prime 388813,
  Step.prime 388837, Step.prime 388859, Step.prime 388879, Step.prime 388903,
  Step.prime 388931, Step.prime 388937, Step.prime 388963, Step.prime 388991,
  Step.prime 389003, Step.prime 389029, Step.prime 389057, Step.prime 389083,
  Step.prime 389111, Step.prime 389117, Step.prime 389141, Step.prime 389167,
  Step.prime 389189,
  Step.gap 389190 389219 194609 389218 [(129737, 389211, 1)],
  Step.prime 389219, Step.prime 389231,
  Step.gap 389240 389269 129749 389247 [(77849, 389245, 1), (77849, 389245, 3)],
  Step.prime 389269, Step.prime 389297, Step.prime 389303,
  Step.gap 389328 389357 38933 389330 [(8111, 389328, 4), (8111, 389328, 9), (8111, 389328, 14), (8111, 389328, 19), (661, 389329, 294), (8111, 389328, 28), (8111, 389328, 33), (8111, 389328, 38), (8111, 389328, 43)],
  Step.prime 389357, Step.prime 389381, Step.prime 389401,
  Step.gap 389408 389437 194713 389426 [(129803, 389409, 1)],
  Step.prime 389437, Step.prime 389461, Step.prime 389483, Step.prime 389507,
  Step.prime 389533, Step.prime 389561, Step.prime 389579, Step.prime 389591,
  Step.gap 389592 389621 194809 389618 [(43291, 389619, 4)],
  Step.prime 389621, Step.prime 389629, Step.prime 389651, Step.prime 389663,
  Step.prime 389687, Step.prime 389713, Step.prime 389723, Step.prime 389749,
  Step.prime 389773, Step.prime 389797, Step.prime 389819, Step.prime 389839,
  Step.prime 389867, Step.prime 389891, Step.prime 389911, Step.prime 389927,
  Step.prime 389953, Step.prime 389981
]
private lemma cert_chunk8 : checkChunk 388277 chunk8 389981 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 390001,
  Step.gap 390014 390043 65003 390018 [(55717, 390019, 1), (55717, 390019, 2), (55717, 390019, 3), (55717, 390019, 4), (55717, 390019, 5)],
  Step.prime 390043, Step.prime 390067, Step.prime 390083, Step.prime 390109,
  Step.prime 390119,
  Step.gap 390122 390151 195071 390142 [(130043, 390129, 1)],
  Step.prime 390151, Step.prime 390161,
  Step.gap 390162 390191 195089 390178 [(130057, 390171, 1)],
  Step.prime 390191, Step.prime 390211, Step.prime 390223,
  Step.gap 390234 390263 195121 390242 [(130079, 390237, 1)],
  Step.prime 390263, Step.prime 390289, Step.prime 390307, Step.prime 390323,
  Step.prime 390347, Step.prime 390373, Step.prime 390391, Step.prime 390419,
  Step.prime 390437, Step.prime 390463, Step.prime 390491, Step.prime 390503,
  Step.prime 390527, Step.prime 390553, Step.prime 390581,
  Step.gap 390607 390647 24413 390608 [(1361, 390607, 17), (1361, 390607, 35), (1361, 390607, 53), (1361, 390607, 71), (1361, 390607, 89), (1361, 390607, 107), (1361, 390607, 125), (1361, 390607, 143), (1361, 390607, 161), (1361, 390607, 179), (1361, 390607, 197), (1361, 390607, 215), (1361, 390607, 233), (1361, 390607, 251), (1361, 390607, 269)],
  Step.gap 390618 390647 195311 390622 [(130211, 390633, 1)],
  Step.prime 390647, Step.prime 390673,
  Step.gap 390674 390703 195343 390686 [(78139, 390695, 2)],
  Step.prime 390703, Step.prime 390727, Step.prime 390751, Step.prime 390763,
  Step.prime 390791, Step.prime 390809, Step.prime 390829, Step.prime 390851,
  Step.prime 390877, Step.prime 390893,
  Step.gap 390921 390953 130307 390921 [(3989, 390922, 32), (3989, 390922, 65)],
  Step.gap 390924 390953 195469 390938 [(55849, 390943, 3)],
  Step.prime 390953, Step.prime 390967, Step.prime 390991, Step.prime 391019,
  Step.prime 391031, Step.prime 391057, Step.prime 391073,
  Step.gap 391074 391103 195541 391082 [(130367, 391101, 1)],
  Step.prime 391103, Step.prime 391117, Step.prime 391133, Step.prime 391159,
  Step.prime 391177, Step.prime 391199, Step.prime 391219, Step.prime 391247,
  Step.prime 391273, Step.prime 391301,
  Step.gap 391302 391331 195659 391318 [(130439, 391317, 1)],
  Step.prime 391331, Step.prime 391351, Step.prime 391379, Step.prime 391403,
  Step.gap 391412 391441 195709 391418 [(130477, 391431, 1)],
  Step.prime 391441, Step.prime 391453,
  Step.gap 391458 391487 195739 391478 [(130489, 391467, 1)],
  Step.prime 391487,
  Step.gap 391490 391519 195751 391502 [(78301, 391505, 2)],
  Step.prime 391519, Step.prime 391537, Step.prime 391553, Step.prime 391579,
  Step.gap 391584 391613 130531 391593 [(78317, 391585, 1), (78317, 391585, 3)],
  Step.prime 391613, Step.prime 391639, Step.prime 391661
]
private lemma cert_chunk9 : checkChunk 389981 chunk9 391661 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 391679, Step.prime 391693, Step.prime 391717, Step.prime 391739,
  Step.prime 391757,
  Step.gap 391760 391789 195893 391786 [(130589, 391767, 1)],
  Step.prime 391789, Step.prime 391817, Step.prime 391823, Step.prime 391847,
  Step.prime 391873, Step.prime 391891, Step.prime 391907, Step.prime 391921,
  Step.prime 391939, Step.prime 391967, Step.prime 391987, Step.prime 392011,
  Step.prime 392033, Step.prime 392059, Step.prime 392087, Step.prime 392113,
  Step.prime 392131, Step.prime 392159, Step.prime 392177, Step.prime 392201,
  Step.prime 392221, Step.prime 392239, Step.prime 392267, Step.prime 392281,
  Step.prime 392299, Step.prime 392321, Step.prime 392347, Step.prime 392363,
  Step.prime 392389,
  Step.gap 392394 392423 196201 392402 [(78479, 392395, 2)],
  Step.prime 392423, Step.prime 392443, Step.prime 392467, Step.prime 392489,
  Step.prime 392503, Step.prime 392531, Step.prime 392549, Step.prime 392569,
  Step.prime 392593, Step.prime 392611, Step.prime 392629, Step.prime 392647,
  Step.prime 392669,
  Step.gap 392670 392699 196337 392674 [(78539, 392695, 2)],
  Step.prime 392699, Step.prime 392723, Step.prime 392741, Step.prime 392767,
  Step.gap 392774 392803 196387 392774 [(130927, 392781, 1)],
  Step.prime 392803, Step.prime 392831, Step.prime 392857, Step.prime 392879,
  Step.prime 392893, Step.prime 392911, Step.prime 392929, Step.prime 392957,
  Step.prime 392983, Step.prime 393007, Step.prime 393031, Step.prime 393059,
  Step.prime 393083, Step.prime 393109, Step.prime 393137, Step.prime 393161,
  Step.prime 393187, Step.prime 393209,
  Step.gap 393212 393241 196613 393226 [(131071, 393213, 1)],
  Step.prime 393241, Step.prime 393257, Step.prime 393271, Step.prime 393299,
  Step.prime 393311, Step.prime 393331,
  Step.gap 393332 393361 131113 393339 [(49169, 393352, 2), (49169, 393352, 5)],
  Step.prime 393361, Step.prime 393383
]
private lemma cert_chunk10 : checkChunk 391661 chunk10 393383 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 393403, Step.prime 393413,
  Step.gap 393422 393451 196717 393434 [(131143, 393429, 1)],
  Step.prime 393451, Step.prime 393479, Step.prime 393487,
  Step.gap 393488 393517 196751 393502 [(131171, 393513, 1)],
  Step.prime 393517, Step.prime 393541, Step.prime 393557, Step.prime 393583,
  Step.prime 393611, Step.prime 393637, Step.prime 393649, Step.prime 393677,
  Step.prime 393697, Step.prime 393721, Step.prime 393749, Step.prime 393761,
  Step.prime 393779, Step.prime 393797,
  Step.gap 393814 393847 196907 393814 [(3613, 393817, 54)],
  Step.gap 393818 393847 196919 393838 [(56263, 393841, 3)],
  Step.prime 393847, Step.prime 393871,
  Step.gap 393872 393901 131297 393891 [(98473, 393892, 1), (98473, 393892, 2)],
  Step.prime 393901, Step.prime 393929, Step.prime 393947, Step.prime 393961,
  Step.prime 393989, Step.prime 394007, Step.prime 394019, Step.prime 394039,
  Step.prime 394063, Step.prime 394073, Step.prime 394099, Step.prime 394123,
  Step.prime 394129, Step.prime 394157, Step.prime 394169, Step.prime 394187,
  Step.prime 394211, Step.prime 394223, Step.prime 394249, Step.prime 394271,
  Step.prime 394291, Step.prime 394319, Step.prime 394327,
  Step.gap 394328 394357 131449 394347 [(56333, 394331, 2), (56333, 394331, 4)],
  Step.prime 394357, Step.prime 394369, Step.prime 394393, Step.prime 394411,
  Step.gap 394424 394453 131479 394437 [(78887, 394435, 1), (78887, 394435, 3)],
  Step.prime 394453, Step.prime 394481, Step.prime 394507, Step.prime 394529,
  Step.prime 394549, Step.prime 394577, Step.prime 394601, Step.prime 394619,
  Step.prime 394643,
  Step.gap 394644 394673 98663 394652 [(78929, 394645, 1), (78929, 394645, 2), (78929, 394645, 3)],
  Step.prime 394673, Step.prime 394699, Step.prime 394727, Step.prime 394747,
  Step.prime 394759, Step.prime 394787, Step.prime 394813, Step.prime 394837,
  Step.prime 394861, Step.prime 394879, Step.prime 394897,
  Step.gap 394902 394931 197453 394906 [(131641, 394923, 1)],
  Step.prime 394931, Step.prime 394943, Step.prime 394969, Step.prime 394993,
  Step.gap 394994 395023 197507 395014 [(131671, 395013, 1)],
  Step.prime 395023
]
private lemma cert_chunk11 : checkChunk 393383 chunk11 395023 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 395047, Step.prime 395069, Step.prime 395093, Step.prime 395119,
  Step.prime 395147, Step.prime 395173, Step.prime 395201,
  Step.gap 395202 395231 197609 395218 [(131743, 395229, 1)],
  Step.prime 395231, Step.prime 395251, Step.prime 395273, Step.prime 395293,
  Step.prime 395321, Step.prime 395323,
  Step.gap 395348 395377 131783 395349 [(98837, 395348, 1), (98837, 395348, 2)],
  Step.prime 395377, Step.prime 395383, Step.prime 395407, Step.prime 395431,
  Step.prime 395459,
  Step.gap 395462 395491 197741 395482 [(43943, 395487, 4)],
  Step.prime 395491, Step.prime 395513, Step.prime 395537, Step.prime 395543,
  Step.gap 395552 395581 197779 395558 [(79111, 395555, 2)],
  Step.prime 395581, Step.prime 395597, Step.prime 395621, Step.prime 395627,
  Step.gap 395628 395657 98911 395644 [(56519, 395633, 1), (56519, 395633, 3), (56519, 395633, 5)],
  Step.prime 395657, Step.prime 395677, Step.prime 395701, Step.prime 395719,
  Step.prime 395741, Step.prime 395767,
  Step.gap 395774 395803 197893 395786 [(131927, 395781, 1)],
  Step.prime 395803,
  Step.gap 395820 395849 131941 395823 [(13649, 395821, 9), (13649, 395821, 19)],
  Step.prime 395849, Step.prime 395873, Step.prime 395897, Step.prime 395921,
  Step.gap 395924 395953 197971 395942 [(79187, 395935, 2)],
  Step.prime 395953, Step.prime 395971,
  Step.gap 395972 396001 98999 395996 [(56569, 395983, 1), (56569, 395983, 3), (56569, 395983, 5)],
  Step.prime 396001, Step.prime 396029, Step.prime 396043, Step.prime 396061,
  Step.prime 396079, Step.prime 396107, Step.prime 396119,
  Step.gap 396128 396157 198073 396146 [(132049, 396147, 1)],
  Step.prime 396157, Step.prime 396181, Step.prime 396203, Step.prime 396217,
  Step.prime 396239, Step.prime 396259, Step.prime 396269, Step.prime 396293,
  Step.prime 396311, Step.prime 396323, Step.prime 396349, Step.prime 396377,
  Step.prime 396379,
  Step.gap 396384 396413 198197 396394 [(79279, 396395, 2)],
  Step.prime 396413, Step.prime 396437, Step.prime 396449,
  Step.gap 396450 396479 132157 396471 [(99119, 396476, 1), (99119, 396476, 2)],
  Step.prime 396479,
  Step.gap 396480 396509 198251 396502 [(132169, 396507, 1)],
  Step.prime 396509, Step.prime 396533, Step.prime 396547, Step.prime 396563,
  Step.prime 396581, Step.prime 396601, Step.prime 396629
]
private lemma cert_chunk12 : checkChunk 395023 chunk12 396629 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 396647, Step.prime 396667, Step.prime 396679, Step.prime 396703,
  Step.prime 396719, Step.prime 396733,
  Step.gap 396759 396833 9227 396761 [(1093, 396759, 8), (1093, 396759, 16), (1093, 396759, 25), (1093, 396759, 33), (1093, 396759, 42), (1093, 396759, 50), (1093, 396759, 59), (1093, 396759, 67), (743, 396762, 111), (1093, 396759, 84), (1093, 396759, 92), (1093, 396759, 101), (1093, 396759, 109), (1093, 396759, 118), (1093, 396759, 126), (743, 396762, 198), (1093, 396759, 143), (743, 396762, 223), (1093, 396759, 160), (1093, 396759, 168), (1093, 396759, 177), (1093, 396759, 185), (1093, 396759, 194), (1093, 396759, 202), (743, 396762, 310), (1093, 396759, 219), (743, 396762, 335), (1093, 396759, 236), (1093, 396759, 244), (1093, 396759, 253), (1093, 396759, 261), (1093, 396759, 270), (1093, 396759, 278), (743, 396762, 422), (1093, 396759, 295), (1093, 396759, 303), (1093, 396759, 312), (1093, 396759, 320), (1093, 396759, 329), (1093, 396759, 337), (1093, 396759, 346), (1093, 396759, 354)],
  Step.gap 396785 396833 79357 396785 [(5087, 396786, 15), (5087, 396786, 31), (5087, 396786, 46), (5087, 396786, 62)],
  Step.gap 396804 396833 56687 396809 [(7487, 396811, 7), (7487, 396811, 15), (7487, 396811, 22), (7487, 396811, 30), (7487, 396811, 37), (7487, 396811, 45)],
  Step.prime 396833,
  Step.gap 396842 396871 198427 396854 [(132287, 396861, 1)],
  Step.prime 396871, Step.prime 396887,
  Step.gap 396890 396919 132299 396897 [(99223, 396892, 1), (99223, 396892, 2)],
  Step.prime 396919, Step.prime 396947, Step.prime 396971, Step.prime 396997,
  Step.prime 397013, Step.prime 397037, Step.prime 397063, Step.prime 397073,
  Step.prime 397099, Step.prime 397127, Step.prime 397153, Step.prime 397181,
  Step.prime 397183, Step.prime 397211, Step.prime 397237, Step.prime 397259,
  Step.prime 397283, Step.prime 397303,
  Step.gap 397308 397337 198659 397318 [(132439, 397317, 1)],
  Step.prime 397337, Step.prime 397361, Step.prime 397379,
  Step.gap 397398 397427 198701 397402 [(132469, 397407, 1)],
  Step.prime 397427, Step.prime 397433, Step.prime 397459, Step.prime 397469,
  Step.prime 397493, Step.prime 397519, Step.prime 397547, Step.prime 397567,
  Step.prime 397591, Step.prime 397597,
  Step.gap 397604 397633 198811 397622 [(132541, 397623, 1)],
  Step.prime 397633, Step.prime 397643,
  Step.gap 397644 397673 198833 397666 [(79531, 397655, 2)],
  Step.prime 397673, Step.prime 397697, Step.prime 397723, Step.prime 397751,
  Step.prime 397763,
  Step.gap 397770 397799 56827 397789 [(39779, 397790, 1), (39779, 397790, 2), (39779, 397790, 4), (39779, 397790, 5), (39779, 397790, 7), (39779, 397790, 8)],
  Step.prime 397799, Step.prime 397811, Step.prime 397829, Step.prime 397849,
  Step.prime 397867,
  Step.gap 397868 397897 198943 397886 [(132631, 397893, 1)],
  Step.prime 397897, Step.prime 397921, Step.prime 397939, Step.prime 397963,
  Step.prime 397981,
  Step.gap 397982 398011 198997 397994 [(132667, 398001, 1)],
  Step.prime 398011, Step.prime 398039, Step.prime 398063, Step.prime 398087,
  Step.prime 398113, Step.prime 398129, Step.prime 398149, Step.prime 398171,
  Step.gap 398178 398207 14221 398188 [(5381, 398194, 2), (5381, 398194, 5), (5381, 398194, 7), (5381, 398194, 10), (5381, 398194, 13), (5381, 398194, 15), (5381, 398194, 18), (5381, 398194, 21), (5381, 398194, 23), (5381, 398194, 26), (5381, 398194, 29), (5381, 398194, 31), (5381, 398194, 34), (1709, 398197, 116), (5381, 398194, 39), (5381, 398194, 42), (5381, 398194, 44), (5381, 398194, 47), (5381, 398194, 50), (5381, 398194, 52), (5381, 398194, 55), (5381, 398194, 58), (5381, 398194, 60), (5381, 398194, 63), (5381, 398194, 66), (5381, 398194, 68), (5381, 398194, 71)],
  Step.prime 398207, Step.prime 398227, Step.prime 398249, Step.prime 398273,
  Step.prime 398287
]
private lemma cert_chunk13 : checkChunk 396629 chunk13 398287 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 398311, Step.prime 398339, Step.prime 398357, Step.prime 398369,
  Step.prime 398393, Step.prime 398417, Step.prime 398441, Step.prime 398467,
  Step.prime 398491, Step.prime 398509,
  Step.gap 398510 398539 199267 398534 [(44281, 398529, 4)],
  Step.prime 398539, Step.prime 398557, Step.prime 398581, Step.prime 398609,
  Step.prime 398627,
  Step.gap 398640 398669 199321 398642 [(36241, 398651, 5)],
  Step.prime 398669, Step.prime 398693, Step.prime 398711, Step.prime 398731,
  Step.prime 398759, Step.prime 398771,
  Step.gap 398784 398813 199399 398798 [(132929, 398787, 1)],
  Step.prime 398813, Step.prime 398833, Step.prime 398857, Step.prime 398863,
  Step.prime 398887, Step.prime 398903, Step.prime 398921, Step.prime 398941,
  Step.prime 398969, Step.prime 398989,
  Step.gap 398994 399023 199501 399002 [(79801, 399005, 2)],
  Step.prime 399023, Step.prime 399043, Step.prime 399071, Step.prime 399097,
  Step.prime 399107, Step.prime 399131, Step.prime 399151, Step.prime 399173,
  Step.prime 399197, Step.prime 399221, Step.prime 399241, Step.prime 399263,
  Step.prime 399283,
  Step.gap 399309 399353 133103 399309 [(1171, 399311, 113), (1171, 399311, 227)],
  Step.gap 399324 399353 199669 399338 [(133109, 399327, 1)],
  Step.prime 399353, Step.prime 399379, Step.prime 399403, Step.prime 399409,
  Step.prime 399433, Step.prime 399439,
  Step.gap 399444 399473 199729 399458 [(133153, 399459, 1)],
  Step.prime 399473, Step.prime 399499, Step.prime 399527, Step.prime 399541,
  Step.prime 399557, Step.prime 399583, Step.prime 399601, Step.prime 399617,
  Step.prime 399643, Step.prime 399667, Step.prime 399691, Step.prime 399719,
  Step.prime 399739, Step.prime 399761, Step.prime 399787, Step.prime 399793,
  Step.gap 399820 399851 19991 399820 [(5477, 399821, 3), (5477, 399821, 7), (5477, 399821, 10), (5477, 399821, 14), (5477, 399821, 18), (5477, 399821, 21), (5477, 399821, 25), (5477, 399821, 29), (5477, 399821, 32), (5477, 399821, 36), (5477, 399821, 40), (5477, 399821, 43), (5477, 399821, 47), (5477, 399821, 51), (5477, 399821, 54), (5477, 399821, 58), (5477, 399821, 62), (5477, 399821, 65), (5477, 399821, 69)],
  Step.gap 399822 399851 199921 399842 [(133283, 399849, 1)],
  Step.prime 399851, Step.prime 399871, Step.prime 399899, Step.prime 399913,
  Step.prime 399941, Step.prime 399953, Step.prime 399979, Step.prime 399989,
  Step.prime 400009
]
private lemma cert_chunk14 : checkChunk 398287 chunk14 400000 = true := by
  decide +kernel

private theorem erdos_677_m_375000_to_399999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 375000 ≤ m) (hm_hi : m < 400000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 376657
  · exact checkChunk_sound chunk0 375000 376657 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 378317
    · exact checkChunk_sound chunk1 376657 378317 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 380012
      · exact checkChunk_sound chunk2 378317 380012 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 381739
        · exact checkChunk_sound chunk3 380012 381739 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 383399
          · exact checkChunk_sound chunk4 381739 383399 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 385001
            · exact checkChunk_sound chunk5 383399 385001 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 386677
              · exact checkChunk_sound chunk6 385001 386677 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 388277
                · exact checkChunk_sound chunk7 386677 388277 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 389981
                  · exact checkChunk_sound chunk8 388277 389981 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 391661
                    · exact checkChunk_sound chunk9 389981 391661 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 393383
                      · exact checkChunk_sound chunk10 391661 393383 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 395023
                        · exact checkChunk_sound chunk11 393383 395023 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 396629
                          · exact checkChunk_sound chunk12 395023 396629 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 398287
                            · exact checkChunk_sound chunk13 396629 398287 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 398287 400000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_375000_to_399999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
