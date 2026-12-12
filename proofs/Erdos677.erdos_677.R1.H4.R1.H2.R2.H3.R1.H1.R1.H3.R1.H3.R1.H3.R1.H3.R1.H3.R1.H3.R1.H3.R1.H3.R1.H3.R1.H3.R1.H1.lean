import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [500000, 525000)` for all `29 <= k` using a 1244-step
prime-ladder and multi-witness gap certificate (1070 prime steps, 174 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 370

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 526000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 370) * (3 + 2 * 370) := by omega
    have hnodiv := noDivFrom_sound n 370 3 h (by omega) hbound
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
    decide (p2 < 526000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 526000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 526000) &&
    isPrimeFast pNext &&
    decide (p1 < 526000) && isPrimeFast p1 &&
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
  Step.prime 500029, Step.prime 500057, Step.prime 500083, Step.prime 500111,
  Step.prime 500119,
  Step.gap 500124 500153 250073 500146 [(33343, 500145, 7)],
  Step.prime 500153, Step.prime 500179, Step.prime 500197, Step.prime 500209,
  Step.prime 500237, Step.prime 500257,
  Step.gap 500258 500287 100057 500285 [(62533, 500264, 1), (62533, 500264, 3), (62533, 500264, 4), (62533, 500264, 6)],
  Step.prime 500287, Step.prime 500299, Step.prime 500321, Step.prime 500341,
  Step.prime 500369, Step.prime 500393, Step.prime 500417, Step.prime 500443,
  Step.prime 500471, Step.prime 500483, Step.prime 500509, Step.prime 500527,
  Step.gap 500538 500567 166849 500547 [(100109, 500545, 1), (100109, 500545, 3)],
  Step.prime 500567, Step.prime 500587, Step.prime 500603, Step.prime 500629,
  Step.gap 500642 500671 100129 500645 [(83443, 500658, 1), (83443, 500658, 2), (83443, 500658, 3), (83443, 500658, 4)],
  Step.prime 500671, Step.prime 500699, Step.prime 500723, Step.prime 500741,
  Step.gap 500748 500777 166919 500757 [(100153, 500765, 1), (100153, 500765, 3)],
  Step.prime 500777, Step.prime 500791, Step.prime 500809, Step.prime 500831,
  Step.prime 500839, Step.prime 500861, Step.prime 500887, Step.prime 500911,
  Step.prime 500933, Step.prime 500957, Step.prime 500977, Step.prime 501001,
  Step.prime 501029, Step.prime 501043,
  Step.gap 501048 501077 167023 501069 [(100213, 501065, 1), (100213, 501065, 3)],
  Step.prime 501077, Step.prime 501103, Step.prime 501131, Step.prime 501157,
  Step.prime 501173, Step.prime 501197, Step.prime 501223, Step.prime 501233,
  Step.prime 501257, Step.prime 501271, Step.prime 501299, Step.prime 501317,
  Step.prime 501343, Step.prime 501367, Step.prime 501383, Step.prime 501409,
  Step.prime 501427, Step.prime 501451, Step.prime 501463,
  Step.gap 501464 501493 250741 501482 [(167159, 501477, 1)],
  Step.prime 501493, Step.prime 501511,
  Step.gap 501532 501563 125383 501532 [(10903, 501538, 11), (9463, 501539, 26), (10903, 501538, 34)],
  Step.gap 501534 501563 250777 501554 [(9463, 501539, 26)],
  Step.prime 501563, Step.prime 501577, Step.prime 501601, Step.prime 501623,
  Step.prime 501637, Step.prime 501659,
  Step.gap 501662 501691 250841 501682 [(167221, 501663, 1)]
]
private lemma cert_chunk0 : checkChunk 500000 chunk0 501662 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 501691, Step.prime 501719, Step.prime 501731,
  Step.gap 501740 501769 250871 501742 [(167249, 501747, 1)],
  Step.prime 501769, Step.prime 501779, Step.prime 501803, Step.prime 501829,
  Step.prime 501841, Step.prime 501863, Step.prime 501889, Step.prime 501911,
  Step.prime 501931, Step.prime 501953, Step.prime 501971, Step.prime 501997,
  Step.prime 502013, Step.prime 502039, Step.prime 502063, Step.prime 502087,
  Step.prime 502093, Step.prime 502121, Step.prime 502141,
  Step.gap 502142 502171 251081 502162 [(167381, 502143, 1)],
  Step.prime 502171, Step.prime 502181,
  Step.gap 502188 502217 251099 502198 [(55799, 502191, 4)],
  Step.prime 502217, Step.prime 502237, Step.prime 502261, Step.prime 502277,
  Step.prime 502301, Step.prime 502321, Step.prime 502339,
  Step.gap 502364 502393 125591 502364 [(1019, 502367, 123), (1019, 502367, 246), (1019, 502367, 369)],
  Step.prime 502393, Step.prime 502421, Step.prime 502441, Step.prime 502451,
  Step.gap 502458 502487 251233 502466 [(167491, 502473, 1)],
  Step.prime 502487, Step.prime 502507, Step.prime 502517, Step.prime 502543,
  Step.prime 502553,
  Step.gap 502562 502591 251291 502582 [(167521, 502563, 1)],
  Step.prime 502591, Step.prime 502613, Step.prime 502633, Step.prime 502651,
  Step.prime 502669, Step.prime 502687, Step.prime 502703, Step.prime 502729,
  Step.gap 502740 502769 125687 502748 [(100549, 502745, 1), (100549, 502745, 2), (100549, 502745, 3)],
  Step.prime 502769, Step.prime 502787, Step.prime 502807, Step.prime 502829,
  Step.prime 502847, Step.prime 502861, Step.prime 502883,
  Step.gap 502890 502919 167633 502899 [(71843, 502901, 2), (71843, 502901, 4)],
  Step.prime 502919, Step.prime 502937, Step.prime 502961, Step.prime 502973,
  Step.gap 502974 503003 251501 503002 [(167663, 502989, 1)],
  Step.prime 503003, Step.prime 503017, Step.prime 503039, Step.prime 503053,
  Step.prime 503077,
  Step.gap 503094 503123 100621 503105 [(26479, 503101, 3), (26479, 503101, 7), (26479, 503101, 11), (26479, 503101, 15)],
  Step.prime 503123, Step.prime 503147, Step.prime 503159,
  Step.gap 503168 503197 167729 503187 [(62897, 503176, 2), (62897, 503176, 5)],
  Step.prime 503197, Step.prime 503213, Step.prime 503233, Step.prime 503249,
  Step.prime 503267
]
private lemma cert_chunk1 : checkChunk 501662 chunk1 503267 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 503287, Step.prime 503303, Step.prime 503317, Step.prime 503339,
  Step.prime 503359, Step.prime 503383, Step.prime 503407, Step.prime 503431,
  Step.prime 503453,
  Step.gap 503454 503483 251737 503474 [(100693, 503465, 2)],
  Step.prime 503483, Step.prime 503501,
  Step.gap 503514 503543 251761 503522 [(100703, 503515, 2)],
  Step.prime 503543, Step.prime 503563,
  Step.gap 503564 503593 251791 503582 [(167863, 503589, 1)],
  Step.prime 503593, Step.prime 503621, Step.prime 503647, Step.prime 503663,
  Step.gap 503678 503707 251843 503686 [(15263, 503679, 16)],
  Step.prime 503707, Step.prime 503717, Step.prime 503743, Step.prime 503771,
  Step.prime 503791, Step.prime 503819, Step.prime 503827, Step.prime 503851,
  Step.prime 503879,
  Step.gap 503882 503911 251947 503894 [(55987, 503883, 4)],
  Step.prime 503911, Step.prime 503939, Step.prime 503963, Step.prime 503989,
  Step.prime 504017,
  Step.gap 504018 504047 252017 504034 [(168013, 504039, 1)],
  Step.prime 504047, Step.prime 504073,
  Step.gap 504074 504103 252037 504074 [(168029, 504087, 1)],
  Step.prime 504103, Step.prime 504121, Step.prime 504149, Step.prime 504157,
  Step.prime 504181, Step.prime 504209, Step.prime 504221, Step.prime 504247,
  Step.prime 504269, Step.prime 504289, Step.prime 504311, Step.prime 504337,
  Step.prime 504359, Step.prime 504379, Step.prime 504403,
  Step.gap 504428 504457 168143 504429 [(126107, 504428, 1), (126107, 504428, 2)],
  Step.prime 504457, Step.prime 504479,
  Step.gap 504492 504521 252253 504506 [(45863, 504493, 5)],
  Step.prime 504521, Step.prime 504547, Step.prime 504563,
  Step.gap 504564 504593 252293 504586 [(168197, 504591, 1)],
  Step.prime 504593, Step.prime 504619, Step.prime 504631,
  Step.gap 504632 504661 252323 504646 [(168211, 504633, 1)],
  Step.prime 504661, Step.prime 504683,
  Step.gap 504698 504727 72101 504707 [(33647, 504705, 2), (33647, 504705, 4), (33647, 504705, 6), (33647, 504705, 8), (33647, 504705, 10), (33647, 504705, 12)],
  Step.prime 504727,
  Step.gap 504738 504767 168247 504741 [(31547, 504752, 5), (31547, 504752, 10)],
  Step.prime 504767, Step.prime 504787, Step.prime 504799, Step.prime 504821,
  Step.gap 504822 504851 252419 504838 [(168281, 504843, 1)],
  Step.prime 504851, Step.prime 504877, Step.prime 504901, Step.prime 504929,
  Step.prime 504953, Step.prime 504967
]
private lemma cert_chunk2 : checkChunk 503267 chunk2 504967 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 504991,
  Step.gap 504998 505027 252509 505018 [(56113, 505017, 4)],
  Step.prime 505027, Step.prime 505051, Step.prime 505073, Step.prime 505097,
  Step.prime 505123, Step.prime 505139, Step.prime 505159, Step.prime 505187,
  Step.prime 505213, Step.prime 505237,
  Step.gap 505248 505277 101051 505255 [(84211, 505266, 1), (84211, 505266, 2), (84211, 505266, 3), (84211, 505266, 4)],
  Step.prime 505277, Step.prime 505301, Step.prime 505327, Step.prime 505339,
  Step.prime 505367, Step.prime 505369,
  Step.gap 505370 505399 252691 505382 [(168463, 505389, 1)],
  Step.prime 505399, Step.prime 505411, Step.prime 505429, Step.prime 505447,
  Step.prime 505469, Step.prime 505493, Step.prime 505513, Step.prime 505537,
  Step.prime 505559, Step.prime 505573, Step.prime 505601, Step.prime 505619,
  Step.prime 505643, Step.prime 505669, Step.prime 505693, Step.prime 505711,
  Step.prime 505727,
  Step.gap 505730 505759 252877 505754 [(101149, 505745, 2)],
  Step.prime 505759, Step.prime 505781,
  Step.gap 505782 505811 252899 505798 [(168601, 505803, 1)],
  Step.prime 505811, Step.prime 505823,
  Step.gap 505838 505867 252919 505838 [(168617, 505851, 1)],
  Step.prime 505867, Step.prime 505877,
  Step.gap 505878 505907 252949 505898 [(168631, 505893, 1)],
  Step.prime 505907, Step.prime 505927, Step.prime 505949, Step.prime 505969,
  Step.prime 505979,
  Step.gap 506006 506047 253003 506006 [(6247, 506007, 40)],
  Step.gap 506018 506047 253013 506026 [(168677, 506031, 1)],
  Step.prime 506047, Step.prime 506071, Step.prime 506083, Step.prime 506101,
  Step.prime 506119, Step.prime 506147, Step.prime 506173, Step.prime 506201,
  Step.prime 506213,
  Step.gap 506222 506251 168743 506229 [(46021, 506231, 3), (46021, 506231, 7)],
  Step.prime 506251, Step.prime 506269, Step.prime 506291,
  Step.gap 506298 506327 253159 506318 [(168769, 506307, 1)],
  Step.prime 506327, Step.prime 506351, Step.prime 506357, Step.prime 506381,
  Step.prime 506393, Step.prime 506417, Step.prime 506423, Step.prime 506449,
  Step.prime 506461, Step.prime 506479, Step.prime 506507, Step.prime 506533,
  Step.prime 506551, Step.prime 506573, Step.prime 506599
]
private lemma cert_chunk3 : checkChunk 504967 chunk3 506599 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 506609, Step.prime 506629, Step.prime 506647, Step.prime 506663,
  Step.prime 506689, Step.prime 506699,
  Step.gap 506700 506729 253361 506722 [(168901, 506703, 1)],
  Step.prime 506729, Step.prime 506743,
  Step.gap 506744 506773 253381 506762 [(14479, 506765, 17)],
  Step.prime 506773, Step.prime 506797, Step.prime 506809, Step.prime 506837,
  Step.prime 506861, Step.prime 506887, Step.prime 506911, Step.prime 506929,
  Step.prime 506941, Step.prime 506963, Step.prime 506983, Step.prime 506999,
  Step.gap 507000 507029 253507 507014 [(169009, 507027, 1)],
  Step.prime 507029, Step.prime 507049, Step.prime 507077, Step.prime 507103,
  Step.prime 507119, Step.prime 507139, Step.prime 507163,
  Step.gap 507164 507193 169063 507189 [(63397, 507176, 2), (63397, 507176, 5)],
  Step.prime 507193, Step.prime 507217,
  Step.gap 507245 507289 101449 507245 [(4973, 507246, 20), (4973, 507246, 40), (4973, 507246, 61), (4973, 507246, 81)],
  Step.gap 507260 507289 253637 507274 [(72467, 507269, 3)],
  Step.prime 507289, Step.prime 507317, Step.prime 507329, Step.prime 507349,
  Step.prime 507371, Step.prime 507383, Step.prime 507401, Step.prime 507421,
  Step.prime 507431,
  Step.gap 507432 507461 253717 507434 [(169151, 507453, 1)],
  Step.prime 507461,
  Step.gap 507462 507491 253741 507482 [(169159, 507477, 1)],
  Step.prime 507491, Step.prime 507503, Step.prime 507523,
  Step.gap 507528 507557 253769 507538 [(169181, 507543, 1)],
  Step.prime 507557, Step.prime 507571, Step.prime 507599, Step.prime 507607,
  Step.prime 507631, Step.prime 507641, Step.prime 507667, Step.prime 507691,
  Step.prime 507719, Step.prime 507743, Step.prime 507757, Step.prime 507781,
  Step.prime 507809, Step.prime 507827, Step.prime 507839,
  Step.gap 507854 507883 126967 507868 [(101573, 507865, 1), (101573, 507865, 2), (101573, 507865, 3)],
  Step.prime 507883, Step.prime 507907, Step.prime 507919, Step.prime 507937,
  Step.prime 507961, Step.prime 507979,
  Step.gap 507980 508009 254003 508006 [(169327, 507981, 1)],
  Step.prime 508009, Step.prime 508037,
  Step.gap 508044 508073 254027 508054 [(101611, 508055, 2)],
  Step.prime 508073, Step.prime 508097, Step.prime 508103, Step.prime 508129,
  Step.gap 508130 508159 254071 508142 [(101627, 508135, 2)],
  Step.prime 508159
]
private lemma cert_chunk4 : checkChunk 506599 chunk4 508159 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 508187, Step.prime 508213, Step.prime 508237, Step.prime 508259,
  Step.prime 508273, Step.prime 508301, Step.prime 508327, Step.prime 508349,
  Step.prime 508373, Step.prime 508393,
  Step.gap 508404 508433 254209 508418 [(169471, 508413, 1)],
  Step.prime 508433, Step.prime 508451, Step.prime 508477, Step.prime 508499,
  Step.prime 508517, Step.prime 508531, Step.prime 508559, Step.prime 508583,
  Step.gap 508590 508619 254299 508598 [(169531, 508593, 1)],
  Step.prime 508619, Step.prime 508643, Step.prime 508661,
  Step.gap 508664 508693 101737 508685 [(56519, 508671, 1), (56519, 508671, 3), (56519, 508671, 5), (56519, 508671, 7)],
  Step.prime 508693, Step.prime 508709, Step.prime 508727,
  Step.gap 508742 508771 254377 508754 [(169583, 508749, 1)],
  Step.prime 508771, Step.prime 508799, Step.prime 508817, Step.prime 508841,
  Step.prime 508867,
  Step.gap 508872 508901 254447 508894 [(169627, 508881, 1)],
  Step.prime 508901, Step.prime 508919, Step.prime 508943, Step.prime 508969,
  Step.prime 508987,
  Step.gap 508994 509023 169667 509001 [(127249, 508996, 1), (127249, 508996, 2)],
  Step.prime 509023, Step.prime 509027, Step.prime 509053, Step.prime 509071,
  Step.prime 509087, Step.prime 509101, Step.prime 509123, Step.prime 509149,
  Step.gap 509174 509203 63647 509176 [(11069, 509174, 5), (11069, 509174, 11), (11069, 509174, 17), (1063, 509177, 239), (11069, 509174, 28), (11069, 509174, 34), (11069, 509174, 40)],
  Step.prime 509203, Step.prime 509227, Step.prime 509239, Step.prime 509263,
  Step.prime 509287, Step.prime 509297, Step.prime 509317, Step.prime 509329,
  Step.gap 509330 509359 169783 509349 [(101869, 509345, 1), (101869, 509345, 3)],
  Step.prime 509359, Step.prime 509363, Step.prime 509389, Step.prime 509417,
  Step.prime 509441, Step.prime 509449, Step.prime 509477,
  Step.gap 509484 509513 254753 509506 [(169831, 509493, 1)],
  Step.prime 509513, Step.prime 509521, Step.prime 509549, Step.prime 509573,
  Step.prime 509591, Step.prime 509603, Step.prime 509623, Step.prime 509647,
  Step.prime 509659, Step.prime 509687, Step.prime 509699, Step.prime 509723,
  Step.prime 509741, Step.prime 509767, Step.prime 509783, Step.prime 509801,
  Step.gap 509804 509833 254911 509822 [(169943, 509829, 1)]
]
private lemma cert_chunk5 : checkChunk 508159 chunk5 509804 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 509833, Step.prime 509843, Step.prime 509867, Step.prime 509879,
  Step.gap 509880 509909 254941 509882 [(101977, 509885, 2)],
  Step.prime 509909, Step.prime 509921, Step.prime 509947, Step.prime 509963,
  Step.prime 509989, Step.prime 510007, Step.prime 510031, Step.prime 510049,
  Step.prime 510077, Step.prime 510101, Step.prime 510127, Step.prime 510137,
  Step.prime 510157, Step.prime 510179, Step.prime 510203, Step.prime 510227,
  Step.prime 510253, Step.prime 510271, Step.prime 510299, Step.prime 510319,
  Step.prime 510331,
  Step.gap 510332 510361 255179 510358 [(170111, 510333, 1)],
  Step.prime 510361, Step.prime 510383, Step.prime 510403,
  Step.gap 510420 510449 170141 510423 [(127607, 510428, 1), (127607, 510428, 2)],
  Step.prime 510449, Step.prime 510463, Step.prime 510481,
  Step.gap 510500 510529 255253 510506 [(170167, 510501, 1)],
  Step.prime 510529, Step.prime 510553, Step.prime 510581, Step.prime 510589,
  Step.prime 510617, Step.prime 510619,
  Step.gap 510647 510677 21277 510648 [(4519, 510647, 4), (4519, 510647, 9), (4519, 510647, 14), (4519, 510647, 18), (4519, 510647, 23), (4519, 510647, 28), (4519, 510647, 32), (4519, 510647, 37), (4519, 510647, 42), (4519, 510647, 47), (4519, 510647, 51), (4519, 510647, 56), (4519, 510647, 61), (4519, 510647, 65), (4519, 510647, 70), (4519, 510647, 75), (4519, 510647, 80), (4519, 510647, 84), (4519, 510647, 89), (4519, 510647, 94), (4519, 510647, 98), (4519, 510647, 103), (4519, 510647, 108)],
  Step.gap 510648 510677 255329 510658 [(72953, 510671, 3)],
  Step.prime 510677, Step.prime 510691, Step.prime 510709,
  Step.gap 510722 510751 255361 510722 [(170243, 510729, 1)],
  Step.prime 510751, Step.prime 510773, Step.prime 510793, Step.prime 510817,
  Step.prime 510827, Step.prime 510847,
  Step.gap 510860 510889 127717 510868 [(17029, 510870, 7), (13099, 510861, 19), (17029, 510870, 22)],
  Step.prime 510889, Step.prime 510907, Step.prime 510931, Step.prime 510943,
  Step.gap 510960 510989 46451 510961 [(28387, 510966, 1), (28387, 510966, 3), (28387, 510966, 4), (28387, 510966, 6), (28387, 510966, 8), (28387, 510966, 9), (28387, 510966, 11), (28387, 510966, 13), (28387, 510966, 14), (28387, 510966, 16)],
  Step.prime 510989, Step.prime 511013, Step.prime 511039, Step.prime 511061,
  Step.prime 511087, Step.prime 511111, Step.prime 511123, Step.prime 511151,
  Step.prime 511177, Step.prime 511201, Step.prime 511223, Step.prime 511243,
  Step.prime 511261, Step.prime 511289, Step.prime 511297,
  Step.gap 511298 511327 255659 511318 [(170441, 511323, 1)],
  Step.prime 511327, Step.prime 511351, Step.prime 511361, Step.prime 511387,
  Step.prime 511409, Step.prime 511417, Step.prime 511439, Step.prime 511463
]
private lemma cert_chunk6 : checkChunk 509804 chunk6 511463 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 511487, Step.prime 511507, Step.prime 511523, Step.prime 511549,
  Step.prime 511573, Step.prime 511591, Step.prime 511603, Step.prime 511631,
  Step.prime 511633,
  Step.gap 511640 511669 170551 511653 [(127913, 511652, 1), (127913, 511652, 2)],
  Step.prime 511669, Step.prime 511691, Step.prime 511711, Step.prime 511723,
  Step.gap 511728 511757 255869 511738 [(170579, 511737, 1)],
  Step.prime 511757,
  Step.gap 511758 511787 255887 511774 [(39367, 511771, 6)],
  Step.prime 511787, Step.prime 511811, Step.prime 511831, Step.prime 511859,
  Step.prime 511873, Step.prime 511897, Step.prime 511909, Step.prime 511933,
  Step.prime 511961, Step.prime 511963, Step.prime 511991, Step.prime 512011,
  Step.prime 512021, Step.prime 512047, Step.prime 512059,
  Step.gap 512064 512093 256033 512066 [(170689, 512067, 1)],
  Step.prime 512093, Step.prime 512101,
  Step.gap 512108 512137 256057 512114 [(170707, 512121, 1)],
  Step.prime 512137, Step.prime 512147, Step.prime 512167,
  Step.gap 512178 512207 256093 512186 [(102437, 512185, 2)],
  Step.prime 512207,
  Step.gap 512220 512249 256117 512234 [(170741, 512223, 1)],
  Step.prime 512249, Step.prime 512269, Step.prime 512287, Step.prime 512311,
  Step.prime 512333, Step.prime 512353,
  Step.gap 512360 512389 256189 512378 [(56929, 512361, 4)],
  Step.prime 512389,
  Step.gap 512390 512419 256199 512398 [(170801, 512403, 1)],
  Step.prime 512419, Step.prime 512443, Step.prime 512467,
  Step.gap 512468 512497 170827 512481 [(128119, 512476, 1), (128119, 512476, 2)],
  Step.prime 512497, Step.prime 512521, Step.prime 512543, Step.prime 512569,
  Step.prime 512597, Step.prime 512621, Step.prime 512641, Step.prime 512663,
  Step.prime 512683, Step.prime 512711, Step.prime 512717, Step.prime 512741,
  Step.prime 512767, Step.prime 512779, Step.prime 512803, Step.prime 512821,
  Step.prime 512849,
  Step.gap 512862 512891 170957 512871 [(64109, 512872, 2), (64109, 512872, 5)],
  Step.prime 512891, Step.prime 512917, Step.prime 512929,
  Step.gap 512930 512959 256471 512942 [(102587, 512935, 2)],
  Step.prime 512959, Step.prime 512977, Step.prime 513001, Step.prime 513017,
  Step.prime 513041, Step.prime 513067
]
private lemma cert_chunk7 : checkChunk 511463 chunk7 513067 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 513083, Step.prime 513109, Step.prime 513137, Step.prime 513157,
  Step.prime 513173,
  Step.gap 513174 513203 256589 513178 [(34213, 513195, 7)],
  Step.prime 513203,
  Step.gap 513210 513239 256609 513218 [(171077, 513231, 1)],
  Step.prime 513239, Step.prime 513257, Step.prime 513283, Step.prime 513311,
  Step.prime 513319, Step.prime 513347, Step.prime 513371, Step.prime 513397,
  Step.prime 513419, Step.prime 513439,
  Step.gap 513444 513473 256723 513446 [(73351, 513457, 3)],
  Step.prime 513473, Step.prime 513481, Step.prime 513509, Step.prime 513533,
  Step.gap 513561 513593 36683 513562 [(5903, 513561, 6), (5903, 513561, 12), (5903, 513561, 18), (5903, 513561, 24), (5903, 513561, 31), (5903, 513561, 37), (5903, 513561, 43), (5903, 513561, 49), (5903, 513561, 55), (5903, 513561, 62), (5903, 513561, 68), (5903, 513561, 74), (5903, 513561, 80)],
  Step.gap 513564 513593 128393 513572 [(85597, 513582, 1), (73369, 513583, 3), (85597, 513582, 4)],
  Step.prime 513593,
  Step.gap 513602 513631 256801 513602 [(171203, 513609, 1)],
  Step.prime 513631, Step.prime 513649, Step.prime 513673, Step.prime 513697,
  Step.prime 513719, Step.prime 513739, Step.prime 513767, Step.prime 513781,
  Step.gap 513800 513829 256903 513806 [(102761, 513805, 2)],
  Step.prime 513829, Step.prime 513841,
  Step.gap 513842 513871 256931 513862 [(102769, 513845, 2)],
  Step.prime 513871, Step.prime 513899, Step.prime 513923, Step.prime 513943,
  Step.gap 513948 513977 256981 513962 [(171317, 513951, 1)],
  Step.prime 513977, Step.prime 514001, Step.prime 514021, Step.prime 514049,
  Step.prime 514061, Step.prime 514081, Step.prime 514103, Step.prime 514127,
  Step.prime 514147,
  Step.gap 514148 514177 257077 514154 [(171383, 514149, 1)],
  Step.prime 514177, Step.prime 514201, Step.prime 514229, Step.prime 514249,
  Step.prime 514277, Step.prime 514289, Step.prime 514313, Step.prime 514333,
  Step.prime 514361, Step.prime 514379, Step.prime 514399, Step.prime 514417,
  Step.prime 514433, Step.prime 514453,
  Step.gap 514470 514499 257239 514478 [(171491, 514473, 1)],
  Step.prime 514499, Step.prime 514523, Step.prime 514543, Step.prime 514571,
  Step.gap 514592 514621 257297 514594 [(6353, 514593, 40)],
  Step.prime 514621, Step.prime 514649, Step.prime 514669, Step.prime 514681,
  Step.gap 514682 514711 257353 514706 [(73529, 514703, 3)],
  Step.prime 514711, Step.prime 514739, Step.prime 514757, Step.prime 514783
]
private lemma cert_chunk8 : checkChunk 513067 chunk8 514783 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 514793, Step.prime 514819, Step.prime 514847, Step.prime 514873,
  Step.prime 514889, Step.prime 514903,
  Step.gap 514904 514933 257459 514918 [(171641, 514923, 1)],
  Step.prime 514933, Step.prime 514949, Step.prime 514967,
  Step.gap 514993 515041 257497 514994 [(22391, 514993, 11)],
  Step.gap 515012 515041 171673 515019 [(36787, 515018, 4), (36787, 515018, 9)],
  Step.prime 515041,
  Step.gap 515058 515087 128767 515068 [(85843, 515058, 1), (24527, 515067, 10), (85843, 515058, 4)],
  Step.prime 515087, Step.prime 515111,
  Step.gap 515114 515143 257561 515122 [(171713, 515139, 1)],
  Step.prime 515143, Step.prime 515153, Step.prime 515173, Step.prime 515191,
  Step.gap 515198 515227 171733 515199 [(103043, 515215, 1), (103043, 515215, 3)],
  Step.prime 515227, Step.prime 515237,
  Step.gap 515250 515279 257627 515254 [(73609, 515263, 3)],
  Step.prime 515279, Step.prime 515293, Step.prime 515311, Step.prime 515323,
  Step.prime 515351, Step.prime 515377, Step.prime 515401, Step.prime 515429,
  Step.gap 515448 515477 103091 515455 [(85909, 515454, 1), (85909, 515454, 2), (85909, 515454, 3), (85909, 515454, 4)],
  Step.prime 515477,
  Step.gap 515478 515507 171827 515481 [(128873, 515492, 1), (128873, 515492, 2)],
  Step.prime 515507, Step.prime 515519, Step.prime 515539, Step.prime 515563,
  Step.prime 515587, Step.prime 515611, Step.prime 515639, Step.prime 515663,
  Step.prime 515687, Step.prime 515701,
  Step.gap 515708 515737 257863 515726 [(73673, 515711, 3)],
  Step.prime 515737, Step.prime 515761, Step.prime 515783, Step.prime 515803,
  Step.prime 515813, Step.prime 515839, Step.prime 515861, Step.prime 515887,
  Step.gap 515888 515917 257953 515906 [(103183, 515915, 2)],
  Step.prime 515917, Step.prime 515941, Step.prime 515969, Step.prime 515993,
  Step.prime 516017, Step.prime 516023, Step.prime 516049, Step.prime 516077,
  Step.prime 516091,
  Step.gap 516098 516127 86017 516102 [(64513, 516104, 1), (64513, 516104, 2), (46919, 516109, 5), (64513, 516104, 5), (64513, 516104, 6)],
  Step.prime 516127, Step.prime 516151, Step.prime 516179, Step.prime 516199,
  Step.prime 516227, Step.prime 516253, Step.prime 516277, Step.prime 516293,
  Step.prime 516319, Step.prime 516323, Step.prime 516349, Step.prime 516377,
  Step.prime 516391, Step.prime 516407, Step.prime 516433, Step.prime 516457,
  Step.prime 516469
]
private lemma cert_chunk9 : checkChunk 514783 chunk9 516469 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 516493, Step.prime 516521, Step.prime 516541, Step.prime 516563,
  Step.prime 516589, Step.prime 516617, Step.prime 516643, Step.prime 516653,
  Step.prime 516679, Step.prime 516701, Step.prime 516727,
  Step.gap 516728 516757 258373 516746 [(172243, 516729, 1)],
  Step.prime 516757,
  Step.gap 516764 516793 258389 516778 [(172259, 516777, 1)],
  Step.prime 516793, Step.prime 516821, Step.prime 516847, Step.prime 516871,
  Step.prime 516883, Step.prime 516911, Step.prime 516931, Step.prime 516959,
  Step.prime 516979, Step.prime 517003,
  Step.gap 517014 517043 172343 517029 [(64627, 517016, 2), (64627, 517016, 5)],
  Step.prime 517043, Step.prime 517067, Step.prime 517091,
  Step.gap 517100 517129 258551 517102 [(172373, 517119, 1)],
  Step.prime 517129, Step.prime 517151, Step.prime 517177, Step.prime 517189,
  Step.prime 517217, Step.prime 517243, Step.prime 517267, Step.prime 517289,
  Step.prime 517303,
  Step.gap 517308 517337 258659 517318 [(172441, 517323, 1)],
  Step.prime 517337, Step.prime 517343, Step.prime 517367, Step.prime 517393,
  Step.prime 517417,
  Step.gap 517428 517457 258721 517442 [(57493, 517437, 4)],
  Step.prime 517457, Step.prime 517481, Step.prime 517507, Step.prime 517513,
  Step.gap 517518 517547 258763 517526 [(172507, 517521, 1)],
  Step.prime 517547, Step.prime 517571, Step.prime 517597, Step.prime 517619,
  Step.prime 517639,
  Step.gap 517664 517711 34511 517665 [(2311, 517664, 14), (2311, 517664, 29), (2311, 517664, 44), (2311, 517664, 59), (2311, 517664, 74), (2311, 517664, 89), (2311, 517664, 104), (2311, 517664, 119), (2311, 517664, 134), (2311, 517664, 149), (2311, 517664, 164), (2311, 517664, 179), (2311, 517664, 194), (2311, 517664, 209)],
  Step.gap 517682 517711 172561 517683 [(51769, 517690, 3), (51769, 517690, 6)],
  Step.prime 517711, Step.prime 517739, Step.prime 517747,
  Step.gap 517774 517817 258887 517774 [(149, 517775, 1737)],
  Step.gap 517788 517817 172597 517791 [(129449, 517796, 1), (129449, 517796, 2)],
  Step.prime 517817, Step.prime 517831,
  Step.gap 517832 517861 258919 517838 [(172619, 517857, 1)],
  Step.prime 517861, Step.prime 517877, Step.prime 517901, Step.prime 517927,
  Step.prime 517949, Step.prime 517967, Step.prime 517991, Step.prime 518017,
  Step.gap 518018 518047 259019 518038 [(172681, 518043, 1)],
  Step.prime 518047, Step.prime 518059, Step.prime 518083, Step.prime 518101,
  Step.prime 518129, Step.prime 518153, Step.prime 518179, Step.prime 518207,
  Step.prime 518233
]
private lemma cert_chunk10 : checkChunk 516469 chunk10 518233 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 518261,
  Step.gap 518262 518291 172759 518277 [(103657, 518285, 1), (103657, 518285, 3)],
  Step.prime 518291, Step.prime 518311, Step.prime 518327, Step.prime 518341,
  Step.gap 518358 518387 259183 518366 [(172787, 518361, 1)],
  Step.prime 518387, Step.prime 518411, Step.prime 518431, Step.prime 518447,
  Step.prime 518473,
  Step.gap 518480 518509 172829 518487 [(103699, 518495, 1), (103699, 518495, 3)],
  Step.prime 518509, Step.prime 518533, Step.prime 518543,
  Step.gap 518550 518579 259277 518554 [(172853, 518559, 1)],
  Step.prime 518579, Step.prime 518597, Step.prime 518621,
  Step.gap 518628 518657 259321 518642 [(172883, 518649, 1)],
  Step.prime 518657,
  Step.gap 518660 518689 259339 518678 [(27299, 518681, 9)],
  Step.prime 518689, Step.prime 518717, Step.prime 518743, Step.prime 518767,
  Step.prime 518779, Step.prime 518807, Step.prime 518831,
  Step.gap 518834 518863 259429 518858 [(103769, 518845, 2)],
  Step.prime 518863, Step.prime 518867, Step.prime 518893, Step.prime 518911,
  Step.prime 518933, Step.prime 518953, Step.prime 518981, Step.prime 518989,
  Step.prime 519011, Step.prime 519037,
  Step.gap 519038 519067 259531 519062 [(173021, 519063, 1)],
  Step.prime 519067, Step.prime 519091, Step.prime 519119, Step.prime 519131,
  Step.prime 519151, Step.prime 519161,
  Step.gap 519164 519193 259583 519166 [(173059, 519177, 1)],
  Step.prime 519193, Step.prime 519217, Step.prime 519229, Step.prime 519257,
  Step.prime 519283, Step.prime 519307,
  Step.gap 519320 519349 259667 519334 [(103867, 519335, 2)],
  Step.prime 519349, Step.prime 519373, Step.prime 519391, Step.prime 519413,
  Step.prime 519433, Step.prime 519457,
  Step.gap 519458 519487 259733 519466 [(74209, 519463, 3)],
  Step.prime 519487, Step.prime 519509, Step.prime 519527, Step.prime 519553,
  Step.prime 519581, Step.prime 519587, Step.prime 519611, Step.prime 519619,
  Step.prime 519647, Step.prime 519667, Step.prime 519691, Step.prime 519713,
  Step.prime 519737,
  Step.gap 519740 519769 173249 519747 [(129937, 519748, 1), (129937, 519748, 2)],
  Step.prime 519769, Step.prime 519797, Step.prime 519817,
  Step.gap 519834 519863 129959 519836 [(103969, 519845, 1), (103969, 519845, 2), (103969, 519845, 3)],
  Step.prime 519863, Step.prime 519889
]
private lemma cert_chunk11 : checkChunk 518233 chunk11 519889 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 519917, Step.prime 519943, Step.prime 519971, Step.prime 519997,
  Step.prime 520021, Step.prime 520043, Step.prime 520067, Step.prime 520073,
  Step.gap 520074 520103 260047 520094 [(173359, 520077, 1)],
  Step.prime 520103, Step.prime 520129, Step.prime 520151,
  Step.gap 520164 520193 260089 520178 [(104033, 520165, 2)],
  Step.prime 520193, Step.prime 520213, Step.prime 520241,
  Step.gap 520250 520279 104053 520265 [(86711, 520266, 1), (86711, 520266, 2), (86711, 520266, 3), (86711, 520266, 4)],
  Step.prime 520279, Step.prime 520307, Step.prime 520313, Step.prime 520339,
  Step.prime 520363, Step.prime 520381, Step.prime 520409, Step.prime 520433,
  Step.prime 520451,
  Step.gap 520473 520529 173491 520473 [(3253, 520480, 53), (3253, 520480, 106)],
  Step.gap 520499 520529 74357 520499 [(7331, 520501, 10), (7331, 520501, 20), (7331, 520501, 30), (7331, 520501, 40), (7331, 520501, 50), (7331, 520501, 60)],
  Step.gap 520500 520529 260263 520526 [(173501, 520503, 1)],
  Step.prime 520529, Step.prime 520549, Step.prime 520571, Step.prime 520589,
  Step.prime 520609, Step.prime 520633, Step.prime 520649,
  Step.gap 520650 520679 260339 520678 [(74381, 520667, 3)],
  Step.prime 520679, Step.prime 520703, Step.prime 520721, Step.prime 520747,
  Step.prime 520763, Step.prime 520787, Step.prime 520813, Step.prime 520841,
  Step.prime 520867, Step.prime 520889, Step.prime 520913, Step.prime 520921,
  Step.prime 520943, Step.prime 520969, Step.prime 520981, Step.prime 521009,
  Step.prime 521023, Step.prime 521051, Step.prime 521063,
  Step.gap 521078 521107 260543 521086 [(74441, 521087, 3)],
  Step.prime 521107, Step.prime 521119, Step.prime 521137, Step.prime 521161,
  Step.prime 521179, Step.prime 521201,
  Step.gap 521202 521231 260609 521218 [(173743, 521229, 1)],
  Step.prime 521231, Step.prime 521251, Step.prime 521267, Step.prime 521281,
  Step.prime 521309, Step.prime 521329, Step.prime 521357, Step.prime 521377,
  Step.prime 521401, Step.prime 521429, Step.prime 521447, Step.prime 521471,
  Step.prime 521497, Step.prime 521519, Step.prime 521539, Step.prime 521567,
  Step.prime 521581, Step.prime 521603,
  Step.gap 521612 521641 260809 521618 [(104323, 521615, 2)]
]
private lemma cert_chunk12 : checkChunk 519889 chunk12 521612 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 521641, Step.prime 521669, Step.prime 521693, Step.prime 521707,
  Step.prime 521723, Step.prime 521749, Step.prime 521777, Step.prime 521791,
  Step.prime 521819, Step.prime 521831,
  Step.gap 521832 521861 260921 521842 [(104369, 521845, 2)],
  Step.prime 521861, Step.prime 521887, Step.prime 521903, Step.prime 521929,
  Step.gap 521952 521981 130489 521956 [(86993, 521958, 1), (6607, 521953, 39), (86993, 521958, 4)],
  Step.prime 521981, Step.prime 521999, Step.prime 522017, Step.prime 522037,
  Step.prime 522061, Step.prime 522083,
  Step.gap 522084 522113 261043 522086 [(104417, 522085, 2)],
  Step.prime 522113, Step.prime 522127,
  Step.gap 522128 522157 261077 522154 [(174049, 522147, 1)],
  Step.prime 522157, Step.prime 522167, Step.prime 522191, Step.prime 522211,
  Step.prime 522239, Step.prime 522259, Step.prime 522283, Step.prime 522289,
  Step.prime 522317, Step.prime 522337,
  Step.gap 522342 522371 174121 522363 [(130589, 522356, 1), (130589, 522356, 2)],
  Step.prime 522371, Step.prime 522391, Step.prime 522413, Step.prime 522439,
  Step.prime 522449, Step.prime 522469, Step.prime 522497, Step.prime 522523,
  Step.prime 522541, Step.prime 522569,
  Step.gap 522572 522601 174197 522591 [(130649, 522596, 1), (130649, 522596, 2)],
  Step.prime 522601, Step.prime 522623, Step.prime 522637, Step.prime 522661,
  Step.prime 522689, Step.prime 522707, Step.prime 522719, Step.prime 522737,
  Step.prime 522763, Step.prime 522787, Step.prime 522811, Step.prime 522839,
  Step.prime 522857, Step.prime 522883, Step.prime 522887,
  Step.gap 522890 522919 261451 522902 [(174299, 522897, 1)],
  Step.prime 522919, Step.prime 522947, Step.prime 522961, Step.prime 522989,
  Step.prime 523007, Step.prime 523031, Step.prime 523049,
  Step.gap 523064 523093 130769 523076 [(87179, 523074, 1), (34871, 523065, 7), (87179, 523074, 4)],
  Step.prime 523093, Step.prime 523109, Step.prime 523129,
  Step.gap 523140 523169 261577 523154 [(34877, 523155, 7)],
  Step.prime 523169, Step.prime 523177,
  Step.gap 523178 523207 261601 523202 [(104639, 523195, 2)],
  Step.prime 523207, Step.prime 523219,
  Step.gap 523232 523261 261619 523238 [(174413, 523239, 1)],
  Step.prime 523261
]
private lemma cert_chunk13 : checkChunk 521612 chunk13 523261 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.gap 523268 523297 261643 523286 [(40253, 523289, 6)],
  Step.prime 523297, Step.prime 523307, Step.prime 523333, Step.prime 523357,
  Step.gap 523358 523387 174457 523371 [(130843, 523372, 1), (130843, 523372, 2)],
  Step.prime 523387, Step.prime 523403, Step.prime 523427, Step.prime 523433,
  Step.prime 523459, Step.prime 523487, Step.prime 523511, Step.prime 523519,
  Step.prime 523543, Step.prime 523571, Step.prime 523597, Step.prime 523603,
  Step.prime 523631, Step.prime 523657, Step.prime 523681,
  Step.gap 523688 523717 261847 523694 [(174569, 523707, 1)],
  Step.prime 523717, Step.prime 523741, Step.prime 523763, Step.prime 523777,
  Step.prime 523801, Step.prime 523829, Step.prime 523847, Step.prime 523867,
  Step.prime 523877, Step.prime 523903, Step.prime 523927, Step.prime 523949,
  Step.prime 523969, Step.prime 523997,
  Step.gap 524018 524047 174673 524019 [(23819, 524018, 7), (23819, 524018, 14)],
  Step.prime 524047, Step.prime 524071, Step.prime 524099, Step.prime 524123,
  Step.prime 524149, Step.prime 524171, Step.prime 524197, Step.prime 524221,
  Step.prime 524243, Step.prime 524269, Step.prime 524287, Step.prime 524309,
  Step.gap 524312 524341 174773 524319 [(74903, 524321, 2), (74903, 524321, 4)],
  Step.prime 524341, Step.prime 524369, Step.prime 524389, Step.prime 524413,
  Step.prime 524429, Step.prime 524453,
  Step.gap 524468 524497 262237 524474 [(12197, 524471, 21)],
  Step.prime 524497, Step.prime 524521,
  Step.gap 524542 524591 262271 524542 [(14177, 524549, 18)],
  Step.gap 524562 524591 87427 524562 [(52457, 524570, 1), (52457, 524570, 3), (40351, 524563, 6), (52457, 524570, 6), (52457, 524570, 8)],
  Step.prime 524591, Step.prime 524599,
  Step.gap 524604 524633 262313 524626 [(27611, 524609, 9)],
  Step.prime 524633,
  Step.gap 524640 524669 262331 524662 [(40357, 524641, 6)],
  Step.prime 524669, Step.prime 524683, Step.prime 524707, Step.prime 524731,
  Step.prime 524743,
  Step.gap 524760 524789 104953 524765 [(37483, 524762, 2), (37483, 524762, 5), (37483, 524762, 8), (37483, 524762, 11)],
  Step.prime 524789, Step.prime 524803, Step.prime 524831, Step.prime 524857,
  Step.prime 524873, Step.prime 524899, Step.prime 524921, Step.prime 524947,
  Step.prime 524971, Step.prime 524999, Step.prime 525017
]
private lemma cert_chunk14 : checkChunk 523261 chunk14 525000 = true := by
  decide +kernel

private theorem erdos_677_m_500000_to_524999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 500000 ≤ m) (hm_hi : m < 525000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 501662
  · exact checkChunk_sound chunk0 500000 501662 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 503267
    · exact checkChunk_sound chunk1 501662 503267 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 504967
      · exact checkChunk_sound chunk2 503267 504967 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 506599
        · exact checkChunk_sound chunk3 504967 506599 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 508159
          · exact checkChunk_sound chunk4 506599 508159 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 509804
            · exact checkChunk_sound chunk5 508159 509804 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 511463
              · exact checkChunk_sound chunk6 509804 511463 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 513067
                · exact checkChunk_sound chunk7 511463 513067 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 514783
                  · exact checkChunk_sound chunk8 513067 514783 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 516469
                    · exact checkChunk_sound chunk9 514783 516469 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 518233
                      · exact checkChunk_sound chunk10 516469 518233 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 519889
                        · exact checkChunk_sound chunk11 518233 519889 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 521612
                          · exact checkChunk_sound chunk12 519889 521612 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 523261
                            · exact checkChunk_sound chunk13 521612 523261 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 523261 525000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_500000_to_524999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
