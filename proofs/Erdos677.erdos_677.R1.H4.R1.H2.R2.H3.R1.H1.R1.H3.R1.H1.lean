import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1`.
Covers `m in [50000, 75000)` for all `29 <= k` using a 1223-step
prime-ladder and multi-witness gap certificate (1114 prime steps, 109 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 140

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 76000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 140) * (3 + 2 * 140) := by omega
    have hnodiv := noDivFrom_sound n 140 3 h (by omega) hbound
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
    decide (p2 < 76000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 76000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 76000) &&
    isPrimeFast pNext &&
    decide (p1 < 76000) && isPrimeFast p1 &&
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
  Step.prime 50023, Step.prime 50051, Step.prime 50077, Step.prime 50101,
  Step.prime 50129, Step.prime 50153, Step.prime 50177,
  Step.gap 50178 50207 25097 50194 [(16729, 50187, 1)],
  Step.prime 50207, Step.prime 50231,
  Step.gap 50232 50261 25127 50254 [(16747, 50241, 1)],
  Step.prime 50261, Step.prime 50287, Step.prime 50311, Step.prime 50333,
  Step.prime 50359, Step.prime 50387, Step.prime 50411, Step.prime 50423,
  Step.prime 50441, Step.prime 50461,
  Step.gap 50468 50497 25243 50486 [(16829, 50487, 1)],
  Step.prime 50497, Step.prime 50513, Step.prime 50539, Step.prime 50551,
  Step.gap 50552 50581 12641 50564 [(10111, 50555, 1), (10111, 50555, 2), (10111, 50555, 3)],
  Step.prime 50581, Step.prime 50599, Step.prime 50627, Step.prime 50651,
  Step.prime 50671, Step.prime 50683, Step.prime 50707, Step.prime 50723,
  Step.prime 50741, Step.prime 50767, Step.prime 50789,
  Step.gap 50792 50821 25409 50818 [(16937, 50811, 1)],
  Step.prime 50821, Step.prime 50849, Step.prime 50873, Step.prime 50893,
  Step.prime 50909, Step.prime 50929, Step.prime 50957, Step.prime 50971,
  Step.prime 50993, Step.prime 51001,
  Step.gap 51002 51031 12757 51028 [(8501, 51006, 1), (5669, 51021, 4), (8501, 51006, 4)],
  Step.prime 51031, Step.prime 51059, Step.prime 51071,
  Step.gap 51080 51109 25541 51082 [(17033, 51099, 1)],
  Step.prime 51109, Step.prime 51137, Step.prime 51157, Step.prime 51169,
  Step.prime 51197, Step.prime 51217, Step.prime 51241, Step.prime 51263,
  Step.prime 51287, Step.prime 51307, Step.prime 51329, Step.prime 51349,
  Step.prime 51361, Step.prime 51383, Step.prime 51407, Step.prime 51431,
  Step.prime 51449, Step.prime 51473, Step.prime 51487, Step.prime 51511,
  Step.prime 51539, Step.prime 51563, Step.prime 51581, Step.prime 51607,
  Step.prime 51631, Step.prime 51659, Step.prime 51683
]
private lemma cert_chunk0 : checkChunk 50000 chunk0 51683 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 51691, Step.prime 51719, Step.prime 51721, Step.prime 51749,
  Step.prime 51769, Step.prime 51797, Step.prime 51817, Step.prime 51839,
  Step.prime 51859, Step.prime 51871, Step.prime 51899, Step.prime 51913,
  Step.prime 51941, Step.prime 51949, Step.prime 51977, Step.prime 51991,
  Step.prime 52009, Step.prime 52027, Step.prime 52051, Step.prime 52069,
  Step.prime 52081, Step.prime 52103, Step.prime 52127, Step.prime 52153,
  Step.prime 52181, Step.prime 52201, Step.prime 52223, Step.prime 52249,
  Step.prime 52267, Step.prime 52291, Step.prime 52313, Step.prime 52321,
  Step.gap 52332 52361 26171 52342 [(17449, 52347, 1)],
  Step.prime 52361, Step.prime 52387, Step.prime 52391,
  Step.gap 52404 52433 26209 52418 [(17471, 52413, 1)],
  Step.prime 52433, Step.prime 52457,
  Step.gap 52460 52489 26237 52474 [(17491, 52473, 1)],
  Step.prime 52489, Step.prime 52517, Step.prime 52543, Step.prime 52571,
  Step.prime 52583, Step.prime 52609, Step.prime 52631, Step.prime 52639,
  Step.prime 52667, Step.prime 52691, Step.prime 52711, Step.prime 52733,
  Step.prime 52757, Step.prime 52783, Step.prime 52807, Step.prime 52817,
  Step.prime 52837, Step.prime 52861, Step.prime 52889, Step.prime 52903,
  Step.prime 52919, Step.prime 52937, Step.prime 52963, Step.prime 52981,
  Step.prime 53003, Step.prime 53017,
  Step.gap 53018 53047 26513 53026 [(17681, 53043, 1)],
  Step.prime 53047, Step.prime 53069, Step.prime 53093, Step.prime 53117,
  Step.prime 53129, Step.prime 53149, Step.prime 53173, Step.prime 53201,
  Step.gap 53202 53231 17737 53211 [(7603, 53221, 2), (7603, 53221, 4)],
  Step.prime 53231, Step.prime 53239, Step.prime 53267, Step.prime 53281,
  Step.prime 53309, Step.prime 53327
]
private lemma cert_chunk1 : checkChunk 51683 chunk1 53327 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 53353, Step.prime 53381, Step.prime 53407, Step.prime 53419,
  Step.prime 53441, Step.prime 53453, Step.prime 53479, Step.prime 53507,
  Step.prime 53527, Step.prime 53551, Step.prime 53569, Step.prime 53597,
  Step.prime 53623, Step.prime 53639, Step.prime 53657, Step.prime 53681,
  Step.prime 53699, Step.prime 53719, Step.prime 53731, Step.prime 53759,
  Step.prime 53783, Step.prime 53791, Step.prime 53819, Step.prime 53831,
  Step.prime 53857, Step.prime 53881, Step.prime 53899, Step.prime 53927,
  Step.prime 53951, Step.prime 53959, Step.prime 53987, Step.prime 54013,
  Step.prime 54037, Step.prime 54059, Step.prime 54083, Step.prime 54101,
  Step.prime 54121, Step.prime 54139, Step.prime 54167, Step.prime 54193,
  Step.prime 54217,
  Step.gap 54222 54251 18077 54231 [(10847, 54235, 1), (10847, 54235, 3)],
  Step.prime 54251, Step.prime 54277, Step.prime 54293, Step.prime 54319,
  Step.prime 54347, Step.prime 54371, Step.prime 54377, Step.prime 54403,
  Step.prime 54421, Step.prime 54449, Step.prime 54469, Step.prime 54497,
  Step.prime 54521, Step.prime 54547, Step.prime 54563, Step.prime 54583,
  Step.prime 54601, Step.prime 54629, Step.prime 54647, Step.prime 54673,
  Step.prime 54679,
  Step.gap 54680 54709 18233 54699 [(10939, 54695, 1), (10939, 54695, 3)],
  Step.prime 54709, Step.prime 54727, Step.prime 54751, Step.prime 54779,
  Step.prime 54799,
  Step.gap 54800 54829 27409 54818 [(18269, 54807, 1)],
  Step.prime 54829, Step.prime 54851, Step.prime 54877, Step.prime 54881,
  Step.prime 54907, Step.prime 54919, Step.prime 54941, Step.prime 54959,
  Step.prime 54983, Step.prime 55009, Step.prime 55021
]
private lemma cert_chunk2 : checkChunk 53327 chunk2 55021 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 55049, Step.prime 55073, Step.prime 55079, Step.prime 55103,
  Step.prime 55127, Step.prime 55147, Step.prime 55171,
  Step.gap 55172 55201 18397 55191 [(13799, 55196, 1), (13799, 55196, 2)],
  Step.prime 55201, Step.prime 55229, Step.prime 55249, Step.prime 55259,
  Step.gap 55262 55291 27631 55262 [(18427, 55281, 1)],
  Step.prime 55291, Step.prime 55313, Step.prime 55339, Step.prime 55351,
  Step.prime 55373, Step.prime 55399, Step.prime 55411, Step.prime 55439,
  Step.prime 55457, Step.prime 55469, Step.prime 55487, Step.prime 55511,
  Step.prime 55529, Step.prime 55547,
  Step.gap 55550 55579 27779 55558 [(18523, 55569, 1)],
  Step.prime 55579, Step.prime 55603, Step.prime 55631, Step.prime 55639,
  Step.prime 55667, Step.prime 55691, Step.prime 55717, Step.prime 55733,
  Step.gap 55734 55763 18587 55761 [(11149, 55745, 1), (11149, 55745, 3)],
  Step.prime 55763, Step.prime 55787, Step.prime 55813, Step.prime 55837,
  Step.prime 55849, Step.prime 55871, Step.prime 55897, Step.prime 55921,
  Step.prime 55949, Step.prime 55967, Step.prime 55987, Step.prime 56009,
  Step.gap 56010 56039 28019 56038 [(18679, 56037, 1)],
  Step.prime 56039, Step.prime 56053, Step.prime 56081, Step.prime 56101,
  Step.prime 56123, Step.prime 56149, Step.prime 56171, Step.prime 56197,
  Step.prime 56209, Step.prime 56237, Step.prime 56263, Step.prime 56269,
  Step.gap 56270 56299 18757 56271 [(14071, 56284, 1), (14071, 56284, 2)],
  Step.prime 56299, Step.prime 56311, Step.prime 56333, Step.prime 56359,
  Step.prime 56383, Step.prime 56401, Step.prime 56417, Step.prime 56443,
  Step.prime 56467, Step.prime 56489, Step.prime 56509, Step.prime 56533,
  Step.prime 56543, Step.prime 56569, Step.prime 56597, Step.prime 56611,
  Step.prime 56633, Step.prime 56659, Step.prime 56687
]
private lemma cert_chunk3 : checkChunk 55021 chunk3 56687 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 56713, Step.prime 56737, Step.prime 56747, Step.prime 56773,
  Step.prime 56783, Step.prime 56809, Step.prime 56827, Step.prime 56843,
  Step.prime 56857, Step.prime 56873, Step.prime 56897, Step.prime 56923,
  Step.prime 56951, Step.prime 56963, Step.prime 56989, Step.prime 56999,
  Step.gap 57008 57037 28513 57026 [(19009, 57027, 1)],
  Step.prime 57037, Step.prime 57059, Step.prime 57077, Step.prime 57097,
  Step.prime 57119, Step.prime 57143, Step.prime 57163, Step.prime 57191,
  Step.prime 57203, Step.prime 57223, Step.prime 57251, Step.prime 57271,
  Step.prime 57287, Step.prime 57301, Step.prime 57329, Step.prime 57349,
  Step.prime 57373, Step.prime 57397, Step.prime 57413, Step.prime 57427,
  Step.gap 57428 57457 28723 57446 [(11491, 57455, 2)],
  Step.prime 57457, Step.prime 57467, Step.prime 57493, Step.prime 57503,
  Step.prime 57529, Step.prime 57557, Step.prime 57571, Step.prime 57593,
  Step.prime 57601,
  Step.gap 57608 57637 28813 57626 [(19207, 57621, 1)],
  Step.prime 57637, Step.prime 57653, Step.prime 57679, Step.prime 57697,
  Step.prime 57719, Step.prime 57737, Step.prime 57751, Step.prime 57773,
  Step.prime 57793, Step.prime 57809, Step.prime 57829, Step.prime 57853,
  Step.prime 57881, Step.prime 57901, Step.prime 57923, Step.prime 57947,
  Step.prime 57973, Step.prime 57991, Step.prime 58013, Step.prime 58031,
  Step.prime 58057, Step.prime 58073, Step.prime 58099, Step.prime 58111,
  Step.prime 58129, Step.prime 58153, Step.prime 58171, Step.prime 58199,
  Step.prime 58217, Step.prime 58243, Step.prime 58271,
  Step.gap 58280 58309 29147 58294 [(19433, 58299, 1)],
  Step.prime 58309
]
private lemma cert_chunk4 : checkChunk 56687 chunk4 58309 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 58337, Step.prime 58363, Step.prime 58391, Step.prime 58417,
  Step.prime 58441, Step.prime 58453, Step.prime 58481,
  Step.gap 58482 58511 29251 58502 [(19501, 58503, 1)],
  Step.prime 58511, Step.prime 58537, Step.prime 58549, Step.prime 58573,
  Step.prime 58601, Step.prime 58613, Step.prime 58631, Step.prime 58657,
  Step.prime 58679, Step.prime 58699, Step.prime 58727, Step.prime 58741,
  Step.prime 58763, Step.prime 58789,
  Step.gap 58802 58831 29401 58802 [(19603, 58809, 1)],
  Step.prime 58831,
  Step.gap 58858 58889 29429 58858 [(829, 58859, 35)],
  Step.gap 58860 58889 29443 58886 [(11777, 58885, 2)],
  Step.prime 58889, Step.prime 58913, Step.prime 58937, Step.prime 58963,
  Step.prime 58991, Step.prime 59011, Step.prime 59029, Step.prime 59053,
  Step.prime 59077, Step.prime 59093, Step.prime 59119, Step.prime 59141,
  Step.prime 59167, Step.prime 59183, Step.prime 59209, Step.prime 59233,
  Step.prime 59243, Step.prime 59263, Step.prime 59281,
  Step.gap 59304 59333 14827 59308 [(2281, 59306, 6), (467, 59309, 63), (2281, 59306, 19)],
  Step.prime 59333, Step.prime 59359, Step.prime 59387, Step.prime 59407,
  Step.prime 59419, Step.prime 59447, Step.prime 59473, Step.prime 59497,
  Step.prime 59513, Step.prime 59539, Step.prime 59567, Step.prime 59581,
  Step.gap 59582 59611 29803 59606 [(19867, 59601, 1)],
  Step.prime 59611, Step.prime 59629, Step.prime 59651, Step.prime 59671,
  Step.prime 59699, Step.prime 59723, Step.prime 59747, Step.prime 59771,
  Step.prime 59797, Step.prime 59809, Step.prime 59833,
  Step.gap 59834 59863 29927 59854 [(19949, 59847, 1)],
  Step.prime 59863, Step.prime 59887,
  Step.gap 59892 59921 29947 59894 [(11981, 59905, 2)],
  Step.prime 59921, Step.prime 59929, Step.prime 59957, Step.prime 59981,
  Step.prime 59999, Step.prime 60017, Step.prime 60041,
  Step.gap 60048 60077 30029 60058 [(20023, 60069, 1)]
]
private lemma cert_chunk5 : checkChunk 58309 chunk5 60048 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 60077, Step.prime 60103, Step.prime 60127, Step.prime 60149,
  Step.prime 60169,
  Step.gap 60180 60209 30097 60194 [(20063, 60189, 1)],
  Step.prime 60209, Step.prime 60223, Step.prime 60251, Step.prime 60271,
  Step.prime 60293, Step.prime 60317, Step.prime 60343, Step.prime 60353,
  Step.prime 60373, Step.prime 60397, Step.prime 60413, Step.prime 60427,
  Step.prime 60449, Step.prime 60457,
  Step.gap 60464 60493 30241 60482 [(20161, 60483, 1)],
  Step.prime 60493, Step.prime 60521, Step.prime 60539,
  Step.gap 60560 60589 12113 60565 [(2753, 60566, 4), (2753, 60566, 8), (2753, 60566, 13), (2753, 60566, 17)],
  Step.prime 60589, Step.prime 60617, Step.prime 60637, Step.prime 60661,
  Step.prime 60689, Step.prime 60703, Step.prime 60727, Step.prime 60737,
  Step.prime 60763, Step.prime 60779, Step.prime 60793, Step.prime 60821,
  Step.gap 60830 60859 10141 60846 [(6761, 60849, 1), (5531, 60841, 3), (6761, 60849, 4), (5531, 60841, 7), (6761, 60849, 7)],
  Step.prime 60859, Step.prime 60887, Step.prime 60913, Step.prime 60937,
  Step.prime 60961,
  Step.gap 60972 61001 30493 60986 [(20327, 60981, 1)],
  Step.prime 61001, Step.prime 61027, Step.prime 61051, Step.prime 61057,
  Step.gap 61062 61091 30539 61078 [(20359, 61077, 1)],
  Step.prime 61091, Step.prime 61099, Step.prime 61121, Step.prime 61141,
  Step.prime 61169,
  Step.gap 61182 61211 30593 61186 [(20399, 61197, 1)],
  Step.prime 61211, Step.prime 61231, Step.prime 61253, Step.prime 61261,
  Step.prime 61283, Step.prime 61297,
  Step.gap 61302 61331 30661 61322 [(20441, 61323, 1)],
  Step.prime 61331, Step.prime 61357, Step.prime 61381, Step.prime 61409,
  Step.prime 61417, Step.prime 61441, Step.prime 61469, Step.prime 61493,
  Step.prime 61519, Step.prime 61547, Step.prime 61561, Step.prime 61583,
  Step.prime 61609, Step.prime 61637, Step.prime 61657, Step.prime 61681,
  Step.prime 61703, Step.prime 61729, Step.prime 61757
]
private lemma cert_chunk6 : checkChunk 60048 chunk6 61757 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 61781,
  Step.gap 61784 61813 30893 61786 [(20599, 61797, 1)],
  Step.prime 61813, Step.prime 61837, Step.prime 61861, Step.prime 61879,
  Step.gap 61880 61909 30949 61898 [(20627, 61881, 1)],
  Step.prime 61909, Step.prime 61933, Step.prime 61961, Step.prime 61987,
  Step.prime 62011, Step.prime 62039, Step.prime 62057, Step.prime 62081,
  Step.prime 62099, Step.prime 62119, Step.prime 62143, Step.prime 62171,
  Step.prime 62191, Step.prime 62219, Step.prime 62233,
  Step.gap 62244 62273 31123 62246 [(20753, 62259, 1)],
  Step.prime 62273, Step.prime 62299, Step.prime 62327, Step.prime 62351,
  Step.gap 62354 62383 31189 62378 [(20789, 62367, 1)],
  Step.prime 62383, Step.prime 62401, Step.prime 62423,
  Step.gap 62430 62459 31223 62446 [(12487, 62435, 2)],
  Step.prime 62459, Step.prime 62483, Step.prime 62507, Step.prime 62533,
  Step.prime 62549, Step.prime 62563, Step.prime 62591, Step.prime 62617,
  Step.prime 62639, Step.prime 62659, Step.prime 62687, Step.prime 62701,
  Step.prime 62723, Step.prime 62743, Step.prime 62761, Step.prime 62773,
  Step.prime 62801, Step.prime 62827, Step.prime 62851, Step.prime 62873,
  Step.prime 62897, Step.prime 62921, Step.prime 62939,
  Step.gap 62940 62969 31481 62962 [(20983, 62949, 1)],
  Step.prime 62969, Step.prime 62989,
  Step.gap 63000 63029 21001 63003 [(12601, 63005, 1), (12601, 63005, 3)],
  Step.prime 63029, Step.prime 63031, Step.prime 63059, Step.prime 63079,
  Step.prime 63103, Step.prime 63131, Step.prime 63149,
  Step.gap 63150 63179 31583 63166 [(21059, 63177, 1)],
  Step.prime 63179, Step.prime 63199, Step.prime 63211,
  Step.gap 63212 63241 31607 63214 [(12647, 63235, 2)],
  Step.prime 63241, Step.prime 63247,
  Step.gap 63248 63277 31627 63254 [(21089, 63267, 1)],
  Step.prime 63277, Step.prime 63299, Step.prime 63317, Step.prime 63337,
  Step.prime 63361, Step.prime 63389, Step.prime 63409, Step.prime 63421
]
private lemma cert_chunk7 : checkChunk 61757 chunk7 63421 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 63443, Step.prime 63467, Step.prime 63493, Step.prime 63521,
  Step.prime 63541, Step.prime 63559, Step.prime 63587, Step.prime 63611,
  Step.prime 63629, Step.prime 63649, Step.prime 63671, Step.prime 63697,
  Step.prime 63719, Step.prime 63743, Step.prime 63761, Step.prime 63781,
  Step.prime 63809, Step.prime 63823, Step.prime 63841, Step.prime 63863,
  Step.gap 63872 63901 15973 63892 [(9127, 63889, 1), (9127, 63889, 3), (9127, 63889, 5)],
  Step.prime 63901, Step.prime 63929, Step.prime 63949, Step.prime 63977,
  Step.prime 63997, Step.prime 64019, Step.prime 64037, Step.prime 64063,
  Step.prime 64091, Step.prime 64109, Step.prime 64123, Step.prime 64151,
  Step.prime 64171, Step.prime 64189, Step.prime 64217, Step.prime 64237,
  Step.gap 64242 64271 21419 64257 [(16063, 64252, 1), (16063, 64252, 2)],
  Step.prime 64271, Step.prime 64283, Step.prime 64303, Step.prime 64327,
  Step.prime 64333,
  Step.gap 64344 64373 32173 64346 [(7151, 64359, 4)],
  Step.prime 64373, Step.prime 64399, Step.prime 64403,
  Step.gap 64404 64433 32213 64426 [(9203, 64421, 3)],
  Step.prime 64433, Step.prime 64453,
  Step.gap 64454 64483 32237 64474 [(21493, 64479, 1)],
  Step.prime 64483, Step.prime 64499, Step.prime 64513,
  Step.gap 64524 64553 12907 64535 [(5867, 64537, 2), (5867, 64537, 4), (5867, 64537, 6), (5867, 64537, 8)],
  Step.prime 64553, Step.prime 64579, Step.prime 64601, Step.prime 64627,
  Step.prime 64633, Step.prime 64661, Step.prime 64679, Step.prime 64693,
  Step.prime 64717,
  Step.gap 64718 64747 32371 64742 [(21577, 64731, 1)],
  Step.prime 64747, Step.prime 64763, Step.prime 64783, Step.prime 64811,
  Step.prime 64817,
  Step.gap 64820 64849 32423 64846 [(21613, 64839, 1)],
  Step.prime 64849, Step.prime 64877, Step.prime 64901, Step.prime 64927,
  Step.prime 64951, Step.prime 64969, Step.prime 64997, Step.prime 65011,
  Step.prime 65033, Step.prime 65053
]
private lemma cert_chunk8 : checkChunk 63421 chunk8 65053 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 65071, Step.prime 65099, Step.prime 65123, Step.prime 65147,
  Step.prime 65173, Step.prime 65183, Step.prime 65203, Step.prime 65213,
  Step.prime 65239, Step.prime 65267, Step.prime 65293, Step.prime 65309,
  Step.prime 65327, Step.prime 65353, Step.prime 65381, Step.prime 65407,
  Step.prime 65423, Step.prime 65449,
  Step.gap 65450 65479 21821 65463 [(16369, 65476, 1), (16369, 65476, 2)],
  Step.prime 65479, Step.prime 65497, Step.prime 65521, Step.prime 65543,
  Step.prime 65563, Step.prime 65587, Step.prime 65609, Step.prime 65633,
  Step.prime 65657, Step.prime 65677, Step.prime 65701, Step.prime 65729,
  Step.prime 65731,
  Step.gap 65732 65761 32869 65738 [(21911, 65733, 1)],
  Step.prime 65761, Step.prime 65789, Step.prime 65809, Step.prime 65837,
  Step.prime 65851, Step.prime 65867, Step.prime 65881, Step.prime 65899,
  Step.prime 65927, Step.prime 65951, Step.prime 65963, Step.prime 65983,
  Step.prime 65993,
  Step.gap 66000 66029 22003 66009 [(9431, 66017, 2), (9431, 66017, 4)],
  Step.prime 66029, Step.prime 66047, Step.prime 66071, Step.prime 66089,
  Step.prime 66109, Step.prime 66137, Step.prime 66161, Step.prime 66179,
  Step.prime 66191,
  Step.gap 66192 66221 33107 66214 [(22073, 66219, 1)],
  Step.prime 66221, Step.prime 66239,
  Step.gap 66242 66271 16567 66268 [(13249, 66245, 1), (13249, 66245, 2), (13249, 66245, 3)],
  Step.prime 66271, Step.prime 66293, Step.prime 66301,
  Step.gap 66308 66337 33161 66322 [(22109, 66327, 1)],
  Step.prime 66337, Step.prime 66361, Step.prime 66383, Step.prime 66403,
  Step.prime 66431, Step.prime 66457, Step.prime 66467, Step.prime 66491,
  Step.prime 66509, Step.prime 66533, Step.prime 66553, Step.prime 66571,
  Step.prime 66593, Step.prime 66617, Step.prime 66643, Step.prime 66653,
  Step.gap 66654 66683 33331 66662 [(13331, 66655, 2)],
  Step.prime 66683
]
private lemma cert_chunk9 : checkChunk 65053 chunk9 66683 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 66701, Step.prime 66721, Step.prime 66749, Step.prime 66763,
  Step.prime 66791, Step.prime 66809, Step.prime 66821, Step.prime 66841,
  Step.prime 66863, Step.prime 66889,
  Step.gap 66890 66919 33457 66914 [(22303, 66909, 1)],
  Step.prime 66919, Step.prime 66947, Step.prime 66973, Step.prime 66977,
  Step.prime 67003, Step.prime 67021, Step.prime 67049, Step.prime 67073,
  Step.prime 67079, Step.prime 67103, Step.prime 67129, Step.prime 67157,
  Step.prime 67181, Step.prime 67189, Step.prime 67217, Step.prime 67231,
  Step.prime 67247, Step.prime 67273, Step.prime 67289, Step.prime 67307,
  Step.gap 67310 67339 22441 67323 [(16831, 67324, 1), (16831, 67324, 2)],
  Step.prime 67339, Step.prime 67349, Step.prime 67369, Step.prime 67391,
  Step.prime 67411, Step.prime 67433, Step.prime 67453, Step.prime 67481,
  Step.prime 67499, Step.prime 67523, Step.prime 67547, Step.prime 67567,
  Step.prime 67589, Step.prime 67607, Step.prime 67631, Step.prime 67651,
  Step.prime 67679, Step.prime 67699, Step.prime 67723, Step.prime 67751,
  Step.prime 67777, Step.prime 67801, Step.prime 67829, Step.prime 67853,
  Step.prime 67867, Step.prime 67891, Step.prime 67901, Step.prime 67927,
  Step.prime 67943, Step.prime 67967, Step.prime 67993,
  Step.gap 67994 68023 33997 67994 [(22669, 68007, 1)],
  Step.prime 68023, Step.prime 68041, Step.prime 68059, Step.prime 68087,
  Step.prime 68113, Step.prime 68141, Step.prime 68161, Step.prime 68171,
  Step.gap 68178 68207 22727 68181 [(17047, 68188, 1), (17047, 68188, 2)],
  Step.prime 68207, Step.prime 68227, Step.prime 68239, Step.prime 68261,
  Step.prime 68281,
  Step.gap 68282 68311 34147 68294 [(22769, 68307, 1)],
  Step.prime 68311, Step.prime 68329
]
private lemma cert_chunk10 : checkChunk 66683 chunk10 68329 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 68351, Step.prime 68371, Step.prime 68399,
  Step.gap 68408 68437 34213 68426 [(22807, 68421, 1)],
  Step.prime 68437, Step.prime 68449, Step.prime 68477, Step.prime 68501,
  Step.prime 68521, Step.prime 68543, Step.prime 68567, Step.prime 68581,
  Step.prime 68597, Step.prime 68611, Step.prime 68639, Step.prime 68659,
  Step.prime 68687, Step.prime 68713, Step.prime 68737, Step.prime 68749,
  Step.prime 68777, Step.prime 68791, Step.prime 68819, Step.prime 68821,
  Step.gap 68834 68863 34421 68842 [(7649, 68841, 4)],
  Step.prime 68863, Step.prime 68891, Step.prime 68917, Step.prime 68927,
  Step.prime 68947, Step.prime 68963,
  Step.gap 68964 68993 34487 68974 [(22993, 68979, 1)],
  Step.prime 68993, Step.prime 69019, Step.prime 69031,
  Step.gap 69032 69061 34519 69038 [(23017, 69051, 1)],
  Step.prime 69061, Step.prime 69073,
  Step.gap 69080 69109 34549 69098 [(23029, 69087, 1)],
  Step.prime 69109, Step.prime 69127, Step.prime 69151, Step.prime 69163,
  Step.prime 69191, Step.prime 69203, Step.prime 69221, Step.prime 69247,
  Step.prime 69263,
  Step.gap 69284 69313 17321 69284 [(7699, 69291, 2), (7699, 69291, 4), (7699, 69291, 6)],
  Step.prime 69313, Step.prime 69341,
  Step.gap 69342 69371 34679 69358 [(23117, 69351, 1)],
  Step.prime 69371, Step.prime 69389, Step.prime 69403, Step.prime 69431,
  Step.prime 69457, Step.prime 69481, Step.prime 69499,
  Step.gap 69510 69539 34763 69526 [(23173, 69519, 1)],
  Step.prime 69539, Step.prime 69557,
  Step.gap 69564 69593 23189 69567 [(17393, 69572, 1), (17393, 69572, 2)],
  Step.prime 69593,
  Step.gap 69594 69623 34807 69614 [(23203, 69609, 1)],
  Step.prime 69623,
  Step.gap 69624 69653 34819 69638 [(23209, 69627, 1)],
  Step.prime 69653, Step.prime 69677, Step.prime 69697, Step.prime 69709,
  Step.prime 69737, Step.prime 69763, Step.prime 69779,
  Step.gap 69780 69809 34897 69794 [(23269, 69807, 1)],
  Step.prime 69809, Step.prime 69833, Step.prime 69859, Step.prime 69877,
  Step.prime 69899, Step.prime 69911, Step.prime 69931
]
private lemma cert_chunk11 : checkChunk 68329 chunk11 69931 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 69959,
  Step.gap 69962 69991 34981 69962 [(23327, 69981, 1)],
  Step.prime 69991, Step.prime 70019, Step.prime 70039, Step.prime 70067,
  Step.prime 70079, Step.prime 70099, Step.prime 70123, Step.prime 70141,
  Step.prime 70163, Step.prime 70183, Step.prime 70207, Step.prime 70229,
  Step.prime 70249, Step.prime 70271, Step.prime 70297, Step.prime 70321,
  Step.prime 70327, Step.prime 70351, Step.prime 70379, Step.prime 70393,
  Step.gap 70394 70423 35201 70402 [(23473, 70419, 1)],
  Step.prime 70423, Step.prime 70451, Step.prime 70459, Step.prime 70487,
  Step.prime 70507, Step.prime 70529, Step.prime 70549, Step.prime 70573,
  Step.prime 70589, Step.prime 70607, Step.prime 70627, Step.prime 70639,
  Step.prime 70667, Step.prime 70687, Step.prime 70709, Step.prime 70729,
  Step.prime 70753, Step.prime 70769, Step.prime 70793,
  Step.gap 70794 70823 35407 70814 [(23603, 70809, 1)],
  Step.prime 70823, Step.prime 70849, Step.prime 70877, Step.prime 70901,
  Step.prime 70921, Step.prime 70949, Step.prime 70969, Step.prime 70997,
  Step.prime 71023, Step.prime 71039, Step.prime 71059, Step.prime 71081,
  Step.prime 71089,
  Step.gap 71090 71119 14221 71105 [(10159, 71113, 1), (10159, 71113, 2), (10159, 71113, 4), (10159, 71113, 5)],
  Step.prime 71119, Step.prime 71147, Step.prime 71171, Step.prime 71191,
  Step.prime 71209, Step.prime 71237, Step.prime 71263, Step.prime 71287,
  Step.prime 71293, Step.prime 71317, Step.prime 71341, Step.prime 71363,
  Step.prime 71389, Step.prime 71413, Step.prime 71437, Step.prime 71453,
  Step.prime 71479, Step.prime 71503, Step.prime 71527, Step.prime 71551,
  Step.prime 71569, Step.prime 71597,
  Step.gap 71604 71633 35809 71618 [(23873, 71619, 1)],
  Step.prime 71633
]
private lemma cert_chunk12 : checkChunk 69931 chunk12 71633 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 71647, Step.prime 71671, Step.prime 71699, Step.prime 71719,
  Step.prime 71741, Step.prime 71761, Step.prime 71789, Step.prime 71809,
  Step.prime 71837, Step.prime 71861, Step.prime 71887, Step.prime 71909,
  Step.prime 71933, Step.prime 71947, Step.prime 71971, Step.prime 71999,
  Step.prime 72019, Step.prime 72047, Step.prime 72073, Step.prime 72101,
  Step.prime 72109,
  Step.gap 72110 72139 36067 72134 [(24043, 72129, 1)],
  Step.prime 72139, Step.prime 72167, Step.prime 72173,
  Step.gap 72182 72211 36097 72194 [(24061, 72183, 1)],
  Step.prime 72211, Step.prime 72229, Step.prime 72253, Step.prime 72277,
  Step.prime 72287, Step.prime 72313, Step.prime 72341, Step.prime 72367,
  Step.prime 72383,
  Step.gap 72392 72421 24137 72411 [(14479, 72395, 1), (14479, 72395, 3)],
  Step.prime 72421, Step.prime 72431,
  Step.gap 72432 72461 36229 72458 [(24151, 72453, 1)],
  Step.prime 72461, Step.prime 72481, Step.prime 72503,
  Step.gap 72504 72533 36263 72526 [(24169, 72507, 1)],
  Step.prime 72533, Step.prime 72559, Step.prime 72577,
  Step.gap 72584 72613 36299 72598 [(24197, 72591, 1)],
  Step.prime 72613, Step.prime 72623, Step.prime 72649, Step.prime 72673,
  Step.prime 72701, Step.prime 72727, Step.prime 72739, Step.prime 72767,
  Step.gap 72768 72797 36389 72778 [(14557, 72785, 2)],
  Step.prime 72797, Step.prime 72823,
  Step.gap 72830 72859 24281 72843 [(18211, 72844, 1), (18211, 72844, 2)],
  Step.prime 72859, Step.prime 72883, Step.prime 72911, Step.prime 72937,
  Step.prime 72959, Step.prime 72977, Step.prime 72997, Step.prime 73019,
  Step.prime 73043, Step.prime 73063, Step.prime 73091,
  Step.gap 73092 73121 36559 73118 [(24373, 73119, 1)],
  Step.prime 73121, Step.prime 73141,
  Step.gap 73152 73181 36583 73166 [(14633, 73165, 2)],
  Step.prime 73181, Step.prime 73189,
  Step.gap 73208 73237 36607 73214 [(10459, 73213, 3)],
  Step.prime 73237, Step.prime 73259, Step.prime 73277, Step.prime 73303,
  Step.prime 73331
]
private lemma cert_chunk13 : checkChunk 71633 chunk13 73331 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 73351, Step.prime 73379, Step.prime 73387,
  Step.gap 73388 73417 36697 73394 [(24469, 73407, 1)],
  Step.prime 73417, Step.prime 73433, Step.prime 73459, Step.prime 73483,
  Step.gap 73488 73517 36749 73498 [(24499, 73497, 1)],
  Step.prime 73517, Step.prime 73529, Step.prime 73553, Step.prime 73571,
  Step.prime 73597, Step.prime 73613, Step.prime 73637, Step.prime 73651,
  Step.prime 73679, Step.prime 73699, Step.prime 73727, Step.prime 73751,
  Step.prime 73771, Step.prime 73783,
  Step.gap 73790 73819 36901 73802 [(14759, 73795, 2)],
  Step.prime 73819, Step.prime 73847, Step.prime 73867, Step.prime 73883,
  Step.prime 73907,
  Step.gap 73910 73939 18481 73924 [(14783, 73915, 1), (14783, 73915, 2), (14783, 73915, 3)],
  Step.prime 73939, Step.prime 73961, Step.prime 73973, Step.prime 73999,
  Step.prime 74027, Step.prime 74051, Step.prime 74077, Step.prime 74101,
  Step.gap 74102 74131 37061 74122 [(24709, 74127, 1)],
  Step.prime 74131, Step.prime 74159, Step.prime 74177, Step.prime 74203,
  Step.prime 74231, Step.prime 74257, Step.prime 74279, Step.prime 74297,
  Step.prime 74323,
  Step.gap 74324 74353 37171 74342 [(24781, 74343, 1)],
  Step.prime 74353, Step.prime 74381, Step.prime 74383, Step.prime 74411,
  Step.prime 74419, Step.prime 74441, Step.prime 74453, Step.prime 74471,
  Step.prime 74489, Step.prime 74509, Step.prime 74531, Step.prime 74551,
  Step.prime 74573, Step.prime 74597, Step.prime 74623,
  Step.gap 74624 74653 37321 74642 [(24877, 74631, 1)],
  Step.prime 74653,
  Step.gap 74658 74687 37339 74678 [(24889, 74667, 1)],
  Step.prime 74687, Step.prime 74713, Step.prime 74731, Step.prime 74759,
  Step.prime 74779, Step.prime 74797, Step.prime 74821, Step.prime 74843,
  Step.prime 74869, Step.prime 74897, Step.prime 74923, Step.prime 74941,
  Step.prime 74959,
  Step.gap 74982 75011 37493 74986 [(4999, 74985, 7)],
  Step.prime 75011
]
private lemma cert_chunk14 : checkChunk 73331 chunk14 75000 = true := by
  decide +kernel

private theorem erdos_677_m_50000_to_74999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 50000 ≤ m) (hm_hi : m < 75000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 51683
  · exact checkChunk_sound chunk0 50000 51683 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 53327
    · exact checkChunk_sound chunk1 51683 53327 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 55021
      · exact checkChunk_sound chunk2 53327 55021 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 56687
        · exact checkChunk_sound chunk3 55021 56687 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 58309
          · exact checkChunk_sound chunk4 56687 58309 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 60048
            · exact checkChunk_sound chunk5 58309 60048 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 61757
              · exact checkChunk_sound chunk6 60048 61757 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 63421
                · exact checkChunk_sound chunk7 61757 63421 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 65053
                  · exact checkChunk_sound chunk8 63421 65053 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 66683
                    · exact checkChunk_sound chunk9 65053 66683 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 68329
                      · exact checkChunk_sound chunk10 66683 68329 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 69931
                        · exact checkChunk_sound chunk11 68329 69931 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 71633
                          · exact checkChunk_sound chunk12 69931 71633 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 73331
                            · exact checkChunk_sound chunk13 71633 73331 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 73331 75000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_Proof.erdos_677_m_50000_to_74999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
