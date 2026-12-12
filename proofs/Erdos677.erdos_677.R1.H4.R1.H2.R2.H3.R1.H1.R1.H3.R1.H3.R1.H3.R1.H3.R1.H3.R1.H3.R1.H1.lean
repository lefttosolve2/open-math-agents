import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [300000, 325000)` for all `29 <= k` using a 1234-step
prime-ladder and multi-witness gap certificate (1069 prime steps, 165 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 290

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 326000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 290) * (3 + 2 * 290) := by omega
    have hnodiv := noDivFrom_sound n 290 3 h (by omega) hbound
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
    decide (p2 < 326000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 326000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 326000) &&
    isPrimeFast pNext &&
    decide (p1 < 326000) && isPrimeFast p1 &&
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
  Step.prime 300023, Step.prime 300043,
  Step.gap 300044 300073 100019 300057 [(75017, 300068, 1), (75017, 300068, 2)],
  Step.prime 300073, Step.prime 300089, Step.prime 300109, Step.prime 300137,
  Step.prime 300163, Step.prime 300191, Step.prime 300193, Step.prime 300221,
  Step.prime 300247,
  Step.gap 300248 300277 150131 300262 [(15803, 300257, 9)],
  Step.prime 300277, Step.prime 300301, Step.prime 300323, Step.prime 300347,
  Step.prime 300367,
  Step.gap 300368 300397 150197 300394 [(100129, 300387, 1)],
  Step.prime 300397, Step.prime 300413, Step.prime 300439, Step.prime 300463,
  Step.prime 300491, Step.prime 300511,
  Step.gap 300528 300557 75133 300532 [(60107, 300535, 1), (60107, 300535, 2), (60107, 300535, 3)],
  Step.prime 300557, Step.prime 300583, Step.prime 300593,
  Step.gap 300594 300623 150301 300602 [(100207, 300621, 1)],
  Step.prime 300623, Step.prime 300649, Step.prime 300673, Step.prime 300691,
  Step.prime 300719, Step.prime 300743, Step.prime 300761, Step.prime 300787,
  Step.prime 300809, Step.prime 300823, Step.prime 300851, Step.prime 300877,
  Step.prime 300893,
  Step.gap 300900 300929 75227 300908 [(50153, 300918, 1), (5471, 300905, 27), (50153, 300918, 4)],
  Step.prime 300929, Step.prime 300953, Step.prime 300977, Step.prime 300997,
  Step.prime 301013, Step.prime 301039, Step.prime 301057, Step.prime 301079,
  Step.gap 301094 301123 150551 301102 [(6691, 301095, 22)],
  Step.prime 301123, Step.prime 301141, Step.prime 301159, Step.prime 301183,
  Step.prime 301211, Step.prime 301237, Step.prime 301247, Step.prime 301267,
  Step.gap 301274 301303 75323 301292 [(60259, 301295, 1), (60259, 301295, 2), (60259, 301295, 3)],
  Step.prime 301303, Step.prime 301331, Step.prime 301349, Step.prime 301363,
  Step.prime 301381, Step.prime 301409, Step.prime 301429, Step.prime 301447,
  Step.prime 301471, Step.prime 301493, Step.prime 301501,
  Step.gap 301502 301531 100501 301503 [(75377, 301508, 1), (75377, 301508, 2)],
  Step.prime 301531,
  Step.gap 301548 301577 150779 301558 [(100519, 301557, 1)],
  Step.prime 301577, Step.prime 301601, Step.prime 301627, Step.prime 301649,
  Step.prime 301673, Step.prime 301681, Step.prime 301703
]
private lemma cert_chunk0 : checkChunk 300000 chunk0 301703 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 301711,
  Step.gap 301718 301747 150869 301738 [(43103, 301721, 3)],
  Step.prime 301747, Step.prime 301759,
  Step.gap 301760 301789 150893 301786 [(100591, 301773, 1)],
  Step.prime 301789, Step.prime 301813, Step.prime 301841, Step.prime 301867,
  Step.prime 301877, Step.prime 301901, Step.prime 301927, Step.prime 301949,
  Step.gap 301950 301979 150989 301978 [(23227, 301951, 6)],
  Step.prime 301979, Step.prime 301999, Step.prime 302009,
  Step.gap 302024 302053 151013 302026 [(27457, 302027, 5)],
  Step.prime 302053,
  Step.gap 302079 302111 100693 302079 [(1223, 302081, 82), (1223, 302081, 164)],
  Step.gap 302082 302111 151051 302102 [(100699, 302097, 1)],
  Step.prime 302111, Step.prime 302123, Step.prime 302143, Step.prime 302171,
  Step.prime 302191, Step.prime 302213, Step.prime 302227,
  Step.gap 302232 302261 151121 302242 [(100747, 302241, 1)],
  Step.prime 302261, Step.prime 302287, Step.prime 302299, Step.prime 302317,
  Step.prime 302329,
  Step.gap 302355 302399 27487 302357 [(6719, 302355, 4), (6719, 302355, 8), (6719, 302355, 12), (6719, 302355, 16), (6719, 302355, 20), (6719, 302355, 24), (6719, 302355, 28), (6719, 302355, 32), (6719, 302355, 36), (6719, 302355, 40)],
  Step.gap 302370 302399 151189 302378 [(13147, 302381, 11)],
  Step.prime 302399, Step.prime 302417, Step.prime 302443, Step.prime 302459,
  Step.prime 302483, Step.prime 302507, Step.prime 302513,
  Step.gap 302522 302551 100847 302541 [(30253, 302530, 3), (30253, 302530, 6)],
  Step.prime 302551, Step.prime 302579, Step.prime 302597, Step.prime 302609,
  Step.prime 302629, Step.prime 302647, Step.prime 302663, Step.prime 302681,
  Step.gap 302682 302711 151343 302686 [(60539, 302695, 2)],
  Step.prime 302711, Step.prime 302723, Step.prime 302747, Step.prime 302767,
  Step.prime 302791, Step.prime 302801,
  Step.gap 302802 302831 100943 302829 [(75707, 302828, 1), (75707, 302828, 2)],
  Step.prime 302831, Step.prime 302857, Step.prime 302873, Step.prime 302891,
  Step.prime 302909, Step.prime 302927, Step.prime 302941, Step.prime 302969,
  Step.prime 302989, Step.prime 303013, Step.prime 303029, Step.prime 303053,
  Step.prime 303073, Step.prime 303097, Step.prime 303119, Step.prime 303143,
  Step.prime 303157,
  Step.gap 303158 303187 151579 303158 [(60637, 303185, 2)],
  Step.prime 303187,
  Step.gap 303188 303217 151607 303214 [(101063, 303189, 1)],
  Step.prime 303217,
  Step.gap 303228 303257 101081 303243 [(60649, 303245, 1), (60649, 303245, 3)],
  Step.prime 303257
]
private lemma cert_chunk1 : checkChunk 301703 chunk1 303257 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 303283, Step.prime 303307, Step.prime 303323, Step.prime 303341,
  Step.prime 303367, Step.prime 303389, Step.prime 303409, Step.prime 303431,
  Step.gap 303434 303463 151729 303458 [(101149, 303447, 1)],
  Step.prime 303463, Step.prime 303491, Step.prime 303497,
  Step.gap 303500 303529 101173 303519 [(60703, 303515, 1), (60703, 303515, 3)],
  Step.prime 303529, Step.prime 303553, Step.prime 303581, Step.prime 303593,
  Step.prime 303619, Step.prime 303647, Step.prime 303649,
  Step.gap 303650 303679 101221 303663 [(75913, 303652, 1), (75913, 303652, 2)],
  Step.prime 303679, Step.prime 303703, Step.prime 303731, Step.prime 303749,
  Step.prime 303767, Step.prime 303781, Step.prime 303803, Step.prime 303827,
  Step.prime 303839, Step.prime 303859, Step.prime 303871, Step.prime 303889,
  Step.prime 303917, Step.prime 303937, Step.prime 303959, Step.prime 303983,
  Step.prime 304009, Step.prime 304033, Step.prime 304049, Step.prime 304069,
  Step.prime 304091, Step.prime 304099, Step.prime 304127, Step.prime 304153,
  Step.prime 304169, Step.prime 304193, Step.prime 304217, Step.prime 304223,
  Step.gap 304224 304253 152123 304246 [(101411, 304233, 1)],
  Step.prime 304253, Step.prime 304279, Step.prime 304303, Step.prime 304331,
  Step.prime 304357, Step.prime 304373, Step.prime 304393, Step.prime 304417,
  Step.prime 304439, Step.prime 304459, Step.prime 304481, Step.prime 304501,
  Step.prime 304523, Step.prime 304541, Step.prime 304561,
  Step.gap 304568 304597 152293 304586 [(101527, 304581, 1)],
  Step.prime 304597, Step.prime 304609, Step.prime 304631, Step.prime 304651,
  Step.prime 304663, Step.prime 304687, Step.prime 304709, Step.prime 304729,
  Step.prime 304757, Step.prime 304781, Step.prime 304807, Step.prime 304831,
  Step.prime 304849, Step.prime 304867, Step.prime 304883, Step.prime 304907,
  Step.prime 304933
]
private lemma cert_chunk2 : checkChunk 303257 chunk2 304933 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 304961, Step.prime 304981,
  Step.gap 304988 305017 152501 305002 [(101663, 304989, 1)],
  Step.prime 305017, Step.prime 305033, Step.prime 305047, Step.prime 305069,
  Step.prime 305093, Step.prime 305119, Step.prime 305147,
  Step.gap 305173 305209 27743 305173 [(2879, 305174, 9), (2879, 305174, 19), (2879, 305174, 28), (2879, 305174, 38), (2879, 305174, 48), (2879, 305174, 57), (2879, 305174, 67), (2879, 305174, 77), (2879, 305174, 86), (2879, 305174, 96)],
  Step.gap 305180 305209 152599 305198 [(33911, 305199, 4)],
  Step.prime 305209, Step.prime 305237, Step.prime 305243, Step.prime 305267,
  Step.prime 305281, Step.prime 305297,
  Step.gap 305300 305329 152657 305314 [(101771, 305313, 1)],
  Step.prime 305329, Step.prime 305353, Step.prime 305377, Step.prime 305401,
  Step.prime 305423, Step.prime 305449, Step.prime 305477, Step.prime 305497,
  Step.prime 305521, Step.prime 305533, Step.prime 305551, Step.prime 305563,
  Step.prime 305581, Step.prime 305603, Step.prime 305621, Step.prime 305639,
  Step.prime 305663,
  Step.gap 305688 305717 76423 305692 [(397, 305690, 192), (173, 305691, 883), (397, 305690, 577)],
  Step.prime 305717, Step.prime 305743, Step.prime 305771, Step.prime 305783,
  Step.prime 305803, Step.prime 305821, Step.prime 305849, Step.prime 305873,
  Step.gap 305888 305917 152947 305894 [(101963, 305889, 1)],
  Step.prime 305917, Step.prime 305933, Step.prime 305947, Step.prime 305971,
  Step.prime 305999, Step.prime 306023, Step.prime 306049,
  Step.gap 306054 306083 102023 306069 [(76519, 306076, 1), (76519, 306076, 2)],
  Step.prime 306083, Step.prime 306091,
  Step.gap 306092 306121 153059 306118 [(102031, 306093, 1)],
  Step.prime 306121, Step.prime 306149, Step.prime 306169, Step.prime 306193,
  Step.prime 306209,
  Step.gap 306210 306239 153113 306226 [(102079, 306237, 1)],
  Step.prime 306239, Step.prime 306263,
  Step.gap 306272 306301 153137 306274 [(34031, 306279, 4)],
  Step.prime 306301, Step.prime 306329, Step.prime 306349, Step.prime 306377,
  Step.prime 306389, Step.prime 306407, Step.prime 306431, Step.prime 306457,
  Step.prime 306479, Step.prime 306503, Step.prime 306529, Step.prime 306541,
  Step.prime 306563, Step.prime 306589,
  Step.gap 306614 306643 38327 306616 [(20441, 306615, 1), (20441, 306615, 3), (20441, 306615, 5), (20441, 306615, 7), (20441, 306615, 9), (20441, 306615, 11), (20441, 306615, 13)],
  Step.prime 306643, Step.prime 306661
]
private lemma cert_chunk3 : checkChunk 304933 chunk3 306661 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 306689, Step.prime 306707, Step.prime 306727, Step.prime 306749,
  Step.prime 306763, Step.prime 306781, Step.prime 306809, Step.prime 306829,
  Step.prime 306857, Step.prime 306883, Step.prime 306899, Step.prime 306919,
  Step.prime 306947, Step.prime 306953,
  Step.gap 306962 306991 153487 306974 [(43853, 306971, 3)],
  Step.prime 306991, Step.prime 307019, Step.prime 307033,
  Step.gap 307038 307067 153529 307058 [(61409, 307045, 2)],
  Step.prime 307067, Step.prime 307093, Step.prime 307121, Step.prime 307147,
  Step.prime 307171, Step.prime 307189, Step.prime 307201,
  Step.gap 307214 307243 153611 307222 [(102409, 307227, 1)],
  Step.prime 307243, Step.prime 307267, Step.prime 307289, Step.prime 307301,
  Step.gap 307308 307337 102437 307311 [(76831, 307324, 1), (76831, 307324, 2)],
  Step.prime 307337, Step.prime 307361, Step.prime 307381, Step.prime 307409,
  Step.prime 307423, Step.prime 307451, Step.prime 307471, Step.prime 307481,
  Step.gap 307482 307511 153749 307498 [(102503, 307509, 1)],
  Step.prime 307511, Step.prime 307537, Step.prime 307543,
  Step.gap 307548 307577 102523 307569 [(61511, 307555, 1), (61511, 307555, 3)],
  Step.prime 307577, Step.prime 307589, Step.prime 307609, Step.prime 307633,
  Step.prime 307651, Step.prime 307669, Step.prime 307693, Step.prime 307711,
  Step.prime 307733, Step.prime 307759,
  Step.gap 307783 307817 43969 307783 [(7507, 307787, 5), (7507, 307787, 11), (7507, 307787, 17), (7507, 307787, 23), (7507, 307787, 29), (7507, 307787, 35)],
  Step.gap 307788 307817 76949 307796 [(61561, 307805, 1), (61561, 307805, 2), (61561, 307805, 3)],
  Step.prime 307817, Step.prime 307843, Step.prime 307871, Step.prime 307891,
  Step.prime 307919, Step.prime 307939,
  Step.gap 307940 307969 102653 307959 [(76991, 307964, 1), (76991, 307964, 2)],
  Step.prime 307969,
  Step.gap 307974 308003 153997 307994 [(43997, 307979, 3)],
  Step.prime 308003, Step.prime 308027, Step.prime 308051,
  Step.gap 308052 308081 154027 308054 [(61613, 308065, 2)],
  Step.prime 308081, Step.prime 308107, Step.prime 308129, Step.prime 308153,
  Step.gap 308181 308213 22013 308182 [(2389, 308181, 9), (2389, 308181, 18), (2389, 308181, 27), (2389, 308181, 36), (2389, 308181, 46), (2389, 308181, 55), (2389, 308181, 64), (2389, 308181, 73), (2389, 308181, 82), (2389, 308181, 92), (2389, 308181, 101), (2389, 308181, 110), (2389, 308181, 119)],
  Step.gap 308184 308213 154097 308194 [(61637, 308185, 2)],
  Step.prime 308213, Step.prime 308219,
  Step.gap 308220 308249 154111 308222 [(20549, 308235, 7)],
  Step.prime 308249, Step.prime 308263, Step.prime 308291
]
private lemma cert_chunk4 : checkChunk 306661 chunk4 308291 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 308317, Step.prime 308333, Step.prime 308359, Step.prime 308383,
  Step.prime 308411, Step.prime 308437, Step.prime 308447, Step.prime 308467,
  Step.prime 308491, Step.prime 308519, Step.prime 308537, Step.prime 308551,
  Step.prime 308573, Step.prime 308597, Step.prime 308621, Step.prime 308641,
  Step.prime 308663, Step.prime 308681, Step.prime 308701, Step.prime 308723,
  Step.gap 308732 308761 154373 308746 [(102913, 308739, 1)],
  Step.prime 308761, Step.prime 308773, Step.prime 308801, Step.prime 308827,
  Step.prime 308851, Step.prime 308857,
  Step.gap 308858 308887 154439 308878 [(102953, 308859, 1)],
  Step.prime 308887, Step.prime 308899, Step.prime 308927, Step.prime 308951,
  Step.gap 308960 308989 154487 308974 [(23767, 308971, 6)],
  Step.prime 308989, Step.prime 309013, Step.prime 309037, Step.prime 309059,
  Step.prime 309083, Step.prime 309109, Step.prime 309137, Step.prime 309157,
  Step.prime 309173, Step.prime 309193,
  Step.gap 309194 309223 103069 309207 [(61843, 309215, 1), (61843, 309215, 3)],
  Step.prime 309223, Step.prime 309251, Step.prime 309277, Step.prime 309293,
  Step.prime 309317,
  Step.gap 309330 309359 154669 309338 [(10667, 309343, 14)],
  Step.prime 309359, Step.prime 309371, Step.prime 309391, Step.prime 309403,
  Step.gap 309404 309433 103141 309423 [(77351, 309404, 1), (77351, 309404, 2)],
  Step.prime 309433, Step.prime 309461, Step.prime 309481, Step.prime 309503,
  Step.prime 309523, Step.prime 309541, Step.prime 309559, Step.prime 309583,
  Step.prime 309599, Step.prime 309623, Step.prime 309637,
  Step.gap 309638 309667 154823 309646 [(103217, 309651, 1)],
  Step.prime 309667, Step.prime 309677,
  Step.gap 309678 309707 154849 309698 [(103231, 309693, 1)],
  Step.prime 309707, Step.prime 309731, Step.prime 309737,
  Step.gap 309740 309769 154883 309766 [(61949, 309745, 2)],
  Step.prime 309769, Step.prime 309797, Step.prime 309823, Step.prime 309851,
  Step.prime 309877, Step.prime 309899,
  Step.gap 309900 309929 103307 309921 [(77479, 309916, 1), (77479, 309916, 2)],
  Step.prime 309929
]
private lemma cert_chunk5 : checkChunk 308291 chunk5 309929 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 309937,
  Step.gap 309948 309977 154981 309962 [(103319, 309957, 1)],
  Step.prime 309977, Step.prime 309989,
  Step.gap 309990 310019 155009 310018 [(103333, 309999, 1)],
  Step.prime 310019, Step.prime 310043, Step.prime 310049,
  Step.gap 310052 310081 155027 310054 [(103357, 310071, 1)],
  Step.prime 310081, Step.prime 310091, Step.prime 310117, Step.prime 310129,
  Step.gap 310140 310169 51691 310146 [(23857, 310141, 2), (23857, 310141, 4), (23857, 310141, 6), (23857, 310141, 8), (23857, 310141, 10)],
  Step.prime 310169, Step.prime 310187,
  Step.gap 310194 310223 103399 310197 [(77551, 310204, 1), (77551, 310204, 2)],
  Step.prime 310223, Step.prime 310243,
  Step.gap 310244 310273 103423 310269 [(77563, 310252, 1), (77563, 310252, 2)],
  Step.prime 310273, Step.prime 310291, Step.prime 310313, Step.prime 310333,
  Step.prime 310361, Step.prime 310379, Step.prime 310397, Step.prime 310423,
  Step.prime 310447, Step.prime 310463, Step.prime 310489, Step.prime 310511,
  Step.gap 310518 310547 155269 310538 [(103511, 310533, 1)],
  Step.prime 310547, Step.prime 310571, Step.prime 310591,
  Step.gap 310598 310627 155303 310606 [(34513, 310617, 4)],
  Step.prime 310627, Step.prime 310643, Step.prime 310663,
  Step.gap 310664 310693 155333 310666 [(103561, 310683, 1)],
  Step.prime 310693, Step.prime 310721, Step.prime 310747, Step.prime 310771,
  Step.prime 310789, Step.prime 310801, Step.prime 310829, Step.prime 310831,
  Step.gap 310832 310861 155423 310846 [(103619, 310857, 1)],
  Step.prime 310861, Step.prime 310889, Step.prime 310901, Step.prime 310927,
  Step.prime 310949, Step.prime 310969, Step.prime 310997, Step.prime 311021,
  Step.prime 311041,
  Step.gap 311069 311099 28279 311069 [(10369, 311070, 2), (10369, 311070, 5), (10369, 311070, 8), (10369, 311070, 10), (10369, 311070, 13), (10369, 311070, 16), (10369, 311070, 19), (10369, 311070, 21), (10369, 311070, 24), (10369, 311070, 27)],
  Step.gap 311070 311099 155539 311078 [(103699, 311097, 1)],
  Step.prime 311099, Step.prime 311123, Step.prime 311137, Step.prime 311153,
  Step.prime 311177, Step.prime 311203,
  Step.gap 311208 311237 155609 311218 [(18307, 311219, 8)],
  Step.prime 311237,
  Step.gap 311250 311279 155627 311254 [(10733, 311257, 14)],
  Step.prime 311279, Step.prime 311303, Step.prime 311329, Step.prime 311347,
  Step.prime 311371, Step.prime 311393, Step.prime 311419, Step.prime 311447,
  Step.prime 311473,
  Step.gap 311498 311533 14159 311498 [(1721, 311501, 8), (1721, 311501, 16), (1721, 311501, 24), (1721, 311501, 32), (1721, 311501, 41), (1721, 311501, 49), (1721, 311501, 57), (1721, 311501, 65), (1721, 311501, 74), (1721, 311501, 82), (1721, 311501, 90), (1721, 311501, 98), (1721, 311501, 106), (1721, 311501, 115), (1721, 311501, 123), (1721, 311501, 131), (1721, 311501, 139), (1721, 311501, 148), (1721, 311501, 156), (1721, 311501, 164), (1721, 311501, 172)],
  Step.gap 311504 311533 103841 311523 [(62303, 311515, 1), (62303, 311515, 3)],
  Step.prime 311533
]
private lemma cert_chunk6 : checkChunk 309929 chunk6 311533 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 311561, Step.prime 311569,
  Step.gap 311574 311603 155797 311594 [(20773, 311595, 7)],
  Step.prime 311603, Step.prime 311609,
  Step.gap 311624 311653 62327 311635 [(44519, 311633, 1), (44519, 311633, 2), (44519, 311633, 4), (44519, 311633, 5)],
  Step.prime 311653, Step.prime 311681, Step.prime 311687, Step.prime 311713,
  Step.prime 311737, Step.prime 311749,
  Step.gap 311762 311791 155887 311774 [(6113, 311763, 25)],
  Step.prime 311791, Step.prime 311807, Step.prime 311827,
  Step.gap 311838 311867 155921 311842 [(103951, 311853, 1)],
  Step.prime 311867, Step.prime 311881, Step.prime 311897,
  Step.gap 311922 311951 16417 311923 [(6781, 311926, 2), (6781, 311926, 4), (6781, 311926, 7), (6781, 311926, 9), (6781, 311926, 12), (6781, 311926, 14), (6781, 311926, 16), (6781, 311926, 19), (6781, 311926, 21), (6781, 311926, 24), (6781, 311926, 26), (6781, 311926, 29), (6781, 311926, 31), (6781, 311926, 33), (6781, 311926, 36), (6781, 311926, 38), (6781, 311926, 41), (6781, 311926, 43)],
  Step.prime 311951, Step.prime 311963, Step.prime 311981, Step.prime 312007,
  Step.prime 312031, Step.prime 312047, Step.prime 312073, Step.prime 312101,
  Step.prime 312121,
  Step.gap 312132 312161 156071 312142 [(104047, 312141, 1)],
  Step.prime 312161,
  Step.gap 312168 312197 156089 312178 [(104059, 312177, 1)],
  Step.prime 312197, Step.prime 312217, Step.prime 312241, Step.prime 312269,
  Step.prime 312289, Step.prime 312313, Step.prime 312331, Step.prime 312353,
  Step.prime 312371, Step.prime 312397, Step.prime 312413, Step.prime 312427,
  Step.prime 312451, Step.prime 312469,
  Step.gap 312480 312509 156241 312482 [(104161, 312483, 1)],
  Step.prime 312509, Step.prime 312527, Step.prime 312553, Step.prime 312581,
  Step.prime 312601, Step.prime 312623, Step.prime 312643,
  Step.gap 312644 312673 156329 312658 [(62533, 312665, 2)],
  Step.prime 312673, Step.prime 312701, Step.prime 312727, Step.prime 312743,
  Step.prime 312757, Step.prime 312779, Step.prime 312799,
  Step.gap 312810 312839 78203 312812 [(62563, 312815, 1), (62563, 312815, 2), (62563, 312815, 3)],
  Step.prime 312839, Step.prime 312863, Step.prime 312887, Step.prime 312899,
  Step.gap 312900 312929 104309 312927 [(78229, 312916, 1), (78229, 312916, 2)],
  Step.prime 312929, Step.prime 312943, Step.prime 312971, Step.prime 312989,
  Step.prime 313009, Step.prime 313037,
  Step.gap 313052 313081 52177 313062 [(39133, 313064, 1), (39133, 313064, 2), (16477, 313063, 9), (39133, 313064, 5), (39133, 313064, 6)],
  Step.prime 313081, Step.prime 313109, Step.prime 313133, Step.prime 313153,
  Step.prime 313163,
  Step.gap 313178 313207 156593 313186 [(104393, 313179, 1)]
]
private lemma cert_chunk7 : checkChunk 311533 chunk7 313178 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 313207, Step.prime 313219, Step.prime 313241, Step.prime 313267,
  Step.prime 313289, Step.prime 313307, Step.prime 313333, Step.prime 313351,
  Step.prime 313373, Step.prime 313399, Step.prime 313409,
  Step.gap 313437 313471 156719 313438 [(104479, 313437, 1)],
  Step.gap 313442 313471 156733 313466 [(20897, 313455, 7)],
  Step.prime 313471, Step.prime 313477,
  Step.gap 313478 313507 156749 313498 [(62701, 313505, 2)],
  Step.prime 313507, Step.prime 313517, Step.prime 313543, Step.prime 313571,
  Step.prime 313597, Step.prime 313619, Step.prime 313639, Step.prime 313661,
  Step.prime 313679, Step.prime 313699, Step.prime 313727, Step.prime 313741,
  Step.prime 313763, Step.prime 313783,
  Step.gap 313800 313829 156901 313802 [(62761, 313805, 2)],
  Step.prime 313829, Step.prime 313853, Step.prime 313879, Step.prime 313897,
  Step.prime 313921, Step.prime 313949, Step.prime 313969, Step.prime 313997,
  Step.prime 314021,
  Step.gap 314030 314059 157019 314038 [(104683, 314049, 1)],
  Step.prime 314059, Step.prime 314077,
  Step.gap 314078 314107 157051 314102 [(104701, 314103, 1)],
  Step.prime 314107, Step.prime 314129, Step.prime 314137, Step.prime 314161,
  Step.prime 314189, Step.prime 314213, Step.prime 314239, Step.prime 314267,
  Step.gap 314270 314299 157141 314282 [(104761, 314283, 1)],
  Step.prime 314299,
  Step.gap 314300 314329 157163 314326 [(104773, 314319, 1)],
  Step.prime 314329, Step.prime 314357, Step.prime 314359,
  Step.gap 314370 314399 157189 314378 [(20959, 314385, 7)],
  Step.prime 314399, Step.prime 314423, Step.prime 314441, Step.prime 314467,
  Step.prime 314491, Step.prime 314513, Step.prime 314527, Step.prime 314549,
  Step.prime 314569, Step.prime 314597, Step.prime 314623, Step.prime 314651,
  Step.gap 314664 314693 104891 314673 [(44953, 314671, 2), (44953, 314671, 4)],
  Step.prime 314693, Step.prime 314719, Step.prime 314747, Step.prime 314771,
  Step.prime 314779, Step.prime 314807, Step.prime 314827, Step.prime 314851,
  Step.prime 314879, Step.prime 314903
]
private lemma cert_chunk8 : checkChunk 313178 chunk8 314903 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 314927, Step.prime 314953, Step.prime 314957, Step.prime 314983,
  Step.prime 315011, Step.prime 315037, Step.prime 315059, Step.prime 315083,
  Step.prime 315109, Step.prime 315127,
  Step.gap 315150 315179 63031 315155 [(26263, 315156, 2), (26263, 315156, 4), (26263, 315156, 7), (26263, 315156, 9)],
  Step.prime 315179, Step.prime 315199, Step.prime 315223, Step.prime 315251,
  Step.prime 315269, Step.prime 315281,
  Step.gap 315284 315313 157649 315298 [(105097, 315291, 1)],
  Step.prime 315313,
  Step.gap 315320 315349 157669 315338 [(105107, 315321, 1)],
  Step.prime 315349, Step.prime 315377, Step.prime 315389, Step.prime 315409,
  Step.prime 315437, Step.prime 315461, Step.prime 315481, Step.prime 315493,
  Step.prime 315521, Step.prime 315547, Step.prime 315569, Step.prime 315593,
  Step.prime 315617, Step.prime 315643, Step.prime 315671, Step.prime 315697,
  Step.prime 315703,
  Step.gap 315710 315739 105239 315717 [(78929, 315716, 1), (78929, 315716, 2)],
  Step.prime 315739, Step.prime 315751, Step.prime 315779, Step.prime 315803,
  Step.prime 315829, Step.prime 315857, Step.prime 315883, Step.prime 315907,
  Step.gap 315908 315937 78979 315916 [(45131, 315917, 1), (45131, 315917, 3), (45131, 315917, 5)],
  Step.prime 315937, Step.prime 315961, Step.prime 315977, Step.prime 316003,
  Step.prime 316031, Step.prime 316051, Step.prime 316073, Step.prime 316097,
  Step.prime 316109, Step.prime 316133, Step.prime 316153, Step.prime 316177,
  Step.prime 316201, Step.prime 316223, Step.prime 316243, Step.prime 316271,
  Step.prime 316297, Step.prime 316321, Step.prime 316343, Step.prime 316363,
  Step.prime 316391, Step.prime 316403, Step.prime 316429, Step.prime 316453,
  Step.prime 316471, Step.prime 316499, Step.prime 316507, Step.prime 316531,
  Step.gap 316538 316567 158269 316538 [(105517, 316551, 1)],
  Step.prime 316567, Step.prime 316583,
  Step.gap 316592 316621 158303 316606 [(105533, 316599, 1)],
  Step.prime 316621, Step.prime 316649, Step.prime 316663
]
private lemma cert_chunk9 : checkChunk 314903 chunk9 316663 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 316691, Step.prime 316717,
  Step.gap 316724 316753 158371 316742 [(63347, 316735, 2)],
  Step.prime 316753, Step.prime 316777, Step.prime 316801, Step.prime 316819,
  Step.prime 316847, Step.prime 316861, Step.prime 316879, Step.prime 316907,
  Step.prime 316919, Step.prime 316937, Step.prime 316961,
  Step.gap 316962 316991 158489 316978 [(63397, 316985, 2)],
  Step.prime 316991, Step.prime 317011, Step.prime 317029, Step.prime 317047,
  Step.prime 317071, Step.prime 317089,
  Step.gap 317094 317123 158551 317102 [(105701, 317103, 1)],
  Step.prime 317123,
  Step.gap 317130 317159 158573 317146 [(45307, 317149, 3)],
  Step.prime 317159, Step.prime 317179, Step.prime 317197, Step.prime 317209,
  Step.prime 317227,
  Step.gap 317228 317257 158621 317242 [(105751, 317253, 1)],
  Step.prime 317257, Step.prime 317279,
  Step.gap 317292 317321 158647 317294 [(105769, 317307, 1)],
  Step.prime 317321, Step.prime 317333, Step.prime 317353, Step.prime 317371,
  Step.prime 317399, Step.prime 317419, Step.prime 317437, Step.prime 317459,
  Step.prime 317483, Step.prime 317503,
  Step.gap 317510 317539 158761 317522 [(45361, 317527, 3)],
  Step.prime 317539, Step.prime 317563, Step.prime 317591, Step.prime 317617,
  Step.prime 317621,
  Step.gap 317622 317651 105883 317649 [(79411, 317644, 1), (79411, 317644, 2)],
  Step.prime 317651, Step.prime 317671, Step.prime 317693, Step.prime 317717,
  Step.prime 317743, Step.prime 317771, Step.prime 317797,
  Step.gap 317798 317827 158909 317818 [(45403, 317821, 3)],
  Step.prime 317827, Step.prime 317839, Step.prime 317857,
  Step.gap 317858 317887 158941 317882 [(105953, 317859, 1)],
  Step.prime 317887, Step.prime 317903, Step.prime 317923,
  Step.gap 317928 317957 105983 317949 [(63589, 317945, 1), (63589, 317945, 3)],
  Step.prime 317957, Step.prime 317983, Step.prime 318007, Step.prime 318023,
  Step.gap 318048 318077 35339 318051 [(6361, 318050, 5), (6361, 318050, 11), (6361, 318050, 16), (6361, 318050, 22), (6361, 318050, 27), (6361, 318050, 33), (6361, 318050, 38), (6361, 318050, 44)],
  Step.prime 318077, Step.prime 318103, Step.prime 318127, Step.prime 318137,
  Step.prime 318161, Step.prime 318181, Step.prime 318209, Step.prime 318233,
  Step.prime 318259, Step.prime 318287, Step.prime 318313
]
private lemma cert_chunk10 : checkChunk 316663 chunk10 318313 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 318337, Step.prime 318349, Step.prime 318377, Step.prime 318403,
  Step.prime 318431, Step.prime 318457, Step.prime 318473,
  Step.gap 318474 318503 106163 318489 [(79621, 318484, 1), (79621, 318484, 2)],
  Step.prime 318503, Step.prime 318523,
  Step.gap 318528 318557 106181 318543 [(79633, 318532, 1), (79633, 318532, 2)],
  Step.prime 318557, Step.prime 318581, Step.prime 318601, Step.prime 318629,
  Step.prime 318653, Step.prime 318679, Step.prime 318701, Step.prime 318713,
  Step.prime 318737, Step.prime 318751,
  Step.gap 318752 318781 159389 318778 [(35419, 318771, 4)],
  Step.prime 318781, Step.prime 318809, Step.prime 318833, Step.prime 318841,
  Step.prime 318863, Step.prime 318889, Step.prime 318917, Step.prime 318919,
  Step.gap 318920 318949 159473 318946 [(106307, 318921, 1)],
  Step.prime 318949,
  Step.gap 318950 318979 106321 318963 [(63793, 318965, 1), (63793, 318965, 3)],
  Step.prime 318979, Step.prime 319001, Step.prime 319027, Step.prime 319049,
  Step.prime 319069, Step.prime 319097, Step.prime 319117, Step.prime 319133,
  Step.prime 319159, Step.prime 319183, Step.prime 319211, Step.prime 319237,
  Step.prime 319259, Step.prime 319279, Step.prime 319289, Step.prime 319313,
  Step.prime 319339, Step.prime 319357,
  Step.gap 319358 319387 159683 319366 [(106453, 319359, 1)],
  Step.prime 319387, Step.prime 319411, Step.prime 319439, Step.prime 319453,
  Step.prime 319477, Step.prime 319499, Step.prime 319519, Step.prime 319547,
  Step.prime 319567, Step.prime 319591, Step.prime 319607,
  Step.gap 319610 319639 159811 319622 [(106543, 319629, 1)],
  Step.prime 319639,
  Step.gap 319644 319673 159833 319666 [(63929, 319645, 2)],
  Step.prime 319673, Step.prime 319699, Step.prime 319727, Step.prime 319747,
  Step.prime 319763,
  Step.gap 319782 319811 21319 319785 [(16831, 319789, 1), (16831, 319789, 2), (16831, 319789, 3), (16831, 319789, 5), (16831, 319789, 6), (16831, 319789, 7), (16831, 319789, 8), (16831, 319789, 10), (16831, 319789, 11), (16831, 319789, 12), (16831, 319789, 13), (16831, 319789, 15), (16831, 319789, 16), (16831, 319789, 17)],
  Step.prime 319811, Step.prime 319831, Step.prime 319849,
  Step.gap 319854 319883 159937 319874 [(106621, 319863, 1)],
  Step.prime 319883, Step.prime 319901, Step.prime 319927, Step.prime 319937,
  Step.gap 319938 319967 159979 319958 [(106649, 319947, 1)],
  Step.prime 319967
]
private lemma cert_chunk11 : checkChunk 318313 chunk11 319967 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 319993, Step.prime 320011, Step.prime 320039, Step.prime 320063,
  Step.prime 320083, Step.prime 320107, Step.prime 320119, Step.prime 320143,
  Step.prime 320153, Step.prime 320179,
  Step.gap 320180 320209 160093 320186 [(106727, 320181, 1)],
  Step.prime 320209, Step.prime 320237, Step.prime 320239, Step.prime 320267,
  Step.prime 320293, Step.prime 320317, Step.prime 320339,
  Step.gap 320348 320377 160183 320366 [(106787, 320361, 1)],
  Step.prime 320377, Step.prime 320401, Step.prime 320417, Step.prime 320431,
  Step.prime 320449, Step.prime 320477, Step.prime 320483,
  Step.gap 320484 320513 160253 320506 [(29137, 320507, 5)],
  Step.prime 320513, Step.prime 320539, Step.prime 320563, Step.prime 320591,
  Step.prime 320611, Step.prime 320627, Step.prime 320647, Step.prime 320669,
  Step.prime 320693, Step.prime 320713, Step.prime 320741, Step.prime 320767,
  Step.prime 320791,
  Step.gap 320792 320821 160409 320818 [(106937, 320811, 1)],
  Step.prime 320821, Step.prime 320843, Step.prime 320867,
  Step.gap 320870 320899 160441 320882 [(106963, 320889, 1)],
  Step.prime 320899, Step.prime 320927, Step.prime 320953,
  Step.gap 320978 321007 106993 320979 [(4397, 320981, 24), (4397, 320981, 48)],
  Step.prime 321007, Step.prime 321031, Step.prime 321053, Step.prime 321077,
  Step.prime 321091, Step.prime 321109,
  Step.gap 321114 321143 80279 321116 [(64223, 321115, 1), (64223, 321115, 2), (64223, 321115, 3)],
  Step.prime 321143, Step.prime 321169, Step.prime 321193, Step.prime 321221,
  Step.prime 321247,
  Step.gap 321260 321289 160637 321274 [(107089, 321267, 1)],
  Step.prime 321289, Step.prime 321313, Step.prime 321341, Step.prime 321367,
  Step.prime 321383, Step.prime 321403, Step.prime 321427, Step.prime 321449,
  Step.prime 321469,
  Step.gap 321480 321509 22963 321482 [(21433, 321495, 1), (21433, 321495, 2), (21433, 321495, 3), (21433, 321495, 4), (21433, 321495, 5), (21433, 321495, 6), (21433, 321495, 7), (21433, 321495, 8), (21433, 321495, 9), (21433, 321495, 10), (21433, 321495, 11), (21433, 321495, 12), (21433, 321495, 13)],
  Step.prime 321509,
  Step.gap 321518 321547 24733 321529 [(18913, 321521, 1), (18913, 321521, 2), (18913, 321521, 3), (18913, 321521, 5), (18913, 321521, 6), (18913, 321521, 7), (18913, 321521, 9), (18913, 321521, 10), (18913, 321521, 11), (18913, 321521, 13), (18913, 321521, 14), (18913, 321521, 15)],
  Step.prime 321547, Step.prime 321571, Step.prime 321593, Step.prime 321619,
  Step.prime 321647, Step.prime 321661, Step.prime 321679, Step.prime 321707
]
private lemma cert_chunk12 : checkChunk 319967 chunk12 321707 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 321733, Step.prime 321757, Step.prime 321779, Step.prime 321799,
  Step.prime 321823, Step.prime 321851,
  Step.gap 321860 321889 160933 321866 [(64373, 321865, 2)],
  Step.prime 321889, Step.prime 321911,
  Step.gap 321918 321947 160969 321938 [(107309, 321927, 1)],
  Step.prime 321947, Step.prime 321961, Step.prime 321983, Step.prime 322009,
  Step.prime 322037, Step.prime 322057, Step.prime 322079, Step.prime 322097,
  Step.prime 322111, Step.prime 322139,
  Step.gap 322140 322169 161071 322142 [(64433, 322165, 2)],
  Step.prime 322169, Step.prime 322193, Step.prime 322213, Step.prime 322237,
  Step.prime 322261, Step.prime 322271,
  Step.gap 322290 322319 161149 322298 [(16963, 322297, 9)],
  Step.prime 322319, Step.prime 322339, Step.prime 322351,
  Step.gap 322368 322397 32237 322370 [(23027, 322378, 1), (23027, 322378, 2), (23027, 322378, 4), (23027, 322378, 5), (10399, 322369, 15), (23027, 322378, 8), (23027, 322378, 9), (23027, 322378, 11), (23027, 322378, 12)],
  Step.prime 322397, Step.prime 322417, Step.prime 322433, Step.prime 322459,
  Step.prime 322463,
  Step.gap 322472 322501 161237 322474 [(35831, 322479, 4)],
  Step.prime 322501, Step.prime 322523, Step.prime 322549, Step.prime 322573,
  Step.prime 322591, Step.prime 322613, Step.prime 322633, Step.prime 322649,
  Step.prime 322669,
  Step.gap 322680 322709 161341 322682 [(107563, 322689, 1)],
  Step.prime 322709, Step.prime 322727, Step.prime 322747, Step.prime 322771,
  Step.prime 322783, Step.prime 322807,
  Step.gap 322820 322849 161411 322822 [(107609, 322827, 1)],
  Step.prime 322849, Step.prime 322877, Step.prime 322901, Step.prime 322921,
  Step.prime 322939, Step.prime 322963, Step.prime 322969, Step.prime 322997,
  Step.prime 323009, Step.prime 323027, Step.prime 323053, Step.prime 323077,
  Step.prime 323101, Step.prime 323123, Step.prime 323149,
  Step.gap 323172 323201 14051 323173 [(2467, 323177, 5), (2467, 323177, 11), (2467, 323177, 17), (2467, 323177, 22), (2467, 323177, 28), (2467, 323177, 34), (2467, 323177, 39), (2467, 323177, 45), (2467, 323177, 51), (2467, 323177, 56), (2467, 323177, 62), (2467, 323177, 68), (2467, 323177, 74), (2467, 323177, 79), (2467, 323177, 85), (2467, 323177, 91), (2467, 323177, 96), (2467, 323177, 102), (2467, 323177, 108), (2467, 323177, 113), (2467, 323177, 119), (2467, 323177, 125)],
  Step.prime 323201, Step.prime 323207, Step.prime 323233, Step.prime 323251,
  Step.prime 323273,
  Step.gap 323286 323333 53881 323286 [(10429, 323299, 5), (10429, 323299, 10), (10429, 323299, 15), (10429, 323299, 20), (10429, 323299, 25)],
  Step.gap 323304 323333 64663 323315 [(46187, 323309, 1), (46187, 323309, 2), (46187, 323309, 4), (46187, 323309, 5)],
  Step.prime 323333, Step.prime 323359, Step.prime 323383,
  Step.gap 323384 323413 80849 323396 [(64679, 323395, 1), (64679, 323395, 2), (64679, 323395, 3)]
]
private lemma cert_chunk13 : checkChunk 321707 chunk13 323384 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 323413, Step.prime 323441, Step.prime 323467, Step.prime 323473,
  Step.gap 323478 323507 161743 323486 [(107827, 323481, 1)],
  Step.prime 323507, Step.prime 323509, Step.prime 323537, Step.prime 323549,
  Step.prime 323567, Step.prime 323591, Step.prime 323599, Step.prime 323623,
  Step.prime 323651,
  Step.gap 323670 323699 161839 323678 [(15413, 323673, 10)],
  Step.prime 323699, Step.prime 323717,
  Step.gap 323730 323759 161873 323746 [(64747, 323735, 2)],
  Step.prime 323759, Step.prime 323767, Step.prime 323789, Step.prime 323803,
  Step.prime 323819, Step.prime 323837,
  Step.gap 323850 323879 107951 323853 [(80963, 323852, 1), (80963, 323852, 2)],
  Step.prime 323879, Step.prime 323903, Step.prime 323927, Step.prime 323951,
  Step.prime 323957,
  Step.gap 323958 323987 161983 323966 [(64793, 323965, 2)],
  Step.prime 323987, Step.prime 324011, Step.prime 324031, Step.prime 324053,
  Step.prime 324073, Step.prime 324101, Step.prime 324119, Step.prime 324143,
  Step.prime 324161, Step.prime 324179, Step.prime 324199, Step.prime 324223,
  Step.prime 324251,
  Step.gap 324264 324293 108089 324267 [(64853, 324265, 1), (64853, 324265, 3)],
  Step.prime 324293, Step.prime 324319, Step.prime 324341, Step.prime 324361,
  Step.gap 324362 324391 108127 324381 [(81097, 324388, 1), (81097, 324388, 2)],
  Step.prime 324391, Step.prime 324419, Step.prime 324439, Step.prime 324451,
  Step.prime 324473, Step.prime 324497, Step.prime 324523, Step.prime 324529,
  Step.prime 324557,
  Step.gap 324558 324587 162293 324586 [(108193, 324579, 1)],
  Step.prime 324587, Step.prime 324593, Step.prime 324619, Step.prime 324647,
  Step.prime 324673, Step.prime 324697, Step.prime 324707, Step.prime 324733,
  Step.prime 324757, Step.prime 324781, Step.prime 324809, Step.prime 324811,
  Step.prime 324839, Step.prime 324847, Step.prime 324871, Step.prime 324893,
  Step.prime 324901,
  Step.gap 324902 324931 162457 324914 [(108301, 324903, 1)],
  Step.prime 324931, Step.prime 324953, Step.prime 324979, Step.prime 325001
]
private lemma cert_chunk14 : checkChunk 323384 chunk14 325000 = true := by
  decide +kernel

private theorem erdos_677_m_300000_to_324999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 300000 ≤ m) (hm_hi : m < 325000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 301703
  · exact checkChunk_sound chunk0 300000 301703 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 303257
    · exact checkChunk_sound chunk1 301703 303257 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 304933
      · exact checkChunk_sound chunk2 303257 304933 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 306661
        · exact checkChunk_sound chunk3 304933 306661 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 308291
          · exact checkChunk_sound chunk4 306661 308291 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 309929
            · exact checkChunk_sound chunk5 308291 309929 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 311533
              · exact checkChunk_sound chunk6 309929 311533 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 313178
                · exact checkChunk_sound chunk7 311533 313178 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 314903
                  · exact checkChunk_sound chunk8 313178 314903 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 316663
                    · exact checkChunk_sound chunk9 314903 316663 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 318313
                      · exact checkChunk_sound chunk10 316663 318313 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 319967
                        · exact checkChunk_sound chunk11 318313 319967 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 321707
                          · exact checkChunk_sound chunk12 319967 321707 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 323384
                            · exact checkChunk_sound chunk13 321707 323384 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 323384 325000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_300000_to_324999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
