import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [250000, 275000)` for all `29 <= k` using a 1236-step
prime-ladder and multi-witness gap certificate (1085 prime steps, 151 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 265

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 276000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 265) * (3 + 2 * 265) := by omega
    have hnodiv := noDivFrom_sound n 265 3 h (by omega) hbound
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
    decide (p2 < 276000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 276000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 276000) &&
    isPrimeFast pNext &&
    decide (p1 < 276000) && isPrimeFast p1 &&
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
  Step.prime 250027, Step.prime 250051, Step.prime 250073, Step.prime 250091,
  Step.prime 250109, Step.prime 250123, Step.prime 250147, Step.prime 250169,
  Step.gap 250170 250199 125093 250186 [(83399, 250197, 1)],
  Step.prime 250199,
  Step.gap 250224 250253 125113 250226 [(27803, 250227, 4)],
  Step.prime 250253, Step.prime 250279, Step.prime 250307,
  Step.gap 250314 250343 83443 250329 [(62581, 250324, 1), (62581, 250324, 2)],
  Step.prime 250343, Step.prime 250361,
  Step.gap 250374 250403 83459 250377 [(62597, 250388, 1), (62597, 250388, 2)],
  Step.prime 250403, Step.prime 250423, Step.prime 250451,
  Step.gap 250460 250489 125231 250462 [(50093, 250465, 2)],
  Step.prime 250489, Step.prime 250501,
  Step.gap 250514 250543 125261 250522 [(14737, 250529, 8)],
  Step.prime 250543,
  Step.gap 250554 250583 62639 250556 [(50111, 250555, 1), (50111, 250555, 2), (50111, 250555, 3)],
  Step.prime 250583,
  Step.gap 250590 250619 125303 250606 [(83537, 250611, 1)],
  Step.prime 250619, Step.prime 250643,
  Step.gap 250644 250673 125329 250658 [(83557, 250671, 1)],
  Step.prime 250673, Step.prime 250693, Step.prime 250721, Step.prime 250741,
  Step.prime 250753, Step.prime 250777, Step.prime 250799, Step.prime 250813,
  Step.prime 250841, Step.prime 250867, Step.prime 250889,
  Step.gap 250890 250919 125453 250906 [(83639, 250917, 1)],
  Step.prime 250919,
  Step.gap 250920 250949 125471 250942 [(83641, 250923, 1)],
  Step.prime 250949, Step.prime 250969, Step.prime 250993, Step.prime 251003,
  Step.gap 251004 251033 125509 251018 [(19309, 251017, 6)],
  Step.prime 251033, Step.prime 251059, Step.prime 251087, Step.prime 251099,
  Step.prime 251117, Step.prime 251143, Step.prime 251171, Step.prime 251197,
  Step.prime 251221, Step.prime 251233, Step.prime 251261, Step.prime 251287,
  Step.prime 251297, Step.prime 251323, Step.prime 251347, Step.prime 251359,
  Step.prime 251387, Step.prime 251393, Step.prime 251417, Step.prime 251443,
  Step.prime 251467, Step.prime 251491, Step.prime 251519, Step.prime 251543,
  Step.prime 251567,
  Step.gap 251580 251609 125791 251582 [(22871, 251581, 5)],
  Step.prime 251609, Step.prime 251623, Step.prime 251639, Step.prime 251663,
  Step.prime 251677, Step.prime 251701
]
private lemma cert_chunk0 : checkChunk 250000 chunk0 251701 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 251707,
  Step.gap 251708 251737 125863 251726 [(83911, 251733, 1)],
  Step.prime 251737, Step.prime 251761, Step.prime 251789, Step.prime 251809,
  Step.prime 251833, Step.prime 251861, Step.prime 251887, Step.prime 251903,
  Step.prime 251917, Step.prime 251941, Step.prime 251969, Step.prime 251983,
  Step.prime 252001, Step.prime 252029, Step.prime 252037,
  Step.gap 252050 252079 126031 252062 [(84017, 252051, 1)],
  Step.prime 252079, Step.prime 252101,
  Step.gap 252110 252139 63031 252124 [(50423, 252115, 1), (50423, 252115, 2), (50423, 252115, 3)],
  Step.prime 252139, Step.prime 252163, Step.prime 252181, Step.prime 252209,
  Step.prime 252233, Step.prime 252253, Step.prime 252277, Step.prime 252293,
  Step.prime 252319, Step.prime 252341, Step.prime 252359, Step.prime 252383,
  Step.prime 252409, Step.prime 252431, Step.prime 252457, Step.prime 252481,
  Step.prime 252509, Step.prime 252533, Step.prime 252559, Step.prime 252583,
  Step.prime 252611, Step.prime 252617, Step.prime 252641, Step.prime 252667,
  Step.prime 252691, Step.prime 252713, Step.prime 252737, Step.prime 252761,
  Step.prime 252779,
  Step.gap 252788 252817 126397 252794 [(84263, 252789, 1)],
  Step.prime 252817, Step.prime 252829,
  Step.gap 252840 252869 126421 252842 [(8719, 252851, 14)],
  Step.prime 252869, Step.prime 252893, Step.prime 252919, Step.prime 252937,
  Step.prime 252949, Step.prime 252971, Step.prime 252983, Step.prime 253003,
  Step.prime 253013,
  Step.gap 253020 253049 126517 253034 [(84347, 253041, 1)],
  Step.prime 253049, Step.prime 253063, Step.prime 253081, Step.prime 253109,
  Step.prime 253133, Step.prime 253159,
  Step.gap 253186 253229 23017 253187 [(1783, 253186, 12), (1783, 253186, 25), (1783, 253186, 38), (1783, 253186, 51), (1783, 253186, 64), (1783, 253186, 77), (1783, 253186, 90), (1783, 253186, 103), (1783, 253186, 116), (1783, 253186, 129)],
  Step.gap 253200 253229 126601 253202 [(84401, 253203, 1)],
  Step.prime 253229, Step.prime 253247, Step.prime 253273,
  Step.gap 253278 253307 126641 253282 [(84431, 253293, 1)],
  Step.prime 253307, Step.prime 253321, Step.prime 253349, Step.prime 253369,
  Step.prime 253387,
  Step.gap 253388 253417 126703 253406 [(84467, 253401, 1)],
  Step.prime 253417
]
private lemma cert_chunk1 : checkChunk 251701 chunk1 253417 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 253439, Step.prime 253447, Step.prime 253469, Step.prime 253493,
  Step.prime 253507, Step.prime 253531, Step.prime 253553, Step.prime 253573,
  Step.prime 253601, Step.prime 253613, Step.prime 253639, Step.prime 253661,
  Step.prime 253681, Step.prime 253703, Step.prime 253717, Step.prime 253741,
  Step.prime 253769, Step.prime 253789, Step.prime 253811, Step.prime 253823,
  Step.gap 253824 253853 126923 253846 [(50767, 253835, 2)],
  Step.prime 253853, Step.prime 253879, Step.prime 253907, Step.prime 253919,
  Step.prime 253937, Step.prime 253951, Step.prime 253969, Step.prime 253993,
  Step.prime 254021, Step.prime 254047, Step.prime 254071, Step.prime 254083,
  Step.gap 254090 254119 127051 254102 [(84701, 254103, 1)],
  Step.prime 254119, Step.prime 254147, Step.prime 254161, Step.prime 254179,
  Step.prime 254207, Step.prime 254213,
  Step.gap 254220 254249 63559 254236 [(42373, 254238, 1), (36319, 254233, 3), (42373, 254238, 4)],
  Step.prime 254249, Step.prime 254257, Step.prime 254281, Step.prime 254299,
  Step.gap 254300 254329 127163 254326 [(11057, 254311, 11)],
  Step.prime 254329,
  Step.gap 254340 254369 63589 254356 [(42391, 254346, 1), (11059, 254357, 11), (42391, 254346, 4)],
  Step.prime 254369, Step.prime 254389, Step.prime 254413, Step.prime 254437,
  Step.prime 254461, Step.prime 254489, Step.prime 254491, Step.prime 254519,
  Step.prime 254537, Step.prime 254557,
  Step.gap 254564 254593 127291 254582 [(84859, 254577, 1)],
  Step.prime 254593,
  Step.gap 254594 254623 127301 254602 [(84871, 254613, 1)],
  Step.prime 254623, Step.prime 254647, Step.prime 254663,
  Step.gap 254670 254699 127343 254686 [(36383, 254681, 3)],
  Step.prime 254699, Step.prime 254713, Step.prime 254741, Step.prime 254753,
  Step.prime 254777, Step.prime 254803, Step.prime 254831, Step.prime 254857,
  Step.prime 254879, Step.prime 254899, Step.prime 254927, Step.prime 254941,
  Step.prime 254963, Step.prime 254987, Step.prime 255007, Step.prime 255023,
  Step.prime 255049, Step.prime 255077
]
private lemma cert_chunk2 : checkChunk 253417 chunk2 255077 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 255097, Step.prime 255121, Step.prime 255149, Step.prime 255173,
  Step.prime 255197, Step.prime 255217, Step.prime 255239, Step.prime 255259,
  Step.gap 255284 255313 127643 255286 [(8803, 255287, 14)],
  Step.prime 255313, Step.prime 255329, Step.prime 255349, Step.prime 255371,
  Step.prime 255383,
  Step.gap 255384 255413 127703 255406 [(85133, 255399, 1)],
  Step.prime 255413, Step.prime 255419, Step.prime 255443, Step.prime 255469,
  Step.prime 255487, Step.prime 255511, Step.prime 255523, Step.prime 255551,
  Step.prime 255571, Step.prime 255589, Step.prime 255617, Step.prime 255641,
  Step.prime 255667, Step.prime 255679,
  Step.gap 255680 255709 127849 255698 [(85229, 255687, 1)],
  Step.prime 255709, Step.prime 255733, Step.prime 255757, Step.prime 255767,
  Step.gap 255774 255803 85259 255777 [(63949, 255796, 1), (63949, 255796, 2)],
  Step.prime 255803,
  Step.gap 255810 255839 127913 255826 [(7309, 255815, 17)],
  Step.prime 255839, Step.prime 255859, Step.prime 255887, Step.prime 255907,
  Step.prime 255923, Step.prime 255947, Step.prime 255973, Step.prime 255989,
  Step.gap 255990 256019 127997 255994 [(85333, 255999, 1)],
  Step.prime 256019, Step.prime 256033, Step.prime 256057, Step.prime 256079,
  Step.prime 256093, Step.prime 256121, Step.prime 256147, Step.prime 256169,
  Step.prime 256189, Step.prime 256211, Step.prime 256219,
  Step.gap 256241 256279 15073 256241 [(6101, 256242, 2), (6101, 256242, 4), (6101, 256242, 7), (6101, 256242, 9), (6101, 256242, 12), (6101, 256242, 14), (6101, 256242, 17), (6101, 256242, 19), (6101, 256242, 22), (6101, 256242, 24), (6101, 256242, 27), (6101, 256242, 29), (6101, 256242, 32), (6101, 256242, 34), (6101, 256242, 37), (6101, 256242, 39)],
  Step.gap 256250 256279 64067 256268 [(42709, 256254, 1), (23297, 256267, 5), (42709, 256254, 4)],
  Step.prime 256279, Step.prime 256307, Step.prime 256313, Step.prime 256337,
  Step.prime 256363, Step.prime 256391, Step.prime 256393,
  Step.gap 256394 256423 128203 256406 [(85469, 256407, 1)],
  Step.prime 256423, Step.prime 256441, Step.prime 256469, Step.prime 256493,
  Step.prime 256517, Step.prime 256541, Step.prime 256567, Step.prime 256589,
  Step.prime 256609,
  Step.gap 256610 256639 128311 256622 [(28513, 256617, 4)],
  Step.prime 256639, Step.prime 256661, Step.prime 256687, Step.prime 256699,
  Step.prime 256723,
  Step.gap 256728 256757 85577 256731 [(64187, 256748, 1), (64187, 256748, 2)]
]
private lemma cert_chunk3 : checkChunk 255077 chunk3 256728 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 256757, Step.prime 256771, Step.prime 256799, Step.prime 256813,
  Step.prime 256831,
  Step.gap 256844 256873 85619 256857 [(9173, 256844, 9), (9173, 256844, 18)],
  Step.prime 256873, Step.prime 256901, Step.prime 256903, Step.prime 256931,
  Step.prime 256957, Step.prime 256981, Step.prime 257003, Step.prime 257017,
  Step.gap 257024 257053 128521 257042 [(51407, 257035, 2)],
  Step.prime 257053, Step.prime 257077, Step.prime 257099, Step.prime 257123,
  Step.prime 257141, Step.prime 257161, Step.prime 257189,
  Step.gap 257190 257219 128603 257206 [(85733, 257199, 1)],
  Step.prime 257219, Step.prime 257239, Step.prime 257263, Step.prime 257287,
  Step.prime 257311, Step.prime 257339, Step.prime 257353, Step.prime 257381,
  Step.prime 257407,
  Step.gap 257408 257437 128717 257434 [(51487, 257435, 2)],
  Step.prime 257437, Step.prime 257459, Step.prime 257473, Step.prime 257501,
  Step.prime 257519, Step.prime 257539, Step.prime 257561,
  Step.gap 257562 257591 51517 257585 [(42929, 257574, 1), (42929, 257574, 2), (42929, 257574, 3), (42929, 257574, 4)],
  Step.prime 257591, Step.prime 257611, Step.prime 257639, Step.prime 257657,
  Step.prime 257671, Step.prime 257689, Step.prime 257717, Step.prime 257731,
  Step.gap 257754 257783 128879 257758 [(51551, 257755, 2)],
  Step.prime 257783, Step.prime 257797,
  Step.gap 257808 257837 64453 257812 [(51563, 257815, 1), (51563, 257815, 2), (51563, 257815, 3)],
  Step.prime 257837, Step.prime 257863, Step.prime 257879, Step.prime 257903,
  Step.prime 257921, Step.prime 257947, Step.prime 257953, Step.prime 257981,
  Step.prime 257993, Step.prime 258019, Step.prime 258031,
  Step.gap 258032 258061 129023 258046 [(86017, 258051, 1)],
  Step.prime 258061, Step.prime 258067,
  Step.gap 258072 258101 129037 258074 [(86029, 258087, 1)],
  Step.prime 258101, Step.prime 258127, Step.prime 258143, Step.prime 258161,
  Step.prime 258173, Step.prime 258197, Step.prime 258211, Step.prime 258233,
  Step.prime 258253, Step.prime 258277, Step.prime 258299, Step.prime 258319,
  Step.prime 258337, Step.prime 258353, Step.prime 258373
]
private lemma cert_chunk4 : checkChunk 256728 chunk4 258373 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 258389, Step.prime 258413, Step.prime 258437, Step.prime 258449,
  Step.prime 258469, Step.prime 258491, Step.prime 258499, Step.prime 258527,
  Step.prime 258551, Step.prime 258569, Step.prime 258581, Step.prime 258607,
  Step.prime 258631, Step.prime 258659, Step.prime 258677, Step.prime 258703,
  Step.prime 258721, Step.prime 258743, Step.prime 258763, Step.prime 258787,
  Step.prime 258809, Step.prime 258827, Step.prime 258847, Step.prime 258871,
  Step.prime 258887,
  Step.gap 258888 258917 129457 258914 [(86297, 258891, 1)],
  Step.prime 258917, Step.prime 258919,
  Step.gap 258920 258949 129469 258938 [(86311, 258933, 1)],
  Step.prime 258949, Step.prime 258977, Step.prime 259001, Step.prime 259019,
  Step.prime 259033,
  Step.gap 259061 259099 43177 259062 [(2141, 259061, 20), (2141, 259061, 40), (2141, 259061, 60), (2141, 259061, 80), (2141, 259061, 100)],
  Step.gap 259070 259099 129539 259078 [(86357, 259071, 1)],
  Step.prime 259099, Step.prime 259123, Step.prime 259151, Step.prime 259177,
  Step.prime 259201, Step.prime 259229,
  Step.gap 259242 259271 129629 259258 [(8363, 259253, 15)],
  Step.prime 259271, Step.prime 259277,
  Step.gap 259280 259309 129643 259286 [(51859, 259295, 2)],
  Step.prime 259309, Step.prime 259321, Step.prime 259339,
  Step.gap 259350 259379 86453 259359 [(51871, 259355, 1), (51871, 259355, 3)],
  Step.prime 259379, Step.prime 259397, Step.prime 259421, Step.prime 259429,
  Step.prime 259453, Step.prime 259459,
  Step.gap 259470 259499 129737 259474 [(86491, 259473, 1)],
  Step.prime 259499, Step.prime 259517, Step.prime 259537, Step.prime 259547,
  Step.gap 259548 259577 64891 259564 [(51913, 259565, 1), (51913, 259565, 2), (51913, 259565, 3)],
  Step.prime 259577, Step.prime 259603, Step.prime 259631, Step.prime 259657,
  Step.prime 259681, Step.prime 259697, Step.prime 259723, Step.prime 259751,
  Step.prime 259771, Step.prime 259783, Step.prime 259801, Step.prime 259829,
  Step.prime 259841, Step.prime 259867,
  Step.gap 259878 259907 86629 259887 [(51977, 259885, 1), (51977, 259885, 3)],
  Step.prime 259907, Step.prime 259933, Step.prime 259949, Step.prime 259967,
  Step.prime 259993, Step.prime 260017
]
private lemma cert_chunk5 : checkChunk 258373 chunk5 260017 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 260023, Step.prime 260047,
  Step.gap 260052 260081 130027 260054 [(86689, 260067, 1)],
  Step.prime 260081, Step.prime 260089, Step.prime 260111, Step.prime 260137,
  Step.gap 260142 260171 130079 260158 [(86719, 260157, 1)],
  Step.prime 260171, Step.prime 260191, Step.prime 260213, Step.prime 260231,
  Step.gap 260234 260263 130127 260254 [(86753, 260259, 1)],
  Step.prime 260263, Step.prime 260269,
  Step.gap 260288 260317 130147 260294 [(28921, 260289, 4)],
  Step.prime 260317, Step.prime 260339, Step.prime 260363, Step.prime 260387,
  Step.prime 260413, Step.prime 260441, Step.prime 260467, Step.prime 260489,
  Step.gap 260498 260527 130259 260518 [(86837, 260511, 1)],
  Step.prime 260527, Step.prime 260551, Step.prime 260573, Step.prime 260587,
  Step.prime 260609, Step.prime 260629, Step.prime 260651, Step.prime 260677,
  Step.gap 260684 260713 130349 260698 [(37243, 260701, 3)],
  Step.prime 260713, Step.prime 260723, Step.prime 260747, Step.prime 260773,
  Step.prime 260791, Step.prime 260809,
  Step.gap 260820 260849 130411 260822 [(17389, 260835, 7)],
  Step.prime 260849, Step.prime 260873, Step.prime 260893, Step.prime 260921,
  Step.prime 260941, Step.prime 260969, Step.prime 260987, Step.prime 261013,
  Step.prime 261031, Step.prime 261059, Step.prime 261077, Step.prime 261101,
  Step.prime 261127,
  Step.gap 261138 261167 87049 261147 [(65287, 261148, 1), (65287, 261148, 2)],
  Step.prime 261167, Step.prime 261169,
  Step.gap 261192 261223 10883 261192 [(5023, 261196, 2), (5023, 261196, 4), (5023, 261196, 6), (5023, 261196, 8), (5023, 261196, 10), (1789, 261194, 36), (5023, 261196, 15), (5023, 261196, 17), (5023, 261196, 19), (5023, 261196, 21), (5023, 261196, 23), (1753, 261197, 74), (5023, 261196, 28), (5023, 261196, 30), (5023, 261196, 32), (5023, 261196, 34), (5023, 261196, 36), (1789, 261194, 109), (5023, 261196, 41), (5023, 261196, 43), (5023, 261196, 45), (5023, 261196, 47), (5023, 261196, 49)],
  Step.gap 261194 261223 87071 261213 [(23747, 261217, 3), (23747, 261217, 7)],
  Step.prime 261223, Step.prime 261251, Step.prime 261271, Step.prime 261281,
  Step.prime 261301, Step.prime 261329, Step.prime 261353, Step.prime 261379,
  Step.prime 261407, Step.prime 261433, Step.prime 261451, Step.prime 261467,
  Step.gap 261480 261509 65371 261484 [(11369, 261487, 5), (11369, 261487, 11), (11369, 261487, 17)],
  Step.prime 261509, Step.prime 261529, Step.prime 261557, Step.prime 261581,
  Step.prime 261601, Step.prime 261619, Step.prime 261643,
  Step.gap 261644 261673 130829 261658 [(87223, 261669, 1)],
  Step.prime 261673, Step.prime 261697, Step.prime 261721
]
private lemma cert_chunk6 : checkChunk 260017 chunk6 261721 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 261739, Step.prime 261761, Step.prime 261787, Step.prime 261799,
  Step.prime 261823, Step.prime 261847,
  Step.gap 261852 261881 130927 261854 [(37409, 261863, 3)],
  Step.prime 261881, Step.prime 261887,
  Step.gap 261888 261917 130957 261914 [(87299, 261897, 1)],
  Step.prime 261917,
  Step.gap 261930 261959 130973 261946 [(87313, 261939, 1)],
  Step.prime 261959, Step.prime 261983, Step.prime 262007, Step.prime 262027,
  Step.prime 262051, Step.prime 262079, Step.prime 262103, Step.prime 262127,
  Step.prime 262153,
  Step.gap 262158 262187 65543 262172 [(52433, 262165, 1), (52433, 262165, 2), (52433, 262165, 3)],
  Step.prime 262187, Step.prime 262193, Step.prime 262217, Step.prime 262237,
  Step.prime 262261, Step.prime 262271,
  Step.gap 262274 262303 131149 262298 [(87433, 262299, 1)],
  Step.prime 262303, Step.prime 262331, Step.prime 262351, Step.prime 262369,
  Step.prime 262391, Step.prime 262411, Step.prime 262433, Step.prime 262459,
  Step.prime 262469, Step.prime 262489, Step.prime 262513, Step.prime 262541,
  Step.prime 262567, Step.prime 262583, Step.prime 262597, Step.prime 262621,
  Step.prime 262649, Step.prime 262657, Step.prime 262681, Step.prime 262709,
  Step.prime 262733, Step.prime 262747,
  Step.gap 262752 262781 131381 262762 [(87589, 262767, 1)],
  Step.prime 262781, Step.prime 262807, Step.prime 262819,
  Step.gap 262824 262853 131413 262826 [(87613, 262839, 1)],
  Step.prime 262853, Step.prime 262877, Step.prime 262901, Step.prime 262909,
  Step.prime 262937, Step.prime 262957, Step.prime 262981, Step.prime 263009,
  Step.prime 263023, Step.prime 263047, Step.prime 263071, Step.prime 263089,
  Step.prime 263111, Step.prime 263129,
  Step.gap 263138 263167 87719 263157 [(65789, 263156, 1), (65789, 263156, 2)],
  Step.prime 263167, Step.prime 263191, Step.prime 263213, Step.prime 263239,
  Step.prime 263267, Step.prime 263293, Step.prime 263303, Step.prime 263323,
  Step.gap 263340 263369 131671 263342 [(2213, 263347, 59)],
  Step.prime 263369, Step.prime 263387, Step.prime 263411
]
private lemma cert_chunk7 : checkChunk 261721 chunk7 263411 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 263437, Step.prime 263443,
  Step.gap 263460 263489 131731 263462 [(2833, 263469, 46)],
  Step.prime 263489, Step.prime 263513, Step.prime 263537, Step.prime 263561,
  Step.prime 263573, Step.prime 263597, Step.prime 263621, Step.prime 263647,
  Step.prime 263657, Step.prime 263677,
  Step.gap 263694 263723 131849 263698 [(13879, 263701, 9)],
  Step.prime 263723, Step.prime 263737, Step.prime 263761,
  Step.gap 263774 263803 131893 263786 [(52757, 263785, 2)],
  Step.prime 263803, Step.prime 263827, Step.prime 263849, Step.prime 263869,
  Step.prime 263881, Step.prime 263909, Step.prime 263933, Step.prime 263957,
  Step.prime 263983, Step.prime 264007, Step.prime 264031, Step.prime 264059,
  Step.prime 264083, Step.prime 264101, Step.prime 264127, Step.prime 264139,
  Step.prime 264167, Step.prime 264179,
  Step.gap 264182 264211 132103 264206 [(88069, 264207, 1)],
  Step.prime 264211, Step.prime 264221,
  Step.gap 264234 264263 88079 264237 [(12011, 264242, 7), (12011, 264242, 14)],
  Step.prime 264263, Step.prime 264289, Step.prime 264301, Step.prime 264323,
  Step.prime 264349, Step.prime 264371, Step.prime 264391, Step.prime 264403,
  Step.gap 264408 264437 66107 264428 [(52883, 264415, 1), (52883, 264415, 2), (52883, 264415, 3)],
  Step.prime 264437, Step.prime 264463, Step.prime 264487,
  Step.gap 264498 264527 132257 264514 [(88169, 264507, 1)],
  Step.prime 264527, Step.prime 264553, Step.prime 264581, Step.prime 264601,
  Step.prime 264619, Step.prime 264643, Step.prime 264659,
  Step.gap 264668 264697 88223 264669 [(66169, 264676, 1), (66169, 264676, 2)],
  Step.prime 264697,
  Step.gap 264702 264731 132361 264722 [(88241, 264723, 1)],
  Step.prime 264731, Step.prime 264757, Step.prime 264779, Step.prime 264793,
  Step.prime 264811, Step.prime 264839,
  Step.gap 264842 264871 132421 264842 [(88289, 264867, 1)],
  Step.prime 264871, Step.prime 264899, Step.prime 264919, Step.prime 264931,
  Step.prime 264959, Step.prime 264977, Step.prime 265003, Step.prime 265021,
  Step.prime 265037,
  Step.gap 265050 265079 132533 265066 [(20389, 265057, 6)],
  Step.prime 265079, Step.prime 265093, Step.prime 265117
]
private lemma cert_chunk8 : checkChunk 263411 chunk8 265117 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 265141, Step.prime 265169, Step.prime 265193, Step.prime 265207,
  Step.prime 265231, Step.prime 265249, Step.prime 265277,
  Step.gap 265284 265313 132647 265294 [(20407, 265291, 6)],
  Step.prime 265313, Step.prime 265339,
  Step.gap 265352 265381 132679 265358 [(5897, 265365, 22)],
  Step.prime 265381, Step.prime 265403, Step.prime 265427, Step.prime 265451,
  Step.prime 265471, Step.prime 265493, Step.prime 265513, Step.prime 265541,
  Step.prime 265567, Step.prime 265579, Step.prime 265607, Step.prime 265621,
  Step.gap 265648 265703 16603 265648 [(1259, 265649, 13), (1259, 265649, 26), (1259, 265649, 39), (1259, 265649, 52), (211, 265649, 393), (1259, 265649, 79), (1259, 265649, 92), (1259, 265649, 105), (1259, 265649, 118), (1259, 265649, 131), (211, 265649, 865), (1259, 265649, 158), (1259, 265649, 171), (1259, 265649, 184), (1259, 265649, 197)],
  Step.gap 265674 265703 44279 265674 [(10627, 265675, 4), (10627, 265675, 8), (10627, 265675, 12), (10627, 265675, 16), (10627, 265675, 20)],
  Step.prime 265703, Step.prime 265729, Step.prime 265757, Step.prime 265781,
  Step.prime 265807, Step.prime 265831, Step.prime 265847, Step.prime 265873,
  Step.prime 265891,
  Step.gap 265892 265921 132953 265906 [(37987, 265909, 3)],
  Step.prime 265921,
  Step.gap 265928 265957 132971 265942 [(88643, 265929, 1)],
  Step.prime 265957, Step.prime 265961, Step.prime 265987, Step.prime 266009,
  Step.prime 266029, Step.prime 266053, Step.prime 266081, Step.prime 266099,
  Step.prime 266117, Step.prime 266137, Step.prime 266159, Step.prime 266183,
  Step.gap 266192 266221 133103 266206 [(53239, 266195, 2)],
  Step.prime 266221, Step.prime 266239, Step.prime 266261, Step.prime 266281,
  Step.prime 266297,
  Step.gap 266304 266333 133157 266314 [(88771, 266313, 1)],
  Step.prime 266333, Step.prime 266359, Step.prime 266381, Step.prime 266401,
  Step.prime 266417,
  Step.gap 266418 266447 133213 266426 [(88813, 266439, 1)],
  Step.prime 266447, Step.prime 266449, Step.prime 266477, Step.prime 266491,
  Step.gap 266492 266521 133253 266506 [(53299, 266495, 2)],
  Step.prime 266521, Step.prime 266549,
  Step.gap 266558 266587 133283 266566 [(88853, 266559, 1)],
  Step.prime 266587, Step.prime 266603,
  Step.gap 266604 266633 133303 266606 [(88873, 266619, 1)],
  Step.prime 266633, Step.prime 266647, Step.prime 266671, Step.prime 266689,
  Step.prime 266711, Step.prime 266719,
  Step.gap 266730 266759 66683 266732 [(17783, 266745, 3), (17783, 266745, 7), (17783, 266745, 11)],
  Step.prime 266759, Step.prime 266767,
  Step.gap 266768 266797 133391 266782 [(53359, 266795, 2)]
]
private lemma cert_chunk9 : checkChunk 265117 chunk9 266768 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 266797, Step.prime 266821, Step.prime 266839, Step.prime 266867,
  Step.prime 266891, Step.prime 266909, Step.prime 266933, Step.prime 266957,
  Step.prime 266983, Step.prime 266999, Step.prime 267017, Step.prime 267037,
  Step.prime 267049,
  Step.gap 267068 267097 38153 267071 [(8093, 267069, 4), (8093, 267069, 9), (8093, 267069, 14), (8093, 267069, 18), (8093, 267069, 23), (8093, 267069, 28)],
  Step.prime 267097,
  Step.gap 267102 267131 133559 267118 [(89041, 267123, 1)],
  Step.prime 267131, Step.prime 267143, Step.prime 267167, Step.prime 267193,
  Step.prime 267217, Step.prime 267233, Step.prime 267259, Step.prime 267277,
  Step.prime 267301, Step.prime 267317, Step.prime 267341, Step.prime 267353,
  Step.prime 267373, Step.prime 267401, Step.prime 267419, Step.prime 267439,
  Step.prime 267451, Step.prime 267479, Step.prime 267497, Step.prime 267523,
  Step.prime 267551, Step.prime 267569, Step.prime 267593, Step.prime 267613,
  Step.prime 267637, Step.prime 267661, Step.prime 267679,
  Step.gap 267684 267713 133853 267706 [(89231, 267693, 1)],
  Step.prime 267713, Step.prime 267739, Step.prime 267763, Step.prime 267791,
  Step.prime 267811, Step.prime 267833, Step.prime 267857, Step.prime 267877,
  Step.prime 267901, Step.prime 267929, Step.prime 267941, Step.prime 267961,
  Step.gap 267974 268003 133993 267986 [(89329, 267987, 1)],
  Step.prime 268003, Step.prime 268013,
  Step.gap 268014 268043 33503 268024 [(15767, 268039, 2), (15767, 268039, 4), (15767, 268039, 6), (15767, 268039, 8), (15767, 268039, 10), (15767, 268039, 12), (15767, 268039, 14)],
  Step.prime 268043, Step.prime 268069, Step.prime 268091,
  Step.gap 268094 268123 134059 268118 [(89371, 268113, 1)],
  Step.prime 268123, Step.prime 268133, Step.prime 268153, Step.prime 268171,
  Step.prime 268199, Step.prime 268211, Step.prime 268237, Step.prime 268253,
  Step.prime 268271, Step.prime 268297,
  Step.gap 268314 268343 134161 268322 [(10733, 268325, 12)],
  Step.prime 268343,
  Step.gap 268370 268403 29819 268371 [(571, 268370, 52), (571, 268370, 104), (571, 268370, 156), (571, 268370, 208), (571, 268370, 261), (571, 268370, 313), (571, 268370, 365), (571, 268370, 417)],
  Step.gap 268374 268403 134191 268382 [(89459, 268377, 1)],
  Step.prime 268403,
  Step.gap 268410 268439 134213 268426 [(89477, 268431, 1)],
  Step.prime 268439, Step.prime 268459, Step.prime 268487
]
private lemma cert_chunk10 : checkChunk 266768 chunk10 268487 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 268507, Step.prime 268531, Step.prime 268547, Step.prime 268573,
  Step.gap 268578 268607 134293 268586 [(89533, 268599, 1)],
  Step.prime 268607, Step.prime 268613, Step.prime 268637, Step.prime 268661,
  Step.gap 268664 268693 134341 268682 [(89563, 268689, 1)],
  Step.prime 268693, Step.prime 268721, Step.prime 268747, Step.prime 268771,
  Step.prime 268789, Step.prime 268817, Step.prime 268843, Step.prime 268861,
  Step.prime 268883, Step.prime 268909, Step.prime 268937,
  Step.gap 268940 268969 134471 268942 [(89653, 268959, 1)],
  Step.prime 268969, Step.prime 268997, Step.prime 269023, Step.prime 269041,
  Step.prime 269069, Step.prime 269089, Step.prime 269117, Step.prime 269141,
  Step.prime 269167, Step.prime 269189, Step.prime 269209, Step.prime 269237,
  Step.prime 269257, Step.prime 269281,
  Step.gap 269288 269317 89767 269301 [(53861, 269305, 1), (53861, 269305, 3)],
  Step.prime 269317, Step.prime 269341, Step.prime 269351, Step.prime 269377,
  Step.prime 269393, Step.prime 269419, Step.prime 269441, Step.prime 269461,
  Step.prime 269473,
  Step.gap 269484 269513 89833 269499 [(53899, 269495, 1), (53899, 269495, 3)],
  Step.prime 269513, Step.prime 269539, Step.prime 269561, Step.prime 269579,
  Step.prime 269597, Step.prime 269623, Step.prime 269651, Step.prime 269663,
  Step.prime 269683, Step.prime 269701, Step.prime 269723, Step.prime 269749,
  Step.prime 269761, Step.prime 269783, Step.prime 269791,
  Step.gap 269818 269851 134909 269818 [(1291, 269819, 104)],
  Step.gap 269822 269851 134923 269846 [(29983, 269847, 4)],
  Step.prime 269851, Step.prime 269879, Step.prime 269897, Step.prime 269923,
  Step.prime 269947, Step.prime 269953, Step.prime 269981, Step.prime 270001,
  Step.prime 270029, Step.prime 270037, Step.prime 270059, Step.prime 270073,
  Step.prime 270097, Step.prime 270121, Step.prime 270143, Step.prime 270167,
  Step.prime 270191, Step.prime 270217, Step.prime 270241
]
private lemma cert_chunk11 : checkChunk 268487 chunk11 270241 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 270269, Step.prime 270287, Step.prime 270311, Step.prime 270337,
  Step.prime 270343, Step.prime 270371, Step.prime 270379, Step.prime 270407,
  Step.prime 270421, Step.prime 270443, Step.prime 270463,
  Step.gap 270464 270493 135241 270482 [(90163, 270489, 1)],
  Step.prime 270493, Step.prime 270509, Step.prime 270527, Step.prime 270553,
  Step.prime 270577, Step.prime 270601, Step.prime 270619, Step.prime 270631,
  Step.prime 270659, Step.prime 270679, Step.prime 270701, Step.prime 270719,
  Step.prime 270737, Step.prime 270763, Step.prime 270791, Step.prime 270799,
  Step.prime 270821, Step.prime 270841, Step.prime 270859,
  Step.gap 270870 270899 30097 270873 [(22573, 270876, 1), (22573, 270876, 2), (11777, 270871, 7), (22573, 270876, 5), (22573, 270876, 6), (11777, 270871, 15), (22573, 270876, 9), (22573, 270876, 10)],
  Step.prime 270899, Step.prime 270923, Step.prime 270937, Step.prime 270961,
  Step.prime 270973,
  Step.gap 270974 271003 135497 270994 [(38713, 270991, 3)],
  Step.prime 271003, Step.prime 271027, Step.prime 271043, Step.prime 271067,
  Step.prime 271079, Step.prime 271097, Step.prime 271109, Step.prime 271129,
  Step.gap 271134 271163 135571 271142 [(90379, 271137, 1)],
  Step.prime 271163, Step.prime 271181,
  Step.gap 271182 271211 135601 271202 [(90403, 271209, 1)],
  Step.prime 271211, Step.prime 271231, Step.prime 271253, Step.prime 271279,
  Step.prime 271289,
  Step.gap 271304 271333 90439 271317 [(67829, 271316, 1), (67829, 271316, 2)],
  Step.prime 271333, Step.prime 271357, Step.prime 271367, Step.prime 271393,
  Step.prime 271409, Step.prime 271429, Step.prime 271451, Step.prime 271471,
  Step.prime 271499, Step.prime 271517,
  Step.gap 271520 271549 90511 271533 [(67883, 271532, 1), (67883, 271532, 2)],
  Step.prime 271549, Step.prime 271573, Step.prime 271597, Step.prime 271619,
  Step.prime 271639, Step.prime 271657,
  Step.gap 271664 271693 135841 271682 [(30187, 271683, 4)],
  Step.prime 271693, Step.prime 271703, Step.prime 271729, Step.prime 271753,
  Step.prime 271771, Step.prime 271787, Step.prime 271811, Step.prime 271829,
  Step.prime 271853
]
private lemma cert_chunk12 : checkChunk 270241 chunk12 271853 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 271879, Step.prime 271903, Step.prime 271927, Step.prime 271939,
  Step.prime 271967, Step.prime 271981, Step.prime 272009, Step.prime 272029,
  Step.prime 272053, Step.prime 272059,
  Step.gap 272064 272093 136043 272086 [(54413, 272065, 2)],
  Step.prime 272093,
  Step.gap 272102 272131 136057 272114 [(90703, 272109, 1)],
  Step.prime 272131, Step.prime 272141,
  Step.gap 272142 272171 68041 272164 [(45361, 272166, 1), (30241, 272169, 4), (45361, 272166, 4)],
  Step.prime 272171, Step.prime 272191, Step.prime 272203, Step.prime 272231,
  Step.prime 272257, Step.prime 272269, Step.prime 272287, Step.prime 272299,
  Step.prime 272317, Step.prime 272341, Step.prime 272369, Step.prime 272383,
  Step.prime 272411, Step.prime 272423, Step.prime 272449, Step.prime 272477,
  Step.gap 272478 272507 136247 272494 [(90833, 272499, 1)],
  Step.prime 272507, Step.prime 272533, Step.prime 272549, Step.prime 272567,
  Step.prime 272581, Step.prime 272603, Step.prime 272621,
  Step.gap 272622 272651 136319 272638 [(30293, 272637, 4)],
  Step.prime 272651, Step.prime 272659, Step.prime 272683, Step.prime 272693,
  Step.prime 272719, Step.prime 272737, Step.prime 272761, Step.prime 272777,
  Step.gap 272778 272807 136403 272806 [(90931, 272793, 1)],
  Step.prime 272807, Step.prime 272813,
  Step.gap 272834 272863 136421 272842 [(90947, 272841, 1)],
  Step.prime 272863, Step.prime 272887, Step.prime 272911, Step.prime 272933,
  Step.prime 272959, Step.prime 272983, Step.prime 273001, Step.prime 273029,
  Step.prime 273047, Step.prime 273073, Step.prime 273083, Step.prime 273107,
  Step.prime 273131, Step.prime 273157, Step.prime 273181, Step.prime 273193,
  Step.gap 273204 273233 136607 273214 [(21017, 273221, 6)],
  Step.prime 273233, Step.prime 273253, Step.prime 273281, Step.prime 273289,
  Step.prime 273313, Step.prime 273323, Step.prime 273349, Step.prime 273367,
  Step.gap 273395 273433 54679 273395 [(22783, 273396, 2), (22783, 273396, 4), (22783, 273396, 7), (22783, 273396, 9)],
  Step.gap 273404 273433 136711 273422 [(91141, 273423, 1)],
  Step.prime 273433, Step.prime 273457, Step.prime 273473
]
private lemma cert_chunk13 : checkChunk 271853 chunk13 273473 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.gap 273474 273503 136751 273502 [(91163, 273489, 1)],
  Step.prime 273503, Step.prime 273527, Step.prime 273551, Step.prime 273569,
  Step.gap 273572 273601 91199 273597 [(68399, 273596, 1), (68399, 273596, 2)],
  Step.prime 273601, Step.prime 273629, Step.prime 273653,
  Step.gap 273668 273697 136841 273682 [(39097, 273679, 3)],
  Step.prime 273697, Step.prime 273719, Step.prime 273739,
  Step.gap 273744 273773 136883 273766 [(91253, 273759, 1)],
  Step.prime 273773, Step.prime 273797, Step.prime 273821, Step.prime 273827,
  Step.gap 273828 273857 91283 273849 [(54767, 273835, 1), (54767, 273835, 3)],
  Step.prime 273857, Step.prime 273881, Step.prime 273901, Step.prime 273929,
  Step.prime 273943, Step.prime 273971, Step.prime 273997, Step.prime 274019,
  Step.prime 274033, Step.prime 274061, Step.prime 274081, Step.prime 274103,
  Step.prime 274123, Step.prime 274147, Step.prime 274171, Step.prime 274199,
  Step.prime 274223, Step.prime 274243, Step.prime 274271, Step.prime 274283,
  Step.prime 274301,
  Step.gap 274304 274333 137153 274306 [(21101, 274313, 6)],
  Step.prime 274333, Step.prime 274361,
  Step.gap 274374 274403 137191 274382 [(91463, 274389, 1)],
  Step.prime 274403, Step.prime 274423, Step.prime 274451, Step.prime 274471,
  Step.prime 274489, Step.prime 274517, Step.prime 274529,
  Step.gap 274550 274579 137279 274558 [(3761, 274553, 36)],
  Step.prime 274579, Step.prime 274591, Step.prime 274609, Step.prime 274627,
  Step.gap 274632 274661 137321 274642 [(30517, 274653, 4)],
  Step.prime 274661, Step.prime 274679, Step.prime 274697, Step.prime 274723,
  Step.prime 274751, Step.prime 274777, Step.prime 274787, Step.prime 274811,
  Step.prime 274837, Step.prime 274861, Step.prime 274889, Step.prime 274909,
  Step.prime 274931, Step.prime 274957, Step.prime 274973, Step.prime 274993,
  Step.prime 275003
]
private lemma cert_chunk14 : checkChunk 273473 chunk14 275000 = true := by
  decide +kernel

private theorem erdos_677_m_250000_to_274999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 250000 ≤ m) (hm_hi : m < 275000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 251701
  · exact checkChunk_sound chunk0 250000 251701 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 253417
    · exact checkChunk_sound chunk1 251701 253417 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 255077
      · exact checkChunk_sound chunk2 253417 255077 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 256728
        · exact checkChunk_sound chunk3 255077 256728 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 258373
          · exact checkChunk_sound chunk4 256728 258373 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 260017
            · exact checkChunk_sound chunk5 258373 260017 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 261721
              · exact checkChunk_sound chunk6 260017 261721 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 263411
                · exact checkChunk_sound chunk7 261721 263411 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 265117
                  · exact checkChunk_sound chunk8 263411 265117 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 266768
                    · exact checkChunk_sound chunk9 265117 266768 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 268487
                      · exact checkChunk_sound chunk10 266768 268487 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 270241
                        · exact checkChunk_sound chunk11 268487 270241 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 271853
                          · exact checkChunk_sound chunk12 270241 271853 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 273473
                            · exact checkChunk_sound chunk13 271853 273473 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 273473 275000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_250000_to_274999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
