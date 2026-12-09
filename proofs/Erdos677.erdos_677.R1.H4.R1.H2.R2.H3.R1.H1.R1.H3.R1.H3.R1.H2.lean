import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H2`.
Covers `m in [125000, 150000)` for all `29 <= k` using a 1228-step
prime-ladder and multi-witness gap certificate (1097 prime steps, 131 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 200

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 151000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 200) * (3 + 2 * 200) := by omega
    have hnodiv := noDivFrom_sound n 200 3 h (by omega) hbound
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
    decide (p2 < 151000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 151000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 151000) &&
    isPrimeFast pNext &&
    decide (p1 < 151000) && isPrimeFast p1 &&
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
  Step.prime 125029, Step.prime 125053, Step.prime 125063,
  Step.gap 125064 125093 62539 125078 [(25013, 125065, 2)],
  Step.prime 125093, Step.prime 125119, Step.prime 125141, Step.prime 125149,
  Step.gap 125154 125183 62581 125162 [(41719, 125157, 1)],
  Step.prime 125183, Step.prime 125207, Step.prime 125231, Step.prime 125243,
  Step.prime 125269, Step.prime 125287, Step.prime 125311, Step.prime 125339,
  Step.prime 125353, Step.prime 125371, Step.prime 125399, Step.prime 125423,
  Step.prime 125441, Step.prime 125453, Step.prime 125471, Step.prime 125497,
  Step.prime 125509, Step.prime 125527, Step.prime 125551,
  Step.gap 125562 125591 31393 125572 [(20929, 125574, 1), (17939, 125573, 3), (20929, 125574, 4)],
  Step.prime 125591, Step.prime 125617, Step.prime 125641, Step.prime 125669,
  Step.prime 125693, Step.prime 125717, Step.prime 125743, Step.prime 125753,
  Step.prime 125777, Step.prime 125803, Step.prime 125821,
  Step.gap 125834 125863 62921 125842 [(41947, 125841, 1)],
  Step.prime 125863, Step.prime 125887, Step.prime 125899, Step.prime 125927,
  Step.prime 125941, Step.prime 125963,
  Step.gap 125972 126001 62989 125978 [(13999, 125991, 4)],
  Step.prime 126001, Step.prime 126023, Step.prime 126047, Step.prime 126067,
  Step.prime 126079, Step.prime 126107, Step.prime 126131, Step.prime 126151,
  Step.prime 126173, Step.prime 126199, Step.prime 126227, Step.prime 126241,
  Step.prime 126257, Step.prime 126271,
  Step.gap 126278 126307 63149 126298 [(18041, 126287, 3)],
  Step.prime 126307, Step.prime 126323, Step.prime 126349, Step.prime 126359,
  Step.gap 126368 126397 15797 126376 [(12637, 126370, 1), (12637, 126370, 2), (12637, 126370, 3), (11489, 126379, 5), (12637, 126370, 6), (12637, 126370, 7), (12637, 126370, 8)],
  Step.prime 126397, Step.prime 126421, Step.prime 126443, Step.prime 126461,
  Step.prime 126487, Step.prime 126499, Step.prime 126517, Step.prime 126541,
  Step.prime 126551,
  Step.gap 126554 126583 63281 126562 [(42193, 126579, 1)],
  Step.prime 126583, Step.prime 126611, Step.prime 126631
]
private lemma cert_chunk0 : checkChunk 125000 chunk0 126631 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 126653,
  Step.gap 126654 126683 63337 126674 [(42227, 126681, 1)],
  Step.prime 126683, Step.prime 126703, Step.prime 126719, Step.prime 126743,
  Step.prime 126761, Step.prime 126781,
  Step.gap 126794 126823 63397 126794 [(11527, 126797, 5)],
  Step.prime 126823, Step.prime 126851, Step.prime 126859,
  Step.gap 126884 126913 63443 126886 [(769, 126885, 82)],
  Step.prime 126913, Step.prime 126923, Step.prime 126949, Step.prime 126967,
  Step.prime 126989,
  Step.gap 127002 127031 42337 127011 [(31751, 127004, 1), (31751, 127004, 2)],
  Step.prime 127031, Step.prime 127051, Step.prime 127079, Step.prime 127103,
  Step.prime 127123, Step.prime 127139, Step.prime 127163, Step.prime 127189,
  Step.prime 127217, Step.prime 127241, Step.prime 127261, Step.prime 127289,
  Step.prime 127301, Step.prime 127321, Step.prime 127343, Step.prime 127363,
  Step.prime 127373, Step.prime 127399, Step.prime 127423, Step.prime 127447,
  Step.prime 127453, Step.prime 127481, Step.prime 127507, Step.prime 127529,
  Step.prime 127549,
  Step.gap 127550 127579 63781 127562 [(18223, 127561, 3)],
  Step.prime 127579, Step.prime 127607, Step.prime 127609, Step.prime 127637,
  Step.prime 127663, Step.prime 127691, Step.prime 127717, Step.prime 127739,
  Step.prime 127763, Step.prime 127781, Step.prime 127807, Step.prime 127819,
  Step.prime 127843, Step.prime 127867, Step.prime 127877,
  Step.gap 127884 127913 63949 127898 [(25579, 127895, 2)],
  Step.prime 127913, Step.prime 127931, Step.prime 127951, Step.prime 127979,
  Step.prime 127997, Step.prime 128021, Step.prime 128047, Step.prime 128053,
  Step.gap 128070 128099 64037 128074 [(3881, 128073, 16)],
  Step.prime 128099, Step.prime 128119, Step.prime 128147, Step.prime 128173,
  Step.prime 128201, Step.prime 128221, Step.prime 128239, Step.prime 128257,
  Step.prime 128273, Step.prime 128291, Step.prime 128311, Step.prime 128339
]
private lemma cert_chunk1 : checkChunk 126631 chunk1 128339 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 128351, Step.prime 128377, Step.prime 128399, Step.prime 128413,
  Step.prime 128437, Step.prime 128461, Step.prime 128489, Step.prime 128509,
  Step.prime 128521, Step.prime 128549, Step.prime 128563, Step.prime 128591,
  Step.prime 128603, Step.prime 128629, Step.prime 128657, Step.prime 128683,
  Step.prime 128693, Step.prime 128717,
  Step.gap 128718 128747 64373 128746 [(25747, 128735, 2)],
  Step.prime 128747, Step.prime 128767,
  Step.gap 128784 128813 42929 128787 [(25759, 128795, 1), (25759, 128795, 3)],
  Step.prime 128813, Step.prime 128837, Step.prime 128861, Step.prime 128879,
  Step.prime 128903, Step.prime 128923, Step.prime 128951, Step.prime 128971,
  Step.prime 128993, Step.prime 129011, Step.prime 129037, Step.prime 129061,
  Step.prime 129089, Step.prime 129113, Step.prime 129127,
  Step.gap 129140 129169 64577 129154 [(43051, 129153, 1)],
  Step.prime 129169, Step.prime 129197, Step.prime 129223, Step.prime 129229,
  Step.gap 129234 129263 64627 129254 [(25849, 129245, 2)],
  Step.prime 129263, Step.prime 129289, Step.prime 129313, Step.prime 129341,
  Step.prime 129361, Step.prime 129379, Step.prime 129403, Step.prime 129419,
  Step.prime 129443, Step.prime 129469, Step.prime 129497, Step.prime 129517,
  Step.prime 129539, Step.prime 129553, Step.prime 129581, Step.prime 129607,
  Step.prime 129631, Step.prime 129643, Step.prime 129671,
  Step.gap 129678 129707 64849 129698 [(25939, 129695, 2)],
  Step.prime 129707, Step.prime 129733, Step.prime 129757, Step.prime 129769,
  Step.prime 129793, Step.prime 129803,
  Step.gap 129812 129841 43271 129813 [(16229, 129832, 2), (16229, 129832, 5)],
  Step.prime 129841, Step.prime 129853,
  Step.gap 129858 129887 64937 129874 [(43291, 129873, 1)],
  Step.prime 129887, Step.prime 129901, Step.prime 129919, Step.prime 129937,
  Step.prime 129959, Step.prime 129971,
  Step.gap 129974 130003 64997 129994 [(43331, 129993, 1)],
  Step.prime 130003, Step.prime 130027
]
private lemma cert_chunk2 : checkChunk 128339 chunk2 130027 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 130051, Step.prime 130079, Step.prime 130099, Step.prime 130127,
  Step.prime 130147, Step.prime 130171, Step.prime 130199, Step.prime 130223,
  Step.prime 130241, Step.prime 130267, Step.prime 130279, Step.prime 130307,
  Step.gap 130308 130337 65167 130334 [(43441, 130323, 1)],
  Step.prime 130337, Step.prime 130363, Step.prime 130379, Step.prime 130399,
  Step.prime 130423, Step.prime 130447, Step.prime 130469, Step.prime 130489,
  Step.prime 130517, Step.prime 130531, Step.prime 130553, Step.prime 130579,
  Step.prime 130589,
  Step.gap 130590 130619 65309 130618 [(26119, 130595, 2)],
  Step.prime 130619, Step.prime 130643, Step.prime 130657, Step.prime 130681,
  Step.prime 130699,
  Step.gap 130700 130729 65357 130714 [(43573, 130719, 1)],
  Step.prime 130729,
  Step.gap 130740 130769 65371 130742 [(18679, 130753, 3)],
  Step.prime 130769, Step.prime 130787, Step.prime 130811, Step.prime 130829,
  Step.prime 130843, Step.prime 130859, Step.prime 130873,
  Step.gap 130898 130927 65449 130898 [(43633, 130899, 1)],
  Step.prime 130927,
  Step.gap 130928 130957 43651 130953 [(26189, 130945, 1), (26189, 130945, 3)],
  Step.prime 130957, Step.prime 130981, Step.prime 131009, Step.prime 131023,
  Step.prime 131041, Step.prime 131063, Step.prime 131071,
  Step.gap 131072 131101 65543 131086 [(43691, 131073, 1)],
  Step.prime 131101, Step.prime 131129, Step.prime 131149, Step.prime 131171,
  Step.gap 131174 131203 65599 131198 [(26237, 131185, 2)],
  Step.prime 131203, Step.prime 131231, Step.prime 131251, Step.prime 131267,
  Step.prime 131293, Step.prime 131321,
  Step.gap 131328 131357 43783 131349 [(32833, 131332, 1), (32833, 131332, 2)],
  Step.prime 131357, Step.prime 131381,
  Step.gap 131384 131413 65701 131402 [(43801, 131403, 1)],
  Step.prime 131413, Step.prime 131441, Step.prime 131449, Step.prime 131477,
  Step.prime 131501, Step.prime 131519, Step.prime 131543, Step.prime 131561,
  Step.prime 131581, Step.prime 131591, Step.prime 131617, Step.prime 131641,
  Step.gap 131642 131671 65831 131662 [(43889, 131667, 1)],
  Step.prime 131671
]
private lemma cert_chunk3 : checkChunk 130027 chunk3 131671 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 131687, Step.prime 131713, Step.prime 131731, Step.prime 131759,
  Step.prime 131783, Step.prime 131797,
  Step.gap 131808 131837 16477 131816 [(6277, 131817, 2), (6277, 131817, 5), (6277, 131817, 7), (6277, 131817, 10), (6277, 131817, 13), (6277, 131817, 15), (6277, 131817, 18)],
  Step.prime 131837, Step.prime 131861,
  Step.gap 131862 131891 43963 131889 [(32971, 131884, 1), (32971, 131884, 2)],
  Step.prime 131891, Step.prime 131909, Step.prime 131933, Step.prime 131959,
  Step.prime 131969,
  Step.gap 131972 132001 65993 131986 [(43997, 131991, 1)],
  Step.prime 132001, Step.prime 132019, Step.prime 132047, Step.prime 132071,
  Step.gap 132074 132103 66047 132094 [(44029, 132087, 1)],
  Step.prime 132103, Step.prime 132113, Step.prime 132137, Step.prime 132157,
  Step.prime 132173, Step.prime 132199,
  Step.gap 132200 132229 66109 132218 [(44071, 132213, 1)],
  Step.prime 132229, Step.prime 132257, Step.prime 132283, Step.prime 132299,
  Step.prime 132313, Step.prime 132331, Step.prime 132347, Step.prime 132371,
  Step.prime 132383, Step.prime 132409, Step.prime 132437, Step.prime 132439,
  Step.gap 132440 132469 66221 132442 [(26489, 132445, 2)],
  Step.prime 132469, Step.prime 132491, Step.prime 132511, Step.prime 132533,
  Step.prime 132547,
  Step.gap 132560 132589 44189 132567 [(26513, 132565, 1), (26513, 132565, 3)],
  Step.prime 132589, Step.prime 132611, Step.prime 132637, Step.prime 132661,
  Step.prime 132689, Step.prime 132709, Step.prime 132721, Step.prime 132749,
  Step.prime 132763,
  Step.gap 132788 132817 44263 132789 [(373, 132788, 118), (373, 132788, 237)],
  Step.prime 132817, Step.prime 132833, Step.prime 132859, Step.prime 132887,
  Step.prime 132911, Step.prime 132929, Step.prime 132953, Step.prime 132971,
  Step.prime 132989, Step.prime 133013, Step.prime 133039, Step.prime 133051,
  Step.prime 133073, Step.prime 133097, Step.prime 133121,
  Step.gap 133124 133153 66571 133142 [(44383, 133149, 1)],
  Step.prime 133153, Step.prime 133169, Step.prime 133187, Step.prime 133213,
  Step.prime 133241, Step.prime 133261, Step.prime 133283, Step.prime 133303,
  Step.prime 133327
]
private lemma cert_chunk4 : checkChunk 131671 chunk4 133327 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 133351, Step.prime 133379, Step.prime 133403, Step.prime 133417,
  Step.prime 133439, Step.prime 133451,
  Step.gap 133452 133481 66739 133478 [(44491, 133473, 1)],
  Step.prime 133481, Step.prime 133499, Step.prime 133519, Step.prime 133543,
  Step.prime 133571, Step.prime 133597,
  Step.gap 133602 133631 66809 133618 [(44537, 133611, 1)],
  Step.prime 133631, Step.prime 133657, Step.prime 133673, Step.prime 133697,
  Step.prime 133723, Step.prime 133733,
  Step.gap 133740 133769 66877 133754 [(44587, 133761, 1)],
  Step.prime 133769, Step.prime 133781, Step.prime 133801, Step.prime 133813,
  Step.prime 133831, Step.prime 133853, Step.prime 133877,
  Step.gap 133890 133919 66949 133898 [(44633, 133899, 1)],
  Step.prime 133919,
  Step.gap 133920 133949 66973 133946 [(44647, 133941, 1)],
  Step.prime 133949, Step.prime 133967, Step.prime 133993, Step.prime 133999,
  Step.gap 134004 134033 67003 134006 [(26801, 134005, 2)],
  Step.prime 134033, Step.prime 134059, Step.prime 134087, Step.prime 134093,
  Step.gap 134100 134129 67061 134122 [(44701, 134103, 1)],
  Step.prime 134129, Step.prime 134153, Step.prime 134177, Step.prime 134191,
  Step.prime 134219, Step.prime 134243, Step.prime 134269, Step.prime 134293,
  Step.gap 134298 134327 67157 134314 [(44773, 134319, 1)],
  Step.prime 134327, Step.prime 134353, Step.prime 134371, Step.prime 134399,
  Step.prime 134417, Step.prime 134443, Step.prime 134471, Step.prime 134489,
  Step.prime 134513,
  Step.gap 134541 134581 67271 134542 [(151, 134541, 445)],
  Step.gap 134552 134581 44851 134553 [(33641, 134564, 1), (33641, 134564, 2)],
  Step.prime 134581, Step.prime 134609,
  Step.gap 134610 134639 67307 134614 [(44879, 134637, 1)],
  Step.prime 134639,
  Step.gap 134640 134669 44887 134661 [(19237, 134659, 2), (19237, 134659, 4)],
  Step.prime 134669, Step.prime 134683, Step.prime 134707, Step.prime 134731,
  Step.prime 134753, Step.prime 134777, Step.prime 134789, Step.prime 134807,
  Step.gap 134808 134837 67411 134822 [(44939, 134817, 1)],
  Step.prime 134837, Step.prime 134857, Step.prime 134873, Step.prime 134887,
  Step.prime 134909, Step.prime 134923, Step.prime 134951
]
private lemma cert_chunk5 : checkChunk 133327 chunk5 134951 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.gap 134960 134989 67489 134978 [(44987, 134961, 1)],
  Step.prime 134989, Step.prime 135017, Step.prime 135043, Step.prime 135059,
  Step.prime 135077, Step.prime 135101, Step.prime 135119, Step.prime 135131,
  Step.prime 135151, Step.prime 135173, Step.prime 135197, Step.prime 135221,
  Step.prime 135241, Step.prime 135257, Step.prime 135283, Step.prime 135301,
  Step.prime 135329, Step.prime 135353, Step.prime 135367, Step.prime 135391,
  Step.prime 135409, Step.prime 135433, Step.prime 135461, Step.prime 135479,
  Step.prime 135497, Step.prime 135511, Step.prime 135533, Step.prime 135559,
  Step.prime 135581, Step.prime 135607, Step.prime 135623, Step.prime 135649,
  Step.prime 135671, Step.prime 135697, Step.prime 135721, Step.prime 135743,
  Step.prime 135757, Step.prime 135781, Step.prime 135799,
  Step.gap 135800 135829 67901 135802 [(19403, 135821, 3)],
  Step.prime 135829, Step.prime 135851, Step.prime 135859, Step.prime 135887,
  Step.prime 135913, Step.prime 135937,
  Step.gap 135948 135977 67979 135958 [(45319, 135957, 1)],
  Step.prime 135977, Step.prime 135979,
  Step.gap 135984 136013 67993 135986 [(45329, 135987, 1)],
  Step.prime 136013, Step.prime 136033, Step.prime 136057, Step.prime 136069,
  Step.prime 136093, Step.prime 136111, Step.prime 136139, Step.prime 136163,
  Step.prime 136189, Step.prime 136217, Step.prime 136237, Step.prime 136261,
  Step.prime 136277, Step.prime 136303, Step.prime 136327, Step.prime 136351,
  Step.prime 136379, Step.prime 136403, Step.prime 136429, Step.prime 136453,
  Step.prime 136481, Step.prime 136501, Step.prime 136523, Step.prime 136547,
  Step.prime 136573, Step.prime 136601, Step.prime 136621, Step.prime 136649,
  Step.prime 136657,
  Step.gap 136662 136691 45557 136671 [(34171, 136684, 1), (34171, 136684, 2)],
  Step.prime 136691
]
private lemma cert_chunk6 : checkChunk 134951 chunk6 136691 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 136711, Step.prime 136739, Step.prime 136753, Step.prime 136777,
  Step.gap 136782 136811 68399 136798 [(45599, 136797, 1)],
  Step.prime 136811, Step.prime 136813, Step.prime 136841, Step.prime 136861,
  Step.prime 136889, Step.prime 136897,
  Step.gap 136914 136943 45641 136923 [(34231, 136924, 1), (34231, 136924, 2)],
  Step.prime 136943, Step.prime 136963, Step.prime 136991, Step.prime 136999,
  Step.gap 137000 137029 68507 137014 [(45673, 137019, 1)],
  Step.prime 137029,
  Step.gap 137045 137077 27409 137045 [(7213, 137047, 3), (7213, 137047, 7), (7213, 137047, 11), (7213, 137047, 15)],
  Step.gap 137048 137077 68531 137062 [(45691, 137073, 1)],
  Step.prime 137077, Step.prime 137089, Step.prime 137117, Step.prime 137143,
  Step.prime 137153, Step.prime 137177, Step.prime 137201, Step.prime 137219,
  Step.prime 137239, Step.prime 137251, Step.prime 137279, Step.prime 137303,
  Step.prime 137321, Step.prime 137341, Step.prime 137369, Step.prime 137393,
  Step.prime 137413, Step.prime 137437, Step.prime 137453, Step.prime 137477,
  Step.prime 137491, Step.prime 137519, Step.prime 137537,
  Step.gap 137538 137567 68777 137554 [(45853, 137559, 1)],
  Step.prime 137567, Step.prime 137593, Step.prime 137597, Step.prime 137623,
  Step.prime 137639, Step.prime 137659,
  Step.gap 137670 137699 45893 137679 [(34421, 137684, 1), (34421, 137684, 2)],
  Step.prime 137699, Step.prime 137723, Step.prime 137743, Step.prime 137771,
  Step.prime 137791, Step.prime 137803, Step.prime 137831, Step.prime 137849,
  Step.prime 137873,
  Step.gap 137880 137909 68947 137894 [(19699, 137893, 3)],
  Step.prime 137909, Step.prime 137933, Step.prime 137957, Step.prime 137983,
  Step.prime 138007,
  Step.gap 138012 138041 69011 138022 [(19717, 138019, 3)],
  Step.prime 138041, Step.prime 138059, Step.prime 138079, Step.prime 138107,
  Step.prime 138113, Step.prime 138139, Step.prime 138163, Step.prime 138191,
  Step.prime 138209,
  Step.gap 138210 138239 69119 138238 [(46073, 138219, 1)],
  Step.prime 138239, Step.prime 138251,
  Step.gap 138254 138283 69127 138254 [(46093, 138279, 1)],
  Step.prime 138283
]
private lemma cert_chunk7 : checkChunk 136691 chunk7 138283 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 138311, Step.prime 138337, Step.prime 138349, Step.prime 138373,
  Step.prime 138401, Step.prime 138427, Step.prime 138451, Step.prime 138469,
  Step.prime 138497, Step.prime 138517,
  Step.gap 138518 138547 69263 138526 [(46181, 138543, 1)],
  Step.prime 138547, Step.prime 138571, Step.prime 138599, Step.prime 138617,
  Step.prime 138641, Step.prime 138661, Step.prime 138683,
  Step.gap 138698 138727 46237 138711 [(9907, 138698, 4), (9907, 138698, 9)],
  Step.prime 138727, Step.prime 138739, Step.prime 138763,
  Step.gap 138764 138793 69389 138778 [(46261, 138783, 1)],
  Step.prime 138793, Step.prime 138821, Step.prime 138841, Step.prime 138869,
  Step.prime 138893, Step.prime 138917, Step.prime 138937, Step.prime 138959,
  Step.prime 138977,
  Step.gap 138992 139021 69499 138998 [(27799, 138995, 2)],
  Step.prime 139021, Step.prime 139033,
  Step.gap 139038 139067 46351 139053 [(34763, 139052, 1), (34763, 139052, 2)],
  Step.prime 139067, Step.prime 139091, Step.prime 139109, Step.prime 139133,
  Step.gap 139140 139169 46381 139143 [(17393, 139144, 2), (17393, 139144, 5)],
  Step.prime 139169, Step.prime 139187, Step.prime 139201,
  Step.gap 139212 139241 34807 139228 [(23203, 139218, 1), (19889, 139223, 3), (23203, 139218, 4)],
  Step.prime 139241, Step.prime 139267, Step.prime 139291, Step.prime 139313,
  Step.prime 139339, Step.prime 139367, Step.prime 139393, Step.prime 139409,
  Step.prime 139429, Step.prime 139457, Step.prime 139483, Step.prime 139511,
  Step.prime 139537, Step.prime 139547, Step.prime 139571, Step.prime 139597,
  Step.prime 139619, Step.prime 139627,
  Step.gap 139632 139661 69827 139654 [(46549, 139647, 1)],
  Step.prime 139661, Step.prime 139681, Step.prime 139709, Step.prime 139729,
  Step.prime 139753, Step.prime 139759, Step.prime 139787, Step.prime 139813,
  Step.prime 139837, Step.prime 139861, Step.prime 139883, Step.prime 139907,
  Step.prime 139921, Step.prime 139943, Step.prime 139969, Step.prime 139991,
  Step.prime 140009,
  Step.gap 140024 140053 70019 140038 [(46679, 140037, 1)]
]
private lemma cert_chunk8 : checkChunk 138283 chunk8 140024 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 140053, Step.prime 140071,
  Step.gap 140082 140111 35023 140092 [(28019, 140095, 1), (28019, 140095, 2), (28019, 140095, 3)],
  Step.prime 140111, Step.prime 140123, Step.prime 140143, Step.prime 140171,
  Step.prime 140197, Step.prime 140221, Step.prime 140249, Step.prime 140269,
  Step.prime 140297, Step.prime 140321, Step.prime 140339, Step.prime 140363,
  Step.prime 140381, Step.prime 140407, Step.prime 140423, Step.prime 140449,
  Step.prime 140477,
  Step.gap 140492 140521 70249 140498 [(46831, 140493, 1)],
  Step.prime 140521, Step.prime 140549, Step.prime 140557,
  Step.gap 140558 140587 70289 140578 [(46861, 140583, 1)],
  Step.prime 140587, Step.prime 140611, Step.prime 140639, Step.prime 140663,
  Step.prime 140689, Step.prime 140717, Step.prime 140741, Step.prime 140761,
  Step.prime 140779, Step.prime 140797, Step.prime 140813, Step.prime 140839,
  Step.prime 140867, Step.prime 140893, Step.prime 140909, Step.prime 140929,
  Step.prime 140939,
  Step.gap 140948 140977 70481 140962 [(15661, 140949, 4)],
  Step.prime 140977, Step.prime 140989,
  Step.gap 140994 141023 70507 141014 [(28201, 141005, 2)],
  Step.prime 141023, Step.prime 141041, Step.prime 141067, Step.prime 141079,
  Step.prime 141107, Step.prime 141131, Step.prime 141157, Step.prime 141181,
  Step.prime 141209, Step.prime 141233, Step.prime 141257, Step.prime 141283,
  Step.prime 141311, Step.prime 141319,
  Step.gap 141324 141353 70667 141334 [(47111, 141333, 1)],
  Step.prime 141353, Step.prime 141371, Step.prime 141397, Step.prime 141413,
  Step.prime 141439, Step.prime 141461, Step.prime 141481, Step.prime 141509,
  Step.prime 141529, Step.prime 141551,
  Step.gap 141558 141587 70783 141566 [(47189, 141567, 1)],
  Step.prime 141587, Step.prime 141613, Step.prime 141637, Step.prime 141653,
  Step.prime 141679, Step.prime 141707, Step.prime 141731,
  Step.gap 141732 141761 70879 141758 [(47251, 141753, 1)],
  Step.prime 141761, Step.prime 141773
]
private lemma cert_chunk9 : checkChunk 140024 chunk9 141773 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 141793, Step.prime 141811, Step.prime 141833, Step.prime 141853,
  Step.prime 141871,
  Step.gap 141878 141907 70949 141898 [(47297, 141891, 1)],
  Step.prime 141907, Step.prime 141931, Step.prime 141959, Step.prime 141971,
  Step.prime 141991, Step.prime 142019, Step.prime 142039, Step.prime 142067,
  Step.gap 142068 142097 71039 142078 [(47363, 142089, 1)],
  Step.prime 142097, Step.prime 142123, Step.prime 142151, Step.prime 142169,
  Step.prime 142193, Step.prime 142217, Step.prime 142237,
  Step.gap 142242 142271 71129 142258 [(47419, 142257, 1)],
  Step.prime 142271, Step.prime 142297, Step.prime 142319, Step.prime 142327,
  Step.gap 142328 142357 71171 142342 [(20333, 142331, 3)],
  Step.prime 142357, Step.prime 142381, Step.prime 142403, Step.prime 142427,
  Step.prime 142453, Step.prime 142469,
  Step.gap 142472 142501 71249 142498 [(47497, 142491, 1)],
  Step.prime 142501, Step.prime 142529, Step.prime 142553, Step.prime 142573,
  Step.prime 142601, Step.prime 142619,
  Step.gap 142628 142657 71317 142634 [(47543, 142629, 1)],
  Step.prime 142657, Step.prime 142673, Step.prime 142699, Step.prime 142711,
  Step.prime 142733, Step.prime 142759, Step.prime 142787, Step.prime 142811,
  Step.prime 142837, Step.prime 142841, Step.prime 142867, Step.prime 142873,
  Step.prime 142897, Step.prime 142907,
  Step.gap 142910 142939 47639 142917 [(35731, 142924, 1), (35731, 142924, 2)],
  Step.prime 142939, Step.prime 142963, Step.prime 142981, Step.prime 142993,
  Step.gap 143017 143053 20431 143017 [(7151, 143020, 2), (7151, 143020, 5), (7151, 143020, 8), (7151, 143020, 11), (7151, 143020, 14), (7151, 143020, 17)],
  Step.gap 143024 143053 47681 143043 [(35759, 143036, 1), (35759, 143036, 2)],
  Step.prime 143053, Step.prime 143063,
  Step.gap 143064 143093 71537 143074 [(20441, 143087, 3)],
  Step.prime 143093, Step.prime 143113, Step.prime 143141, Step.prime 143159,
  Step.prime 143177, Step.prime 143197,
  Step.gap 143210 143239 47741 143223 [(35803, 143212, 1), (35803, 143212, 2)],
  Step.prime 143239, Step.prime 143263, Step.prime 143291,
  Step.gap 143300 143329 28663 143315 [(15923, 143307, 1), (15923, 143307, 3), (15923, 143307, 5), (15923, 143307, 7)],
  Step.prime 143329, Step.prime 143357,
  Step.gap 143358 143387 71693 143386 [(47791, 143373, 1)],
  Step.prime 143387, Step.prime 143413
]
private lemma cert_chunk10 : checkChunk 141773 chunk10 143413 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 143419, Step.prime 143443, Step.prime 143467, Step.prime 143489,
  Step.prime 143513, Step.prime 143537, Step.prime 143551, Step.prime 143573,
  Step.prime 143593, Step.prime 143617, Step.prime 143629, Step.prime 143653,
  Step.prime 143677, Step.prime 143699, Step.prime 143719, Step.prime 143743,
  Step.gap 143750 143779 71881 143762 [(47917, 143751, 1)],
  Step.prime 143779, Step.prime 143807, Step.prime 143833,
  Step.gap 143844 143873 47951 143853 [(35963, 143852, 1), (35963, 143852, 2)],
  Step.prime 143873, Step.prime 143881, Step.prime 143909,
  Step.gap 143918 143947 71963 143926 [(47977, 143931, 1)],
  Step.prime 143947, Step.prime 143971, Step.prime 143999, Step.prime 144013,
  Step.prime 144037, Step.prime 144061, Step.prime 144073,
  Step.gap 144074 144103 72047 144094 [(48029, 144087, 1)],
  Step.prime 144103,
  Step.gap 144110 144139 24019 144114 [(14411, 144110, 1), (14411, 144110, 3), (11087, 144131, 6), (14411, 144110, 6), (14411, 144110, 8)],
  Step.prime 144139, Step.prime 144167, Step.prime 144173,
  Step.gap 144174 144203 72101 144202 [(28837, 144185, 2)],
  Step.prime 144203, Step.prime 144223, Step.prime 144247, Step.prime 144271,
  Step.prime 144299, Step.prime 144323, Step.prime 144349,
  Step.gap 144350 144379 48121 144363 [(28871, 144355, 1), (28871, 144355, 3)],
  Step.prime 144379, Step.prime 144407, Step.prime 144427, Step.prime 144451,
  Step.prime 144479, Step.prime 144497, Step.prime 144511, Step.prime 144539,
  Step.prime 144563, Step.prime 144589, Step.prime 144611, Step.prime 144629,
  Step.gap 144630 144659 36161 144644 [(28927, 144635, 1), (28927, 144635, 2), (28927, 144635, 3)],
  Step.prime 144659, Step.prime 144671,
  Step.gap 144672 144701 72341 144682 [(3529, 144689, 20)],
  Step.prime 144701, Step.prime 144719, Step.prime 144737, Step.prime 144763,
  Step.prime 144791, Step.prime 144817, Step.prime 144839, Step.prime 144847,
  Step.gap 144854 144883 72431 144862 [(16097, 144873, 4)],
  Step.prime 144883, Step.prime 144899, Step.prime 144917, Step.prime 144941,
  Step.prime 144967, Step.prime 144983, Step.prime 145009, Step.prime 145037,
  Step.prime 145063, Step.prime 145091
]
private lemma cert_chunk11 : checkChunk 143413 chunk11 145091 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 145109, Step.prime 145133, Step.prime 145139,
  Step.gap 145148 145177 72577 145154 [(48383, 145149, 1)],
  Step.prime 145177, Step.prime 145193, Step.prime 145219,
  Step.gap 145224 145253 72623 145246 [(48413, 145239, 1)],
  Step.prime 145253, Step.prime 145267, Step.prime 145289, Step.prime 145307,
  Step.gap 145320 145349 72661 145322 [(9689, 145335, 7)],
  Step.prime 145349, Step.prime 145361, Step.prime 145381, Step.prime 145399,
  Step.prime 145423, Step.prime 145451, Step.prime 145477, Step.prime 145501,
  Step.prime 145517, Step.prime 145543, Step.prime 145549, Step.prime 145577,
  Step.prime 145603,
  Step.gap 145604 145633 48541 145623 [(29123, 145615, 1), (29123, 145615, 3)],
  Step.prime 145633, Step.prime 145661, Step.prime 145687, Step.prime 145709,
  Step.prime 145723,
  Step.gap 145724 145753 72871 145742 [(29147, 145735, 2)],
  Step.prime 145753, Step.prime 145777, Step.prime 145799, Step.prime 145823,
  Step.prime 145829,
  Step.gap 145832 145861 72923 145846 [(48619, 145857, 1)],
  Step.prime 145861, Step.prime 145879, Step.prime 145903, Step.prime 145931,
  Step.prime 145949, Step.prime 145969, Step.prime 145991, Step.prime 146011,
  Step.prime 146033, Step.prime 146059, Step.prime 146077, Step.prime 146099,
  Step.prime 146117, Step.prime 146141, Step.prime 146161, Step.prime 146173,
  Step.prime 146197, Step.prime 146221, Step.prime 146249, Step.prime 146273,
  Step.prime 146299, Step.prime 146323, Step.prime 146347, Step.prime 146369,
  Step.prime 146389, Step.prime 146417, Step.prime 146437, Step.prime 146449,
  Step.prime 146477,
  Step.gap 146484 146513 73243 146486 [(29297, 146485, 2)],
  Step.prime 146513, Step.prime 146539, Step.prime 146563, Step.prime 146581,
  Step.prime 146609, Step.prime 146617, Step.prime 146639, Step.prime 146647,
  Step.prime 146669, Step.prime 146683, Step.prime 146701, Step.prime 146719,
  Step.prime 146743
]
private lemma cert_chunk12 : checkChunk 145091 chunk12 146743 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 146767, Step.prime 146777, Step.prime 146801, Step.prime 146819,
  Step.prime 146843, Step.prime 146857,
  Step.gap 146862 146891 73433 146866 [(20983, 146881, 3)],
  Step.prime 146891, Step.prime 146917, Step.prime 146941, Step.prime 146953,
  Step.prime 146977, Step.prime 146989, Step.prime 147011, Step.prime 147031,
  Step.prime 147047, Step.prime 147073, Step.prime 147097, Step.prime 147107,
  Step.gap 147108 147137 73561 147122 [(49043, 147129, 1)],
  Step.prime 147137, Step.prime 147163, Step.prime 147179, Step.prime 147197,
  Step.prime 147221, Step.prime 147229, Step.prime 147253, Step.prime 147263,
  Step.prime 147289, Step.prime 147311, Step.prime 147331, Step.prime 147353,
  Step.prime 147377, Step.prime 147401, Step.prime 147419,
  Step.gap 147420 147449 73721 147442 [(21061, 147427, 3)],
  Step.prime 147449, Step.prime 147457, Step.prime 147481, Step.prime 147503,
  Step.prime 147517, Step.prime 147541, Step.prime 147557, Step.prime 147583,
  Step.prime 147607, Step.prime 147629, Step.prime 147647, Step.prime 147673,
  Step.prime 147689, Step.prime 147709, Step.prime 147727, Step.prime 147743,
  Step.prime 147769, Step.prime 147793, Step.prime 147811, Step.prime 147827,
  Step.prime 147853, Step.prime 147881,
  Step.gap 147890 147919 73951 147902 [(49297, 147891, 1)],
  Step.prime 147919, Step.prime 147937, Step.prime 147949, Step.prime 147977,
  Step.prime 147997, Step.prime 148021,
  Step.gap 148032 148061 74021 148042 [(21149, 148043, 3)],
  Step.prime 148061, Step.prime 148079, Step.prime 148091,
  Step.gap 148094 148123 74051 148102 [(49369, 148107, 1)],
  Step.prime 148123, Step.prime 148151, Step.prime 148171, Step.prime 148199,
  Step.prime 148207, Step.prime 148229, Step.prime 148249,
  Step.gap 148250 148279 74131 148262 [(49417, 148251, 1)],
  Step.prime 148279, Step.prime 148303, Step.prime 148331, Step.prime 148339
]
private lemma cert_chunk13 : checkChunk 146743 chunk13 148339 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 148367, Step.prime 148387, Step.prime 148411, Step.prime 148439,
  Step.prime 148457, Step.prime 148483, Step.prime 148501, Step.prime 148517,
  Step.prime 148537, Step.prime 148549, Step.prime 148573, Step.prime 148579,
  Step.gap 148580 148609 74297 148594 [(49531, 148593, 1)],
  Step.prime 148609, Step.prime 148633, Step.prime 148639, Step.prime 148667,
  Step.prime 148693, Step.prime 148721, Step.prime 148747, Step.prime 148763,
  Step.prime 148783, Step.prime 148793, Step.prime 148817, Step.prime 148829,
  Step.prime 148853, Step.prime 148873, Step.prime 148891, Step.prime 148913,
  Step.prime 148933, Step.prime 148961,
  Step.gap 148962 148991 74489 148978 [(49663, 148989, 1)],
  Step.prime 148991, Step.prime 149011, Step.prime 149033, Step.prime 149059,
  Step.prime 149087, Step.prime 149113, Step.prime 149119, Step.prime 149143,
  Step.prime 149161, Step.prime 149183, Step.prime 149197, Step.prime 149213,
  Step.prime 149239, Step.prime 149257, Step.prime 149269, Step.prime 149297,
  Step.prime 149323, Step.prime 149351, Step.prime 149377, Step.prime 149399,
  Step.prime 149423, Step.prime 149441, Step.prime 149459,
  Step.gap 149460 149489 74731 149462 [(49823, 149469, 1)],
  Step.prime 149489, Step.prime 149503, Step.prime 149531, Step.prime 149551,
  Step.prime 149579, Step.prime 149603, Step.prime 149629,
  Step.gap 149657 149689 24943 149658 [(1373, 149657, 18), (1373, 149657, 36), (1373, 149657, 54), (1373, 149657, 72), (1373, 149657, 90)],
  Step.gap 149660 149689 74843 149686 [(49891, 149673, 1)],
  Step.prime 149689, Step.prime 149717, Step.prime 149731, Step.prime 149759,
  Step.prime 149771, Step.prime 149791, Step.prime 149803, Step.prime 149827,
  Step.prime 149839, Step.prime 149867, Step.prime 149893, Step.prime 149921,
  Step.prime 149939, Step.prime 149953, Step.prime 149971, Step.prime 149993,
  Step.prime 150011
]
private lemma cert_chunk14 : checkChunk 148339 chunk14 150000 = true := by
  decide +kernel

private theorem erdos_677_m_125000_to_149999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 125000 ≤ m) (hm_hi : m < 150000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 126631
  · exact checkChunk_sound chunk0 125000 126631 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 128339
    · exact checkChunk_sound chunk1 126631 128339 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 130027
      · exact checkChunk_sound chunk2 128339 130027 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 131671
        · exact checkChunk_sound chunk3 130027 131671 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 133327
          · exact checkChunk_sound chunk4 131671 133327 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 134951
            · exact checkChunk_sound chunk5 133327 134951 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 136691
              · exact checkChunk_sound chunk6 134951 136691 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 138283
                · exact checkChunk_sound chunk7 136691 138283 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 140024
                  · exact checkChunk_sound chunk8 138283 140024 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 141773
                    · exact checkChunk_sound chunk9 140024 141773 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 143413
                      · exact checkChunk_sound chunk10 141773 143413 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 145091
                        · exact checkChunk_sound chunk11 143413 145091 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 146743
                          · exact checkChunk_sound chunk12 145091 146743 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 148339
                            · exact checkChunk_sound chunk13 146743 148339 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 148339 150000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_125000_to_149999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
