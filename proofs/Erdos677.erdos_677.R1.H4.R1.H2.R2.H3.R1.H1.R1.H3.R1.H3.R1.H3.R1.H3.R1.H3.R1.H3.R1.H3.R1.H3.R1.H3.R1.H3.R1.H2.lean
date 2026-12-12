import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [525000, 550000)` for all `29 <= k` using a 1245-step
prime-ladder and multi-witness gap certificate (1062 prime steps, 183 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 380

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 551000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 380) * (3 + 2 * 380) := by omega
    have hnodiv := noDivFrom_sound n 380 3 h (by omega) hbound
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
    decide (p2 < 551000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 551000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 551000) &&
    isPrimeFast pNext &&
    decide (p1 < 551000) && isPrimeFast p1 &&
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
  Step.prime 525029, Step.prime 525043,
  Step.gap 525068 525101 131267 525068 [(19447, 525069, 6), (19447, 525069, 13), (19447, 525069, 20)],
  Step.gap 525072 525101 262543 525086 [(105019, 525095, 2)],
  Step.prime 525101, Step.prime 525127, Step.prime 525143, Step.prime 525167,
  Step.prime 525193, Step.prime 525221, Step.prime 525247, Step.prime 525257,
  Step.gap 525270 525299 262643 525286 [(25013, 525273, 10)],
  Step.prime 525299, Step.prime 525313,
  Step.gap 525324 525353 87557 525342 [(32833, 525328, 2), (32833, 525328, 5), (21013, 525325, 12), (32833, 525328, 10), (32833, 525328, 13)],
  Step.prime 525353, Step.prime 525379, Step.prime 525397, Step.prime 525409,
  Step.prime 525433, Step.prime 525461, Step.prime 525467, Step.prime 525493,
  Step.prime 525517, Step.prime 525541,
  Step.gap 525542 525571 262783 525566 [(75079, 525553, 3)],
  Step.prime 525571, Step.prime 525599, Step.prime 525607,
  Step.gap 525612 525641 262807 525614 [(175211, 525633, 1)],
  Step.prime 525641, Step.prime 525649, Step.prime 525677, Step.prime 525697,
  Step.prime 525719, Step.prime 525739,
  Step.gap 525740 525769 262883 525766 [(75109, 525763, 3)],
  Step.prime 525769, Step.prime 525781, Step.prime 525809, Step.prime 525817,
  Step.prime 525839,
  Step.gap 525840 525869 105173 525865 [(87643, 525858, 1), (87643, 525858, 2), (87643, 525858, 3), (87643, 525858, 4)],
  Step.prime 525869, Step.prime 525893, Step.prime 525913, Step.prime 525937,
  Step.prime 525961, Step.prime 525983,
  Step.gap 525998 526027 175333 525999 [(131501, 526004, 1), (131501, 526004, 2)],
  Step.prime 526027, Step.prime 526051, Step.prime 526073, Step.prime 526087,
  Step.gap 526088 526117 263047 526094 [(27689, 526091, 9)],
  Step.prime 526117, Step.prime 526139, Step.prime 526159,
  Step.gap 526160 526189 263089 526178 [(175393, 526179, 1)],
  Step.prime 526189, Step.prime 526213, Step.prime 526231, Step.prime 526249,
  Step.prime 526271, Step.prime 526297, Step.prime 526307,
  Step.gap 526334 526367 263167 526334 [(35089, 526335, 7)],
  Step.gap 526338 526367 263171 526342 [(175453, 526359, 1)],
  Step.prime 526367, Step.prime 526391, Step.prime 526397, Step.prime 526423,
  Step.prime 526441, Step.prime 526459, Step.prime 526483, Step.prime 526511,
  Step.prime 526531, Step.prime 526543, Step.prime 526571, Step.prime 526583,
  Step.prime 526601, Step.prime 526627
]
private lemma cert_chunk0 : checkChunk 525000 chunk0 526627 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 526651, Step.prime 526679, Step.prime 526703, Step.prime 526717,
  Step.prime 526741, Step.prime 526763, Step.prime 526781,
  Step.gap 526800 526829 263401 526802 [(175601, 526803, 1)],
  Step.prime 526829, Step.prime 526853, Step.prime 526871,
  Step.gap 526880 526909 263443 526886 [(175633, 526899, 1)],
  Step.prime 526909, Step.prime 526937, Step.prime 526963,
  Step.gap 526964 526993 263491 526982 [(175663, 526989, 1)],
  Step.prime 526993, Step.prime 526997,
  Step.gap 527024 527053 263513 527026 [(7027, 527025, 37)],
  Step.prime 527053, Step.prime 527081, Step.prime 527099, Step.prime 527123,
  Step.prime 527143, Step.prime 527161, Step.prime 527179, Step.prime 527207,
  Step.prime 527209, Step.prime 527237, Step.prime 527251, Step.prime 527273,
  Step.prime 527291,
  Step.gap 527298 527327 263657 527314 [(75329, 527303, 3)],
  Step.prime 527327, Step.prime 527353, Step.prime 527381, Step.prime 527407,
  Step.prime 527419, Step.prime 527447, Step.prime 527453,
  Step.gap 527460 527489 263737 527474 [(75353, 527471, 3)],
  Step.prime 527489, Step.prime 527507, Step.prime 527533, Step.prime 527557,
  Step.prime 527581, Step.prime 527603, Step.prime 527627, Step.prime 527633,
  Step.gap 527642 527671 263827 527654 [(105529, 527645, 2)],
  Step.prime 527671, Step.prime 527699, Step.prime 527701, Step.prime 527729,
  Step.prime 527753,
  Step.gap 527760 527789 263881 527762 [(40597, 527761, 6)],
  Step.prime 527789, Step.prime 527809, Step.prime 527819, Step.prime 527843,
  Step.prime 527869, Step.prime 527897, Step.prime 527921, Step.prime 527941,
  Step.gap 527952 527981 263983 527966 [(6361, 527963, 41)],
  Step.prime 527981, Step.prime 528001, Step.prime 528013, Step.prime 528041,
  Step.prime 528053,
  Step.gap 528062 528091 264031 528062 [(176023, 528069, 1)],
  Step.prime 528091, Step.prime 528107, Step.prime 528131, Step.prime 528137,
  Step.prime 528163, Step.prime 528191, Step.prime 528217, Step.prime 528223,
  Step.prime 528247, Step.prime 528263, Step.prime 528289, Step.prime 528317
]
private lemma cert_chunk1 : checkChunk 526627 chunk1 528317 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 528329,
  Step.gap 528344 528373 264179 528358 [(75479, 528353, 3)],
  Step.prime 528373, Step.prime 528401, Step.prime 528419, Step.prime 528433,
  Step.gap 528440 528469 264221 528442 [(176153, 528459, 1)],
  Step.prime 528469, Step.prime 528491, Step.prime 528511, Step.prime 528527,
  Step.gap 528530 528559 264269 528538 [(176179, 528537, 1)],
  Step.prime 528559,
  Step.gap 528578 528611 264289 528578 [(19577, 528579, 13)],
  Step.gap 528582 528611 264301 528602 [(176201, 528603, 1)],
  Step.prime 528611, Step.prime 528631, Step.prime 528659, Step.prime 528679,
  Step.prime 528707, Step.prime 528719,
  Step.gap 528734 528763 264371 528742 [(19583, 528741, 13)],
  Step.prime 528763, Step.prime 528791, Step.prime 528811, Step.prime 528833,
  Step.gap 528834 528863 105769 528845 [(66107, 528856, 1), (66107, 528856, 3), (66107, 528856, 4), (66107, 528856, 6)],
  Step.prime 528863, Step.prime 528883, Step.prime 528911, Step.prime 528929,
  Step.prime 528947, Step.prime 528973, Step.prime 528991, Step.prime 529007,
  Step.prime 529033, Step.prime 529051,
  Step.gap 529068 529097 176357 529071 [(24049, 529078, 7), (24049, 529078, 14)],
  Step.prime 529097, Step.prime 529121, Step.prime 529129, Step.prime 529157,
  Step.prime 529183,
  Step.gap 529184 529213 264601 529202 [(176401, 529203, 1)],
  Step.prime 529213, Step.prime 529241, Step.prime 529259, Step.prime 529273,
  Step.prime 529301, Step.prime 529327, Step.prime 529349, Step.prime 529357,
  Step.prime 529381, Step.prime 529393, Step.prime 529421, Step.prime 529423,
  Step.gap 529442 529471 132361 529444 [(88241, 529446, 1), (19609, 529443, 13), (88241, 529446, 4)],
  Step.prime 529471, Step.prime 529489, Step.prime 529517, Step.prime 529531,
  Step.prime 529547,
  Step.gap 529548 529577 264787 529574 [(176521, 529563, 1)],
  Step.prime 529577, Step.prime 529603, Step.prime 529619, Step.prime 529637,
  Step.prime 529657, Step.prime 529681, Step.prime 529709, Step.prime 529723,
  Step.prime 529751,
  Step.gap 529778 529807 264889 529778 [(1289, 529779, 205)],
  Step.prime 529807, Step.prime 529829, Step.prime 529847, Step.prime 529871,
  Step.gap 529898 529927 264949 529898 [(1021, 529899, 259)],
  Step.prime 529927, Step.prime 529939, Step.prime 529961, Step.prime 529987,
  Step.prime 529999
]
private lemma cert_chunk2 : checkChunk 528317 chunk2 529999 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 530027, Step.prime 530051, Step.prime 530063, Step.prime 530087,
  Step.prime 530093,
  Step.gap 530100 530129 132529 530116 [(75731, 530117, 1), (75731, 530117, 3), (75731, 530117, 5)],
  Step.prime 530129, Step.prime 530143,
  Step.gap 530148 530177 265079 530158 [(106033, 530165, 2)],
  Step.prime 530177, Step.prime 530203, Step.prime 530227, Step.prime 530251,
  Step.prime 530279, Step.prime 530303, Step.prime 530329, Step.prime 530353,
  Step.prime 530359,
  Step.gap 530360 530389 265193 530386 [(176791, 530373, 1)],
  Step.prime 530389, Step.prime 530401, Step.prime 530429, Step.prime 530447,
  Step.gap 530472 530501 132619 530476 [(5413, 530474, 24), (1297, 530473, 204), (5413, 530474, 73)],
  Step.prime 530501, Step.prime 530527, Step.prime 530549, Step.prime 530567,
  Step.gap 530568 530597 176857 530571 [(132647, 530588, 1), (132647, 530588, 2)],
  Step.prime 530597, Step.prime 530609,
  Step.gap 530612 530641 265313 530626 [(106123, 530615, 2)],
  Step.prime 530641, Step.prime 530669, Step.prime 530693, Step.prime 530713,
  Step.prime 530741, Step.prime 530767, Step.prime 530773, Step.prime 530797,
  Step.prime 530807, Step.prime 530833, Step.prime 530861, Step.prime 530869,
  Step.prime 530897, Step.prime 530911,
  Step.gap 530918 530947 265459 530918 [(176977, 530931, 1)],
  Step.prime 530947, Step.prime 530969, Step.prime 530989, Step.prime 531017,
  Step.prime 531043, Step.prime 531071, Step.prime 531079, Step.prime 531103,
  Step.prime 531121, Step.prime 531143, Step.prime 531169, Step.prime 531197,
  Step.prime 531203, Step.prime 531229, Step.prime 531253, Step.prime 531281,
  Step.prime 531299,
  Step.gap 531302 531331 177109 531327 [(106261, 531305, 1), (106261, 531305, 3)],
  Step.prime 531331, Step.prime 531359, Step.prime 531383,
  Step.gap 531406 531457 265703 531406 [(9323, 531411, 28)],
  Step.gap 531428 531457 265717 531434 [(3769, 531429, 70)],
  Step.prime 531457, Step.prime 531481, Step.prime 531497, Step.prime 531521,
  Step.prime 531547, Step.prime 531571, Step.prime 531589, Step.prime 531613,
  Step.prime 531637,
  Step.gap 531638 531667 265831 531662 [(177217, 531651, 1)],
  Step.prime 531667, Step.prime 531689, Step.prime 531701
]
private lemma cert_chunk3 : checkChunk 529999 chunk3 531701 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 531702 531731 265861 531722 [(177239, 531717, 1)],
  Step.prime 531731,
  Step.gap 531751 531793 48341 531751 [(15193, 531755, 3), (15193, 531755, 6), (15193, 531755, 9), (15193, 531755, 12), (15193, 531755, 15), (15193, 531755, 19), (15193, 531755, 22), (15193, 531755, 25), (15193, 531755, 28), (15193, 531755, 31)],
  Step.gap 531764 531793 265883 531766 [(177257, 531771, 1)],
  Step.prime 531793, Step.prime 531821, Step.prime 531847, Step.prime 531871,
  Step.prime 531877, Step.prime 531901, Step.prime 531919,
  Step.gap 531943 531977 27997 531943 [(11821, 531945, 2), (11821, 531945, 4), (11821, 531945, 7), (11821, 531945, 9), (11821, 531945, 11), (11821, 531945, 14), (11821, 531945, 16), (11821, 531945, 18), (11821, 531945, 21), (11821, 531945, 23), (11821, 531945, 26), (11821, 531945, 28), (11821, 531945, 30), (11821, 531945, 33), (11821, 531945, 35), (11821, 531945, 37), (11821, 531945, 40), (11821, 531945, 42)],
  Step.gap 531948 531977 177323 531969 [(132989, 531956, 1), (132989, 531956, 2)],
  Step.prime 531977, Step.prime 532001, Step.prime 532027, Step.prime 532033,
  Step.prime 532061, Step.prime 532069, Step.prime 532093, Step.prime 532099,
  Step.gap 532112 532141 266059 532118 [(25339, 532119, 10)],
  Step.prime 532141, Step.prime 532163, Step.prime 532187, Step.prime 532199,
  Step.gap 532212 532241 266111 532222 [(177409, 532227, 1)],
  Step.prime 532241, Step.prime 532267, Step.prime 532283, Step.prime 532307,
  Step.prime 532333, Step.prime 532349, Step.prime 532373, Step.prime 532391,
  Step.prime 532417, Step.prime 532439, Step.prime 532453,
  Step.gap 532460 532489 266239 532478 [(177493, 532479, 1)],
  Step.prime 532489, Step.prime 532501, Step.prime 532529, Step.prime 532547,
  Step.prime 532561,
  Step.gap 532572 532601 266293 532586 [(28031, 532589, 9)],
  Step.prime 532601, Step.prime 532621, Step.prime 532639, Step.prime 532663,
  Step.prime 532691, Step.prime 532709, Step.prime 532733, Step.prime 532757,
  Step.prime 532783, Step.prime 532811, Step.prime 532823, Step.prime 532849,
  Step.prime 532867,
  Step.gap 532878 532907 266447 532894 [(59209, 532881, 4)],
  Step.prime 532907, Step.prime 532919,
  Step.gap 532920 532949 177647 532941 [(66617, 532936, 2), (66617, 532936, 5)],
  Step.prime 532949, Step.prime 532951,
  Step.gap 532952 532981 266489 532978 [(106591, 532955, 2)],
  Step.prime 532981, Step.prime 533009, Step.prime 533033, Step.prime 533053,
  Step.prime 533077, Step.prime 533089, Step.prime 533111, Step.prime 533129,
  Step.prime 533149, Step.prime 533177, Step.prime 533191, Step.prime 533219,
  Step.prime 533237, Step.prime 533263,
  Step.gap 533268 533297 266641 533282 [(177763, 533289, 1)],
  Step.prime 533297, Step.prime 533321, Step.prime 533327
]
private lemma cert_chunk4 : checkChunk 531701 chunk4 533327 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 533353, Step.prime 533371, Step.prime 533399, Step.prime 533413,
  Step.gap 533418 533447 266719 533438 [(177811, 533433, 1)],
  Step.prime 533447, Step.prime 533459,
  Step.gap 533480 533509 33343 533488 [(13679, 533481, 2), (13679, 533481, 4), (13679, 533481, 7), (13679, 533481, 9), (13679, 533481, 12), (13679, 533481, 14), (13679, 533481, 17), (13679, 533481, 19), (13679, 533481, 21), (13679, 533481, 24), (13679, 533481, 26), (13679, 533481, 29), (13679, 533481, 31), (13679, 533481, 34), (13679, 533481, 36)],
  Step.prime 533509,
  Step.gap 533514 533543 266767 533534 [(177841, 533523, 1)],
  Step.prime 533543, Step.prime 533549, Step.prime 533573, Step.prime 533593,
  Step.gap 533604 533633 133403 533612 [(106721, 533605, 1), (106721, 533605, 2), (106721, 533605, 3)],
  Step.prime 533633, Step.prime 533641,
  Step.gap 533642 533671 266821 533642 [(177889, 533667, 1)],
  Step.prime 533671, Step.prime 533693, Step.prime 533719, Step.prime 533747,
  Step.gap 533748 533777 177917 533751 [(133439, 533756, 1), (133439, 533756, 2)],
  Step.prime 533777, Step.prime 533801, Step.prime 533821, Step.prime 533837,
  Step.prime 533857, Step.prime 533879, Step.prime 533893, Step.prime 533921,
  Step.prime 533927,
  Step.gap 533930 533959 266977 533954 [(177979, 533937, 1)],
  Step.prime 533959, Step.prime 533971, Step.prime 533999, Step.prime 534019,
  Step.prime 534047, Step.prime 534073, Step.prime 534101, Step.prime 534113,
  Step.prime 534137,
  Step.gap 534138 534167 133541 534164 [(59351, 534159, 2), (59351, 534159, 4), (59351, 534159, 6)],
  Step.prime 534167, Step.prime 534173, Step.prime 534199, Step.prime 534211,
  Step.prime 534229, Step.prime 534253,
  Step.gap 534254 534283 267139 534278 [(178093, 534279, 1)],
  Step.prime 534283, Step.prime 534311, Step.prime 534329, Step.prime 534341,
  Step.prime 534367, Step.prime 534371,
  Step.gap 534374 534403 267199 534398 [(178127, 534381, 1)],
  Step.prime 534403, Step.prime 534431, Step.prime 534439,
  Step.gap 534444 534473 267233 534466 [(178151, 534453, 1)],
  Step.prime 534473, Step.prime 534491, Step.prime 534511, Step.prime 534529,
  Step.prime 534553, Step.prime 534581, Step.prime 534607, Step.prime 534631,
  Step.prime 534659, Step.prime 534671, Step.prime 534697, Step.prime 534707,
  Step.gap 534710 534739 89119 534714 [(66841, 534728, 1), (66841, 534728, 2), (48611, 534721, 5), (66841, 534728, 5), (66841, 534728, 6)],
  Step.prime 534739,
  Step.gap 534764 534799 133691 534764 [(5689, 534766, 23), (881, 534767, 303), (5689, 534766, 70)],
  Step.gap 534770 534799 267391 534782 [(178261, 534783, 1)],
  Step.prime 534799, Step.prime 534827, Step.prime 534851, Step.prime 534857,
  Step.prime 534883, Step.prime 534889
]
private lemma cert_chunk5 : checkChunk 533327 chunk5 534889 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 534913, Step.prime 534931, Step.prime 534949, Step.prime 534971,
  Step.gap 534984 535013 267497 534994 [(178333, 534999, 1)],
  Step.prime 535013, Step.prime 535037, Step.prime 535061,
  Step.gap 535070 535099 267541 535082 [(178361, 535083, 1)],
  Step.prime 535099, Step.prime 535123, Step.prime 535151, Step.prime 535169,
  Step.prime 535193, Step.prime 535219, Step.prime 535243,
  Step.gap 535244 535273 267629 535258 [(178417, 535251, 1)],
  Step.prime 535273,
  Step.gap 535274 535303 267649 535298 [(107057, 535285, 2)],
  Step.prime 535303, Step.prime 535319, Step.prime 535333, Step.prime 535361,
  Step.prime 535387, Step.prime 535399,
  Step.gap 535426 535481 267713 535426 [(499, 535427, 536)],
  Step.gap 535452 535481 267727 535454 [(1459, 535453, 183)],
  Step.prime 535481, Step.prime 535499, Step.prime 535523, Step.prime 535547,
  Step.prime 535573, Step.prime 535589, Step.prime 535609, Step.prime 535637,
  Step.prime 535663, Step.prime 535679, Step.prime 535697, Step.prime 535709,
  Step.prime 535727, Step.prime 535751, Step.prime 535771, Step.prime 535793,
  Step.prime 535811,
  Step.gap 535820 535849 267913 535826 [(178613, 535839, 1)],
  Step.prime 535849, Step.prime 535861, Step.prime 535879,
  Step.gap 535890 535919 89317 535902 [(24359, 535898, 3), (24359, 535898, 7), (11909, 535905, 22), (24359, 535898, 14), (24359, 535898, 18)],
  Step.prime 535919, Step.prime 535943, Step.prime 535967, Step.prime 535991,
  Step.prime 536017, Step.prime 536023, Step.prime 536051, Step.prime 536069,
  Step.prime 536087, Step.prime 536111,
  Step.gap 536112 536141 268069 536138 [(107227, 536135, 2)],
  Step.prime 536141, Step.prime 536149,
  Step.gap 536160 536189 89363 536178 [(67021, 536168, 1), (67021, 536168, 2), (28219, 536161, 9), (67021, 536168, 5), (67021, 536168, 6)],
  Step.prime 536189, Step.prime 536213, Step.prime 536233, Step.prime 536243,
  Step.prime 536267, Step.prime 536293, Step.prime 536311, Step.prime 536323,
  Step.gap 536324 536353 268171 536342 [(178781, 536343, 1)],
  Step.prime 536353, Step.prime 536377, Step.prime 536399, Step.prime 536423,
  Step.prime 536449, Step.prime 536467, Step.prime 536491, Step.prime 536513,
  Step.prime 536533, Step.prime 536561, Step.prime 536563
]
private lemma cert_chunk6 : checkChunk 534889 chunk6 536563 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.gap 536564 536593 268291 536582 [(178859, 536577, 1)],
  Step.prime 536593, Step.prime 536621, Step.prime 536633, Step.prime 536651,
  Step.prime 536677, Step.prime 536699, Step.prime 536719, Step.prime 536743,
  Step.prime 536771, Step.prime 536791, Step.prime 536803,
  Step.gap 536810 536839 178939 536817 [(134207, 536828, 1), (134207, 536828, 2)],
  Step.prime 536839, Step.prime 536867, Step.prime 536891, Step.prime 536917,
  Step.prime 536933, Step.prime 536953, Step.prime 536971, Step.prime 536999,
  Step.prime 537023, Step.prime 537041, Step.prime 537067, Step.prime 537091,
  Step.gap 537098 537127 179033 537099 [(67139, 537112, 2), (67139, 537112, 5)],
  Step.prime 537127, Step.prime 537143, Step.prime 537169, Step.prime 537197,
  Step.prime 537221, Step.prime 537241, Step.prime 537269, Step.prime 537287,
  Step.prime 537307, Step.prime 537331, Step.prime 537347, Step.prime 537373,
  Step.prime 537401, Step.prime 537413,
  Step.gap 537441 537497 268721 537442 [(7789, 537441, 34)],
  Step.gap 537468 537497 44789 537468 [(13109, 537469, 3), (13109, 537469, 6), (13109, 537469, 10), (13109, 537469, 13), (13109, 537469, 17), (13109, 537469, 20), (13109, 537469, 23), (13109, 537469, 27), (13109, 537469, 30), (13109, 537469, 34), (13109, 537469, 37)],
  Step.prime 537497,
  Step.gap 537498 537527 268759 537518 [(179173, 537519, 1)],
  Step.prime 537527, Step.prime 537547, Step.prime 537569, Step.prime 537587,
  Step.prime 537611, Step.prime 537637, Step.prime 537661, Step.prime 537679,
  Step.prime 537703, Step.prime 537709,
  Step.gap 537710 537739 268861 537722 [(179243, 537729, 1)],
  Step.prime 537739, Step.prime 537749, Step.prime 537773, Step.prime 537793,
  Step.prime 537811,
  Step.gap 537812 537841 268913 537826 [(107563, 537815, 2)],
  Step.prime 537841, Step.prime 537853, Step.prime 537877, Step.prime 537899,
  Step.prime 537919, Step.prime 537941,
  Step.gap 537962 537991 179321 537963 [(33623, 537968, 5), (33623, 537968, 10)],
  Step.prime 537991, Step.prime 538019,
  Step.gap 538020 538049 269023 538046 [(107609, 538045, 2)],
  Step.prime 538049, Step.prime 538073, Step.prime 538093, Step.prime 538121,
  Step.prime 538147, Step.prime 538163,
  Step.gap 538170 538199 269089 538178 [(179393, 538179, 1)],
  Step.prime 538199, Step.prime 538201,
  Step.gap 538218 538247 179407 538221 [(21529, 538225, 8), (21529, 538225, 16)],
  Step.prime 538247, Step.prime 538267
]
private lemma cert_chunk7 : checkChunk 536563 chunk7 538267 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 538283, Step.prime 538309, Step.prime 538333, Step.prime 538357,
  Step.prime 538367,
  Step.gap 538368 538397 269189 538378 [(179461, 538383, 1)],
  Step.prime 538397, Step.prime 538423,
  Step.gap 538428 538457 269221 538442 [(179483, 538449, 1)],
  Step.prime 538457, Step.prime 538481, Step.prime 538487, Step.prime 538513,
  Step.prime 538529, Step.prime 538553, Step.prime 538579, Step.prime 538597,
  Step.prime 538621, Step.prime 538649, Step.prime 538651,
  Step.gap 538668 538697 134669 538676 [(89779, 538674, 1), (31687, 538679, 8), (89779, 538674, 4)],
  Step.prime 538697, Step.prime 538723, Step.prime 538751, Step.prime 538777,
  Step.prime 538801, Step.prime 538829, Step.prime 538841,
  Step.gap 538842 538871 269431 538862 [(179623, 538869, 1)],
  Step.prime 538871, Step.prime 538877,
  Step.gap 538892 538921 179633 538899 [(48991, 538901, 3), (48991, 538901, 7)],
  Step.prime 538921, Step.prime 538943,
  Step.gap 538958 538987 179657 538971 [(134741, 538964, 1), (134741, 538964, 2)],
  Step.prime 538987, Step.prime 539009,
  Step.gap 539010 539039 269519 539038 [(179671, 539013, 1)],
  Step.prime 539039, Step.prime 539047,
  Step.gap 539060 539089 179689 539067 [(41467, 539071, 4), (41467, 539071, 8)],
  Step.prime 539089, Step.prime 539113, Step.prime 539141, Step.prime 539167,
  Step.prime 539171,
  Step.gap 539178 539207 269597 539194 [(107839, 539195, 2)],
  Step.prime 539207, Step.prime 539233, Step.prime 539261, Step.prime 539269,
  Step.prime 539293, Step.prime 539321, Step.prime 539347, Step.prime 539351,
  Step.gap 539360 539389 269683 539366 [(107873, 539365, 2)],
  Step.prime 539389, Step.prime 539401,
  Step.gap 539418 539447 269713 539426 [(179807, 539421, 1)],
  Step.prime 539447, Step.prime 539449,
  Step.gap 539450 539479 179821 539463 [(134867, 539468, 1), (134867, 539468, 2)],
  Step.prime 539479, Step.prime 539507, Step.prime 539533,
  Step.gap 539544 539573 269779 539558 [(179849, 539547, 1)],
  Step.prime 539573,
  Step.gap 539592 539621 38543 539602 [(31741, 539597, 1), (31741, 539597, 2), (31741, 539597, 3), (31741, 539597, 4), (31741, 539597, 6), (31741, 539597, 7), (31741, 539597, 8), (31741, 539597, 9), (31741, 539597, 10), (31741, 539597, 12), (31741, 539597, 13), (31741, 539597, 14), (31741, 539597, 15)],
  Step.prime 539621, Step.prime 539641, Step.prime 539663, Step.prime 539687,
  Step.prime 539713, Step.prime 539729, Step.prime 539743, Step.prime 539761,
  Step.prime 539783, Step.prime 539797,
  Step.gap 539808 539837 179939 539817 [(67477, 539816, 2), (67477, 539816, 5)],
  Step.prime 539837, Step.prime 539863, Step.prime 539881, Step.prime 539899
]
private lemma cert_chunk8 : checkChunk 538267 chunk8 539899 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 539921, Step.prime 539947,
  Step.gap 539964 539993 269987 539974 [(179989, 539967, 1)],
  Step.prime 539993,
  Step.gap 540012 540041 180007 540021 [(33751, 540016, 5), (33751, 540016, 10)],
  Step.prime 540041, Step.prime 540061, Step.prime 540079, Step.prime 540101,
  Step.prime 540121, Step.prime 540149, Step.prime 540173, Step.prime 540187,
  Step.prime 540203, Step.prime 540217, Step.prime 540233, Step.prime 540251,
  Step.prime 540271, Step.prime 540283, Step.prime 540307,
  Step.gap 540314 540343 270167 540334 [(60037, 540333, 4)],
  Step.prime 540343, Step.prime 540367, Step.prime 540391,
  Step.gap 540404 540433 270209 540418 [(180137, 540411, 1)],
  Step.prime 540433, Step.prime 540461, Step.prime 540469,
  Step.gap 540480 540509 270241 540482 [(180161, 540483, 1)],
  Step.prime 540509, Step.prime 540517, Step.prime 540541, Step.prime 540559,
  Step.prime 540587, Step.prime 540613, Step.prime 540629,
  Step.gap 540648 540677 270329 540658 [(108131, 540655, 2)],
  Step.prime 540677, Step.prime 540703, Step.prime 540713,
  Step.gap 540722 540751 270371 540742 [(180247, 540741, 1)],
  Step.prime 540751, Step.prime 540779, Step.prime 540803, Step.prime 540823,
  Step.prime 540851, Step.prime 540877, Step.prime 540901, Step.prime 540907,
  Step.gap 540932 540961 180311 540933 [(108187, 540935, 1), (108187, 540935, 3)],
  Step.prime 540961, Step.prime 540989, Step.prime 541007, Step.prime 541027,
  Step.prime 541049, Step.prime 541061, Step.prime 541087, Step.prime 541097,
  Step.gap 541100 541129 270563 541126 [(180371, 541113, 1)],
  Step.prime 541129, Step.prime 541153, Step.prime 541181, Step.prime 541201,
  Step.prime 541217, Step.prime 541237, Step.prime 541249, Step.prime 541271,
  Step.prime 541283, Step.prime 541309,
  Step.gap 541310 541339 270667 541334 [(180437, 541311, 1)],
  Step.prime 541339, Step.prime 541363, Step.prime 541391, Step.prime 541417,
  Step.prime 541439, Step.prime 541447, Step.prime 541469, Step.prime 541483,
  Step.prime 541511, Step.prime 541537, Step.prime 541549, Step.prime 541577,
  Step.prime 541589
]
private lemma cert_chunk9 : checkChunk 539899 chunk9 541589 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 541613, Step.prime 541631, Step.prime 541657, Step.prime 541669,
  Step.prime 541693, Step.prime 541721, Step.prime 541727,
  Step.gap 541730 541759 135433 541732 [(108347, 541735, 1), (108347, 541735, 2), (108347, 541735, 3)],
  Step.prime 541759, Step.prime 541781, Step.prime 541799, Step.prime 541817,
  Step.prime 541837, Step.prime 541859,
  Step.gap 541860 541889 270937 541874 [(180629, 541887, 1)],
  Step.prime 541889, Step.prime 541901, Step.prime 541927, Step.prime 541951,
  Step.prime 541967, Step.prime 541993, Step.prime 542021, Step.prime 542027,
  Step.prime 542053, Step.prime 542081, Step.prime 542093, Step.prime 542119,
  Step.prime 542141, Step.prime 542167, Step.prime 542189, Step.prime 542207,
  Step.prime 542219, Step.prime 542237, Step.prime 542263, Step.prime 542281,
  Step.prime 542299, Step.prime 542323,
  Step.gap 542342 542371 41719 542347 [(11299, 542352, 3), (11299, 542352, 7), (11299, 542352, 11), (11299, 542352, 14), (11299, 542352, 18), (11299, 542352, 22), (11299, 542352, 25), (11299, 542352, 29), (11299, 542352, 33), (11299, 542352, 36), (11299, 542352, 40), (11299, 542352, 44)],
  Step.prime 542371,
  Step.gap 542372 542401 180799 542397 [(135599, 542396, 1), (135599, 542396, 2)],
  Step.prime 542401,
  Step.gap 542412 542441 271211 542422 [(77489, 542423, 3)],
  Step.prime 542441, Step.prime 542467, Step.prime 542489, Step.prime 542497,
  Step.prime 542519, Step.prime 542539, Step.prime 542567, Step.prime 542587,
  Step.prime 542603,
  Step.gap 542631 542683 67829 542632 [(947, 542631, 71), (947, 542631, 143), (947, 542631, 214), (947, 542631, 286), (947, 542631, 358), (947, 542631, 429), (947, 542631, 501)],
  Step.gap 542649 542683 180883 542649 [(10853, 542650, 16), (10853, 542650, 33)],
  Step.gap 542654 542683 271333 542666 [(108533, 542665, 2)],
  Step.prime 542683, Step.prime 542693, Step.prime 542719, Step.prime 542747,
  Step.prime 542771, Step.prime 542797, Step.prime 542821, Step.prime 542837,
  Step.gap 542844 542873 271429 542858 [(180949, 542847, 1)],
  Step.prime 542873, Step.prime 542891, Step.prime 542911, Step.prime 542939,
  Step.prime 542951,
  Step.gap 542952 542981 271489 542978 [(60331, 542979, 4)],
  Step.prime 542981, Step.prime 542999, Step.prime 543019, Step.prime 543029,
  Step.gap 543032 543061 271517 543034 [(181019, 543057, 1)],
  Step.prime 543061,
  Step.gap 543068 543097 60343 543087 [(38791, 543074, 1), (38791, 543074, 3), (38791, 543074, 4), (38791, 543074, 6), (38791, 543074, 7), (38791, 543074, 9), (38791, 543074, 10), (38791, 543074, 12)],
  Step.prime 543097, Step.prime 543113, Step.prime 543139, Step.prime 543163,
  Step.prime 543187, Step.prime 543203, Step.prime 543227
]
private lemma cert_chunk10 : checkChunk 541589 chunk10 543227 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 543253, Step.prime 543281, Step.prime 543307, Step.prime 543313,
  Step.prime 543341, Step.prime 543359, Step.prime 543383, Step.prime 543407,
  Step.prime 543427,
  Step.gap 543434 543463 271723 543446 [(60383, 543447, 4)],
  Step.prime 543463,
  Step.gap 543468 543497 181157 543471 [(77641, 543487, 2), (77641, 543487, 4)],
  Step.prime 543497, Step.prime 543509,
  Step.gap 543510 543539 271769 543538 [(108707, 543535, 2)],
  Step.prime 543539, Step.prime 543553,
  Step.gap 543564 543593 271787 543574 [(181193, 543579, 1)],
  Step.prime 543593, Step.prime 543617, Step.prime 543637, Step.prime 543661,
  Step.prime 543689, Step.prime 543713,
  Step.gap 543736 543769 67967 543736 [(16477, 543741, 4), (16477, 543741, 8), (16477, 543741, 12), (16477, 543741, 16), (16477, 543741, 20), (16477, 543741, 24), (16477, 543741, 28)],
  Step.gap 543740 543769 271879 543758 [(181253, 543759, 1)],
  Step.prime 543769, Step.prime 543797, Step.prime 543811, Step.prime 543827,
  Step.prime 543853, Step.prime 543877, Step.prime 543901, Step.prime 543929,
  Step.gap 543938 543967 271969 543938 [(108791, 543955, 2)],
  Step.prime 543967, Step.prime 543971, Step.prime 543997, Step.prime 544021,
  Step.prime 544031,
  Step.gap 544058 544097 272029 544058 [(991, 544059, 274)],
  Step.gap 544068 544097 272039 544078 [(181361, 544083, 1)],
  Step.prime 544097, Step.prime 544123, Step.prime 544139,
  Step.gap 544142 544171 181387 544161 [(32009, 544153, 5), (32009, 544153, 11)],
  Step.prime 544171, Step.prime 544199, Step.prime 544223,
  Step.gap 544230 544259 49477 544247 [(23663, 544249, 2), (23663, 544249, 4), (23663, 544249, 6), (23663, 544249, 8), (23663, 544249, 10), (23663, 544249, 12), (23663, 544249, 14), (23663, 544249, 16), (23663, 544249, 18), (23663, 544249, 20)],
  Step.prime 544259, Step.prime 544279,
  Step.gap 544304 544367 34019 544304 [(2287, 544306, 14), (2287, 544306, 29), (2287, 544306, 44), (2287, 544306, 59), (2287, 544306, 74), (2287, 544306, 89), (2287, 544306, 104), (313, 544307, 869), (2287, 544306, 133), (2287, 544306, 148), (2287, 544306, 163), (2287, 544306, 178), (2287, 544306, 193), (2287, 544306, 208), (2287, 544306, 223)],
  Step.gap 544332 544367 45361 544332 [(2377, 544333, 19), (2377, 544333, 38), (2377, 544333, 57), (2377, 544333, 76), (2377, 544333, 95), (2377, 544333, 114), (2377, 544333, 133), (2377, 544333, 152), (2377, 544333, 171), (2377, 544333, 190), (2377, 544333, 209)],
  Step.gap 544338 544367 272179 544358 [(108869, 544345, 2)],
  Step.prime 544367, Step.prime 544373, Step.prime 544399, Step.prime 544403,
  Step.prime 544429, Step.prime 544451, Step.prime 544477, Step.prime 544501,
  Step.prime 544517, Step.prime 544543, Step.prime 544549,
  Step.gap 544572 544601 272287 544574 [(2399, 544573, 113)],
  Step.prime 544601, Step.prime 544627, Step.prime 544651, Step.prime 544667,
  Step.gap 544670 544699 272347 544694 [(77813, 544691, 3)],
  Step.prime 544699, Step.prime 544727,
  Step.gap 544728 544757 272369 544738 [(108949, 544745, 2)],
  Step.prime 544757, Step.prime 544781, Step.prime 544807, Step.prime 544813,
  Step.prime 544837, Step.prime 544861, Step.prime 544889, Step.prime 544903
]
private lemma cert_chunk11 : checkChunk 543227 chunk11 544903 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 544927, Step.prime 544937, Step.prime 544963, Step.prime 544979,
  Step.gap 544994 545023 181669 545007 [(109001, 545005, 1), (109001, 545005, 3)],
  Step.prime 545023, Step.prime 545033, Step.prime 545057, Step.prime 545063,
  Step.prime 545089, Step.prime 545117, Step.prime 545143, Step.prime 545161,
  Step.prime 545189, Step.prime 545213, Step.prime 545239, Step.prime 545267,
  Step.prime 545291,
  Step.gap 545300 545329 272659 545318 [(109063, 545315, 2)],
  Step.prime 545329,
  Step.gap 545342 545371 136337 545348 [(38953, 545342, 3), (28703, 545357, 9), (38953, 545342, 10)],
  Step.prime 545371, Step.prime 545387,
  Step.gap 545400 545429 136351 545404 [(90901, 545406, 1), (60601, 545409, 4), (90901, 545406, 4)],
  Step.prime 545429, Step.prime 545449, Step.prime 545477, Step.prime 545497,
  Step.prime 545521, Step.prime 545549, Step.prime 545551, Step.prime 545579,
  Step.prime 545599, Step.prime 545621, Step.prime 545647, Step.prime 545663,
  Step.gap 545682 545711 136421 545684 [(90947, 545682, 1), (32099, 545683, 8), (90947, 545682, 4)],
  Step.prime 545711, Step.prime 545731, Step.prime 545759, Step.prime 545773,
  Step.prime 545791,
  Step.gap 545798 545827 272903 545806 [(5869, 545817, 46)],
  Step.prime 545827, Step.prime 545843, Step.prime 545863, Step.prime 545873,
  Step.prime 545899, Step.prime 545917, Step.prime 545939, Step.prime 545959,
  Step.gap 545972 546001 272989 545978 [(41999, 545987, 6)],
  Step.prime 546001, Step.prime 546019, Step.prime 546047, Step.prime 546071,
  Step.prime 546097, Step.prime 546109, Step.prime 546137, Step.prime 546151,
  Step.prime 546179, Step.prime 546197, Step.prime 546211, Step.prime 546239,
  Step.prime 546263, Step.prime 546289, Step.prime 546317, Step.prime 546341,
  Step.prime 546367, Step.prime 546391,
  Step.gap 546413 546461 78059 546413 [(9421, 546418, 8), (9421, 546418, 16), (9421, 546418, 24), (9421, 546418, 33), (9421, 546418, 41), (9421, 546418, 49)],
  Step.gap 546432 546461 26021 546441 [(21017, 546442, 1), (21017, 546442, 2), (21017, 546442, 3), (21017, 546442, 4), (21017, 546442, 6), (21017, 546442, 7), (21017, 546442, 8), (21017, 546442, 9), (21017, 546442, 11), (21017, 546442, 12), (21017, 546442, 13), (21017, 546442, 14), (21017, 546442, 16), (21017, 546442, 17), (21017, 546442, 18), (21017, 546442, 19), (21017, 546442, 21), (21017, 546442, 22), (21017, 546442, 23), (21017, 546442, 24)],
  Step.prime 546461, Step.prime 546479,
  Step.gap 546480 546509 273253 546506 [(182167, 546501, 1)],
  Step.prime 546509, Step.prime 546523, Step.prime 546547, Step.prime 546569,
  Step.prime 546587, Step.prime 546613, Step.prime 546631, Step.prime 546643
]
private lemma cert_chunk12 : checkChunk 544903 chunk12 546643 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 546671, Step.prime 546691, Step.prime 546719, Step.prime 546739,
  Step.gap 546752 546781 136691 546764 [(91127, 546762, 1), (36451, 546765, 7), (91127, 546762, 4)],
  Step.prime 546781,
  Step.gap 546808 546841 68351 546808 [(1657, 546810, 41), (1657, 546810, 82), (1657, 546810, 123), (569, 546809, 480), (1657, 546810, 206), (1657, 546810, 247), (1657, 546810, 288)],
  Step.gap 546812 546841 182279 546837 [(136709, 546836, 1), (136709, 546836, 2)],
  Step.prime 546841, Step.prime 546869, Step.prime 546893, Step.prime 546919,
  Step.prime 546947, Step.prime 546967, Step.prime 546977,
  Step.gap 546978 547007 273503 547006 [(182333, 546999, 1)],
  Step.prime 547007, Step.prime 547021, Step.prime 547037, Step.prime 547061,
  Step.prime 547087, Step.prime 547103, Step.prime 547121, Step.prime 547139,
  Step.gap 547142 547171 182389 547167 [(109433, 547165, 1), (109433, 547165, 3)],
  Step.prime 547171,
  Step.gap 547194 547223 91199 547194 [(9949, 547195, 9), (9949, 547195, 18), (9949, 547195, 27), (9949, 547195, 36), (9949, 547195, 45)],
  Step.prime 547223, Step.prime 547249, Step.prime 547273, Step.prime 547301,
  Step.prime 547321,
  Step.gap 547328 547357 182443 547329 [(109469, 547345, 1), (109469, 547345, 3)],
  Step.prime 547357, Step.prime 547373, Step.prime 547399, Step.prime 547411,
  Step.gap 547412 547441 273719 547438 [(182473, 547419, 1)],
  Step.prime 547441, Step.prime 547453, Step.prime 547471, Step.prime 547499,
  Step.prime 547513, Step.prime 547537, Step.prime 547559, Step.prime 547583,
  Step.prime 547609, Step.prime 547627, Step.prime 547643, Step.prime 547663,
  Step.prime 547681, Step.prime 547709, Step.prime 547727, Step.prime 547753,
  Step.prime 547769, Step.prime 547787,
  Step.gap 547788 547817 273901 547802 [(182603, 547809, 1)],
  Step.prime 547817, Step.prime 547831, Step.prime 547853, Step.prime 547871,
  Step.prime 547889, Step.prime 547909,
  Step.gap 547922 547951 273967 547934 [(182641, 547923, 1)],
  Step.prime 547951, Step.prime 547957,
  Step.gap 547970 547999 182659 547977 [(136993, 547972, 1), (136993, 547972, 2)],
  Step.prime 547999, Step.prime 548003,
  Step.gap 548010 548039 274007 548014 [(32237, 548029, 8)],
  Step.prime 548039, Step.prime 548059, Step.prime 548083, Step.prime 548099,
  Step.prime 548123, Step.prime 548143, Step.prime 548153,
  Step.gap 548160 548189 274081 548162 [(78311, 548177, 3)],
  Step.prime 548189, Step.prime 548213, Step.prime 548239, Step.prime 548263,
  Step.prime 548291
]
private lemma cert_chunk13 : checkChunk 546643 chunk13 548291 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 548309, Step.prime 548323, Step.prime 548351, Step.prime 548371,
  Step.prime 548399, Step.prime 548423, Step.prime 548441, Step.prime 548461,
  Step.prime 548489, Step.prime 548503, Step.prime 548521, Step.prime 548543,
  Step.prime 548567, Step.prime 548591,
  Step.gap 548594 548623 274301 548602 [(182867, 548601, 1)],
  Step.prime 548623, Step.prime 548629, Step.prime 548657, Step.prime 548677,
  Step.prime 548693, Step.prime 548719,
  Step.gap 548720 548749 274361 548722 [(36583, 548745, 7)],
  Step.prime 548749, Step.prime 548771, Step.prime 548791,
  Step.gap 548798 548827 274403 548806 [(182933, 548799, 1)],
  Step.prime 548827, Step.prime 548851, Step.prime 548869, Step.prime 548897,
  Step.prime 548909, Step.prime 548927, Step.prime 548953, Step.prime 548963,
  Step.gap 548972 549001 274489 548978 [(78427, 548989, 3)],
  Step.prime 549001, Step.prime 549023, Step.prime 549037,
  Step.gap 549042 549071 274529 549058 [(78437, 549059, 3)],
  Step.prime 549071, Step.prime 549097, Step.prime 549121, Step.prime 549149,
  Step.prime 549169, Step.prime 549193, Step.prime 549221, Step.prime 549247,
  Step.prime 549259, Step.prime 549281,
  Step.gap 549284 549313 137321 549284 [(109859, 549295, 1), (109859, 549295, 2), (109859, 549295, 3)],
  Step.prime 549313, Step.prime 549331,
  Step.gap 549350 549379 274679 549358 [(183119, 549357, 1)],
  Step.prime 549379, Step.prime 549403, Step.prime 549431, Step.prime 549449,
  Step.gap 549452 549481 274739 549478 [(183151, 549453, 1)],
  Step.prime 549481, Step.prime 549509, Step.prime 549533, Step.prime 549553,
  Step.prime 549569, Step.prime 549589, Step.prime 549607, Step.prime 549623,
  Step.prime 549649, Step.prime 549667, Step.prime 549691, Step.prime 549719,
  Step.prime 549739, Step.prime 549767,
  Step.gap 549788 549817 183263 549789 [(137447, 549788, 1), (137447, 549788, 2)],
  Step.prime 549817, Step.prime 549839, Step.prime 549863, Step.prime 549883,
  Step.prime 549911, Step.prime 549937, Step.prime 549949, Step.prime 549977,
  Step.prime 549979, Step.prime 550007
]
private lemma cert_chunk14 : checkChunk 548291 chunk14 550000 = true := by
  decide +kernel

private theorem erdos_677_m_525000_to_549999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 525000 ≤ m) (hm_hi : m < 550000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 526627
  · exact checkChunk_sound chunk0 525000 526627 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 528317
    · exact checkChunk_sound chunk1 526627 528317 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 529999
      · exact checkChunk_sound chunk2 528317 529999 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 531701
        · exact checkChunk_sound chunk3 529999 531701 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 533327
          · exact checkChunk_sound chunk4 531701 533327 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 534889
            · exact checkChunk_sound chunk5 533327 534889 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 536563
              · exact checkChunk_sound chunk6 534889 536563 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 538267
                · exact checkChunk_sound chunk7 536563 538267 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 539899
                  · exact checkChunk_sound chunk8 538267 539899 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 541589
                    · exact checkChunk_sound chunk9 539899 541589 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 543227
                      · exact checkChunk_sound chunk10 541589 543227 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 544903
                        · exact checkChunk_sound chunk11 543227 544903 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 546643
                          · exact checkChunk_sound chunk12 544903 546643 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 548291
                            · exact checkChunk_sound chunk13 546643 548291 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 548291 550000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_525000_to_549999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
