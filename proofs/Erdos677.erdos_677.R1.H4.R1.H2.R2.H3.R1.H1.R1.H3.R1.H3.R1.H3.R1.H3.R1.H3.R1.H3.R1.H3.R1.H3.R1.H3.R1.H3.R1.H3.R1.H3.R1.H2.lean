import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [625000, 650000)` for all `29 <= k` using a 1283-step
prime-ladder and multi-witness gap certificate (1065 prime steps, 218 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 405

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 651000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 405) * (3 + 2 * 405) := by omega
    have hnodiv := noDivFrom_sound n 405 3 h (by omega) hbound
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
    decide (p2 < 651000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 651000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 651000) &&
    isPrimeFast pNext &&
    decide (p1 < 651000) && isPrimeFast p1 &&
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
  Step.prime 625007, Step.prime 625033, Step.prime 625057, Step.prime 625063,
  Step.prime 625087, Step.prime 625111, Step.prime 625133,
  Step.gap 625140 625169 312581 625162 [(208387, 625161, 1)],
  Step.prime 625169, Step.prime 625187, Step.prime 625213, Step.prime 625237,
  Step.prime 625253, Step.prime 625279, Step.prime 625307, Step.prime 625319,
  Step.prime 625343, Step.prime 625369, Step.prime 625397, Step.prime 625409,
  Step.gap 625422 625451 104239 625434 [(78179, 625432, 1), (78179, 625432, 2), (69493, 625437, 4), (78179, 625432, 5), (78179, 625432, 6)],
  Step.prime 625451, Step.prime 625477, Step.prime 625489, Step.prime 625517,
  Step.prime 625543,
  Step.gap 625560 625589 125113 625565 [(44683, 625562, 2), (44683, 625562, 5), (44683, 625562, 8), (44683, 625562, 11)],
  Step.prime 625589, Step.prime 625609, Step.prime 625637, Step.prime 625663,
  Step.gap 625668 625697 312841 625682 [(23173, 625671, 13)],
  Step.prime 625697, Step.prime 625699,
  Step.gap 625727 625763 32933 625727 [(3259, 625728, 10), (3259, 625728, 20), (3259, 625728, 30), (3259, 625728, 40), (3259, 625728, 50), (3259, 625728, 60), (3259, 625728, 70), (3259, 625728, 80), (3259, 625728, 90), (3259, 625728, 101), (3259, 625728, 111), (3259, 625728, 121), (3259, 625728, 131), (3259, 625728, 141), (3259, 625728, 151), (3259, 625728, 161), (3259, 625728, 171), (3259, 625728, 181)],
  Step.gap 625734 625763 156437 625748 [(125149, 625745, 1), (125149, 625745, 2), (125149, 625745, 3)],
  Step.prime 625763, Step.prime 625789, Step.prime 625811, Step.prime 625837,
  Step.prime 625861, Step.prime 625883, Step.prime 625909, Step.prime 625927,
  Step.prime 625943, Step.prime 625969, Step.prime 625997, Step.prime 626011,
  Step.prime 626033, Step.prime 626051, Step.prime 626063,
  Step.gap 626084 626113 208697 626091 [(156521, 626084, 1), (156521, 626084, 2)],
  Step.prime 626113, Step.prime 626117,
  Step.gap 626118 626147 89449 626143 [(56921, 626131, 1), (56921, 626131, 3), (56921, 626131, 4), (56921, 626131, 6), (56921, 626131, 7), (56921, 626131, 9)],
  Step.prime 626147, Step.prime 626173, Step.prime 626201, Step.prime 626207,
  Step.gap 626210 626239 313109 626218 [(208739, 626217, 1)],
  Step.prime 626239, Step.prime 626261,
  Step.gap 626286 626317 104381 626286 [(10267, 626287, 10), (10267, 626287, 20), (10267, 626287, 30), (10267, 626287, 40), (10267, 626287, 50)],
  Step.gap 626288 626317 313153 626306 [(125261, 626305, 2)],
  Step.prime 626317, Step.prime 626341, Step.prime 626363, Step.prime 626389,
  Step.prime 626393,
  Step.gap 626414 626443 313211 626422 [(208807, 626421, 1)],
  Step.prime 626443,
  Step.gap 626448 626477 78307 626456 [(56951, 626461, 1), (56951, 626461, 2), (56951, 626461, 4), (56951, 626461, 5), (56951, 626461, 6), (56951, 626461, 8), (56951, 626461, 9)],
  Step.prime 626477, Step.prime 626489,
  Step.gap 626490 626519 313249 626498 [(208837, 626511, 1)],
  Step.prime 626519, Step.prime 626539,
  Step.gap 626552 626581 156641 626564 [(125311, 626555, 1), (125311, 626555, 2), (125311, 626555, 3)],
  Step.prime 626581, Step.prime 626609, Step.prime 626629,
  Step.gap 626634 626663 313321 626642 [(125329, 626645, 2)],
  Step.prime 626663, Step.prime 626687, Step.prime 626713, Step.prime 626741
]

private lemma cert_chunk0 : checkChunk 625000 chunk0 626741 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 626761, Step.prime 626783, Step.prime 626809, Step.prime 626837,
  Step.prime 626861, Step.prime 626887,
  Step.gap 626888 626917 208963 626889 [(156727, 626908, 1), (156727, 626908, 2)],
  Step.prime 626917, Step.prime 626929, Step.prime 626953, Step.prime 626963,
  Step.prime 626987,
  Step.gap 626988 627017 313507 627014 [(208997, 626991, 1)],
  Step.prime 627017, Step.prime 627041, Step.prime 627059, Step.prime 627083,
  Step.prime 627101, Step.prime 627119, Step.prime 627139, Step.prime 627163,
  Step.prime 627191, Step.prime 627217, Step.prime 627227, Step.prime 627251,
  Step.prime 627271, Step.prime 627293, Step.prime 627301, Step.prime 627329,
  Step.prime 627353, Step.prime 627379, Step.prime 627391,
  Step.gap 627404 627433 78427 627416 [(57037, 627407, 1), (57037, 627407, 2), (57037, 627407, 4), (57037, 627407, 5), (57037, 627407, 6), (57037, 627407, 8), (57037, 627407, 9)],
  Step.prime 627433, Step.prime 627449,
  Step.gap 627450 627479 313739 627478 [(209159, 627477, 1)],
  Step.prime 627479, Step.prime 627491, Step.prime 627511,
  Step.gap 627512 627541 313763 627526 [(209179, 627537, 1)],
  Step.prime 627541, Step.prime 627559,
  Step.gap 627564 627593 313783 627566 [(209189, 627567, 1)],
  Step.prime 627593, Step.prime 627619, Step.prime 627643, Step.prime 627667,
  Step.prime 627673,
  Step.gap 627680 627709 313849 627698 [(209233, 627699, 1)],
  Step.prime 627709, Step.prime 627733, Step.prime 627749, Step.prime 627773,
  Step.prime 627799, Step.prime 627811,
  Step.gap 627812 627841 313909 627818 [(89689, 627823, 3)],
  Step.prime 627841, Step.prime 627859,
  Step.gap 627872 627901 156971 627884 [(48299, 627887, 3), (48299, 627887, 6), (48299, 627887, 9)],
  Step.prime 627901, Step.prime 627919, Step.prime 627947, Step.prime 627973,
  Step.gap 627984 628013 313997 627994 [(209333, 627999, 1)],
  Step.prime 628013, Step.prime 628037, Step.prime 628063,
  Step.gap 628064 628093 209359 628077 [(157019, 628076, 1), (157019, 628076, 2)],
  Step.prime 628093, Step.prime 628097,
  Step.gap 628098 628127 314063 628126 [(209371, 628113, 1)],
  Step.prime 628127, Step.prime 628139,
  Step.gap 628142 628171 314077 628154 [(209381, 628143, 1)],
  Step.prime 628171, Step.prime 628193, Step.prime 628219, Step.prime 628231,
  Step.gap 628232 628261 314129 628258 [(125651, 628255, 2)],
  Step.prime 628261, Step.prime 628289, Step.prime 628301, Step.prime 628319,
  Step.gap 628328 628357 314173 628346 [(209449, 628347, 1)],
  Step.prime 628357, Step.prime 628379
]

private lemma cert_chunk1 : checkChunk 626741 chunk1 628379 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 628399, Step.prime 628427, Step.prime 628447,
  Step.gap 628448 628477 314233 628466 [(125693, 628465, 2)],
  Step.prime 628477, Step.prime 628499,
  Step.gap 628518 628547 314263 628526 [(16987, 628519, 18)],
  Step.prime 628547, Step.prime 628561, Step.prime 628583, Step.prime 628591,
  Step.gap 628616 628651 78577 628616 [(10477, 628620, 7), (10139, 628618, 15), (10477, 628620, 22), (5563, 628619, 56), (10477, 628620, 37), (10139, 628618, 46), (10477, 628620, 52)],
  Step.gap 628622 628651 209543 628629 [(57149, 628639, 3), (57149, 628639, 7)],
  Step.prime 628651, Step.prime 628679, Step.prime 628699, Step.prime 628721,
  Step.gap 628724 628753 209581 628743 [(157181, 628724, 1), (157181, 628724, 2)],
  Step.prime 628753, Step.prime 628781, Step.prime 628801, Step.prime 628819,
  Step.prime 628841, Step.prime 628861, Step.prime 628877,
  Step.gap 628880 628909 314453 628906 [(125777, 628885, 2)],
  Step.prime 628909, Step.prime 628937, Step.prime 628939,
  Step.gap 628944 628973 125791 628955 [(104827, 628962, 1), (104827, 628962, 2), (104827, 628962, 3), (104827, 628962, 4)],
  Step.prime 628973, Step.prime 628997, Step.prime 629023, Step.prime 629029,
  Step.gap 629030 629059 314527 629054 [(37003, 629051, 8)],
  Step.prime 629059, Step.prime 629081,
  Step.gap 629084 629113 314549 629098 [(209701, 629103, 1)],
  Step.prime 629113, Step.prime 629137, Step.prime 629143, Step.prime 629171,
  Step.prime 629177, Step.prime 629203,
  Step.gap 629214 629243 209743 629229 [(157307, 629228, 1), (157307, 629228, 2)],
  Step.prime 629243, Step.prime 629263, Step.prime 629281,
  Step.gap 629282 629311 314651 629302 [(209767, 629301, 1)],
  Step.prime 629311, Step.prime 629339, Step.prime 629351, Step.prime 629371,
  Step.prime 629383, Step.prime 629411, Step.prime 629429, Step.prime 629449,
  Step.prime 629467, Step.prime 629491, Step.prime 629513, Step.prime 629537,
  Step.gap 629538 629567 314779 629558 [(209851, 629553, 1)],
  Step.prime 629567, Step.prime 629593, Step.prime 629617, Step.prime 629623,
  Step.gap 629624 629653 314813 629626 [(125929, 629645, 2)],
  Step.prime 629653,
  Step.gap 629654 629683 314827 629654 [(209887, 629661, 1)],
  Step.prime 629683, Step.prime 629711, Step.prime 629737, Step.prime 629747,
  Step.prime 629773, Step.prime 629779, Step.prime 629807, Step.prime 629819,
  Step.prime 629843, Step.prime 629861, Step.prime 629873, Step.prime 629899,
  Step.prime 629927, Step.prime 629939, Step.prime 629963, Step.prime 629989,
  Step.prime 630017
]

private lemma cert_chunk2 : checkChunk 628379 chunk2 630017 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 630043, Step.prime 630067,
  Step.gap 630072 630101 315047 630094 [(210031, 630093, 1)],
  Step.prime 630101, Step.prime 630127, Step.prime 630151, Step.prime 630169,
  Step.prime 630197,
  Step.gap 630200 630229 315109 630218 [(210071, 630213, 1)],
  Step.prime 630229, Step.prime 630247, Step.prime 630263, Step.prime 630281,
  Step.prime 630307, Step.prime 630319,
  Step.gap 630320 630349 210113 630339 [(126067, 630335, 1), (126067, 630335, 3)],
  Step.prime 630349, Step.prime 630353,
  Step.gap 630362 630391 315181 630362 [(210127, 630381, 1)],
  Step.prime 630391,
  Step.gap 630404 630433 210139 630417 [(90059, 630413, 2), (90059, 630413, 4)],
  Step.prime 630433, Step.prime 630451, Step.prime 630473, Step.prime 630493,
  Step.prime 630521, Step.prime 630529,
  Step.gap 630530 630559 315269 630538 [(126107, 630535, 2)],
  Step.prime 630559, Step.prime 630587, Step.prime 630613,
  Step.gap 630630 630659 126127 630635 [(105107, 630642, 1), (105107, 630642, 2), (105107, 630642, 3), (105107, 630642, 4)],
  Step.prime 630659, Step.prime 630677, Step.prime 630701, Step.prime 630719,
  Step.prime 630737,
  Step.gap 630755 630797 126151 630755 [(20347, 630757, 6), (20347, 630757, 12), (20347, 630757, 18), (20347, 630757, 24)],
  Step.gap 630768 630797 315389 630778 [(210257, 630771, 1)],
  Step.prime 630797, Step.prime 630823, Step.prime 630841, Step.prime 630863,
  Step.prime 630871, Step.prime 630899, Step.prime 630919, Step.prime 630941,
  Step.prime 630967,
  Step.gap 630968 630997 315493 630986 [(210323, 630969, 1)],
  Step.prime 630997, Step.prime 631013, Step.prime 631039, Step.prime 631061,
  Step.gap 631088 631121 70121 631089 [(39443, 631088, 1), (39443, 631088, 3), (39443, 631088, 5), (39443, 631088, 7), (39443, 631088, 8), (39443, 631088, 10), (39443, 631088, 12), (39443, 631088, 14)],
  Step.gap 631092 631121 315551 631102 [(126223, 631115, 2)],
  Step.prime 631121, Step.prime 631139, Step.prime 631157, Step.prime 631181,
  Step.prime 631187,
  Step.gap 631194 631223 315599 631198 [(210403, 631209, 1)],
  Step.prime 631223, Step.prime 631249, Step.prime 631273, Step.prime 631291,
  Step.prime 631307,
  Step.gap 631310 631339 210437 631311 [(157831, 631324, 1), (157831, 631324, 2)],
  Step.prime 631339, Step.prime 631361, Step.prime 631387, Step.prime 631409,
  Step.prime 631429, Step.prime 631457, Step.prime 631483, Step.prime 631507,
  Step.prime 631531, Step.prime 631559, Step.prime 631583, Step.prime 631597,
  Step.prime 631619, Step.prime 631643, Step.prime 631667, Step.prime 631681,
  Step.gap 631682 631711 315851 631702 [(126341, 631705, 2)],
  Step.prime 631711, Step.prime 631739
]

private lemma cert_chunk3 : checkChunk 630017 chunk3 631739 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 631753,
  Step.gap 631760 631789 315883 631766 [(23399, 631773, 13)],
  Step.prime 631789, Step.prime 631817, Step.prime 631843, Step.prime 631867,
  Step.prime 631889, Step.prime 631913, Step.prime 631937,
  Step.gap 631950 631979 315977 631954 [(42131, 631965, 7)],
  Step.prime 631979, Step.prime 631993,
  Step.gap 632000 632029 316003 632006 [(210671, 632013, 1)],
  Step.prime 632029, Step.prime 632053, Step.prime 632081, Step.prime 632101,
  Step.prime 632123, Step.prime 632147, Step.prime 632153,
  Step.gap 632160 632189 316087 632174 [(126433, 632165, 2)],
  Step.prime 632189, Step.prime 632209, Step.prime 632231, Step.prime 632257,
  Step.prime 632273, Step.prime 632299, Step.prime 632327, Step.prime 632353,
  Step.prime 632381, Step.prime 632393,
  Step.gap 632417 632447 37201 632417 [(2351, 632419, 15), (2351, 632419, 31), (2351, 632419, 47), (2351, 632419, 63), (2351, 632419, 79), (2351, 632419, 94), (2351, 632419, 110), (2351, 632419, 126), (2351, 632419, 142), (2351, 632419, 158), (2351, 632419, 174), (2351, 632419, 189), (2351, 632419, 205), (2351, 632419, 221), (2351, 632419, 237), (2351, 632419, 253)],
  Step.gap 632418 632447 316223 632446 [(210811, 632433, 1)],
  Step.prime 632447, Step.prime 632473, Step.prime 632501, Step.prime 632521,
  Step.gap 632528 632557 316271 632542 [(57503, 632533, 5)],
  Step.prime 632557, Step.prime 632561,
  Step.gap 632562 632591 316291 632582 [(210857, 632571, 1)],
  Step.prime 632591, Step.prime 632609, Step.prime 632629, Step.prime 632647,
  Step.prime 632669, Step.prime 632683, Step.prime 632699, Step.prime 632717,
  Step.prime 632743, Step.prime 632747, Step.prime 632773, Step.prime 632777,
  Step.gap 632784 632813 316403 632806 [(210929, 632787, 1)],
  Step.prime 632813, Step.prime 632839, Step.prime 632857, Step.prime 632881,
  Step.prime 632897, Step.prime 632923, Step.prime 632941,
  Step.gap 632942 632971 316471 632942 [(70327, 632943, 4)],
  Step.prime 632971, Step.prime 632993, Step.prime 633013, Step.prime 633037,
  Step.prime 633053, Step.prime 633079, Step.prime 633091,
  Step.gap 633104 633133 211039 633117 [(79139, 633112, 2), (79139, 633112, 5)],
  Step.prime 633133, Step.prime 633161, Step.prime 633187, Step.prime 633209,
  Step.prime 633221,
  Step.gap 633224 633253 316621 633242 [(12923, 633227, 24)],
  Step.prime 633253, Step.prime 633271, Step.prime 633287, Step.prime 633307,
  Step.prime 633317, Step.prime 633337, Step.prime 633359, Step.prime 633383,
  Step.prime 633407, Step.prime 633427
]

private lemma cert_chunk4 : checkChunk 631739 chunk4 633427 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 633449, Step.prime 633473, Step.prime 633497,
  Step.gap 633523 633559 57593 633523 [(8447, 633525, 6), (8447, 633525, 13), (8447, 633525, 20), (8447, 633525, 27), (8447, 633525, 34), (8447, 633525, 40), (8447, 633525, 47), (8447, 633525, 54), (8447, 633525, 61), (8447, 633525, 68)],
  Step.gap 633530 633559 316769 633538 [(211177, 633531, 1)],
  Step.prime 633559, Step.prime 633583, Step.prime 633599, Step.prime 633623,
  Step.prime 633649, Step.prime 633667,
  Step.gap 633694 633739 316847 633694 [(126739, 633695, 2)],
  Step.gap 633710 633739 316861 633722 [(211241, 633723, 1)],
  Step.prime 633739, Step.prime 633767, Step.prime 633793, Step.prime 633803,
  Step.prime 633823, Step.prime 633833,
  Step.gap 633848 633877 211283 633849 [(79231, 633848, 2), (79231, 633848, 5)],
  Step.prime 633877, Step.prime 633883,
  Step.gap 633894 633923 316951 633902 [(126781, 633905, 2)],
  Step.prime 633923, Step.prime 633943, Step.prime 633967, Step.prime 633991,
  Step.prime 634013, Step.prime 634031,
  Step.gap 634032 634061 317029 634058 [(211349, 634047, 1)],
  Step.prime 634061, Step.prime 634079, Step.prime 634103,
  Step.gap 634112 634141 317063 634126 [(211373, 634119, 1)],
  Step.prime 634141, Step.prime 634169, Step.prime 634187, Step.prime 634211,
  Step.prime 634237, Step.prime 634261, Step.prime 634279, Step.prime 634307,
  Step.prime 634331, Step.prime 634343, Step.prime 634367, Step.prime 634373,
  Step.prime 634397, Step.prime 634421, Step.prime 634441,
  Step.gap 634442 634471 317227 634454 [(57679, 634469, 5)],
  Step.prime 634471, Step.prime 634499, Step.prime 634523, Step.prime 634541,
  Step.prime 634567, Step.prime 634577, Step.prime 634603, Step.prime 634609,
  Step.gap 634614 634643 211543 634629 [(158657, 634628, 1), (158657, 634628, 2)],
  Step.prime 634643, Step.prime 634651, Step.prime 634679, Step.prime 634703,
  Step.prime 634727, Step.prime 634747, Step.prime 634759,
  Step.gap 634764 634793 45341 634774 [(33409, 634771, 1), (33409, 634771, 2), (33409, 634771, 4), (33409, 634771, 5), (33409, 634771, 6), (33409, 634771, 8), (33409, 634771, 9), (33409, 634771, 10), (33409, 634771, 12), (33409, 634771, 13), (33409, 634771, 14), (33409, 634771, 16), (33409, 634771, 17)],
  Step.prime 634793, Step.prime 634817, Step.prime 634841, Step.prime 634861,
  Step.prime 634871, Step.prime 634891, Step.prime 634903, Step.prime 634927,
  Step.prime 634943, Step.prime 634969, Step.prime 634979, Step.prime 635003,
  Step.prime 635021, Step.prime 635039, Step.prime 635057,
  Step.gap 635058 635087 317539 635078 [(211693, 635079, 1)],
  Step.prime 635087,
  Step.gap 635090 635119 317557 635114 [(57737, 635107, 5)],
  Step.prime 635119
]

private lemma cert_chunk5 : checkChunk 633427 chunk5 635119 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 635147, Step.prime 635149,
  Step.gap 635168 635197 317587 635174 [(211723, 635169, 1)],
  Step.prime 635197, Step.prime 635207,
  Step.gap 635220 635249 317617 635234 [(211741, 635223, 1)],
  Step.prime 635249, Step.prime 635267, Step.prime 635293, Step.prime 635317,
  Step.prime 635339, Step.prime 635363, Step.prime 635389, Step.prime 635413,
  Step.prime 635441, Step.prime 635461, Step.prime 635483, Step.prime 635507,
  Step.prime 635533,
  Step.gap 635534 635563 317777 635554 [(90793, 635551, 3)],
  Step.prime 635563, Step.prime 635567,
  Step.gap 635570 635599 317797 635594 [(211859, 635577, 1)],
  Step.prime 635599, Step.prime 635617, Step.prime 635639, Step.prime 635659,
  Step.gap 635660 635689 317839 635678 [(211891, 635673, 1)],
  Step.prime 635689, Step.prime 635711, Step.prime 635737,
  Step.gap 635748 635777 158941 635764 [(90823, 635761, 1), (90823, 635761, 3), (90823, 635761, 5)],
  Step.prime 635777, Step.prime 635801, Step.prime 635821, Step.prime 635849,
  Step.prime 635867, Step.prime 635893, Step.prime 635917, Step.prime 635939,
  Step.prime 635959, Step.prime 635983, Step.prime 635989, Step.prime 636017,
  Step.prime 636043, Step.prime 636071, Step.prime 636073,
  Step.gap 636078 636107 212029 636087 [(159023, 636092, 1), (159023, 636092, 2)],
  Step.prime 636107, Step.prime 636133, Step.prime 636149,
  Step.gap 636164 636193 212057 636171 [(63617, 636170, 3), (63617, 636170, 6)],
  Step.prime 636193, Step.prime 636217, Step.prime 636241, Step.prime 636263,
  Step.prime 636287, Step.prime 636313, Step.prime 636331, Step.prime 636359,
  Step.gap 636374 636403 318191 636382 [(127277, 636385, 2)],
  Step.prime 636403, Step.prime 636421,
  Step.gap 636440 636469 127289 636445 [(57859, 636449, 2), (57859, 636449, 4), (57859, 636449, 6), (57859, 636449, 8)],
  Step.prime 636469, Step.prime 636473, Step.prime 636499,
  Step.gap 636504 636533 318259 636518 [(127301, 636505, 2)],
  Step.prime 636533, Step.prime 636553, Step.prime 636569,
  Step.gap 636584 636613 318299 636598 [(6701, 636595, 47)],
  Step.prime 636613, Step.prime 636631, Step.prime 636653, Step.prime 636673,
  Step.prime 636697, Step.prime 636721, Step.prime 636749, Step.prime 636773,
  Step.prime 636781, Step.prime 636809, Step.prime 636829, Step.prime 636851,
  Step.prime 636877,
  Step.gap 636888 636917 212297 636891 [(159223, 636892, 1), (159223, 636892, 2)]
]

private lemma cert_chunk6 : checkChunk 635119 chunk6 636888 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 636917, Step.prime 636931, Step.prime 636953, Step.prime 636967,
  Step.prime 636983, Step.prime 637003,
  Step.gap 637030 637067 63703 637030 [(27697, 637031, 2), (27697, 637031, 4), (27697, 637031, 6), (27697, 637031, 9), (27697, 637031, 11), (27697, 637031, 13), (27697, 637031, 16), (27697, 637031, 18), (27697, 637031, 20)],
  Step.gap 637038 637067 318523 637046 [(212353, 637059, 1)],
  Step.prime 637067, Step.prime 637079, Step.prime 637097,
  Step.gap 637100 637129 318559 637118 [(212369, 637107, 1)],
  Step.prime 637129, Step.prime 637157, Step.prime 637171, Step.prime 637199,
  Step.prime 637201, Step.prime 637229, Step.prime 637243, Step.prime 637271,
  Step.prime 637297, Step.prime 637321, Step.prime 637349, Step.prime 637369,
  Step.prime 637379,
  Step.gap 637380 637409 318701 637402 [(212467, 637401, 1)],
  Step.prime 637409, Step.prime 637423, Step.prime 637447, Step.prime 637471,
  Step.prime 637499, Step.prime 637519, Step.prime 637543,
  Step.gap 637544 637573 318781 637562 [(91081, 637567, 3)],
  Step.prime 637573, Step.prime 637601, Step.prime 637627,
  Step.gap 637628 637657 318823 637646 [(127529, 637645, 2)],
  Step.prime 637657, Step.prime 637669, Step.prime 637691, Step.prime 637717,
  Step.prime 637729, Step.prime 637751, Step.prime 637771, Step.prime 637787,
  Step.gap 637788 637817 318907 637814 [(70867, 637803, 4)],
  Step.prime 637817, Step.prime 637841,
  Step.gap 637844 637873 159463 637852 [(91121, 637847, 1), (91121, 637847, 3), (91121, 637847, 5)],
  Step.prime 637873, Step.prime 637883, Step.prime 637909, Step.prime 637937,
  Step.prime 637939,
  Step.gap 637966 638023 45569 637966 [(13291, 637968, 3), (13291, 637968, 6), (13291, 637968, 10), (13291, 637968, 13), (13291, 637968, 17), (13291, 637968, 20), (983, 637967, 324), (13291, 637968, 27), (13291, 637968, 30), (13291, 637968, 34), (13291, 637968, 37), (13291, 637968, 41), (13291, 637968, 44)],
  Step.gap 637993 638023 42533 637995 [(37529, 637993, 1), (37529, 637993, 2), (37529, 637993, 3), (37529, 637993, 4), (37529, 637993, 5), (37529, 637993, 6), (37529, 637993, 7), (37529, 637993, 9), (37529, 637993, 10), (37529, 637993, 11), (37529, 637993, 12), (37529, 637993, 13), (37529, 637993, 14), (37529, 637993, 15)],
  Step.gap 637994 638023 319001 638002 [(212671, 638013, 1)],
  Step.prime 638023, Step.prime 638051, Step.prime 638063, Step.prime 638081,
  Step.gap 638088 638117 319049 638098 [(212701, 638103, 1)],
  Step.prime 638117, Step.prime 638123, Step.prime 638147, Step.prime 638171,
  Step.prime 638179, Step.prime 638201,
  Step.gap 638204 638233 159553 638212 [(127643, 638215, 1), (127643, 638215, 2), (127643, 638215, 3)],
  Step.prime 638233,
  Step.gap 638234 638263 319129 638258 [(127649, 638245, 2)],
  Step.prime 638263, Step.prime 638269,
  Step.gap 638274 638303 319147 638294 [(127657, 638285, 2)],
  Step.prime 638303, Step.prime 638327, Step.prime 638347, Step.prime 638371,
  Step.gap 638394 638423 127679 638395 [(8627, 638398, 14), (8627, 638398, 29), (8627, 638398, 44), (8627, 638398, 59)],
  Step.prime 638423, Step.prime 638437, Step.prime 638459, Step.prime 638467,
  Step.prime 638489, Step.prime 638501
]

private lemma cert_chunk7 : checkChunk 636888 chunk7 638501 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 638527,
  Step.gap 638538 638567 212851 638553 [(127711, 638555, 1), (127711, 638555, 3)],
  Step.prime 638567, Step.prime 638587,
  Step.gap 638592 638621 212869 638607 [(91229, 638603, 2), (91229, 638603, 4)],
  Step.prime 638621, Step.prime 638633,
  Step.gap 638634 638663 319327 638654 [(212881, 638643, 1)],
  Step.prime 638663, Step.prime 638689, Step.prime 638717, Step.prime 638719,
  Step.gap 638738 638767 91249 638743 [(79843, 638744, 1), (79843, 638744, 2), (79843, 638744, 3), (79843, 638744, 4), (79843, 638744, 5), (79843, 638744, 6)],
  Step.prime 638767,
  Step.gap 638772 638801 319391 638782 [(27773, 638779, 11)],
  Step.prime 638801, Step.prime 638819, Step.prime 638839, Step.prime 638861,
  Step.gap 638864 638893 319441 638882 [(14197, 638865, 22)],
  Step.prime 638893,
  Step.gap 638894 638923 319453 638906 [(212969, 638907, 1)],
  Step.prime 638923, Step.prime 638933, Step.prime 638959, Step.prime 638977,
  Step.prime 638999, Step.prime 639011,
  Step.gap 639014 639043 319519 639038 [(127807, 639035, 2)],
  Step.prime 639043, Step.prime 639053,
  Step.gap 639054 639083 319541 639082 [(213023, 639069, 1)],
  Step.prime 639083, Step.prime 639091,
  Step.gap 639108 639137 159779 639116 [(23671, 639117, 6), (23671, 639117, 13), (23671, 639117, 20)],
  Step.prime 639137, Step.prime 639157, Step.prime 639181,
  Step.gap 639182 639211 319601 639202 [(213067, 639201, 1)],
  Step.prime 639211,
  Step.gap 639224 639253 213079 639237 [(79903, 639224, 2), (79903, 639224, 5)],
  Step.prime 639253, Step.prime 639269,
  Step.gap 639270 639299 319639 639278 [(213097, 639291, 1)],
  Step.prime 639299, Step.prime 639311, Step.prime 639337, Step.prime 639361,
  Step.prime 639371, Step.prime 639391,
  Step.gap 639404 639433 213139 639417 [(159853, 639412, 1), (159853, 639412, 2)],
  Step.prime 639433, Step.prime 639451,
  Step.gap 639458 639487 319733 639466 [(27803, 639469, 11)],
  Step.prime 639487, Step.prime 639511, Step.prime 639533, Step.prime 639547,
  Step.prime 639571, Step.prime 639599, Step.prime 639601,
  Step.gap 639602 639631 319811 639622 [(213209, 639627, 1)],
  Step.prime 639631, Step.prime 639647, Step.prime 639671, Step.prime 639697,
  Step.prime 639719, Step.prime 639739, Step.prime 639757,
  Step.gap 639784 639833 79973 639784 [(15233, 639786, 5), (15233, 639786, 10), (15233, 639786, 15), (643, 639785, 497), (15233, 639786, 26), (15233, 639786, 31), (15233, 639786, 36)],
  Step.gap 639804 639833 30467 639807 [(20639, 639809, 1), (20639, 639809, 2), (20639, 639809, 4), (20639, 639809, 5), (20639, 639809, 7), (20639, 639809, 8), (20639, 639809, 10), (20639, 639809, 11), (20639, 639809, 13), (20639, 639809, 14), (20639, 639809, 16), (20639, 639809, 17), (20639, 639809, 19), (20639, 639809, 20), (20639, 639809, 22), (20639, 639809, 23), (20639, 639809, 25), (20639, 639809, 26), (20639, 639809, 28), (20639, 639809, 29)],
  Step.prime 639833, Step.prime 639857,
  Step.gap 639878 639907 58171 639881 [(24611, 639886, 2), (24611, 639886, 4), (24611, 639886, 7), (24611, 639886, 9), (24611, 639886, 11), (24611, 639886, 14), (24611, 639886, 16), (24611, 639886, 18), (24611, 639886, 21), (24611, 639886, 23)],
  Step.prime 639907, Step.prime 639911, Step.prime 639937, Step.prime 639959,
  Step.prime 639983, Step.prime 640009, Step.prime 640027, Step.prime 640049,
  Step.prime 640069,
  Step.gap 640070 640099 320041 640082 [(213361, 640083, 1)],
  Step.prime 640099
]

private lemma cert_chunk8 : checkChunk 638501 chunk8 640099 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 640127, Step.prime 640153, Step.prime 640163,
  Step.gap 640164 640193 320083 640166 [(213397, 640191, 1)],
  Step.prime 640193, Step.prime 640219, Step.prime 640247, Step.prime 640267,
  Step.prime 640279, Step.prime 640307, Step.prime 640333,
  Step.gap 640334 640363 320179 640358 [(213449, 640347, 1)],
  Step.prime 640363, Step.prime 640369,
  Step.gap 640382 640411 213461 640383 [(58217, 640387, 3), (58217, 640387, 7)],
  Step.prime 640411, Step.prime 640421,
  Step.gap 640428 640457 320219 640438 [(213481, 640443, 1)],
  Step.prime 640457, Step.prime 640483, Step.prime 640499,
  Step.gap 640500 640529 106753 640518 [(71167, 640503, 1), (58229, 640519, 3), (71167, 640503, 4), (58229, 640519, 7), (71167, 640503, 7)],
  Step.prime 640529, Step.prime 640531,
  Step.gap 640550 640579 128111 640555 [(106759, 640554, 1), (106759, 640554, 2), (106759, 640554, 3), (106759, 640554, 4)],
  Step.prime 640579, Step.prime 640589, Step.prime 640613, Step.prime 640631,
  Step.prime 640649, Step.prime 640669, Step.prime 640691,
  Step.gap 640698 640727 106783 640698 [(91529, 640703, 1), (91529, 640703, 2), (91529, 640703, 3), (91529, 640703, 4), (91529, 640703, 5)],
  Step.prime 640727, Step.prime 640741,
  Step.gap 640742 640771 320377 640754 [(213589, 640767, 1)],
  Step.prime 640771, Step.prime 640793,
  Step.gap 640808 640837 64081 640810 [(53401, 640812, 1), (53401, 640812, 2), (53401, 640812, 3), (53401, 640812, 4), (5879, 640811, 54), (53401, 640812, 7), (53401, 640812, 8), (53401, 640812, 9), (53401, 640812, 10)],
  Step.prime 640837, Step.prime 640859, Step.prime 640873, Step.prime 640901,
  Step.prime 640919, Step.prime 640943, Step.prime 640967, Step.prime 640993,
  Step.gap 641020 641051 32051 641020 [(5623, 641022, 5), (5623, 641022, 11), (5623, 641022, 17), (5623, 641022, 22), (5623, 641022, 28), (5623, 641022, 34), (5623, 641022, 39), (5623, 641022, 45), (5623, 641022, 51), (1447, 641021, 221), (5623, 641022, 62), (5623, 641022, 68), (5623, 641022, 74), (5623, 641022, 79), (5623, 641022, 85), (5623, 641022, 91), (5623, 641022, 96), (5623, 641022, 102), (5623, 641022, 108)],
  Step.gap 641022 641051 320521 641042 [(91577, 641039, 3)],
  Step.prime 641051, Step.prime 641077, Step.prime 641101, Step.prime 641129,
  Step.prime 641143, Step.prime 641167,
  Step.gap 641168 641197 320591 641182 [(213727, 641181, 1)],
  Step.prime 641197, Step.prime 641213, Step.prime 641239, Step.prime 641261,
  Step.prime 641287, Step.prime 641299, Step.prime 641327,
  Step.gap 641342 641371 91621 641347 [(71261, 641349, 1), (71261, 641349, 2), (71261, 641349, 3), (71261, 641349, 5), (71261, 641349, 6), (71261, 641349, 7)],
  Step.prime 641371, Step.prime 641387, Step.prime 641413, Step.prime 641441,
  Step.prime 641467, Step.prime 641491, Step.prime 641519, Step.prime 641521,
  Step.prime 641549, Step.prime 641551, Step.prime 641579, Step.prime 641581,
  Step.gap 641594 641623 128321 641605 [(24677, 641602, 5), (24677, 641602, 10), (24677, 641602, 15), (24677, 641602, 20)],
  Step.prime 641623, Step.prime 641639,
  Step.gap 641652 641681 320833 641666 [(213887, 641661, 1)],
  Step.prime 641681, Step.prime 641701, Step.prime 641713,
  Step.gap 641718 641747 320867 641734 [(128347, 641735, 2)],
  Step.prime 641747
]

private lemma cert_chunk9 : checkChunk 640099 chunk9 641747 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 641761, Step.prime 641789, Step.prime 641813, Step.prime 641833,
  Step.prime 641843, Step.prime 641867, Step.prime 641891, Step.prime 641909,
  Step.prime 641929,
  Step.gap 641930 641959 213977 641931 [(160483, 641932, 1), (160483, 641932, 2)],
  Step.prime 641959, Step.prime 641981,
  Step.gap 641982 642011 214003 642009 [(160499, 641996, 1), (160499, 641996, 2)],
  Step.prime 642011, Step.prime 642013,
  Step.gap 642020 642049 321017 642034 [(214009, 642027, 1)],
  Step.prime 642049, Step.prime 642077, Step.prime 642079,
  Step.gap 642084 642113 321053 642106 [(214033, 642099, 1)],
  Step.prime 642113, Step.prime 642133, Step.prime 642157, Step.prime 642163,
  Step.gap 642168 642197 321091 642182 [(214063, 642189, 1)],
  Step.prime 642197, Step.prime 642223, Step.prime 642247, Step.prime 642253,
  Step.prime 642281,
  Step.gap 642309 642359 64231 642310 [(853, 642309, 75), (853, 642309, 150), (853, 642309, 225), (853, 642309, 301), (853, 642309, 376), (853, 642309, 451), (853, 642309, 527), (853, 642309, 602), (853, 642309, 677)],
  Step.gap 642330 642359 321169 642338 [(128467, 642335, 2)],
  Step.prime 642359, Step.prime 642373,
  Step.gap 642374 642403 321199 642398 [(214133, 642399, 1)],
  Step.prime 642403, Step.prime 642427,
  Step.gap 642428 642457 321227 642454 [(214147, 642441, 1)],
  Step.prime 642457,
  Step.gap 642458 642487 321239 642478 [(91781, 642467, 3)],
  Step.prime 642487,
  Step.gap 642488 642517 321247 642494 [(214163, 642489, 1)],
  Step.prime 642517, Step.prime 642533, Step.prime 642557, Step.prime 642581,
  Step.gap 642584 642613 321301 642602 [(128521, 642605, 2)],
  Step.prime 642613, Step.prime 642623,
  Step.gap 642644 642673 321323 642646 [(91807, 642649, 3)],
  Step.prime 642673, Step.prime 642701,
  Step.gap 642708 642737 321359 642718 [(214243, 642729, 1)],
  Step.prime 642737, Step.prime 642739,
  Step.gap 642740 642769 321383 642766 [(128551, 642755, 2)],
  Step.prime 642769, Step.prime 642797, Step.prime 642809, Step.prime 642833,
  Step.prime 642853, Step.prime 642881, Step.prime 642907, Step.prime 642931,
  Step.prime 642953, Step.prime 642977, Step.prime 642997, Step.prime 643021,
  Step.prime 643043, Step.prime 643061, Step.prime 643087, Step.prime 643099,
  Step.prime 643121, Step.prime 643129,
  Step.gap 643154 643183 321577 643154 [(20747, 643157, 15)],
  Step.prime 643183, Step.prime 643199, Step.prime 643217, Step.prime 643243,
  Step.gap 643244 643273 321631 643262 [(71473, 643257, 4)],
  Step.prime 643273, Step.prime 643301, Step.prime 643303,
  Step.gap 643329 643369 64333 643330 [(53611, 643332, 1), (53611, 643332, 2), (53611, 643332, 3), (53611, 643332, 4), (23827, 643329, 13), (53611, 643332, 7), (53611, 643332, 8), (53611, 643332, 9), (53611, 643332, 10)],
  Step.gap 643340 643369 321679 643358 [(214451, 643353, 1)]
]

private lemma cert_chunk10 : checkChunk 641747 chunk10 643340 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 643369, Step.prime 643373,
  Step.gap 643374 643403 214463 643389 [(128677, 643385, 1), (128677, 643385, 3)],
  Step.prime 643403, Step.prime 643429, Step.prime 643457, Step.prime 643469,
  Step.prime 643493, Step.prime 643507, Step.prime 643523, Step.prime 643547,
  Step.prime 643567, Step.prime 643589,
  Step.gap 643590 643619 321799 643598 [(214531, 643593, 1)],
  Step.prime 643619, Step.prime 643639, Step.prime 643661, Step.prime 643681,
  Step.prime 643703, Step.prime 643729, Step.prime 643751,
  Step.gap 643752 643781 321889 643778 [(214589, 643767, 1)],
  Step.prime 643781,
  Step.gap 643809 643847 214603 643809 [(64381, 643810, 3), (64381, 643810, 6)],
  Step.gap 643818 643847 321911 643822 [(214607, 643821, 1)],
  Step.prime 643847, Step.prime 643873, Step.prime 643889,
  Step.gap 643890 643919 321949 643898 [(214639, 643917, 1)],
  Step.prime 643919, Step.prime 643927, Step.prime 643949, Step.prime 643969,
  Step.prime 643991, Step.prime 644009, Step.prime 644029, Step.prime 644057,
  Step.gap 644060 644089 322039 644078 [(214691, 644073, 1)],
  Step.prime 644089, Step.prime 644117, Step.prime 644143, Step.prime 644159,
  Step.prime 644173, Step.prime 644201, Step.prime 644227, Step.prime 644239,
  Step.prime 644261,
  Step.gap 644262 644291 322139 644278 [(214763, 644289, 1)],
  Step.prime 644291, Step.prime 644297,
  Step.gap 644298 644327 214771 644313 [(128861, 644305, 1), (128861, 644305, 3)],
  Step.prime 644327, Step.prime 644353, Step.prime 644381, Step.prime 644401,
  Step.prime 644411, Step.prime 644431, Step.prime 644447,
  Step.gap 644460 644489 322237 644474 [(30689, 644469, 10)],
  Step.prime 644489, Step.prime 644513, Step.prime 644531, Step.prime 644557,
  Step.prime 644569, Step.prime 644597, Step.prime 644617, Step.prime 644629,
  Step.prime 644653, Step.prime 644671, Step.prime 644687, Step.prime 644701,
  Step.prime 644729, Step.prime 644753, Step.prime 644767, Step.prime 644789,
  Step.prime 644801,
  Step.gap 644808 644837 322409 644818 [(214943, 644829, 1)],
  Step.prime 644837, Step.prime 644863, Step.prime 644881, Step.prime 644909,
  Step.prime 644933, Step.prime 644951, Step.prime 644977, Step.prime 644999
]

private lemma cert_chunk11 : checkChunk 643340 chunk11 644999 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 645023, Step.prime 645049, Step.prime 645077, Step.prime 645097,
  Step.gap 645102 645131 322559 645118 [(129023, 645115, 2)],
  Step.prime 645131, Step.prime 645149,
  Step.gap 645150 645179 322589 645178 [(215051, 645153, 1)],
  Step.prime 645179, Step.prime 645187,
  Step.gap 645204 645233 322607 645214 [(92173, 645211, 3)],
  Step.prime 645233, Step.prime 645257,
  Step.gap 645284 645313 43019 645285 [(18979, 645286, 2), (18979, 645286, 4), (18979, 645286, 6), (18979, 645286, 9), (18979, 645286, 11), (18979, 645286, 13), (18979, 645286, 15), (18979, 645286, 18), (18979, 645286, 20), (18979, 645286, 22), (18979, 645286, 24), (18979, 645286, 27), (18979, 645286, 29), (18979, 645286, 31)],
  Step.prime 645313, Step.prime 645329, Step.prime 645353, Step.prime 645367,
  Step.prime 645383, Step.prime 645409, Step.prime 645433, Step.prime 645443,
  Step.prime 645467, Step.prime 645493, Step.prime 645521, Step.prime 645529,
  Step.gap 645542 645571 322771 645542 [(215183, 645549, 1)],
  Step.prime 645571, Step.prime 645599, Step.prime 645611, Step.prime 645629,
  Step.prime 645649, Step.prime 645661, Step.prime 645683, Step.prime 645703,
  Step.prime 645727, Step.prime 645751, Step.prime 645763, Step.prime 645787,
  Step.prime 645803,
  Step.gap 645804 645833 215273 645819 [(161453, 645812, 1), (161453, 645812, 2)],
  Step.prime 645833, Step.prime 645857, Step.prime 645877, Step.prime 645901,
  Step.prime 645907,
  Step.gap 645908 645937 322963 645926 [(215309, 645927, 1)],
  Step.prime 645937, Step.prime 645941,
  Step.gap 645944 645973 215317 645951 [(129193, 645965, 1), (129193, 645965, 3)],
  Step.prime 645973, Step.prime 645979, Step.prime 646003, Step.prime 646027,
  Step.prime 646039, Step.prime 646067, Step.prime 646073, Step.prime 646099,
  Step.prime 646103,
  Step.gap 646118 646147 161531 646124 [(107687, 646122, 1), (5821, 646131, 55), (107687, 646122, 4)],
  Step.prime 646147, Step.prime 646169, Step.prime 646193, Step.prime 646199,
  Step.gap 646208 646237 92317 646219 [(80777, 646216, 1), (80777, 646216, 2), (80777, 646216, 3), (80777, 646216, 4), (80777, 646216, 5), (80777, 646216, 6)],
  Step.prime 646237, Step.prime 646259, Step.prime 646273, Step.prime 646301,
  Step.prime 646309,
  Step.gap 646310 646339 215443 646329 [(129263, 646315, 1), (129263, 646315, 3)],
  Step.prime 646339,
  Step.gap 646350 646379 161591 646364 [(34019, 646361, 4), (34019, 646361, 9), (34019, 646361, 14)],
  Step.prime 646379, Step.prime 646403, Step.prime 646423, Step.prime 646433,
  Step.prime 646453,
  Step.gap 646481 646519 107747 646482 [(58771, 646481, 1), (58771, 646481, 3), (58771, 646481, 5), (58771, 646481, 7), (58771, 646481, 9)],
  Step.gap 646490 646519 323251 646502 [(215503, 646509, 1)],
  Step.prime 646519, Step.prime 646543, Step.prime 646571, Step.prime 646577,
  Step.gap 646580 646609 215531 646593 [(92369, 646583, 2), (92369, 646583, 4)]
]

private lemma cert_chunk12 : checkChunk 644999 chunk12 646580 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 646609, Step.prime 646637, Step.prime 646643, Step.prime 646669,
  Step.prime 646687,
  Step.gap 646692 646721 129341 646705 [(92387, 646709, 1), (92387, 646709, 2), (92387, 646709, 4), (92387, 646709, 5)],
  Step.prime 646721,
  Step.gap 646728 646757 323371 646742 [(129347, 646735, 2)],
  Step.prime 646757, Step.prime 646781,
  Step.gap 646794 646823 129361 646805 [(92401, 646807, 1), (92401, 646807, 2), (92401, 646807, 4), (92401, 646807, 5)],
  Step.prime 646823, Step.prime 646843, Step.prime 646859, Step.prime 646883,
  Step.prime 646909, Step.prime 646937, Step.prime 646957, Step.prime 646981,
  Step.prime 646993, Step.prime 647011, Step.prime 647039, Step.prime 647057,
  Step.prime 647081, Step.prime 647099, Step.prime 647117, Step.prime 647131,
  Step.prime 647147, Step.prime 647161, Step.prime 647189, Step.prime 647209,
  Step.prime 647219,
  Step.gap 647232 647261 323623 647246 [(129449, 647245, 2)],
  Step.prime 647261, Step.prime 647263,
  Step.gap 647264 647293 323641 647282 [(129457, 647285, 2)],
  Step.prime 647293, Step.prime 647321, Step.prime 647341, Step.prime 647363,
  Step.prime 647371, Step.prime 647399, Step.prime 647417, Step.prime 647441,
  Step.prime 647453, Step.prime 647477, Step.prime 647503, Step.prime 647531,
  Step.prime 647557, Step.prime 647579, Step.prime 647593, Step.prime 647617,
  Step.prime 647641, Step.prime 647663, Step.prime 647687, Step.prime 647693,
  Step.prime 647719, Step.prime 647747, Step.prime 647771, Step.prime 647789,
  Step.prime 647809, Step.prime 647837, Step.prime 647861,
  Step.gap 647862 647891 323933 647866 [(215959, 647877, 1)],
  Step.prime 647891, Step.prime 647917,
  Step.gap 647922 647951 215981 647943 [(161983, 647932, 1), (161983, 647932, 2)],
  Step.prime 647951, Step.prime 647963, Step.prime 647987, Step.prime 648007,
  Step.prime 648029, Step.prime 648047, Step.prime 648073, Step.prime 648101,
  Step.prime 648119, Step.prime 648133,
  Step.gap 648144 648173 324073 648146 [(129631, 648155, 2)],
  Step.prime 648173, Step.prime 648199, Step.prime 648217, Step.prime 648239,
  Step.prime 648259, Step.prime 648283, Step.prime 648293
]

private lemma cert_chunk13 : checkChunk 646580 chunk13 648293 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 648317, Step.prime 648343, Step.prime 648371, Step.prime 648391,
  Step.gap 648404 648433 324209 648418 [(34127, 648413, 9)],
  Step.prime 648433, Step.prime 648449,
  Step.gap 648452 648481 324239 648478 [(216157, 648471, 1)],
  Step.prime 648481, Step.prime 648509,
  Step.gap 648534 648563 216179 648537 [(129707, 648535, 1), (129707, 648535, 3)],
  Step.prime 648563,
  Step.gap 648578 648607 324293 648586 [(49891, 648583, 6)],
  Step.prime 648607, Step.prime 648631, Step.prime 648653, Step.prime 648677,
  Step.prime 648689, Step.prime 648709, Step.prime 648731,
  Step.gap 648734 648763 129749 648745 [(30893, 648753, 4), (30893, 648753, 8), (30893, 648753, 12), (30893, 648753, 16)],
  Step.prime 648763, Step.prime 648779, Step.prime 648803,
  Step.gap 648812 648841 129763 648815 [(72091, 648819, 1), (72091, 648819, 3), (72091, 648819, 5), (72091, 648819, 7)],
  Step.prime 648841, Step.prime 648863, Step.prime 648889, Step.prime 648917,
  Step.prime 648937, Step.prime 648961, Step.prime 648971, Step.prime 648997,
  Step.prime 649007,
  Step.gap 649010 649039 324517 649034 [(129803, 649015, 2)],
  Step.prime 649039, Step.prime 649063, Step.prime 649087, Step.prime 649093,
  Step.gap 649094 649123 324557 649114 [(216373, 649119, 1)],
  Step.prime 649123, Step.prime 649151, Step.prime 649157, Step.prime 649183,
  Step.gap 649188 649217 216401 649203 [(129841, 649205, 1), (129841, 649205, 3)],
  Step.prime 649217,
  Step.gap 649232 649261 324619 649238 [(43283, 649245, 7)],
  Step.prime 649261, Step.prime 649283, Step.prime 649307, Step.prime 649321,
  Step.gap 649332 649361 324673 649346 [(38197, 649349, 8)],
  Step.prime 649361, Step.prime 649381, Step.prime 649403, Step.prime 649427,
  Step.gap 649428 649457 216481 649443 [(162359, 649436, 1), (162359, 649436, 2)],
  Step.prime 649457, Step.prime 649483, Step.prime 649511, Step.prime 649529,
  Step.prime 649541, Step.prime 649567, Step.prime 649577,
  Step.gap 649584 649613 324799 649598 [(129919, 649595, 2)],
  Step.prime 649613, Step.prime 649639, Step.prime 649661,
  Step.gap 649668 649697 324839 649678 [(129937, 649685, 2)],
  Step.prime 649697, Step.prime 649717, Step.prime 649739, Step.prime 649751,
  Step.prime 649777, Step.prime 649801, Step.prime 649829, Step.prime 649849,
  Step.prime 649877, Step.prime 649897, Step.prime 649921, Step.prime 649937,
  Step.gap 649940 649969 324983 649966 [(216653, 649959, 1)],
  Step.prime 649969, Step.prime 649991, Step.prime 650017
]

private lemma cert_chunk14 : checkChunk 648293 chunk14 650000 = true := by
  decide +kernel

private lemma erdos_677_m_625000_to_649999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 625000 ≤ m → m < 650000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 626741
  · exact checkChunk_sound chunk0 625000 626741 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 628379
    · exact checkChunk_sound chunk1 626741 628379 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 630017
      · exact checkChunk_sound chunk2 628379 630017 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 631739
        · exact checkChunk_sound chunk3 630017 631739 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 633427
          · exact checkChunk_sound chunk4 631739 633427 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 635119
            · exact checkChunk_sound chunk5 633427 635119 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 636888
              · exact checkChunk_sound chunk6 635119 636888 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 638501
                · exact checkChunk_sound chunk7 636888 638501 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 640099
                  · exact checkChunk_sound chunk8 638501 640099 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 641747
                    · exact checkChunk_sound chunk9 640099 641747 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 643340
                      · exact checkChunk_sound chunk10 641747 643340 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 644999
                        · exact checkChunk_sound chunk11 643340 644999 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 646580
                          · exact checkChunk_sound chunk12 644999 646580 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 648293
                            · exact checkChunk_sound chunk13 646580 648293 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 648293 650000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_625000_to_649999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
