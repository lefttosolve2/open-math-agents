import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [600000, 625000)` for all `29 <= k` using a 1250-step
prime-ladder and multi-witness gap certificate (1055 prime steps, 195 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 400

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 626000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 400) * (3 + 2 * 400) := by omega
    have hnodiv := noDivFrom_sound n 400 3 h (by omega) hbound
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
    decide (p2 < 626000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 626000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 626000) &&
    isPrimeFast pNext &&
    decide (p1 < 626000) && isPrimeFast p1 &&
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
  Step.prime 600011,
  Step.gap 600014 600043 300017 600034 [(200009, 600027, 1)],
  Step.prime 600043, Step.prime 600071, Step.prime 600091, Step.prime 600109,
  Step.gap 600136 600167 75017 600136 [(3469, 600137, 21), (3469, 600137, 43), (3469, 600137, 64), (3469, 600137, 86), (3469, 600137, 108), (3469, 600137, 129), (3469, 600137, 151)],
  Step.gap 600138 600167 300073 600146 [(66683, 600147, 4)],
  Step.prime 600167, Step.prime 600169,
  Step.gap 600174 600203 300089 600178 [(200063, 600189, 1)],
  Step.prime 600203, Step.prime 600221, Step.prime 600247, Step.prime 600269,
  Step.prime 600293, Step.prime 600319, Step.prime 600337, Step.prime 600361,
  Step.prime 600371,
  Step.gap 600372 600401 300193 600386 [(200131, 600393, 1)],
  Step.prime 600401, Step.prime 600421, Step.prime 600449, Step.prime 600469,
  Step.prime 600487,
  Step.gap 600488 600517 300247 600494 [(200171, 600513, 1)],
  Step.prime 600517, Step.prime 600529, Step.prime 600557, Step.prime 600577,
  Step.prime 600601, Step.prime 600623, Step.prime 600641, Step.prime 600659,
  Step.prime 600673, Step.prime 600701, Step.prime 600727, Step.prime 600751,
  Step.gap 600762 600791 200257 600771 [(150193, 600772, 1), (150193, 600772, 2)],
  Step.prime 600791,
  Step.gap 600794 600823 300397 600794 [(200273, 600819, 1)],
  Step.prime 600823, Step.prime 600841, Step.prime 600857, Step.prime 600883,
  Step.prime 600893,
  Step.gap 600902 600931 120181 600905 [(100153, 600918, 1), (100153, 600918, 2), (100153, 600918, 3), (100153, 600918, 4)],
  Step.prime 600931, Step.prime 600959, Step.prime 600983,
  Step.gap 600992 601021 300499 600998 [(120199, 600995, 2)],
  Step.prime 601021, Step.prime 601043, Step.prime 601067, Step.prime 601093,
  Step.gap 601098 601127 300557 601114 [(200371, 601113, 1)],
  Step.prime 601127, Step.prime 601147,
  Step.gap 601158 601187 300583 601166 [(120233, 601165, 2)],
  Step.prime 601187, Step.prime 601207, Step.prime 601231, Step.prime 601259,
  Step.prime 601283, Step.prime 601309, Step.prime 601333, Step.prime 601357,
  Step.prime 601379, Step.prime 601397, Step.prime 601423, Step.prime 601451,
  Step.prime 601457,
  Step.gap 601458 601487 300743 601486 [(120293, 601465, 2)],
  Step.prime 601487, Step.prime 601507,
  Step.gap 601512 601541 300761 601522 [(85933, 601531, 3)],
  Step.prime 601541, Step.prime 601543,
  Step.gap 601560 601589 66841 601569 [(50131, 601572, 1), (50131, 601572, 2), (5519, 601571, 36), (50131, 601572, 5), (50131, 601572, 6), (5519, 601571, 72), (50131, 601572, 9), (50131, 601572, 10)],
  Step.prime 601589, Step.prime 601607, Step.prime 601631, Step.prime 601651
]

private lemma cert_chunk0 : checkChunk 600000 chunk0 601651 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 601669, Step.prime 601697, Step.prime 601717,
  Step.gap 601718 601747 300869 601738 [(200579, 601737, 1)],
  Step.prime 601747, Step.prime 601771,
  Step.gap 601772 601801 300893 601786 [(200597, 601791, 1)],
  Step.prime 601801, Step.prime 601823, Step.prime 601849, Step.prime 601873,
  Step.prime 601897, Step.prime 601903,
  Step.gap 601914 601943 300961 601922 [(200639, 601917, 1)],
  Step.prime 601943, Step.prime 601969, Step.prime 601981,
  Step.gap 602000 602029 120401 602005 [(66889, 602001, 1), (66889, 602001, 3), (66889, 602001, 5), (66889, 602001, 7)],
  Step.prime 602029, Step.prime 602057, Step.prime 602083, Step.prime 602111,
  Step.prime 602137, Step.prime 602153, Step.prime 602179, Step.prime 602201,
  Step.prime 602227, Step.prime 602233, Step.prime 602257, Step.prime 602279,
  Step.prime 602297, Step.prime 602321, Step.prime 602341, Step.prime 602351,
  Step.prime 602377, Step.prime 602401, Step.prime 602411, Step.prime 602431,
  Step.prime 602453, Step.prime 602479, Step.prime 602501, Step.prime 602521,
  Step.prime 602543, Step.prime 602551,
  Step.gap 602564 602593 60257 602570 [(54779, 602569, 1), (54779, 602569, 2), (54779, 602569, 3), (54779, 602569, 4), (54779, 602569, 5), (54779, 602569, 6), (54779, 602569, 7), (54779, 602569, 8), (54779, 602569, 9)],
  Step.prime 602593, Step.prime 602621, Step.prime 602647,
  Step.gap 602648 602677 301333 602666 [(200891, 602673, 1)],
  Step.prime 602677, Step.prime 602689, Step.prime 602717, Step.prime 602743,
  Step.prime 602759, Step.prime 602779, Step.prime 602801, Step.prime 602821,
  Step.prime 602839, Step.prime 602867, Step.prime 602891, Step.prime 602909,
  Step.prime 602929, Step.prime 602951, Step.prime 602977, Step.prime 602999,
  Step.prime 603023, Step.prime 603047,
  Step.gap 603048 603077 301531 603062 [(9001, 603067, 33)],
  Step.prime 603077, Step.prime 603103, Step.prime 603131, Step.prime 603149,
  Step.prime 603173, Step.prime 603191, Step.prime 603217, Step.prime 603227,
  Step.gap 603228 603257 301627 603254 [(120647, 603235, 2)],
  Step.prime 603257, Step.prime 603283, Step.prime 603311, Step.prime 603319,
  Step.gap 603320 603349 301673 603346 [(201107, 603321, 1)],
  Step.prime 603349,
  Step.gap 603360 603389 301681 603362 [(201121, 603363, 1)]
]

private lemma cert_chunk1 : checkChunk 601651 chunk1 603360 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 603389, Step.prime 603401,
  Step.gap 603402 603431 301711 603422 [(201139, 603417, 1)],
  Step.prime 603431, Step.prime 603457, Step.prime 603467, Step.prime 603487,
  Step.prime 603503, Step.prime 603529, Step.prime 603557, Step.prime 603569,
  Step.gap 603578 603607 301793 603586 [(201193, 603579, 1)],
  Step.prime 603607, Step.prime 603623, Step.prime 603641, Step.prime 603667,
  Step.prime 603689,
  Step.gap 603690 603719 201233 603699 [(150929, 603716, 1), (150929, 603716, 2)],
  Step.prime 603719, Step.prime 603739, Step.prime 603761, Step.prime 603781,
  Step.prime 603793, Step.prime 603821, Step.prime 603847, Step.prime 603859,
  Step.prime 603881, Step.prime 603907, Step.prime 603931, Step.prime 603949,
  Step.gap 603960 603989 150991 603964 [(60397, 603970, 2), (54907, 603977, 5), (60397, 603970, 7)],
  Step.prime 603989, Step.prime 604013, Step.prime 604031, Step.prime 604057,
  Step.prime 604073,
  Step.gap 604092 604171 50341 604092 [(9439, 604096, 5), (9439, 604096, 10), (3413, 604101, 44), (9439, 604096, 21), (9439, 604096, 26), (3413, 604101, 88), (9439, 604096, 37), (9439, 604096, 42), (3413, 604101, 132), (9439, 604096, 53), (9439, 604096, 58)],
  Step.gap 604115 604171 120823 604115 [(12329, 604121, 9), (12329, 604121, 19), (12329, 604121, 29), (12329, 604121, 39)],
  Step.gap 604141 604171 26267 604141 [(3923, 604142, 6), (3923, 604142, 13), (3923, 604142, 20), (3923, 604142, 26), (3923, 604142, 33), (3923, 604142, 40), (3923, 604142, 46), (3923, 604142, 53), (3923, 604142, 60), (3923, 604142, 66), (3923, 604142, 73), (3923, 604142, 80), (3923, 604142, 87), (3923, 604142, 93), (3923, 604142, 100), (3923, 604142, 107), (3923, 604142, 113), (3923, 604142, 120), (3923, 604142, 127), (3923, 604142, 133), (3923, 604142, 140), (3923, 604142, 147)],
  Step.gap 604142 604171 201389 604167 [(120833, 604165, 1), (120833, 604165, 3)],
  Step.prime 604171, Step.prime 604189,
  Step.gap 604194 604223 201403 604209 [(151051, 604204, 1), (151051, 604204, 2)],
  Step.prime 604223, Step.prime 604249, Step.prime 604277, Step.prime 604291,
  Step.prime 604319, Step.prime 604343, Step.prime 604369, Step.prime 604397,
  Step.prime 604411, Step.prime 604433, Step.prime 604441,
  Step.gap 604448 604477 302227 604454 [(86351, 604457, 3)],
  Step.prime 604477, Step.prime 604481,
  Step.gap 604488 604517 201499 604497 [(120899, 604495, 1), (120899, 604495, 3)],
  Step.prime 604517, Step.prime 604529, Step.prime 604547, Step.prime 604559,
  Step.prime 604579, Step.prime 604603, Step.prime 604619,
  Step.gap 604620 604649 302317 604634 [(201547, 604641, 1)],
  Step.prime 604649, Step.prime 604661,
  Step.gap 604668 604697 201557 604671 [(151171, 604684, 1), (151171, 604684, 2)],
  Step.prime 604697, Step.prime 604711, Step.prime 604733, Step.prime 604759,
  Step.prime 604787, Step.prime 604811, Step.prime 604837, Step.prime 604861,
  Step.prime 604883, Step.prime 604907, Step.prime 604931, Step.prime 604957,
  Step.prime 604973, Step.prime 604997, Step.prime 605023
]

private lemma cert_chunk2 : checkChunk 603360 chunk2 605023 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 605051, Step.prime 605071,
  Step.gap 605084 605113 151273 605092 [(121019, 605095, 1), (121019, 605095, 2), (121019, 605095, 3)],
  Step.prime 605113, Step.prime 605123, Step.prime 605147, Step.prime 605173,
  Step.prime 605191,
  Step.gap 605192 605221 302609 605218 [(201731, 605193, 1)],
  Step.prime 605221, Step.prime 605249, Step.prime 605261,
  Step.gap 605272 605309 75659 605272 [(21617, 605276, 3), (10259, 605281, 14), (21617, 605276, 10), (10259, 605281, 29), (21617, 605276, 17), (10259, 605281, 44), (21617, 605276, 24)],
  Step.gap 605280 605309 302647 605294 [(201767, 605301, 1)],
  Step.prime 605309, Step.prime 605333, Step.prime 605347, Step.prime 605369,
  Step.prime 605393, Step.prime 605413,
  Step.gap 605414 605443 302711 605422 [(201809, 605427, 1)],
  Step.prime 605443, Step.prime 605471, Step.prime 605497, Step.prime 605509,
  Step.prime 605533, Step.prime 605551, Step.prime 605573, Step.prime 605599,
  Step.prime 605617, Step.prime 605641,
  Step.gap 605658 605687 302833 605666 [(201889, 605667, 1)],
  Step.prime 605687, Step.prime 605707, Step.prime 605719,
  Step.gap 605746 605779 302873 605746 [(9041, 605747, 33)],
  Step.gap 605750 605779 201923 605769 [(121151, 605755, 1), (121151, 605755, 3)],
  Step.prime 605779, Step.prime 605789, Step.prime 605809, Step.prime 605837,
  Step.prime 605861, Step.prime 605887, Step.prime 605909, Step.prime 605933,
  Step.prime 605953, Step.prime 605977, Step.prime 605993, Step.prime 606017,
  Step.prime 606041, Step.prime 606059, Step.prime 606083, Step.prime 606091,
  Step.prime 606113, Step.prime 606131,
  Step.gap 606144 606173 303073 606146 [(202049, 606147, 1)],
  Step.prime 606173, Step.prime 606181,
  Step.gap 606194 606223 303097 606194 [(202067, 606201, 1)],
  Step.prime 606223, Step.prime 606251,
  Step.gap 606270 606299 303139 606278 [(24251, 606275, 12)],
  Step.prime 606299, Step.prime 606323, Step.prime 606341,
  Step.gap 606350 606379 202121 606363 [(121271, 606355, 1), (121271, 606355, 3)],
  Step.prime 606379, Step.prime 606383,
  Step.gap 606384 606413 202129 606387 [(151603, 606412, 1), (151603, 606412, 2)],
  Step.prime 606413, Step.prime 606433, Step.prime 606449,
  Step.gap 606464 606493 60647 606470 [(50539, 606468, 1), (50539, 606468, 2), (50539, 606468, 3), (50539, 606468, 4), (13477, 606465, 22), (50539, 606468, 7), (50539, 606468, 8), (50539, 606468, 9), (50539, 606468, 10)],
  Step.prime 606493, Step.prime 606521, Step.prime 606539, Step.prime 606559,
  Step.prime 606587, Step.prime 606607,
  Step.gap 606614 606643 303313 606626 [(121327, 606635, 2)],
  Step.prime 606643, Step.prime 606659, Step.prime 606673,
  Step.gap 606692 606721 202231 606693 [(151673, 606692, 1), (151673, 606692, 2)]
]

private lemma cert_chunk3 : checkChunk 605023 chunk3 606692 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 606721, Step.prime 606743, Step.prime 606757,
  Step.gap 606762 606791 303389 606778 [(121357, 606785, 2)],
  Step.prime 606791, Step.prime 606811, Step.prime 606839, Step.prime 606863,
  Step.gap 606870 606899 202291 606873 [(60689, 606890, 3), (60689, 606890, 6)],
  Step.prime 606899, Step.prime 606919, Step.prime 606943, Step.prime 606971,
  Step.prime 606997, Step.prime 607007,
  Step.gap 607008 607037 202343 607029 [(121403, 607015, 1), (121403, 607015, 3)],
  Step.prime 607037, Step.prime 607063, Step.prime 607091, Step.prime 607109,
  Step.prime 607129, Step.prime 607157, Step.prime 607181, Step.prime 607199,
  Step.prime 607219,
  Step.gap 607220 607249 303619 607238 [(202409, 607227, 1)],
  Step.prime 607249, Step.prime 607261,
  Step.gap 607272 607301 303643 607286 [(55207, 607277, 5)],
  Step.prime 607301, Step.prime 607319, Step.prime 607339, Step.prime 607363,
  Step.gap 607388 607417 151847 607388 [(8677, 607390, 17), (5897, 607391, 51), (8677, 607390, 52)],
  Step.prime 607417, Step.prime 607423,
  Step.gap 607442 607471 202481 607443 [(75931, 607448, 2), (75931, 607448, 5)],
  Step.prime 607471, Step.prime 607493, Step.prime 607517, Step.prime 607531,
  Step.prime 607549, Step.prime 607573, Step.prime 607583,
  Step.gap 607590 607619 303803 607606 [(67511, 607599, 4)],
  Step.prime 607619, Step.prime 607627,
  Step.gap 607638 607667 303827 607654 [(202549, 607647, 1)],
  Step.prime 607667, Step.prime 607681, Step.prime 607703, Step.prime 607727,
  Step.prime 607741, Step.prime 607769,
  Step.gap 607784 607813 121559 607795 [(37987, 607792, 3), (37987, 607792, 6), (37987, 607792, 9), (37987, 607792, 12)],
  Step.prime 607813, Step.prime 607837, Step.prime 607861, Step.prime 607889,
  Step.prime 607909, Step.prime 607933, Step.prime 607961, Step.prime 607967,
  Step.prime 607993, Step.prime 608011, Step.prime 608033,
  Step.gap 608058 608087 30403 608060 [(1319, 608059, 23), (1319, 608059, 46), (1319, 608059, 69), (1319, 608059, 92), (1319, 608059, 115), (1319, 608059, 138), (1319, 608059, 161), (1319, 608059, 184), (1319, 608059, 207), (1319, 608059, 230), (1319, 608059, 253), (1319, 608059, 276), (1319, 608059, 299), (1319, 608059, 322), (1319, 608059, 345), (1319, 608059, 368), (1319, 608059, 391), (1319, 608059, 414), (1319, 608059, 437)],
  Step.prime 608087, Step.prime 608099, Step.prime 608123, Step.prime 608147,
  Step.prime 608161, Step.prime 608177, Step.prime 608191, Step.prime 608213,
  Step.gap 608240 608269 202747 608241 [(7603, 608240, 26), (7603, 608240, 53)],
  Step.prime 608269, Step.prime 608297, Step.prime 608303,
  Step.gap 608310 608339 304163 608326 [(202777, 608331, 1)],
  Step.prime 608339, Step.prime 608359, Step.prime 608383, Step.prime 608411
]

private lemma cert_chunk4 : checkChunk 606692 chunk4 608411 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 608431, Step.prime 608459, Step.prime 608483, Step.prime 608497,
  Step.prime 608521, Step.prime 608527,
  Step.gap 608552 608581 121711 608555 [(10867, 608552, 11), (10867, 608552, 22), (10867, 608552, 33), (10867, 608552, 44)],
  Step.prime 608581, Step.prime 608609, Step.prime 608633, Step.prime 608659,
  Step.prime 608677, Step.prime 608701,
  Step.gap 608708 608737 304363 608726 [(202907, 608721, 1)],
  Step.prime 608737, Step.prime 608759, Step.prime 608767, Step.prime 608789,
  Step.gap 608790 608819 202933 608799 [(152203, 608812, 1), (152203, 608812, 2)],
  Step.prime 608819, Step.prime 608843, Step.prime 608863, Step.prime 608887,
  Step.prime 608903,
  Step.gap 608912 608941 304459 608918 [(202973, 608919, 1)],
  Step.prime 608941, Step.prime 608953, Step.prime 608977, Step.prime 608999,
  Step.gap 609014 609043 304511 609022 [(26479, 609017, 11)],
  Step.prime 609043, Step.prime 609071, Step.prime 609079, Step.prime 609107,
  Step.prime 609113,
  Step.gap 609114 609143 304561 609122 [(203039, 609117, 1)],
  Step.prime 609143, Step.prime 609163, Step.prime 609179, Step.prime 609199,
  Step.prime 609227, Step.prime 609253, Step.prime 609277, Step.prime 609289,
  Step.prime 609313, Step.prime 609337, Step.prime 609361, Step.prime 609379,
  Step.prime 609407, Step.prime 609421, Step.prime 609443, Step.prime 609461,
  Step.prime 609487, Step.prime 609509, Step.prime 609533, Step.prime 609541,
  Step.gap 609542 609571 304781 609562 [(203183, 609549, 1)],
  Step.prime 609571, Step.prime 609599, Step.prime 609619, Step.prime 609641,
  Step.gap 609644 609673 304831 609662 [(203221, 609663, 1)],
  Step.prime 609673, Step.prime 609701, Step.prime 609709,
  Step.gap 609714 609743 304867 609734 [(87103, 609721, 3)],
  Step.prime 609743, Step.prime 609757, Step.prime 609781, Step.prime 609809,
  Step.prime 609821,
  Step.gap 609830 609859 203279 609837 [(152461, 609844, 1), (152461, 609844, 2)],
  Step.prime 609859, Step.prime 609887, Step.prime 609913, Step.prime 609929,
  Step.gap 609950 609979 304979 609958 [(203317, 609951, 1)],
  Step.prime 609979, Step.prime 609997,
  Step.gap 610002 610031 203341 610023 [(152501, 610004, 1), (152501, 610004, 2)],
  Step.prime 610031,
  Step.gap 610034 610063 305029 610058 [(203353, 610059, 1)],
  Step.prime 610063
]

private lemma cert_chunk5 : checkChunk 608411 chunk5 610063 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 610081,
  Step.gap 610094 610123 305047 610094 [(122021, 610105, 2)],
  Step.prime 610123,
  Step.gap 610128 610157 305069 610138 [(203383, 610149, 1)],
  Step.prime 610157, Step.prime 610163, Step.prime 610187, Step.prime 610199,
  Step.prime 610219, Step.prime 610243, Step.prime 610271, Step.prime 610289,
  Step.prime 610301, Step.prime 610327, Step.prime 610339,
  Step.gap 610358 610391 43597 610358 [(15259, 610360, 2), (15259, 610360, 5), (15259, 610360, 8), (15259, 610360, 11), (15259, 610360, 14), (15259, 610360, 17), (14887, 610367, 20), (15259, 610360, 22), (15259, 610360, 25), (15259, 610360, 28), (15259, 610360, 31), (15259, 610360, 34), (15259, 610360, 37)],
  Step.gap 610362 610391 203461 610383 [(38149, 610384, 5), (38149, 610384, 10)],
  Step.prime 610391, Step.prime 610417, Step.prime 610439, Step.prime 610457,
  Step.prime 610469,
  Step.gap 610472 610501 305243 610486 [(122099, 610495, 2)],
  Step.prime 610501, Step.prime 610523, Step.prime 610543, Step.prime 610567,
  Step.prime 610583,
  Step.gap 610590 610619 305297 610594 [(203531, 610593, 1)],
  Step.prime 610619, Step.prime 610639, Step.prime 610667, Step.prime 610681,
  Step.prime 610703, Step.prime 610721, Step.prime 610741, Step.prime 610763,
  Step.prime 610787, Step.prime 610801, Step.prime 610829, Step.prime 610849,
  Step.prime 610877, Step.prime 610891, Step.prime 610919, Step.prime 610933,
  Step.prime 610957, Step.prime 610969, Step.prime 610993, Step.prime 611011,
  Step.prime 611033, Step.prime 611057, Step.prime 611081, Step.prime 611101,
  Step.prime 611113, Step.prime 611137, Step.prime 611147,
  Step.gap 611160 611189 305581 611162 [(35951, 611167, 8)],
  Step.prime 611189, Step.prime 611213,
  Step.gap 611228 611257 305621 611242 [(8609, 611239, 35)],
  Step.prime 611257, Step.prime 611279, Step.prime 611297, Step.prime 611323,
  Step.prime 611333,
  Step.gap 611359 611389 87337 611359 [(22643, 611361, 3), (22643, 611361, 7), (22643, 611361, 11), (22643, 611361, 15), (22643, 611361, 19), (22643, 611361, 23)],
  Step.gap 611360 611389 203789 611367 [(152843, 611372, 1), (152843, 611372, 2)],
  Step.prime 611389, Step.prime 611411, Step.prime 611419, Step.prime 611441,
  Step.prime 611467, Step.prime 611483, Step.prime 611497,
  Step.gap 611502 611531 305761 611522 [(87359, 611513, 3)],
  Step.prime 611531, Step.prime 611557, Step.prime 611561, Step.prime 611587,
  Step.prime 611603, Step.prime 611621, Step.prime 611641, Step.prime 611657
]

private lemma cert_chunk6 : checkChunk 610063 chunk6 611657 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 611671, Step.prime 611693, Step.prime 611707, Step.prime 611729,
  Step.prime 611753,
  Step.gap 611762 611791 203921 611763 [(152941, 611764, 1), (152941, 611764, 2)],
  Step.prime 611791, Step.prime 611803, Step.prime 611827, Step.prime 611839,
  Step.gap 611844 611873 305933 611866 [(203953, 611859, 1)],
  Step.prime 611873, Step.prime 611887, Step.prime 611903, Step.prime 611927,
  Step.prime 611953, Step.prime 611977, Step.prime 611999, Step.prime 612023,
  Step.prime 612049, Step.prime 612071, Step.prime 612083, Step.prime 612109,
  Step.prime 612137, Step.prime 612149, Step.prime 612173, Step.prime 612193,
  Step.prime 612217, Step.prime 612229,
  Step.gap 612230 612259 306121 612242 [(122449, 612245, 2)],
  Step.prime 612259, Step.prime 612263,
  Step.gap 612272 612301 306139 612278 [(40819, 612285, 7)],
  Step.prime 612301, Step.prime 612319, Step.prime 612341, Step.prime 612349,
  Step.prime 612377, Step.prime 612401, Step.prime 612407,
  Step.gap 612410 612439 306209 612418 [(204143, 612429, 1)],
  Step.prime 612439,
  Step.gap 612452 612481 204151 612453 [(153113, 612452, 1), (153113, 612452, 2)],
  Step.prime 612481, Step.prime 612497, Step.prime 612511,
  Step.gap 612524 612553 306263 612526 [(68059, 612531, 4)],
  Step.prime 612553,
  Step.gap 612554 612583 87511 612577 [(51047, 612564, 1), (51047, 612564, 3), (51047, 612564, 5), (51047, 612564, 6), (51047, 612564, 8), (51047, 612564, 10)],
  Step.prime 612583, Step.prime 612611, Step.prime 612637, Step.prime 612649,
  Step.prime 612671, Step.prime 612679,
  Step.gap 612684 612713 306349 612698 [(204233, 612699, 1)],
  Step.prime 612713, Step.prime 612737, Step.prime 612763, Step.prime 612791,
  Step.prime 612817, Step.prime 612841, Step.prime 612869, Step.prime 612889,
  Step.gap 612894 612923 306457 612914 [(204301, 612903, 1)],
  Step.prime 612923, Step.prime 612947, Step.prime 612971, Step.prime 612977,
  Step.gap 612978 613007 306503 613006 [(204331, 612993, 1)],
  Step.prime 613007, Step.prime 613013,
  Step.gap 613020 613049 306517 613034 [(36061, 613037, 8)],
  Step.prime 613049, Step.prime 613061,
  Step.gap 613068 613097 306541 613082 [(204361, 613083, 1)],
  Step.prime 613097, Step.prime 613099,
  Step.gap 613112 613141 306563 613126 [(204371, 613113, 1)],
  Step.prime 613141, Step.prime 613169, Step.prime 613189, Step.prime 613213
]

private lemma cert_chunk7 : checkChunk 611657 chunk7 613213 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 613231, Step.prime 613253, Step.prime 613279, Step.prime 613297,
  Step.gap 613308 613337 306661 613322 [(204439, 613317, 1)],
  Step.prime 613337, Step.prime 613363, Step.prime 613381,
  Step.gap 613392 613421 306703 613406 [(87629, 613403, 3)],
  Step.prime 613421, Step.prime 613447, Step.prime 613471, Step.prime 613499,
  Step.prime 613523, Step.prime 613549, Step.prime 613577, Step.prime 613597,
  Step.prime 613609, Step.prime 613637, Step.prime 613661, Step.prime 613673,
  Step.prime 613699,
  Step.gap 613704 613733 306857 613714 [(122743, 613715, 2)],
  Step.prime 613733, Step.prime 613759, Step.prime 613763,
  Step.gap 613778 613807 306893 613786 [(87683, 613781, 3)],
  Step.prime 613807, Step.prime 613829, Step.prime 613849, Step.prime 613861,
  Step.prime 613889, Step.prime 613903,
  Step.gap 613923 613957 204641 613923 [(4951, 613924, 41), (4951, 613924, 82)],
  Step.gap 613928 613957 153487 613948 [(122789, 613945, 1), (122789, 613945, 2), (122789, 613945, 3)],
  Step.prime 613957, Step.prime 613981, Step.prime 613999,
  Step.gap 614012 614041 307009 614018 [(4177, 614019, 73)],
  Step.prime 614041, Step.prime 614063, Step.prime 614071, Step.prime 614093,
  Step.prime 614113, Step.prime 614129, Step.prime 614153, Step.prime 614179,
  Step.prime 614183,
  Step.gap 614190 614219 307103 614206 [(204733, 614199, 1)],
  Step.prime 614219,
  Step.gap 614238 614267 307121 614242 [(204749, 614247, 1)],
  Step.prime 614267, Step.prime 614293, Step.prime 614321, Step.prime 614333,
  Step.gap 614348 614377 153589 614356 [(68261, 614349, 2), (68261, 614349, 4), (68261, 614349, 6)],
  Step.prime 614377, Step.prime 614387, Step.prime 614413, Step.prime 614437,
  Step.gap 614448 614477 204821 614463 [(122891, 614455, 1), (122891, 614455, 3)],
  Step.prime 614477, Step.prime 614503, Step.prime 614531, Step.prime 614543,
  Step.prime 614569,
  Step.gap 614580 614609 153649 614596 [(102433, 614598, 1), (55871, 614581, 5), (102433, 614598, 4)],
  Step.prime 614609, Step.prime 614633, Step.prime 614659, Step.prime 614687,
  Step.prime 614701, Step.prime 614729, Step.prime 614753, Step.prime 614773,
  Step.gap 614798 614827 307399 614798 [(68311, 614799, 4)],
  Step.prime 614827, Step.prime 614851, Step.prime 614863, Step.prime 614881,
  Step.prime 614909, Step.prime 614927,
  Step.gap 614934 614963 307471 614942 [(204983, 614949, 1)]
]

private lemma cert_chunk8 : checkChunk 613213 chunk8 614934 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 614963, Step.prime 614983,
  Step.gap 614990 615019 153749 614996 [(123001, 615005, 1), (123001, 615005, 2), (123001, 615005, 3)],
  Step.prime 615019, Step.prime 615047, Step.prime 615067,
  Step.gap 615072 615101 307543 615086 [(205031, 615093, 1)],
  Step.prime 615101, Step.prime 615107,
  Step.gap 615108 615137 205043 615129 [(61511, 615110, 3), (61511, 615110, 6)],
  Step.prime 615137, Step.prime 615161, Step.prime 615187,
  Step.gap 615200 615229 205069 615207 [(87887, 615209, 2), (87887, 615209, 4)],
  Step.prime 615229, Step.prime 615253, Step.prime 615269, Step.prime 615289,
  Step.prime 615313, Step.prime 615341, Step.prime 615367, Step.prime 615389,
  Step.prime 615413, Step.prime 615437, Step.prime 615449, Step.prime 615473,
  Step.prime 615497, Step.prime 615521, Step.prime 615539, Step.prime 615557,
  Step.prime 615577, Step.prime 615599, Step.prime 615623,
  Step.gap 615632 615661 307823 615646 [(205213, 615639, 1)],
  Step.prime 615661, Step.prime 615679,
  Step.gap 615680 615709 307843 615686 [(41047, 615705, 7)],
  Step.prime 615709, Step.prime 615731, Step.prime 615751, Step.prime 615773,
  Step.prime 615799, Step.prime 615827, Step.prime 615833,
  Step.gap 615840 615869 123169 615845 [(102643, 615858, 1), (102643, 615858, 2), (102643, 615858, 3), (102643, 615858, 4)],
  Step.prime 615869, Step.prime 615887, Step.prime 615907, Step.prime 615919,
  Step.prime 615941, Step.prime 615949, Step.prime 615971, Step.prime 615997,
  Step.prime 616003, Step.prime 616027, Step.prime 616051, Step.prime 616079,
  Step.prime 616103, Step.prime 616129, Step.prime 616157, Step.prime 616181,
  Step.prime 616207, Step.prime 616229, Step.prime 616243, Step.prime 616261,
  Step.prime 616289, Step.prime 616313, Step.prime 616327,
  Step.gap 616332 616361 154087 616348 [(123269, 616345, 1), (123269, 616345, 2), (123269, 616345, 3)],
  Step.prime 616361, Step.prime 616387, Step.prime 616411, Step.prime 616439,
  Step.prime 616463, Step.prime 616489, Step.prime 616513, Step.prime 616537,
  Step.prime 616547,
  Step.gap 616550 616579 205519 616557 [(123311, 616555, 1), (123311, 616555, 3)],
  Step.prime 616579, Step.prime 616597,
  Step.gap 616610 616639 308311 616622 [(205537, 616611, 1)],
  Step.prime 616639
]

private lemma cert_chunk9 : checkChunk 614934 chunk9 616639 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 616643, Step.prime 616669, Step.prime 616673,
  Step.gap 616674 616703 205559 616677 [(38543, 616688, 5), (38543, 616688, 10)],
  Step.prime 616703, Step.prime 616729, Step.prime 616757, Step.prime 616783,
  Step.prime 616799,
  Step.gap 616800 616829 308411 616822 [(205607, 616821, 1)],
  Step.prime 616829, Step.prime 616849, Step.prime 616877, Step.prime 616897,
  Step.prime 616909, Step.prime 616933, Step.prime 616961,
  Step.gap 616962 616991 308491 616982 [(205663, 616989, 1)],
  Step.prime 616991, Step.prime 617011, Step.prime 617039, Step.prime 617059,
  Step.prime 617087, Step.prime 617107, Step.prime 617131, Step.prime 617153,
  Step.prime 617161, Step.prime 617189, Step.prime 617191,
  Step.gap 617202 617231 154303 617212 [(44087, 617218, 3), (36307, 617219, 8), (44087, 617218, 10)],
  Step.prime 617231, Step.prime 617257, Step.prime 617273, Step.prime 617293,
  Step.prime 617311, Step.prime 617339, Step.prime 617363, Step.prime 617387,
  Step.prime 617411, Step.prime 617429, Step.prime 617453, Step.prime 617479,
  Step.gap 617480 617509 154373 617492 [(123499, 617495, 1), (123499, 617495, 2), (123499, 617495, 3)],
  Step.prime 617509, Step.prime 617537,
  Step.gap 617550 617579 88223 617561 [(32503, 617557, 2), (32503, 617557, 5), (32503, 617557, 8), (32503, 617557, 10), (32503, 617557, 13), (32503, 617557, 16)],
  Step.prime 617579, Step.prime 617587,
  Step.gap 617608 617647 77201 617608 [(16253, 617614, 4), (16253, 617614, 9), (16253, 617614, 14), (1223, 617615, 252), (16253, 617614, 23), (16253, 617614, 28), (16253, 617614, 33)],
  Step.gap 617618 617647 308813 617626 [(205879, 617637, 1)],
  Step.prime 617647, Step.prime 617657, Step.prime 617681, Step.prime 617707,
  Step.prime 617731, Step.prime 617759, Step.prime 617777, Step.prime 617801,
  Step.prime 617819, Step.prime 617843, Step.prime 617857, Step.prime 617879,
  Step.prime 617887,
  Step.gap 617888 617917 308951 617902 [(205967, 617901, 1)],
  Step.prime 617917,
  Step.gap 617922 617951 205981 617943 [(77243, 617944, 2), (77243, 617944, 5)],
  Step.prime 617951, Step.prime 617971, Step.prime 617983,
  Step.gap 618000 618029 154501 618004 [(123601, 618005, 1), (123601, 618005, 2), (123601, 618005, 3)],
  Step.prime 618029, Step.prime 618053,
  Step.gap 618054 618083 309037 618074 [(206027, 618081, 1)],
  Step.prime 618083,
  Step.gap 618090 618119 206033 618099 [(154523, 618092, 1), (154523, 618092, 2)],
  Step.prime 618119, Step.prime 618131,
  Step.gap 618132 618161 309079 618158 [(206051, 618153, 1)],
  Step.prime 618161, Step.prime 618173, Step.prime 618199, Step.prime 618227,
  Step.prime 618253
]

private lemma cert_chunk10 : checkChunk 616639 chunk10 618253 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 618271, Step.prime 618287, Step.prime 618311, Step.prime 618337,
  Step.prime 618361, Step.prime 618377,
  Step.gap 618378 618407 309193 618386 [(123677, 618385, 2)],
  Step.prime 618407, Step.prime 618421, Step.prime 618439, Step.prime 618463,
  Step.gap 618480 618509 309241 618482 [(22907, 618489, 13)],
  Step.prime 618509, Step.prime 618521, Step.prime 618547, Step.prime 618571,
  Step.prime 618593, Step.prime 618619, Step.prime 618643, Step.prime 618671,
  Step.prime 618679, Step.prime 618707, Step.prime 618719,
  Step.gap 618746 618799 206249 618747 [(13451, 618746, 15), (13451, 618746, 30)],
  Step.gap 618769 618799 26903 618769 [(7933, 618774, 3), (7933, 618774, 6), (7933, 618774, 10), (7933, 618774, 13), (7933, 618774, 16), (7933, 618774, 20), (7933, 618774, 23), (7933, 618774, 27), (7933, 618774, 30), (7933, 618774, 33), (7933, 618774, 37), (7933, 618774, 40), (7933, 618774, 44), (7933, 618774, 47), (7933, 618774, 50), (7933, 618774, 54), (7933, 618774, 57), (7933, 618774, 61), (7933, 618774, 64), (7933, 618774, 67), (7933, 618774, 71), (7933, 618774, 74)],
  Step.gap 618770 618799 309391 618782 [(206263, 618789, 1)],
  Step.prime 618799, Step.prime 618823, Step.prime 618847, Step.prime 618869,
  Step.prime 618883,
  Step.gap 618884 618913 206303 618909 [(154727, 618908, 1), (154727, 618908, 2)],
  Step.prime 618913, Step.prime 618941,
  Step.gap 618942 618971 309481 618962 [(123791, 618955, 2)],
  Step.prime 618971, Step.prime 618997, Step.prime 619019, Step.prime 619033,
  Step.prime 619061, Step.prime 619079,
  Step.gap 619082 619111 309541 619082 [(206369, 619107, 1)],
  Step.prime 619111, Step.prime 619139, Step.prime 619159, Step.prime 619187,
  Step.prime 619207,
  Step.gap 619218 619247 206411 619233 [(154807, 619228, 1), (154807, 619228, 2)],
  Step.prime 619247, Step.prime 619273, Step.prime 619279, Step.prime 619303,
  Step.prime 619331,
  Step.gap 619334 619363 309677 619354 [(206447, 619341, 1)],
  Step.prime 619363, Step.prime 619391, Step.prime 619397,
  Step.gap 619425 619471 309713 619426 [(2753, 619425, 112)],
  Step.gap 619442 619471 206483 619449 [(88493, 619451, 2), (88493, 619451, 4)],
  Step.prime 619471, Step.prime 619477,
  Step.gap 619482 619511 206501 619503 [(154873, 619492, 1), (154873, 619492, 2)],
  Step.prime 619511, Step.prime 619537, Step.prime 619561, Step.prime 619589,
  Step.prime 619613, Step.prime 619621,
  Step.gap 619628 619657 309823 619646 [(206543, 619629, 1)],
  Step.prime 619657, Step.prime 619681, Step.prime 619693, Step.prime 619711,
  Step.prime 619739, Step.prime 619763, Step.prime 619771, Step.prime 619793,
  Step.prime 619819, Step.prime 619841, Step.prime 619867,
  Step.gap 619868 619897 309937 619874 [(206627, 619881, 1)],
  Step.prime 619897, Step.prime 619921
]

private lemma cert_chunk11 : checkChunk 618253 chunk11 619921 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.gap 619938 619967 123989 619945 [(56359, 619949, 2), (56359, 619949, 4), (56359, 619949, 6), (56359, 619949, 8)],
  Step.prime 619967, Step.prime 619987, Step.prime 620003, Step.prime 620029,
  Step.prime 620051,
  Step.gap 620070 620099 77509 620072 [(68897, 620073, 1), (68897, 620073, 2), (68897, 620073, 3), (68897, 620073, 4), (68897, 620073, 5), (68897, 620073, 6), (68897, 620073, 7)],
  Step.prime 620099, Step.prime 620117,
  Step.gap 620130 620159 103357 620142 [(88591, 620137, 1), (88591, 620137, 2), (88591, 620137, 3), (88591, 620137, 4), (88591, 620137, 5)],
  Step.prime 620159, Step.prime 620183, Step.prime 620201, Step.prime 620227,
  Step.prime 620251, Step.prime 620261,
  Step.gap 620268 620297 155069 620276 [(47713, 620269, 3), (47713, 620269, 6), (47713, 620269, 9)],
  Step.prime 620297, Step.prime 620317, Step.prime 620329, Step.prime 620351,
  Step.prime 620377, Step.prime 620401, Step.prime 620429, Step.prime 620441,
  Step.prime 620467, Step.prime 620491, Step.prime 620519, Step.prime 620531,
  Step.prime 620549, Step.prime 620569, Step.prime 620579, Step.prime 620603,
  Step.prime 620623, Step.prime 620647, Step.prime 620671, Step.prime 620693,
  Step.prime 620717, Step.prime 620743, Step.prime 620771, Step.prime 620777,
  Step.gap 620784 620813 310397 620794 [(206933, 620799, 1)],
  Step.prime 620813, Step.prime 620831, Step.prime 620849, Step.prime 620869,
  Step.prime 620887, Step.prime 620911, Step.prime 620933, Step.prime 620957,
  Step.prime 620981, Step.prime 621007, Step.prime 621031, Step.prime 621059,
  Step.prime 621083, Step.prime 621097, Step.prime 621113, Step.prime 621139,
  Step.prime 621143,
  Step.gap 621171 621217 69019 621171 [(1871, 621172, 36), (1871, 621172, 73), (1871, 621172, 110), (1871, 621172, 147), (1871, 621172, 184), (1871, 621172, 221), (1871, 621172, 258), (1871, 621172, 295)],
  Step.gap 621188 621217 155299 621196 [(62119, 621190, 2), (41413, 621195, 7), (62119, 621190, 7)],
  Step.prime 621217, Step.prime 621241, Step.prime 621259,
  Step.gap 621260 621289 310643 621286 [(69031, 621279, 4)],
  Step.prime 621289, Step.prime 621317, Step.prime 621343, Step.prime 621371,
  Step.prime 621389,
  Step.gap 621390 621419 310697 621394 [(207139, 621417, 1)],
  Step.prime 621419, Step.prime 621443, Step.prime 621461, Step.prime 621473,
  Step.gap 621492 621521 310747 621494 [(7867, 621493, 39)],
  Step.prime 621521, Step.prime 621541,
  Step.gap 621554 621583 310781 621562 [(207187, 621561, 1)],
  Step.prime 621583, Step.prime 621611, Step.prime 621631, Step.prime 621641
]

private lemma cert_chunk12 : checkChunk 619921 chunk12 621641 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.gap 621642 621671 310831 621662 [(88807, 621649, 3)],
  Step.prime 621671, Step.prime 621697, Step.prime 621721, Step.prime 621749,
  Step.prime 621769, Step.prime 621779, Step.prime 621799, Step.prime 621821,
  Step.prime 621833,
  Step.gap 621840 621869 310931 621862 [(207287, 621861, 1)],
  Step.prime 621869, Step.prime 621893, Step.prime 621913, Step.prime 621941,
  Step.gap 621954 621983 47843 621959 [(38873, 621968, 1), (38873, 621968, 2), (38873, 621968, 3), (38873, 621968, 4), (38873, 621968, 6), (38873, 621968, 7), (38873, 621968, 8), (38873, 621968, 9), (38873, 621968, 11), (38873, 621968, 12), (38873, 621968, 13), (38873, 621968, 14)],
  Step.prime 621983, Step.prime 622009, Step.prime 622019, Step.prime 622043,
  Step.prime 622067, Step.prime 622091, Step.prime 622109, Step.prime 622133,
  Step.prime 622159, Step.prime 622187, Step.prime 622189,
  Step.gap 622212 622241 103703 622218 [(5273, 622214, 19), (5273, 622214, 39), (2153, 622217, 144), (5273, 622214, 78), (5273, 622214, 98)],
  Step.prime 622241, Step.prime 622249, Step.prime 622277, Step.prime 622301,
  Step.prime 622313, Step.prime 622337, Step.prime 622351, Step.prime 622367,
  Step.gap 622368 622397 311197 622394 [(207463, 622389, 1)],
  Step.prime 622397, Step.prime 622423,
  Step.gap 622448 622477 51871 622452 [(38903, 622448, 1), (38903, 622448, 2), (16823, 622451, 9), (38903, 622448, 5), (38903, 622448, 6), (16823, 622451, 18), (38903, 622448, 9), (38903, 622448, 10), (16823, 622451, 27), (38903, 622448, 13), (38903, 622448, 14)],
  Step.prime 622477, Step.prime 622493, Step.prime 622519, Step.prime 622547,
  Step.prime 622571, Step.prime 622577, Step.prime 622603, Step.prime 622621,
  Step.prime 622639, Step.prime 622663, Step.prime 622669,
  Step.gap 622680 622709 311347 622694 [(207563, 622689, 1)],
  Step.prime 622709, Step.prime 622729, Step.prime 622751, Step.prime 622777,
  Step.prime 622793, Step.prime 622813,
  Step.gap 622820 622849 311419 622838 [(124567, 622835, 2)],
  Step.prime 622849, Step.prime 622861, Step.prime 622889, Step.prime 622901,
  Step.prime 622927, Step.prime 622943, Step.prime 622967, Step.prime 622987,
  Step.prime 623009, Step.prime 623023, Step.prime 623041, Step.prime 623059,
  Step.prime 623071,
  Step.gap 623078 623107 311539 623078 [(69233, 623097, 4)],
  Step.prime 623107,
  Step.gap 623134 623171 311567 623134 [(7331, 623135, 42)],
  Step.gap 623142 623171 207721 623163 [(89021, 623147, 2), (89021, 623147, 4)],
  Step.prime 623171,
  Step.gap 623180 623209 155797 623188 [(23081, 623187, 6), (23081, 623187, 13), (23081, 623187, 20)],
  Step.prime 623209, Step.prime 623221,
  Step.gap 623232 623261 155809 623236 [(56659, 623249, 2), (56659, 623249, 5), (56659, 623249, 8)],
  Step.prime 623261, Step.prime 623281
]

private lemma cert_chunk13 : checkChunk 621641 chunk13 623281 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 623303, Step.prime 623327, Step.prime 623353,
  Step.gap 623354 623383 311687 623374 [(124673, 623365, 2)],
  Step.prime 623383, Step.prime 623401, Step.prime 623423, Step.prime 623437,
  Step.gap 623448 623477 207821 623463 [(155863, 623452, 1), (155863, 623452, 2)],
  Step.prime 623477,
  Step.gap 623492 623521 311749 623498 [(207833, 623499, 1)],
  Step.prime 623521, Step.prime 623537, Step.prime 623563, Step.prime 623591,
  Step.prime 623617, Step.prime 623641, Step.prime 623669, Step.prime 623683,
  Step.prime 623699, Step.prime 623723, Step.prime 623743, Step.prime 623771,
  Step.gap 623774 623803 311897 623794 [(207931, 623793, 1)],
  Step.prime 623803,
  Step.gap 623810 623839 207941 623823 [(77977, 623816, 2), (77977, 623816, 5)],
  Step.prime 623839, Step.prime 623867, Step.prime 623893,
  Step.gap 623894 623923 311957 623914 [(207973, 623919, 1)],
  Step.prime 623923, Step.prime 623947, Step.prime 623963, Step.prime 623989,
  Step.prime 624007, Step.prime 624031, Step.prime 624049, Step.prime 624067,
  Step.prime 624089, Step.prime 624097, Step.prime 624119, Step.prime 624139,
  Step.prime 624163, Step.prime 624191, Step.prime 624209, Step.prime 624233,
  Step.prime 624259, Step.prime 624277,
  Step.gap 624282 624311 208099 624297 [(156071, 624284, 1), (156071, 624284, 2)],
  Step.prime 624311, Step.prime 624331, Step.prime 624347,
  Step.gap 624362 624391 208121 624363 [(39023, 624368, 5), (39023, 624368, 10)],
  Step.prime 624391, Step.prime 624419, Step.prime 624443, Step.prime 624469,
  Step.prime 624497, Step.prime 624521, Step.prime 624541,
  Step.gap 624548 624577 312283 624566 [(208189, 624567, 1)],
  Step.prime 624577, Step.prime 624601, Step.prime 624607,
  Step.gap 624614 624643 312313 624626 [(208207, 624621, 1)],
  Step.prime 624643, Step.prime 624667, Step.prime 624683, Step.prime 624709,
  Step.prime 624737, Step.prime 624763, Step.prime 624791, Step.prime 624809,
  Step.prime 624829, Step.prime 624851, Step.prime 624859,
  Step.gap 624885 624917 41659 624885 [(18379, 624886, 2), (18379, 624886, 4), (18379, 624886, 6), (18379, 624886, 9), (18379, 624886, 11), (18379, 624886, 13), (18379, 624886, 15), (18379, 624886, 18), (18379, 624886, 20), (18379, 624886, 22), (18379, 624886, 24), (18379, 624886, 27), (18379, 624886, 29), (18379, 624886, 31)],
  Step.gap 624888 624917 312451 624902 [(124981, 624905, 2)],
  Step.prime 624917,
  Step.gap 624932 624961 312469 624938 [(124987, 624935, 2)],
  Step.prime 624961, Step.prime 624983, Step.prime 625007
]

private lemma cert_chunk14 : checkChunk 623281 chunk14 625000 = true := by
  decide +kernel

private lemma erdos_677_m_600000_to_624999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 600000 ≤ m → m < 625000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 601651
  · exact checkChunk_sound chunk0 600000 601651 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 603360
    · exact checkChunk_sound chunk1 601651 603360 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 605023
      · exact checkChunk_sound chunk2 603360 605023 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 606692
        · exact checkChunk_sound chunk3 605023 606692 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 608411
          · exact checkChunk_sound chunk4 606692 608411 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 610063
            · exact checkChunk_sound chunk5 608411 610063 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 611657
              · exact checkChunk_sound chunk6 610063 611657 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 613213
                · exact checkChunk_sound chunk7 611657 613213 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 614934
                  · exact checkChunk_sound chunk8 613213 614934 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 616639
                    · exact checkChunk_sound chunk9 614934 616639 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 618253
                      · exact checkChunk_sound chunk10 616639 618253 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 619921
                        · exact checkChunk_sound chunk11 618253 619921 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 621641
                          · exact checkChunk_sound chunk12 619921 621641 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 623281
                            · exact checkChunk_sound chunk13 621641 623281 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 623281 625000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_600000_to_624999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
