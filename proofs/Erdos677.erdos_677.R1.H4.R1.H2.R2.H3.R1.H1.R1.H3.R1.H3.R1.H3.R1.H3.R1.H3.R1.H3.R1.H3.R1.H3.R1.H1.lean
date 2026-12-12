import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [400000, 425000)` for all `29 <= k` using a 1229-step
prime-ladder and multi-witness gap certificate (1055 prime steps, 174 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 330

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 426000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 330) * (3 + 2 * 330) := by omega
    have hnodiv := noDivFrom_sound n 330 3 h (by omega) hbound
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
    decide (p2 < 426000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 426000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 426000) &&
    isPrimeFast pNext &&
    decide (p1 < 426000) && isPrimeFast p1 &&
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
  Step.prime 400009, Step.prime 400033, Step.prime 400051, Step.prime 400069,
  Step.prime 400093, Step.prime 400109, Step.prime 400123, Step.prime 400151,
  Step.prime 400157,
  Step.gap 400158 400187 200087 400174 [(133391, 400173, 1)],
  Step.prime 400187, Step.prime 400207, Step.prime 400217, Step.prime 400243,
  Step.prime 400261, Step.prime 400277, Step.prime 400297, Step.prime 400321,
  Step.prime 400339,
  Step.gap 400352 400381 200183 400366 [(133451, 400353, 1)],
  Step.prime 400381, Step.prime 400409, Step.prime 400429, Step.prime 400457,
  Step.prime 400481,
  Step.gap 400494 400523 133499 400497 [(28607, 400498, 4), (28607, 400498, 9)],
  Step.prime 400523,
  Step.gap 400530 400559 200273 400546 [(80107, 400535, 2)],
  Step.prime 400559, Step.prime 400579, Step.prime 400607, Step.prime 400619,
  Step.prime 400643, Step.prime 400657, Step.prime 400681, Step.prime 400703,
  Step.prime 400723, Step.prime 400739, Step.prime 400759,
  Step.gap 400783 400823 6793 400787 [(1663, 400783, 4), (1663, 400783, 8), (1663, 400783, 12), (1663, 400783, 16), (1663, 400783, 20), (1663, 400783, 24), (1663, 400783, 28), (1663, 400783, 32), (1663, 400783, 36), (1663, 400783, 40), (1663, 400783, 44), (1237, 400788, 65), (1663, 400783, 53), (1663, 400783, 57), (1663, 400783, 61), (1663, 400783, 65), (1663, 400783, 69), (1663, 400783, 73), (1663, 400783, 77), (1663, 400783, 81), (1663, 400783, 85), (1663, 400783, 89), (1663, 400783, 93), (1237, 400788, 131), (1663, 400783, 102), (1663, 400783, 106), (1663, 400783, 110), (1663, 400783, 114), (1663, 400783, 118), (1663, 400783, 122), (1663, 400783, 126), (1663, 400783, 130), (1663, 400783, 134), (1663, 400783, 138), (1237, 400788, 192), (1663, 400783, 147), (1663, 400783, 151), (1663, 400783, 155), (1663, 400783, 159), (1663, 400783, 163), (1663, 400783, 167), (1663, 400783, 171), (1663, 400783, 175), (1663, 400783, 179), (1663, 400783, 183), (1663, 400783, 187), (1237, 400788, 258), (1663, 400783, 196), (1663, 400783, 200), (1663, 400783, 204), (1663, 400783, 208), (1663, 400783, 212), (1663, 400783, 216), (1663, 400783, 220), (1663, 400783, 224), (1663, 400783, 228), (1663, 400783, 232), (1663, 400783, 236)],
  Step.gap 400794 400823 200401 400802 [(44533, 400797, 4)],
  Step.prime 400823, Step.prime 400849, Step.prime 400871,
  Step.gap 400874 400903 200443 400886 [(133633, 400899, 1)],
  Step.prime 400903, Step.prime 400931, Step.prime 400949, Step.prime 400963,
  Step.gap 400968 400997 133657 400971 [(57283, 400981, 2), (57283, 400981, 4)],
  Step.prime 400997, Step.prime 401017, Step.prime 401039, Step.prime 401057,
  Step.prime 401077, Step.prime 401101, Step.prime 401119,
  Step.gap 401132 401161 200573 401146 [(133711, 401133, 1)],
  Step.prime 401161, Step.prime 401179, Step.prime 401201, Step.prime 401209,
  Step.prime 401237, Step.prime 401243,
  Step.gap 401250 401279 100313 401252 [(80251, 401255, 1), (80251, 401255, 2), (80251, 401255, 3)],
  Step.prime 401279, Step.prime 401287, Step.prime 401311, Step.prime 401329,
  Step.prime 401347, Step.prime 401371, Step.prime 401393, Step.prime 401417,
  Step.gap 401444 401473 200723 401446 [(811, 401445, 247)],
  Step.prime 401473, Step.prime 401477,
  Step.gap 401478 401507 133831 401493 [(12547, 401504, 10), (12547, 401504, 21)],
  Step.prime 401507, Step.prime 401519, Step.prime 401539, Step.prime 401567
]
private lemma cert_chunk0 : checkChunk 400000 chunk0 401567 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 401593,
  Step.gap 401598 401627 200807 401614 [(133873, 401619, 1)],
  Step.prime 401627, Step.prime 401651, Step.prime 401671, Step.prime 401689,
  Step.prime 401711,
  Step.gap 401714 401743 200869 401738 [(80347, 401735, 2)],
  Step.prime 401743, Step.prime 401771, Step.prime 401773,
  Step.gap 401780 401809 200899 401798 [(36527, 401797, 5)],
  Step.prime 401809, Step.prime 401827, Step.prime 401839, Step.prime 401867,
  Step.prime 401887, Step.prime 401909, Step.prime 401917, Step.prime 401939,
  Step.prime 401959, Step.prime 401987, Step.prime 401993,
  Step.gap 401994 402023 201011 402022 [(133999, 401997, 1)],
  Step.prime 402023, Step.prime 402049, Step.prime 402071, Step.prime 402091,
  Step.prime 402107, Step.prime 402133, Step.prime 402139,
  Step.gap 402166 402197 3559 402167 [(1289, 402168, 2), (1289, 402168, 5), (1289, 402168, 8), (1289, 402168, 11), (1289, 402168, 13), (1289, 402168, 16), (1289, 402168, 19), (1289, 402168, 22), (1289, 402168, 24), (1289, 402168, 27), (1289, 402168, 30), (1289, 402168, 33), (1289, 402168, 35), (1289, 402168, 38), (1289, 402168, 41), (1289, 402168, 44), (1289, 402168, 46), (1289, 402168, 49), (1289, 402168, 52), (1289, 402168, 55), (953, 402166, 78), (1289, 402168, 60), (1289, 402168, 63), (1289, 402168, 66), (953, 402166, 93), (1289, 402168, 71), (1289, 402168, 74), (1289, 402168, 77), (1289, 402168, 80), (1289, 402168, 82), (1289, 402168, 85), (1289, 402168, 88), (1289, 402168, 91), (1289, 402168, 93), (1289, 402168, 96), (1289, 402168, 99), (1289, 402168, 102), (1289, 402168, 104), (1289, 402168, 107), (1289, 402168, 110), (1289, 402168, 113), (953, 402166, 156), (1289, 402168, 118), (1289, 402168, 121), (1289, 402168, 124), (953, 402166, 171), (1289, 402168, 129), (1289, 402168, 132), (1289, 402168, 135), (1289, 402168, 138), (1289, 402168, 140), (1289, 402168, 143), (1289, 402168, 146), (1289, 402168, 149), (1289, 402168, 151), (1289, 402168, 154), (1289, 402168, 157), (1289, 402168, 160), (1289, 402168, 162), (1289, 402168, 165), (1289, 402168, 168), (1289, 402168, 171), (1289, 402168, 173), (1289, 402168, 176), (1289, 402168, 179), (1289, 402168, 182), (953, 402166, 250), (1289, 402168, 187), (1289, 402168, 190), (1289, 402168, 193), (953, 402166, 265), (1289, 402168, 198), (1289, 402168, 201), (1289, 402168, 204), (1289, 402168, 207), (1289, 402168, 209), (1289, 402168, 212), (1289, 402168, 215), (1289, 402168, 218), (1289, 402168, 220), (1289, 402168, 223), (1289, 402168, 226), (1289, 402168, 229), (1289, 402168, 231), (1289, 402168, 234), (1289, 402168, 237), (1289, 402168, 240), (953, 402166, 328), (1289, 402168, 245), (1289, 402168, 248), (1289, 402168, 251), (953, 402166, 343), (1289, 402168, 256), (1289, 402168, 259), (1289, 402168, 262), (1289, 402168, 265), (1289, 402168, 267), (1289, 402168, 270), (1289, 402168, 273), (1289, 402168, 276), (1289, 402168, 278), (1289, 402168, 281), (1289, 402168, 284), (1289, 402168, 287), (1289, 402168, 289), (1289, 402168, 292), (1289, 402168, 295), (1289, 402168, 298), (1289, 402168, 300), (1289, 402168, 303), (1289, 402168, 306), (1289, 402168, 309)],
  Step.gap 402168 402197 134059 402177 [(100547, 402188, 1), (100547, 402188, 2)],
  Step.prime 402197, Step.prime 402223, Step.prime 402239, Step.prime 402263,
  Step.prime 402277, Step.prime 402299, Step.prime 402313, Step.prime 402341,
  Step.prime 402361, Step.prime 402383, Step.prime 402403, Step.prime 402419,
  Step.prime 402443,
  Step.gap 402458 402487 201233 402466 [(134153, 402459, 1)],
  Step.prime 402487, Step.prime 402511, Step.prime 402529, Step.prime 402551,
  Step.prime 402559, Step.prime 402587, Step.prime 402613, Step.prime 402631,
  Step.gap 402658 402691 201329 402658 [(419, 402659, 480)],
  Step.gap 402662 402691 201337 402674 [(134227, 402681, 1)],
  Step.prime 402691, Step.prime 402697,
  Step.gap 402710 402739 201359 402718 [(23689, 402713, 8)],
  Step.prime 402739, Step.prime 402767, Step.prime 402769, Step.prime 402797,
  Step.prime 402823, Step.prime 402851, Step.prime 402869, Step.prime 402881,
  Step.gap 402894 402923 201451 402902 [(57557, 402899, 3)],
  Step.prime 402923, Step.prime 402949,
  Step.gap 402962 402991 100741 402964 [(12211, 402963, 8), (12211, 402963, 16), (12211, 402963, 24)],
  Step.prime 402991, Step.prime 403003,
  Step.gap 403008 403037 201511 403022 [(134341, 403023, 1)],
  Step.prime 403037, Step.prime 403063, Step.prime 403079, Step.prime 403103,
  Step.gap 403104 403133 201557 403114 [(134371, 403113, 1)],
  Step.prime 403133, Step.prime 403159
]
private lemma cert_chunk1 : checkChunk 401567 chunk1 403159 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 403181,
  Step.gap 403190 403219 201599 403198 [(134401, 403203, 1)],
  Step.prime 403219, Step.prime 403243, Step.prime 403267, Step.prime 403289,
  Step.prime 403309, Step.prime 403331, Step.prime 403339, Step.prime 403363,
  Step.prime 403391,
  Step.gap 403404 403433 201709 403418 [(134471, 403413, 1)],
  Step.prime 403433, Step.prime 403439,
  Step.gap 403454 403483 201731 403462 [(134489, 403467, 1)],
  Step.prime 403483, Step.prime 403511, Step.prime 403537, Step.prime 403553,
  Step.prime 403577, Step.prime 403603, Step.prime 403621, Step.prime 403649,
  Step.prime 403661, Step.prime 403687, Step.prime 403703, Step.prime 403729,
  Step.prime 403757, Step.prime 403783, Step.prime 403787,
  Step.gap 403788 403817 201907 403814 [(134597, 403791, 1)],
  Step.prime 403817, Step.prime 403831, Step.prime 403849, Step.prime 403877,
  Step.prime 403901,
  Step.gap 403904 403933 201961 403922 [(134639, 403917, 1)],
  Step.prime 403933, Step.prime 403957, Step.prime 403981, Step.prime 404009,
  Step.prime 404029, Step.prime 404051,
  Step.gap 404052 404081 202031 404062 [(31081, 404053, 6)],
  Step.prime 404081, Step.prime 404099, Step.prime 404123,
  Step.gap 404132 404161 202067 404134 [(23773, 404141, 8)],
  Step.prime 404161, Step.prime 404189, Step.prime 404213, Step.prime 404221,
  Step.prime 404249, Step.prime 404273, Step.prime 404291, Step.prime 404309,
  Step.prime 404323,
  Step.gap 404328 404357 134777 404331 [(50543, 404344, 2), (50543, 404344, 5)],
  Step.prime 404357, Step.prime 404381, Step.prime 404399, Step.prime 404423,
  Step.prime 404449, Step.prime 404461, Step.prime 404489, Step.prime 404513,
  Step.prime 404539, Step.prime 404557,
  Step.gap 404568 404597 202291 404582 [(134857, 404571, 1)],
  Step.prime 404597,
  Step.gap 404621 404671 57803 404621 [(8609, 404623, 6), (8609, 404623, 13), (8609, 404623, 20), (8609, 404623, 26), (8609, 404623, 33), (8609, 404623, 40)],
  Step.gap 404642 404671 101161 404644 [(80929, 404645, 1), (80929, 404645, 2), (80929, 404645, 3)],
  Step.prime 404671, Step.prime 404699, Step.prime 404713,
  Step.gap 404739 404773 44971 404739 [(5189, 404742, 8), (5189, 404742, 17), (1783, 404741, 75), (5189, 404742, 34), (5189, 404742, 43), (1783, 404741, 151), (5189, 404742, 60), (5189, 404742, 69)],
  Step.gap 404744 404773 202381 404762 [(134921, 404763, 1)],
  Step.prime 404773, Step.prime 404783,
  Step.gap 404790 404819 202403 404806 [(57829, 404803, 3)],
  Step.prime 404819, Step.prime 404843
]
private lemma cert_chunk2 : checkChunk 403159 chunk2 404843 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 404851,
  Step.gap 404877 404941 12269 404877 [(3583, 404879, 3), (3583, 404879, 6), (3583, 404879, 10), (3583, 404879, 13), (3583, 404879, 17), (3583, 404879, 20), (3583, 404879, 23), (3583, 404879, 27), (3583, 404879, 30), (3583, 404879, 34), (3583, 404879, 37), (3583, 404879, 41), (3583, 404879, 44), (3583, 404879, 47), (3583, 404879, 51), (3583, 404879, 54), (3583, 404879, 58), (3583, 404879, 61), (3583, 404879, 65), (3583, 404879, 68), (3583, 404879, 71), (3583, 404879, 75), (3583, 404879, 78), (3583, 404879, 82), (3583, 404879, 85), (3583, 404879, 89), (3583, 404879, 92), (3583, 404879, 95), (3583, 404879, 99), (3583, 404879, 102), (3583, 404879, 106), (3583, 404879, 109)],
  Step.gap 404904 404941 16871 404904 [(11909, 404906, 1), (11909, 404906, 2), (11909, 404906, 4), (11909, 404906, 5), (11909, 404906, 7), (11909, 404906, 8), (11909, 404906, 9), (11909, 404906, 11), (11909, 404906, 12), (11909, 404906, 14), (11909, 404906, 15), (1723, 404905, 117), (11909, 404906, 18), (11909, 404906, 19), (11909, 404906, 21), (11909, 404906, 22), (11909, 404906, 24), (11909, 404906, 25), (11909, 404906, 26), (11909, 404906, 28), (11909, 404906, 29), (11909, 404906, 31), (11909, 404906, 32)],
  Step.gap 404912 404941 57847 404929 [(40493, 404930, 1), (40493, 404930, 2), (40493, 404930, 4), (40493, 404930, 5), (40493, 404930, 7), (40493, 404930, 8)],
  Step.prime 404941, Step.prime 404969, Step.prime 404983, Step.prime 405011,
  Step.prime 405037, Step.prime 405049, Step.prime 405073, Step.prime 405091,
  Step.gap 405114 405143 101279 405116 [(81023, 405115, 1), (81023, 405115, 2), (81023, 405115, 3)],
  Step.prime 405143, Step.prime 405157, Step.prime 405179, Step.prime 405199,
  Step.prime 405227, Step.prime 405253, Step.prime 405277, Step.prime 405299,
  Step.prime 405323, Step.prime 405347, Step.prime 405373, Step.prime 405401,
  Step.prime 405413, Step.prime 405439,
  Step.gap 405444 405473 202733 405466 [(135151, 405453, 1)],
  Step.prime 405473, Step.prime 405499, Step.prime 405527, Step.prime 405553,
  Step.prime 405577, Step.prime 405599, Step.prime 405611,
  Step.gap 405612 405641 202817 405634 [(135211, 405633, 1)],
  Step.prime 405641, Step.prime 405667, Step.prime 405689, Step.prime 405709,
  Step.prime 405731, Step.prime 405749, Step.prime 405767, Step.prime 405781,
  Step.prime 405799, Step.prime 405827, Step.prime 405829, Step.prime 405857,
  Step.prime 405871, Step.prime 405893, Step.prime 405917,
  Step.gap 405918 405947 202973 405946 [(57991, 405937, 3)],
  Step.prime 405947, Step.prime 405967, Step.prime 405991, Step.prime 406013,
  Step.prime 406037,
  Step.gap 406038 406067 203023 406046 [(135353, 406059, 1)],
  Step.prime 406067, Step.prime 406093, Step.prime 406117, Step.prime 406123,
  Step.gap 406140 406169 101537 406148 [(45127, 406143, 2), (45127, 406143, 4), (45127, 406143, 6)],
  Step.prime 406169, Step.prime 406183, Step.prime 406207,
  Step.gap 406218 406247 203117 406234 [(135409, 406227, 1)],
  Step.prime 406247, Step.prime 406271,
  Step.gap 406280 406309 203141 406282 [(135433, 406299, 1)],
  Step.prime 406309, Step.prime 406331, Step.prime 406349, Step.prime 406361,
  Step.prime 406381, Step.prime 406403, Step.prime 406423, Step.prime 406447,
  Step.gap 406452 406481 203233 406466 [(81293, 406465, 2)],
  Step.prime 406481, Step.prime 406507, Step.prime 406531
]
private lemma cert_chunk3 : checkChunk 404843 chunk3 406531 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 406559, Step.prime 406583, Step.prime 406591,
  Step.gap 406602 406631 203309 406618 [(45179, 406611, 4)],
  Step.prime 406631, Step.prime 406649, Step.prime 406673, Step.prime 406699,
  Step.prime 406717, Step.prime 406739,
  Step.gap 406760 406789 203383 406766 [(135589, 406767, 1)],
  Step.prime 406789, Step.prime 406817, Step.prime 406837, Step.prime 406859,
  Step.prime 406883, Step.prime 406907,
  Step.gap 406922 406951 203461 406922 [(9043, 406935, 22)],
  Step.prime 406951, Step.prime 406969, Step.prime 406993,
  Step.gap 406994 407023 135671 407013 [(101749, 406996, 1), (101749, 406996, 2)],
  Step.prime 407023, Step.prime 407047, Step.prime 407059, Step.prime 407083,
  Step.gap 407090 407119 203549 407098 [(135701, 407103, 1)],
  Step.prime 407119, Step.prime 407137, Step.prime 407153, Step.prime 407179,
  Step.prime 407207, Step.prime 407233, Step.prime 407257, Step.prime 407273,
  Step.prime 407299, Step.prime 407321, Step.prime 407347, Step.prime 407369,
  Step.prime 407383, Step.prime 407401,
  Step.gap 407408 407437 203713 407426 [(37039, 407429, 5)],
  Step.prime 407437,
  Step.gap 407442 407471 101863 407452 [(58207, 407449, 1), (58207, 407449, 3), (58207, 407449, 5)],
  Step.prime 407471, Step.prime 407489, Step.prime 407509, Step.prime 407527,
  Step.gap 407538 407567 203773 407546 [(135851, 407553, 1)],
  Step.prime 407567, Step.prime 407587, Step.prime 407599, Step.prime 407621,
  Step.prime 407639, Step.prime 407657, Step.prime 407669,
  Step.gap 407670 407699 203843 407686 [(135899, 407697, 1)],
  Step.prime 407699, Step.prime 407723, Step.prime 407747,
  Step.gap 407754 407783 101939 407756 [(81553, 407765, 1), (81553, 407765, 2), (81553, 407765, 3)],
  Step.prime 407783, Step.prime 407807, Step.prime 407833, Step.prime 407861,
  Step.prime 407879, Step.prime 407899, Step.prime 407923, Step.prime 407947,
  Step.prime 407971, Step.prime 407993, Step.prime 408019, Step.prime 408041,
  Step.prime 408049, Step.prime 408077, Step.prime 408091,
  Step.gap 408098 408127 204059 408118 [(136033, 408099, 1)],
  Step.prime 408127, Step.prime 408137,
  Step.gap 408140 408169 81629 408145 [(58309, 408163, 1), (58309, 408163, 2), (58309, 408163, 4), (58309, 408163, 5)],
  Step.prime 408169, Step.prime 408197
]
private lemma cert_chunk4 : checkChunk 406531 chunk4 408197 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 408223, Step.prime 408251, Step.prime 408271, Step.prime 408283,
  Step.prime 408311, Step.prime 408337, Step.prime 408361, Step.prime 408389,
  Step.prime 408413, Step.prime 408437, Step.prime 408461, Step.prime 408479,
  Step.prime 408497,
  Step.gap 408504 408533 81703 408515 [(68087, 408522, 1), (68087, 408522, 2), (68087, 408522, 3), (68087, 408522, 4)],
  Step.prime 408533, Step.prime 408553, Step.prime 408563,
  Step.gap 408578 408607 136193 408579 [(58369, 408583, 2), (58369, 408583, 4)],
  Step.prime 408607, Step.prime 408631, Step.prime 408659, Step.prime 408677,
  Step.prime 408703, Step.prime 408719, Step.prime 408743, Step.prime 408769,
  Step.prime 408787, Step.prime 408809, Step.prime 408817, Step.prime 408841,
  Step.prime 408869,
  Step.gap 408882 408911 204443 408886 [(45433, 408897, 4)],
  Step.prime 408911, Step.prime 408923, Step.prime 408943, Step.prime 408971,
  Step.prime 408997, Step.prime 409021, Step.prime 409043, Step.prime 409069,
  Step.prime 409081, Step.prime 409099, Step.prime 409121,
  Step.gap 409124 409153 204563 409126 [(136379, 409137, 1)],
  Step.prime 409153, Step.prime 409177, Step.prime 409187,
  Step.gap 409188 409217 204601 409202 [(136403, 409209, 1)],
  Step.prime 409217, Step.prime 409237, Step.prime 409261, Step.prime 409289,
  Step.prime 409291,
  Step.gap 409298 409327 102329 409316 [(68219, 409314, 1), (24077, 409309, 8), (68219, 409314, 4)],
  Step.prime 409327, Step.prime 409351, Step.prime 409379, Step.prime 409397,
  Step.gap 409400 409429 204707 409414 [(136471, 409413, 1)],
  Step.prime 409429, Step.prime 409441, Step.prime 409463, Step.prime 409483,
  Step.prime 409499, Step.prime 409523, Step.prime 409543,
  Step.gap 409544 409573 204781 409562 [(136523, 409569, 1)],
  Step.prime 409573, Step.prime 409597, Step.prime 409609,
  Step.gap 409610 409639 136541 409623 [(102409, 409636, 1), (102409, 409636, 2)],
  Step.prime 409639, Step.prime 409657,
  Step.gap 409662 409691 136559 409677 [(81937, 409685, 1), (81937, 409685, 3)],
  Step.prime 409691, Step.prime 409711, Step.prime 409733, Step.prime 409753,
  Step.prime 409781,
  Step.gap 409784 409813 136603 409809 [(102451, 409804, 1), (102451, 409804, 2)],
  Step.prime 409813, Step.prime 409841
]
private lemma cert_chunk5 : checkChunk 408197 chunk5 409841 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 409867, Step.prime 409891, Step.prime 409909, Step.prime 409933,
  Step.prime 409961, Step.prime 409987, Step.prime 410009, Step.prime 410029,
  Step.gap 410034 410063 205019 410038 [(82009, 410045, 2)],
  Step.prime 410063, Step.prime 410087, Step.prime 410093, Step.prime 410119,
  Step.prime 410143, Step.prime 410171, Step.prime 410173,
  Step.gap 410174 410203 205097 410194 [(136733, 410199, 1)],
  Step.prime 410203, Step.prime 410231, Step.prime 410257, Step.prime 410281,
  Step.prime 410299, Step.prime 410323, Step.prime 410341, Step.prime 410359,
  Step.prime 410387, Step.prime 410413,
  Step.gap 410424 410453 205213 410426 [(136813, 410439, 1)],
  Step.prime 410453, Step.prime 410477, Step.prime 410497, Step.prime 410519,
  Step.gap 410522 410551 205267 410534 [(136849, 410547, 1)],
  Step.prime 410551, Step.prime 410561, Step.prime 410587,
  Step.gap 410588 410617 205307 410614 [(58657, 410599, 3)],
  Step.prime 410617, Step.prime 410629, Step.prime 410651, Step.prime 410671,
  Step.prime 410687, Step.prime 410701, Step.prime 410717, Step.prime 410741,
  Step.prime 410759, Step.prime 410783, Step.prime 410807, Step.prime 410833,
  Step.prime 410857,
  Step.gap 410870 410899 205441 410882 [(24169, 410873, 8)],
  Step.prime 410899, Step.prime 410903, Step.prime 410929, Step.prime 410953,
  Step.gap 410954 410983 205487 410974 [(136993, 410979, 1)],
  Step.prime 410983, Step.prime 411011, Step.prime 411031, Step.prime 411049,
  Step.prime 411071, Step.prime 411083, Step.prime 411101, Step.prime 411127,
  Step.prime 411143, Step.prime 411167, Step.prime 411193, Step.prime 411211,
  Step.prime 411233, Step.prime 411259, Step.prime 411287, Step.prime 411311,
  Step.prime 411337, Step.prime 411361, Step.prime 411379,
  Step.gap 411380 411409 205703 411406 [(137131, 411393, 1)],
  Step.prime 411409, Step.prime 411421, Step.prime 411449, Step.prime 411473,
  Step.prime 411491, Step.prime 411503
]
private lemma cert_chunk6 : checkChunk 409841 chunk6 411503 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 411529, Step.prime 411557, Step.prime 411583, Step.prime 411611,
  Step.prime 411637, Step.prime 411641, Step.prime 411667, Step.prime 411683,
  Step.prime 411709, Step.prime 411737, Step.prime 411751, Step.prime 411779,
  Step.prime 411799, Step.prime 411823, Step.prime 411841,
  Step.gap 411854 411883 102967 411868 [(82373, 411865, 1), (82373, 411865, 2), (82373, 411865, 3)],
  Step.prime 411883,
  Step.gap 411890 411919 205951 411902 [(137303, 411909, 1)],
  Step.prime 411919, Step.prime 411947, Step.prime 411967, Step.prime 411991,
  Step.prime 412019, Step.prime 412039, Step.prime 412067, Step.prime 412081,
  Step.prime 412109, Step.prime 412133, Step.prime 412157, Step.prime 412171,
  Step.prime 412193, Step.prime 412219,
  Step.gap 412220 412249 206123 412246 [(137413, 412239, 1)],
  Step.prime 412249, Step.prime 412277, Step.prime 412303,
  Step.gap 412304 412333 206153 412306 [(137443, 412329, 1)],
  Step.prime 412333, Step.prime 412343,
  Step.gap 412358 412387 206183 412366 [(137453, 412359, 1)],
  Step.prime 412387, Step.prime 412411,
  Step.gap 412428 412457 137477 412431 [(82487, 412435, 1), (82487, 412435, 3)],
  Step.prime 412457, Step.prime 412481, Step.prime 412493,
  Step.gap 412508 412537 137507 412521 [(37501, 412511, 3), (37501, 412511, 7)],
  Step.prime 412537, Step.prime 412561, Step.prime 412589, Step.prime 412609,
  Step.prime 412637, Step.prime 412663, Step.prime 412667,
  Step.gap 412688 412717 206347 412694 [(5981, 412689, 34)],
  Step.prime 412717, Step.prime 412739,
  Step.gap 412742 412771 206383 412766 [(137587, 412761, 1)],
  Step.prime 412771, Step.prime 412793, Step.prime 412807, Step.prime 412831,
  Step.prime 412859,
  Step.gap 412862 412891 137623 412869 [(103217, 412868, 1), (103217, 412868, 2)],
  Step.prime 412891, Step.prime 412903,
  Step.gap 412910 412939 206461 412922 [(137639, 412917, 1)],
  Step.prime 412939, Step.prime 412967, Step.prime 412987, Step.prime 413009,
  Step.prime 413033, Step.prime 413053, Step.prime 413081, Step.prime 413093,
  Step.prime 413113, Step.prime 413141, Step.prime 413167, Step.prime 413183,
  Step.prime 413207, Step.prime 413233, Step.prime 413251
]
private lemma cert_chunk7 : checkChunk 411503 chunk7 413251 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 413267, Step.prime 413293, Step.prime 413299,
  Step.gap 413324 413353 11171 413327 [(541, 413324, 20), (541, 413324, 41), (191, 413324, 175), (541, 413324, 82), (541, 413324, 103), (541, 413324, 123), (541, 413324, 144), (541, 413324, 165), (541, 413324, 185), (541, 413324, 206), (541, 413324, 227), (541, 413324, 247), (541, 413324, 268), (167, 413325, 936), (541, 413324, 309), (541, 413324, 330), (191, 413324, 994), (541, 413324, 371), (541, 413324, 392), (149, 413326, 1499), (541, 413324, 433), (541, 413324, 454), (167, 413325, 1538), (541, 413324, 495), (541, 413324, 516), (541, 413324, 536), (541, 413324, 557), (541, 413324, 578), (541, 413324, 598), (541, 413324, 619), (541, 413324, 640), (541, 413324, 660), (541, 413324, 681), (191, 413324, 1988), (541, 413324, 722), (541, 413324, 743)],
  Step.prime 413353,
  Step.gap 413381 413411 68897 413382 [(2633, 413381, 26), (2633, 413381, 52), (2633, 413381, 78), (2633, 413381, 104), (2633, 413381, 130)],
  Step.gap 413382 413411 206699 413398 [(137803, 413409, 1)],
  Step.prime 413411, Step.prime 413429, Step.prime 413443, Step.prime 413461,
  Step.prime 413477,
  Step.gap 413492 413521 206749 413498 [(137831, 413493, 1)],
  Step.prime 413521, Step.prime 413537, Step.prime 413557, Step.prime 413579,
  Step.prime 413597,
  Step.gap 413600 413629 206813 413626 [(137873, 413619, 1)],
  Step.prime 413629, Step.prime 413653, Step.prime 413681, Step.prime 413689,
  Step.prime 413713, Step.prime 413737, Step.prime 413759, Step.prime 413783,
  Step.prime 413807, Step.prime 413827, Step.prime 413849, Step.prime 413869,
  Step.prime 413887, Step.prime 413911, Step.prime 413923, Step.prime 413951,
  Step.gap 413952 413981 137993 413979 [(82793, 413965, 1), (82793, 413965, 3)],
  Step.prime 413981,
  Step.gap 413984 414013 206993 413986 [(137999, 413997, 1)],
  Step.prime 414013, Step.prime 414031, Step.prime 414053, Step.prime 414077,
  Step.prime 414101, Step.prime 414109, Step.prime 414131, Step.prime 414157,
  Step.prime 414179, Step.prime 414203, Step.prime 414221, Step.prime 414241,
  Step.prime 414269, Step.prime 414283, Step.prime 414311, Step.prime 414331,
  Step.prime 414347, Step.prime 414367, Step.prime 414389, Step.prime 414413,
  Step.prime 414433, Step.prime 414461, Step.prime 414487, Step.prime 414503,
  Step.prime 414521, Step.prime 414539, Step.prime 414559, Step.prime 414577,
  Step.gap 414578 414607 207301 414602 [(138197, 414591, 1)],
  Step.prime 414607, Step.prime 414629, Step.prime 414653, Step.prime 414679,
  Step.prime 414707, Step.prime 414731, Step.prime 414737, Step.prime 414763,
  Step.prime 414779, Step.prime 414803, Step.prime 414809, Step.prime 414833,
  Step.prime 414857, Step.prime 414871, Step.prime 414899
]
private lemma cert_chunk8 : checkChunk 413251 chunk8 414899 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 414923, Step.prime 414949, Step.prime 414977, Step.prime 414991,
  Step.prime 415013, Step.prime 415039, Step.prime 415061, Step.prime 415087,
  Step.prime 415111, Step.prime 415133, Step.prime 415159, Step.prime 415187,
  Step.prime 415213, Step.prime 415231, Step.prime 415253, Step.prime 415273,
  Step.gap 415290 415319 138433 415299 [(83059, 415295, 1), (83059, 415295, 3)],
  Step.prime 415319, Step.prime 415343,
  Step.gap 415350 415379 207679 415358 [(138451, 415353, 1)],
  Step.prime 415379, Step.prime 415391, Step.prime 415409, Step.prime 415427,
  Step.prime 415447, Step.prime 415469, Step.prime 415489, Step.prime 415517,
  Step.prime 415543, Step.prime 415567, Step.prime 415577, Step.prime 415603,
  Step.prime 415631, Step.prime 415651, Step.prime 415673, Step.prime 415697,
  Step.prime 415721, Step.prime 415729,
  Step.gap 415730 415759 207877 415754 [(138581, 415743, 1)],
  Step.prime 415759, Step.prime 415787, Step.prime 415801, Step.prime 415823,
  Step.gap 415832 415861 207923 415846 [(138617, 415851, 1)],
  Step.prime 415861, Step.prime 415879, Step.prime 415901,
  Step.gap 415902 415931 207953 415906 [(138641, 415923, 1)],
  Step.prime 415931, Step.prime 415957, Step.prime 415979, Step.prime 415999,
  Step.prime 416023,
  Step.gap 416042 416071 138683 416049 [(26003, 416048, 5), (26003, 416048, 10)],
  Step.prime 416071, Step.prime 416089, Step.prime 416107,
  Step.gap 416118 416147 208067 416134 [(83227, 416135, 2)],
  Step.prime 416147, Step.prime 416167,
  Step.gap 416172 416201 138731 416193 [(104047, 416188, 1), (104047, 416188, 2)],
  Step.prime 416201, Step.prime 416219, Step.prime 416243, Step.prime 416263,
  Step.prime 416291,
  Step.gap 416304 416333 59473 416311 [(37847, 416317, 1), (37847, 416317, 3), (37847, 416317, 4), (37847, 416317, 6), (37847, 416317, 7), (37847, 416317, 9)],
  Step.prime 416333, Step.prime 416359, Step.prime 416387, Step.prime 416413,
  Step.prime 416441, Step.prime 416459, Step.prime 416477, Step.prime 416503,
  Step.prime 416531, Step.prime 416543,
  Step.gap 416544 416573 208283 416566 [(83311, 416555, 2)],
  Step.prime 416573, Step.prime 416593, Step.prime 416621, Step.prime 416629
]
private lemma cert_chunk9 : checkChunk 414899 chunk9 416629 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.gap 416630 416659 208319 416638 [(138883, 416649, 1)],
  Step.prime 416659, Step.prime 416677, Step.prime 416693, Step.prime 416719,
  Step.gap 416732 416761 208367 416734 [(32057, 416741, 6)],
  Step.prime 416761,
  Step.gap 416768 416797 208393 416786 [(138923, 416769, 1)],
  Step.prime 416797, Step.prime 416821, Step.prime 416849, Step.prime 416873,
  Step.prime 416887,
  Step.gap 416915 416947 83383 416915 [(313, 416916, 266), (313, 416916, 532), (313, 416916, 799), (313, 416916, 1065)],
  Step.gap 416918 416947 208469 416938 [(138977, 416931, 1)],
  Step.prime 416947, Step.prime 416963, Step.prime 416989, Step.prime 417017,
  Step.prime 417037,
  Step.gap 417060 417089 139021 417063 [(24533, 417061, 5), (24533, 417061, 11)],
  Step.prime 417089, Step.prime 417113, Step.prime 417133, Step.prime 417161,
  Step.prime 417187, Step.prime 417203, Step.prime 417227, Step.prime 417251,
  Step.prime 417271, Step.prime 417293, Step.prime 417317, Step.prime 417337,
  Step.gap 417342 417371 208673 417346 [(139121, 417363, 1)],
  Step.prime 417371, Step.prime 417383,
  Step.gap 417390 417419 208699 417398 [(139133, 417399, 1)],
  Step.prime 417419, Step.prime 417437, Step.prime 417457, Step.prime 417479,
  Step.prime 417493, Step.prime 417511, Step.prime 417523, Step.prime 417541,
  Step.prime 417559, Step.prime 417583,
  Step.gap 417588 417617 208799 417598 [(139201, 417603, 1)],
  Step.prime 417617, Step.prime 417643, Step.prime 417671, Step.prime 417691,
  Step.prime 417719, Step.prime 417737, Step.prime 417763, Step.prime 417773,
  Step.prime 417793, Step.prime 417821, Step.prime 417839, Step.prime 417863,
  Step.prime 417883, Step.prime 417899,
  Step.gap 417902 417931 208963 417926 [(139309, 417927, 1)],
  Step.prime 417931, Step.prime 417959, Step.prime 417983, Step.prime 418009,
  Step.prime 418031, Step.prime 418051, Step.prime 418079, Step.prime 418087,
  Step.prime 418109, Step.prime 418129, Step.prime 418157, Step.prime 418181,
  Step.prime 418207, Step.prime 418219,
  Step.gap 418230 418259 209123 418246 [(46471, 418239, 4)],
  Step.prime 418259, Step.prime 418279, Step.prime 418303, Step.prime 418331
]
private lemma cert_chunk10 : checkChunk 416629 chunk10 418331 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 418357, Step.prime 418381, Step.prime 418391,
  Step.gap 418394 418423 209203 418406 [(59771, 418397, 3)],
  Step.prime 418423, Step.prime 418447, Step.prime 418471, Step.prime 418493,
  Step.prime 418511,
  Step.gap 418524 418553 209269 418538 [(139511, 418533, 1)],
  Step.prime 418553, Step.prime 418559,
  Step.gap 418568 418597 83717 418585 [(69763, 418578, 1), (69763, 418578, 2), (69763, 418578, 3), (69763, 418578, 4)],
  Step.prime 418597, Step.prime 418603, Step.prime 418631, Step.prime 418657,
  Step.prime 418667,
  Step.gap 418670 418699 209347 418694 [(83737, 418685, 2)],
  Step.prime 418699, Step.prime 418721, Step.prime 418739, Step.prime 418763,
  Step.prime 418787, Step.prime 418813, Step.prime 418837, Step.prime 418861,
  Step.prime 418889, Step.prime 418909, Step.prime 418933, Step.prime 418961,
  Step.prime 418987, Step.prime 418997,
  Step.gap 419018 419047 26189 419024 [(23279, 419022, 1), (23279, 419022, 2), (23279, 419022, 3), (23279, 419022, 4), (23279, 419022, 5), (23279, 419022, 6), (23279, 419022, 7), (14449, 419021, 14), (23279, 419022, 10), (23279, 419022, 11), (23279, 419022, 12), (23279, 419022, 13), (23279, 419022, 14), (23279, 419022, 15), (23279, 419022, 16)],
  Step.prime 419047, Step.prime 419059, Step.prime 419087,
  Step.gap 419112 419141 104779 419116 [(27941, 419115, 3), (27941, 419115, 7), (27941, 419115, 11)],
  Step.prime 419141, Step.prime 419161, Step.prime 419189, Step.prime 419201,
  Step.gap 419202 419231 139739 419217 [(104803, 419212, 1), (104803, 419212, 2)],
  Step.prime 419231, Step.prime 419249, Step.prime 419261, Step.prime 419281,
  Step.prime 419303, Step.prime 419329, Step.prime 419351,
  Step.gap 419354 419383 209687 419374 [(139787, 419361, 1)],
  Step.prime 419383, Step.prime 419401, Step.prime 419429, Step.prime 419449,
  Step.prime 419477, Step.prime 419491, Step.prime 419513, Step.prime 419537,
  Step.prime 419563, Step.prime 419591, Step.prime 419609, Step.prime 419623,
  Step.prime 419651,
  Step.gap 419658 419687 209837 419674 [(139891, 419673, 1)],
  Step.prime 419687, Step.prime 419711,
  Step.gap 419714 419743 209861 419722 [(139907, 419721, 1)],
  Step.prime 419743, Step.prime 419753, Step.prime 419777, Step.prime 419803,
  Step.prime 419831,
  Step.gap 419844 419873 209929 419858 [(83969, 419845, 2)],
  Step.prime 419873, Step.prime 419893, Step.prime 419921, Step.prime 419933,
  Step.prime 419959,
  Step.gap 419970 419999 209987 419974 [(139991, 419973, 1)],
  Step.prime 419999, Step.prime 420001
]
private lemma cert_chunk11 : checkChunk 418331 chunk11 420001 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 420029, Step.prime 420047, Step.prime 420073, Step.prime 420097,
  Step.prime 420103,
  Step.gap 420120 420149 105031 420124 [(46681, 420129, 2), (46681, 420129, 4), (46681, 420129, 6)],
  Step.prime 420149, Step.prime 420163, Step.prime 420191, Step.prime 420193,
  Step.prime 420221, Step.prime 420241, Step.prime 420269, Step.prime 420293,
  Step.prime 420319, Step.prime 420341, Step.prime 420367, Step.prime 420383,
  Step.prime 420397, Step.prime 420421, Step.prime 420439, Step.prime 420467,
  Step.prime 420481, Step.prime 420503, Step.prime 420521,
  Step.gap 420522 420551 210263 420526 [(140177, 420531, 1)],
  Step.prime 420551, Step.prime 420571, Step.prime 420599, Step.prime 420613,
  Step.gap 420639 420671 23369 420642 [(4523, 420639, 5), (4523, 420639, 10), (4523, 420639, 15), (4523, 420639, 20), (4523, 420639, 25), (239, 420640, 586), (4523, 420639, 36), (4523, 420639, 41), (4523, 420639, 46), (4523, 420639, 51), (4523, 420639, 56), (239, 420640, 1173), (4523, 420639, 67), (4523, 420639, 72), (4523, 420639, 77), (4523, 420639, 82), (4523, 420639, 87)],
  Step.gap 420642 420671 210323 420646 [(140221, 420663, 1)],
  Step.prime 420671, Step.prime 420691,
  Step.gap 420702 420731 210359 420718 [(140237, 420711, 1)],
  Step.prime 420731, Step.prime 420757, Step.prime 420781, Step.prime 420809,
  Step.prime 420811,
  Step.gap 420822 420851 70139 420834 [(42083, 420830, 1), (42083, 420830, 3), (32371, 420823, 6), (42083, 420830, 6), (42083, 420830, 8)],
  Step.prime 420851, Step.prime 420859,
  Step.gap 420870 420899 210437 420874 [(38261, 420871, 5)],
  Step.prime 420899, Step.prime 420919, Step.prime 420941, Step.prime 420967,
  Step.prime 420977, Step.prime 420997, Step.prime 421019, Step.prime 421037,
  Step.prime 421049,
  Step.gap 421050 421079 210533 421066 [(140351, 421053, 1)],
  Step.prime 421079, Step.prime 421103, Step.prime 421123, Step.prime 421147,
  Step.prime 421163, Step.prime 421189, Step.prime 421207,
  Step.gap 421212 421241 140411 421233 [(84247, 421235, 1), (84247, 421235, 3)],
  Step.prime 421241,
  Step.gap 421244 421273 210631 421262 [(140423, 421269, 1)],
  Step.prime 421273, Step.prime 421279, Step.prime 421303, Step.prime 421331,
  Step.prime 421349, Step.prime 421361, Step.prime 421381, Step.prime 421409,
  Step.prime 421433, Step.prime 421459, Step.prime 421483, Step.prime 421501,
  Step.prime 421517,
  Step.gap 421530 421559 210773 421546 [(84307, 421535, 2)],
  Step.prime 421559,
  Step.gap 421578 421607 140527 421581 [(105397, 421588, 1), (105397, 421588, 2)],
  Step.prime 421607, Step.prime 421633
]
private lemma cert_chunk12 : checkChunk 420001 chunk12 421633 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 421661,
  Step.gap 421662 421691 210839 421678 [(140557, 421671, 1)],
  Step.prime 421691, Step.prime 421717, Step.prime 421741,
  Step.gap 421754 421783 140587 421761 [(60251, 421757, 2), (60251, 421757, 4)],
  Step.prime 421783, Step.prime 421807, Step.prime 421831, Step.prime 421847,
  Step.gap 421862 421891 105467 421868 [(42187, 421870, 2), (20089, 421869, 10), (42187, 421870, 7)],
  Step.prime 421891, Step.prime 421913,
  Step.gap 421914 421943 210967 421934 [(140639, 421917, 1)],
  Step.prime 421943,
  Step.gap 421944 421973 105491 421964 [(84391, 421955, 1), (84391, 421955, 2), (84391, 421955, 3)],
  Step.prime 421973, Step.prime 421997,
  Step.gap 422000 422029 211007 422014 [(84401, 422005, 2)],
  Step.prime 422029, Step.prime 422057, Step.prime 422083, Step.prime 422111,
  Step.prime 422137, Step.prime 422141,
  Step.gap 422154 422183 105541 422164 [(84431, 422155, 1), (84431, 422155, 2), (84431, 422155, 3)],
  Step.prime 422183, Step.prime 422209, Step.prime 422231, Step.prime 422249,
  Step.prime 422267, Step.prime 422291, Step.prime 422311, Step.prime 422339,
  Step.prime 422363, Step.prime 422377, Step.prime 422393, Step.prime 422407,
  Step.prime 422431, Step.prime 422459, Step.prime 422479,
  Step.gap 422504 422537 52813 422504 [(3739, 422507, 14), (3739, 422507, 28), (3739, 422507, 42), (3739, 422507, 56), (3739, 422507, 70), (3739, 422507, 84), (3739, 422507, 98)],
  Step.gap 422508 422537 140839 422517 [(84503, 422515, 1), (84503, 422515, 3)],
  Step.prime 422537, Step.prime 422563, Step.prime 422581,
  Step.gap 422592 422621 211297 422594 [(140869, 422607, 1)],
  Step.prime 422621, Step.prime 422627,
  Step.gap 422628 422657 211319 422638 [(11423, 422651, 18)],
  Step.prime 422657,
  Step.gap 422660 422689 211339 422678 [(140893, 422679, 1)],
  Step.prime 422689, Step.prime 422711,
  Step.gap 422720 422749 211369 422738 [(140909, 422727, 1)],
  Step.prime 422749, Step.prime 422761, Step.prime 422789, Step.prime 422803,
  Step.prime 422827,
  Step.gap 422828 422857 211427 422854 [(15661, 422847, 13)],
  Step.prime 422857, Step.prime 422881, Step.prime 422899, Step.prime 422927,
  Step.gap 422940 422969 140983 422949 [(84589, 422945, 1), (84589, 422945, 3)],
  Step.prime 422969, Step.prime 422987, Step.prime 423013, Step.prime 423019,
  Step.prime 423043, Step.prime 423067, Step.prime 423091, Step.prime 423109,
  Step.prime 423133,
  Step.gap 423144 423173 211573 423146 [(84631, 423155, 2)],
  Step.prime 423173, Step.prime 423191, Step.prime 423209, Step.prime 423233,
  Step.prime 423259, Step.prime 423287
]
private lemma cert_chunk13 : checkChunk 421633 chunk13 423287 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 423307, Step.prime 423323, Step.prime 423347,
  Step.gap 423360 423389 211681 423362 [(141121, 423363, 1)],
  Step.prime 423389, Step.prime 423413, Step.prime 423439, Step.prime 423463,
  Step.prime 423481, Step.prime 423509,
  Step.gap 423512 423541 141179 423537 [(105883, 423532, 1), (105883, 423532, 2)],
  Step.prime 423541, Step.prime 423559, Step.prime 423587, Step.prime 423601,
  Step.prime 423617,
  Step.gap 423620 423649 211817 423634 [(141209, 423627, 1)],
  Step.prime 423649, Step.prime 423667,
  Step.gap 423668 423697 141223 423669 [(84737, 423685, 1), (84737, 423685, 3)],
  Step.prime 423697, Step.prime 423713, Step.prime 423727, Step.prime 423751,
  Step.prime 423779, Step.prime 423803, Step.prime 423823, Step.prime 423847,
  Step.prime 423869, Step.prime 423887,
  Step.gap 423902 423931 141301 423903 [(105977, 423908, 1), (105977, 423908, 2)],
  Step.prime 423931, Step.prime 423949, Step.prime 423977, Step.prime 424003,
  Step.prime 424027, Step.prime 424037,
  Step.gap 424050 424079 212029 424058 [(141353, 424059, 1)],
  Step.prime 424079, Step.prime 424103, Step.prime 424129, Step.prime 424157,
  Step.prime 424169, Step.prime 424187, Step.prime 424199, Step.prime 424223,
  Step.prime 424247, Step.prime 424273,
  Step.gap 424284 424313 84859 424295 [(70717, 424302, 1), (70717, 424302, 2), (70717, 424302, 3), (70717, 424302, 4)],
  Step.prime 424313, Step.prime 424339, Step.prime 424351,
  Step.gap 424368 424397 70729 424374 [(53047, 424376, 1), (53047, 424376, 2), (18451, 424373, 11), (53047, 424376, 5), (53047, 424376, 6)],
  Step.prime 424397, Step.prime 424423, Step.prime 424451, Step.prime 424471,
  Step.prime 424493, Step.prime 424519, Step.prime 424547, Step.prime 424573,
  Step.prime 424601,
  Step.gap 424610 424639 141539 424617 [(60661, 424627, 2), (60661, 424627, 4)],
  Step.prime 424639, Step.prime 424667, Step.prime 424693, Step.prime 424709,
  Step.prime 424729, Step.prime 424757, Step.prime 424777,
  Step.gap 424782 424811 141601 424803 [(84961, 424805, 1), (84961, 424805, 3)],
  Step.prime 424811, Step.prime 424829, Step.prime 424849, Step.prime 424867,
  Step.prime 424891, Step.prime 424913, Step.prime 424939, Step.prime 424967,
  Step.gap 424968 424997 106243 424972 [(47221, 424989, 2), (47221, 424989, 4), (47221, 424989, 6)],
  Step.prime 424997, Step.prime 425003
]
private lemma cert_chunk14 : checkChunk 423287 chunk14 425000 = true := by
  decide +kernel

private theorem erdos_677_m_400000_to_424999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 400000 ≤ m) (hm_hi : m < 425000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 401567
  · exact checkChunk_sound chunk0 400000 401567 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 403159
    · exact checkChunk_sound chunk1 401567 403159 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 404843
      · exact checkChunk_sound chunk2 403159 404843 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 406531
        · exact checkChunk_sound chunk3 404843 406531 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 408197
          · exact checkChunk_sound chunk4 406531 408197 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 409841
            · exact checkChunk_sound chunk5 408197 409841 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 411503
              · exact checkChunk_sound chunk6 409841 411503 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 413251
                · exact checkChunk_sound chunk7 411503 413251 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 414899
                  · exact checkChunk_sound chunk8 413251 414899 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 416629
                    · exact checkChunk_sound chunk9 414899 416629 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 418331
                      · exact checkChunk_sound chunk10 416629 418331 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 420001
                        · exact checkChunk_sound chunk11 418331 420001 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 421633
                          · exact checkChunk_sound chunk12 420001 421633 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 423287
                            · exact checkChunk_sound chunk13 421633 423287 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 423287 425000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_400000_to_424999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
