import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [800000, 825000)` for all `29 <= k` using a 1251-step
prime-ladder and multi-witness gap certificate (1060 prime steps, 191 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 460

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
    · have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
      omega
    · rw [if_neg hlt] at h
      by_cases hdiv : n % d = 0
      · rw [if_pos hdiv] at h; cases h
      · rw [if_neg hdiv] at h
        by_cases hjeq : j = d
        · subst hjeq
          exact hdiv
        · have hdj2 : d + 2 ≤ j := by omega
          have hbound' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [heq]
            exact hbound
          exact noDivFrom_sound n fuel (d + 2) h (by omega) hbound' j hdj2 hjn hj_odd

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 826000) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast] at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h; cases h
  · rw [if_neg hlt2] at h
    by_cases heq2 : n = 2
    · subst heq2; exact Nat.prime_two
    · rw [if_neg heq2] at h
      by_cases heven : n % 2 = 0
      · rw [if_pos heven] at h; cases h
      · rw [if_neg heven] at h
        have hn3 : 3 ≤ n := by omega
        have hbound : n < (3 + 2 * 460) * (3 + 2 * 460) := by omega
        have hnodiv := noDivFrom_sound n 460 3 h (by omega) hbound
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
    decide (p2 < 826000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 826000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 826000) &&
    isPrimeFast pNext &&
    decide (p1 < 826000) && isPrimeFast p1 &&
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
  Step.prime 800029, Step.prime 800057, Step.prime 800083, Step.prime 800089,
  Step.prime 800117, Step.prime 800143, Step.prime 800171,
  Step.gap 800180 800209 400093 800186 [(61553, 800189, 6)],
  Step.prime 800209, Step.prime 800237, Step.prime 800243,
  Step.gap 800252 800281 200063 800252 [(88919, 800271, 2), (88919, 800271, 4), (88919, 800271, 6)],
  Step.prime 800281, Step.prime 800291, Step.prime 800311, Step.prime 800333,
  Step.prime 800357,
  Step.gap 800370 800399 400187 800374 [(53359, 800385, 7)],
  Step.prime 800399, Step.prime 800419, Step.prime 800447, Step.prime 800473,
  Step.prime 800497, Step.prime 800521, Step.prime 800549, Step.prime 800573,
  Step.prime 800599, Step.prime 800623, Step.prime 800651, Step.prime 800677,
  Step.prime 800693, Step.prime 800711, Step.prime 800731, Step.prime 800759,
  Step.prime 800783, Step.prime 800801,
  Step.gap 800824 800861 100103 800824 [(10267, 800826, 9), (10267, 800826, 19), (10267, 800826, 29), (2113, 800827, 189), (10267, 800826, 48), (10267, 800826, 58), (10267, 800826, 68)],
  Step.gap 800832 800861 400417 800834 [(266947, 800841, 1)],
  Step.prime 800861, Step.prime 800879, Step.prime 800903, Step.prime 800923,
  Step.gap 800924 800953 400471 800942 [(266983, 800949, 1)],
  Step.prime 800953, Step.prime 800977, Step.prime 801001, Step.prime 801019,
  Step.prime 801037, Step.prime 801061, Step.prime 801079, Step.prime 801107,
  Step.prime 801127, Step.prime 801137,
  Step.gap 801150 801179 400579 801158 [(160231, 801155, 2)],
  Step.prime 801179, Step.prime 801197, Step.prime 801217,
  Step.gap 801218 801247 400619 801238 [(7933, 801233, 50)],
  Step.prime 801247,
  Step.gap 801248 801277 160253 801265 [(133543, 801258, 1), (133543, 801258, 2), (133543, 801258, 3), (133543, 801258, 4)],
  Step.prime 801277, Step.prime 801301,
  Step.gap 801302 801331 400657 801314 [(114473, 801311, 3)],
  Step.prime 801331, Step.prime 801349, Step.prime 801371, Step.prime 801379,
  Step.prime 801407, Step.prime 801421,
  Step.gap 801432 801461 400723 801446 [(72859, 801449, 5)],
  Step.prime 801461, Step.prime 801487, Step.prime 801503, Step.prime 801517,
  Step.prime 801539, Step.prime 801557, Step.prime 801571,
  Step.gap 801578 801607 267199 801597 [(160319, 801595, 1), (160319, 801595, 3)],
  Step.prime 801607, Step.prime 801631, Step.prime 801641,
  Step.gap 801648 801677 267217 801651 [(100207, 801656, 2), (100207, 801656, 5)],
  Step.prime 801677, Step.prime 801701
]

private lemma cert_chunk0 : checkChunk 800000 chunk0 801701 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 801709, Step.prime 801733, Step.prime 801761,
  Step.gap 801762 801791 267259 801777 [(200443, 801772, 1), (200443, 801772, 2)],
  Step.prime 801791, Step.prime 801817, Step.prime 801841, Step.prime 801859,
  Step.prime 801883,
  Step.gap 801911 801947 72901 801911 [(33413, 801912, 2), (33413, 801912, 4), (33413, 801912, 6), (33413, 801912, 8), (33413, 801912, 10), (33413, 801912, 13), (33413, 801912, 15), (33413, 801912, 17), (33413, 801912, 19), (33413, 801912, 21)],
  Step.gap 801918 801947 400963 801926 [(267307, 801921, 1)],
  Step.prime 801947, Step.prime 801973, Step.prime 801989, Step.prime 802007,
  Step.prime 802031, Step.prime 802037,
  Step.gap 802044 802073 401029 802058 [(267353, 802059, 1)],
  Step.prime 802073,
  Step.gap 802074 802103 401039 802078 [(32083, 802075, 12)],
  Step.prime 802103, Step.prime 802129, Step.prime 802147, Step.prime 802163,
  Step.prime 802189,
  Step.gap 802202 802231 401101 802202 [(267403, 802209, 1)],
  Step.prime 802231, Step.prime 802253, Step.prime 802279, Step.prime 802297,
  Step.gap 802302 802331 401161 802322 [(267439, 802317, 1)],
  Step.prime 802331, Step.prime 802357,
  Step.gap 802358 802387 401179 802358 [(89153, 802377, 4)],
  Step.prime 802387,
  Step.gap 802392 802421 401201 802402 [(267469, 802407, 1)],
  Step.prime 802421, Step.prime 802441, Step.prime 802463, Step.prime 802471,
  Step.prime 802499, Step.prime 802523, Step.prime 802531,
  Step.gap 802544 802573 401279 802558 [(267517, 802551, 1)],
  Step.prime 802573, Step.prime 802597, Step.prime 802609,
  Step.gap 802614 802643 401311 802622 [(267541, 802623, 1)],
  Step.prime 802643, Step.prime 802667,
  Step.gap 802680 802709 401347 802694 [(15739, 802689, 25)],
  Step.prime 802709, Step.prime 802733, Step.prime 802759, Step.prime 802787,
  Step.prime 802811, Step.prime 802831,
  Step.gap 802844 802873 200713 802852 [(57347, 802858, 3), (38231, 802851, 10), (57347, 802858, 10)],
  Step.prime 802873,
  Step.gap 802880 802909 267629 802887 [(200723, 802892, 1), (200723, 802892, 2)],
  Step.prime 802909, Step.prime 802933, Step.prime 802951, Step.prime 802979,
  Step.prime 802987,
  Step.gap 802998 803027 401507 803014 [(267671, 803013, 1)],
  Step.prime 803027, Step.prime 803053, Step.prime 803059, Step.prime 803087,
  Step.prime 803093, Step.prime 803119, Step.prime 803141,
  Step.gap 803142 803171 267721 803163 [(200789, 803156, 1), (200789, 803156, 2)],
  Step.prime 803171, Step.prime 803189, Step.prime 803207, Step.prime 803227,
  Step.prime 803251, Step.prime 803273, Step.prime 803287, Step.prime 803311,
  Step.prime 803333, Step.prime 803359
]

private lemma cert_chunk1 : checkChunk 801701 chunk1 803359 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 803360 803389 401689 803378 [(267791, 803373, 1)],
  Step.prime 803389, Step.prime 803417, Step.prime 803443, Step.prime 803461,
  Step.prime 803483, Step.prime 803501, Step.prime 803519,
  Step.gap 803520 803549 401773 803546 [(160709, 803545, 2)],
  Step.prime 803549,
  Step.gap 803558 803587 267857 803571 [(200891, 803564, 1), (200891, 803564, 2)],
  Step.prime 803587, Step.prime 803611, Step.prime 803629, Step.prime 803651,
  Step.prime 803669, Step.prime 803687,
  Step.gap 803688 803717 267901 803703 [(200929, 803716, 1), (200929, 803716, 2)],
  Step.prime 803717, Step.prime 803741, Step.prime 803749,
  Step.gap 803777 803813 133963 803778 [(3637, 803777, 36), (3637, 803777, 73), (3637, 803777, 110), (3637, 803777, 147), (3637, 803777, 184)],
  Step.gap 803784 803813 401903 803806 [(267929, 803787, 1)],
  Step.prime 803813, Step.prime 803819,
  Step.gap 803820 803849 401917 803834 [(267941, 803823, 1)],
  Step.prime 803849, Step.prime 803867, Step.prime 803893, Step.prime 803921,
  Step.prime 803939, Step.prime 803963, Step.prime 803989, Step.prime 804017,
  Step.prime 804043, Step.prime 804059, Step.prime 804077, Step.prime 804091,
  Step.prime 804119, Step.prime 804127,
  Step.gap 804128 804157 402071 804142 [(268049, 804147, 1)],
  Step.prime 804157, Step.prime 804179, Step.prime 804203, Step.prime 804211,
  Step.prime 804239, Step.prime 804259, Step.prime 804283,
  Step.gap 804284 804313 201073 804292 [(160861, 804305, 1), (160861, 804305, 2), (160861, 804305, 3)],
  Step.prime 804313, Step.prime 804341, Step.prime 804367, Step.prime 804383,
  Step.prime 804409,
  Step.gap 804414 804443 201107 804428 [(160883, 804415, 1), (160883, 804415, 2), (160883, 804415, 3)],
  Step.prime 804443, Step.prime 804449, Step.prime 804473, Step.prime 804497,
  Step.prime 804523, Step.prime 804541, Step.prime 804553, Step.prime 804581,
  Step.prime 804607, Step.prime 804619,
  Step.gap 804624 804653 402313 804626 [(268211, 804633, 1)],
  Step.prime 804653,
  Step.gap 804660 804689 402341 804682 [(160933, 804665, 2)],
  Step.prime 804689, Step.prime 804709,
  Step.gap 804714 804743 402361 804722 [(89413, 804717, 4)],
  Step.prime 804743, Step.prime 804767,
  Step.gap 804774 804803 134129 804774 [(53653, 804795, 2), (32191, 804775, 8), (53653, 804795, 7), (32191, 804775, 16), (53653, 804795, 12)],
  Step.prime 804803, Step.prime 804829, Step.prime 804857, Step.prime 804877,
  Step.prime 804901, Step.prime 804929, Step.prime 804943,
  Step.gap 804954 804983 134161 804966 [(100621, 804968, 1), (100621, 804968, 2), (47351, 804967, 8), (100621, 804968, 5), (100621, 804968, 6)],
  Step.prime 804983, Step.prime 804997
]

private lemma cert_chunk2 : checkChunk 803359 chunk2 804997 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 805019, Step.prime 805037, Step.prime 805061, Step.prime 805081,
  Step.prime 805109, Step.prime 805121,
  Step.gap 805124 805153 201287 805148 [(134191, 805146, 1), (115021, 805147, 3), (134191, 805146, 4)],
  Step.prime 805153, Step.prime 805177, Step.prime 805187, Step.prime 805213,
  Step.prime 805241, Step.prime 805267, Step.prime 805289, Step.prime 805313,
  Step.prime 805339,
  Step.gap 805340 805369 201337 805348 [(161071, 805355, 1), (161071, 805355, 2), (161071, 805355, 3)],
  Step.prime 805369, Step.prime 805397, Step.prime 805421,
  Step.gap 805422 805451 201359 805436 [(161087, 805435, 1), (161087, 805435, 2), (161087, 805435, 3)],
  Step.prime 805451, Step.prime 805471, Step.prime 805499, Step.prime 805523,
  Step.prime 805537, Step.prime 805559, Step.prime 805583, Step.prime 805589,
  Step.gap 805604 805633 402803 805606 [(268537, 805611, 1)],
  Step.prime 805633, Step.prime 805639,
  Step.gap 805658 805687 67139 805668 [(40283, 805660, 1), (40283, 805660, 3), (8663, 805659, 23), (40283, 805660, 6), (40283, 805660, 8), (8663, 805659, 46), (40283, 805660, 11), (40283, 805660, 13), (8663, 805659, 69), (40283, 805660, 16), (40283, 805660, 18)],
  Step.prime 805687, Step.prime 805711, Step.prime 805729, Step.prime 805757,
  Step.gap 805760 805789 402881 805762 [(53719, 805785, 7)],
  Step.prime 805789, Step.prime 805811,
  Step.gap 805814 805843 268613 805839 [(161167, 805835, 1), (161167, 805835, 3)],
  Step.prime 805843, Step.prime 805867, Step.prime 805891, Step.prime 805913,
  Step.prime 805933,
  Step.gap 805938 805967 134327 805962 [(27791, 805939, 4), (27791, 805939, 9), (27791, 805939, 14), (27791, 805939, 19), (27791, 805939, 24)],
  Step.prime 805967, Step.prime 805991, Step.prime 806017, Step.prime 806041,
  Step.prime 806059, Step.prime 806087, Step.prime 806111, Step.prime 806137,
  Step.prime 806159, Step.prime 806177, Step.prime 806203, Step.prime 806213,
  Step.prime 806233, Step.prime 806261, Step.prime 806269, Step.prime 806297,
  Step.prime 806317, Step.prime 806329,
  Step.gap 806334 806363 268783 806349 [(201589, 806356, 1), (201589, 806356, 2)],
  Step.prime 806363, Step.prime 806389,
  Step.gap 806416 806447 42443 806417 [(3877, 806416, 10), (3877, 806416, 21), (3877, 806416, 32), (3877, 806416, 43), (3877, 806416, 54), (3877, 806416, 65), (3877, 806416, 76), (3877, 806416, 87), (3877, 806416, 98), (3877, 806416, 109), (3877, 806416, 120), (3877, 806416, 131), (3877, 806416, 142), (3877, 806416, 153), (3877, 806416, 164), (3877, 806416, 175), (3877, 806416, 186), (3877, 806416, 197)],
  Step.gap 806418 806447 403219 806438 [(268813, 806439, 1)],
  Step.prime 806447, Step.prime 806467, Step.prime 806483, Step.prime 806503,
  Step.prime 806521, Step.prime 806549,
  Step.gap 806550 806579 403289 806578 [(115223, 806561, 3)],
  Step.prime 806579, Step.prime 806581, Step.prime 806609,
  Step.gap 806610 806639 403309 806618 [(161323, 806615, 2)],
  Step.prime 806639, Step.prime 806657, Step.prime 806671
]

private lemma cert_chunk3 : checkChunk 804997 chunk3 806671 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.gap 806690 806719 268897 806691 [(201673, 806692, 1), (201673, 806692, 2)],
  Step.prime 806719, Step.prime 806737, Step.prime 806761, Step.prime 806789,
  Step.prime 806807, Step.prime 806821,
  Step.gap 806828 806857 201709 806836 [(80683, 806830, 2), (17167, 806849, 23), (80683, 806830, 7)],
  Step.prime 806857,
  Step.gap 806864 806893 403439 806878 [(161377, 806885, 2)],
  Step.prime 806893, Step.prime 806917, Step.prime 806941, Step.prime 806951,
  Step.prime 806977, Step.prime 806999, Step.prime 807017,
  Step.gap 807042 807071 134507 807042 [(3571, 807046, 37), (3571, 807046, 75), (983, 807043, 410), (3571, 807046, 150), (3571, 807046, 188)],
  Step.prime 807071, Step.prime 807097, Step.prime 807119, Step.prime 807127,
  Step.prime 807151,
  Step.gap 807152 807181 403577 807154 [(269057, 807171, 1)],
  Step.prime 807181, Step.prime 807203, Step.prime 807221, Step.prime 807241,
  Step.prime 807259, Step.prime 807281, Step.prime 807299,
  Step.gap 807308 807337 403661 807322 [(115331, 807317, 3)],
  Step.prime 807337,
  Step.gap 807342 807371 403681 807362 [(269117, 807351, 1)],
  Step.prime 807371, Step.prime 807383, Step.prime 807409, Step.prime 807427,
  Step.gap 807434 807463 403721 807442 [(47497, 807449, 8)],
  Step.prime 807463, Step.prime 807491, Step.prime 807511, Step.prime 807539,
  Step.prime 807559, Step.prime 807571,
  Step.gap 807578 807607 134597 807582 [(73417, 807587, 1), (73417, 807587, 3), (73417, 807587, 5), (73417, 807587, 7), (73417, 807587, 9)],
  Step.prime 807607, Step.prime 807629, Step.prime 807647,
  Step.gap 807660 807689 403831 807662 [(269221, 807663, 1)],
  Step.prime 807689, Step.prime 807707, Step.prime 807733, Step.prime 807757,
  Step.gap 807758 807787 403889 807778 [(269257, 807771, 1)],
  Step.prime 807787, Step.prime 807809, Step.prime 807817,
  Step.gap 807840 807869 269281 807843 [(201961, 807844, 1), (201961, 807844, 2)],
  Step.prime 807869, Step.prime 807871,
  Step.gap 807872 807901 201973 807892 [(80789, 807890, 2), (24481, 807873, 16), (80789, 807890, 7)],
  Step.prime 807901, Step.prime 807923, Step.prime 807949, Step.prime 807973,
  Step.prime 807997, Step.prime 808021, Step.prime 808039,
  Step.gap 808052 808081 404029 808058 [(269351, 808053, 1)],
  Step.prime 808081, Step.prime 808097, Step.prime 808111,
  Step.gap 808118 808147 269377 808131 [(202031, 808124, 1), (202031, 808124, 2)],
  Step.prime 808147, Step.prime 808169, Step.prime 808187, Step.prime 808211,
  Step.prime 808237, Step.prime 808261, Step.prime 808267,
  Step.gap 808278 808307 269431 808293 [(161659, 808295, 1), (161659, 808295, 3)],
  Step.prime 808307, Step.prime 808309
]

private lemma cert_chunk4 : checkChunk 806671 chunk4 808309 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.gap 808314 808343 404167 808334 [(269441, 808323, 1)],
  Step.prime 808343, Step.prime 808369, Step.prime 808391, Step.prime 808417,
  Step.prime 808441, Step.prime 808459, Step.prime 808481,
  Step.gap 808488 808517 404251 808502 [(115499, 808493, 3)],
  Step.prime 808517, Step.prime 808523,
  Step.gap 808524 808553 404273 808546 [(269513, 808539, 1)],
  Step.prime 808553, Step.prime 808579, Step.prime 808603, Step.prime 808627,
  Step.prime 808651, Step.prime 808679, Step.prime 808699, Step.prime 808721,
  Step.prime 808747, Step.prime 808771, Step.prime 808793,
  Step.gap 808808 808837 73529 808819 [(57773, 808822, 1), (57773, 808822, 2), (57773, 808822, 3), (57773, 808822, 5), (57773, 808822, 6), (57773, 808822, 7), (57773, 808822, 8), (57773, 808822, 10), (57773, 808822, 11), (57773, 808822, 12)],
  Step.prime 808837, Step.prime 808853, Step.prime 808867,
  Step.gap 808890 808919 161779 808895 [(29959, 808893, 5), (29959, 808893, 10), (29959, 808893, 16), (29959, 808893, 21)],
  Step.prime 808919, Step.prime 808937, Step.prime 808961, Step.prime 808981,
  Step.prime 808993,
  Step.gap 808994 809023 404507 809014 [(115571, 808997, 3)],
  Step.prime 809023, Step.prime 809051, Step.prime 809063, Step.prime 809087,
  Step.prime 809101,
  Step.gap 809112 809141 404557 809114 [(115589, 809123, 3)],
  Step.prime 809141, Step.prime 809147, Step.prime 809173, Step.prime 809201,
  Step.prime 809213, Step.prime 809239, Step.prime 809261, Step.prime 809273,
  Step.prime 809297, Step.prime 809323, Step.prime 809339, Step.prime 809359,
  Step.prime 809383, Step.prime 809407, Step.prime 809423, Step.prime 809447,
  Step.prime 809461,
  Step.gap 809462 809491 101183 809464 [(73589, 809479, 1), (73589, 809479, 2), (73589, 809479, 4), (73589, 809479, 5), (73589, 809479, 6), (73589, 809479, 8), (73589, 809479, 9)],
  Step.prime 809491, Step.prime 809507, Step.prime 809527,
  Step.gap 809534 809563 404773 809546 [(269851, 809553, 1)],
  Step.prime 809563, Step.prime 809587, Step.prime 809603, Step.prime 809629,
  Step.gap 809656 809701 101207 809656 [(13723, 809657, 7), (13723, 809657, 14), (13723, 809657, 22), (13723, 809657, 29), (13723, 809657, 36), (13723, 809657, 44), (13723, 809657, 51)],
  Step.gap 809672 809701 404837 809674 [(269891, 809673, 1)],
  Step.prime 809701, Step.prime 809729, Step.prime 809749, Step.prime 809771,
  Step.prime 809797, Step.prime 809821, Step.prime 809843, Step.prime 809869,
  Step.prime 809891, Step.prime 809917, Step.prime 809929,
  Step.gap 809952 809981 404977 809954 [(5827, 809953, 69)],
  Step.prime 809981, Step.prime 809993, Step.prime 810013, Step.prime 810023
]

private lemma cert_chunk5 : checkChunk 808309 chunk5 810023 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 810049, Step.prime 810071, Step.prime 810091, Step.prime 810109,
  Step.prime 810137, Step.prime 810151,
  Step.gap 810162 810191 405089 810178 [(270059, 810177, 1)],
  Step.prime 810191, Step.prime 810209, Step.prime 810223, Step.prime 810239,
  Step.prime 810259, Step.prime 810281, Step.prime 810307, Step.prime 810319,
  Step.prime 810343, Step.prime 810367, Step.prime 810391, Step.prime 810419,
  Step.prime 810443, Step.prime 810457, Step.prime 810473, Step.prime 810493,
  Step.prime 810517, Step.prime 810541, Step.prime 810553, Step.prime 810581,
  Step.prime 810587,
  Step.gap 810614 810643 57901 810614 [(5333, 810616, 10), (5333, 810616, 21), (5333, 810616, 32), (5333, 810616, 43), (5333, 810616, 54), (5333, 810616, 65), (4157, 810615, 97), (5333, 810616, 86), (5333, 810616, 97), (5333, 810616, 108), (5333, 810616, 119), (5333, 810616, 130), (5333, 810616, 141)],
  Step.prime 810643, Step.prime 810671, Step.prime 810697,
  Step.gap 810708 810737 270241 810723 [(202679, 810716, 1), (202679, 810716, 2)],
  Step.prime 810737, Step.prime 810763, Step.prime 810791, Step.prime 810809,
  Step.gap 810810 810839 405413 810826 [(270271, 810813, 1)],
  Step.prime 810839, Step.prime 810853, Step.prime 810881, Step.prime 810907,
  Step.prime 810923, Step.prime 810949, Step.prime 810973, Step.prime 810989,
  Step.gap 811008 811037 270337 811011 [(202753, 811012, 1), (202753, 811012, 2)],
  Step.prime 811037, Step.prime 811039, Step.prime 811067, Step.prime 811081,
  Step.prime 811099, Step.prime 811127, Step.prime 811147, Step.prime 811171,
  Step.prime 811199, Step.prime 811207, Step.prime 811231, Step.prime 811259,
  Step.prime 811277, Step.prime 811297,
  Step.gap 811308 811337 405659 811318 [(270437, 811311, 1)],
  Step.prime 811337, Step.prime 811351, Step.prime 811379, Step.prime 811387,
  Step.prime 811411, Step.prime 811429, Step.prime 811457, Step.prime 811469,
  Step.prime 811493, Step.prime 811519, Step.prime 811523,
  Step.gap 811524 811553 405767 811534 [(270509, 811527, 1)],
  Step.prime 811553, Step.prime 811561, Step.prime 811583, Step.prime 811607,
  Step.prime 811627, Step.prime 811651, Step.prime 811667, Step.prime 811691,
  Step.prime 811709, Step.prime 811729
]

private lemma cert_chunk6 : checkChunk 810023 chunk6 811729 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 811757, Step.prime 811777, Step.prime 811799, Step.prime 811819,
  Step.gap 811832 811861 405917 811834 [(19801, 811841, 20)],
  Step.prime 811861, Step.prime 811879, Step.prime 811897, Step.prime 811919,
  Step.prime 811933, Step.prime 811961, Step.prime 811981, Step.prime 811997,
  Step.prime 812011, Step.prime 812033, Step.prime 812057, Step.prime 812081,
  Step.prime 812101, Step.prime 812129, Step.prime 812137,
  Step.gap 812138 812167 406073 812146 [(270719, 812157, 1)],
  Step.prime 812167, Step.prime 812191, Step.prime 812213, Step.prime 812233,
  Step.prime 812257, Step.prime 812281, Step.prime 812309,
  Step.gap 812312 812341 406169 812338 [(116047, 812329, 3)],
  Step.prime 812341, Step.prime 812363, Step.prime 812387, Step.prime 812401,
  Step.gap 812402 812431 406207 812414 [(35323, 812429, 11)],
  Step.prime 812431, Step.prime 812443, Step.prime 812467, Step.prime 812491,
  Step.prime 812519, Step.prime 812527,
  Step.gap 812553 812587 38693 812553 [(22571, 812556, 1), (22571, 812556, 3), (22571, 812556, 5), (22571, 812556, 6), (22571, 812556, 8), (22571, 812556, 10), (21383, 812554, 12), (22571, 812556, 13), (22571, 812556, 15), (22571, 812556, 17), (22571, 812556, 18), (22571, 812556, 20), (22571, 812556, 22), (21383, 812554, 25), (22571, 812556, 25), (22571, 812556, 27), (22571, 812556, 29), (22571, 812556, 30), (22571, 812556, 32), (22571, 812556, 34)],
  Step.gap 812558 812587 270859 812577 [(203141, 812564, 1), (203141, 812564, 2)],
  Step.prime 812587, Step.prime 812599, Step.prime 812627, Step.prime 812641,
  Step.gap 812642 812671 406331 812662 [(162529, 812645, 2)],
  Step.prime 812671, Step.prime 812699, Step.prime 812717, Step.prime 812731,
  Step.prime 812759, Step.prime 812761,
  Step.gap 812778 812807 162557 812785 [(135463, 812778, 1), (135463, 812778, 2), (135463, 812778, 3), (135463, 812778, 4)],
  Step.prime 812807,
  Step.gap 812820 812849 203209 812836 [(81283, 812830, 2), (24631, 812823, 16), (81283, 812830, 7)],
  Step.prime 812849, Step.prime 812869,
  Step.gap 812892 812921 406447 812894 [(54193, 812895, 7)],
  Step.prime 812921, Step.prime 812939, Step.prime 812963, Step.prime 812969,
  Step.gap 812984 813013 406499 812998 [(116141, 812987, 3)],
  Step.prime 813013, Step.prime 813041, Step.prime 813061, Step.prime 813089,
  Step.prime 813107, Step.prime 813133, Step.prime 813157, Step.prime 813167,
  Step.gap 813170 813199 406591 813182 [(271057, 813171, 1)],
  Step.prime 813199, Step.prime 813227, Step.prime 813251, Step.prime 813277,
  Step.prime 813301, Step.prime 813311,
  Step.gap 813314 813343 406661 813322 [(271109, 813327, 1)],
  Step.prime 813343, Step.prime 813367, Step.prime 813383, Step.prime 813401
]

private lemma cert_chunk7 : checkChunk 811729 chunk7 813401 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 813427, Step.prime 813443,
  Step.gap 813464 813493 67789 813468 [(21407, 813466, 3), (21407, 813466, 6), (21407, 813466, 9), (21407, 813466, 12), (21407, 813466, 15), (18077, 813465, 22), (21407, 813466, 22), (21407, 813466, 25), (21407, 813466, 28), (21407, 813466, 31), (21407, 813466, 34)],
  Step.prime 813493, Step.prime 813511, Step.prime 813529, Step.prime 813541,
  Step.prime 813559, Step.prime 813583, Step.prime 813601, Step.prime 813623,
  Step.prime 813647,
  Step.gap 813648 813677 406837 813674 [(271217, 813651, 1)],
  Step.prime 813677, Step.prime 813697, Step.prime 813721, Step.prime 813749,
  Step.prime 813767,
  Step.gap 813768 813797 271261 813783 [(203449, 813796, 1), (203449, 813796, 2)],
  Step.prime 813797, Step.prime 813817, Step.prime 813833, Step.prime 813847,
  Step.prime 813871, Step.prime 813893, Step.prime 813907, Step.prime 813931,
  Step.gap 813932 813961 406969 813938 [(162791, 813955, 2)],
  Step.prime 813961, Step.prime 813971, Step.prime 813997, Step.prime 814019,
  Step.prime 814043, Step.prime 814069, Step.prime 814097,
  Step.gap 814098 814127 407059 814118 [(271367, 814101, 1)],
  Step.prime 814127, Step.prime 814139,
  Step.gap 814142 814171 407083 814166 [(162829, 814145, 2)],
  Step.prime 814171, Step.prime 814199, Step.prime 814213, Step.prime 814241,
  Step.prime 814243,
  Step.gap 814250 814279 203563 814252 [(162853, 814265, 1), (162853, 814265, 2), (162853, 814265, 3)],
  Step.prime 814279,
  Step.gap 814280 814309 407153 814306 [(271429, 814287, 1)],
  Step.prime 814309, Step.prime 814337,
  Step.gap 814338 814367 407179 814358 [(271451, 814353, 1)],
  Step.prime 814367, Step.prime 814393, Step.prime 814403, Step.prime 814423,
  Step.prime 814447, Step.prime 814469, Step.prime 814493, Step.prime 814501,
  Step.gap 814502 814531 407263 814526 [(271501, 814503, 1)],
  Step.prime 814531, Step.prime 814559, Step.prime 814579, Step.prime 814603,
  Step.prime 814631, Step.prime 814643,
  Step.gap 814658 814687 271553 814659 [(116381, 814667, 2), (116381, 814667, 4)],
  Step.prime 814687, Step.prime 814699, Step.prime 814717, Step.prime 814741,
  Step.prime 814763, Step.prime 814789, Step.prime 814799, Step.prime 814823,
  Step.prime 814841, Step.prime 814859, Step.prime 814883, Step.prime 814903,
  Step.prime 814927, Step.prime 814949,
  Step.gap 814962 814991 407489 814978 [(271657, 814971, 1)],
  Step.prime 814991,
  Step.gap 815000 815029 407509 815018 [(163003, 815015, 2)],
  Step.prime 815029
]

private lemma cert_chunk8 : checkChunk 813401 chunk8 815029 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 815053, Step.prime 815063,
  Step.gap 815091 815123 203773 815092 [(2801, 815091, 72), (2801, 815091, 145), (2801, 815091, 218)],
  Step.gap 815094 815123 271703 815109 [(163021, 815105, 1), (163021, 815105, 3)],
  Step.prime 815123, Step.prime 815149, Step.prime 815173, Step.prime 815197,
  Step.prime 815209, Step.prime 815231, Step.prime 815257, Step.prime 815279,
  Step.prime 815291, Step.prime 815317, Step.prime 815341, Step.prime 815351,
  Step.gap 815360 815389 271787 815361 [(203843, 815372, 1), (203843, 815372, 2)],
  Step.prime 815389, Step.prime 815417, Step.prime 815431, Step.prime 815459,
  Step.prime 815471, Step.prime 815491, Step.prime 815519, Step.prime 815543,
  Step.prime 815569, Step.prime 815587, Step.prime 815599, Step.prime 815627,
  Step.prime 815653, Step.prime 815681, Step.prime 815693, Step.prime 815713,
  Step.prime 815729,
  Step.gap 815757 815809 407879 815758 [(271919, 815757, 1)],
  Step.gap 815780 815809 407893 815786 [(271927, 815781, 1)],
  Step.prime 815809, Step.prime 815831, Step.prime 815851, Step.prime 815869,
  Step.prime 815897, Step.prime 815923, Step.prime 815939, Step.prime 815963,
  Step.prime 815989,
  Step.gap 815990 816019 272003 816009 [(203999, 815996, 1), (203999, 815996, 2)],
  Step.prime 816019, Step.prime 816047,
  Step.gap 816048 816077 204019 816076 [(163211, 816055, 1), (163211, 816055, 2), (163211, 816055, 3)],
  Step.prime 816077, Step.prime 816103, Step.prime 816131, Step.prime 816157,
  Step.prime 816169, Step.prime 816191, Step.prime 816217, Step.prime 816239,
  Step.prime 816251, Step.prime 816271,
  Step.gap 816288 816317 163259 816295 [(74209, 816299, 2), (74209, 816299, 4), (74209, 816299, 6), (74209, 816299, 8)],
  Step.prime 816317, Step.prime 816341, Step.prime 816367, Step.prime 816377,
  Step.prime 816401, Step.prime 816427, Step.prime 816451, Step.prime 816469,
  Step.gap 816470 816499 408241 816482 [(116639, 816473, 3)],
  Step.prime 816499, Step.prime 816521, Step.prime 816547, Step.prime 816559,
  Step.prime 816587, Step.prime 816593,
  Step.gap 816620 816649 408311 816622 [(20939, 816621, 19)],
  Step.prime 816649, Step.prime 816667, Step.prime 816691, Step.prime 816709,
  Step.gap 816714 816743 408361 816722 [(54449, 816735, 7)],
  Step.prime 816743, Step.prime 816769, Step.prime 816779
]

private lemma cert_chunk9 : checkChunk 815029 chunk9 816779 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.gap 816782 816811 408403 816806 [(272269, 816807, 1)],
  Step.prime 816811, Step.prime 816839, Step.prime 816859, Step.prime 816887,
  Step.prime 816911, Step.prime 816929, Step.prime 816947, Step.prime 816971,
  Step.gap 816984 817013 408497 816994 [(272333, 816999, 1)],
  Step.prime 817013, Step.prime 817039, Step.prime 817051, Step.prime 817073,
  Step.prime 817093, Step.prime 817111, Step.prime 817127, Step.prime 817153,
  Step.prime 817169, Step.prime 817183, Step.prime 817211, Step.prime 817237,
  Step.gap 817244 817273 408631 817262 [(272417, 817251, 1)],
  Step.prime 817273, Step.prime 817291, Step.prime 817319, Step.prime 817337,
  Step.prime 817357, Step.prime 817379, Step.prime 817403, Step.prime 817409,
  Step.prime 817433, Step.prime 817457, Step.prime 817483,
  Step.gap 817490 817519 204377 817508 [(90833, 817497, 2), (90833, 817497, 4), (90833, 817497, 6)],
  Step.prime 817519, Step.prime 817529, Step.prime 817549, Step.prime 817567,
  Step.gap 817574 817603 408787 817574 [(163517, 817585, 2)],
  Step.prime 817603,
  Step.gap 817608 817637 408809 817618 [(272539, 817617, 1)],
  Step.prime 817637, Step.prime 817651, Step.prime 817679, Step.prime 817697,
  Step.prime 817723, Step.prime 817727,
  Step.gap 817728 817757 408869 817738 [(272581, 817743, 1)],
  Step.prime 817757, Step.prime 817783, Step.prime 817793,
  Step.gap 817794 817823 408911 817822 [(272603, 817809, 1)],
  Step.prime 817823, Step.prime 817841, Step.prime 817867, Step.prime 817891,
  Step.prime 817919, Step.prime 817933, Step.prime 817951, Step.prime 817979,
  Step.prime 817987, Step.prime 818011, Step.prime 818021,
  Step.gap 818049 818093 272683 818049 [(16361, 818050, 16), (16361, 818050, 33)],
  Step.gap 818064 818093 409033 818066 [(163613, 818065, 2)],
  Step.prime 818093, Step.prime 818113, Step.prime 818123, Step.prime 818143,
  Step.prime 818171, Step.prime 818189,
  Step.gap 818190 818219 409099 818198 [(272737, 818211, 1)],
  Step.prime 818219, Step.prime 818239, Step.prime 818249,
  Step.gap 818252 818281 272759 818277 [(204563, 818252, 1), (204563, 818252, 2)],
  Step.prime 818281, Step.prime 818309, Step.prime 818327, Step.prime 818353,
  Step.prime 818371, Step.prime 818399, Step.prime 818413
]

private lemma cert_chunk10 : checkChunk 816779 chunk10 818413 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 818429, Step.prime 818453, Step.prime 818473,
  Step.gap 818480 818509 204623 818492 [(163697, 818485, 1), (163697, 818485, 2), (163697, 818485, 3)],
  Step.prime 818509,
  Step.gap 818532 818561 409267 818534 [(997, 818537, 410)],
  Step.prime 818561, Step.prime 818581, Step.prime 818603, Step.prime 818621,
  Step.gap 818630 818659 272879 818637 [(163729, 818645, 1), (163729, 818645, 3)],
  Step.prime 818659, Step.prime 818687, Step.prime 818707, Step.prime 818723,
  Step.gap 818751 818813 272917 818751 [(1163, 818752, 234), (1163, 818752, 469)],
  Step.gap 818779 818813 62983 818779 [(40939, 818780, 1), (40939, 818780, 3), (40939, 818780, 4), (40939, 818780, 6), (40939, 818780, 7), (40939, 818780, 9), (40939, 818780, 10), (40939, 818780, 12), (40939, 818780, 13), (40939, 818780, 15), (40939, 818780, 16), (40939, 818780, 18)],
  Step.gap 818784 818813 409397 818794 [(272933, 818799, 1)],
  Step.prime 818813, Step.prime 818837,
  Step.gap 818858 818887 409433 818866 [(13879, 818861, 29)],
  Step.prime 818887, Step.prime 818897,
  Step.gap 818918 818947 409463 818926 [(116989, 818923, 3)],
  Step.prime 818947, Step.prime 818969, Step.prime 818977, Step.prime 819001,
  Step.prime 819029, Step.prime 819037, Step.prime 819061, Step.prime 819083,
  Step.prime 819101,
  Step.gap 819102 819131 273043 819129 [(204781, 819124, 1), (204781, 819124, 2)],
  Step.prime 819131, Step.prime 819157, Step.prime 819173, Step.prime 819187,
  Step.gap 819200 819229 273067 819201 [(204803, 819212, 1), (204803, 819212, 2)],
  Step.prime 819229, Step.prime 819253, Step.prime 819271, Step.prime 819289,
  Step.prime 819317, Step.prime 819319,
  Step.gap 819338 819367 273113 819339 [(37243, 819346, 7), (37243, 819346, 14)],
  Step.prime 819367, Step.prime 819391, Step.prime 819419, Step.prime 819443,
  Step.prime 819463, Step.prime 819491, Step.prime 819509, Step.prime 819523,
  Step.gap 819534 819563 409769 819538 [(273181, 819543, 1)],
  Step.prime 819563, Step.prime 819583, Step.prime 819607, Step.prime 819629,
  Step.prime 819653, Step.prime 819673, Step.prime 819701, Step.prime 819719,
  Step.prime 819739, Step.prime 819761, Step.prime 819787, Step.prime 819811,
  Step.prime 819829, Step.prime 819853,
  Step.gap 819870 819899 91097 819873 [(63067, 819871, 1), (63067, 819871, 2), (63067, 819871, 4), (63067, 819871, 5), (63067, 819871, 7), (63067, 819871, 8), (63067, 819871, 10), (63067, 819871, 11)],
  Step.prime 819899, Step.prime 819913, Step.prime 819937, Step.prime 819943,
  Step.gap 819948 819977 273323 819969 [(163993, 819965, 1), (163993, 819965, 3)],
  Step.prime 819977, Step.prime 819991,
  Step.gap 820008 820037 410009 820018 [(12239, 820013, 33)],
  Step.prime 820037, Step.prime 820051, Step.prime 820073, Step.prime 820093,
  Step.prime 820117, Step.prime 820133
]

private lemma cert_chunk11 : checkChunk 818413 chunk11 820133 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.gap 820134 820163 136693 820158 [(117163, 820141, 1), (117163, 820141, 2), (117163, 820141, 3), (117163, 820141, 4), (117163, 820141, 5)],
  Step.prime 820163, Step.prime 820187, Step.prime 820213, Step.prime 820241,
  Step.prime 820247, Step.prime 820273, Step.prime 820279,
  Step.gap 820290 820319 410149 820298 [(273433, 820299, 1)],
  Step.prime 820319, Step.prime 820343, Step.prime 820367,
  Step.gap 820370 820399 273457 820371 [(205097, 820388, 1), (205097, 820388, 2)],
  Step.prime 820399, Step.prime 820427, Step.prime 820441, Step.prime 820459,
  Step.prime 820481, Step.prime 820489,
  Step.gap 820508 820537 410257 820514 [(273503, 820509, 1)],
  Step.prime 820537, Step.prime 820559, Step.prime 820577, Step.prime 820597,
  Step.prime 820619, Step.prime 820643, Step.prime 820657, Step.prime 820681,
  Step.prime 820691, Step.prime 820711, Step.prime 820733, Step.prime 820759,
  Step.prime 820763, Step.prime 820789, Step.prime 820793,
  Step.gap 820808 820837 410411 820822 [(117259, 820813, 3)],
  Step.prime 820837,
  Step.gap 820844 820873 273617 820851 [(205213, 820852, 1), (205213, 820852, 2)],
  Step.prime 820873, Step.prime 820901, Step.prime 820927,
  Step.gap 820928 820957 410477 820954 [(273643, 820929, 1)],
  Step.prime 820957, Step.prime 820969, Step.prime 820997, Step.prime 821003,
  Step.prime 821027, Step.prime 821053, Step.prime 821081, Step.prime 821101,
  Step.prime 821113, Step.prime 821131, Step.prime 821153, Step.prime 821173,
  Step.gap 821178 821207 273727 821181 [(205297, 821188, 1), (205297, 821188, 2)],
  Step.prime 821207, Step.prime 821209,
  Step.gap 821234 821263 410617 821234 [(43223, 821237, 9)],
  Step.prime 821263, Step.prime 821291, Step.prime 821311, Step.prime 821333,
  Step.gap 821348 821377 273787 821361 [(205339, 821356, 1), (205339, 821356, 2)],
  Step.prime 821377, Step.prime 821383, Step.prime 821411,
  Step.gap 821412 821441 410717 821434 [(17477, 821419, 23)],
  Step.prime 821441, Step.prime 821467, Step.prime 821489, Step.prime 821507,
  Step.prime 821519,
  Step.gap 821522 821551 164309 821545 [(117361, 821527, 1), (117361, 821527, 2), (117361, 821527, 4), (117361, 821527, 5)],
  Step.prime 821551, Step.prime 821573,
  Step.gap 821574 821603 410801 821602 [(117371, 821597, 3)],
  Step.prime 821603,
  Step.gap 821612 821641 410807 821614 [(91291, 821619, 4)],
  Step.prime 821641, Step.prime 821663, Step.prime 821677,
  Step.gap 821705 821741 164341 821705 [(136951, 821706, 1), (136951, 821706, 2), (136951, 821706, 3), (136951, 821706, 4)],
  Step.gap 821712 821741 410857 821714 [(117389, 821723, 3)],
  Step.prime 821741
]

private lemma cert_chunk12 : checkChunk 820133 chunk12 821741 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 821759, Step.prime 821771,
  Step.gap 821772 821801 410899 821798 [(273929, 821787, 1)],
  Step.prime 821801, Step.prime 821827, Step.prime 821851, Step.prime 821879,
  Step.prime 821897, Step.prime 821911, Step.prime 821939, Step.prime 821941,
  Step.gap 821942 821971 410983 821966 [(43261, 821959, 9)],
  Step.prime 821971, Step.prime 821999, Step.prime 822013, Step.prime 822037,
  Step.prime 822049, Step.prime 822067, Step.prime 822079,
  Step.gap 822084 822113 411049 822098 [(274033, 822099, 1)],
  Step.prime 822113, Step.prime 822139, Step.prime 822167, Step.prime 822191,
  Step.prime 822197, Step.prime 822223, Step.prime 822233, Step.prime 822259,
  Step.prime 822277, Step.prime 822299, Step.prime 822323, Step.prime 822347,
  Step.prime 822361, Step.prime 822389, Step.prime 822407, Step.prime 822433,
  Step.gap 822461 822517 137077 822462 [(617, 822461, 222), (617, 822461, 444), (617, 822461, 666), (617, 822461, 888), (617, 822461, 1110)],
  Step.gap 822488 822517 274163 822489 [(102811, 822488, 2), (102811, 822488, 5)],
  Step.prime 822517, Step.prime 822541, Step.prime 822557, Step.prime 822581,
  Step.prime 822607, Step.prime 822631,
  Step.gap 822638 822667 274213 822639 [(205663, 822652, 1), (205663, 822652, 2)],
  Step.prime 822667, Step.prime 822691, Step.prime 822713, Step.prime 822739,
  Step.prime 822763, Step.prime 822791, Step.prime 822803, Step.prime 822823,
  Step.prime 822839, Step.prime 822853, Step.prime 822881, Step.prime 822907,
  Step.gap 822920 822949 164587 822935 [(22859, 822924, 7), (22859, 822924, 14), (22859, 822924, 21), (22859, 822924, 28)],
  Step.prime 822949, Step.prime 822973, Step.prime 823001, Step.prime 823013,
  Step.prime 823033, Step.prime 823051,
  Step.gap 823077 823117 91453 823077 [(1223, 823079, 74), (1223, 823079, 149), (1223, 823079, 224), (1223, 823079, 299), (1223, 823079, 373), (1223, 823079, 448), (1223, 823079, 523), (1223, 823079, 598)],
  Step.gap 823088 823117 164621 823105 [(137183, 823098, 1), (137183, 823098, 2), (137183, 823098, 3), (137183, 823098, 4)],
  Step.prime 823117, Step.prime 823129, Step.prime 823153, Step.prime 823177,
  Step.prime 823201, Step.prime 823219, Step.prime 823243, Step.prime 823271,
  Step.prime 823283, Step.prime 823309, Step.prime 823337, Step.prime 823357,
  Step.prime 823373, Step.prime 823399, Step.prime 823421, Step.prime 823447,
  Step.prime 823457, Step.prime 823483
]

private lemma cert_chunk13 : checkChunk 821741 chunk13 823483 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 823499, Step.prime 823519, Step.prime 823547, Step.prime 823573,
  Step.prime 823601, Step.prime 823621, Step.prime 823643, Step.prime 823663,
  Step.prime 823679, Step.prime 823703, Step.prime 823729, Step.prime 823747,
  Step.prime 823759, Step.prime 823787, Step.prime 823799, Step.prime 823819,
  Step.prime 823843,
  Step.gap 823848 823877 205967 823868 [(164771, 823855, 1), (164771, 823855, 2), (164771, 823855, 3)],
  Step.prime 823877, Step.prime 823903, Step.prime 823913,
  Step.gap 823932 823961 411967 823934 [(74903, 823933, 5)],
  Step.prime 823961, Step.prime 823981, Step.prime 823997, Step.prime 824017,
  Step.prime 824039, Step.prime 824063, Step.prime 824081, Step.prime 824099,
  Step.prime 824123, Step.prime 824147,
  Step.gap 824150 824179 412081 824162 [(274723, 824169, 1)],
  Step.prime 824179, Step.prime 824191,
  Step.gap 824198 824227 412109 824218 [(274739, 824217, 1)],
  Step.prime 824227, Step.prime 824233,
  Step.gap 824240 824269 412127 824254 [(274751, 824253, 1)],
  Step.prime 824269, Step.prime 824287,
  Step.gap 824310 824339 412157 824314 [(8677, 824315, 47)],
  Step.prime 824339,
  Step.gap 824361 824393 274787 824361 [(17921, 824366, 15), (17921, 824366, 30)],
  Step.gap 824364 824393 412193 824386 [(54959, 824385, 7)],
  Step.prime 824393, Step.prime 824419, Step.prime 824443, Step.prime 824459,
  Step.prime 824477, Step.prime 824501, Step.prime 824513, Step.prime 824539,
  Step.prime 824563, Step.prime 824591, Step.prime 824609,
  Step.gap 824612 824641 274871 824613 [(206153, 824612, 1), (206153, 824612, 2)],
  Step.prime 824641, Step.prime 824669, Step.prime 824683, Step.prime 824701,
  Step.prime 824723, Step.prime 824749, Step.prime 824777, Step.prime 824801,
  Step.prime 824821, Step.prime 824843, Step.prime 824861,
  Step.gap 824864 824893 274961 824883 [(206221, 824884, 1), (206221, 824884, 2)],
  Step.prime 824893, Step.prime 824921, Step.prime 824947, Step.prime 824951,
  Step.prime 824977, Step.prime 825001
]

private lemma cert_chunk14 : checkChunk 823483 chunk14 825000 = true := by
  decide +kernel

private lemma erdos_677_m_800000_to_824999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 800000 ≤ m → m < 825000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 801701
  · exact checkChunk_sound chunk0 800000 801701 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 803359
    · exact checkChunk_sound chunk1 801701 803359 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 804997
      · exact checkChunk_sound chunk2 803359 804997 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 806671
        · exact checkChunk_sound chunk3 804997 806671 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 808309
          · exact checkChunk_sound chunk4 806671 808309 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 810023
            · exact checkChunk_sound chunk5 808309 810023 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 811729
              · exact checkChunk_sound chunk6 810023 811729 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 813401
                · exact checkChunk_sound chunk7 811729 813401 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 815029
                  · exact checkChunk_sound chunk8 813401 815029 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 816779
                    · exact checkChunk_sound chunk9 815029 816779 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 818413
                      · exact checkChunk_sound chunk10 816779 818413 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 820133
                        · exact checkChunk_sound chunk11 818413 820133 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 821741
                          · exact checkChunk_sound chunk12 820133 821741 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 823483
                            · exact checkChunk_sound chunk13 821741 823483 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 823483 825000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_800000_to_824999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
