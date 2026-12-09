import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [200000, 225000)` for all `29 <= k` using a 1239-step
prime-ladder and multi-witness gap certificate (1075 prime steps, 164 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 240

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 226000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 240) * (3 + 2 * 240) := by omega
    have hnodiv := noDivFrom_sound n 240 3 h (by omega) hbound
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
    decide (p2 < 226000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 226000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 226000) &&
    isPrimeFast pNext &&
    decide (p1 < 226000) && isPrimeFast p1 &&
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
  Step.prime 200029, Step.prime 200041, Step.prime 200063, Step.prime 200087,
  Step.gap 200088 200117 100057 200114 [(66701, 200103, 1)],
  Step.prime 200117, Step.prime 200131, Step.prime 200159, Step.prime 200183,
  Step.prime 200201, Step.prime 200227, Step.prime 200237, Step.prime 200257,
  Step.prime 200273, Step.prime 200297, Step.prime 200323, Step.prime 200351,
  Step.prime 200371, Step.prime 200383, Step.prime 200407,
  Step.gap 200408 200437 100213 200426 [(66809, 200427, 1)],
  Step.prime 200437, Step.prime 200461, Step.prime 200483,
  Step.gap 200484 200513 50123 200492 [(40099, 200495, 1), (40099, 200495, 2), (40099, 200495, 3)],
  Step.prime 200513,
  Step.gap 200539 200569 100271 200542 [(6469, 200539, 15)],
  Step.gap 200540 200569 100279 200558 [(66853, 200559, 1)],
  Step.prime 200569, Step.prime 200597, Step.prime 200609,
  Step.gap 200610 200639 100313 200626 [(66877, 200631, 1)],
  Step.prime 200639, Step.prime 200657, Step.prime 200671, Step.prime 200699,
  Step.prime 200723, Step.prime 200731,
  Step.gap 200742 200771 100379 200758 [(66919, 200757, 1)],
  Step.prime 200771, Step.prime 200797, Step.prime 200807,
  Step.gap 200814 200843 100417 200834 [(66943, 200829, 1)],
  Step.prime 200843, Step.prime 200869, Step.prime 200891, Step.prime 200909,
  Step.prime 200929,
  Step.gap 200942 200971 40189 200945 [(33493, 200958, 1), (33493, 200958, 2), (33493, 200958, 3), (33493, 200958, 4)],
  Step.prime 200971, Step.prime 200989, Step.prime 201011, Step.prime 201037,
  Step.prime 201049, Step.prime 201073, Step.prime 201101, Step.prime 201121,
  Step.prime 201139, Step.prime 201167, Step.prime 201193, Step.prime 201211,
  Step.prime 201233, Step.prime 201251,
  Step.gap 201252 201281 40253 201265 [(28753, 201271, 1), (28753, 201271, 2), (28753, 201271, 4), (28753, 201271, 5)],
  Step.prime 201281, Step.prime 201307, Step.prime 201329, Step.prime 201337,
  Step.prime 201359,
  Step.gap 201360 201389 100693 201386 [(67129, 201387, 1)],
  Step.prime 201389, Step.prime 201413, Step.prime 201437, Step.prime 201451,
  Step.prime 201473, Step.prime 201499, Step.prime 201517,
  Step.gap 201518 201547 100769 201538 [(67181, 201543, 1)],
  Step.prime 201547, Step.prime 201557, Step.prime 201581, Step.prime 201599
]
private lemma cert_chunk0 : checkChunk 200000 chunk0 201599 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 201623, Step.prime 201629, Step.prime 201653, Step.prime 201673,
  Step.prime 201701, Step.prime 201709, Step.prime 201731, Step.prime 201757,
  Step.prime 201781, Step.prime 201809, Step.prime 201833, Step.prime 201847,
  Step.gap 201852 201881 100937 201874 [(67289, 201867, 1)],
  Step.prime 201881, Step.prime 201907, Step.prime 201923, Step.prime 201947,
  Step.prime 201973, Step.prime 202001, Step.prime 202021, Step.prime 202049,
  Step.prime 202067, Step.prime 202087, Step.prime 202109, Step.prime 202129,
  Step.gap 202154 202183 50539 202156 [(13477, 202155, 3), (13477, 202155, 7), (13477, 202155, 11)],
  Step.prime 202183, Step.prime 202201, Step.prime 202219, Step.prime 202243,
  Step.gap 202248 202277 67421 202263 [(15559, 202267, 4), (15559, 202267, 8)],
  Step.prime 202277, Step.prime 202291, Step.prime 202309, Step.prime 202327,
  Step.prime 202343, Step.prime 202361, Step.prime 202387, Step.prime 202409,
  Step.gap 202412 202441 101209 202418 [(67477, 202431, 1)],
  Step.prime 202441,
  Step.gap 202442 202471 101221 202442 [(67489, 202467, 1)],
  Step.prime 202471, Step.prime 202493, Step.prime 202519, Step.prime 202529,
  Step.prime 202549, Step.prime 202577, Step.prime 202591, Step.prime 202613,
  Step.prime 202639, Step.prime 202667, Step.prime 202693, Step.prime 202717,
  Step.prime 202733, Step.prime 202757, Step.prime 202777, Step.prime 202799,
  Step.prime 202823, Step.prime 202841, Step.prime 202859, Step.prime 202879,
  Step.prime 202907, Step.prime 202933, Step.prime 202949, Step.prime 202973,
  Step.prime 202999, Step.prime 203023, Step.prime 203051, Step.prime 203057,
  Step.gap 203074 203117 101537 203074 [(8123, 203075, 12)],
  Step.gap 203088 203117 67699 203097 [(50773, 203092, 1), (50773, 203092, 2)],
  Step.prime 203117, Step.prime 203141,
  Step.gap 203144 203173 101581 203162 [(67723, 203169, 1)],
  Step.prime 203173, Step.prime 203183, Step.prime 203209, Step.prime 203233,
  Step.prime 203249,
  Step.gap 203250 203279 101627 203254 [(67759, 203277, 1)],
  Step.prime 203279, Step.prime 203293
]
private lemma cert_chunk1 : checkChunk 201599 chunk1 203293 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 203321, Step.prime 203341, Step.prime 203363, Step.prime 203387,
  Step.prime 203393, Step.prime 203419, Step.prime 203431, Step.prime 203459,
  Step.prime 203461,
  Step.gap 203487 203531 67829 203487 [(6359, 203488, 10), (6359, 203488, 21)],
  Step.gap 203502 203531 25439 203512 [(13567, 203505, 1), (13567, 203505, 3), (13567, 203505, 5), (13567, 203505, 7), (13567, 203505, 9), (13567, 203505, 11), (13567, 203505, 13)],
  Step.prime 203531, Step.prime 203549, Step.prime 203569, Step.prime 203591,
  Step.prime 203617, Step.prime 203641, Step.prime 203669,
  Step.gap 203684 203713 50923 203692 [(40739, 203695, 1), (40739, 203695, 2), (40739, 203695, 3)],
  Step.prime 203713,
  Step.gap 203732 203761 101869 203738 [(22637, 203733, 4)],
  Step.prime 203761, Step.prime 203789, Step.prime 203809, Step.prime 203821,
  Step.prime 203843, Step.prime 203869, Step.prime 203897, Step.prime 203921,
  Step.prime 203947, Step.prime 203971, Step.prime 203999, Step.prime 204023,
  Step.prime 204047, Step.prime 204067,
  Step.gap 204072 204101 102043 204086 [(40819, 204095, 2)],
  Step.prime 204101, Step.prime 204107, Step.prime 204133, Step.prime 204161,
  Step.prime 204173,
  Step.gap 204201 204233 102101 204202 [(2521, 204201, 40)],
  Step.gap 204204 204233 102107 204214 [(68071, 204213, 1)],
  Step.prime 204233, Step.prime 204251,
  Step.gap 204270 204299 102139 204278 [(22697, 204273, 4)],
  Step.prime 204299, Step.prime 204319, Step.prime 204331, Step.prime 204359,
  Step.prime 204377, Step.prime 204397,
  Step.gap 204398 204427 102203 204406 [(68141, 204423, 1)],
  Step.prime 204427, Step.prime 204443, Step.prime 204461, Step.prime 204487,
  Step.prime 204511, Step.prime 204521,
  Step.gap 204528 204557 51137 204548 [(29221, 204547, 1), (29221, 204547, 3), (29221, 204547, 5)],
  Step.prime 204557, Step.prime 204583, Step.prime 204601, Step.prime 204623,
  Step.prime 204641, Step.prime 204667, Step.prime 204679, Step.prime 204707,
  Step.prime 204733, Step.prime 204751,
  Step.gap 204752 204781 51193 204772 [(34129, 204774, 1), (29251, 204757, 3), (34129, 204774, 4)],
  Step.prime 204781, Step.prime 204803, Step.prime 204821,
  Step.gap 204828 204857 68281 204843 [(20483, 204830, 3), (20483, 204830, 6)],
  Step.prime 204857, Step.prime 204871, Step.prime 204887, Step.prime 204913,
  Step.prime 204931, Step.prime 204947, Step.prime 204973
]
private lemma cert_chunk2 : checkChunk 203293 chunk2 204973 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 204983,
  Step.gap 204990 205019 102503 205006 [(29287, 205009, 3)],
  Step.prime 205019, Step.prime 205043, Step.prime 205069, Step.prime 205097,
  Step.prime 205111, Step.prime 205133, Step.prime 205157, Step.prime 205171,
  Step.prime 205187, Step.prime 205213, Step.prime 205237, Step.prime 205253,
  Step.prime 205267,
  Step.gap 205268 205297 102647 205294 [(41057, 205285, 2)],
  Step.prime 205297, Step.prime 205319, Step.prime 205339, Step.prime 205357,
  Step.gap 205362 205391 51343 205372 [(41077, 205385, 1), (41077, 205385, 2), (41077, 205385, 3)],
  Step.prime 205391, Step.prime 205417, Step.prime 205441, Step.prime 205463,
  Step.prime 205487, Step.prime 205507, Step.prime 205529, Step.prime 205553,
  Step.prime 205559,
  Step.gap 205560 205589 102793 205586 [(68521, 205563, 1)],
  Step.prime 205589, Step.prime 205607, Step.prime 205633, Step.prime 205661,
  Step.prime 205663,
  Step.gap 205674 205703 102841 205682 [(29383, 205681, 3)],
  Step.prime 205703, Step.prime 205721,
  Step.gap 205730 205759 102871 205742 [(68581, 205743, 1)],
  Step.prime 205759, Step.prime 205783,
  Step.gap 205788 205817 68597 205791 [(51449, 205796, 1), (51449, 205796, 2)],
  Step.prime 205817, Step.prime 205837, Step.prime 205847,
  Step.gap 205850 205879 102931 205862 [(12109, 205853, 8)],
  Step.prime 205879, Step.prime 205883,
  Step.gap 205884 205913 102953 205906 [(68633, 205899, 1)],
  Step.prime 205913, Step.prime 205937, Step.prime 205963, Step.prime 205991,
  Step.prime 206009, Step.prime 206033, Step.prime 206051, Step.prime 206077,
  Step.prime 206083,
  Step.gap 206094 206123 103049 206098 [(68699, 206097, 1)],
  Step.prime 206123,
  Step.gap 206124 206153 103069 206138 [(68713, 206139, 1)],
  Step.prime 206153, Step.prime 206179, Step.prime 206203, Step.prime 206221,
  Step.prime 206249, Step.prime 206273, Step.prime 206299, Step.prime 206303,
  Step.gap 206312 206341 68777 206331 [(51581, 206324, 1), (51581, 206324, 2)],
  Step.prime 206341, Step.prime 206369, Step.prime 206383, Step.prime 206411,
  Step.prime 206419, Step.prime 206447, Step.prime 206467, Step.prime 206489,
  Step.prime 206501, Step.prime 206527, Step.prime 206551,
  Step.gap 206564 206593 103289 206578 [(8263, 206575, 12)]
]
private lemma cert_chunk3 : checkChunk 204973 chunk3 206564 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 206593, Step.prime 206603, Step.prime 206627, Step.prime 206651,
  Step.gap 206670 206699 68891 206673 [(12917, 206672, 5), (12917, 206672, 10)],
  Step.prime 206699,
  Step.gap 206720 206749 68909 206727 [(25841, 206728, 2), (25841, 206728, 5)],
  Step.prime 206749,
  Step.gap 206750 206779 103387 206774 [(68917, 206751, 1)],
  Step.prime 206779, Step.prime 206807, Step.prime 206827,
  Step.gap 206850 206879 51713 206852 [(3761, 206855, 13), (3761, 206855, 27), (3761, 206855, 41)],
  Step.prime 206879, Step.prime 206897, Step.prime 206923, Step.prime 206951,
  Step.prime 206953,
  Step.gap 206964 206993 103483 206966 [(68993, 206979, 1)],
  Step.prime 206993, Step.prime 207017, Step.prime 207041, Step.prime 207061,
  Step.prime 207079,
  Step.gap 207084 207113 103553 207106 [(69031, 207093, 1)],
  Step.prime 207113, Step.prime 207139,
  Step.gap 207140 207169 103583 207166 [(23017, 207153, 4)],
  Step.prime 207169, Step.prime 207197, Step.prime 207199, Step.prime 207227,
  Step.prime 207241, Step.prime 207269, Step.prime 207293, Step.prime 207307,
  Step.prime 207331, Step.prime 207343, Step.prime 207371, Step.prime 207377,
  Step.prime 207401, Step.prime 207409, Step.prime 207433, Step.prime 207457,
  Step.prime 207481, Step.prime 207509, Step.prime 207523, Step.prime 207551,
  Step.prime 207569, Step.prime 207593, Step.prime 207619, Step.prime 207643,
  Step.prime 207671, Step.prime 207679,
  Step.gap 207680 207709 103843 207686 [(69233, 207699, 1)],
  Step.prime 207709, Step.prime 207721, Step.prime 207743, Step.prime 207769,
  Step.prime 207797, Step.prime 207821, Step.prime 207847, Step.prime 207869,
  Step.prime 207877,
  Step.gap 207894 207923 103951 207902 [(41579, 207895, 2)],
  Step.prime 207923, Step.prime 207947, Step.prime 207973, Step.prime 208001,
  Step.prime 208009, Step.prime 208037, Step.prime 208057, Step.prime 208073,
  Step.prime 208099, Step.prime 208121, Step.prime 208147,
  Step.gap 208160 208189 104087 208174 [(69389, 208167, 1)],
  Step.prime 208189, Step.prime 208217, Step.prime 208231, Step.prime 208253,
  Step.prime 208279, Step.prime 208291
]
private lemma cert_chunk4 : checkChunk 206564 chunk4 208291 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 208319, Step.prime 208337,
  Step.gap 208338 208367 104183 208366 [(41669, 208345, 2)],
  Step.prime 208367, Step.prime 208393, Step.prime 208409, Step.prime 208433,
  Step.prime 208459, Step.prime 208469, Step.prime 208493, Step.prime 208519,
  Step.prime 208529, Step.prime 208553, Step.prime 208577, Step.prime 208591,
  Step.prime 208609, Step.prime 208631, Step.prime 208657, Step.prime 208673,
  Step.prime 208699, Step.prime 208721, Step.prime 208739, Step.prime 208759,
  Step.prime 208787, Step.prime 208807,
  Step.gap 208808 208837 104417 208834 [(29833, 208831, 3)],
  Step.prime 208837, Step.prime 208843,
  Step.gap 208848 208877 69623 208869 [(41771, 208855, 1), (41771, 208855, 3)],
  Step.prime 208877, Step.prime 208891, Step.prime 208907, Step.prime 208933,
  Step.prime 208961, Step.prime 208963, Step.prime 208991, Step.prime 208997,
  Step.prime 209021, Step.prime 209039, Step.prime 209063, Step.prime 209089,
  Step.gap 209094 209123 104551 209102 [(29873, 209111, 3)],
  Step.prime 209123, Step.prime 209147, Step.prime 209173, Step.prime 209201,
  Step.prime 209227, Step.prime 209249, Step.prime 209269,
  Step.gap 209270 209299 104639 209278 [(69763, 209289, 1)],
  Step.prime 209299, Step.prime 209327, Step.prime 209353, Step.prime 209381,
  Step.prime 209401,
  Step.gap 209402 209431 104711 209422 [(69809, 209427, 1)],
  Step.prime 209431, Step.prime 209459, Step.prime 209477, Step.prime 209497,
  Step.prime 209519, Step.prime 209543, Step.prime 209569, Step.prime 209597,
  Step.prime 209623, Step.prime 209647, Step.prime 209669, Step.prime 209687,
  Step.prime 209707, Step.prime 209719, Step.prime 209743, Step.prime 209771,
  Step.prime 209789, Step.prime 209813, Step.prime 209837, Step.prime 209861,
  Step.prime 209887,
  Step.gap 209888 209917 104953 209906 [(41983, 209915, 2)],
  Step.prime 209917, Step.prime 209939, Step.prime 209959, Step.prime 209987
]
private lemma cert_chunk5 : checkChunk 208291 chunk5 209987 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 210011, Step.prime 210037, Step.prime 210053, Step.prime 210071,
  Step.prime 210097, Step.prime 210113, Step.prime 210139, Step.prime 210157,
  Step.prime 210173, Step.prime 210193, Step.prime 210209, Step.prime 210233,
  Step.prime 210257, Step.prime 210283, Step.prime 210299, Step.prime 210323,
  Step.prime 210347, Step.prime 210361,
  Step.gap 210362 210391 70123 210369 [(42073, 210365, 1), (42073, 210365, 3)],
  Step.prime 210391, Step.prime 210407, Step.prime 210421, Step.prime 210437,
  Step.prime 210461, Step.prime 210487, Step.prime 210499, Step.prime 210527,
  Step.prime 210533, Step.prime 210557,
  Step.gap 210568 210599 26321 210568 [(11699, 210582, 2), (11699, 210582, 4), (11699, 210582, 6), (11083, 210577, 9), (11699, 210582, 11), (11699, 210582, 13), (11699, 210582, 15)],
  Step.gap 210570 210599 70199 210597 [(21059, 210590, 3), (21059, 210590, 6)],
  Step.prime 210599, Step.prime 210619, Step.prime 210643, Step.prime 210671,
  Step.gap 210680 210709 105341 210682 [(70229, 210687, 1)],
  Step.prime 210709, Step.prime 210731, Step.prime 210739, Step.prime 210761,
  Step.prime 210773,
  Step.gap 210774 210803 105401 210802 [(42157, 210785, 2)],
  Step.prime 210803, Step.prime 210827, Step.prime 210853, Step.prime 210869,
  Step.gap 210872 210901 105449 210898 [(70297, 210891, 1)],
  Step.prime 210901, Step.prime 210929, Step.prime 210943, Step.prime 210967,
  Step.gap 210978 211007 105491 210982 [(70327, 210981, 1)],
  Step.prime 211007,
  Step.gap 211010 211039 105517 211034 [(23447, 211023, 4)],
  Step.prime 211039, Step.prime 211067, Step.prime 211093, Step.prime 211097,
  Step.gap 211100 211129 105563 211126 [(70373, 211119, 1)],
  Step.prime 211129, Step.prime 211153, Step.prime 211177, Step.prime 211199,
  Step.prime 211219, Step.prime 211247, Step.prime 211271, Step.prime 211297,
  Step.prime 211319, Step.prime 211339, Step.prime 211349, Step.prime 211373,
  Step.gap 211374 211403 105701 211402 [(70459, 211377, 1)],
  Step.prime 211403, Step.prime 211427, Step.prime 211441, Step.prime 211469,
  Step.prime 211493, Step.prime 211507,
  Step.gap 211514 211543 105767 211534 [(70507, 211521, 1)],
  Step.prime 211543, Step.prime 211571, Step.prime 211597, Step.prime 211619
]
private lemma cert_chunk6 : checkChunk 209987 chunk6 211619 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 211643, Step.prime 211663, Step.prime 211691, Step.prime 211711,
  Step.prime 211727, Step.prime 211747,
  Step.gap 211748 211777 105883 211766 [(70589, 211767, 1)],
  Step.prime 211777, Step.prime 211801, Step.prime 211817,
  Step.gap 211830 211859 26479 211832 [(23537, 211833, 1), (23537, 211833, 2), (23537, 211833, 3), (23537, 211833, 4), (23537, 211833, 5), (23537, 211833, 6), (23537, 211833, 7)],
  Step.prime 211859, Step.prime 211879, Step.prime 211891,
  Step.gap 211898 211927 105953 211906 [(70639, 211917, 1)],
  Step.prime 211927, Step.prime 211949, Step.prime 211969, Step.prime 211997,
  Step.gap 212000 212029 106013 212026 [(70667, 212001, 1)],
  Step.prime 212029, Step.prime 212057, Step.prime 212081, Step.prime 212099,
  Step.prime 212123, Step.prime 212141, Step.prime 212167, Step.prime 212183,
  Step.prime 212209, Step.prime 212227, Step.prime 212243,
  Step.gap 212252 212281 106129 212258 [(70753, 212259, 1)],
  Step.prime 212281, Step.prime 212297,
  Step.gap 212324 212353 106163 212326 [(149, 212325, 712)],
  Step.prime 212353, Step.prime 212369, Step.prime 212383, Step.prime 212411,
  Step.prime 212437, Step.prime 212461, Step.prime 212479, Step.prime 212507,
  Step.gap 212528 212557 70843 212529 [(857, 212536, 82), (857, 212536, 165)],
  Step.prime 212557, Step.prime 212579, Step.prime 212593,
  Step.gap 212598 212627 106307 212614 [(70867, 212601, 1)],
  Step.prime 212627, Step.prime 212651, Step.prime 212677, Step.prime 212701,
  Step.gap 212728 212777 26591 212728 [(1013, 212730, 26), (1013, 212730, 52), (1013, 212730, 78), (233, 212729, 456), (1013, 212730, 131), (1013, 212730, 157), (1013, 212730, 183)],
  Step.gap 212748 212777 70919 212757 [(53189, 212756, 1), (53189, 212756, 2)],
  Step.prime 212777, Step.prime 212801, Step.prime 212827, Step.prime 212851,
  Step.prime 212873, Step.prime 212897, Step.prime 212923,
  Step.gap 212940 212969 70981 212943 [(42589, 212945, 1), (42589, 212945, 3)],
  Step.prime 212969, Step.prime 212987, Step.prime 212999, Step.prime 213023,
  Step.prime 213043, Step.prime 213067, Step.prime 213091, Step.prime 213119,
  Step.prime 213139, Step.prime 213149, Step.prime 213173, Step.prime 213193,
  Step.prime 213217, Step.prime 213229, Step.prime 213253, Step.prime 213281,
  Step.prime 213307, Step.prime 213329, Step.prime 213349, Step.prime 213361
]
private lemma cert_chunk7 : checkChunk 211619 chunk7 213361 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 213383, Step.prime 213407,
  Step.gap 213420 213449 71143 213429 [(53359, 213436, 1), (53359, 213436, 2)],
  Step.prime 213449, Step.prime 213467, Step.prime 213491,
  Step.gap 213494 213523 106759 213518 [(71171, 213513, 1)],
  Step.prime 213523, Step.prime 213539, Step.prime 213557,
  Step.gap 213560 213589 106787 213574 [(71191, 213573, 1)],
  Step.prime 213589, Step.prime 213613, Step.prime 213641, Step.prime 213659,
  Step.gap 213684 213713 42737 213685 [(26711, 213688, 1), (26711, 213688, 3), (26711, 213688, 4), (26711, 213688, 6)],
  Step.prime 213713, Step.prime 213737, Step.prime 213751,
  Step.gap 213762 213791 71257 213771 [(53441, 213764, 1), (53441, 213764, 2)],
  Step.prime 213791, Step.prime 213799, Step.prime 213827, Step.prime 213847,
  Step.prime 213859, Step.prime 213887, Step.prime 213901, Step.prime 213929,
  Step.prime 213953, Step.prime 213977, Step.prime 214003, Step.prime 214031,
  Step.prime 214051, Step.prime 214069, Step.prime 214091,
  Step.gap 214100 214129 107057 214114 [(42821, 214105, 2)],
  Step.prime 214129, Step.prime 214147, Step.prime 214163, Step.prime 214189,
  Step.prime 214213, Step.prime 214237, Step.prime 214259, Step.prime 214283,
  Step.prime 214309,
  Step.gap 214322 214351 71443 214329 [(21433, 214330, 3), (21433, 214330, 6)],
  Step.prime 214351, Step.prime 214373, Step.prime 214399,
  Step.gap 214404 214433 107209 214418 [(71473, 214419, 1)],
  Step.prime 214433, Step.prime 214457, Step.prime 214483, Step.prime 214507,
  Step.prime 214531, Step.prime 214559, Step.prime 214561, Step.prime 214589,
  Step.prime 214607, Step.prime 214631, Step.prime 214657, Step.prime 214673,
  Step.prime 214691,
  Step.gap 214694 214723 107357 214714 [(71569, 214707, 1)],
  Step.prime 214723, Step.prime 214741, Step.prime 214763, Step.prime 214789,
  Step.prime 214817, Step.prime 214831, Step.prime 214853, Step.prime 214867,
  Step.prime 214891, Step.prime 214913, Step.prime 214939, Step.prime 214967,
  Step.prime 214993,
  Step.gap 215021 215051 35837 215022 [(4057, 215021, 8), (4057, 215021, 17), (4057, 215021, 26), (4057, 215021, 35), (4057, 215021, 44)],
  Step.gap 215022 215051 53759 215036 [(35839, 215034, 1), (23893, 215037, 4), (35839, 215034, 4)],
  Step.prime 215051, Step.prime 215077, Step.prime 215087,
  Step.gap 215094 215123 71699 215097 [(53777, 215108, 1), (53777, 215108, 2)]
]
private lemma cert_chunk8 : checkChunk 213361 chunk8 215094 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 215123, Step.prime 215143, Step.prime 215161, Step.prime 215183,
  Step.prime 215197,
  Step.gap 215210 215239 107609 215218 [(71741, 215223, 1)],
  Step.prime 215239, Step.prime 215261, Step.prime 215279, Step.prime 215297,
  Step.prime 215317, Step.prime 215329, Step.prime 215353, Step.prime 215381,
  Step.prime 215399, Step.prime 215417, Step.prime 215443, Step.prime 215471,
  Step.prime 215497, Step.prime 215521, Step.prime 215531,
  Step.gap 215534 215563 107777 215554 [(71849, 215547, 1)],
  Step.prime 215563, Step.prime 215587,
  Step.gap 215588 215617 71867 215601 [(53899, 215596, 1), (53899, 215596, 2)],
  Step.prime 215617,
  Step.gap 215624 215653 71881 215643 [(26953, 215624, 2), (26953, 215624, 5)],
  Step.prime 215653, Step.prime 215681, Step.prime 215693,
  Step.gap 215694 215723 107857 215714 [(71899, 215697, 1)],
  Step.prime 215723, Step.prime 215737, Step.prime 215753, Step.prime 215771,
  Step.prime 215797, Step.prime 215801, Step.prime 215827, Step.prime 215851,
  Step.prime 215863,
  Step.gap 215864 215893 107941 215882 [(71963, 215889, 1)],
  Step.prime 215893, Step.prime 215921, Step.prime 215939, Step.prime 215959,
  Step.prime 215983,
  Step.gap 215994 216023 107999 215998 [(71999, 215997, 1)],
  Step.prime 216023, Step.prime 216037, Step.prime 216061, Step.prime 216071,
  Step.prime 216091, Step.prime 216119, Step.prime 216133, Step.prime 216157,
  Step.prime 216179,
  Step.gap 216182 216211 54049 216196 [(43237, 216185, 1), (43237, 216185, 2), (43237, 216185, 3)],
  Step.prime 216211, Step.prime 216233, Step.prime 216259, Step.prime 216263,
  Step.prime 216289, Step.prime 216317, Step.prime 216329, Step.prime 216347,
  Step.prime 216373, Step.prime 216401, Step.prime 216421, Step.prime 216431,
  Step.prime 216451,
  Step.gap 216452 216481 108233 216466 [(43291, 216455, 2)],
  Step.prime 216481, Step.prime 216509, Step.prime 216523, Step.prime 216551,
  Step.prime 216577,
  Step.gap 216578 216607 108301 216602 [(43321, 216605, 2)],
  Step.prime 216607, Step.prime 216617, Step.prime 216641, Step.prime 216661,
  Step.prime 216679, Step.prime 216703
]
private lemma cert_chunk9 : checkChunk 215094 chunk9 216703 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 216731, Step.prime 216757, Step.prime 216781, Step.prime 216803,
  Step.prime 216829, Step.prime 216851, Step.prime 216877, Step.prime 216901,
  Step.prime 216919, Step.prime 216947, Step.prime 216973, Step.prime 217001,
  Step.prime 217027, Step.prime 217033, Step.prime 217057, Step.prime 217081,
  Step.gap 217082 217111 108553 217106 [(72367, 217101, 1)],
  Step.prime 217111, Step.prime 217121,
  Step.gap 217128 217157 108571 217142 [(72383, 217149, 1)],
  Step.prime 217157, Step.prime 217169,
  Step.gap 217170 217199 108587 217174 [(24133, 217197, 4)],
  Step.prime 217199, Step.prime 217223, Step.prime 217241, Step.prime 217253,
  Step.prime 217271,
  Step.gap 217278 217307 108649 217298 [(72431, 217293, 1)],
  Step.prime 217307, Step.prime 217333, Step.prime 217361, Step.prime 217387,
  Step.prime 217411, Step.prime 217439, Step.prime 217463, Step.prime 217489,
  Step.prime 217517, Step.prime 217519,
  Step.gap 217530 217559 108769 217538 [(19777, 217547, 5)],
  Step.prime 217559, Step.prime 217579,
  Step.gap 217590 217619 108803 217606 [(72533, 217599, 1)],
  Step.prime 217619, Step.prime 217643, Step.prime 217667, Step.prime 217691,
  Step.prime 217717, Step.prime 217739, Step.prime 217747, Step.prime 217771,
  Step.prime 217793,
  Step.gap 217794 217823 108907 217814 [(19801, 217811, 5)],
  Step.prime 217823, Step.prime 217849, Step.prime 217859,
  Step.gap 217872 217901 108943 217886 [(43577, 217885, 2)],
  Step.prime 217901, Step.prime 217909, Step.prime 217937,
  Step.gap 217940 217969 108971 217942 [(72649, 217947, 1)],
  Step.prime 217969, Step.prime 217981, Step.prime 218003, Step.prime 218021,
  Step.prime 218047, Step.prime 218069, Step.prime 218087, Step.prime 218111,
  Step.prime 218137, Step.prime 218149, Step.prime 218171, Step.prime 218191,
  Step.prime 218213, Step.prime 218233, Step.prime 218249,
  Step.gap 218250 218279 109139 218278 [(43651, 218255, 2)],
  Step.prime 218279, Step.prime 218287,
  Step.gap 218308 218357 54577 218308 [(6421, 218314, 8), (5077, 218311, 21), (6421, 218314, 25)],
  Step.gap 218328 218357 54583 218332 [(36389, 218334, 1), (11491, 218329, 9), (36389, 218334, 4)],
  Step.prime 218357
]
private lemma cert_chunk10 : checkChunk 216703 chunk10 218357 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 218381, Step.prime 218401, Step.prime 218423, Step.prime 218447,
  Step.prime 218461, Step.prime 218479,
  Step.gap 218480 218509 109253 218506 [(12853, 218501, 8)],
  Step.prime 218509, Step.prime 218531, Step.prime 218551, Step.prime 218579,
  Step.prime 218599, Step.prime 218627, Step.prime 218651, Step.prime 218677,
  Step.prime 218681,
  Step.gap 218682 218711 72901 218703 [(54673, 218692, 1), (54673, 218692, 2)],
  Step.prime 218711, Step.prime 218737, Step.prime 218761, Step.prime 218783,
  Step.prime 218809, Step.prime 218833, Step.prime 218857, Step.prime 218873,
  Step.prime 218887,
  Step.gap 218894 218923 109453 218906 [(43783, 218915, 2)],
  Step.prime 218923, Step.prime 218947, Step.prime 218971, Step.prime 218993,
  Step.prime 219019, Step.prime 219041, Step.prime 219059, Step.prime 219083,
  Step.prime 219103, Step.prime 219119, Step.prime 219143, Step.prime 219169,
  Step.prime 219187,
  Step.gap 219188 219217 109597 219194 [(73063, 219189, 1)],
  Step.prime 219217, Step.prime 219223, Step.prime 219251, Step.prime 219277,
  Step.prime 219301, Step.prime 219313,
  Step.gap 219324 219353 109663 219326 [(43867, 219335, 2)],
  Step.prime 219353, Step.prime 219377, Step.prime 219389, Step.prime 219409,
  Step.prime 219437, Step.prime 219463, Step.prime 219491, Step.prime 219517,
  Step.prime 219533, Step.prime 219547,
  Step.gap 219548 219577 73189 219567 [(43913, 219565, 1), (43913, 219565, 3)],
  Step.prime 219577, Step.prime 219599, Step.prime 219619, Step.prime 219647,
  Step.prime 219649, Step.prime 219677, Step.prime 219689, Step.prime 219707,
  Step.prime 219731, Step.prime 219757, Step.prime 219767, Step.prime 219787,
  Step.prime 219809, Step.prime 219829, Step.prime 219851, Step.prime 219871,
  Step.prime 219889, Step.prime 219917, Step.prime 219943, Step.prime 219971,
  Step.prime 219983, Step.prime 220009, Step.prime 220021,
  Step.gap 220028 220057 110023 220046 [(14669, 220035, 7)]
]
private lemma cert_chunk11 : checkChunk 218357 chunk11 220028 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 220057, Step.prime 220063,
  Step.gap 220089 220123 73363 220089 [(1733, 220091, 42), (1733, 220091, 84)],
  Step.gap 220094 220123 110059 220118 [(73369, 220107, 1)],
  Step.prime 220123, Step.prime 220151, Step.prime 220177, Step.prime 220189,
  Step.prime 220217, Step.prime 220243,
  Step.gap 220250 220279 110129 220258 [(73421, 220263, 1)],
  Step.prime 220279, Step.prime 220307, Step.prime 220333, Step.prime 220361,
  Step.prime 220373, Step.prime 220399, Step.prime 220421, Step.prime 220447,
  Step.prime 220471,
  Step.gap 220482 220511 36749 220494 [(24499, 220491, 1), (15749, 220486, 4), (24499, 220491, 4), (15749, 220486, 9), (24499, 220491, 7)],
  Step.prime 220511, Step.prime 220537, Step.prime 220559, Step.prime 220579,
  Step.prime 220589, Step.prime 220613,
  Step.gap 220634 220663 110321 220642 [(73547, 220641, 1)],
  Step.prime 220663, Step.prime 220687, Step.prime 220709, Step.prime 220721,
  Step.prime 220747, Step.prime 220771, Step.prime 220793, Step.prime 220811,
  Step.gap 220812 220841 110419 220838 [(73613, 220839, 1)],
  Step.prime 220841, Step.prime 220861, Step.prime 220889, Step.prime 220907,
  Step.prime 220933, Step.prime 220939,
  Step.gap 220944 220973 110479 220958 [(73651, 220953, 1)],
  Step.prime 220973,
  Step.gap 220992 221021 110501 221002 [(7129, 220999, 15)],
  Step.prime 221021, Step.prime 221047, Step.prime 221071, Step.prime 221093,
  Step.prime 221101,
  Step.gap 221127 221159 73709 221127 [(557, 221129, 132), (557, 221129, 264)],
  Step.gap 221130 221159 110573 221146 [(24571, 221139, 4)],
  Step.prime 221159, Step.prime 221173, Step.prime 221201, Step.prime 221227,
  Step.prime 221251, Step.prime 221261, Step.prime 221281, Step.prime 221303,
  Step.prime 221327,
  Step.gap 221355 221393 55339 221356 [(4919, 221355, 11), (4919, 221355, 22), (4919, 221355, 33)],
  Step.gap 221364 221393 55343 221372 [(44273, 221365, 1), (44273, 221365, 2), (44273, 221365, 3)],
  Step.prime 221393, Step.prime 221413,
  Step.gap 221418 221447 110711 221422 [(20129, 221419, 5)],
  Step.prime 221447, Step.prime 221471, Step.prime 221497, Step.prime 221509,
  Step.prime 221537, Step.prime 221549, Step.prime 221567, Step.prime 221587,
  Step.prime 221603, Step.prime 221623,
  Step.gap 221624 221653 110821 221642 [(73883, 221649, 1)],
  Step.prime 221653, Step.prime 221677,
  Step.gap 221678 221707 110849 221698 [(73897, 221691, 1)],
  Step.prime 221707
]
private lemma cert_chunk12 : checkChunk 220028 chunk12 221707 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 221729, Step.prime 221747, Step.prime 221773, Step.prime 221797,
  Step.prime 221813, Step.prime 221831, Step.prime 221849, Step.prime 221873,
  Step.prime 221891, Step.prime 221909,
  Step.gap 221912 221941 110969 221938 [(73973, 221919, 1)],
  Step.prime 221941, Step.prime 221957,
  Step.gap 221958 221987 110989 221978 [(8221, 221967, 13)],
  Step.prime 221987, Step.prime 222011, Step.prime 222029, Step.prime 222043,
  Step.prime 222067, Step.prime 222073,
  Step.gap 222078 222107 111049 222098 [(74027, 222081, 1)],
  Step.prime 222107, Step.prime 222127, Step.prime 222151, Step.prime 222163,
  Step.gap 222164 222193 111091 222182 [(31741, 222187, 3)],
  Step.prime 222193, Step.prime 222199,
  Step.gap 222218 222247 111109 222218 [(24691, 222219, 4)],
  Step.prime 222247, Step.prime 222269, Step.prime 222293, Step.prime 222317,
  Step.prime 222337, Step.prime 222361, Step.prime 222389, Step.prime 222403,
  Step.prime 222419, Step.prime 222437, Step.prime 222461,
  Step.gap 222464 222493 74161 222483 [(55621, 222484, 1), (55621, 222484, 2)],
  Step.prime 222493, Step.prime 222511, Step.prime 222533, Step.prime 222557,
  Step.gap 222558 222587 74189 222567 [(27823, 222584, 2), (27823, 222584, 5)],
  Step.prime 222587, Step.prime 222613, Step.prime 222619, Step.prime 222647,
  Step.prime 222659, Step.prime 222679, Step.prime 222707, Step.prime 222731,
  Step.gap 222744 222773 111373 222746 [(44549, 222745, 2)],
  Step.prime 222773, Step.prime 222799, Step.prime 222823, Step.prime 222841,
  Step.prime 222863, Step.prime 222883,
  Step.gap 222884 222913 111443 222886 [(74297, 222891, 1)],
  Step.prime 222913, Step.prime 222941, Step.prime 222967, Step.prime 222991,
  Step.prime 223019, Step.prime 223037, Step.prime 223063, Step.prime 223087,
  Step.prime 223103, Step.prime 223129, Step.prime 223151,
  Step.gap 223172 223207 55793 223172 [(6763, 223179, 8), (6763, 223179, 16), (6763, 223179, 24)],
  Step.gap 223178 223207 111599 223198 [(31883, 223181, 3)],
  Step.prime 223207, Step.prime 223229, Step.prime 223253, Step.prime 223277,
  Step.prime 223303, Step.prime 223331, Step.prime 223339, Step.prime 223367
]
private lemma cert_chunk13 : checkChunk 221707 chunk13 223367 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 223381, Step.prime 223403, Step.prime 223429, Step.prime 223441,
  Step.prime 223469, Step.prime 223493, Step.prime 223507, Step.prime 223529,
  Step.prime 223549, Step.prime 223577, Step.prime 223589,
  Step.gap 223592 223621 111799 223598 [(74531, 223593, 1)],
  Step.prime 223621, Step.prime 223637,
  Step.gap 223638 223667 111833 223666 [(74551, 223653, 1)],
  Step.prime 223667, Step.prime 223681, Step.prime 223697, Step.prime 223711,
  Step.gap 223718 223747 111869 223738 [(74573, 223719, 1)],
  Step.prime 223747, Step.prime 223759, Step.prime 223781,
  Step.gap 223794 223823 55949 223796 [(22381, 223810, 2), (11779, 223801, 9), (22381, 223810, 7)],
  Step.prime 223823, Step.prime 223849,
  Step.gap 223874 223903 37313 223878 [(15991, 223874, 2), (15991, 223874, 4), (11783, 223877, 9), (15991, 223874, 9), (15991, 223874, 11)],
  Step.prime 223903, Step.prime 223921, Step.prime 223939, Step.prime 223963,
  Step.prime 223969,
  Step.gap 223970 223999 111997 223994 [(44797, 223985, 2)],
  Step.prime 223999, Step.prime 224027, Step.prime 224047, Step.prime 224071,
  Step.gap 224072 224101 74699 224097 [(44819, 224095, 1), (44819, 224095, 3)],
  Step.prime 224101, Step.prime 224129, Step.prime 224153, Step.prime 224177,
  Step.prime 224201, Step.prime 224221, Step.prime 224239, Step.prime 224267,
  Step.prime 224291, Step.prime 224317, Step.prime 224327, Step.prime 224351,
  Step.prime 224363,
  Step.gap 224372 224401 74797 224391 [(56093, 224372, 1), (56093, 224372, 2)],
  Step.prime 224401, Step.prime 224429, Step.prime 224449, Step.prime 224473,
  Step.prime 224501, Step.prime 224527,
  Step.gap 224534 224563 44909 224545 [(37423, 224538, 1), (37423, 224538, 2), (37423, 224538, 3), (37423, 224538, 4)],
  Step.prime 224563, Step.prime 224591, Step.prime 224617, Step.prime 224633,
  Step.gap 224640 224669 112331 224662 [(74887, 224661, 1)],
  Step.prime 224669, Step.prime 224683, Step.prime 224711, Step.prime 224737,
  Step.prime 224759, Step.prime 224771, Step.prime 224797, Step.prime 224813,
  Step.prime 224831,
  Step.gap 224834 224863 112429 224858 [(44971, 224855, 2)],
  Step.prime 224863, Step.prime 224891, Step.prime 224911, Step.prime 224929,
  Step.prime 224951, Step.prime 224977, Step.prime 224993,
  Step.gap 224994 225023 112507 225014 [(32143, 225001, 3)],
  Step.prime 225023
]
private lemma cert_chunk14 : checkChunk 223367 chunk14 225000 = true := by
  decide +kernel

private theorem erdos_677_m_200000_to_224999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 200000 ≤ m) (hm_hi : m < 225000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 201599
  · exact checkChunk_sound chunk0 200000 201599 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 203293
    · exact checkChunk_sound chunk1 201599 203293 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 204973
      · exact checkChunk_sound chunk2 203293 204973 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 206564
        · exact checkChunk_sound chunk3 204973 206564 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 208291
          · exact checkChunk_sound chunk4 206564 208291 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 209987
            · exact checkChunk_sound chunk5 208291 209987 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 211619
              · exact checkChunk_sound chunk6 209987 211619 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 213361
                · exact checkChunk_sound chunk7 211619 213361 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 215094
                  · exact checkChunk_sound chunk8 213361 215094 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 216703
                    · exact checkChunk_sound chunk9 215094 216703 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 218357
                      · exact checkChunk_sound chunk10 216703 218357 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 220028
                        · exact checkChunk_sound chunk11 218357 220028 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 221707
                          · exact checkChunk_sound chunk12 220028 221707 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 223367
                            · exact checkChunk_sound chunk13 221707 223367 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 223367 225000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_200000_to_224999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
