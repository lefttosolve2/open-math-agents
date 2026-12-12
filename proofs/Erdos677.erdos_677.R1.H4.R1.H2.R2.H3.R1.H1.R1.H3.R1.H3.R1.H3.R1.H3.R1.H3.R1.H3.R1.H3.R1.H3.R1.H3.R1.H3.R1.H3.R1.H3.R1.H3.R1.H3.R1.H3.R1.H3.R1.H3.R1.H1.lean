import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`.
Covers `m in [850000, 875000)` for all `29 <= k` using a 1253-step
prime-ladder and multi-witness gap certificate (1068 prime steps, 185 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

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
  else noDivFrom n 3 470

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 876000) (h : isPrimeFast n = true) :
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
        have hbound : n < (3 + 2 * 470) * (3 + 2 * 470) := by omega
        have hnodiv := noDivFrom_sound n 470 3 h (by omega) hbound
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
    decide (p2 < 876000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 876000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 876000) &&
    isPrimeFast pNext &&
    decide (p1 < 876000) && isPrimeFast p1 &&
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
  Step.prime 850027, Step.prime 850049, Step.prime 850063, Step.prime 850081,
  Step.prime 850093, Step.prime 850121, Step.prime 850147,
  Step.gap 850148 850177 425083 850166 [(121453, 850171, 3)],
  Step.prime 850177, Step.prime 850189, Step.prime 850211, Step.prime 850229,
  Step.prime 850253, Step.prime 850273, Step.prime 850301, Step.prime 850303,
  Step.prime 850331, Step.prime 850351, Step.prime 850373, Step.prime 850397,
  Step.prime 850417, Step.prime 850439, Step.prime 850457, Step.prime 850481,
  Step.gap 850500 850529 425251 850502 [(283501, 850503, 1)],
  Step.prime 850529, Step.prime 850537,
  Step.gap 850538 850567 425281 850562 [(283519, 850557, 1)],
  Step.prime 850567, Step.prime 850571,
  Step.gap 850584 850613 425297 850594 [(17359, 850591, 24)],
  Step.prime 850613, Step.prime 850637,
  Step.gap 850644 850673 425333 850666 [(283553, 850659, 1)],
  Step.prime 850673, Step.prime 850691, Step.prime 850711, Step.prime 850727,
  Step.prime 850753, Step.prime 850781, Step.prime 850807, Step.prime 850823,
  Step.prime 850849, Step.prime 850853, Step.prime 850879, Step.prime 850897,
  Step.gap 850904 850933 283639 850917 [(121559, 850913, 2), (121559, 850913, 4)],
  Step.prime 850933, Step.prime 850951, Step.prime 850979,
  Step.gap 850980 851009 425501 851002 [(283669, 851007, 1)],
  Step.prime 851009, Step.prime 851033, Step.prime 851057,
  Step.gap 851058 851087 425533 851066 [(283687, 851061, 1)],
  Step.prime 851087, Step.prime 851113, Step.prime 851131, Step.prime 851159,
  Step.prime 851177, Step.prime 851203, Step.prime 851231, Step.prime 851251,
  Step.prime 851273, Step.prime 851297, Step.prime 851321, Step.prime 851327,
  Step.prime 851351, Step.prime 851363, Step.prime 851387, Step.prime 851413,
  Step.prime 851423, Step.prime 851449, Step.prime 851471, Step.prime 851491,
  Step.prime 851519, Step.prime 851537, Step.prime 851549, Step.prime 851573,
  Step.prime 851597, Step.prime 851623, Step.prime 851647, Step.prime 851671,
  Step.prime 851689
]

private lemma cert_chunk0 : checkChunk 850000 chunk0 851689 = true := by
  decide +kernel
private def chunk1 : List Step := [
  Step.gap 851694 851723 425857 851714 [(170341, 851705, 2)],
  Step.prime 851723, Step.prime 851749, Step.prime 851761,
  Step.gap 851768 851797 70981 851772 [(65521, 851773, 1), (65521, 851773, 2), (65521, 851773, 3), (65521, 851773, 4), (65521, 851773, 5), (65521, 851773, 6), (65521, 851773, 7), (65521, 851773, 8), (65521, 851773, 9), (65521, 851773, 10), (65521, 851773, 11)],
  Step.prime 851797, Step.prime 851821, Step.prime 851843, Step.prime 851863,
  Step.prime 851891, Step.prime 851899,
  Step.gap 851924 851953 212981 851924 [(6983, 851926, 30), (967, 851927, 440), (6983, 851926, 91)],
  Step.prime 851953, Step.prime 851971,
  Step.gap 851982 852011 212999 851996 [(85199, 851990, 2), (23027, 851999, 18), (85199, 851990, 7)],
  Step.prime 852011, Step.prime 852037,
  Step.gap 852050 852079 170413 852065 [(65543, 852059, 2), (65543, 852059, 5), (65543, 852059, 7), (65543, 852059, 10)],
  Step.prime 852079, Step.prime 852101, Step.prime 852121, Step.prime 852149,
  Step.prime 852167, Step.prime 852191, Step.prime 852211, Step.prime 852239,
  Step.prime 852263, Step.prime 852289, Step.prime 852301, Step.prime 852323,
  Step.prime 852347, Step.prime 852367, Step.prime 852391, Step.prime 852409,
  Step.prime 852437, Step.prime 852463,
  Step.gap 852485 852521 170497 852485 [(14449, 852491, 11), (14449, 852491, 23), (14449, 852491, 35), (14449, 852491, 47)],
  Step.gap 852492 852521 426253 852506 [(121787, 852509, 3)],
  Step.prime 852521,
  Step.gap 852528 852557 213133 852532 [(170509, 852545, 1), (170509, 852545, 2), (170509, 852545, 3)],
  Step.prime 852557, Step.prime 852583, Step.prime 852589, Step.prime 852617,
  Step.prime 852641, Step.prime 852661, Step.prime 852689,
  Step.gap 852711 852749 284237 852711 [(15227, 852712, 18), (15227, 852712, 37)],
  Step.gap 852720 852749 284243 852729 [(213181, 852724, 1), (213181, 852724, 2)],
  Step.prime 852749, Step.prime 852769, Step.prime 852793, Step.prime 852809,
  Step.prime 852833, Step.prime 852857, Step.prime 852881, Step.prime 852893,
  Step.prime 852913, Step.prime 852937, Step.prime 852959,
  Step.gap 852960 852989 426487 852974 [(121853, 852971, 3)],
  Step.prime 852989, Step.prime 853007, Step.prime 853033, Step.prime 853057,
  Step.prime 853079, Step.prime 853103, Step.prime 853123, Step.prime 853133,
  Step.prime 853159, Step.prime 853187, Step.prime 853211, Step.prime 853217,
  Step.prime 853241,
  Step.gap 853254 853283 426631 853262 [(284423, 853269, 1)],
  Step.prime 853283, Step.prime 853291, Step.prime 853319, Step.prime 853339,
  Step.prime 853357,
  Step.gap 853358 853387 426691 853382 [(121909, 853363, 3)],
  Step.prime 853387, Step.prime 853403, Step.prime 853429
]

private lemma cert_chunk1 : checkChunk 851689 chunk1 853429 = true := by
  decide +kernel
private def chunk2 : List Step := [
  Step.prime 853439,
  Step.gap 853448 853477 426731 853462 [(284489, 853467, 1)],
  Step.prime 853477, Step.prime 853493,
  Step.gap 853500 853529 426761 853522 [(284507, 853521, 1)],
  Step.prime 853529, Step.prime 853547, Step.prime 853571, Step.prime 853597,
  Step.gap 853608 853637 284539 853617 [(106703, 853624, 2), (106703, 853624, 5)],
  Step.prime 853637, Step.prime 853663, Step.prime 853687, Step.prime 853703,
  Step.prime 853717, Step.prime 853739, Step.prime 853763,
  Step.gap 853764 853793 426893 853786 [(284593, 853779, 1)],
  Step.prime 853793, Step.prime 853819, Step.prime 853843,
  Step.gap 853844 853873 426931 853862 [(284623, 853869, 1)],
  Step.prime 853873, Step.prime 853901, Step.prime 853913, Step.prime 853933,
  Step.prime 853949, Step.prime 853969, Step.prime 853981, Step.prime 853999,
  Step.prime 854017, Step.prime 854041, Step.prime 854053,
  Step.gap 854054 854083 427039 854078 [(284689, 854067, 1)],
  Step.prime 854083, Step.prime 854111, Step.prime 854129, Step.prime 854149,
  Step.prime 854171,
  Step.gap 854184 854213 284731 854193 [(170837, 854185, 1), (170837, 854185, 3)],
  Step.prime 854213,
  Step.gap 854228 854257 427117 854234 [(284747, 854241, 1)],
  Step.prime 854257, Step.prime 854263,
  Step.gap 854270 854299 284759 854277 [(170857, 854285, 1), (170857, 854285, 3)],
  Step.prime 854299, Step.prime 854327, Step.prime 854353, Step.prime 854363,
  Step.prime 854387, Step.prime 854407, Step.prime 854431, Step.prime 854459,
  Step.prime 854479,
  Step.gap 854498 854527 427249 854498 [(284833, 854499, 1)],
  Step.prime 854527, Step.prime 854533,
  Step.gap 854540 854569 427279 854558 [(94951, 854559, 4)],
  Step.prime 854569, Step.prime 854593, Step.prime 854621, Step.prime 854647,
  Step.gap 854654 854683 427333 854666 [(37159, 854657, 11)],
  Step.prime 854683,
  Step.gap 854684 854713 427351 854702 [(284899, 854697, 1)],
  Step.prime 854713, Step.prime 854729, Step.prime 854747, Step.prime 854771,
  Step.gap 854772 854801 284927 854781 [(170957, 854785, 1), (170957, 854785, 3)],
  Step.prime 854801, Step.prime 854807,
  Step.gap 854820 854849 427417 854834 [(77711, 854821, 5)],
  Step.prime 854849, Step.prime 854869, Step.prime 854897, Step.prime 854923,
  Step.prime 854951, Step.prime 854963,
  Step.gap 854964 854993 284989 854967 [(106871, 854968, 2), (106871, 854968, 5)],
  Step.prime 854993, Step.prime 854999,
  Step.gap 855002 855031 427513 855026 [(285007, 855021, 1)],
  Step.prime 855031
]

private lemma cert_chunk2 : checkChunk 853429 chunk2 855031 = true := by
  decide +kernel
private def chunk3 : List Step := [
  Step.prime 855059, Step.prime 855079, Step.prime 855089,
  Step.gap 855090 855119 285031 855093 [(171023, 855115, 1), (171023, 855115, 3)],
  Step.prime 855119, Step.prime 855143,
  Step.gap 855158 855187 427579 855158 [(122167, 855169, 3)],
  Step.prime 855187, Step.prime 855203, Step.prime 855229, Step.prime 855241,
  Step.prime 855269, Step.prime 855293, Step.prime 855317, Step.prime 855331,
  Step.prime 855359, Step.prime 855377, Step.prime 855401, Step.prime 855427,
  Step.prime 855431,
  Step.gap 855432 855461 427727 855454 [(285151, 855453, 1)],
  Step.prime 855461, Step.prime 855467,
  Step.gap 855470 855499 285161 855483 [(106937, 855496, 2), (106937, 855496, 5)],
  Step.prime 855499, Step.prime 855527,
  Step.gap 855552 855581 57037 855555 [(16453, 855556, 3), (16453, 855556, 6), (16453, 855556, 10), (16453, 855556, 13), (16453, 855556, 17), (16453, 855556, 20), (16453, 855556, 24), (16453, 855556, 27), (16453, 855556, 31), (16453, 855556, 34), (16453, 855556, 38), (16453, 855556, 41), (16453, 855556, 45), (16453, 855556, 48)],
  Step.prime 855581, Step.prime 855607, Step.prime 855619, Step.prime 855641,
  Step.prime 855667, Step.prime 855683, Step.prime 855709, Step.prime 855737,
  Step.prime 855739,
  Step.gap 855752 855781 427883 855766 [(285251, 855753, 1)],
  Step.prime 855781, Step.prime 855787,
  Step.gap 855792 855821 213953 855812 [(171163, 855815, 1), (171163, 855815, 2), (171163, 855815, 3)],
  Step.prime 855821,
  Step.gap 855822 855851 427919 855838 [(285283, 855849, 1)],
  Step.prime 855851, Step.prime 855863, Step.prime 855889, Step.prime 855901,
  Step.prime 855923, Step.prime 855947,
  Step.gap 855954 855983 213989 855956 [(95107, 855963, 2), (95107, 855963, 4), (95107, 855963, 6)],
  Step.prime 855983, Step.prime 855997, Step.prime 856021, Step.prime 856043,
  Step.prime 856061, Step.prime 856081, Step.prime 856099, Step.prime 856117,
  Step.prime 856139, Step.prime 856153, Step.prime 856181, Step.prime 856187,
  Step.prime 856213, Step.prime 856241, Step.prime 856249, Step.prime 856277,
  Step.prime 856301, Step.prime 856309, Step.prime 856333, Step.prime 856351,
  Step.prime 856369, Step.prime 856393, Step.prime 856421, Step.prime 856441,
  Step.prime 856469, Step.prime 856487, Step.prime 856507, Step.prime 856529,
  Step.prime 856553, Step.prime 856571,
  Step.gap 856598 856627 428299 856598 [(285533, 856599, 1)],
  Step.prime 856627, Step.prime 856649,
  Step.gap 856664 856693 428339 856678 [(285559, 856677, 1)],
  Step.prime 856693
]

private lemma cert_chunk3 : checkChunk 855031 chunk3 856693 = true := by
  decide +kernel
private def chunk4 : List Step := [
  Step.prime 856721, Step.prime 856733, Step.prime 856759, Step.prime 856787,
  Step.prime 856813, Step.prime 856841, Step.prime 856853,
  Step.gap 856868 856897 214219 856876 [(32957, 856882, 6), (7583, 856879, 56), (32957, 856882, 19)],
  Step.prime 856897, Step.prime 856909, Step.prime 856927, Step.prime 856949,
  Step.prime 856969, Step.prime 856993, Step.prime 857011, Step.prime 857039,
  Step.prime 857053, Step.prime 857081, Step.prime 857107,
  Step.gap 857108 857137 428567 857134 [(285709, 857127, 1)],
  Step.prime 857137, Step.prime 857161, Step.prime 857167,
  Step.gap 857172 857201 285731 857193 [(214297, 857188, 1), (214297, 857188, 2)],
  Step.prime 857201, Step.prime 857221, Step.prime 857249, Step.prime 857273,
  Step.prime 857287, Step.prime 857309, Step.prime 857333, Step.prime 857357,
  Step.prime 857369,
  Step.gap 857378 857407 428693 857386 [(10853, 857387, 39)],
  Step.prime 857407, Step.prime 857431, Step.prime 857459, Step.prime 857471,
  Step.gap 857484 857513 214373 857492 [(50441, 857497, 4), (50441, 857497, 8), (50441, 857497, 12)],
  Step.prime 857513, Step.prime 857539, Step.prime 857567, Step.prime 857581,
  Step.gap 857600 857629 428801 857602 [(45137, 857603, 9)],
  Step.prime 857629, Step.prime 857653, Step.prime 857671, Step.prime 857687,
  Step.prime 857713, Step.prime 857741, Step.prime 857749,
  Step.gap 857777 857809 142963 857778 [(1747, 857777, 81), (1747, 857777, 163), (1747, 857777, 245), (1747, 857777, 327), (1747, 857777, 409)],
  Step.gap 857780 857809 428899 857798 [(171559, 857795, 2)],
  Step.prime 857809, Step.prime 857827, Step.prime 857851, Step.prime 857873,
  Step.prime 857897, Step.prime 857903, Step.prime 857929, Step.prime 857957,
  Step.prime 857981, Step.prime 858001, Step.prime 858029, Step.prime 858043,
  Step.gap 858044 858073 286019 858057 [(214517, 858068, 1), (214517, 858068, 2)],
  Step.prime 858073, Step.prime 858101, Step.prime 858127, Step.prime 858149,
  Step.prime 858167,
  Step.gap 858188 858217 286063 858189 [(122599, 858193, 2), (122599, 858193, 4)],
  Step.prime 858217, Step.prime 858241, Step.prime 858269, Step.prime 858293,
  Step.prime 858317,
  Step.gap 858344 858373 57223 858345 [(5647, 858344, 10), (5647, 858344, 20), (5647, 858344, 30), (5647, 858344, 40), (5647, 858344, 50), (5647, 858344, 60), (5647, 858344, 70), (5647, 858344, 81), (5647, 858344, 91), (5647, 858344, 101), (5647, 858344, 111), (5647, 858344, 121), (5647, 858344, 131), (5647, 858344, 141)],
  Step.prime 858373, Step.prime 858397,
  Step.gap 858398 858427 429211 858422 [(45179, 858401, 9)],
  Step.prime 858427, Step.prime 858433, Step.prime 858457
]

private lemma cert_chunk4 : checkChunk 856693 chunk4 858457 = true := by
  decide +kernel
private def chunk5 : List Step := [
  Step.prime 858479, Step.prime 858503, Step.prime 858527,
  Step.gap 858534 858563 429277 858554 [(171707, 858535, 2)],
  Step.prime 858563, Step.prime 858589,
  Step.gap 858594 858623 286199 858597 [(214651, 858604, 1), (214651, 858604, 2)],
  Step.prime 858623, Step.prime 858631,
  Step.gap 858644 858673 429329 858658 [(78059, 858649, 5)],
  Step.prime 858673, Step.prime 858701, Step.prime 858713,
  Step.gap 858720 858749 429367 858734 [(286243, 858729, 1)],
  Step.prime 858749, Step.prime 858769, Step.prime 858787,
  Step.gap 858788 858817 429397 858794 [(171763, 858815, 2)],
  Step.prime 858817, Step.prime 858841, Step.prime 858859, Step.prime 858883,
  Step.prime 858911, Step.prime 858931, Step.prime 858953, Step.prime 858961,
  Step.prime 858989, Step.prime 859003, Step.prime 859031, Step.prime 859057,
  Step.prime 859081, Step.prime 859109, Step.prime 859121,
  Step.gap 859149 859181 95461 859149 [(17183, 859150, 5), (17183, 859150, 11), (17183, 859150, 16), (17183, 859150, 22), (17183, 859150, 27), (17183, 859150, 33), (17183, 859150, 38), (17183, 859150, 44)],
  Step.gap 859152 859181 429589 859178 [(66089, 859157, 6)],
  Step.prime 859181, Step.prime 859189, Step.prime 859213, Step.prime 859223,
  Step.prime 859249, Step.prime 859277, Step.prime 859297, Step.prime 859321,
  Step.gap 859332 859361 429673 859346 [(171869, 859345, 2)],
  Step.prime 859361, Step.prime 859381, Step.prime 859393,
  Step.gap 859394 859423 429701 859402 [(286469, 859407, 1)],
  Step.prime 859423, Step.prime 859447, Step.prime 859459, Step.prime 859477,
  Step.prime 859493, Step.prime 859513,
  Step.gap 859524 859553 286513 859539 [(214883, 859532, 1), (214883, 859532, 2)],
  Step.prime 859553, Step.prime 859577, Step.prime 859603, Step.prime 859619,
  Step.prime 859633, Step.prime 859657, Step.prime 859681, Step.prime 859709,
  Step.gap 859722 859751 171947 859735 [(143287, 859722, 1), (143287, 859722, 2), (143287, 859722, 3), (143287, 859722, 4)],
  Step.prime 859751,
  Step.gap 859754 859783 429889 859778 [(286591, 859773, 1)],
  Step.prime 859783, Step.prime 859801, Step.prime 859823, Step.prime 859849,
  Step.prime 859861,
  Step.gap 859862 859891 429943 859886 [(122839, 859873, 3)],
  Step.prime 859891, Step.prime 859919, Step.prime 859939,
  Step.gap 859944 859973 429973 859946 [(286651, 859953, 1)],
  Step.prime 859973, Step.prime 859987, Step.prime 860011, Step.prime 860029,
  Step.prime 860051, Step.prime 860077, Step.prime 860089, Step.prime 860117
]

private lemma cert_chunk5 : checkChunk 858457 chunk5 860117 = true := by
  decide +kernel
private def chunk6 : List Step := [
  Step.prime 860143,
  Step.gap 860170 860239 86017 860170 [(1667, 860172, 51), (1667, 860172, 103), (1667, 860172, 154), (1667, 860172, 206), (521, 860171, 825), (1667, 860172, 309), (1667, 860172, 361), (1667, 860172, 412), (1667, 860172, 464)],
  Step.gap 860198 860239 286733 860199 [(14831, 860198, 19), (14831, 860198, 38)],
  Step.gap 860209 860239 122887 860209 [(29663, 860227, 4), (29663, 860227, 8), (29663, 860227, 12), (29663, 860227, 16), (29663, 860227, 20), (29663, 860227, 24)],
  Step.gap 860210 860239 122891 860237 [(95581, 860229, 1), (95581, 860229, 2), (95581, 860229, 3), (95581, 860229, 5), (95581, 860229, 6), (95581, 860229, 7)],
  Step.prime 860239, Step.prime 860267, Step.prime 860291, Step.prime 860317,
  Step.prime 860341, Step.prime 860369, Step.prime 860393, Step.prime 860417,
  Step.prime 860441,
  Step.gap 860450 860479 172093 860465 [(29671, 860459, 5), (29671, 860459, 11), (29671, 860459, 17), (29671, 860459, 23)],
  Step.prime 860479, Step.prime 860507, Step.prime 860533, Step.prime 860543,
  Step.prime 860569, Step.prime 860593, Step.prime 860609, Step.prime 860623,
  Step.prime 860647, Step.prime 860663, Step.prime 860689, Step.prime 860701,
  Step.gap 860718 860747 37423 860729 [(34429, 860725, 1), (34429, 860725, 2), (34429, 860725, 3), (34429, 860725, 4), (34429, 860725, 5), (34429, 860725, 6), (34429, 860725, 7), (34429, 860725, 8), (34429, 860725, 9), (34429, 860725, 10), (34429, 860725, 11), (34429, 860725, 13), (34429, 860725, 14), (34429, 860725, 15), (34429, 860725, 16), (34429, 860725, 17), (34429, 860725, 18), (34429, 860725, 19), (34429, 860725, 20), (34429, 860725, 21), (34429, 860725, 22), (34429, 860725, 23)],
  Step.prime 860747, Step.prime 860759, Step.prime 860779, Step.prime 860791,
  Step.prime 860819, Step.prime 860843, Step.prime 860861, Step.prime 860887,
  Step.prime 860911, Step.prime 860939, Step.prime 860957, Step.prime 860971,
  Step.gap 860972 861001 430499 860998 [(286999, 860997, 1)],
  Step.prime 861001, Step.prime 861019, Step.prime 861043, Step.prime 861059,
  Step.prime 861083, Step.prime 861109, Step.prime 861131, Step.prime 861139,
  Step.prime 861167, Step.prime 861191, Step.prime 861199, Step.prime 861221,
  Step.prime 861239,
  Step.gap 861264 861293 215317 861268 [(61519, 861266, 3), (26099, 861267, 16), (61519, 861266, 10)],
  Step.prime 861293, Step.prime 861317,
  Step.gap 861318 861347 430663 861326 [(287107, 861321, 1)],
  Step.prime 861347, Step.prime 861361,
  Step.gap 861362 861391 430691 861382 [(95707, 861363, 4)],
  Step.prime 861391,
  Step.gap 861404 861433 430709 861418 [(287137, 861411, 1)],
  Step.prime 861433, Step.prime 861439,
  Step.gap 861462 861491 71789 861468 [(18329, 861463, 3), (18329, 861463, 7), (18329, 861463, 11), (18329, 861463, 15), (18329, 861463, 19), (18329, 861463, 23), (18329, 861463, 27), (18329, 861463, 31), (18329, 861463, 35), (18329, 861463, 39), (18329, 861463, 43)],
  Step.prime 861491, Step.prime 861499,
  Step.gap 861512 861541 287173 861519 [(215381, 861524, 1), (215381, 861524, 2)],
  Step.prime 861541, Step.prime 861563, Step.prime 861589, Step.prime 861617,
  Step.gap 861618 861647 430823 861646 [(123091, 861637, 3)],
  Step.prime 861647, Step.prime 861659,
  Step.gap 861662 861691 430841 861682 [(26111, 861663, 16)],
  Step.prime 861691, Step.prime 861719, Step.prime 861743, Step.prime 861761,
  Step.gap 861768 861797 430891 861782 [(287257, 861771, 1)],
  Step.prime 861797, Step.prime 861823
]

private lemma cert_chunk6 : checkChunk 860117 chunk6 861823 = true := by
  decide +kernel
private def chunk7 : List Step := [
  Step.prime 861829, Step.prime 861857, Step.prime 861881, Step.prime 861907,
  Step.prime 861929, Step.prime 861947,
  Step.gap 861948 861977 430987 861974 [(287321, 861963, 1)],
  Step.prime 861977, Step.prime 861997, Step.prime 862013, Step.prime 862033,
  Step.prime 862061, Step.prime 862067,
  Step.gap 862068 862097 431047 862094 [(41051, 862071, 10)],
  Step.prime 862097, Step.prime 862123, Step.prime 862139, Step.prime 862159,
  Step.prime 862187, Step.prime 862207, Step.prime 862231, Step.prime 862259,
  Step.prime 862283, Step.prime 862307, Step.prime 862331, Step.prime 862343,
  Step.prime 862369, Step.prime 862397, Step.prime 862423, Step.prime 862447,
  Step.prime 862471, Step.prime 862493, Step.prime 862501,
  Step.gap 862512 862541 431257 862514 [(123217, 862519, 3)],
  Step.prime 862541, Step.prime 862567, Step.prime 862583, Step.prime 862607,
  Step.prime 862633, Step.prime 862651, Step.prime 862669,
  Step.gap 862674 862703 431339 862678 [(78427, 862697, 5)],
  Step.prime 862703, Step.prime 862727, Step.prime 862739,
  Step.gap 862740 862769 431381 862762 [(172553, 862765, 2)],
  Step.prime 862769, Step.prime 862789, Step.prime 862811, Step.prime 862819,
  Step.gap 862832 862861 431423 862846 [(287611, 862833, 1)],
  Step.prime 862861, Step.prime 862879, Step.prime 862907, Step.prime 862921,
  Step.prime 862943, Step.prime 862957, Step.prime 862973, Step.prime 862997,
  Step.prime 863017,
  Step.gap 863018 863047 431521 863042 [(287681, 863043, 1)],
  Step.prime 863047,
  Step.gap 863052 863081 431533 863066 [(287689, 863067, 1)],
  Step.prime 863081, Step.prime 863087,
  Step.gap 863090 863119 287701 863103 [(172619, 863095, 1), (172619, 863095, 3)],
  Step.prime 863119, Step.prime 863143, Step.prime 863153, Step.prime 863179,
  Step.prime 863197,
  Step.gap 863202 863231 431611 863222 [(172643, 863215, 2)],
  Step.prime 863231, Step.prime 863251, Step.prime 863279, Step.prime 863299,
  Step.prime 863323,
  Step.gap 863334 863363 431671 863342 [(287783, 863349, 1)],
  Step.prime 863363, Step.prime 863377, Step.prime 863393,
  Step.gap 863419 863479 61673 863422 [(21059, 863419, 2), (21059, 863419, 5), (21059, 863419, 8), (21059, 863419, 11), (21059, 863419, 14), (21059, 863419, 17), (21059, 863419, 20), (21059, 863419, 23), (21059, 863419, 26), (21059, 863419, 29), (21059, 863419, 32), (21059, 863419, 35), (21059, 863419, 38)],
  Step.gap 863447 863479 35977 863448 [(3907, 863447, 9), (3907, 863447, 18), (3907, 863447, 27), (3907, 863447, 36), (3907, 863447, 46), (3907, 863447, 55), (3907, 863447, 64), (3907, 863447, 73), (3907, 863447, 82), (3907, 863447, 92), (3907, 863447, 101), (3907, 863447, 110), (3907, 863447, 119), (3907, 863447, 128), (3907, 863447, 138), (3907, 863447, 147), (3907, 863447, 156), (3907, 863447, 165), (3907, 863447, 174), (3907, 863447, 184), (3907, 863447, 193), (3907, 863447, 202), (3907, 863447, 211)],
  Step.gap 863450 863479 431731 863462 [(287821, 863463, 1)]
]

private lemma cert_chunk7 : checkChunk 861823 chunk7 863450 = true := by
  decide +kernel
private def chunk8 : List Step := [
  Step.prime 863479, Step.prime 863497, Step.prime 863521, Step.prime 863539,
  Step.prime 863561,
  Step.gap 863564 863593 287863 863589 [(215893, 863572, 1), (215893, 863572, 2)],
  Step.prime 863593, Step.prime 863609, Step.prime 863633, Step.prime 863641,
  Step.gap 863642 863671 431833 863666 [(287887, 863661, 1)],
  Step.prime 863671, Step.prime 863693, Step.prime 863711, Step.prime 863729,
  Step.prime 863749, Step.prime 863771, Step.prime 863783, Step.prime 863803,
  Step.gap 863804 863833 431911 863822 [(287939, 863817, 1)],
  Step.prime 863833, Step.prime 863851, Step.prime 863879, Step.prime 863899,
  Step.prime 863921,
  Step.gap 863930 863959 287977 863931 [(215983, 863932, 1), (215983, 863932, 2)],
  Step.prime 863959, Step.prime 863983, Step.prime 864011, Step.prime 864037,
  Step.prime 864053, Step.prime 864079, Step.prime 864107, Step.prime 864131,
  Step.prime 864151, Step.prime 864169, Step.prime 864191, Step.prime 864211,
  Step.prime 864223, Step.prime 864251, Step.prime 864277, Step.prime 864301,
  Step.prime 864323, Step.prime 864341, Step.prime 864361, Step.prime 864379,
  Step.prime 864407, Step.prime 864427, Step.prime 864449,
  Step.gap 864462 864491 216119 864476 [(96053, 864477, 2), (96053, 864477, 4), (96053, 864477, 6)],
  Step.prime 864491, Step.prime 864511, Step.prime 864533, Step.prime 864551,
  Step.gap 864552 864581 432287 864574 [(288191, 864573, 1)],
  Step.prime 864581, Step.prime 864587, Step.prime 864613, Step.prime 864641,
  Step.gap 864644 864673 432323 864646 [(172933, 864665, 2)],
  Step.prime 864673, Step.prime 864691, Step.prime 864707, Step.prime 864733,
  Step.prime 864757, Step.prime 864781, Step.prime 864803, Step.prime 864817,
  Step.gap 864845 864883 172969 864845 [(2089, 864846, 82), (2089, 864846, 165), (2089, 864846, 248), (2089, 864846, 331)],
  Step.gap 864854 864883 432437 864874 [(172973, 864865, 2)],
  Step.prime 864883, Step.prime 864911, Step.prime 864917,
  Step.gap 864918 864947 288313 864939 [(216233, 864932, 1), (216233, 864932, 2)],
  Step.prime 864947, Step.prime 864967, Step.prime 864989, Step.prime 865003,
  Step.gap 865014 865043 432511 865022 [(20117, 865031, 21)],
  Step.prime 865043, Step.prime 865069, Step.prime 865091, Step.prime 865103,
  Step.prime 865121
]

private lemma cert_chunk8 : checkChunk 863450 chunk8 865121 = true := by
  decide +kernel
private def chunk9 : List Step := [
  Step.gap 865124 865153 432569 865138 [(288383, 865149, 1)],
  Step.prime 865153, Step.prime 865177, Step.prime 865201, Step.prime 865217,
  Step.prime 865231, Step.prime 865259, Step.prime 865261,
  Step.gap 865272 865301 432637 865274 [(288427, 865281, 1)],
  Step.prime 865301, Step.prime 865327, Step.prime 865349, Step.prime 865363,
  Step.prime 865379,
  Step.gap 865380 865409 288467 865401 [(216347, 865388, 1), (216347, 865388, 2)],
  Step.prime 865409,
  Step.gap 865428 865457 173087 865435 [(108179, 865432, 1), (108179, 865432, 3), (108179, 865432, 4), (108179, 865432, 6)],
  Step.prime 865457, Step.prime 865483, Step.prime 865511, Step.prime 865537,
  Step.gap 865548 865577 432781 865562 [(37633, 865559, 11)],
  Step.prime 865577, Step.prime 865597, Step.prime 865619, Step.prime 865643,
  Step.prime 865661, Step.prime 865687,
  Step.gap 865688 865717 432857 865714 [(288571, 865713, 1)],
  Step.prime 865717, Step.prime 865741, Step.prime 865769, Step.prime 865783,
  Step.prime 865807, Step.prime 865829, Step.prime 865847, Step.prime 865871,
  Step.prime 865889,
  Step.gap 865904 865933 432959 865918 [(173183, 865915, 2)],
  Step.prime 865933, Step.prime 865957, Step.prime 865979, Step.prime 866003,
  Step.prime 866029, Step.prime 866057, Step.prime 866083, Step.prime 866101,
  Step.prime 866123,
  Step.gap 866132 866161 433073 866146 [(29867, 866143, 14)],
  Step.prime 866161, Step.prime 866183, Step.prime 866197, Step.prime 866221,
  Step.prime 866231,
  Step.gap 866250 866279 288751 866253 [(43313, 866260, 6), (43313, 866260, 13)],
  Step.prime 866279, Step.prime 866293, Step.prime 866311, Step.prime 866329,
  Step.prime 866353,
  Step.gap 866360 866389 433187 866374 [(173273, 866365, 2)],
  Step.prime 866389, Step.prime 866417, Step.prime 866443, Step.prime 866471,
  Step.prime 866477,
  Step.gap 866484 866513 433253 866506 [(288833, 866499, 1)],
  Step.prime 866513, Step.prime 866519,
  Step.gap 866544 866573 173309 866545 [(9419, 866548, 18), (9419, 866548, 36), (9419, 866548, 55), (9419, 866548, 73)],
  Step.prime 866573, Step.prime 866581,
  Step.gap 866594 866623 216649 866596 [(96289, 866601, 2), (96289, 866601, 4), (96289, 866601, 6)],
  Step.prime 866623, Step.prime 866641, Step.prime 866653,
  Step.gap 866654 866683 433337 866674 [(78787, 866657, 5)],
  Step.prime 866683, Step.prime 866707, Step.prime 866717, Step.prime 866743,
  Step.prime 866759, Step.prime 866783,
  Step.gap 866790 866819 433399 866798 [(288931, 866793, 1)]
]

private lemma cert_chunk9 : checkChunk 865121 chunk9 866790 = true := by
  decide +kernel
private def chunk10 : List Step := [
  Step.prime 866819, Step.prime 866843, Step.prime 866869,
  Step.gap 866880 866909 144481 866886 [(86689, 866890, 1), (86689, 866890, 3), (57793, 866895, 7), (86689, 866890, 6), (86689, 866890, 8)],
  Step.prime 866909, Step.prime 866933, Step.prime 866953, Step.prime 866969,
  Step.gap 866972 867001 288997 866991 [(216743, 866972, 1), (216743, 866972, 2)],
  Step.prime 867001, Step.prime 867023, Step.prime 867037, Step.prime 867059,
  Step.prime 867079, Step.prime 867091,
  Step.gap 867092 867121 433549 867098 [(289039, 867117, 1)],
  Step.prime 867121, Step.prime 867143, Step.prime 867161, Step.prime 867173,
  Step.gap 867174 867203 289067 867201 [(86719, 867190, 3), (86719, 867190, 6)],
  Step.prime 867203, Step.prime 867227, Step.prime 867253, Step.prime 867281,
  Step.prime 867301, Step.prime 867319, Step.prime 867343, Step.prime 867371,
  Step.prime 867397, Step.prime 867413, Step.prime 867431, Step.prime 867457,
  Step.prime 867467, Step.prime 867487, Step.prime 867511,
  Step.gap 867512 867541 433759 867518 [(289171, 867513, 1)],
  Step.prime 867541, Step.prime 867563, Step.prime 867589, Step.prime 867617,
  Step.prime 867641, Step.prime 867653, Step.prime 867679, Step.prime 867701,
  Step.prime 867719, Step.prime 867743,
  Step.gap 867744 867773 433883 867766 [(289253, 867759, 1)],
  Step.prime 867773, Step.prime 867793, Step.prime 867817, Step.prime 867829,
  Step.prime 867857, Step.prime 867871, Step.prime 867887, Step.prime 867913,
  Step.gap 867914 867943 433967 867934 [(289309, 867927, 1)],
  Step.prime 867943, Step.prime 867959,
  Step.gap 867962 867991 433981 867962 [(123997, 867979, 3)],
  Step.prime 867991, Step.prime 868019, Step.prime 868039, Step.prime 868051,
  Step.prime 868073, Step.prime 868081, Step.prime 868103, Step.prime 868123,
  Step.prime 868151, Step.prime 868177, Step.prime 868199, Step.prime 868211,
  Step.prime 868229, Step.prime 868249, Step.prime 868277, Step.prime 868291,
  Step.prime 868313, Step.prime 868337, Step.prime 868349, Step.prime 868369,
  Step.prime 868397, Step.prime 868423, Step.prime 868451, Step.prime 868459
]

private lemma cert_chunk10 : checkChunk 866790 chunk10 868459 = true := by
  decide +kernel
private def chunk11 : List Step := [
  Step.prime 868487, Step.prime 868493,
  Step.gap 868500 868529 434261 868522 [(66809, 868517, 6)],
  Step.prime 868529, Step.prime 868537, Step.prime 868561, Step.prime 868583,
  Step.prime 868603, Step.prime 868613, Step.prime 868639, Step.prime 868663,
  Step.prime 868691, Step.prime 868697,
  Step.gap 868698 868727 434363 868726 [(289573, 868719, 1)],
  Step.prime 868727, Step.prime 868741,
  Step.gap 868742 868771 434383 868766 [(289589, 868767, 1)],
  Step.prime 868771, Step.prime 868799, Step.prime 868817, Step.prime 868841,
  Step.prime 868867, Step.prime 868891, Step.prime 868909, Step.prime 868937,
  Step.prime 868957,
  Step.gap 868964 868993 289657 868971 [(217241, 868964, 1), (217241, 868964, 2)],
  Step.prime 868993, Step.prime 869021, Step.prime 869039, Step.prime 869059,
  Step.prime 869081,
  Step.gap 869090 869119 173819 869095 [(108637, 869096, 1), (108637, 869096, 3), (108637, 869096, 4), (108637, 869096, 6)],
  Step.prime 869119, Step.prime 869137, Step.prime 869153, Step.prime 869179,
  Step.prime 869203,
  Step.gap 869204 869233 434611 869222 [(289741, 869223, 1)],
  Step.prime 869233, Step.prime 869257, Step.prime 869273, Step.prime 869299,
  Step.prime 869321, Step.prime 869339,
  Step.gap 869340 869369 434683 869366 [(289789, 869367, 1)],
  Step.prime 869369, Step.prime 869381, Step.prime 869399, Step.prime 869419,
  Step.prime 869443, Step.prime 869471, Step.prime 869489, Step.prime 869501,
  Step.prime 869521, Step.prime 869543, Step.prime 869563, Step.prime 869587,
  Step.prime 869599,
  Step.gap 869627 869657 72469 869628 [(7187, 869627, 10), (7187, 869627, 20), (7187, 869627, 30), (7187, 869627, 40), (7187, 869627, 50), (7187, 869627, 60), (7187, 869627, 70), (7187, 869627, 80), (7187, 869627, 90), (7187, 869627, 100), (7187, 869627, 110)],
  Step.gap 869628 869657 434827 869654 [(57977, 869655, 7)],
  Step.prime 869657, Step.prime 869683, Step.prime 869707, Step.prime 869717,
  Step.gap 869718 869747 434873 869746 [(124249, 869743, 3)],
  Step.prime 869747, Step.prime 869773, Step.prime 869779, Step.prime 869807,
  Step.prime 869819,
  Step.gap 869820 869849 434923 869846 [(173969, 869845, 2)],
  Step.prime 869849, Step.prime 869863, Step.prime 869887, Step.prime 869909,
  Step.prime 869927, Step.prime 869951, Step.prime 869959, Step.prime 869983,
  Step.prime 870007, Step.prime 870031, Step.prime 870059, Step.prime 870083
]

private lemma cert_chunk11 : checkChunk 868459 chunk11 870083 = true := by
  decide +kernel
private def chunk12 : List Step := [
  Step.prime 870109, Step.prime 870137, Step.prime 870161, Step.prime 870173,
  Step.prime 870197, Step.prime 870223, Step.prime 870241, Step.prime 870253,
  Step.prime 870271, Step.prime 870283, Step.prime 870301, Step.prime 870329,
  Step.prime 870341, Step.prime 870367, Step.prime 870391, Step.prime 870413,
  Step.prime 870437, Step.prime 870461, Step.prime 870479, Step.prime 870497,
  Step.prime 870517, Step.prime 870533, Step.prime 870547,
  Step.gap 870548 870577 435287 870574 [(290189, 870567, 1)],
  Step.prime 870577, Step.prime 870601, Step.prime 870629, Step.prime 870643,
  Step.gap 870650 870679 290219 870657 [(217667, 870668, 1), (217667, 870668, 2)],
  Step.prime 870679, Step.prime 870703, Step.prime 870731, Step.prime 870743,
  Step.gap 870744 870773 290249 870747 [(217691, 870764, 1), (217691, 870764, 2)],
  Step.prime 870773, Step.prime 870787, Step.prime 870811, Step.prime 870833,
  Step.prime 870853, Step.prime 870871, Step.prime 870889, Step.prime 870917,
  Step.prime 870931, Step.prime 870953, Step.prime 870977, Step.prime 871001,
  Step.prime 871027, Step.prime 871037, Step.prime 871061,
  Step.gap 871074 871103 435541 871082 [(290359, 871077, 1)],
  Step.prime 871103,
  Step.gap 871118 871147 435563 871126 [(124447, 871129, 3)],
  Step.prime 871147, Step.prime 871163, Step.prime 871181,
  Step.gap 871200 871229 174241 871205 [(45853, 871207, 3), (45853, 871207, 7), (45853, 871207, 11), (45853, 871207, 15)],
  Step.prime 871229, Step.prime 871249, Step.prime 871271, Step.prime 871289,
  Step.prime 871303,
  Step.gap 871308 871337 435661 871322 [(290443, 871329, 1)],
  Step.prime 871337, Step.prime 871349,
  Step.gap 871364 871393 51257 871369 [(36307, 871368, 1), (36307, 871368, 2), (36307, 871368, 4), (36307, 871368, 5), (36307, 871368, 7), (36307, 871368, 8), (36307, 871368, 9), (36307, 871368, 11), (36307, 871368, 12), (36307, 871368, 14), (36307, 871368, 15), (36307, 871368, 16), (36307, 871368, 18), (36307, 871368, 19), (36307, 871368, 21), (36307, 871368, 22)],
  Step.prime 871393,
  Step.gap 871410 871439 435709 871418 [(290473, 871419, 1)],
  Step.prime 871439, Step.prime 871463, Step.prime 871477,
  Step.gap 871484 871513 435751 871502 [(290497, 871491, 1)],
  Step.prime 871513, Step.prime 871531, Step.prime 871553, Step.prime 871571,
  Step.prime 871597, Step.prime 871621, Step.prime 871649, Step.prime 871657,
  Step.prime 871681, Step.prime 871687,
  Step.gap 871698 871727 435857 871714 [(124529, 871703, 3)],
  Step.prime 871727,
  Step.gap 871734 871763 217937 871748 [(174347, 871735, 1), (174347, 871735, 2), (174347, 871735, 3)]
]

private lemma cert_chunk12 : checkChunk 870083 chunk12 871734 = true := by
  decide +kernel
private def chunk13 : List Step := [
  Step.prime 871763, Step.prime 871789, Step.prime 871817, Step.prime 871837,
  Step.gap 871838 871867 435923 871846 [(290621, 871863, 1)],
  Step.prime 871867, Step.prime 871883, Step.prime 871901, Step.prime 871919,
  Step.prime 871931, Step.prime 871957, Step.prime 871973, Step.prime 871993,
  Step.prime 872017, Step.prime 872041, Step.prime 872057, Step.prime 872077,
  Step.prime 872099, Step.prime 872107, Step.prime 872129, Step.prime 872149,
  Step.prime 872177, Step.prime 872203, Step.prime 872231, Step.prime 872257,
  Step.prime 872281,
  Step.gap 872288 872317 436151 872302 [(290767, 872301, 1)],
  Step.prime 872317, Step.prime 872323, Step.prime 872351, Step.prime 872369,
  Step.prime 872393, Step.prime 872419, Step.prime 872441, Step.prime 872453,
  Step.prime 872479,
  Step.gap 872504 872533 436253 872506 [(1777, 872507, 245)],
  Step.prime 872533, Step.prime 872561, Step.prime 872587, Step.prime 872611,
  Step.prime 872623, Step.prime 872647, Step.prime 872671, Step.prime 872687,
  Step.gap 872702 872731 436357 872714 [(124673, 872711, 3)],
  Step.prime 872731, Step.prime 872749, Step.prime 872761, Step.prime 872789,
  Step.prime 872791,
  Step.gap 872811 872843 96979 872811 [(30097, 872813, 3), (30097, 872813, 6), (30097, 872813, 9), (30097, 872813, 12), (30097, 872813, 16), (30097, 872813, 19), (30097, 872813, 22), (30097, 872813, 25)],
  Step.gap 872814 872843 436417 872834 [(79349, 872839, 5)],
  Step.prime 872843, Step.prime 872863,
  Step.gap 872889 872923 290963 872889 [(3221, 872891, 90), (3221, 872891, 180)],
  Step.gap 872894 872923 436459 872918 [(290971, 872913, 1)],
  Step.prime 872923, Step.prime 872951, Step.prime 872959,
  Step.gap 872970 872999 290993 872979 [(43649, 872980, 6), (43649, 872980, 13)],
  Step.prime 872999, Step.prime 873017, Step.prime 873043, Step.prime 873049,
  Step.prime 873073, Step.prime 873091, Step.prime 873113, Step.prime 873139,
  Step.prime 873157,
  Step.gap 873180 873209 436591 873182 [(174637, 873185, 2)],
  Step.prime 873209,
  Step.gap 873218 873247 291077 873231 [(87323, 873230, 3), (87323, 873230, 6)],
  Step.prime 873247, Step.prime 873263,
  Step.gap 873264 873293 291089 873267 [(174653, 873265, 1), (174653, 873265, 3)],
  Step.prime 873293, Step.prime 873319, Step.prime 873343, Step.prime 873359,
  Step.gap 873374 873403 436693 873386 [(124769, 873383, 3)],
  Step.prime 873403, Step.prime 873427, Step.prime 873437
]

private lemma cert_chunk13 : checkChunk 871734 chunk13 873437 = true := by
  decide +kernel
private def chunk14 : List Step := [
  Step.prime 873463, Step.prime 873469, Step.prime 873497,
  Step.gap 873498 873527 436757 873514 [(291173, 873519, 1)],
  Step.prime 873527, Step.prime 873553, Step.prime 873571,
  Step.gap 873588 873617 291199 873597 [(124799, 873593, 2), (124799, 873593, 4)],
  Step.prime 873617, Step.prime 873643, Step.prime 873671, Step.prime 873689,
  Step.prime 873709, Step.prime 873727, Step.prime 873739, Step.prime 873767,
  Step.prime 873787,
  Step.gap 873815 873863 174763 873815 [(1583, 873816, 110), (1583, 873816, 220), (1583, 873816, 331), (1583, 873816, 441)],
  Step.gap 873834 873863 218461 873844 [(174767, 873835, 1), (174767, 873835, 2), (174767, 873835, 3)],
  Step.prime 873863, Step.prime 873877,
  Step.gap 873884 873913 291299 873897 [(25703, 873902, 11), (25703, 873902, 22)],
  Step.prime 873913,
  Step.gap 873930 873959 436967 873934 [(37997, 873931, 11)],
  Step.prime 873959, Step.prime 873979, Step.prime 874001, Step.prime 874009,
  Step.prime 874037, Step.prime 874063, Step.prime 874091, Step.prime 874117,
  Step.prime 874127, Step.prime 874151,
  Step.gap 874164 874193 437083 874166 [(41627, 874167, 10)],
  Step.prime 874193, Step.prime 874217, Step.prime 874229, Step.prime 874249,
  Step.prime 874277, Step.prime 874303, Step.prime 874331, Step.prime 874351,
  Step.prime 874373, Step.prime 874397, Step.prime 874409, Step.prime 874427,
  Step.gap 874428 874457 437219 874438 [(291481, 874443, 1)],
  Step.prime 874457, Step.prime 874477, Step.prime 874487,
  Step.gap 874508 874537 291503 874509 [(218629, 874516, 1), (218629, 874516, 2)],
  Step.prime 874537, Step.prime 874547, Step.prime 874567, Step.prime 874583,
  Step.prime 874597, Step.prime 874619, Step.prime 874639, Step.prime 874661,
  Step.prime 874681, Step.prime 874697, Step.prime 874723, Step.prime 874739,
  Step.prime 874763, Step.prime 874777, Step.prime 874799, Step.prime 874823,
  Step.prime 874847, Step.prime 874873, Step.prime 874891, Step.prime 874919,
  Step.gap 874928 874957 437473 874946 [(291649, 874947, 1)],
  Step.prime 874957, Step.prime 874967, Step.prime 874987, Step.prime 875011
]

private lemma cert_chunk14 : checkChunk 873437 chunk14 875000 = true := by
  decide +kernel

private lemma erdos_677_m_850000_to_874999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 850000 ≤ m → m < 875000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 851689
  · exact checkChunk_sound chunk0 850000 851689 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 853429
    · exact checkChunk_sound chunk1 851689 853429 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 855031
      · exact checkChunk_sound chunk2 853429 855031 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 856693
        · exact checkChunk_sound chunk3 855031 856693 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 858457
          · exact checkChunk_sound chunk4 856693 858457 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 860117
            · exact checkChunk_sound chunk5 858457 860117 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 861823
              · exact checkChunk_sound chunk6 860117 861823 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 863450
                · exact checkChunk_sound chunk7 861823 863450 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 865121
                  · exact checkChunk_sound chunk8 863450 865121 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 866790
                    · exact checkChunk_sound chunk9 865121 866790 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 868459
                      · exact checkChunk_sound chunk10 866790 868459 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 870083
                        · exact checkChunk_sound chunk11 868459 870083 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 871734
                          · exact checkChunk_sound chunk12 870083 871734 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 873437
                            · exact checkChunk_sound chunk13 871734 873437 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 873437 875000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_Proof.erdos_677_m_850000_to_874999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
