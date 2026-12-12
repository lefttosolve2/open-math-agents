import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [675000, 700000)` for all `29 <= k` using a 1249-step
prime-ladder and multi-witness gap certificate (1059 prime steps, 190 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 420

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 701000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 420) * (3 + 2 * 420) := by omega
    have hnodiv := noDivFrom_sound n 420 3 h (by omega) hbound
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
    decide (p2 < 701000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 701000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 701000) &&
    isPrimeFast pNext &&
    decide (p1 < 701000) && isPrimeFast p1 &&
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
  Step.prime 675029,
  Step.gap 675038 675067 337529 675058 [(39709, 675053, 8)],
  Step.prime 675067, Step.prime 675083, Step.prime 675109, Step.prime 675133,
  Step.prime 675161, Step.prime 675187, Step.prime 675197, Step.prime 675221,
  Step.prime 675247, Step.prime 675271, Step.prime 675299, Step.prime 675319,
  Step.prime 675347,
  Step.gap 675362 675391 337681 675362 [(75041, 675369, 4)],
  Step.prime 675391, Step.prime 675419,
  Step.gap 675420 675449 337721 675442 [(225149, 675447, 1)],
  Step.prime 675449, Step.prime 675463, Step.prime 675481,
  Step.gap 675482 675511 337751 675502 [(225167, 675501, 1)],
  Step.prime 675511, Step.prime 675539, Step.prime 675559, Step.prime 675581,
  Step.prime 675607, Step.prime 675629, Step.prime 675643,
  Step.gap 675670 675713 67567 675670 [(1013, 675671, 66), (1013, 675671, 133), (1013, 675671, 200), (1013, 675671, 266), (1013, 675671, 333), (1013, 675671, 400), (1013, 675671, 466), (1013, 675671, 533), (1013, 675671, 600)],
  Step.gap 675684 675713 96527 675689 [(30713, 675686, 3), (30713, 675686, 6), (30713, 675686, 9), (30713, 675686, 12), (30713, 675686, 15), (30713, 675686, 18)],
  Step.prime 675713, Step.prime 675739, Step.prime 675751,
  Step.gap 675752 675781 225257 675771 [(168943, 675772, 1), (168943, 675772, 2)],
  Step.prime 675781, Step.prime 675797, Step.prime 675823, Step.prime 675841,
  Step.prime 675863, Step.prime 675889,
  Step.gap 675894 675923 337957 675914 [(225299, 675897, 1)],
  Step.prime 675923, Step.prime 675931, Step.prime 675959, Step.prime 675979,
  Step.prime 676007, Step.prime 676031, Step.prime 676057, Step.prime 676069,
  Step.gap 676070 676099 169019 676076 [(67607, 676070, 2), (61463, 676093, 5), (67607, 676070, 7)],
  Step.prime 676099, Step.prime 676111, Step.prime 676129, Step.prime 676147,
  Step.prime 676171,
  Step.gap 676182 676211 169049 676196 [(75133, 676197, 2), (75133, 676197, 4), (75133, 676197, 6)],
  Step.prime 676211, Step.prime 676219, Step.prime 676241, Step.prime 676259,
  Step.prime 676279, Step.prime 676297,
  Step.gap 676308 676337 338161 676322 [(61483, 676313, 5)],
  Step.prime 676337, Step.prime 676363, Step.prime 676391, Step.prime 676411,
  Step.prime 676427,
  Step.gap 676434 676463 225479 676437 [(169111, 676444, 1), (169111, 676444, 2)],
  Step.prime 676463, Step.prime 676469, Step.prime 676493,
  Step.gap 676494 676523 338251 676502 [(225503, 676509, 1)],
  Step.prime 676523,
  Step.gap 676544 676573 26021 676546 [(18793, 676548, 1), (18793, 676548, 2), (18793, 676548, 4), (18793, 676548, 5), (18793, 676548, 6), (18793, 676548, 8), (18793, 676548, 9), (18793, 676548, 11), (18793, 676548, 12), (18793, 676548, 13), (18793, 676548, 15), (18793, 676548, 16), (3697, 676551, 91), (18793, 676548, 19), (18793, 676548, 20), (18793, 676548, 22), (18793, 676548, 23), (18793, 676548, 24), (18793, 676548, 26), (18793, 676548, 27), (18793, 676548, 29), (18793, 676548, 30), (18793, 676548, 31), (18793, 676548, 33), (18793, 676548, 34)],
  Step.prime 676573, Step.prime 676601,
  Step.gap 676620 676649 112771 676626 [(96661, 676627, 1), (96661, 676627, 2), (96661, 676627, 3), (96661, 676627, 4), (96661, 676627, 5)],
  Step.prime 676649, Step.prime 676661, Step.prime 676679
]

private lemma cert_chunk0 : checkChunk 675000 chunk0 676679 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 676703, Step.prime 676727, Step.prime 676751, Step.prime 676771,
  Step.gap 676778 676807 338389 676778 [(45119, 676785, 7)],
  Step.prime 676807, Step.prime 676829,
  Step.gap 676830 676859 338423 676846 [(225619, 676857, 1)],
  Step.prime 676859, Step.prime 676883, Step.prime 676909, Step.prime 676937,
  Step.prime 676961, Step.prime 676987, Step.prime 677011, Step.prime 677029,
  Step.prime 677057, Step.prime 677081, Step.prime 677107, Step.prime 677119,
  Step.prime 677147, Step.prime 677167, Step.prime 677177,
  Step.gap 677184 677213 225733 677199 [(84649, 677192, 2), (84649, 677192, 5)],
  Step.prime 677213, Step.prime 677239,
  Step.gap 677263 677309 39839 677263 [(11677, 677266, 3), (11677, 677266, 6), (11677, 677266, 10), (11677, 677266, 13), (11677, 677266, 17), (11677, 677266, 20), (11677, 677266, 23), (11677, 677266, 27), (11677, 677266, 30), (11677, 677266, 34), (11677, 677266, 37), (11677, 677266, 40), (11677, 677266, 44), (11677, 677266, 47), (11677, 677266, 51), (11677, 677266, 54)],
  Step.gap 677280 677309 169321 677284 [(5333, 677291, 31), (5333, 677291, 63), (5333, 677291, 95)],
  Step.prime 677309, Step.prime 677333, Step.prime 677357, Step.prime 677371,
  Step.prime 677387,
  Step.gap 677394 677423 338707 677414 [(135479, 677395, 2)],
  Step.prime 677423, Step.prime 677447, Step.prime 677473,
  Step.gap 677496 677531 28229 677496 [(11681, 677498, 2), (11681, 677498, 4), (11681, 677498, 7), (11681, 677498, 9), (11681, 677498, 12), (11681, 677498, 14), (11681, 677498, 16), (11681, 677498, 19), (11681, 677498, 21), (11681, 677498, 24), (11681, 677498, 26), (11483, 677497, 29), (11681, 677498, 31), (11681, 677498, 33), (11681, 677498, 36), (11681, 677498, 38), (11681, 677498, 41), (11681, 677498, 43), (11681, 677498, 45), (11681, 677498, 48), (11681, 677498, 50), (11681, 677498, 53), (11681, 677498, 55)],
  Step.gap 677502 677531 338761 677522 [(225839, 677517, 1)],
  Step.prime 677531, Step.prime 677543, Step.prime 677563, Step.prime 677587,
  Step.gap 677598 677627 338803 677606 [(225871, 677613, 1)],
  Step.prime 677627, Step.prime 677647, Step.prime 677657, Step.prime 677683,
  Step.prime 677687,
  Step.gap 677688 677717 338857 677714 [(61609, 677699, 5)],
  Step.prime 677717, Step.prime 677737,
  Step.gap 677738 677767 225919 677757 [(96823, 677761, 2), (96823, 677761, 4)],
  Step.prime 677767, Step.prime 677791, Step.prime 677813, Step.prime 677827,
  Step.gap 677828 677857 338927 677854 [(225949, 677847, 1)],
  Step.prime 677857,
  Step.gap 677862 677891 225961 677883 [(169471, 677884, 1), (169471, 677884, 2)],
  Step.prime 677891,
  Step.gap 677898 677927 338959 677918 [(135581, 677905, 2)],
  Step.prime 677927, Step.prime 677953, Step.prime 677959, Step.prime 677983,
  Step.gap 677994 678023 338999 677998 [(226001, 678003, 1)],
  Step.prime 678023, Step.prime 678047, Step.prime 678061, Step.prime 678077,
  Step.prime 678103,
  Step.gap 678104 678133 169531 678124 [(135623, 678115, 1), (135623, 678115, 2), (135623, 678115, 3)],
  Step.prime 678133, Step.prime 678157, Step.prime 678179, Step.prime 678203,
  Step.prime 678229, Step.prime 678253,
  Step.gap 678260 678289 339139 678278 [(226087, 678261, 1)],
  Step.prime 678289, Step.prime 678299,
  Step.gap 678300 678329 339161 678322 [(226103, 678309, 1)]
]

private lemma cert_chunk1 : checkChunk 676679 chunk1 678300 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 678329, Step.prime 678343, Step.prime 678371, Step.prime 678383,
  Step.prime 678409, Step.prime 678437, Step.prime 678463, Step.prime 678481,
  Step.prime 678499,
  Step.gap 678504 678533 339263 678526 [(226169, 678507, 1)],
  Step.prime 678533, Step.prime 678553, Step.prime 678581, Step.prime 678607,
  Step.prime 678631, Step.prime 678659,
  Step.gap 678685 678719 19391 678685 [(5563, 678686, 3), (5563, 678686, 6), (5563, 678686, 10), (5563, 678686, 13), (5563, 678686, 17), (5563, 678686, 20), (5563, 678686, 24), (5563, 678686, 27), (5563, 678686, 31), (5563, 678686, 34), (5563, 678686, 38), (5563, 678686, 41), (5563, 678686, 45), (5563, 678686, 48), (5563, 678686, 52), (5563, 678686, 55), (5563, 678686, 59), (5563, 678686, 62), (5563, 678686, 66), (5563, 678686, 69), (5563, 678686, 73), (5563, 678686, 76), (5563, 678686, 80), (5563, 678686, 83), (5563, 678686, 87), (5563, 678686, 90), (5563, 678686, 94), (5563, 678686, 97), (5563, 678686, 101), (5563, 678686, 104), (5563, 678686, 108), (5563, 678686, 111), (5563, 678686, 115), (5563, 678686, 118)],
  Step.gap 678690 678719 226231 678693 [(96959, 678713, 2), (96959, 678713, 4)],
  Step.prime 678719, Step.prime 678739, Step.prime 678767, Step.prime 678779,
  Step.gap 678780 678809 226267 678801 [(135757, 678785, 1), (135757, 678785, 3)],
  Step.prime 678809, Step.prime 678833, Step.prime 678859, Step.prime 678883,
  Step.prime 678907,
  Step.gap 678912 678941 339467 678934 [(226307, 678921, 1)],
  Step.prime 678941, Step.prime 678959, Step.prime 678971, Step.prime 678989,
  Step.gap 679004 679033 226337 679011 [(169753, 679012, 1), (169753, 679012, 2)],
  Step.prime 679033, Step.prime 679051, Step.prime 679067, Step.prime 679087,
  Step.prime 679111, Step.prime 679127, Step.prime 679153, Step.prime 679171,
  Step.prime 679183, Step.prime 679207, Step.prime 679229, Step.prime 679249,
  Step.prime 679277, Step.prime 679297, Step.prime 679319, Step.prime 679333,
  Step.prime 679361, Step.prime 679381, Step.prime 679409, Step.prime 679433,
  Step.prime 679451, Step.prime 679463, Step.prime 679487, Step.prime 679501,
  Step.prime 679519, Step.prime 679537, Step.prime 679561,
  Step.gap 679568 679597 84947 679576 [(67957, 679570, 1), (67957, 679570, 2), (67957, 679570, 3), (20593, 679569, 16), (67957, 679570, 6), (67957, 679570, 7), (67957, 679570, 8)],
  Step.prime 679597, Step.prime 679607, Step.prime 679633, Step.prime 679639,
  Step.gap 679640 679669 339827 679654 [(226553, 679659, 1)],
  Step.prime 679669, Step.prime 679691, Step.prime 679709, Step.prime 679733,
  Step.prime 679753, Step.prime 679781, Step.prime 679807, Step.prime 679829,
  Step.prime 679843, Step.prime 679867, Step.prime 679891, Step.prime 679919,
  Step.prime 679933, Step.prime 679961, Step.prime 679981, Step.prime 680003
]

private lemma cert_chunk2 : checkChunk 678300 chunk2 680003 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 680027, Step.prime 680039, Step.prime 680059, Step.prime 680083,
  Step.prime 680107, Step.prime 680129,
  Step.gap 680130 680159 340079 680158 [(136027, 680135, 2)],
  Step.prime 680159, Step.prime 680177, Step.prime 680203, Step.prime 680213,
  Step.prime 680237, Step.prime 680263, Step.prime 680291, Step.prime 680299,
  Step.prime 680327, Step.prime 680353, Step.prime 680377, Step.prime 680401,
  Step.prime 680417, Step.prime 680443, Step.prime 680453,
  Step.gap 680460 680489 340237 680474 [(226823, 680469, 1)],
  Step.prime 680489, Step.prime 680509, Step.prime 680531, Step.prime 680539,
  Step.prime 680567, Step.prime 680587, Step.prime 680611, Step.prime 680633,
  Step.prime 680657, Step.prime 680681, Step.prime 680707,
  Step.gap 680720 680749 226907 680721 [(85091, 680728, 2), (85091, 680728, 5)],
  Step.prime 680749, Step.prime 680767, Step.prime 680783, Step.prime 680809,
  Step.prime 680831, Step.prime 680857, Step.prime 680881,
  Step.gap 680888 680917 340453 680906 [(35837, 680903, 9)],
  Step.prime 680917, Step.prime 680929,
  Step.gap 680930 680959 340477 680954 [(136189, 680945, 2)],
  Step.prime 680959, Step.prime 680987, Step.prime 681011, Step.prime 681019,
  Step.prime 681047, Step.prime 681067, Step.prime 681091, Step.prime 681113,
  Step.prime 681137, Step.prime 681151, Step.prime 681179,
  Step.gap 681192 681221 340601 681202 [(75689, 681201, 4)],
  Step.prime 681221, Step.prime 681229, Step.prime 681257, Step.prime 681271,
  Step.prime 681293, Step.prime 681311, Step.prime 681337, Step.prime 681361,
  Step.prime 681371,
  Step.gap 681374 681403 340693 681386 [(227131, 681393, 1)],
  Step.prime 681403, Step.prime 681427, Step.prime 681451,
  Step.gap 681452 681481 227159 681477 [(170369, 681476, 1), (170369, 681476, 2)],
  Step.prime 681481, Step.prime 681497, Step.prime 681523, Step.prime 681539,
  Step.prime 681563, Step.prime 681589, Step.prime 681613, Step.prime 681631,
  Step.prime 681647, Step.prime 681673, Step.prime 681689,
  Step.gap 681690 681719 340859 681718 [(227233, 681699, 1)]
]

private lemma cert_chunk3 : checkChunk 680003 chunk3 681690 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 681719, Step.prime 681731,
  Step.gap 681734 681763 340877 681754 [(227251, 681753, 1)],
  Step.prime 681763, Step.prime 681787, Step.prime 681809, Step.prime 681833,
  Step.prime 681841,
  Step.gap 681854 681883 340933 681866 [(136373, 681865, 2)],
  Step.prime 681883, Step.prime 681899, Step.prime 681913, Step.prime 681931,
  Step.prime 681949, Step.prime 681977, Step.prime 682001, Step.prime 682009,
  Step.prime 682037, Step.prime 682063, Step.prime 682079,
  Step.gap 682105 682141 136421 682105 [(1433, 682108, 95), (1433, 682108, 190), (1433, 682108, 285), (1433, 682108, 380)],
  Step.gap 682112 682141 341063 682126 [(227377, 682131, 1)],
  Step.prime 682141, Step.prime 682153,
  Step.gap 682154 682183 341087 682174 [(227393, 682179, 1)],
  Step.prime 682183, Step.prime 682207, Step.prime 682229, Step.prime 682247,
  Step.prime 682259, Step.prime 682277, Step.prime 682303, Step.prime 682327,
  Step.prime 682337, Step.prime 682361, Step.prime 682373,
  Step.gap 682382 682411 341191 682382 [(227467, 682401, 1)],
  Step.prime 682411, Step.prime 682439, Step.prime 682463, Step.prime 682489,
  Step.prime 682511, Step.prime 682531, Step.prime 682547,
  Step.gap 682568 682597 341287 682574 [(23537, 682573, 14)],
  Step.prime 682597, Step.prime 682607,
  Step.gap 682608 682637 341311 682622 [(227537, 682611, 1)],
  Step.prime 682637, Step.prime 682657, Step.prime 682679, Step.prime 682699,
  Step.prime 682723, Step.prime 682751, Step.prime 682777, Step.prime 682789,
  Step.prime 682811, Step.prime 682819,
  Step.gap 682846 682901 341423 682846 [(2699, 682847, 126)],
  Step.gap 682872 682901 40169 682873 [(3191, 682874, 12), (3191, 682874, 25), (3191, 682874, 37), (3191, 682874, 50), (3191, 682874, 62), (3191, 682874, 75), (3191, 682874, 88), (3191, 682874, 100), (3191, 682874, 113), (3191, 682874, 125), (3191, 682874, 138), (3191, 682874, 151), (3191, 682874, 163), (3191, 682874, 176), (3191, 682874, 188), (3191, 682874, 201)],
  Step.prime 682901,
  Step.gap 682904 682933 341461 682922 [(97561, 682927, 3)],
  Step.prime 682933, Step.prime 682951, Step.prime 682967,
  Step.gap 682974 683003 341491 682982 [(227663, 682989, 1)],
  Step.prime 683003, Step.prime 683021, Step.prime 683047, Step.prime 683071,
  Step.prime 683087,
  Step.gap 683090 683119 341557 683114 [(227699, 683097, 1)],
  Step.prime 683119, Step.prime 683143, Step.prime 683159,
  Step.gap 683172 683201 341587 683174 [(227729, 683187, 1)],
  Step.prime 683201,
  Step.gap 683202 683231 341603 683206 [(227743, 683229, 1)],
  Step.prime 683231, Step.prime 683257, Step.prime 683273, Step.prime 683299,
  Step.prime 683323
]

private lemma cert_chunk4 : checkChunk 681690 chunk4 683323 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 683351, Step.prime 683377, Step.prime 683401, Step.prime 683407,
  Step.gap 683408 683437 170857 683428 [(113903, 683418, 1), (75937, 683433, 4), (113903, 683418, 4)],
  Step.prime 683437, Step.prime 683461, Step.prime 683489, Step.prime 683513,
  Step.gap 683538 683567 341771 683542 [(6271, 683539, 54)],
  Step.prime 683567, Step.prime 683591, Step.prime 683603,
  Step.gap 683622 683651 341813 683626 [(29723, 683629, 11)],
  Step.prime 683651, Step.prime 683653, Step.prime 683681, Step.prime 683701,
  Step.prime 683719, Step.prime 683747, Step.prime 683759, Step.prime 683783,
  Step.prime 683807, Step.prime 683833, Step.prime 683861, Step.prime 683887,
  Step.prime 683911, Step.prime 683939, Step.prime 683957, Step.prime 683983,
  Step.prime 684007, Step.prime 684017, Step.prime 684037, Step.prime 684053,
  Step.gap 684062 684091 342037 684074 [(228023, 684069, 1)],
  Step.prime 684091, Step.prime 684119, Step.prime 684127,
  Step.gap 684128 684157 342077 684154 [(228049, 684147, 1)],
  Step.prime 684157, Step.prime 684163, Step.prime 684191, Step.prime 684217,
  Step.prime 684239,
  Step.gap 684240 684269 342131 684262 [(136849, 684245, 2)],
  Step.prime 684269, Step.prime 684293, Step.prime 684311, Step.prime 684337,
  Step.prime 684349, Step.prime 684373, Step.prime 684379, Step.prime 684407,
  Step.prime 684433, Step.prime 684451, Step.prime 684473, Step.prime 684493,
  Step.gap 684498 684527 342257 684514 [(97787, 684509, 3)],
  Step.prime 684527, Step.prime 684547, Step.prime 684569, Step.prime 684587,
  Step.prime 684599, Step.prime 684617, Step.prime 684643, Step.prime 684647,
  Step.gap 684654 684683 342337 684674 [(228223, 684669, 1)],
  Step.prime 684683,
  Step.gap 684684 684713 342347 684694 [(228233, 684699, 1)],
  Step.prime 684713, Step.prime 684731, Step.prime 684757, Step.prime 684773,
  Step.prime 684799, Step.prime 684809, Step.prime 684829, Step.prime 684857,
  Step.prime 684869, Step.prime 684889,
  Step.gap 684894 684923 342451 684902 [(228301, 684903, 1)],
  Step.prime 684923, Step.prime 684949, Step.prime 684977
]

private lemma cert_chunk5 : checkChunk 683323 chunk5 684977 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 685001, Step.prime 685019, Step.prime 685039, Step.prime 685063,
  Step.prime 685081, Step.prime 685109, Step.prime 685123, Step.prime 685141,
  Step.prime 685169, Step.prime 685177, Step.prime 685199,
  Step.gap 685202 685231 342607 685214 [(228409, 685227, 1)],
  Step.prime 685231, Step.prime 685249, Step.prime 685271, Step.prime 685297,
  Step.prime 685319, Step.prime 685339, Step.prime 685367, Step.prime 685393,
  Step.prime 685417, Step.prime 685429, Step.prime 685453, Step.prime 685471,
  Step.prime 685493, Step.prime 685519, Step.prime 685547,
  Step.gap 685562 685591 228523 685569 [(15581, 685564, 14), (15581, 685564, 29)],
  Step.prime 685591, Step.prime 685613, Step.prime 685637, Step.prime 685649,
  Step.prime 685669, Step.prime 685697, Step.prime 685723, Step.prime 685747,
  Step.prime 685759, Step.prime 685781, Step.prime 685793, Step.prime 685819,
  Step.gap 685820 685849 228611 685833 [(52757, 685841, 4), (52757, 685841, 8)],
  Step.prime 685849, Step.prime 685859,
  Step.gap 685878 685907 137177 685885 [(20173, 685882, 6), (20173, 685882, 13), (20173, 685882, 20), (20173, 685882, 27)],
  Step.prime 685907,
  Step.gap 685910 685939 228637 685911 [(171481, 685924, 1), (171481, 685924, 2)],
  Step.prime 685939, Step.prime 685963, Step.prime 685991, Step.prime 686011,
  Step.prime 686039, Step.prime 686057,
  Step.gap 686058 686087 343037 686074 [(98011, 686077, 3)],
  Step.prime 686087, Step.prime 686099, Step.prime 686117, Step.prime 686143,
  Step.prime 686149, Step.prime 686177, Step.prime 686201, Step.prime 686209,
  Step.gap 686236 686267 171559 686236 [(16339, 686238, 10), (15959, 686237, 21), (16339, 686238, 31)],
  Step.gap 686238 686267 343127 686254 [(228751, 686253, 1)],
  Step.prime 686267, Step.prime 686293, Step.prime 686321, Step.prime 686339,
  Step.prime 686363,
  Step.gap 686388 686417 228797 686391 [(68639, 686390, 3), (68639, 686390, 6)],
  Step.prime 686417, Step.prime 686437, Step.prime 686453, Step.prime 686479,
  Step.prime 686503, Step.prime 686519,
  Step.gap 686522 686551 343267 686534 [(228847, 686541, 1)],
  Step.prime 686551, Step.prime 686563,
  Step.gap 686564 686593 343289 686578 [(228859, 686577, 1)],
  Step.prime 686593, Step.prime 686611, Step.prime 686639,
  Step.gap 686640 686669 343333 686666 [(228887, 686661, 1)]
]

private lemma cert_chunk6 : checkChunk 684977 chunk6 686640 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 686669, Step.prime 686687,
  Step.gap 686694 686723 228901 686703 [(171679, 686716, 1), (171679, 686716, 2)],
  Step.prime 686723, Step.prime 686737, Step.prime 686761, Step.prime 686789,
  Step.prime 686801,
  Step.gap 686808 686837 343411 686822 [(137363, 686815, 2)],
  Step.prime 686837, Step.prime 686863, Step.prime 686891, Step.prime 686911,
  Step.gap 686918 686947 171733 686932 [(137387, 686935, 1), (137387, 686935, 2), (137387, 686935, 3)],
  Step.prime 686947, Step.prime 686971, Step.prime 686993, Step.prime 687019,
  Step.prime 687041, Step.prime 687061, Step.prime 687083, Step.prime 687109,
  Step.prime 687131, Step.prime 687151, Step.prime 687179,
  Step.gap 687194 687223 343601 687202 [(62473, 687203, 5)],
  Step.prime 687223, Step.prime 687233,
  Step.gap 687248 687277 343631 687262 [(98179, 687253, 3)],
  Step.prime 687277, Step.prime 687299, Step.prime 687317, Step.prime 687343,
  Step.prime 687359, Step.prime 687383, Step.prime 687403, Step.prime 687431,
  Step.prime 687457, Step.prime 687481, Step.prime 687499, Step.prime 687523,
  Step.prime 687551, Step.prime 687559, Step.prime 687581, Step.prime 687593,
  Step.gap 687594 687623 343801 687602 [(229199, 687597, 1)],
  Step.prime 687623, Step.prime 687647,
  Step.gap 687650 687679 343831 687662 [(229223, 687669, 1)],
  Step.prime 687679, Step.prime 687707, Step.prime 687721, Step.prime 687749,
  Step.prime 687773, Step.prime 687787, Step.prime 687809, Step.prime 687829,
  Step.prime 687847,
  Step.gap 687864 687893 343933 687866 [(137573, 687865, 2)],
  Step.prime 687893, Step.prime 687917, Step.prime 687931, Step.prime 687949,
  Step.prime 687977, Step.prime 688003, Step.prime 688031,
  Step.gap 688034 688063 344021 688042 [(229351, 688053, 1)],
  Step.prime 688063, Step.prime 688087, Step.prime 688111, Step.prime 688139,
  Step.prime 688159, Step.prime 688187, Step.prime 688201, Step.prime 688223,
  Step.prime 688249, Step.prime 688277, Step.prime 688297, Step.prime 688309,
  Step.prime 688333, Step.prime 688357, Step.prime 688379, Step.prime 688403,
  Step.prime 688423
]

private lemma cert_chunk7 : checkChunk 686640 chunk7 688423 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 688451, Step.prime 688477,
  Step.gap 688482 688511 344251 688502 [(229499, 688497, 1)],
  Step.prime 688511, Step.prime 688531, Step.prime 688543, Step.prime 688561,
  Step.prime 688573, Step.prime 688591,
  Step.gap 688592 688621 172153 688612 [(137723, 688615, 1), (137723, 688615, 2), (137723, 688615, 3)],
  Step.prime 688621, Step.prime 688637, Step.prime 688661, Step.prime 688679,
  Step.prime 688697, Step.prime 688717, Step.prime 688741, Step.prime 688763,
  Step.prime 688783, Step.prime 688799, Step.prime 688813,
  Step.gap 688832 688861 344417 688834 [(229613, 688839, 1)],
  Step.prime 688861, Step.prime 688889, Step.prime 688907,
  Step.gap 688910 688939 229639 688917 [(98419, 688933, 2), (98419, 688933, 4)],
  Step.prime 688939, Step.prime 688957, Step.prime 688979, Step.prime 688999,
  Step.prime 689021, Step.prime 689041, Step.prime 689063, Step.prime 689089,
  Step.prime 689113, Step.prime 689141, Step.prime 689167,
  Step.gap 689172 689201 344587 689174 [(229727, 689181, 1)],
  Step.prime 689201, Step.prime 689219, Step.prime 689237, Step.prime 689261,
  Step.prime 689279, Step.prime 689291, Step.prime 689317, Step.prime 689341,
  Step.prime 689369, Step.prime 689393, Step.prime 689411, Step.prime 689431,
  Step.prime 689459, Step.prime 689467,
  Step.gap 689480 689509 172373 689492 [(32833, 689493, 5), (32833, 689493, 10), (32833, 689493, 15)],
  Step.prime 689509,
  Step.gap 689522 689551 229841 689523 [(27581, 689525, 8), (27581, 689525, 16)],
  Step.prime 689551, Step.prime 689561, Step.prime 689587, Step.prime 689603,
  Step.prime 689629, Step.prime 689641,
  Step.gap 689664 689693 137933 689665 [(24631, 689668, 5), (24631, 689668, 11), (24631, 689668, 16), (24631, 689668, 22)],
  Step.prime 689693, Step.prime 689713, Step.prime 689723,
  Step.gap 689732 689761 344873 689746 [(137947, 689735, 2)],
  Step.prime 689761, Step.prime 689789, Step.prime 689807, Step.prime 689831,
  Step.prime 689851, Step.prime 689879, Step.prime 689903, Step.prime 689929,
  Step.prime 689957, Step.prime 689981, Step.prime 689987,
  Step.gap 690008 690037 230003 690009 [(98573, 690011, 2), (98573, 690011, 4)],
  Step.prime 690037, Step.prime 690059, Step.prime 690073, Step.prime 690089,
  Step.prime 690103
]

private lemma cert_chunk8 : checkChunk 688423 chunk8 690103 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 690127, Step.prime 690143, Step.prime 690163, Step.prime 690187,
  Step.gap 690204 690233 172553 690212 [(138041, 690205, 1), (138041, 690205, 2), (138041, 690205, 3)],
  Step.prime 690233, Step.prime 690259, Step.prime 690281, Step.prime 690293,
  Step.gap 690294 690323 230107 690321 [(138059, 690295, 1), (138059, 690295, 3)],
  Step.prime 690323, Step.prime 690341, Step.prime 690367, Step.prime 690377,
  Step.prime 690397, Step.prime 690419, Step.prime 690439, Step.prime 690467,
  Step.prime 690493, Step.prime 690511, Step.prime 690533, Step.prime 690553,
  Step.gap 690554 690583 230189 690567 [(172643, 690572, 1), (172643, 690572, 2)],
  Step.prime 690583, Step.prime 690611, Step.prime 690629,
  Step.gap 690632 690661 345329 690658 [(230213, 690639, 1)],
  Step.prime 690661, Step.prime 690689,
  Step.gap 690690 690719 230239 690717 [(172673, 690692, 1), (172673, 690692, 2)],
  Step.prime 690719, Step.prime 690721,
  Step.gap 690728 690757 172687 690748 [(115123, 690738, 1), (46049, 690735, 7), (115123, 690738, 4)],
  Step.prime 690757,
  Step.gap 690758 690787 345379 690758 [(230257, 690771, 1)],
  Step.prime 690787, Step.prime 690793, Step.prime 690817, Step.prime 690841,
  Step.prime 690869, Step.prime 690889,
  Step.gap 690890 690919 345451 690902 [(230303, 690909, 1)],
  Step.prime 690919, Step.prime 690929, Step.prime 690953,
  Step.gap 690968 690997 345487 690974 [(230327, 690981, 1)],
  Step.prime 690997, Step.prime 691001,
  Step.gap 691008 691037 345511 691022 [(230341, 691023, 1)],
  Step.prime 691037, Step.prime 691063, Step.prime 691079,
  Step.gap 691080 691109 345551 691102 [(230369, 691107, 1)],
  Step.prime 691109, Step.prime 691129, Step.prime 691153, Step.prime 691181,
  Step.prime 691199,
  Step.gap 691202 691231 345607 691214 [(138241, 691205, 2)],
  Step.prime 691231, Step.prime 691241, Step.prime 691267, Step.prime 691289,
  Step.prime 691309, Step.prime 691337, Step.prime 691363, Step.prime 691381,
  Step.prime 691409, Step.prime 691433, Step.prime 691451, Step.prime 691463,
  Step.prime 691489, Step.prime 691499,
  Step.gap 691502 691531 345757 691514 [(230507, 691521, 1)],
  Step.prime 691531, Step.prime 691553, Step.prime 691573, Step.prime 691591,
  Step.gap 691602 691631 345803 691606 [(230539, 691617, 1)],
  Step.prime 691631, Step.prime 691651, Step.prime 691661, Step.prime 691687
]

private lemma cert_chunk9 : checkChunk 690103 chunk9 691687 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 691709, Step.prime 691729, Step.prime 691739, Step.prime 691763,
  Step.prime 691787, Step.prime 691813, Step.prime 691841, Step.prime 691843,
  Step.prime 691871, Step.prime 691897, Step.prime 691921, Step.prime 691949,
  Step.prime 691973, Step.prime 691997, Step.prime 692017,
  Step.gap 692022 692051 346013 692026 [(138407, 692035, 2)],
  Step.prime 692051, Step.prime 692071, Step.prime 692099, Step.prime 692117,
  Step.prime 692141, Step.prime 692161,
  Step.gap 692162 692191 346091 692182 [(230729, 692187, 1)],
  Step.prime 692191,
  Step.gap 692192 692221 346097 692194 [(98887, 692209, 3)],
  Step.prime 692221, Step.prime 692249, Step.prime 692273, Step.prime 692299,
  Step.prime 692327, Step.prime 692353, Step.prime 692371, Step.prime 692399,
  Step.prime 692423, Step.prime 692441, Step.prime 692467,
  Step.gap 692484 692513 138497 692485 [(98927, 692489, 1), (98927, 692489, 2), (98927, 692489, 4), (98927, 692489, 5)],
  Step.prime 692513, Step.prime 692539, Step.prime 692567, Step.prime 692591,
  Step.gap 692592 692621 346309 692618 [(230873, 692619, 1)],
  Step.prime 692621, Step.prime 692647, Step.prime 692663, Step.prime 692689,
  Step.prime 692717, Step.prime 692743, Step.prime 692771, Step.prime 692789,
  Step.gap 692792 692821 346399 692798 [(230939, 692817, 1)],
  Step.prime 692821,
  Step.gap 692822 692851 346421 692842 [(230941, 692823, 1)],
  Step.prime 692851, Step.prime 692863,
  Step.gap 692864 692893 346441 692882 [(230959, 692877, 1)],
  Step.prime 692893, Step.prime 692917, Step.prime 692933, Step.prime 692957,
  Step.prime 692983,
  Step.gap 692990 693019 346501 693002 [(231001, 693003, 1)],
  Step.prime 693019, Step.prime 693041, Step.prime 693061, Step.prime 693089,
  Step.prime 693103, Step.prime 693127, Step.prime 693149, Step.prime 693169,
  Step.prime 693179,
  Step.gap 693194 693223 346601 693202 [(231067, 693201, 1)],
  Step.prime 693223,
  Step.gap 693228 693257 231079 693237 [(173309, 693236, 1), (173309, 693236, 2)],
  Step.prime 693257, Step.prime 693283,
  Step.gap 693288 693317 346651 693302 [(138661, 693305, 2)],
  Step.prime 693317, Step.prime 693337, Step.prime 693359, Step.prime 693373,
  Step.prime 693401, Step.prime 693421
]

private lemma cert_chunk10 : checkChunk 691687 chunk10 693421 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 693437,
  Step.gap 693458 693487 34673 693460 [(16127, 693461, 2), (16127, 693461, 4), (16127, 693461, 6), (16127, 693461, 8), (16127, 693461, 10), (16127, 693461, 12), (16127, 693461, 15), (16127, 693461, 17), (16127, 693461, 19), (16127, 693461, 21), (16127, 693461, 23), (16127, 693461, 25), (16127, 693461, 27), (16127, 693461, 30), (16127, 693461, 32), (16127, 693461, 34), (16127, 693461, 36), (16127, 693461, 38), (16127, 693461, 40)],
  Step.prime 693487, Step.prime 693503, Step.prime 693529, Step.prime 693533,
  Step.gap 693540 693569 99079 693553 [(86693, 693544, 1), (86693, 693544, 2), (86693, 693544, 3), (86693, 693544, 4), (86693, 693544, 5), (86693, 693544, 6)],
  Step.prime 693569, Step.prime 693571,
  Step.gap 693572 693601 346793 693586 [(231197, 693591, 1)],
  Step.prime 693601, Step.prime 693629,
  Step.gap 693630 693659 138731 693655 [(63059, 693649, 2), (63059, 693649, 4), (63059, 693649, 6), (63059, 693649, 8)],
  Step.prime 693659, Step.prime 693683, Step.prime 693701, Step.prime 693727,
  Step.prime 693743, Step.prime 693757, Step.prime 693779, Step.prime 693799,
  Step.prime 693827, Step.prime 693851, Step.prime 693877, Step.prime 693881,
  Step.gap 693908 693943 77101 693909 [(3691, 693908, 20), (3691, 693908, 41), (3691, 693908, 62), (3691, 693908, 83), (3691, 693908, 104), (3691, 693908, 125), (3691, 693908, 146), (3691, 693908, 167)],
  Step.gap 693914 693943 346963 693926 [(99133, 693931, 3)],
  Step.prime 693943, Step.prime 693967, Step.prime 693989,
  Step.gap 693990 694019 347003 694006 [(231331, 693993, 1)],
  Step.prime 694019, Step.prime 694039, Step.prime 694061, Step.prime 694087,
  Step.prime 694091,
  Step.gap 694094 694123 347059 694118 [(231367, 694101, 1)],
  Step.prime 694123,
  Step.gap 694145 694189 138829 694145 [(6089, 694146, 22), (6089, 694146, 45), (6089, 694146, 68), (6089, 694146, 91)],
  Step.gap 694160 694189 173543 694172 [(30181, 694163, 5), (30181, 694163, 11), (30181, 694163, 17)],
  Step.prime 694189, Step.prime 694207, Step.prime 694223,
  Step.gap 694230 694259 173561 694244 [(77137, 694233, 2), (77137, 694233, 4), (77137, 694233, 6)],
  Step.prime 694259, Step.prime 694277,
  Step.gap 694284 694313 347143 694286 [(231433, 694299, 1)],
  Step.prime 694313, Step.prime 694339, Step.prime 694367, Step.prime 694391,
  Step.prime 694409, Step.prime 694427,
  Step.gap 694428 694457 347227 694454 [(231481, 694443, 1)],
  Step.prime 694457, Step.prime 694483, Step.prime 694511, Step.prime 694523,
  Step.prime 694549, Step.prime 694571, Step.prime 694597, Step.prime 694619,
  Step.prime 694633, Step.prime 694651,
  Step.gap 694677 694717 231559 694677 [(22409, 694679, 10), (22409, 694679, 20)],
  Step.gap 694688 694717 231563 694689 [(86837, 694696, 2), (86837, 694696, 5)],
  Step.prime 694717, Step.prime 694721, Step.prime 694747, Step.prime 694763,
  Step.prime 694789,
  Step.gap 694800 694829 347401 694802 [(99259, 694813, 3)],
  Step.prime 694829, Step.prime 694831,
  Step.gap 694838 694867 231613 694839 [(173713, 694852, 1), (173713, 694852, 2)],
  Step.prime 694867, Step.prime 694879, Step.prime 694901, Step.prime 694919,
  Step.gap 694922 694951 231643 694929 [(99277, 694939, 2), (99277, 694939, 4)],
  Step.prime 694951, Step.prime 694979, Step.prime 695003, Step.prime 695021
]

private lemma cert_chunk11 : checkChunk 693421 chunk11 695021 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 695047, Step.prime 695069, Step.prime 695089, Step.prime 695117,
  Step.prime 695141,
  Step.gap 695142 695171 347579 695158 [(231719, 695157, 1)],
  Step.prime 695171,
  Step.gap 695178 695207 347591 695182 [(77243, 695187, 4)],
  Step.prime 695207,
  Step.gap 695210 695239 347609 695218 [(99317, 695219, 3)],
  Step.prime 695239, Step.prime 695263, Step.prime 695281, Step.prime 695309,
  Step.prime 695329, Step.prime 695347, Step.prime 695371, Step.prime 695389,
  Step.prime 695411,
  Step.gap 695412 695441 347717 695434 [(231809, 695427, 1)],
  Step.prime 695441, Step.prime 695467, Step.prime 695491, Step.prime 695509,
  Step.gap 695532 695561 49681 695534 [(36607, 695533, 1), (36607, 695533, 2), (36607, 695533, 4), (36607, 695533, 5), (36607, 695533, 6), (36607, 695533, 8), (36607, 695533, 9), (36607, 695533, 10), (36607, 695533, 12), (36607, 695533, 13), (36607, 695533, 14), (36607, 695533, 16), (36607, 695533, 17)],
  Step.prime 695561, Step.prime 695581, Step.prime 695603, Step.prime 695627,
  Step.prime 695641, Step.prime 695663, Step.prime 695689, Step.prime 695701,
  Step.prime 695719, Step.prime 695743, Step.prime 695771, Step.prime 695791,
  Step.prime 695809,
  Step.gap 695810 695839 231943 695829 [(30253, 695819, 7), (30253, 695819, 15)],
  Step.prime 695839, Step.prime 695867, Step.prime 695881, Step.prime 695899,
  Step.prime 695927, Step.prime 695939,
  Step.gap 695966 695999 347983 695966 [(2053, 695967, 169)],
  Step.gap 695970 695999 347993 695986 [(139199, 695995, 2)],
  Step.prime 695999, Step.prime 696019,
  Step.gap 696024 696053 348017 696034 [(232013, 696039, 1)],
  Step.prime 696053, Step.prime 696079, Step.prime 696107, Step.prime 696119,
  Step.gap 696120 696149 232049 696147 [(53549, 696137, 4), (53549, 696137, 8)],
  Step.prime 696149,
  Step.gap 696152 696181 348083 696166 [(232051, 696153, 1)],
  Step.prime 696181,
  Step.gap 696205 696239 139241 696205 [(3067, 696209, 45), (3067, 696209, 90), (3067, 696209, 136), (3067, 696209, 181)],
  Step.gap 696210 696239 232073 696219 [(69623, 696230, 3), (69623, 696230, 6)],
  Step.prime 696239, Step.prime 696263, Step.prime 696281,
  Step.gap 696284 696313 348149 696298 [(232103, 696309, 1)],
  Step.prime 696313, Step.prime 696323, Step.prime 696349, Step.prime 696373,
  Step.prime 696379, Step.prime 696403, Step.prime 696427, Step.prime 696433,
  Step.prime 696457, Step.prime 696481, Step.prime 696503, Step.prime 696523,
  Step.prime 696547, Step.prime 696569,
  Step.gap 696578 696607 174149 696596 [(116099, 696594, 1), (46439, 696585, 7), (116099, 696594, 4)],
  Step.prime 696607, Step.prime 696629, Step.prime 696653, Step.prime 696679
]

private lemma cert_chunk12 : checkChunk 695021 chunk12 696679 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 696691, Step.prime 696719, Step.prime 696743, Step.prime 696763,
  Step.gap 696764 696793 348389 696778 [(232259, 696777, 1)],
  Step.prime 696793, Step.prime 696811, Step.prime 696833, Step.prime 696853,
  Step.gap 696858 696887 348437 696874 [(77431, 696879, 4)],
  Step.prime 696887, Step.prime 696907, Step.prime 696929, Step.prime 696937,
  Step.prime 696961, Step.prime 696989, Step.prime 697013, Step.prime 697033,
  Step.prime 697049, Step.prime 697069, Step.prime 697093, Step.prime 697121,
  Step.prime 697141, Step.prime 697157, Step.prime 697181, Step.prime 697201,
  Step.prime 697217,
  Step.gap 697230 697259 348617 697234 [(232411, 697233, 1)],
  Step.prime 697259, Step.prime 697271,
  Step.gap 697274 697303 348643 697286 [(232433, 697299, 1)],
  Step.prime 697303, Step.prime 697327, Step.prime 697351, Step.prime 697379,
  Step.prime 697399, Step.prime 697423, Step.prime 697447, Step.prime 697457,
  Step.prime 697481, Step.prime 697507, Step.prime 697523,
  Step.gap 697524 697553 348769 697538 [(232513, 697539, 1)],
  Step.prime 697553, Step.prime 697579, Step.prime 697603,
  Step.gap 697608 697637 348811 697622 [(99661, 697627, 3)],
  Step.prime 697637, Step.prime 697643,
  Step.gap 697644 697673 348833 697666 [(232549, 697647, 1)],
  Step.prime 697673, Step.prime 697693, Step.prime 697703, Step.prime 697729,
  Step.prime 697757, Step.prime 697759, Step.prime 697787,
  Step.gap 697790 697819 232597 697791 [(69779, 697790, 3), (69779, 697790, 6)],
  Step.prime 697819, Step.prime 697831,
  Step.gap 697848 697877 139571 697855 [(53681, 697853, 2), (53681, 697853, 5), (53681, 697853, 7), (53681, 697853, 10)],
  Step.prime 697877, Step.prime 697897, Step.prime 697913, Step.prime 697937,
  Step.prime 697951, Step.prime 697979, Step.prime 697999, Step.prime 698021,
  Step.prime 698039, Step.prime 698053, Step.prime 698077, Step.prime 698083,
  Step.prime 698111,
  Step.gap 698137 698171 63467 698137 [(1061, 698138, 59), (1061, 698138, 119), (1061, 698138, 179), (1061, 698138, 239), (1061, 698138, 299), (1061, 698138, 358), (1061, 698138, 418), (1061, 698138, 478), (1061, 698138, 538), (1061, 698138, 598)],
  Step.gap 698142 698171 349081 698162 [(77573, 698157, 4)],
  Step.prime 698171, Step.prime 698183,
  Step.gap 698210 698239 69821 698210 [(9187, 698212, 7), (9187, 698212, 15), (9187, 698212, 22), (9187, 698212, 30), (3373, 698211, 103), (9187, 698212, 45), (9187, 698212, 53), (9187, 698212, 60), (9187, 698212, 68)],
  Step.prime 698239, Step.prime 698263, Step.prime 698287, Step.prime 698311
]

private lemma cert_chunk13 : checkChunk 696679 chunk13 698311 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 698339, Step.prime 698359, Step.prime 698387, Step.prime 698413,
  Step.prime 698437, Step.prime 698447, Step.prime 698471, Step.prime 698491,
  Step.prime 698507, Step.prime 698531, Step.prime 698557, Step.prime 698567,
  Step.prime 698591,
  Step.gap 698612 698641 232871 698613 [(174653, 698612, 1), (174653, 698612, 2)],
  Step.prime 698641, Step.prime 698669,
  Step.gap 698672 698701 349343 698686 [(232891, 698673, 1)],
  Step.prime 698701, Step.prime 698729,
  Step.gap 698744 698773 349379 698758 [(232919, 698757, 1)],
  Step.prime 698773, Step.prime 698779,
  Step.gap 698792 698821 349403 698806 [(139759, 698795, 2)],
  Step.prime 698821, Step.prime 698849,
  Step.gap 698862 698891 99839 698873 [(87359, 698872, 1), (87359, 698872, 2), (87359, 698872, 3), (87359, 698872, 4), (87359, 698872, 5), (87359, 698872, 6)],
  Step.prime 698891, Step.prime 698903, Step.prime 698923, Step.prime 698939,
  Step.gap 698948 698977 349483 698966 [(232987, 698961, 1)],
  Step.prime 698977, Step.prime 699001, Step.prime 699007,
  Step.gap 699008 699037 349507 699014 [(99859, 699013, 3)],
  Step.prime 699037, Step.prime 699059, Step.prime 699077, Step.prime 699089,
  Step.prime 699113, Step.prime 699133, Step.prime 699157, Step.prime 699169,
  Step.prime 699197, Step.prime 699221, Step.prime 699241, Step.prime 699253,
  Step.prime 699271, Step.prime 699299, Step.prime 699323, Step.prime 699343,
  Step.prime 699367, Step.prime 699383, Step.prime 699401, Step.prime 699427,
  Step.prime 699449, Step.prime 699469, Step.prime 699493, Step.prime 699521,
  Step.prime 699541, Step.prime 699557, Step.prime 699581,
  Step.gap 699588 699617 349801 699602 [(233201, 699603, 1)],
  Step.prime 699617, Step.prime 699641, Step.prime 699649,
  Step.gap 699668 699697 349837 699674 [(63607, 699677, 5)],
  Step.prime 699697, Step.prime 699719, Step.prime 699733, Step.prime 699761,
  Step.prime 699767, Step.prime 699793, Step.prime 699817, Step.prime 699823,
  Step.gap 699834 699863 349919 699838 [(233279, 699837, 1)],
  Step.prime 699863,
  Step.gap 699891 699931 233297 699891 [(4729, 699892, 49), (4729, 699892, 98)],
  Step.gap 699902 699931 139981 699905 [(63629, 699919, 2), (63629, 699919, 4), (63629, 699919, 6), (63629, 699919, 8)],
  Step.prime 699931, Step.prime 699953, Step.prime 699967,
  Step.gap 699972 700001 233329 699987 [(139999, 699995, 1), (139999, 699995, 3)],
  Step.prime 700001
]

private lemma cert_chunk14 : checkChunk 698311 chunk14 700000 = true := by
  decide +kernel

private lemma erdos_677_m_675000_to_699999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 675000 ≤ m → m < 700000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 676679
  · exact checkChunk_sound chunk0 675000 676679 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 678300
    · exact checkChunk_sound chunk1 676679 678300 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 680003
      · exact checkChunk_sound chunk2 678300 680003 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 681690
        · exact checkChunk_sound chunk3 680003 681690 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 683323
          · exact checkChunk_sound chunk4 681690 683323 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 684977
            · exact checkChunk_sound chunk5 683323 684977 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 686640
              · exact checkChunk_sound chunk6 684977 686640 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 688423
                · exact checkChunk_sound chunk7 686640 688423 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 690103
                  · exact checkChunk_sound chunk8 688423 690103 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 691687
                    · exact checkChunk_sound chunk9 690103 691687 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 693421
                      · exact checkChunk_sound chunk10 691687 693421 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 695021
                        · exact checkChunk_sound chunk11 693421 695021 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 696679
                          · exact checkChunk_sound chunk12 695021 696679 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 698311
                            · exact checkChunk_sound chunk13 696679 698311 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 698311 700000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_675000_to_699999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
