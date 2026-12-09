import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H1`.
Covers `m in [9396, 25000)` for all `29 <= k` using a 742-step
prime-ladder and multi-witness gap certificate (701 prime steps, 41 gap windows,
10 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H1_Proof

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
  else noDivFrom n 3 120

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 51000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 120) * (3 + 2 * 120) := by omega
    have hnodiv := noDivFrom_sound n 120 3 h (by omega) hbound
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
    decide (p2 < 51000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 51000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 51000) &&
    isPrimeFast pNext &&
    decide (p1 < 51000) && isPrimeFast p1 &&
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
    rcases h with ⟨_, hb_lt, hb_29, hb_b⟩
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
  Step.prime 9421, Step.prime 9439, Step.prime 9467, Step.prime 9491,
  Step.prime 9511, Step.prime 9539, Step.prime 9551,
  Step.gap 9558 9587 4789 9578 [(3187, 9561, 1)],
  Step.prime 9587, Step.prime 9613, Step.prime 9631, Step.prime 9649,
  Step.prime 9677, Step.prime 9697, Step.prime 9721, Step.prime 9749,
  Step.prime 9769, Step.prime 9791, Step.prime 9817, Step.prime 9839,
  Step.prime 9859, Step.prime 9887, Step.prime 9907, Step.prime 9931,
  Step.prime 9949, Step.prime 9973,
  Step.gap 9978 10007 4999 9998 [(587, 9979, 8)],
  Step.prime 10007, Step.prime 10009, Step.prime 10037, Step.prime 10061,
  Step.prime 10079, Step.prime 10103, Step.prime 10111, Step.prime 10139,
  Step.prime 10163, Step.prime 10181, Step.prime 10193, Step.prime 10211,
  Step.prime 10223, Step.prime 10247, Step.prime 10273, Step.prime 10301,
  Step.prime 10321, Step.prime 10343, Step.prime 10369, Step.prime 10391,
  Step.prime 10399, Step.prime 10427, Step.prime 10453, Step.prime 10477,
  Step.prime 10501, Step.prime 10529, Step.prime 10531, Step.prime 10559,
  Step.prime 10567, Step.prime 10589, Step.prime 10613, Step.prime 10639,
  Step.prime 10667, Step.prime 10691, Step.prime 10711, Step.prime 10739,
  Step.prime 10753, Step.prime 10781, Step.prime 10799,
  Step.gap 10802 10831 5413 10826 [(277, 10803, 19)],
  Step.prime 10831, Step.prime 10859, Step.prime 10883, Step.prime 10909,
  Step.prime 10937, Step.prime 10957, Step.prime 10979, Step.prime 11003,
  Step.prime 11027, Step.prime 11047, Step.prime 11071, Step.prime 11093,
  Step.prime 11119
]
private lemma cert_chunk0 : checkChunk 9396 chunk0 11119 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 11131, Step.prime 11159, Step.prime 11177, Step.prime 11197,
  Step.prime 11213, Step.prime 11239, Step.prime 11261, Step.prime 11287,
  Step.prime 11311, Step.prime 11329, Step.prime 11353, Step.prime 11369,
  Step.prime 11393, Step.prime 11411, Step.prime 11437, Step.prime 11447,
  Step.prime 11471, Step.prime 11497, Step.prime 11519, Step.prime 11527,
  Step.prime 11551, Step.prime 11579, Step.prime 11597, Step.prime 11621,
  Step.prime 11633, Step.prime 11657, Step.prime 11681, Step.prime 11701,
  Step.prime 11719, Step.prime 11743,
  Step.gap 11748 11777 5881 11762 [(379, 11749, 15)],
  Step.prime 11777, Step.prime 11801, Step.prime 11827, Step.prime 11839,
  Step.prime 11867, Step.prime 11887, Step.prime 11909, Step.prime 11933,
  Step.prime 11959, Step.prime 11987, Step.prime 12011, Step.prime 12037,
  Step.prime 12049, Step.prime 12073, Step.prime 12101, Step.prime 12119,
  Step.prime 12143, Step.prime 12163,
  Step.gap 12168 12197 6091 12182 [(283, 12169, 21)],
  Step.prime 12197, Step.prime 12211, Step.prime 12239, Step.prime 12263,
  Step.prime 12289, Step.prime 12301, Step.prime 12329, Step.prime 12347,
  Step.prime 12373, Step.prime 12401, Step.prime 12421, Step.prime 12437,
  Step.prime 12457, Step.prime 12479, Step.prime 12503, Step.prime 12527,
  Step.prime 12553, Step.prime 12577, Step.prime 12601, Step.prime 12619,
  Step.prime 12647, Step.prime 12671, Step.prime 12697, Step.prime 12721,
  Step.prime 12743, Step.prime 12763, Step.prime 12791, Step.prime 12809,
  Step.prime 12829, Step.prime 12853
]
private lemma cert_chunk1 : checkChunk 11119 chunk1 12853 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.gap 12860 12889 4289 12867 [(643, 12860, 6), (643, 12860, 13)],
  Step.prime 12889, Step.prime 12917, Step.prime 12941, Step.prime 12967,
  Step.prime 12983, Step.prime 13009, Step.prime 13037, Step.prime 13063,
  Step.gap 13064 13093 4363 13089 [(71, 13064, 61), (139, 13066, 62)],
  Step.prime 13093, Step.prime 13121, Step.prime 13147, Step.prime 13171,
  Step.prime 13187,
  Step.gap 13188 13217 6607 13214 [(109, 13189, 60)],
  Step.prime 13217, Step.prime 13241, Step.prime 13267, Step.prime 13291,
  Step.prime 13313, Step.prime 13339, Step.prime 13367, Step.prime 13381,
  Step.prime 13399, Step.prime 13421, Step.prime 13441, Step.prime 13469,
  Step.prime 13487, Step.prime 13513, Step.prime 13537, Step.prime 13553,
  Step.prime 13577, Step.prime 13597, Step.prime 13619, Step.prime 13633,
  Step.prime 13649, Step.prime 13669, Step.prime 13697, Step.prime 13723,
  Step.prime 13751, Step.prime 13763, Step.prime 13789, Step.prime 13807,
  Step.prime 13831, Step.prime 13859, Step.prime 13883, Step.prime 13907,
  Step.prime 13933,
  Step.gap 13934 13963 6977 13954 [(929, 13935, 7)],
  Step.prime 13963, Step.prime 13967,
  Step.gap 13968 13997 6997 13994 [(229, 13969, 30)],
  Step.prime 13997, Step.prime 14011, Step.prime 14033, Step.prime 14057,
  Step.prime 14083, Step.prime 14107,
  Step.gap 14114 14143 7057 14114 [(941, 14115, 7)],
  Step.prime 14143, Step.prime 14159, Step.prime 14177, Step.prime 14197,
  Step.prime 14221, Step.prime 14249, Step.prime 14251,
  Step.gap 14252 14281 7129 14258 [(4751, 14253, 1)],
  Step.prime 14281, Step.prime 14303, Step.prime 14327, Step.prime 14347,
  Step.prime 14369, Step.prime 14389, Step.prime 14411, Step.prime 14437,
  Step.prime 14461, Step.prime 14489, Step.prime 14503, Step.prime 14519
]
private lemma cert_chunk2 : checkChunk 12853 chunk2 14519 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 14543, Step.prime 14563, Step.prime 14591, Step.prime 14593,
  Step.prime 14621, Step.prime 14639, Step.prime 14657, Step.prime 14683,
  Step.prime 14699, Step.prime 14723, Step.prime 14747, Step.prime 14771,
  Step.prime 14797, Step.prime 14821, Step.prime 14843, Step.prime 14869,
  Step.prime 14897, Step.prime 14923, Step.prime 14951, Step.prime 14969,
  Step.prime 14983,
  Step.gap 14984 15013 7499 14998 [(2141, 14987, 3)],
  Step.prime 15013, Step.prime 15031, Step.prime 15053, Step.prime 15077,
  Step.prime 15101, Step.prime 15121, Step.prime 15149, Step.prime 15173,
  Step.prime 15199, Step.prime 15227, Step.prime 15241, Step.prime 15269,
  Step.prime 15289, Step.prime 15313, Step.prime 15331, Step.prime 15359,
  Step.prime 15383, Step.prime 15401, Step.prime 15427, Step.prime 15451,
  Step.prime 15473, Step.prime 15497, Step.prime 15511, Step.prime 15527,
  Step.prime 15551, Step.prime 15569, Step.prime 15583, Step.prime 15607,
  Step.prime 15629, Step.prime 15649, Step.prime 15671, Step.prime 15683,
  Step.gap 15698 15727 7853 15706 [(5233, 15699, 1)],
  Step.prime 15727, Step.prime 15749, Step.prime 15773, Step.prime 15797,
  Step.prime 15823,
  Step.gap 15830 15859 7919 15838 [(1759, 15831, 4)],
  Step.prime 15859, Step.prime 15887, Step.prime 15913, Step.prime 15937,
  Step.prime 15959, Step.prime 15973, Step.prime 16001, Step.prime 16007,
  Step.prime 16033, Step.prime 16061, Step.prime 16087, Step.prime 16111,
  Step.prime 16139, Step.prime 16141,
  Step.gap 16154 16183 8081 16162 [(359, 16155, 22)],
  Step.prime 16183, Step.prime 16193, Step.prime 16217, Step.prime 16231
]
private lemma cert_chunk3 : checkChunk 14519 chunk3 16231 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 16253, Step.prime 16273, Step.prime 16301, Step.prime 16319,
  Step.prime 16339, Step.prime 16363, Step.prime 16381,
  Step.gap 16382 16411 8191 16382 [(127, 16383, 64)],
  Step.prime 16411, Step.prime 16433, Step.prime 16453, Step.prime 16481,
  Step.prime 16493, Step.prime 16519, Step.prime 16547, Step.prime 16573,
  Step.gap 16574 16603 8297 16594 [(137, 16577, 60)],
  Step.prime 16603, Step.prime 16631, Step.prime 16657, Step.prime 16673,
  Step.prime 16699, Step.prime 16703, Step.prime 16729, Step.prime 16747,
  Step.prime 16763, Step.prime 16787, Step.prime 16811, Step.prime 16831,
  Step.prime 16843, Step.prime 16871, Step.prime 16889, Step.prime 16903,
  Step.prime 16931, Step.prime 16943, Step.prime 16963, Step.prime 16987,
  Step.prime 17011, Step.prime 17033, Step.prime 17053, Step.prime 17077,
  Step.prime 17099, Step.prime 17123, Step.prime 17137, Step.prime 17159,
  Step.prime 17183, Step.prime 17209, Step.prime 17231, Step.prime 17257,
  Step.gap 17262 17291 8641 17282 [(283, 17263, 30)],
  Step.prime 17291, Step.prime 17317, Step.prime 17341, Step.prime 17359,
  Step.prime 17387, Step.prime 17401, Step.prime 17419, Step.prime 17443,
  Step.prime 17471, Step.prime 17497, Step.prime 17519, Step.prime 17539,
  Step.prime 17551, Step.prime 17579, Step.prime 17599, Step.prime 17627,
  Step.gap 17628 17657 8821 17642 [(653, 17631, 13)],
  Step.prime 17657, Step.prime 17683, Step.prime 17707, Step.prime 17729,
  Step.prime 17749, Step.prime 17761, Step.prime 17789, Step.prime 17807,
  Step.prime 17827, Step.prime 17851, Step.prime 17863, Step.prime 17891,
  Step.prime 17911
]
private lemma cert_chunk4 : checkChunk 16231 chunk4 17911 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 17939, Step.prime 17959, Step.prime 17987, Step.prime 18013,
  Step.prime 18041, Step.prime 18061, Step.prime 18089, Step.prime 18097,
  Step.prime 18121, Step.prime 18149, Step.prime 18169, Step.prime 18191,
  Step.prime 18217, Step.prime 18233, Step.prime 18257, Step.prime 18269,
  Step.prime 18289, Step.prime 18313, Step.prime 18341, Step.prime 18367,
  Step.prime 18379, Step.prime 18401, Step.prime 18427, Step.prime 18451,
  Step.prime 18461, Step.prime 18481, Step.prime 18503, Step.prime 18523,
  Step.prime 18541, Step.prime 18553,
  Step.gap 18554 18583 9283 18566 [(1237, 18555, 7)],
  Step.prime 18583, Step.prime 18593, Step.prime 18617, Step.prime 18637,
  Step.prime 18661, Step.prime 18679, Step.prime 18701, Step.prime 18719,
  Step.prime 18743, Step.prime 18757, Step.prime 18773, Step.prime 18797,
  Step.prime 18803,
  Step.gap 18810 18839 9413 18826 [(1447, 18811, 6)],
  Step.prime 18839, Step.prime 18859, Step.prime 18869,
  Step.gap 18870 18899 9439 18878 [(167, 18871, 56)],
  Step.prime 18899, Step.prime 18919, Step.prime 18947, Step.prime 18973,
  Step.prime 19001, Step.prime 19013, Step.prime 19037, Step.prime 19051,
  Step.prime 19079, Step.prime 19087,
  Step.gap 19092 19121 9551 19102 [(313, 19093, 30)],
  Step.prime 19121, Step.prime 19141, Step.prime 19163, Step.prime 19183,
  Step.prime 19211, Step.prime 19237, Step.prime 19259, Step.prime 19273,
  Step.prime 19301, Step.prime 19319, Step.prime 19333,
  Step.gap 19344 19373 9679 19358 [(6449, 19347, 1)],
  Step.prime 19373, Step.prime 19391, Step.prime 19417, Step.prime 19441,
  Step.prime 19469, Step.prime 19489, Step.prime 19507, Step.prime 19531
]
private lemma cert_chunk5 : checkChunk 17911 chunk5 19531 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 19559, Step.prime 19583, Step.prime 19609,
  Step.gap 19632 19661 9817 19634 [(677, 19633, 14)],
  Step.prime 19661, Step.prime 19687, Step.prime 19709, Step.prime 19727,
  Step.prime 19753, Step.prime 19777, Step.prime 19801, Step.prime 19819,
  Step.prime 19843, Step.prime 19867, Step.prime 19891, Step.prime 19919,
  Step.prime 19937, Step.prime 19963, Step.prime 19991, Step.prime 20011,
  Step.prime 20029, Step.prime 20051, Step.prime 20071, Step.prime 20089,
  Step.prime 20117, Step.prime 20143, Step.prime 20161, Step.prime 20183,
  Step.prime 20201, Step.prime 20219, Step.prime 20233, Step.prime 20261,
  Step.prime 20287, Step.prime 20297, Step.prime 20323, Step.prime 20347,
  Step.prime 20369, Step.prime 20393, Step.prime 20411, Step.prime 20431,
  Step.prime 20443,
  Step.gap 20448 20477 6823 20469 [(409, 20450, 16), (409, 20450, 33)],
  Step.prime 20477, Step.prime 20483, Step.prime 20509, Step.prime 20533,
  Step.prime 20551, Step.prime 20563,
  Step.gap 20564 20593 10289 20578 [(457, 20565, 22)],
  Step.prime 20593, Step.prime 20611, Step.prime 20639, Step.prime 20663,
  Step.prime 20681, Step.prime 20707, Step.prime 20731, Step.prime 20759,
  Step.prime 20773, Step.prime 20789, Step.prime 20809,
  Step.gap 20820 20849 5209 20836 [(443, 20821, 11), (443, 20821, 23), (443, 20821, 35)],
  Step.prime 20849, Step.prime 20873, Step.prime 20899, Step.prime 20921,
  Step.prime 20947, Step.prime 20963, Step.prime 20983, Step.prime 21011,
  Step.prime 21031, Step.prime 21059, Step.prime 21067, Step.prime 21089,
  Step.prime 21107, Step.prime 21121, Step.prime 21149, Step.prime 21169,
  Step.prime 21193, Step.prime 21221, Step.prime 21247
]
private lemma cert_chunk6 : checkChunk 19531 chunk6 21247 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 21269, Step.prime 21283,
  Step.gap 21284 21313 10651 21302 [(3041, 21287, 3)],
  Step.prime 21313, Step.prime 21341, Step.prime 21347,
  Step.gap 21348 21377 10687 21374 [(577, 21349, 18)],
  Step.prime 21377, Step.prime 21401, Step.prime 21419, Step.prime 21433,
  Step.gap 21438 21467 10729 21458 [(1949, 21439, 5)],
  Step.prime 21467, Step.prime 21493, Step.prime 21521, Step.prime 21529,
  Step.prime 21557, Step.prime 21577, Step.prime 21601, Step.prime 21617,
  Step.gap 21618 21647 7213 21639 [(1663, 21619, 4), (1663, 21619, 8)],
  Step.prime 21647, Step.prime 21673, Step.prime 21701, Step.prime 21727,
  Step.prime 21751, Step.prime 21773, Step.prime 21799, Step.prime 21821,
  Step.prime 21841, Step.prime 21863, Step.prime 21881, Step.prime 21893,
  Step.prime 21911, Step.prime 21937, Step.prime 21961, Step.prime 21977,
  Step.prime 22003, Step.prime 22031, Step.prime 22051, Step.prime 22079,
  Step.prime 22093, Step.prime 22111, Step.prime 22133, Step.prime 22159,
  Step.prime 22171, Step.prime 22193,
  Step.gap 22200 22229 4441 22205 [(653, 22202, 6), (149, 22201, 59), (149, 22201, 89), (653, 22202, 27)],
  Step.prime 22229, Step.prime 22247, Step.prime 22273, Step.prime 22291,
  Step.prime 22307,
  Step.gap 22314 22343 11161 22322 [(4463, 22315, 2)],
  Step.prime 22343, Step.prime 22369, Step.prime 22397, Step.prime 22409,
  Step.prime 22433, Step.prime 22453, Step.prime 22481, Step.prime 22501,
  Step.prime 22511, Step.prime 22531, Step.prime 22549, Step.prime 22573,
  Step.gap 22584 22613 11299 22598 [(4517, 22585, 2)],
  Step.prime 22613, Step.prime 22639, Step.prime 22651, Step.prime 22679,
  Step.prime 22699, Step.prime 22727, Step.prime 22751, Step.prime 22777,
  Step.prime 22787, Step.prime 22811, Step.prime 22817,
  Step.gap 22824 22853 11423 22846 [(1087, 22827, 10)],
  Step.prime 22853
]
private lemma cert_chunk7 : checkChunk 21247 chunk7 22853 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 22877, Step.prime 22901, Step.prime 22921, Step.prime 22943,
  Step.prime 22963, Step.prime 22973, Step.prime 22993, Step.prime 23021,
  Step.prime 23041, Step.prime 23063, Step.prime 23087, Step.prime 23099,
  Step.prime 23117, Step.prime 23143, Step.prime 23167, Step.prime 23189,
  Step.prime 23209, Step.prime 23227, Step.prime 23251, Step.prime 23279,
  Step.prime 23297, Step.prime 23321, Step.prime 23339, Step.prime 23357,
  Step.prime 23371, Step.prime 23399, Step.prime 23417, Step.prime 23431,
  Step.prime 23459, Step.prime 23473, Step.prime 23497, Step.prime 23509,
  Step.prime 23537, Step.prime 23563, Step.prime 23581, Step.prime 23609,
  Step.prime 23633,
  Step.gap 23634 23663 11831 23662 [(163, 23635, 72)],
  Step.prime 23663, Step.prime 23689,
  Step.gap 23690 23719 7901 23703 [(103, 23690, 76), (103, 23690, 153)],
  Step.prime 23719, Step.prime 23747, Step.prime 23773, Step.prime 23801,
  Step.prime 23827, Step.prime 23833, Step.prime 23857, Step.prime 23879,
  Step.prime 23899, Step.prime 23917, Step.prime 23929, Step.prime 23957,
  Step.prime 23981, Step.prime 24007, Step.prime 24029, Step.prime 24049,
  Step.prime 24077, Step.prime 24103, Step.prime 24121, Step.prime 24137,
  Step.prime 24151, Step.prime 24179, Step.prime 24203, Step.prime 24229,
  Step.prime 24251,
  Step.gap 24252 24281 8093 24279 [(307, 24253, 26), (307, 24253, 52)],
  Step.prime 24281,
  Step.gap 24288 24317 12149 24298 [(227, 24289, 53)],
  Step.prime 24317, Step.prime 24337, Step.prime 24359, Step.prime 24379,
  Step.prime 24407, Step.prime 24421, Step.prime 24443, Step.prime 24469,
  Step.prime 24481, Step.prime 24509, Step.prime 24533
]
private lemma cert_chunk8 : checkChunk 22853 chunk8 24533 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 24551, Step.prime 24571, Step.prime 24593, Step.prime 24611,
  Step.prime 24631, Step.prime 24659, Step.prime 24683, Step.prime 24709,
  Step.prime 24733, Step.prime 24749, Step.prime 24767, Step.prime 24793,
  Step.prime 24821, Step.prime 24847, Step.prime 24859, Step.prime 24877,
  Step.prime 24889, Step.prime 24917, Step.prime 24943, Step.prime 24971,
  Step.prime 24989, Step.prime 25013
]
private lemma cert_chunk9 : checkChunk 24533 chunk9 25000 = true := by
  decide +kernel

private theorem erdos_677_m_9396_to_24999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_hi : m < 25000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm_lo : 9396 ≤ m := by omega
  by_cases hlt0 : m < 11119
  · exact checkChunk_sound chunk0 9396 11119 cert_chunk0
      m n k hk29 hm (by omega) hlt0 hsmooth
  ·
    by_cases hlt1 : m < 12853
    · exact checkChunk_sound chunk1 11119 12853 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 14519
      · exact checkChunk_sound chunk2 12853 14519 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 16231
        · exact checkChunk_sound chunk3 14519 16231 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 17911
          · exact checkChunk_sound chunk4 16231 17911 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 19531
            · exact checkChunk_sound chunk5 17911 19531 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 21247
              · exact checkChunk_sound chunk6 19531 21247 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 22853
                · exact checkChunk_sound chunk7 21247 22853 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 24533
                  · exact checkChunk_sound chunk8 22853 24533 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    exact checkChunk_sound chunk9 24533 25000 cert_chunk9
                      m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H1_Proof.erdos_677_m_9396_to_24999 m n k hk29 hm324 hm_hi hm hsmooth
