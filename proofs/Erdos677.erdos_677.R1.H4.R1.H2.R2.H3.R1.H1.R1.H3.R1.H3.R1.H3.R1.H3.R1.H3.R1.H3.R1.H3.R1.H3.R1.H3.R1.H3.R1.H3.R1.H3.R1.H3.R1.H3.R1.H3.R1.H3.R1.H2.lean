import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [825000, 850000)` for all `29 <= k` using a 1246-step
prime-ladder and multi-witness gap certificate (1032 prime steps, 214 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 465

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 851000) (h : isPrimeFast n = true) :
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
        have hbound : n < (3 + 2 * 465) * (3 + 2 * 465) := by omega
        have hnodiv := noDivFrom_sound n 465 3 h (by omega) hbound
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
    decide (p2 < 851000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 851000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 851000) &&
    isPrimeFast pNext &&
    decide (p1 < 851000) && isPrimeFast p1 &&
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
  Step.prime 825029, Step.prime 825049, Step.prime 825073, Step.prime 825101,
  Step.prime 825109, Step.prime 825131,
  Step.gap 825132 825161 412571 825142 [(275053, 825159, 1)],
  Step.prime 825161,
  Step.gap 825162 825191 412591 825182 [(275059, 825177, 1)],
  Step.prime 825191, Step.prime 825203, Step.prime 825229, Step.prime 825247,
  Step.prime 825259, Step.prime 825287, Step.prime 825301, Step.prime 825329,
  Step.prime 825353, Step.prime 825361, Step.prime 825389, Step.prime 825413,
  Step.prime 825439, Step.prime 825467, Step.prime 825491, Step.prime 825509,
  Step.prime 825533, Step.prime 825553, Step.prime 825577, Step.prime 825593,
  Step.prime 825613, Step.prime 825637, Step.prime 825661, Step.prime 825689,
  Step.prime 825709, Step.prime 825733, Step.prime 825749, Step.prime 825763,
  Step.prime 825791,
  Step.gap 825792 825821 412903 825806 [(275269, 825807, 1)],
  Step.prime 825821, Step.prime 825829, Step.prime 825857, Step.prime 825883,
  Step.prime 825889,
  Step.gap 825890 825919 412949 825898 [(275299, 825897, 1)],
  Step.prime 825919, Step.prime 825947, Step.prime 825971, Step.prime 825997,
  Step.prime 826019, Step.prime 826039, Step.prime 826061, Step.prime 826087,
  Step.prime 826097,
  Step.gap 826100 826129 413053 826106 [(275371, 826113, 1)],
  Step.prime 826129, Step.prime 826153, Step.prime 826171, Step.prime 826193,
  Step.prime 826211,
  Step.gap 826235 826271 165247 826235 [(9497, 826239, 17), (9497, 826239, 34), (9497, 826239, 52), (9497, 826239, 69)],
  Step.gap 826242 826271 413129 826258 [(275419, 826257, 1)],
  Step.prime 826271, Step.prime 826289, Step.prime 826313, Step.prime 826339,
  Step.prime 826363, Step.prime 826391, Step.prime 826411,
  Step.gap 826424 826453 165287 826435 [(118061, 826427, 1), (118061, 826427, 2), (118061, 826427, 4), (118061, 826427, 5)],
  Step.prime 826453, Step.prime 826477, Step.prime 826499,
  Step.gap 826512 826541 413263 826526 [(48619, 826523, 8)],
  Step.prime 826541, Step.prime 826561, Step.prime 826583, Step.prime 826607,
  Step.prime 826621,
  Step.gap 826634 826663 275549 826647 [(75149, 826639, 3), (75149, 826639, 7)],
  Step.prime 826663, Step.prime 826681, Step.prime 826699, Step.prime 826723
]

private lemma cert_chunk0 : checkChunk 825000 chunk0 826723 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 826729, Step.prime 826753, Step.prime 826759, Step.prime 826783,
  Step.prime 826811, Step.prime 826831, Step.prime 826849, Step.prime 826867,
  Step.prime 826883, Step.prime 826907, Step.prime 826927, Step.prime 826939,
  Step.prime 826967, Step.prime 826979, Step.prime 826997, Step.prime 827023,
  Step.prime 827041, Step.prime 827063, Step.prime 827087,
  Step.gap 827100 827129 413557 827114 [(26681, 827111, 15)],
  Step.prime 827129, Step.prime 827147, Step.prime 827161,
  Step.gap 827184 827213 275729 827187 [(165437, 827185, 1), (165437, 827185, 3)],
  Step.prime 827213, Step.prime 827231, Step.prime 827251, Step.prime 827269,
  Step.prime 827293, Step.prime 827311, Step.prime 827327, Step.prime 827347,
  Step.prime 827369, Step.prime 827389, Step.prime 827417, Step.prime 827443,
  Step.prime 827461, Step.prime 827473, Step.prime 827501, Step.prime 827521,
  Step.prime 827549,
  Step.gap 827552 827581 413783 827566 [(165511, 827555, 2)],
  Step.prime 827581, Step.prime 827599,
  Step.gap 827604 827633 413807 827614 [(165523, 827615, 2)],
  Step.prime 827633, Step.prime 827639,
  Step.gap 827648 827677 413827 827654 [(165533, 827665, 2)],
  Step.prime 827677, Step.prime 827699, Step.prime 827719, Step.prime 827741,
  Step.prime 827767, Step.prime 827791, Step.prime 827809, Step.prime 827837,
  Step.prime 827857, Step.prime 827873, Step.prime 827899, Step.prime 827927,
  Step.prime 827941, Step.prime 827969, Step.prime 827989, Step.prime 828013,
  Step.prime 828029, Step.prime 828043, Step.prime 828071,
  Step.gap 828072 828101 414049 828098 [(165617, 828085, 2)],
  Step.prime 828101, Step.prime 828127, Step.prime 828133,
  Step.gap 828140 828169 414077 828154 [(276049, 828147, 1)],
  Step.prime 828169,
  Step.gap 828170 828199 414097 828194 [(75289, 828179, 5)],
  Step.prime 828199, Step.prime 828221, Step.prime 828239,
  Step.gap 828248 828277 414131 828262 [(276083, 828249, 1)],
  Step.prime 828277,
  Step.gap 828304 828349 51769 828304 [(8719, 828305, 5), (8719, 828305, 11), (8719, 828305, 17), (8719, 828305, 23), (8719, 828305, 29), (8719, 828305, 35), (8719, 828305, 41), (8719, 828305, 47), (8719, 828305, 53), (8719, 828305, 59), (8719, 828305, 65), (8719, 828305, 71), (8719, 828305, 77), (8719, 828305, 83), (8719, 828305, 89)],
  Step.gap 828318 828349 138053 828318 [(9521, 828327, 14), (4021, 828326, 68), (9521, 828327, 43), (4021, 828326, 137), (9521, 828327, 72)],
  Step.gap 828320 828349 276113 828339 [(165667, 828335, 1), (165667, 828335, 3)],
  Step.prime 828349, Step.prime 828371
]

private lemma cert_chunk1 : checkChunk 826723 chunk1 828371 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 828397, Step.prime 828409, Step.prime 828431, Step.prime 828449,
  Step.gap 828474 828517 138079 828474 [(1069, 828475, 129), (1069, 828475, 258), (1069, 828475, 387), (1069, 828475, 516), (1069, 828475, 645)],
  Step.gap 828488 828517 103561 828488 [(12553, 828498, 8), (12553, 828498, 16), (12553, 828498, 24), (4789, 828497, 86), (12553, 828498, 41), (12553, 828498, 49), (12553, 828498, 57)],
  Step.prime 828517, Step.prime 828523, Step.prime 828547, Step.prime 828557,
  Step.prime 828577, Step.prime 828601,
  Step.gap 828608 828637 414313 828626 [(276209, 828627, 1)],
  Step.prime 828637, Step.prime 828649, Step.prime 828677, Step.prime 828703,
  Step.prime 828731, Step.prime 828757,
  Step.gap 828758 828787 414389 828778 [(276257, 828771, 1)],
  Step.prime 828787, Step.prime 828811, Step.prime 828833, Step.prime 828859,
  Step.prime 828881, Step.prime 828901, Step.prime 828923, Step.prime 828941,
  Step.prime 828967, Step.prime 828977, Step.prime 829001, Step.prime 829013,
  Step.gap 829028 829057 414521 829042 [(276347, 829041, 1)],
  Step.prime 829057, Step.prime 829069, Step.prime 829097, Step.prime 829123,
  Step.prime 829151, Step.prime 829177, Step.prime 829193, Step.prime 829211,
  Step.prime 829237, Step.prime 829249, Step.prime 829273, Step.prime 829289,
  Step.gap 829290 829319 414653 829306 [(276439, 829317, 1)],
  Step.prime 829319,
  Step.gap 829320 829349 276449 829347 [(207331, 829324, 1), (207331, 829324, 2)],
  Step.prime 829349,
  Step.gap 829370 829399 207343 829372 [(92153, 829377, 2), (92153, 829377, 4), (92153, 829377, 6)],
  Step.prime 829399,
  Step.gap 829424 829453 69119 829428 [(51839, 829424, 1), (51839, 829424, 2), (19289, 829427, 10), (51839, 829424, 5), (51839, 829424, 6), (19289, 829427, 21), (51839, 829424, 9), (51839, 829424, 10), (19289, 829427, 32), (51839, 829424, 13), (51839, 829424, 14)],
  Step.prime 829453, Step.prime 829469,
  Step.gap 829472 829501 414737 829474 [(276499, 829497, 1)],
  Step.prime 829501, Step.prime 829519, Step.prime 829547, Step.prime 829561,
  Step.gap 829572 829601 414793 829586 [(276527, 829581, 1)],
  Step.prime 829601, Step.prime 829627, Step.prime 829643, Step.prime 829657,
  Step.gap 829658 829687 414833 829666 [(276557, 829671, 1)],
  Step.prime 829687, Step.prime 829709, Step.prime 829733, Step.prime 829757,
  Step.gap 829760 829789 414893 829786 [(276593, 829779, 1)],
  Step.prime 829789, Step.prime 829813, Step.prime 829841, Step.prime 829867,
  Step.prime 829883,
  Step.gap 829911 829949 276637 829911 [(457, 829912, 605), (457, 829912, 1210)],
  Step.gap 829920 829949 207481 829924 [(138323, 829938, 1), (63841, 829933, 6), (138323, 829938, 4)],
  Step.prime 829949, Step.prime 829967, Step.prime 829993, Step.prime 830017,
  Step.prime 830041, Step.prime 830051,
  Step.gap 830070 830099 415039 830078 [(33203, 830075, 12)]
]

private lemma cert_chunk2 : checkChunk 828371 chunk2 830070 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 830099, Step.prime 830117, Step.prime 830143, Step.prime 830153,
  Step.prime 830177, Step.prime 830191,
  Step.gap 830204 830233 415109 830218 [(276739, 830217, 1)],
  Step.prime 830233, Step.prime 830257, Step.prime 830279, Step.prime 830293,
  Step.prime 830311, Step.prime 830339, Step.prime 830363, Step.prime 830387,
  Step.prime 830413, Step.prime 830441, Step.prime 830449, Step.prime 830477,
  Step.prime 830503, Step.prime 830513,
  Step.gap 830520 830549 415271 830542 [(276847, 830541, 1)],
  Step.prime 830549, Step.prime 830567, Step.prime 830591, Step.prime 830617,
  Step.prime 830639, Step.prime 830657, Step.prime 830677, Step.prime 830693,
  Step.prime 830719, Step.prime 830743,
  Step.gap 830748 830777 415381 830762 [(276919, 830757, 1)],
  Step.prime 830777, Step.prime 830801, Step.prime 830827, Step.prime 830849,
  Step.prime 830873, Step.prime 830899, Step.prime 830923, Step.prime 830939,
  Step.prime 830957, Step.prime 830981, Step.prime 830989,
  Step.gap 830994 831023 415507 831014 [(277003, 831009, 1)],
  Step.prime 831023, Step.prime 831043, Step.prime 831071, Step.prime 831091,
  Step.prime 831109,
  Step.gap 831110 831139 415567 831134 [(92347, 831123, 4)],
  Step.prime 831139, Step.prime 831167, Step.prime 831191, Step.prime 831217,
  Step.prime 831239, Step.prime 831253,
  Step.gap 831258 831287 415631 831262 [(277087, 831261, 1)],
  Step.prime 831287, Step.prime 831301, Step.prime 831329,
  Step.gap 831332 831361 415673 831346 [(75577, 831347, 5)],
  Step.prime 831361, Step.prime 831373,
  Step.gap 831378 831407 415697 831394 [(92377, 831393, 4)],
  Step.prime 831407, Step.prime 831433, Step.prime 831461,
  Step.gap 831474 831503 277163 831489 [(207869, 831476, 1), (207869, 831476, 2)],
  Step.prime 831503, Step.prime 831529, Step.prime 831553, Step.prime 831559,
  Step.prime 831587, Step.prime 831599, Step.prime 831619, Step.prime 831647,
  Step.prime 831661, Step.prime 831683, Step.prime 831709, Step.prime 831731,
  Step.prime 831757, Step.prime 831781, Step.prime 831799
]

private lemma cert_chunk3 : checkChunk 830070 chunk3 831799 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 831821, Step.prime 831847, Step.prime 831863, Step.prime 831889,
  Step.prime 831917,
  Step.gap 831938 831967 415969 831938 [(4139, 831939, 100)],
  Step.prime 831967, Step.prime 831983, Step.prime 832003,
  Step.gap 832030 832063 83203 832030 [(2879, 832031, 28), (2879, 832031, 57), (2879, 832031, 86), (2879, 832031, 115), (2879, 832031, 144), (2879, 832031, 173), (2879, 832031, 202), (2879, 832031, 231), (2879, 832031, 260)],
  Step.gap 832034 832063 416023 832046 [(166409, 832045, 2)],
  Step.prime 832063, Step.prime 832081, Step.prime 832109, Step.prime 832129,
  Step.prime 832157, Step.prime 832159,
  Step.gap 832160 832189 416089 832178 [(75653, 832183, 5)],
  Step.prime 832189, Step.prime 832217,
  Step.gap 832224 832253 277411 832233 [(208057, 832228, 1), (208057, 832228, 2)],
  Step.prime 832253,
  Step.gap 832262 832291 277427 832281 [(208067, 832268, 1), (208067, 832268, 2)],
  Step.prime 832291, Step.prime 832309, Step.prime 832331, Step.prime 832339,
  Step.prime 832367, Step.prime 832379, Step.prime 832399, Step.prime 832427,
  Step.prime 832451, Step.prime 832477, Step.prime 832499, Step.prime 832519,
  Step.gap 832547 832583 69379 832548 [(2677, 832547, 25), (2677, 832547, 51), (2677, 832547, 77), (2677, 832547, 103), (2677, 832547, 129), (2677, 832547, 155), (2677, 832547, 181), (2677, 832547, 207), (2677, 832547, 233), (2677, 832547, 259), (2677, 832547, 285)],
  Step.gap 832554 832583 416281 832562 [(92507, 832563, 4)],
  Step.prime 832583, Step.prime 832607, Step.prime 832633, Step.prime 832639,
  Step.gap 832644 832673 416333 832666 [(277549, 832647, 1)],
  Step.prime 832673, Step.prime 832693, Step.prime 832721, Step.prime 832747,
  Step.prime 832771, Step.prime 832787, Step.prime 832801,
  Step.gap 832808 832837 416413 832826 [(277603, 832809, 1)],
  Step.prime 832837, Step.prime 832861, Step.prime 832889, Step.prime 832913,
  Step.prime 832933, Step.prime 832957, Step.prime 832973, Step.prime 832987,
  Step.prime 833009, Step.prime 833033, Step.prime 833057,
  Step.gap 833070 833099 416543 833086 [(277691, 833073, 1)],
  Step.prime 833099, Step.prime 833117,
  Step.gap 833142 833171 416573 833146 [(4603, 833143, 90)],
  Step.prime 833171, Step.prime 833197, Step.prime 833219,
  Step.gap 833222 833251 416623 833246 [(277747, 833241, 1)],
  Step.prime 833251, Step.prime 833269, Step.prime 833293, Step.prime 833309,
  Step.gap 833318 833347 416659 833318 [(166667, 833335, 2)],
  Step.prime 833347, Step.prime 833363, Step.prime 833389,
  Step.gap 833400 833429 83341 833410 [(64109, 833417, 1), (64109, 833417, 2), (64109, 833417, 3), (64109, 833417, 5), (64109, 833417, 6), (64109, 833417, 7), (64109, 833417, 9), (64109, 833417, 10), (64109, 833417, 11)],
  Step.prime 833429, Step.prime 833453, Step.prime 833479, Step.prime 833491,
  Step.prime 833509, Step.prime 833537
]

private lemma cert_chunk4 : checkChunk 831799 chunk4 833537 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 833563,
  Step.gap 833564 833593 277859 833577 [(208393, 833572, 1), (208393, 833572, 2)],
  Step.prime 833593, Step.prime 833617, Step.prime 833633, Step.prime 833659,
  Step.prime 833669, Step.prime 833689, Step.prime 833717, Step.prime 833737,
  Step.prime 833759, Step.prime 833783, Step.prime 833801, Step.prime 833821,
  Step.prime 833843, Step.prime 833857, Step.prime 833873, Step.prime 833897,
  Step.prime 833923, Step.prime 833947,
  Step.gap 833948 833977 208493 833972 [(64151, 833963, 3), (64151, 833963, 6), (64151, 833963, 9)],
  Step.prime 833977, Step.prime 833999, Step.prime 834023,
  Step.gap 834030 834059 417023 834046 [(278017, 834051, 1)],
  Step.prime 834059,
  Step.gap 834078 834107 278029 834087 [(23831, 834085, 11), (23831, 834085, 23)],
  Step.prime 834107, Step.prime 834133, Step.prime 834151,
  Step.gap 834152 834181 417089 834178 [(278051, 834153, 1)],
  Step.prime 834181, Step.prime 834199, Step.prime 834221,
  Step.gap 834228 834257 417119 834238 [(166849, 834245, 2)],
  Step.prime 834257, Step.prime 834283, Step.prime 834311,
  Step.gap 834312 834341 417169 834338 [(278111, 834333, 1)],
  Step.prime 834341, Step.prime 834367,
  Step.gap 834393 834433 39733 834393 [(2243, 834396, 17), (2243, 834396, 35), (2243, 834396, 53), (2243, 834396, 70), (2243, 834396, 88), (2243, 834396, 106), (1531, 834395, 181), (2243, 834396, 141), (2243, 834396, 159), (2243, 834396, 177), (2243, 834396, 194), (2243, 834396, 212), (2243, 834396, 230), (1531, 834395, 363), (2243, 834396, 265), (2243, 834396, 283), (2243, 834396, 301), (2243, 834396, 318), (2243, 834396, 336), (2243, 834396, 354)],
  Step.gap 834404 834433 417203 834406 [(17029, 834421, 24)],
  Step.prime 834433, Step.prime 834439,
  Step.gap 834440 834469 417227 834454 [(278149, 834447, 1)],
  Step.prime 834469, Step.prime 834497, Step.prime 834523, Step.prime 834527,
  Step.gap 834540 834569 417271 834542 [(166909, 834545, 2)],
  Step.prime 834569, Step.prime 834593, Step.prime 834611, Step.prime 834629,
  Step.prime 834653, Step.prime 834671,
  Step.gap 834674 834703 417337 834674 [(278233, 834699, 1)],
  Step.prime 834703, Step.prime 834721,
  Step.gap 834732 834761 417371 834742 [(166949, 834745, 2)],
  Step.prime 834761, Step.prime 834787, Step.prime 834811, Step.prime 834829,
  Step.prime 834857, Step.prime 834859,
  Step.gap 834864 834893 417437 834874 [(166973, 834865, 2)],
  Step.prime 834893, Step.prime 834913, Step.prime 834941, Step.prime 834961,
  Step.prime 834983, Step.prime 835001, Step.prime 835019, Step.prime 835039,
  Step.gap 835064 835097 104383 835064 [(1993, 835067, 52), (1993, 835067, 104), (1993, 835067, 157), (1993, 835067, 209), (1993, 835067, 261), (1993, 835067, 314), (1993, 835067, 366)],
  Step.gap 835068 835097 417541 835082 [(278363, 835089, 1)],
  Step.prime 835097, Step.prime 835123, Step.prime 835141,
  Step.gap 835166 835207 417583 835166 [(8269, 835169, 50)],
  Step.gap 835178 835207 278393 835179 [(167039, 835195, 1), (167039, 835195, 3)],
  Step.prime 835207
]

private lemma cert_chunk5 : checkChunk 833537 chunk5 835207 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 835217,
  Step.gap 835220 835249 417623 835246 [(278413, 835239, 1)],
  Step.prime 835249, Step.prime 835271,
  Step.gap 835284 835313 417649 835298 [(43963, 835297, 9)],
  Step.prime 835313, Step.prime 835327,
  Step.gap 835340 835369 417671 835342 [(167071, 835355, 2)],
  Step.prime 835369, Step.prime 835391, Step.prime 835399, Step.prime 835427,
  Step.prime 835453, Step.prime 835469, Step.prime 835489, Step.prime 835511,
  Step.prime 835531, Step.prime 835559,
  Step.gap 835562 835591 417793 835586 [(167117, 835585, 2)],
  Step.prime 835591, Step.prime 835609, Step.prime 835633, Step.prime 835661,
  Step.prime 835687,
  Step.gap 835688 835717 278563 835689 [(208927, 835708, 1), (208927, 835708, 2)],
  Step.prime 835717, Step.prime 835739, Step.prime 835759,
  Step.gap 835760 835789 417883 835766 [(278591, 835773, 1)],
  Step.prime 835789, Step.prime 835817, Step.prime 835841, Step.prime 835859,
  Step.gap 835868 835897 417941 835882 [(278627, 835881, 1)],
  Step.prime 835897, Step.prime 835909, Step.prime 835937, Step.prime 835957,
  Step.prime 835979, Step.prime 835997,
  Step.gap 836018 836047 418009 836018 [(4889, 836019, 85)],
  Step.prime 836047, Step.prime 836071,
  Step.gap 836078 836107 418043 836086 [(92899, 836091, 4)],
  Step.prime 836107, Step.prime 836131, Step.prime 836159, Step.prime 836183,
  Step.prime 836203, Step.prime 836219, Step.prime 836243, Step.prime 836267,
  Step.prime 836291, Step.prime 836317, Step.prime 836327, Step.prime 836351,
  Step.prime 836377, Step.prime 836387, Step.prime 836413,
  Step.gap 836420 836449 418219 836438 [(278813, 836439, 1)],
  Step.prime 836449, Step.prime 836477, Step.prime 836501, Step.prime 836509,
  Step.gap 836536 836567 139423 836538 [(6151, 836536, 22), (6151, 836536, 45), (281, 836537, 1488), (6151, 836536, 90), (6151, 836536, 113)],
  Step.gap 836538 836567 418279 836558 [(278849, 836547, 1)],
  Step.prime 836567, Step.prime 836573,
  Step.gap 836580 836609 278867 836601 [(209147, 836588, 1), (209147, 836588, 2)],
  Step.prime 836609, Step.prime 836623,
  Step.gap 836628 836657 418321 836642 [(278881, 836643, 1)],
  Step.prime 836657, Step.prime 836683, Step.prime 836707, Step.prime 836729,
  Step.prime 836753, Step.prime 836761, Step.prime 836789, Step.prime 836807,
  Step.prime 836833, Step.prime 836861, Step.prime 836881,
  Step.gap 836888 836917 418447 836894 [(167381, 836905, 2)]
]

private lemma cert_chunk6 : checkChunk 835207 chunk6 836888 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 836917, Step.prime 836939, Step.prime 836951, Step.prime 836971,
  Step.gap 836988 837017 209249 836996 [(39857, 836997, 5), (39857, 836997, 10), (39857, 836997, 15)],
  Step.prime 837017, Step.prime 837043, Step.prime 837071, Step.prime 837079,
  Step.prime 837107, Step.prime 837113, Step.prime 837139, Step.prime 837157,
  Step.gap 837162 837191 167437 837185 [(38053, 837166, 4), (38053, 837166, 8), (38053, 837166, 13), (38053, 837166, 17)],
  Step.prime 837191, Step.prime 837203,
  Step.gap 837222 837257 139537 837222 [(7681, 837229, 18), (7681, 837229, 36), (7681, 837229, 54), (7681, 837229, 72), (7681, 837229, 90)],
  Step.gap 837228 837257 209311 837244 [(167449, 837245, 1), (167449, 837245, 2), (167449, 837245, 3)],
  Step.prime 837257, Step.prime 837283, Step.prime 837307, Step.prime 837313,
  Step.gap 837330 837359 418667 837334 [(27011, 837341, 15)],
  Step.prime 837359, Step.prime 837379,
  Step.gap 837380 837409 418699 837398 [(279131, 837393, 1)],
  Step.prime 837409, Step.prime 837413, Step.prime 837439, Step.prime 837467,
  Step.gap 837468 837497 418739 837478 [(93053, 837477, 4)],
  Step.prime 837497, Step.prime 837521, Step.prime 837533,
  Step.gap 837554 837583 279187 837561 [(20939, 837560, 13), (20939, 837560, 26)],
  Step.prime 837583, Step.prime 837611, Step.prime 837631, Step.prime 837659,
  Step.prime 837679,
  Step.gap 837692 837721 418849 837698 [(119671, 837697, 3)],
  Step.prime 837721, Step.prime 837737,
  Step.gap 837744 837773 418883 837766 [(93083, 837747, 4)],
  Step.prime 837773, Step.prime 837797, Step.prime 837817, Step.prime 837833,
  Step.prime 837853,
  Step.gap 837858 837887 418939 837878 [(93097, 837873, 4)],
  Step.prime 837887,
  Step.gap 837894 837923 209477 837908 [(119701, 837907, 1), (119701, 837907, 3), (119701, 837907, 5)],
  Step.prime 837923, Step.prime 837943,
  Step.gap 837950 837979 418981 837962 [(279317, 837951, 1)],
  Step.prime 837979, Step.prime 838003, Step.prime 838021, Step.prime 838043,
  Step.prime 838069, Step.prime 838093, Step.prime 838099,
  Step.gap 838104 838133 419059 838118 [(167623, 838115, 2)],
  Step.prime 838133, Step.prime 838157, Step.prime 838171, Step.prime 838193,
  Step.prime 838207,
  Step.gap 838218 838247 279407 838221 [(119747, 838229, 2), (119747, 838229, 4)],
  Step.prime 838247, Step.prime 838249,
  Step.gap 838277 838349 76207 838277 [(6653, 838278, 11), (6653, 838278, 22), (6653, 838278, 34), (6653, 838278, 45), (6653, 838278, 57), (6653, 838278, 68), (6653, 838278, 80), (6653, 838278, 91), (6653, 838278, 103), (6653, 838278, 114)],
  Step.gap 838305 838349 59879 838306 [(1433, 838305, 41), (1433, 838305, 83), (1433, 838305, 125), (1433, 838305, 167), (1433, 838305, 208), (1433, 838305, 250), (1433, 838305, 292), (1433, 838305, 334), (1433, 838305, 376), (1433, 838305, 417), (1433, 838305, 459), (1433, 838305, 501), (1433, 838305, 543)],
  Step.gap 838320 838349 419161 838322 [(279443, 838329, 1)],
  Step.prime 838349, Step.prime 838367, Step.prime 838393, Step.prime 838421,
  Step.prime 838447, Step.prime 838471, Step.prime 838483,
  Step.gap 838488 838517 419249 838498 [(44131, 838489, 9)],
  Step.prime 838517,
  Step.gap 838518 838547 419261 838522 [(279511, 838533, 1)]
]

private lemma cert_chunk7 : checkChunk 836888 chunk7 838518 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 838547, Step.prime 838571, Step.prime 838597, Step.prime 838613,
  Step.prime 838633, Step.prime 838657, Step.prime 838667, Step.prime 838693,
  Step.prime 838711,
  Step.gap 838722 838751 279577 838731 [(167747, 838735, 1), (167747, 838735, 3)],
  Step.prime 838751, Step.prime 838777, Step.prime 838781, Step.prime 838807,
  Step.prime 838813, Step.prime 838837, Step.prime 838853,
  Step.gap 838860 838889 209719 838876 [(139813, 838878, 1), (119839, 838873, 3), (139813, 838878, 4)],
  Step.prime 838889, Step.prime 838913, Step.prime 838939, Step.prime 838963,
  Step.prime 838991, Step.prime 839009, Step.prime 839029, Step.prime 839051,
  Step.prime 839071, Step.prime 839087,
  Step.gap 839088 839117 419557 839114 [(76283, 839113, 5)],
  Step.prime 839117, Step.prime 839131,
  Step.gap 839132 839161 419579 839158 [(93239, 839151, 4)],
  Step.prime 839161,
  Step.gap 839174 839203 419591 839182 [(76289, 839179, 5)],
  Step.prime 839203, Step.prime 839227,
  Step.gap 839232 839261 419623 839246 [(279751, 839253, 1)],
  Step.prime 839261, Step.prime 839269,
  Step.gap 839274 839303 279761 839283 [(209821, 839284, 1), (209821, 839284, 2)],
  Step.prime 839303, Step.prime 839327, Step.prime 839353, Step.prime 839381,
  Step.gap 839384 839413 419701 839402 [(167879, 839395, 2)],
  Step.prime 839413, Step.prime 839441, Step.prime 839459, Step.prime 839483,
  Step.prime 839497, Step.prime 839519, Step.prime 839539, Step.prime 839563,
  Step.gap 839570 839599 419791 839582 [(279863, 839589, 1)],
  Step.prime 839599, Step.prime 839621, Step.prime 839633, Step.prime 839653,
  Step.prime 839669, Step.prime 839693,
  Step.gap 839694 839723 209929 839716 [(32297, 839722, 6), (17137, 839713, 24), (32297, 839722, 19)],
  Step.prime 839723, Step.prime 839731,
  Step.gap 839738 839767 419873 839746 [(279919, 839757, 1)],
  Step.prime 839767, Step.prime 839791, Step.prime 839809, Step.prime 839837,
  Step.gap 839844 839873 419933 839866 [(279949, 839847, 1)],
  Step.prime 839873, Step.prime 839899, Step.prime 839921,
  Step.gap 839928 839957 279977 839931 [(209987, 839948, 1), (209987, 839948, 2)],
  Step.prime 839957, Step.prime 839981, Step.prime 839999, Step.prime 840023,
  Step.gap 840024 840053 280013 840039 [(210011, 840044, 1), (210011, 840044, 2)],
  Step.prime 840053, Step.prime 840067, Step.prime 840083, Step.prime 840109,
  Step.prime 840137, Step.prime 840163
]

private lemma cert_chunk8 : checkChunk 838518 chunk8 840163 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 840187, Step.prime 840197, Step.prime 840223, Step.prime 840241,
  Step.prime 840269, Step.prime 840289, Step.prime 840299, Step.prime 840319,
  Step.prime 840347, Step.prime 840353,
  Step.gap 840379 840439 420191 840382 [(27109, 840379, 15)],
  Step.gap 840406 840439 60029 840406 [(17881, 840407, 3), (17881, 840407, 6), (17881, 840407, 10), (17881, 840407, 13), (17881, 840407, 16), (17881, 840407, 20), (17881, 840407, 23), (17881, 840407, 26), (17881, 840407, 30), (17881, 840407, 33), (17881, 840407, 36), (17881, 840407, 40), (17881, 840407, 43)],
  Step.gap 840410 840439 280139 840417 [(168083, 840415, 1), (168083, 840415, 3)],
  Step.prime 840439, Step.prime 840467, Step.prime 840491,
  Step.gap 840494 840523 420253 840506 [(9661, 840507, 43)],
  Step.prime 840523, Step.prime 840547, Step.prime 840571, Step.prime 840589,
  Step.prime 840611,
  Step.gap 840614 840643 420319 840638 [(280207, 840621, 1)],
  Step.prime 840643, Step.prime 840661, Step.prime 840683, Step.prime 840709,
  Step.prime 840733, Step.prime 840761, Step.prime 840767,
  Step.gap 840788 840817 420397 840794 [(56053, 840795, 7)],
  Step.prime 840817, Step.prime 840841, Step.prime 840863,
  Step.gap 840878 840907 420439 840878 [(280297, 840891, 1)],
  Step.prime 840907, Step.prime 840929, Step.prime 840943, Step.prime 840967,
  Step.prime 840991, Step.prime 841019, Step.prime 841021,
  Step.gap 841034 841063 420521 841042 [(19559, 841037, 21)],
  Step.prime 841063, Step.prime 841091, Step.prime 841103,
  Step.gap 841118 841147 280373 841119 [(210283, 841132, 1), (210283, 841132, 2)],
  Step.prime 841147, Step.prime 841157,
  Step.gap 841160 841189 420593 841186 [(120167, 841169, 3)],
  Step.prime 841189, Step.prime 841213, Step.prime 841241, Step.prime 841259,
  Step.prime 841283, Step.prime 841307, Step.prime 841333, Step.prime 841349,
  Step.prime 841369, Step.prime 841397, Step.prime 841411, Step.prime 841427,
  Step.prime 841447, Step.prime 841459,
  Step.gap 841486 841541 420743 841486 [(2741, 841487, 153)],
  Step.gap 841512 841541 420757 841514 [(56101, 841515, 7)],
  Step.prime 841541, Step.prime 841559, Step.prime 841573, Step.prime 841601,
  Step.gap 841608 841637 420811 841622 [(280541, 841623, 1)],
  Step.prime 841637, Step.prime 841663, Step.prime 841691, Step.prime 841697,
  Step.gap 841698 841727 420859 841718 [(93523, 841707, 4)],
  Step.prime 841727, Step.prime 841751,
  Step.gap 841764 841793 280591 841773 [(168353, 841765, 1), (168353, 841765, 3)],
  Step.prime 841793, Step.prime 841801,
  Step.gap 841820 841849 280607 841821 [(16189, 841828, 17), (16189, 841828, 34)],
  Step.prime 841849, Step.prime 841873
]

private lemma cert_chunk9 : checkChunk 840163 chunk9 841873 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 841889, Step.prime 841913, Step.prime 841933,
  Step.gap 841950 841979 420977 841954 [(168391, 841955, 2)],
  Step.prime 841979, Step.prime 842003, Step.prime 842021, Step.prime 842047,
  Step.prime 842071, Step.prime 842089, Step.prime 842113, Step.prime 842141,
  Step.prime 842167, Step.prime 842183, Step.prime 842209,
  Step.gap 842220 842249 210557 842228 [(120319, 842233, 1), (120319, 842233, 3), (120319, 842233, 5)],
  Step.prime 842249, Step.prime 842267, Step.prime 842293, Step.prime 842321,
  Step.prime 842341, Step.prime 842353, Step.prime 842371, Step.prime 842399,
  Step.prime 842423, Step.prime 842449, Step.prime 842477, Step.prime 842497,
  Step.prime 842521, Step.prime 842531, Step.prime 842551,
  Step.gap 842552 842581 421279 842558 [(280859, 842577, 1)],
  Step.prime 842581, Step.prime 842599, Step.prime 842627,
  Step.gap 842628 842657 280883 842649 [(210659, 842636, 1), (210659, 842636, 2)],
  Step.prime 842657,
  Step.gap 842672 842701 421339 842678 [(120383, 842681, 3)],
  Step.prime 842701, Step.prime 842729, Step.prime 842747, Step.prime 842771,
  Step.prime 842791, Step.prime 842819,
  Step.gap 842828 842857 421423 842846 [(280949, 842847, 1)],
  Step.prime 842857, Step.prime 842879, Step.prime 842887,
  Step.gap 842894 842923 421453 842906 [(280967, 842901, 1)],
  Step.prime 842923, Step.prime 842951, Step.prime 842977, Step.prime 842993,
  Step.gap 843014 843043 120431 843017 [(36653, 843019, 3), (36653, 843019, 6), (36653, 843019, 9), (36653, 843019, 13), (36653, 843019, 16), (36653, 843019, 19)],
  Step.prime 843043, Step.prime 843067, Step.prime 843091, Step.prime 843113,
  Step.prime 843137,
  Step.gap 843144 843173 281053 843159 [(168631, 843155, 1), (168631, 843155, 3)],
  Step.prime 843173, Step.prime 843181, Step.prime 843209, Step.prime 843229,
  Step.prime 843257,
  Step.gap 843260 843289 421643 843286 [(44383, 843277, 9)],
  Step.prime 843289, Step.prime 843307, Step.prime 843331, Step.prime 843347,
  Step.prime 843371, Step.prime 843397,
  Step.gap 843414 843443 421711 843422 [(49613, 843421, 8)],
  Step.prime 843443, Step.prime 843461, Step.prime 843487, Step.prime 843503,
  Step.prime 843527, Step.prime 843553, Step.prime 843559, Step.prime 843587,
  Step.prime 843613, Step.prime 843629, Step.prime 843649
]

private lemma cert_chunk10 : checkChunk 841873 chunk10 843649 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 843677, Step.prime 843701,
  Step.gap 843708 843737 281243 843729 [(210929, 843716, 1), (210929, 843716, 2)],
  Step.prime 843737, Step.prime 843763, Step.prime 843781, Step.prime 843797,
  Step.prime 843823, Step.prime 843841,
  Step.gap 843852 843881 210967 843868 [(120551, 843857, 1), (120551, 843857, 3), (120551, 843857, 5)],
  Step.prime 843881, Step.prime 843907, Step.prime 843911,
  Step.gap 843937 844001 42197 843940 [(1499, 843937, 28), (1499, 843937, 56), (1499, 843937, 84), (1499, 843937, 112), (1499, 843937, 140), (1499, 843937, 168), (739, 843938, 399), (1499, 843937, 225), (1499, 843937, 253), (1499, 843937, 281), (1499, 843937, 309), (1499, 843937, 337), (739, 843938, 742), (1499, 843937, 394), (1499, 843937, 422), (1499, 843937, 450), (1499, 843937, 478), (1499, 843937, 506), (1499, 843937, 534)],
  Step.gap 843963 844001 281321 843963 [(19181, 843964, 14), (19181, 843964, 29)],
  Step.gap 843972 844001 421987 843974 [(281327, 843981, 1)],
  Step.prime 844001, Step.prime 844013,
  Step.gap 844014 844043 281339 844017 [(211007, 844028, 1), (211007, 844028, 2)],
  Step.prime 844043, Step.prime 844069, Step.prime 844093, Step.prime 844121,
  Step.prime 844141, Step.prime 844163, Step.prime 844187, Step.prime 844201,
  Step.gap 844214 844243 422113 844226 [(33769, 844225, 12)],
  Step.prime 844243, Step.prime 844253, Step.prime 844279, Step.prime 844297,
  Step.prime 844321,
  Step.gap 844322 844351 168869 844345 [(120619, 844333, 1), (120619, 844333, 2), (120619, 844333, 4), (120619, 844333, 5)],
  Step.prime 844351, Step.prime 844369,
  Step.gap 844388 844421 211097 844388 [(4967, 844390, 42), (2647, 844393, 159), (4967, 844390, 127)],
  Step.gap 844392 844421 422203 844406 [(36713, 844399, 11)],
  Step.prime 844421, Step.prime 844447, Step.prime 844469, Step.prime 844489,
  Step.prime 844517, Step.prime 844523, Step.prime 844549, Step.prime 844553,
  Step.gap 844572 844601 422291 844582 [(281527, 844581, 1)],
  Step.prime 844601, Step.prime 844621, Step.prime 844643, Step.prime 844651,
  Step.gap 844678 844709 422339 844678 [(4517, 844679, 93)],
  Step.gap 844680 844709 422353 844706 [(281563, 844689, 1)],
  Step.prime 844709, Step.prime 844733, Step.prime 844757, Step.prime 844777,
  Step.gap 844802 844841 60343 844802 [(1663, 844804, 36), (1663, 844804, 72), (1663, 844804, 108), (1663, 844804, 145), (1663, 844804, 181), (1663, 844804, 217), (467, 844803, 904), (1663, 844804, 290), (1663, 844804, 326), (1663, 844804, 362), (1663, 844804, 399), (1663, 844804, 435), (1663, 844804, 471)],
  Step.gap 844812 844841 422407 844814 [(281609, 844827, 1)],
  Step.prime 844841, Step.prime 844867, Step.prime 844891, Step.prime 844913,
  Step.prime 844927,
  Step.gap 844928 844957 281651 844953 [(168991, 844955, 1), (168991, 844955, 3)],
  Step.prime 844957,
  Step.gap 844970 844999 140831 844986 [(93887, 844983, 1), (29137, 844973, 9), (93887, 844983, 4), (29137, 844973, 19), (93887, 844983, 7)],
  Step.prime 844999, Step.prime 845027, Step.prime 845041, Step.prime 845069,
  Step.prime 845083, Step.prime 845111, Step.prime 845137,
  Step.gap 845138 845167 422581 845162 [(281719, 845157, 1)],
  Step.prime 845167, Step.prime 845183, Step.prime 845209, Step.prime 845237,
  Step.prime 845261, Step.prime 845287, Step.prime 845309, Step.prime 845333,
  Step.prime 845357
]

private lemma cert_chunk11 : checkChunk 843649 chunk11 845357 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 845381, Step.prime 845387,
  Step.gap 845402 845431 422707 845414 [(281803, 845409, 1)],
  Step.prime 845431, Step.prime 845459,
  Step.gap 845460 845489 211369 845476 [(169097, 845485, 1), (169097, 845485, 2), (169097, 845485, 3)],
  Step.prime 845489, Step.prime 845491,
  Step.gap 845502 845531 422759 845518 [(281839, 845517, 1)],
  Step.prime 845531,
  Step.gap 845538 845567 281849 845547 [(169111, 845555, 1), (169111, 845555, 3)],
  Step.prime 845567,
  Step.gap 845570 845599 422797 845594 [(281857, 845571, 1)],
  Step.prime 845599, Step.prime 845623,
  Step.gap 845624 845653 169129 845645 [(140939, 845634, 1), (140939, 845634, 2), (140939, 845634, 3), (140939, 845634, 4)],
  Step.prime 845653, Step.prime 845659, Step.prime 845683,
  Step.gap 845688 845717 211427 845708 [(93967, 845703, 2), (93967, 845703, 4), (93967, 845703, 6)],
  Step.prime 845717, Step.prime 845729, Step.prime 845753, Step.prime 845777,
  Step.gap 845780 845809 422899 845798 [(281933, 845799, 1)],
  Step.prime 845809, Step.prime 845833, Step.prime 845849, Step.prime 845863,
  Step.prime 845881, Step.prime 845909, Step.prime 845927, Step.prime 845951,
  Step.prime 845969, Step.prime 845989,
  Step.gap 846008 846037 105751 846008 [(70501, 846012, 1), (56401, 846015, 3), (70501, 846012, 4), (56401, 846015, 7), (70501, 846012, 7), (56401, 846015, 11), (70501, 846012, 10)],
  Step.prime 846037, Step.prime 846061, Step.prime 846067,
  Step.gap 846084 846113 423043 846086 [(169219, 846095, 2)],
  Step.prime 846113, Step.prime 846137, Step.prime 846161, Step.prime 846187,
  Step.gap 846188 846217 423103 846206 [(282071, 846213, 1)],
  Step.prime 846217, Step.prime 846233, Step.prime 846259, Step.prime 846271,
  Step.gap 846294 846323 169259 846295 [(94033, 846297, 1), (94033, 846297, 3), (94033, 846297, 5), (94033, 846297, 7)],
  Step.prime 846323, Step.prime 846343, Step.prime 846361, Step.prime 846389,
  Step.prime 846407, Step.prime 846427, Step.prime 846437, Step.prime 846457,
  Step.gap 846458 846487 423233 846466 [(282157, 846471, 1)],
  Step.prime 846487, Step.prime 846499,
  Step.gap 846500 846529 423259 846518 [(282167, 846501, 1)],
  Step.prime 846529,
  Step.gap 846534 846563 423277 846554 [(169307, 846535, 2)],
  Step.prime 846563, Step.prime 846589,
  Step.gap 846616 846647 49801 846617 [(1091, 846616, 45), (1091, 846616, 91), (1091, 846616, 136), (1091, 846616, 182), (1091, 846616, 228), (1091, 846616, 273), (1091, 846616, 319), (1091, 846616, 365), (1091, 846616, 410), (1091, 846616, 456), (1091, 846616, 502), (1091, 846616, 547), (1091, 846616, 593), (1091, 846616, 639), (1091, 846616, 684), (1091, 846616, 730)],
  Step.gap 846618 846647 211661 846644 [(169327, 846635, 1), (169327, 846635, 2), (169327, 846635, 3)],
  Step.prime 846647, Step.prime 846673, Step.prime 846689,
  Step.gap 846692 846721 423347 846694 [(282239, 846717, 1)],
  Step.prime 846721, Step.prime 846749, Step.prime 846757, Step.prime 846779,
  Step.gap 846794 846823 423403 846806 [(169361, 846805, 2)],
  Step.prime 846823, Step.prime 846851, Step.prime 846877,
  Step.gap 846884 846913 282299 846897 [(211723, 846892, 1), (211723, 846892, 2)],
  Step.prime 846913, Step.prime 846931, Step.prime 846953
]

private lemma cert_chunk12 : checkChunk 845357 chunk12 846953 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 846977, Step.prime 846997, Step.prime 847009, Step.prime 847037,
  Step.prime 847051, Step.prime 847079, Step.prime 847103, Step.prime 847129,
  Step.prime 847157, Step.prime 847169, Step.prime 847193, Step.prime 847219,
  Step.prime 847247, Step.prime 847271, Step.prime 847283, Step.prime 847309,
  Step.prime 847321, Step.prime 847339, Step.prime 847367, Step.prime 847393,
  Step.gap 847394 847423 423707 847414 [(169483, 847415, 2)],
  Step.prime 847423,
  Step.gap 847424 847453 423713 847426 [(282481, 847443, 1)],
  Step.prime 847453, Step.prime 847477, Step.prime 847499, Step.prime 847519,
  Step.prime 847543, Step.prime 847549, Step.prime 847577, Step.prime 847601,
  Step.prime 847621,
  Step.gap 847628 847657 423823 847646 [(65203, 847639, 6)],
  Step.prime 847657, Step.prime 847681, Step.prime 847703, Step.prime 847729,
  Step.prime 847741,
  Step.gap 847758 847787 423883 847766 [(282589, 847767, 1)],
  Step.prime 847787, Step.prime 847813, Step.prime 847817,
  Step.gap 847824 847853 169567 847835 [(141307, 847842, 1), (141307, 847842, 2), (141307, 847842, 3), (141307, 847842, 4)],
  Step.prime 847853, Step.prime 847871, Step.prime 847883, Step.prime 847901,
  Step.prime 847919, Step.prime 847937, Step.prime 847949, Step.prime 847969,
  Step.prime 847997, Step.prime 848017,
  Step.gap 848022 848051 424019 848038 [(282679, 848037, 1)],
  Step.prime 848051,
  Step.gap 848058 848087 424037 848074 [(282691, 848073, 1)],
  Step.prime 848087, Step.prime 848101, Step.prime 848123, Step.prime 848149,
  Step.prime 848173, Step.prime 848201, Step.prime 848227, Step.prime 848251,
  Step.prime 848273, Step.prime 848297, Step.prime 848321,
  Step.gap 848330 848359 424169 848338 [(169667, 848335, 2)],
  Step.prime 848359, Step.prime 848387, Step.prime 848399, Step.prime 848423,
  Step.prime 848443, Step.prime 848467, Step.prime 848489,
  Step.gap 848502 848531 77137 848507 [(70709, 848508, 1), (70709, 848508, 2), (70709, 848508, 3), (70709, 848508, 4), (70709, 848508, 5), (70709, 848508, 6), (70709, 848508, 7), (70709, 848508, 8), (70709, 848508, 9), (70709, 848508, 10)],
  Step.prime 848531, Step.prime 848557, Step.prime 848579, Step.prime 848599,
  Step.prime 848611, Step.prime 848633, Step.prime 848651, Step.prime 848671
]

private lemma cert_chunk13 : checkChunk 846953 chunk13 848671 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 848699, Step.prime 848713, Step.prime 848737, Step.prime 848761,
  Step.prime 848789, Step.prime 848807,
  Step.gap 848810 848839 212209 848836 [(121259, 848813, 1), (121259, 848813, 3), (121259, 848813, 5)],
  Step.prime 848839, Step.prime 848857, Step.prime 848879, Step.prime 848893,
  Step.prime 848921, Step.prime 848941, Step.prime 848959, Step.prime 848983,
  Step.prime 848993, Step.prime 849019, Step.prime 849047, Step.prime 849061,
  Step.prime 849083, Step.prime 849103, Step.prime 849131, Step.prime 849143,
  Step.prime 849161, Step.prime 849179, Step.prime 849203, Step.prime 849223,
  Step.prime 849241, Step.prime 849253, Step.prime 849271,
  Step.gap 849272 849301 424639 849278 [(283099, 849297, 1)],
  Step.prime 849301, Step.prime 849311,
  Step.gap 849318 849347 424667 849334 [(283111, 849333, 1)],
  Step.prime 849347, Step.prime 849353,
  Step.gap 849354 849383 424687 849374 [(283121, 849363, 1)],
  Step.prime 849383, Step.prime 849391, Step.prime 849419, Step.prime 849427,
  Step.gap 849432 849461 424727 849454 [(169891, 849455, 2)],
  Step.prime 849461, Step.prime 849481,
  Step.gap 849494 849523 121357 849499 [(106187, 849496, 1), (106187, 849496, 2), (106187, 849496, 3), (106187, 849496, 4), (106187, 849496, 5), (106187, 849496, 6)],
  Step.prime 849523, Step.prime 849539,
  Step.gap 849542 849571 424777 849554 [(283183, 849549, 1)],
  Step.prime 849571, Step.prime 849599, Step.prime 849601,
  Step.gap 849620 849649 424811 849622 [(283207, 849621, 1)],
  Step.prime 849649,
  Step.gap 849662 849691 212419 849676 [(169933, 849665, 1), (169933, 849665, 2), (169933, 849665, 3)],
  Step.prime 849691, Step.prime 849703, Step.prime 849731, Step.prime 849743,
  Step.prime 849767, Step.prime 849773,
  Step.gap 849800 849829 283267 849801 [(8017, 849802, 35), (8017, 849802, 70)],
  Step.prime 849829, Step.prime 849857, Step.prime 849883,
  Step.gap 849888 849917 283303 849909 [(84991, 849910, 3), (84991, 849910, 6)],
  Step.prime 849917, Step.prime 849943, Step.prime 849967, Step.prime 849991,
  Step.prime 850009
]

private lemma cert_chunk14 : checkChunk 848671 chunk14 850000 = true := by
  decide +kernel

private lemma erdos_677_m_825000_to_849999 :
    ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 825000 ≤ m → m < 850000 → n + k ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n k hk29 _ hm_lo hm_hi hm hsmooth
  by_cases hlt0 : m < 826723
  · exact checkChunk_sound chunk0 825000 826723 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 828371
    · exact checkChunk_sound chunk1 826723 828371 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 830070
      · exact checkChunk_sound chunk2 828371 830070 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 831799
        · exact checkChunk_sound chunk3 830070 831799 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 833537
          · exact checkChunk_sound chunk4 831799 833537 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 835207
            · exact checkChunk_sound chunk5 833537 835207 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 836888
              · exact checkChunk_sound chunk6 835207 836888 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 838518
                · exact checkChunk_sound chunk7 836888 838518 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 840163
                  · exact checkChunk_sound chunk8 838518 840163 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 841873
                    · exact checkChunk_sound chunk9 840163 841873 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 843649
                      · exact checkChunk_sound chunk10 841873 843649 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 845357
                        · exact checkChunk_sound chunk11 843649 845357 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 846953
                          · exact checkChunk_sound chunk12 845357 846953 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 848671
                            · exact checkChunk_sound chunk13 846953 848671 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 848671 850000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_825000_to_849999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
