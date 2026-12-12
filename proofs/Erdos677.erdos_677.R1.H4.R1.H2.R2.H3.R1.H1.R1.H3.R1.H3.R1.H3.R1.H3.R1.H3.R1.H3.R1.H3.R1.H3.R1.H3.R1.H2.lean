import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`.
Covers `m in [475000, 500000)` for all `29 <= k` using a 1241-step
prime-ladder and multi-witness gap certificate (1080 prime steps, 161 gap windows,
15 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  else noDivFrom n 3 360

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 501000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 360) * (3 + 2 * 360) := by omega
    have hnodiv := noDivFrom_sound n 360 3 h (by omega) hbound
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
    decide (p2 < 501000) && isPrimeFast p2 &&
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
    decide (a < b) && decide (b < 501000) && decide (b ≤ a + 29) && isPrimeFast b
  | Step.gap b pNext p1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext) && decide (pNext < 501000) &&
    isPrimeFast pNext &&
    decide (p1 < 501000) && isPrimeFast p1 &&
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
  Step.gap 475008 475037 237509 475018 [(158341, 475023, 1)],
  Step.prime 475037, Step.prime 475051, Step.prime 475073, Step.prime 475093,
  Step.prime 475109,
  Step.gap 475112 475141 237563 475126 [(158371, 475113, 1)],
  Step.prime 475141, Step.prime 475169,
  Step.gap 475178 475207 158393 475179 [(118799, 475196, 1), (118799, 475196, 2)],
  Step.prime 475207, Step.prime 475229, Step.prime 475243, Step.prime 475271,
  Step.prime 475297, Step.prime 475301, Step.prime 475327, Step.prime 475351,
  Step.prime 475379, Step.prime 475403, Step.prime 475429, Step.prime 475457,
  Step.prime 475483, Step.prime 475511, Step.prime 475529, Step.prime 475549,
  Step.gap 475554 475583 237781 475562 [(158519, 475557, 1)],
  Step.prime 475583, Step.prime 475597, Step.prime 475621, Step.prime 475649,
  Step.prime 475669, Step.prime 475697, Step.prime 475721, Step.prime 475729,
  Step.prime 475753, Step.prime 475777, Step.prime 475793, Step.prime 475807,
  Step.prime 475831, Step.prime 475859, Step.prime 475879, Step.prime 475907,
  Step.prime 475933, Step.prime 475957, Step.prime 475973, Step.prime 475997,
  Step.prime 476023, Step.prime 476041, Step.prime 476059, Step.prime 476087,
  Step.prime 476111, Step.prime 476137, Step.prime 476143, Step.prime 476167,
  Step.prime 476183,
  Step.gap 476190 476219 238103 476206 [(158731, 476193, 1)],
  Step.prime 476219, Step.prime 476243, Step.prime 476249,
  Step.gap 476250 476279 158759 476277 [(119069, 476276, 1), (119069, 476276, 2)],
  Step.prime 476279, Step.prime 476299, Step.prime 476317,
  Step.gap 476318 476347 238171 476342 [(158777, 476331, 1)],
  Step.prime 476347, Step.prime 476369, Step.prime 476381, Step.prime 476407,
  Step.prime 476429,
  Step.gap 476438 476467 238229 476458 [(43313, 476443, 5)],
  Step.prime 476467, Step.prime 476479, Step.prime 476507, Step.prime 476519,
  Step.gap 476526 476579 238267 476534 [(158849, 476547, 1)],
  Step.gap 476550 476579 95311 476555 [(18329, 476554, 5), (18329, 476554, 10), (18329, 476554, 15), (18329, 476554, 20)],
  Step.prime 476579, Step.prime 476603, Step.prime 476611, Step.prime 476639,
  Step.prime 476659, Step.prime 476683, Step.prime 476701, Step.prime 476719
]
private lemma cert_chunk0 : checkChunk 475000 chunk0 476719 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.prime 476743, Step.prime 476759, Step.prime 476783, Step.prime 476803,
  Step.prime 476831, Step.prime 476851, Step.prime 476869, Step.prime 476891,
  Step.prime 476911, Step.prime 476929,
  Step.gap 476948 476977 238477 476954 [(11633, 476953, 20)],
  Step.prime 476977, Step.prime 476989, Step.prime 477017, Step.prime 477031,
  Step.prime 477047, Step.prime 477073, Step.prime 477091,
  Step.gap 477102 477131 47711 477110 [(29819, 477104, 1), (29819, 477104, 3), (29819, 477104, 4), (29819, 477104, 6), (25111, 477109, 9), (29819, 477104, 9), (29819, 477104, 11), (29819, 477104, 12), (29819, 477104, 14)],
  Step.prime 477131, Step.prime 477149, Step.prime 477163,
  Step.gap 477180 477209 238591 477182 [(20747, 477181, 11)],
  Step.prime 477209, Step.prime 477229,
  Step.gap 477230 477259 238627 477254 [(159079, 477237, 1)],
  Step.prime 477259, Step.prime 477277, Step.prime 477293, Step.prime 477317,
  Step.prime 477341, Step.prime 477361, Step.prime 477383, Step.prime 477409,
  Step.gap 477410 477439 238709 477418 [(95483, 477415, 2)],
  Step.prime 477439, Step.prime 477461, Step.prime 477469, Step.prime 477497,
  Step.prime 477523, Step.prime 477551, Step.prime 477577, Step.prime 477593,
  Step.prime 477619, Step.prime 477637,
  Step.gap 477642 477671 238829 477658 [(95531, 477655, 2)],
  Step.prime 477671, Step.prime 477677,
  Step.gap 477692 477721 238853 477706 [(159233, 477699, 1)],
  Step.prime 477721, Step.prime 477739, Step.prime 477767, Step.prime 477791,
  Step.prime 477811, Step.prime 477839, Step.prime 477863, Step.prime 477881,
  Step.prime 477899, Step.prime 477913, Step.prime 477941, Step.prime 477947,
  Step.prime 477973, Step.prime 478001,
  Step.gap 478010 478039 159337 478011 [(119503, 478012, 1), (119503, 478012, 2)],
  Step.prime 478039, Step.prime 478067, Step.prime 478087, Step.prime 478111,
  Step.prime 478139, Step.prime 478157, Step.prime 478171, Step.prime 478199,
  Step.prime 478213, Step.prime 478241, Step.prime 478259, Step.prime 478273,
  Step.gap 478292 478321 239147 478294 [(159431, 478293, 1)],
  Step.prime 478321, Step.prime 478343, Step.prime 478351,
  Step.gap 478362 478391 159457 478371 [(119591, 478364, 1), (119591, 478364, 2)]
]
private lemma cert_chunk1 : checkChunk 476719 chunk1 478362 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.prime 478391, Step.prime 478417, Step.prime 478441, Step.prime 478459,
  Step.prime 478483, Step.prime 478493,
  Step.gap 478494 478523 239251 478502 [(159503, 478509, 1)],
  Step.prime 478523, Step.prime 478531,
  Step.gap 478542 478571 239273 478546 [(53173, 478557, 4)],
  Step.prime 478571, Step.prime 478589, Step.prime 478603, Step.prime 478631,
  Step.prime 478651, Step.prime 478679, Step.prime 478697, Step.prime 478711,
  Step.prime 478739, Step.prime 478763, Step.prime 478787, Step.prime 478813,
  Step.prime 478831, Step.prime 478853, Step.prime 478879, Step.prime 478901,
  Step.prime 478927, Step.prime 478943, Step.prime 478967, Step.prime 478991,
  Step.prime 478999, Step.prime 479027, Step.prime 479041,
  Step.gap 479052 479081 239531 479062 [(95813, 479065, 2)],
  Step.prime 479081,
  Step.gap 479102 479131 159701 479103 [(47911, 479110, 3), (47911, 479110, 6)],
  Step.prime 479131, Step.prime 479153,
  Step.gap 479160 479189 239587 479174 [(159721, 479163, 1)],
  Step.prime 479189, Step.prime 479209, Step.prime 479231, Step.prime 479243,
  Step.prime 479267, Step.prime 479287, Step.prime 479309, Step.prime 479327,
  Step.gap 479328 479357 239671 479342 [(159779, 479337, 1)],
  Step.prime 479357, Step.prime 479377, Step.prime 479387,
  Step.gap 479390 479419 239699 479398 [(159799, 479397, 1)],
  Step.prime 479419, Step.prime 479441, Step.prime 479461, Step.prime 479489,
  Step.prime 479513, Step.prime 479533, Step.prime 479561, Step.prime 479581,
  Step.prime 479599, Step.prime 479623, Step.prime 479639,
  Step.gap 479657 479701 239831 479662 [(15473, 479663, 15)],
  Step.gap 479672 479701 239843 479686 [(43607, 479677, 5)],
  Step.prime 479701,
  Step.gap 479704 479749 239857 479714 [(68531, 479717, 3)],
  Step.gap 479720 479749 159911 479733 [(29983, 479728, 5), (29983, 479728, 10)],
  Step.prime 479749, Step.prime 479777, Step.prime 479797, Step.prime 479821,
  Step.prime 479839, Step.prime 479861, Step.prime 479881, Step.prime 479909,
  Step.gap 479910 479939 239963 479926 [(159979, 479937, 1)],
  Step.prime 479939, Step.prime 479957, Step.prime 479971,
  Step.gap 479984 480013 239999 479998 [(36923, 479999, 6)],
  Step.prime 480013
]
private lemma cert_chunk2 : checkChunk 478362 chunk2 480013 = true := by
  decide +kernel

private def chunk3 : List Step := [
  Step.prime 480023, Step.prime 480049, Step.prime 480071, Step.prime 480091,
  Step.prime 480113, Step.prime 480133, Step.prime 480157, Step.prime 480169,
  Step.gap 480174 480203 240089 480178 [(68597, 480179, 3)],
  Step.prime 480203, Step.prime 480209,
  Step.gap 480233 480287 160079 480237 [(13721, 480235, 11), (13721, 480235, 23)],
  Step.gap 480258 480287 240131 480262 [(160087, 480261, 1)],
  Step.prime 480287, Step.prime 480299, Step.prime 480317, Step.prime 480343,
  Step.prime 480367, Step.prime 480391, Step.prime 480419, Step.prime 480427,
  Step.prime 480451, Step.prime 480463,
  Step.gap 480470 480499 160163 480489 [(120121, 480484, 1), (120121, 480484, 2)],
  Step.prime 480499, Step.prime 480527, Step.prime 480553, Step.prime 480569,
  Step.prime 480587,
  Step.gap 480592 480647 160201 480603 [(68659, 480613, 2), (68659, 480613, 4)],
  Step.gap 480618 480647 160207 480621 [(7879, 480619, 20), (7879, 480619, 40)],
  Step.prime 480647, Step.prime 480661,
  Step.gap 480678 480707 240341 480682 [(96137, 480685, 2)],
  Step.prime 480707, Step.prime 480731, Step.prime 480749, Step.prime 480773,
  Step.prime 480787, Step.prime 480803, Step.prime 480827, Step.prime 480853,
  Step.prime 480881,
  Step.gap 480882 480911 120223 480892 [(96181, 480905, 1), (96181, 480905, 2), (96181, 480905, 3)],
  Step.prime 480911, Step.prime 480937, Step.prime 480959, Step.prime 480979,
  Step.prime 481003, Step.prime 481021, Step.prime 481043, Step.prime 481067,
  Step.prime 481093, Step.prime 481109, Step.prime 481133, Step.prime 481157,
  Step.prime 481181, Step.prime 481207, Step.prime 481231, Step.prime 481249,
  Step.gap 481268 481297 160423 481269 [(120319, 481276, 1), (120319, 481276, 2)],
  Step.prime 481297, Step.prime 481307,
  Step.gap 481314 481343 240659 481318 [(160441, 481323, 1)],
  Step.prime 481343, Step.prime 481363, Step.prime 481387, Step.prime 481409,
  Step.prime 481433, Step.prime 481447, Step.prime 481469, Step.prime 481489,
  Step.prime 481513, Step.prime 481531, Step.prime 481549, Step.prime 481577,
  Step.prime 481589,
  Step.gap 481590 481619 240797 481594 [(96323, 481615, 2)],
  Step.prime 481619, Step.prime 481639, Step.prime 481667
]
private lemma cert_chunk3 : checkChunk 480013 chunk3 481667 = true := by
  decide +kernel

private def chunk4 : List Step := [
  Step.prime 481693, Step.prime 481721,
  Step.gap 481722 481751 240869 481738 [(160583, 481749, 1)],
  Step.prime 481751, Step.prime 481769, Step.prime 481787, Step.prime 481813,
  Step.prime 481837, Step.prime 481861, Step.prime 481883, Step.prime 481909,
  Step.gap 481910 481939 240967 481934 [(160639, 481917, 1)],
  Step.prime 481939, Step.prime 481963,
  Step.gap 481968 481997 160663 481989 [(48197, 481970, 3), (48197, 481970, 6)],
  Step.prime 481997, Step.prime 482021, Step.prime 482039, Step.prime 482051,
  Step.prime 482071, Step.prime 482099, Step.prime 482123,
  Step.gap 482129 482179 241069 482138 [(160711, 482133, 1)],
  Step.gap 482150 482179 241079 482158 [(96431, 482155, 2)],
  Step.prime 482179, Step.prime 482203, Step.prime 482231, Step.prime 482243,
  Step.prime 482263, Step.prime 482281, Step.prime 482309, Step.prime 482323,
  Step.prime 482351, Step.prime 482371, Step.prime 482399, Step.prime 482423,
  Step.prime 482441,
  Step.gap 482454 482483 241229 482458 [(96493, 482465, 2)],
  Step.prime 482483, Step.prime 482509, Step.prime 482527, Step.prime 482539,
  Step.gap 482540 482569 241271 482542 [(53617, 482553, 4)],
  Step.prime 482569, Step.prime 482597, Step.prime 482621, Step.prime 482641,
  Step.prime 482663, Step.prime 482689, Step.prime 482717, Step.prime 482743,
  Step.prime 482767, Step.prime 482789, Step.prime 482803, Step.prime 482827,
  Step.prime 482837, Step.prime 482863, Step.prime 482873, Step.prime 482899,
  Step.prime 482917, Step.prime 482941, Step.prime 482957, Step.prime 482971,
  Step.gap 482988 483017 160997 482991 [(120749, 482996, 1), (120749, 482996, 2)],
  Step.prime 483017, Step.prime 483031,
  Step.gap 483032 483061 241517 483034 [(161017, 483051, 1)],
  Step.prime 483061, Step.prime 483071, Step.prime 483097,
  Step.gap 483098 483127 241561 483122 [(161039, 483117, 1)],
  Step.prime 483127, Step.prime 483139, Step.prime 483167, Step.prime 483179,
  Step.gap 483180 483209 241603 483206 [(69029, 483203, 3)],
  Step.prime 483209, Step.prime 483233, Step.prime 483251,
  Step.gap 483252 483281 241639 483278 [(161093, 483279, 1)],
  Step.prime 483281, Step.prime 483289, Step.prime 483317, Step.prime 483337
]
private lemma cert_chunk4 : checkChunk 481667 chunk4 483337 = true := by
  decide +kernel

private def chunk5 : List Step := [
  Step.prime 483347, Step.prime 483367, Step.prime 483389, Step.prime 483409,
  Step.prime 483433, Step.prime 483443, Step.prime 483467, Step.prime 483491,
  Step.prime 483503, Step.prime 483523, Step.prime 483551, Step.prime 483577,
  Step.gap 483582 483611 241793 483586 [(161201, 483603, 1)],
  Step.prime 483611, Step.prime 483629, Step.prime 483649, Step.prime 483671,
  Step.prime 483697, Step.prime 483719, Step.prime 483733, Step.prime 483761,
  Step.prime 483787, Step.prime 483811, Step.prime 483839, Step.prime 483863,
  Step.prime 483883, Step.prime 483907, Step.prime 483929, Step.prime 483953,
  Step.prime 483971, Step.prime 483991, Step.prime 484019, Step.prime 484037,
  Step.prime 484061, Step.prime 484079, Step.prime 484091, Step.prime 484117,
  Step.prime 484129, Step.prime 484153, Step.prime 484181, Step.prime 484207,
  Step.prime 484229, Step.prime 484243, Step.prime 484259, Step.prime 484283,
  Step.prime 484303, Step.prime 484327, Step.prime 484339, Step.prime 484361,
  Step.prime 484373, Step.prime 484397, Step.prime 484417, Step.prime 484439,
  Step.prime 484459, Step.prime 484487, Step.prime 484493,
  Step.gap 484502 484531 242261 484522 [(161507, 484521, 1)],
  Step.prime 484531, Step.prime 484543,
  Step.gap 484548 484577 242279 484558 [(161521, 484563, 1)],
  Step.prime 484577, Step.prime 484597, Step.prime 484621, Step.prime 484643,
  Step.gap 484662 484691 80777 484662 [(13099, 484663, 6), (13099, 484663, 12), (13099, 484663, 18), (13099, 484663, 24), (13099, 484663, 30)],
  Step.prime 484691, Step.prime 484703, Step.prime 484727, Step.prime 484751,
  Step.prime 484777, Step.prime 484787,
  Step.gap 484800 484829 69259 484813 [(60601, 484808, 1), (60601, 484808, 2), (60601, 484808, 3), (60601, 484808, 4), (60601, 484808, 5), (60601, 484808, 6)],
  Step.prime 484829, Step.prime 484853, Step.prime 484867,
  Step.gap 484870 484927 242447 484894 [(161627, 484881, 1)],
  Step.gap 484898 484927 242449 484898 [(181, 484899, 1339)],
  Step.prime 484927, Step.prime 484951,
  Step.gap 484958 484987 242483 484966 [(161659, 484977, 1)],
  Step.prime 484987, Step.prime 484999, Step.prime 485021, Step.prime 485041,
  Step.prime 485063
]
private lemma cert_chunk5 : checkChunk 483337 chunk5 485063 = true := by
  decide +kernel

private def chunk6 : List Step := [
  Step.prime 485081, Step.prime 485101, Step.prime 485123, Step.prime 485137,
  Step.prime 485161, Step.prime 485171,
  Step.gap 485172 485201 242591 485182 [(161731, 485193, 1)],
  Step.prime 485201, Step.prime 485209,
  Step.gap 485234 485263 242617 485234 [(757, 485237, 320)],
  Step.prime 485263,
  Step.gap 485282 485311 161761 485283 [(121321, 485284, 1), (121321, 485284, 2)],
  Step.prime 485311,
  Step.gap 485318 485347 242659 485318 [(161779, 485337, 1)],
  Step.prime 485347, Step.prime 485371, Step.prime 485389, Step.prime 485417,
  Step.prime 485437, Step.prime 485447,
  Step.gap 485450 485479 242731 485462 [(53939, 485451, 4)],
  Step.prime 485479, Step.prime 485497, Step.prime 485519, Step.prime 485543,
  Step.prime 485567, Step.prime 485593, Step.prime 485609,
  Step.gap 485618 485647 242819 485638 [(161879, 485637, 1)],
  Step.prime 485647, Step.prime 485671, Step.prime 485689, Step.prime 485717,
  Step.prime 485731, Step.prime 485753, Step.prime 485777,
  Step.gap 485790 485819 97159 485795 [(40483, 485796, 2), (40483, 485796, 4), (40483, 485796, 7), (40483, 485796, 9)],
  Step.prime 485819, Step.prime 485833,
  Step.gap 485842 485893 242927 485854 [(97171, 485855, 2)],
  Step.gap 485864 485893 161957 485871 [(60733, 485864, 2), (60733, 485864, 5)],
  Step.prime 485893, Step.prime 485909, Step.prime 485923, Step.prime 485941,
  Step.prime 485959, Step.prime 485977, Step.prime 485993,
  Step.gap 485994 486023 243011 486022 [(162007, 486021, 1)],
  Step.prime 486023, Step.prime 486043, Step.prime 486071, Step.prime 486091,
  Step.prime 486119, Step.prime 486139, Step.prime 486163, Step.prime 486181,
  Step.prime 486203, Step.prime 486223, Step.prime 486247,
  Step.gap 486252 486281 243137 486274 [(162091, 486273, 1)],
  Step.prime 486281, Step.prime 486307, Step.prime 486331, Step.prime 486349,
  Step.prime 486377, Step.prime 486397, Step.prime 486407, Step.prime 486433,
  Step.prime 486449,
  Step.gap 486452 486481 243239 486478 [(25603, 486457, 9)],
  Step.prime 486481, Step.prime 486509, Step.prime 486527, Step.prime 486539,
  Step.prime 486559, Step.prime 486583, Step.prime 486601, Step.prime 486617,
  Step.prime 486643, Step.prime 486671
]
private lemma cert_chunk6 : checkChunk 485063 chunk6 486671 = true := by
  decide +kernel

private def chunk7 : List Step := [
  Step.prime 486697, Step.prime 486721,
  Step.gap 486728 486757 243367 486734 [(54083, 486747, 4)],
  Step.prime 486757, Step.prime 486781, Step.prime 486797, Step.prime 486821,
  Step.prime 486839,
  Step.gap 486840 486869 243433 486866 [(162289, 486867, 1)],
  Step.prime 486869,
  Step.gap 486878 486907 162293 486879 [(121721, 486884, 1), (121721, 486884, 2)],
  Step.prime 486907, Step.prime 486929, Step.prime 486949, Step.prime 486977,
  Step.prime 486991, Step.prime 487013, Step.prime 487021, Step.prime 487049,
  Step.prime 487073, Step.prime 487099, Step.prime 487111, Step.prime 487133,
  Step.gap 487148 487177 243577 487154 [(69593, 487151, 3)],
  Step.prime 487177, Step.prime 487187, Step.prime 487213, Step.prime 487219,
  Step.prime 487247, Step.prime 487261, Step.prime 487283, Step.prime 487307,
  Step.prime 487313,
  Step.gap 487320 487349 243671 487342 [(18049, 487323, 13)],
  Step.prime 487349, Step.prime 487363, Step.prime 487391, Step.prime 487397,
  Step.prime 487423, Step.prime 487447, Step.prime 487471, Step.prime 487489,
  Step.prime 487507,
  Step.gap 487532 487561 121883 487532 [(5669, 487534, 21), (997, 487533, 244), (5669, 487534, 64)],
  Step.prime 487561, Step.prime 487589, Step.prime 487607,
  Step.gap 487608 487637 243809 487618 [(97523, 487615, 2)],
  Step.prime 487637, Step.prime 487657, Step.prime 487681, Step.prime 487709,
  Step.prime 487733, Step.prime 487757, Step.prime 487783, Step.prime 487811,
  Step.prime 487831, Step.prime 487843,
  Step.gap 487844 487873 243931 487862 [(162623, 487869, 1)],
  Step.prime 487873, Step.prime 487897,
  Step.gap 487904 487933 243953 487906 [(162641, 487923, 1)],
  Step.prime 487933, Step.prime 487943,
  Step.gap 487944 487973 243973 487946 [(162649, 487947, 1)],
  Step.prime 487973, Step.prime 487997, Step.prime 488021,
  Step.gap 488022 488051 244021 488042 [(162683, 488049, 1)],
  Step.prime 488051, Step.prime 488069,
  Step.gap 488090 488119 81349 488094 [(48809, 488090, 1), (48809, 488090, 3), (11351, 488093, 21), (48809, 488090, 6), (48809, 488090, 8)],
  Step.prime 488119, Step.prime 488143, Step.prime 488171, Step.prime 488197,
  Step.prime 488209, Step.prime 488233, Step.prime 488261
]
private lemma cert_chunk7 : checkChunk 486671 chunk7 488261 = true := by
  decide +kernel

private def chunk8 : List Step := [
  Step.prime 488287, Step.prime 488311, Step.prime 488339, Step.prime 488353,
  Step.prime 488381, Step.prime 488407, Step.prime 488419, Step.prime 488441,
  Step.prime 488459, Step.prime 488473,
  Step.gap 488474 488503 244247 488494 [(162829, 488487, 1)],
  Step.prime 488503, Step.prime 488513, Step.prime 488539, Step.prime 488567,
  Step.prime 488573,
  Step.gap 488574 488603 244301 488602 [(162859, 488577, 1)],
  Step.prime 488603, Step.prime 488627, Step.prime 488651,
  Step.gap 488658 488687 244339 488678 [(162889, 488667, 1)],
  Step.prime 488687, Step.prime 488711, Step.prime 488729, Step.prime 488749,
  Step.prime 488759, Step.prime 488779, Step.prime 488797, Step.prime 488821,
  Step.prime 488833, Step.prime 488861, Step.prime 488879, Step.prime 488897,
  Step.prime 488921, Step.prime 488947, Step.prime 488959, Step.prime 488981,
  Step.prime 489001, Step.prime 489019, Step.prime 489043, Step.prime 489061,
  Step.gap 489072 489101 163027 489081 [(25741, 489079, 6), (25741, 489079, 12)],
  Step.prime 489101, Step.prime 489127, Step.prime 489133, Step.prime 489161,
  Step.prime 489179, Step.prime 489197, Step.prime 489217, Step.prime 489241,
  Step.prime 489263, Step.prime 489283, Step.prime 489299,
  Step.gap 489300 489329 163109 489327 [(122327, 489308, 1), (122327, 489308, 2)],
  Step.prime 489329, Step.prime 489343, Step.prime 489367, Step.prime 489389,
  Step.prime 489409, Step.prime 489431, Step.prime 489457, Step.prime 489479,
  Step.prime 489493,
  Step.gap 489500 489529 244759 489518 [(163171, 489513, 1)],
  Step.prime 489529, Step.prime 489557, Step.prime 489571,
  Step.gap 489584 489613 163199 489597 [(122399, 489596, 1), (122399, 489596, 2)],
  Step.prime 489613, Step.prime 489631, Step.prime 489659, Step.prime 489679,
  Step.prime 489691,
  Step.gap 489704 489733 244859 489718 [(97943, 489715, 2)],
  Step.prime 489733, Step.prime 489761,
  Step.gap 489762 489791 244889 489778 [(163259, 489777, 1)],
  Step.prime 489791, Step.prime 489817, Step.prime 489833, Step.prime 489851,
  Step.prime 489871, Step.prime 489887, Step.prime 489913, Step.prime 489941,
  Step.prime 489961, Step.prime 489989, Step.prime 490003, Step.prime 490031
]
private lemma cert_chunk8 : checkChunk 488261 chunk8 490031 = true := by
  decide +kernel

private def chunk9 : List Step := [
  Step.prime 490057,
  Step.gap 490068 490097 245039 490078 [(98017, 490085, 2)],
  Step.prime 490097, Step.prime 490121,
  Step.gap 490122 490151 245071 490142 [(70019, 490133, 3)],
  Step.prime 490151, Step.prime 490169, Step.prime 490183, Step.prime 490207,
  Step.prime 490223, Step.prime 490249, Step.prime 490277, Step.prime 490283,
  Step.prime 490309, Step.prime 490313, Step.prime 490339, Step.prime 490367,
  Step.prime 490393, Step.prime 490421,
  Step.gap 490424 490453 163483 490449 [(122611, 490444, 1), (122611, 490444, 2)],
  Step.prime 490453, Step.prime 490481, Step.prime 490499, Step.prime 490519,
  Step.prime 490543, Step.prime 490571, Step.prime 490591, Step.prime 490619,
  Step.prime 490643, Step.prime 490663,
  Step.gap 490668 490697 245339 490678 [(163561, 490683, 1)],
  Step.prime 490697,
  Step.gap 490704 490733 163573 490719 [(98143, 490715, 1), (98143, 490715, 3)],
  Step.prime 490733, Step.prime 490741, Step.prime 490769, Step.prime 490783,
  Step.gap 490800 490829 163601 490803 [(122701, 490804, 1), (122701, 490804, 2)],
  Step.prime 490829, Step.prime 490849, Step.prime 490877, Step.prime 490891,
  Step.prime 490913, Step.prime 490937, Step.prime 490957, Step.prime 490969,
  Step.prime 490993, Step.prime 491003,
  Step.gap 491010 491039 245513 491026 [(163673, 491019, 1)],
  Step.prime 491039, Step.prime 491059, Step.prime 491083,
  Step.gap 491100 491129 122777 491108 [(98221, 491105, 1), (98221, 491105, 2), (98221, 491105, 3)],
  Step.prime 491129, Step.prime 491149, Step.prime 491171,
  Step.gap 491172 491201 245593 491186 [(163733, 491199, 1)],
  Step.prime 491201, Step.prime 491219,
  Step.gap 491222 491251 245621 491242 [(163741, 491223, 1)],
  Step.prime 491251, Step.prime 491279, Step.prime 491299, Step.prime 491327,
  Step.prime 491353, Step.prime 491377,
  Step.gap 491388 491417 122849 491396 [(81901, 491406, 1), (70199, 491393, 3), (81901, 491406, 4)],
  Step.prime 491417, Step.prime 491429,
  Step.gap 491432 491461 245723 491446 [(163819, 491457, 1)],
  Step.prime 491461, Step.prime 491489, Step.prime 491503, Step.prime 491531,
  Step.prime 491539,
  Step.gap 491552 491581 245783 491566 [(163853, 491559, 1)],
  Step.prime 491581
]
private lemma cert_chunk9 : checkChunk 490031 chunk9 491581 = true := by
  decide +kernel

private def chunk10 : List Step := [
  Step.prime 491593, Step.prime 491611, Step.prime 491639, Step.prime 491653,
  Step.prime 491677,
  Step.gap 491678 491707 245851 491702 [(163901, 491703, 1)],
  Step.prime 491707, Step.prime 491731, Step.prime 491747, Step.prime 491773,
  Step.prime 491797, Step.prime 491819, Step.prime 491837, Step.prime 491857,
  Step.prime 491873, Step.prime 491899, Step.prime 491923, Step.prime 491951,
  Step.prime 491977, Step.prime 491983, Step.prime 492007, Step.prime 492029,
  Step.prime 492053, Step.prime 492077, Step.prime 492103, Step.prime 492113,
  Step.gap 492117 492227 164039 492117 [(123031, 492124, 1), (123031, 492124, 2)],
  Step.gap 492142 492227 246073 492146 [(98429, 492145, 2)],
  Step.gap 492165 492227 164057 492171 [(3371, 492166, 48), (3371, 492166, 97)],
  Step.gap 492184 492227 246097 492194 [(70313, 492191, 3)],
  Step.gap 492198 492227 164071 492213 [(30763, 492208, 5), (30763, 492208, 10)],
  Step.prime 492227, Step.prime 492253, Step.prime 492281, Step.prime 492299,
  Step.prime 492319,
  Step.gap 492345 492377 246173 492346 [(25913, 492347, 9)],
  Step.gap 492348 492377 246187 492374 [(164117, 492351, 1)],
  Step.prime 492377, Step.prime 492403, Step.prime 492431,
  Step.gap 492434 492463 246223 492446 [(164149, 492447, 1)],
  Step.prime 492463, Step.prime 492491, Step.prime 492511, Step.prime 492523,
  Step.prime 492551, Step.prime 492563, Step.prime 492587, Step.prime 492601,
  Step.prime 492629, Step.prime 492647, Step.prime 492673,
  Step.gap 492678 492707 246349 492698 [(164233, 492699, 1)],
  Step.prime 492707, Step.prime 492731, Step.prime 492757, Step.prime 492781,
  Step.prime 492799,
  Step.gap 492810 492839 123203 492812 [(98563, 492815, 1), (98563, 492815, 2), (98563, 492815, 3)],
  Step.prime 492839, Step.prime 492853, Step.prime 492871, Step.prime 492893,
  Step.prime 492911,
  Step.gap 492938 492967 246469 492938 [(18257, 492939, 13)],
  Step.prime 492967, Step.prime 492979, Step.prime 493001, Step.prime 493027,
  Step.prime 493049, Step.prime 493067, Step.prime 493093, Step.prime 493121,
  Step.prime 493147, Step.prime 493169, Step.prime 493193, Step.prime 493219,
  Step.prime 493243, Step.prime 493249, Step.prime 493277
]
private lemma cert_chunk10 : checkChunk 491581 chunk10 493277 = true := by
  decide +kernel

private def chunk11 : List Step := [
  Step.prime 493301, Step.prime 493313, Step.prime 493333, Step.prime 493351,
  Step.prime 493369, Step.prime 493397, Step.prime 493403,
  Step.gap 493404 493433 246713 493426 [(164477, 493431, 1)],
  Step.prime 493433, Step.prime 493457, Step.prime 493481,
  Step.gap 493494 493523 164503 493509 [(123377, 493508, 1), (123377, 493508, 2)],
  Step.prime 493523, Step.prime 493541, Step.prime 493567, Step.prime 493583,
  Step.prime 493607, Step.prime 493627, Step.prime 493643, Step.prime 493657,
  Step.gap 493664 493693 246839 493678 [(98737, 493685, 2)],
  Step.prime 493693, Step.prime 493721, Step.prime 493747,
  Step.gap 493748 493777 164587 493761 [(123439, 493756, 1), (123439, 493756, 2)],
  Step.prime 493777, Step.prime 493793, Step.prime 493817,
  Step.gap 493824 493853 246923 493846 [(70549, 493843, 3)],
  Step.prime 493853, Step.prime 493877, Step.prime 493897, Step.prime 493919,
  Step.prime 493939, Step.prime 493967, Step.prime 493993,
  Step.gap 493994 494023 247007 494014 [(98801, 494005, 2)],
  Step.prime 494023, Step.prime 494051, Step.prime 494077, Step.prime 494101,
  Step.prime 494129, Step.prime 494147, Step.prime 494167, Step.prime 494191,
  Step.prime 494213, Step.prime 494237, Step.prime 494257, Step.prime 494281,
  Step.prime 494287,
  Step.gap 494288 494317 164771 494313 [(49429, 494290, 3), (49429, 494290, 6)],
  Step.prime 494317, Step.prime 494341, Step.prime 494369, Step.prime 494387,
  Step.prime 494413, Step.prime 494441, Step.prime 494443, Step.prime 494471,
  Step.prime 494497, Step.prime 494521, Step.prime 494539, Step.prime 494567,
  Step.prime 494591, Step.prime 494617, Step.prime 494639, Step.prime 494651,
  Step.prime 494677, Step.prime 494699, Step.prime 494723, Step.prime 494749,
  Step.prime 494761, Step.prime 494789, Step.prime 494803,
  Step.gap 494814 494843 247409 494818 [(98963, 494815, 2)],
  Step.prime 494843, Step.prime 494849, Step.prime 494873, Step.prime 494899,
  Step.prime 494927, Step.prime 494939, Step.prime 494959, Step.prime 494987,
  Step.gap 494988 495017 247501 495002 [(165001, 495003, 1)],
  Step.prime 495017, Step.prime 495043, Step.prime 495071,
  Step.gap 495080 495109 247547 495094 [(99017, 495085, 2)]
]
private lemma cert_chunk11 : checkChunk 493277 chunk11 495080 = true := by
  decide +kernel

private def chunk12 : List Step := [
  Step.prime 495109, Step.prime 495133, Step.prime 495161, Step.prime 495181,
  Step.prime 495199, Step.prime 495221, Step.prime 495241, Step.prime 495269,
  Step.prime 495289, Step.prime 495307, Step.prime 495323, Step.prime 495347,
  Step.prime 495371, Step.prime 495389, Step.prime 495413, Step.prime 495437,
  Step.prime 495461,
  Step.gap 495462 495491 247739 495478 [(165161, 495483, 1)],
  Step.prime 495491, Step.prime 495511, Step.prime 495527,
  Step.gap 495528 495557 247771 495542 [(165181, 495543, 1)],
  Step.prime 495557, Step.prime 495571, Step.prime 495589, Step.prime 495617,
  Step.prime 495637, Step.prime 495647, Step.prime 495667, Step.prime 495679,
  Step.prime 495707, Step.prime 495713,
  Step.gap 495720 495749 165247 495741 [(123931, 495724, 1), (123931, 495724, 2)],
  Step.prime 495749, Step.prime 495773, Step.prime 495799, Step.prime 495827,
  Step.prime 495851, Step.prime 495877, Step.prime 495899, Step.prime 495923,
  Step.prime 495947, Step.prime 495973, Step.prime 495983, Step.prime 496007,
  Step.prime 496019, Step.prime 496039, Step.prime 496063, Step.prime 496079,
  Step.gap 496094 496123 248051 496102 [(165367, 496101, 1)],
  Step.prime 496123, Step.prime 496127,
  Step.gap 496134 496163 248077 496154 [(165383, 496149, 1)],
  Step.prime 496163, Step.prime 496187, Step.prime 496211, Step.prime 496231,
  Step.prime 496259, Step.prime 496283, Step.prime 496303, Step.prime 496313,
  Step.prime 496339, Step.prime 496343,
  Step.gap 496352 496381 248179 496358 [(165457, 496371, 1)],
  Step.prime 496381, Step.prime 496399, Step.prime 496427, Step.prime 496453,
  Step.prime 496481, Step.prime 496499, Step.prime 496511,
  Step.gap 496520 496549 248267 496534 [(165511, 496533, 1)],
  Step.prime 496549,
  Step.gap 496550 496579 165523 496569 [(124139, 496556, 1), (124139, 496556, 2)],
  Step.prime 496579, Step.prime 496583, Step.prime 496609, Step.prime 496631,
  Step.gap 496640 496669 248323 496646 [(165553, 496659, 1)],
  Step.prime 496669, Step.prime 496687, Step.prime 496711, Step.prime 496733,
  Step.prime 496747, Step.prime 496763, Step.prime 496789, Step.prime 496817,
  Step.prime 496841, Step.prime 496849, Step.prime 496877
]
private lemma cert_chunk12 : checkChunk 495080 chunk12 496877 = true := by
  decide +kernel

private def chunk13 : List Step := [
  Step.prime 496901, Step.prime 496919,
  Step.gap 496920 496949 248473 496946 [(70991, 496937, 3)],
  Step.prime 496949, Step.prime 496963,
  Step.gap 496968 496997 124247 496988 [(99397, 496985, 1), (99397, 496985, 2), (99397, 496985, 3)],
  Step.prime 496997, Step.prime 497017, Step.prime 497041, Step.prime 497069,
  Step.prime 497093, Step.prime 497117, Step.prime 497141, Step.prime 497153,
  Step.prime 497177, Step.prime 497197,
  Step.gap 497210 497239 248609 497218 [(23677, 497217, 10)],
  Step.prime 497239, Step.prime 497261, Step.prime 497281, Step.prime 497309,
  Step.prime 497323, Step.prime 497351,
  Step.gap 497360 497389 248683 497366 [(26177, 497363, 9)],
  Step.prime 497389, Step.prime 497417, Step.prime 497423, Step.prime 497449,
  Step.prime 497473, Step.prime 497501, Step.prime 497521, Step.prime 497537,
  Step.prime 497561, Step.prime 497587, Step.prime 497603,
  Step.gap 497604 497633 248813 497626 [(165877, 497631, 1)],
  Step.prime 497633, Step.prime 497659, Step.prime 497677, Step.prime 497701,
  Step.prime 497729, Step.prime 497741,
  Step.gap 497742 497771 248879 497758 [(99551, 497755, 2)],
  Step.prime 497771, Step.prime 497773, Step.prime 497801, Step.prime 497813,
  Step.prime 497839, Step.prime 497867, Step.prime 497873, Step.prime 497899,
  Step.gap 497900 497929 124477 497908 [(99581, 497905, 1), (99581, 497905, 2), (99581, 497905, 3)],
  Step.prime 497929, Step.prime 497957, Step.prime 497977, Step.prime 497999,
  Step.prime 498013,
  Step.gap 498024 498053 249017 498034 [(166013, 498039, 1)],
  Step.prime 498053, Step.prime 498073, Step.prime 498101, Step.prime 498119,
  Step.prime 498143, Step.prime 498167, Step.prime 498181, Step.prime 498209,
  Step.prime 498227,
  Step.gap 498228 498257 249127 498254 [(166081, 498243, 1)],
  Step.prime 498257, Step.prime 498271,
  Step.gap 498272 498301 249143 498286 [(166099, 498297, 1)],
  Step.prime 498301,
  Step.gap 498302 498331 124577 498308 [(99661, 498305, 1), (99661, 498305, 2), (99661, 498305, 3)],
  Step.prime 498331, Step.prime 498343, Step.prime 498367, Step.prime 498391,
  Step.prime 498409,
  Step.gap 498410 498439 249217 498434 [(55381, 498429, 4)],
  Step.prime 498439
]
private lemma cert_chunk13 : checkChunk 496877 chunk13 498439 = true := by
  decide +kernel

private def chunk14 : List Step := [
  Step.prime 498467, Step.prime 498493, Step.prime 498521, Step.prime 498527,
  Step.prime 498551, Step.prime 498577, Step.prime 498599, Step.prime 498613,
  Step.gap 498614 498643 249317 498634 [(166207, 498621, 1)],
  Step.prime 498643, Step.prime 498653, Step.prime 498679, Step.prime 498691,
  Step.gap 498704 498733 166237 498711 [(124679, 498716, 1), (124679, 498716, 2)],
  Step.prime 498733, Step.prime 498761, Step.prime 498787, Step.prime 498803,
  Step.gap 498804 498833 166273 498819 [(124703, 498812, 1), (124703, 498812, 2)],
  Step.prime 498833, Step.prime 498859, Step.prime 498881, Step.prime 498907,
  Step.prime 498931, Step.prime 498947, Step.prime 498973, Step.prime 498989,
  Step.gap 498992 499021 249503 499006 [(71287, 499009, 3)],
  Step.prime 499021, Step.prime 499039, Step.prime 499067,
  Step.gap 499070 499099 249541 499082 [(166363, 499089, 1)],
  Step.prime 499099, Step.prime 499127, Step.prime 499151, Step.prime 499159,
  Step.prime 499183, Step.prime 499211, Step.prime 499229, Step.prime 499253,
  Step.prime 499277, Step.prime 499283, Step.prime 499309, Step.prime 499327,
  Step.prime 499349, Step.prime 499363, Step.prime 499391, Step.prime 499403,
  Step.prime 499423, Step.prime 499439, Step.prime 499459, Step.prime 499483,
  Step.prime 499507, Step.prime 499523, Step.prime 499549, Step.prime 499571,
  Step.prime 499591, Step.prime 499607, Step.prime 499633, Step.prime 499661,
  Step.prime 499687, Step.prime 499711, Step.prime 499739, Step.prime 499747,
  Step.gap 499752 499781 249881 499762 [(55529, 499761, 4)],
  Step.prime 499781, Step.prime 499801, Step.prime 499819,
  Step.gap 499824 499853 249923 499846 [(166613, 499839, 1)],
  Step.prime 499853, Step.prime 499879, Step.prime 499903, Step.prime 499927,
  Step.prime 499943, Step.prime 499969, Step.prime 499979,
  Step.gap 499980 500009 166669 500007 [(71429, 500003, 2), (71429, 500003, 4)],
  Step.prime 500009
]
private lemma cert_chunk14 : checkChunk 498439 chunk14 500000 = true := by
  decide +kernel

private theorem erdos_677_m_475000_to_499999 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hm324 : 324 * k ≤ m) (hm_lo : 475000 ≤ m) (hm_hi : m < 500000)
    (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 476719
  · exact checkChunk_sound chunk0 475000 476719 cert_chunk0
      m n k hk29 hm hm_lo hlt0 hsmooth
  ·
    by_cases hlt1 : m < 478362
    · exact checkChunk_sound chunk1 476719 478362 cert_chunk1
        m n k hk29 hm (by omega) hlt1 hsmooth
    ·
      by_cases hlt2 : m < 480013
      · exact checkChunk_sound chunk2 478362 480013 cert_chunk2
          m n k hk29 hm (by omega) hlt2 hsmooth
      ·
        by_cases hlt3 : m < 481667
        · exact checkChunk_sound chunk3 480013 481667 cert_chunk3
            m n k hk29 hm (by omega) hlt3 hsmooth
        ·
          by_cases hlt4 : m < 483337
          · exact checkChunk_sound chunk4 481667 483337 cert_chunk4
              m n k hk29 hm (by omega) hlt4 hsmooth
          ·
            by_cases hlt5 : m < 485063
            · exact checkChunk_sound chunk5 483337 485063 cert_chunk5
                m n k hk29 hm (by omega) hlt5 hsmooth
            ·
              by_cases hlt6 : m < 486671
              · exact checkChunk_sound chunk6 485063 486671 cert_chunk6
                  m n k hk29 hm (by omega) hlt6 hsmooth
              ·
                by_cases hlt7 : m < 488261
                · exact checkChunk_sound chunk7 486671 488261 cert_chunk7
                    m n k hk29 hm (by omega) hlt7 hsmooth
                ·
                  by_cases hlt8 : m < 490031
                  · exact checkChunk_sound chunk8 488261 490031 cert_chunk8
                      m n k hk29 hm (by omega) hlt8 hsmooth
                  ·
                    by_cases hlt9 : m < 491581
                    · exact checkChunk_sound chunk9 490031 491581 cert_chunk9
                        m n k hk29 hm (by omega) hlt9 hsmooth
                    ·
                      by_cases hlt10 : m < 493277
                      · exact checkChunk_sound chunk10 491581 493277 cert_chunk10
                          m n k hk29 hm (by omega) hlt10 hsmooth
                      ·
                        by_cases hlt11 : m < 495080
                        · exact checkChunk_sound chunk11 493277 495080 cert_chunk11
                            m n k hk29 hm (by omega) hlt11 hsmooth
                        ·
                          by_cases hlt12 : m < 496877
                          · exact checkChunk_sound chunk12 495080 496877 cert_chunk12
                              m n k hk29 hm (by omega) hlt12 hsmooth
                          ·
                            by_cases hlt13 : m < 498439
                            · exact checkChunk_sound chunk13 496877 498439 cert_chunk13
                                m n k hk29 hm (by omega) hlt13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 498439 500000 cert_chunk14
                                m n k hk29 hm (by omega) hm_hi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm324 hm_lo hm_hi hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.erdos_677_m_475000_to_499999 m n k hk29 hm324 hm_lo hm_hi hm hsmooth
