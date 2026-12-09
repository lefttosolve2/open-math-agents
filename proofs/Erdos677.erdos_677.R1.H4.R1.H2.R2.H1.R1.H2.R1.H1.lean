import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream leaf proof (`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H2.R1.H1`,
targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1`):

Unconditionally proves that for all `m n : ℕ` with `m < 180`, `n + 6 ≤ m`, and
`(∀ p, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6)`, we have
`Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6`.

Pure-`Nat` prime-power + two-prime-power certificate proof with `decide +kernel`:
1. Since `n + 6 ≤ m` and `m < 180`, we have `6 ≤ m < 180`.
2. For each `m` in `[6, 180)`, the certificate supplies either:
   - Mode `0`: a prime power `p1 ^ e1` with `m < p1 ^ e1 ≤ m + 6`, which divides
     `Finset.lcmInterval m 6` and hence cannot divide `Finset.lcmInterval n 6`
     when `n + 6 ≤ m`.
   - Mode `1`: two prime powers `p1 ^ e1 ∣ a1` and `p2 ^ e2 ∣ a2` with `a1, a2 ∈ (m, m + 6]`,
     `m < 2 * (p1 ^ e1)` (forcing `p1 ^ e1 ∈ (n, n + 6]`), and
     `q * (p2 ^ e2) + 6 ≤ p1 ^ e1` and `p1 ^ e1 + 6 ≤ (q + 1) * (p2 ^ e2)`
     (ruling out any multiple of `p2 ^ e2` in `(n, n + 6]`).
3. All three chunks are verified directly in the Lean kernel by `decide +kernel`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1_H1_Proof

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

private lemma prime_pow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ^ e ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ^ e ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have he_le : e ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hdvd
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hpe : p ^ e ∣ y :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr
        (by rw [← hy_eq]; exact he_le)
    exact ⟨y, hy_mem, hpe⟩
  · rintro ⟨y, hy_mem, hpe⟩
    exact dvd_trans hpe (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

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
  else noDivFrom n 3 10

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 200) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 10) * (3 + 2 * 10) := by omega
    have hnodiv := noDivFrom_sound n 10 3 h (by omega) hbound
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

private def checkEntry (k m : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (mode, p1, e1, a1, p2, e2, a2, q) := e
  if mode = 0 then
    decide (p1 < 200) && isPrimeFast p1 &&
    decide (m < p1 ^ e1) && decide (p1 ^ e1 ≤ m + k)
  else
    decide (p1 < 200) && decide (p2 < 200) &&
    isPrimeFast p1 && isPrimeFast p2 &&
    decide (m < a1) && decide (a1 ≤ m + k) &&
    decide (m < a2) && decide (a2 ≤ m + k) &&
    decide (a1 % (p1 ^ e1) = 0) && decide (a2 % (p2 ^ e2) = 0) &&
    decide (m < 2 * (p1 ^ e1)) &&
    decide (q * (p2 ^ e2) + k ≤ p1 ^ e1) &&
    decide (p1 ^ e1 + k ≤ (q + 1) * (p2 ^ e2))

private lemma checkEntry_sound {k m n : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hk : 1 ≤ k) (h : checkEntry k m e = true) (hm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : False := by
  rcases e with ⟨mode, p1, e1, a1, p2, e2, a2, q⟩
  simp only [checkEntry] at h
  split_ifs at h with hmode
  · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨hp1_200, hp1_b, hlo, hhi⟩
    have hp1 : p1.Prime := isPrimeFast_sound hp1_200 hp1_b
    have ha1_mem : p1 ^ e1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
    have hdvd_n : p1 ^ e1 ∣ Finset.lcmInterval n k := by
      rw [← heq]
      exact (prime_pow_dvd_lcmInterval_iff hk hp1).mpr ⟨p1 ^ e1, ha1_mem, dvd_refl _⟩
    obtain ⟨y, hy_mem, hpy⟩ := (prime_pow_dvd_lcmInterval_iff hk hp1).mp hdvd_n
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hle : p1 ^ e1 ≤ y := Nat.le_of_dvd hy_pos hpy
    have hy_hi : y ≤ n + k := (Finset.mem_Ioc.mp hy_mem).2
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨hp1_200, hp2_200, hp1_b, hp2_b, ha1_lo, ha1_hi, ha2_lo, ha2_hi,
      hdvd1, hdvd2, h2p1, hq_lo, hq_hi⟩
    have hp1 : p1.Prime := isPrimeFast_sound hp1_200 hp1_b
    have hp2 : p2.Prime := isPrimeFast_sound hp2_200 hp2_b
    have ha1_mem : a1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨ha1_lo, ha1_hi⟩
    have hp1_dvd : p1 ^ e1 ∣ Finset.lcmInterval n k := by
      rw [← heq]
      exact (prime_pow_dvd_lcmInterval_iff hk hp1).mpr
        ⟨a1, ha1_mem, Nat.dvd_of_mod_eq_zero hdvd1⟩
    obtain ⟨y1, hy1_mem, hp1_y1⟩ := (prime_pow_dvd_lcmInterval_iff hk hp1).mp hp1_dvd
    have hy1_bounds : n < y1 ∧ y1 ≤ n + k := Finset.mem_Ioc.mp hy1_mem
    rcases hp1_y1 with ⟨c1, hc1⟩
    have hc1_pos : 1 ≤ c1 := by
      by_contra hc0
      have h0 : c1 = 0 := by omega
      subst h0
      simp at hc1
      omega
    have hc1_lt2 : c1 < 2 := by
      by_contra hc2
      have hle : 2 * (p1 ^ e1) ≤ p1 ^ e1 * c1 := by
        calc 2 * (p1 ^ e1) = p1 ^ e1 * 2 := Nat.mul_comm 2 (p1 ^ e1)
          _ ≤ p1 ^ e1 * c1 := Nat.mul_le_mul_left (p1 ^ e1) (by omega)
      omega
    have hy1_eq : y1 = p1 ^ e1 := by
      have h1 : c1 = 1 := by omega
      rw [hc1, h1, mul_one]
    have hp1_lo : n < p1 ^ e1 := hy1_eq ▸ hy1_bounds.1
    have hp1_hi : p1 ^ e1 ≤ n + k := hy1_eq ▸ hy1_bounds.2
    have ha2_mem : a2 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨ha2_lo, ha2_hi⟩
    have hp2_dvd : p2 ^ e2 ∣ Finset.lcmInterval n k := by
      rw [← heq]
      exact (prime_pow_dvd_lcmInterval_iff hk hp2).mpr
        ⟨a2, ha2_mem, Nat.dvd_of_mod_eq_zero hdvd2⟩
    obtain ⟨y2, hy2_mem, hp2_y2⟩ := (prime_pow_dvd_lcmInterval_iff hk hp2).mp hp2_dvd
    have hy2_bounds : n < y2 ∧ y2 ≤ n + k := Finset.mem_Ioc.mp hy2_mem
    rcases hp2_y2 with ⟨c2, hc2⟩
    have hle_q : c2 ≤ q := by
      by_contra hgt
      have h1 : (q + 1) * (p2 ^ e2) ≤ p2 ^ e2 * c2 := by
        calc (q + 1) * (p2 ^ e2) = p2 ^ e2 * (q + 1) := Nat.mul_comm (q + 1) (p2 ^ e2)
          _ ≤ p2 ^ e2 * c2 := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
      omega
    have hgt_q : q < c2 := by
      by_contra hle
      have h2 : p2 ^ e2 * c2 ≤ q * (p2 ^ e2) := by
        calc p2 ^ e2 * c2 ≤ p2 ^ e2 * q := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
          _ = q * (p2 ^ e2) := Nat.mul_comm (p2 ^ e2) q
      omega
    omega

private def checkSeq (k : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | lo, hi, [] => decide (hi ≤ lo)
  | lo, hi, e :: rest => checkEntry k lo e && checkSeq k (lo + 1) hi rest

private lemma checkSeq_sound (k : ℕ) (hk : 1 ≤ k) :
    ∀ (lo hi : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      checkSeq k lo hi cs = true →
      ∀ m n : ℕ, lo ≤ m → m < hi → n + k ≤ m →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | lo, hi, [], h, m, _, hlo, hhi, _ => by
    simp only [checkSeq, decide_eq_true_eq] at h
    omega
  | lo, hi, e :: rest, h, m, n, hlo, hhi, hm => by
    simp only [checkSeq, Bool.and_eq_true] at h
    by_cases hmeq : m = lo
    · subst hmeq
      intro heq
      exact checkEntry_sound hk h.1 hm heq
    · exact checkSeq_sound k hk (lo + 1) hi rest h.2 m n (by omega) hhi hm

private def chunk0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 7, 1, 0, 0, 0, 0, 0), (0, 2, 3, 0, 0, 0, 0, 0),
  (0, 3, 2, 0, 0, 0, 0, 0), (0, 11, 1, 0, 0, 0, 0, 0),
  (0, 11, 1, 0, 0, 0, 0, 0), (0, 13, 1, 0, 0, 0, 0, 0),
  (0, 13, 1, 0, 0, 0, 0, 0), (0, 2, 4, 0, 0, 0, 0, 0),
  (0, 2, 4, 0, 0, 0, 0, 0), (0, 2, 4, 0, 0, 0, 0, 0),
  (0, 17, 1, 0, 0, 0, 0, 0), (0, 19, 1, 0, 0, 0, 0, 0),
  (0, 19, 1, 0, 0, 0, 0, 0), (0, 23, 1, 0, 0, 0, 0, 0),
  (0, 23, 1, 0, 0, 0, 0, 0), (0, 23, 1, 0, 0, 0, 0, 0),
  (0, 23, 1, 0, 0, 0, 0, 0), (0, 5, 2, 0, 0, 0, 0, 0),
  (0, 5, 2, 0, 0, 0, 0, 0), (0, 3, 3, 0, 0, 0, 0, 0),
  (0, 3, 3, 0, 0, 0, 0, 0), (0, 29, 1, 0, 0, 0, 0, 0),
  (0, 29, 1, 0, 0, 0, 0, 0), (0, 31, 1, 0, 0, 0, 0, 0),
  (0, 31, 1, 0, 0, 0, 0, 0), (0, 2, 5, 0, 0, 0, 0, 0),
  (0, 37, 1, 0, 0, 0, 0, 0), (0, 37, 1, 0, 0, 0, 0, 0),
  (0, 37, 1, 0, 0, 0, 0, 0), (0, 37, 1, 0, 0, 0, 0, 0),
  (0, 37, 1, 0, 0, 0, 0, 0), (0, 41, 1, 0, 0, 0, 0, 0),
  (0, 41, 1, 0, 0, 0, 0, 0), (0, 41, 1, 0, 0, 0, 0, 0),
  (0, 41, 1, 0, 0, 0, 0, 0), (0, 43, 1, 0, 0, 0, 0, 0),
  (0, 43, 1, 0, 0, 0, 0, 0), (0, 47, 1, 0, 0, 0, 0, 0),
  (0, 47, 1, 0, 0, 0, 0, 0), (0, 47, 1, 0, 0, 0, 0, 0),
  (0, 47, 1, 0, 0, 0, 0, 0), (0, 7, 2, 0, 0, 0, 0, 0),
  (0, 7, 2, 0, 0, 0, 0, 0), (0, 53, 1, 0, 0, 0, 0, 0),
  (0, 53, 1, 0, 0, 0, 0, 0), (0, 53, 1, 0, 0, 0, 0, 0),
  (0, 53, 1, 0, 0, 0, 0, 0), (0, 59, 1, 0, 0, 0, 0, 0),
  (0, 59, 1, 0, 0, 0, 0, 0), (0, 59, 1, 0, 0, 0, 0, 0),
  (0, 59, 1, 0, 0, 0, 0, 0), (0, 59, 1, 0, 0, 0, 0, 0),
  (0, 59, 1, 0, 0, 0, 0, 0), (0, 61, 1, 0, 0, 0, 0, 0),
  (0, 61, 1, 0, 0, 0, 0, 0), (0, 2, 6, 0, 0, 0, 0, 0),
  (0, 2, 6, 0, 0, 0, 0, 0), (0, 2, 6, 0, 0, 0, 0, 0),
  (0, 67, 1, 0, 0, 0, 0, 0)
]

private lemma cert_chunk0 : checkSeq 6 6 65 chunk0 = true := by
  decide +kernel

private def chunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 67, 1, 0, 0, 0, 0, 0), (0, 67, 1, 0, 0, 0, 0, 0),
  (0, 71, 1, 0, 0, 0, 0, 0), (0, 71, 1, 0, 0, 0, 0, 0),
  (0, 71, 1, 0, 0, 0, 0, 0), (0, 71, 1, 0, 0, 0, 0, 0),
  (0, 73, 1, 0, 0, 0, 0, 0), (0, 73, 1, 0, 0, 0, 0, 0),
  (0, 79, 1, 0, 0, 0, 0, 0), (0, 79, 1, 0, 0, 0, 0, 0),
  (0, 79, 1, 0, 0, 0, 0, 0), (0, 79, 1, 0, 0, 0, 0, 0),
  (0, 79, 1, 0, 0, 0, 0, 0), (0, 79, 1, 0, 0, 0, 0, 0),
  (0, 3, 4, 0, 0, 0, 0, 0), (0, 3, 4, 0, 0, 0, 0, 0),
  (0, 83, 1, 0, 0, 0, 0, 0), (0, 83, 1, 0, 0, 0, 0, 0),
  (0, 89, 1, 0, 0, 0, 0, 0), (0, 89, 1, 0, 0, 0, 0, 0),
  (0, 89, 1, 0, 0, 0, 0, 0), (0, 89, 1, 0, 0, 0, 0, 0),
  (0, 89, 1, 0, 0, 0, 0, 0), (0, 89, 1, 0, 0, 0, 0, 0),
  (1, 47, 1, 94, 31, 1, 93, 1), (1, 47, 1, 94, 31, 1, 93, 1),
  (0, 97, 1, 0, 0, 0, 0, 0), (0, 97, 1, 0, 0, 0, 0, 0),
  (0, 97, 1, 0, 0, 0, 0, 0), (0, 97, 1, 0, 0, 0, 0, 0),
  (0, 97, 1, 0, 0, 0, 0, 0), (0, 97, 1, 0, 0, 0, 0, 0),
  (0, 101, 1, 0, 0, 0, 0, 0), (0, 101, 1, 0, 0, 0, 0, 0),
  (0, 101, 1, 0, 0, 0, 0, 0), (0, 101, 1, 0, 0, 0, 0, 0),
  (0, 103, 1, 0, 0, 0, 0, 0), (0, 103, 1, 0, 0, 0, 0, 0),
  (0, 107, 1, 0, 0, 0, 0, 0), (0, 107, 1, 0, 0, 0, 0, 0),
  (0, 107, 1, 0, 0, 0, 0, 0), (0, 107, 1, 0, 0, 0, 0, 0),
  (0, 109, 1, 0, 0, 0, 0, 0), (0, 109, 1, 0, 0, 0, 0, 0),
  (0, 113, 1, 0, 0, 0, 0, 0), (0, 113, 1, 0, 0, 0, 0, 0),
  (0, 113, 1, 0, 0, 0, 0, 0), (0, 113, 1, 0, 0, 0, 0, 0),
  (1, 59, 1, 118, 23, 1, 115, 2), (1, 59, 1, 118, 23, 1, 115, 2),
  (0, 11, 2, 0, 0, 0, 0, 0), (0, 11, 2, 0, 0, 0, 0, 0),
  (0, 11, 2, 0, 0, 0, 0, 0), (0, 11, 2, 0, 0, 0, 0, 0),
  (0, 11, 2, 0, 0, 0, 0, 0), (0, 11, 2, 0, 0, 0, 0, 0),
  (0, 5, 3, 0, 0, 0, 0, 0), (0, 5, 3, 0, 0, 0, 0, 0),
  (0, 5, 3, 0, 0, 0, 0, 0), (0, 5, 3, 0, 0, 0, 0, 0)
]

private lemma cert_chunk1 : checkSeq 6 65 125 chunk1 = true := by
  decide +kernel

private def chunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 127, 1, 0, 0, 0, 0, 0), (0, 127, 1, 0, 0, 0, 0, 0),
  (0, 2, 7, 0, 0, 0, 0, 0), (0, 131, 1, 0, 0, 0, 0, 0),
  (0, 131, 1, 0, 0, 0, 0, 0), (0, 131, 1, 0, 0, 0, 0, 0),
  (0, 137, 1, 0, 0, 0, 0, 0), (0, 137, 1, 0, 0, 0, 0, 0),
  (0, 137, 1, 0, 0, 0, 0, 0), (0, 137, 1, 0, 0, 0, 0, 0),
  (0, 137, 1, 0, 0, 0, 0, 0), (0, 137, 1, 0, 0, 0, 0, 0),
  (0, 139, 1, 0, 0, 0, 0, 0), (0, 139, 1, 0, 0, 0, 0, 0),
  (1, 71, 1, 142, 47, 1, 141, 1), (1, 71, 1, 142, 47, 1, 141, 1),
  (1, 71, 1, 142, 13, 1, 143, 5), (1, 73, 1, 146, 2, 4, 144, 4),
  (0, 149, 1, 0, 0, 0, 0, 0), (0, 149, 1, 0, 0, 0, 0, 0),
  (0, 149, 1, 0, 0, 0, 0, 0), (0, 149, 1, 0, 0, 0, 0, 0),
  (0, 149, 1, 0, 0, 0, 0, 0), (0, 149, 1, 0, 0, 0, 0, 0),
  (0, 151, 1, 0, 0, 0, 0, 0), (0, 151, 1, 0, 0, 0, 0, 0),
  (0, 157, 1, 0, 0, 0, 0, 0), (0, 157, 1, 0, 0, 0, 0, 0),
  (0, 157, 1, 0, 0, 0, 0, 0), (0, 157, 1, 0, 0, 0, 0, 0),
  (0, 157, 1, 0, 0, 0, 0, 0), (0, 157, 1, 0, 0, 0, 0, 0),
  (0, 163, 1, 0, 0, 0, 0, 0), (0, 163, 1, 0, 0, 0, 0, 0),
  (0, 163, 1, 0, 0, 0, 0, 0), (0, 163, 1, 0, 0, 0, 0, 0),
  (0, 163, 1, 0, 0, 0, 0, 0), (0, 163, 1, 0, 0, 0, 0, 0),
  (0, 167, 1, 0, 0, 0, 0, 0), (0, 167, 1, 0, 0, 0, 0, 0),
  (0, 167, 1, 0, 0, 0, 0, 0), (0, 167, 1, 0, 0, 0, 0, 0),
  (0, 13, 2, 0, 0, 0, 0, 0), (0, 13, 2, 0, 0, 0, 0, 0),
  (0, 173, 1, 0, 0, 0, 0, 0), (0, 173, 1, 0, 0, 0, 0, 0),
  (0, 173, 1, 0, 0, 0, 0, 0), (0, 173, 1, 0, 0, 0, 0, 0),
  (0, 179, 1, 0, 0, 0, 0, 0), (0, 179, 1, 0, 0, 0, 0, 0),
  (0, 179, 1, 0, 0, 0, 0, 0), (0, 179, 1, 0, 0, 0, 0, 0),
  (0, 179, 1, 0, 0, 0, 0, 0), (0, 179, 1, 0, 0, 0, 0, 0),
  (0, 181, 1, 0, 0, 0, 0, 0)
]

private lemma cert_chunk2 : checkSeq 6 125 180 chunk2 = true := by
  decide +kernel

private lemma erdos_677_k6_lt_180 (m n : ℕ) (hm_lt : m < 180) (hm : n + 6 ≤ m) :
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6 := by
  by_cases hm0 : m < 65
  · exact checkSeq_sound 6 (by omega) 6 65 chunk0 cert_chunk0 m n (by omega) hm0 hm
  · by_cases hm1 : m < 125
    · exact checkSeq_sound 6 (by omega) 65 125 chunk1 cert_chunk1 m n (by omega) hm1 hm
    · exact checkSeq_sound 6 (by omega) 125 180 chunk2 cert_chunk2 m n (by omega) hm_lt hm

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1
  try dsimp only
  intro m n hm_lt hm _hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1_H1_Proof.erdos_677_k6_lt_180 m n hm_lt hm
