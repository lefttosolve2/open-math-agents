import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1`.
Covers `m < 600` for all `7 <= k <= 16` using a 112-step
prime-power ladder and multi-witness gap certificate (89 prime-power steps,
23 gap windows, 3 kernel-verified chunks via `decide +kernel`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_Proof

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

private lemma primePow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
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
    have hpy : p ^ e ∣ y :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr
        (by rw [← hy_eq]; exact he_le)
    exact ⟨y, hy_mem, hpy⟩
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
  else noDivFrom n 3 13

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 700) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 13) * (3 + 2 * 13) := by omega
    have hnodiv := noDivFrom_sound n 13 3 h (by omega) hbound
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
  | pow (b p e : ℕ)
  | gap (b pNext eNext p1 e1 a1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ))

private def stepEnd : Step → ℕ
  | Step.pow b _ _ => b
  | Step.gap b _ _ _ _ _ _ => b

private def checkWitnesses (a b D pe1 : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | c, [] => decide (b ≤ c * pe1)
  | c, (p2, e2, a2, q) :: rest =>
    decide (p2 < 700) && isPrimeFast p2 &&
    decide (b ≤ a2) && decide (a2 ≤ a + 7) &&
    decide (a2 % (p2 ^ e2) = 0) &&
    decide (q * (p2 ^ e2) + D ≤ c * pe1) &&
    decide (c * pe1 + D ≤ (q + 1) * (p2 ^ e2)) &&
    checkWitnesses a b D pe1 (c + 1) rest

private lemma checkWitnesses_sound {a b D pe1 m n k c1 : ℕ} :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ),
      checkWitnesses a b D pe1 c ws = true →
      c ≤ c1 →
      7 ≤ k → n + k ≤ m → a ≤ m → m < b → k ≤ D →
      Finset.lcmInterval m k = Finset.lcmInterval n k →
      n < c1 * pe1 → c1 * pe1 ≤ n + k → False
  | [], c, h, hc_le, _, hm, _, hmb, _, _, _, hc1_hi => by
    simp only [checkWitnesses, decide_eq_true_eq] at h
    have hmul : c * pe1 ≤ c1 * pe1 := Nat.mul_le_mul_right pe1 hc_le
    omega
  | (p2, e2, a2, q) :: rest, c, h, hc_le, hk7, hm, ham, hmb, hkD, heq, hc1_lo, hc1_hi => by
    simp only [checkWitnesses, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨hp2_lt, hp2_b, ha2_lo, ha2_hi, hdvd2, hq_lo, hq_hi, hrest⟩
    by_cases hceq : c1 = c
    · subst hceq
      have hp2 : p2.Prime := isPrimeFast_sound hp2_lt hp2_b
      have ha2_mem : a2 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp2_dvd : p2 ^ e2 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (primePow_dvd_lcmInterval_iff (by omega) hp2).mpr
          ⟨a2, ha2_mem, Nat.dvd_of_mod_eq_zero hdvd2⟩
      obtain ⟨y2, hy2_mem, hp2_y2⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp2).mp hp2_dvd
      have hy2_bounds : n < y2 ∧ y2 ≤ n + k := Finset.mem_Ioc.mp hy2_mem
      rcases hp2_y2 with ⟨c2, hc2⟩
      have hle_q : c2 ≤ q := by
        by_contra hgt
        have h1 : (q + 1) * (p2 ^ e2) ≤ (p2 ^ e2) * c2 := by
          calc (q + 1) * (p2 ^ e2) = (p2 ^ e2) * (q + 1) := Nat.mul_comm (q + 1) (p2 ^ e2)
            _ ≤ (p2 ^ e2) * c2 := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
        omega
      have hgt_q : q < c2 := by
        by_contra hle
        have h1 : (p2 ^ e2) * c2 ≤ q * (p2 ^ e2) := by
          calc (p2 ^ e2) * c2 ≤ (p2 ^ e2) * q := Nat.mul_le_mul_left (p2 ^ e2) (by omega)
            _ = q * (p2 ^ e2) := Nat.mul_comm (p2 ^ e2) q
        omega
      omega
    · exact checkWitnesses_sound rest (c + 1) hrest (by omega)
        hk7 hm ham hmb hkD heq hc1_lo hc1_hi

private def checkStep (a : ℕ) : Step → Bool
  | Step.pow b p e =>
    decide (a < b) && decide (b ≤ a + 7) &&
    decide (p < 700) && isPrimeFast p &&
    decide (p ^ e = b)
  | Step.gap b pNext eNext p1 e1 a1 ws =>
    decide (a < b) && decide (b ≤ pNext ^ eNext) &&
    decide (pNext < 700) && isPrimeFast pNext &&
    decide (p1 < 700) && isPrimeFast p1 &&
    decide (b ≤ a1) && decide (a1 ≤ a + 7) && decide (a1 % (p1 ^ e1) = 0) &&
    checkWitnesses a b (min (pNext ^ eNext - a - 1) 16) (p1 ^ e1) 1 ws

private lemma checkStep_sound {a m n k : ℕ} {s : Step}
    (h : checkStep a s = true)
    (hk7 : 7 ≤ k) (hk16 : k ≤ 16) (hm : n + k ≤ m) (ham : a ≤ m) (hmb : m < stepEnd s) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  cases s with
  | pow b p e =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hb_k, hp_lt, hp_b, hpeq⟩
    have hp : p.Prime := isPrimeFast_sound hp_lt hp_b
    intro heq
    have hb_mem : b ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmb, by omega⟩
    have hpe_dvd_m : p ^ e ∣ Finset.lcmInterval m k :=
      (primePow_dvd_lcmInterval_iff (by omega) hp).mpr ⟨b, hb_mem, hpeq ▸ dvd_refl b⟩
    have hpe_dvd_n : p ^ e ∣ Finset.lcmInterval n k := heq ▸ hpe_dvd_m
    obtain ⟨y, hy_mem, hpy⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp).mp hpe_dvd_n
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hy_bounds : n < y ∧ y ≤ n + k := Finset.mem_Ioc.mp hy_mem
    have hle : p ^ e ≤ y := Nat.le_of_dvd hy_pos hpy
    omega
  | gap b pNext eNext p1 e1 a1 ws =>
    simp only [stepEnd] at hmb
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    rcases h with ⟨_, hbp, hpNext_lt, hpNext_b, hp1_lt, hp1_b, ha1_lo, ha1_hi, hdvd1, hws⟩
    have hpNext : pNext.Prime := isPrimeFast_sound hpNext_lt hpNext_b
    intro heq
    by_cases hpk : pNext ^ eNext ≤ m + k
    · have hq_mem : pNext ^ eNext ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, hpk⟩
      have hq_dvd_m : pNext ^ eNext ∣ Finset.lcmInterval m k :=
        (primePow_dvd_lcmInterval_iff (by omega) hpNext).mpr
          ⟨pNext ^ eNext, hq_mem, dvd_refl (pNext ^ eNext)⟩
      have hq_dvd_n : pNext ^ eNext ∣ Finset.lcmInterval n k := heq ▸ hq_dvd_m
      obtain ⟨y, hy_mem, hpy⟩ := (primePow_dvd_lcmInterval_iff (by omega) hpNext).mp hq_dvd_n
      have hy_pos : 0 < y := mem_Ioc_pos hy_mem
      have hy_bounds : n < y ∧ y ≤ n + k := Finset.mem_Ioc.mp hy_mem
      have hle : pNext ^ eNext ≤ y := Nat.le_of_dvd hy_pos hpy
      omega
    · have hp1 : p1.Prime := isPrimeFast_sound hp1_lt hp1_b
      have ha1_mem : a1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hp1_dvd : p1 ^ e1 ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact (primePow_dvd_lcmInterval_iff (by omega) hp1).mpr
          ⟨a1, ha1_mem, Nat.dvd_of_mod_eq_zero hdvd1⟩
      obtain ⟨y1, hy1_mem, hp1_y1⟩ := (primePow_dvd_lcmInterval_iff (by omega) hp1).mp hp1_dvd
      have hy1_bounds : n < y1 ∧ y1 ≤ n + k := Finset.mem_Ioc.mp hy1_mem
      rcases hp1_y1 with ⟨c1, hc1⟩
      have hc1_pos : 1 ≤ c1 := by
        by_contra hc0
        have h0 : c1 = 0 := by omega
        subst h0
        simp at hc1
        omega
      have hc1_lo : n < c1 * (p1 ^ e1) := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.1
      have hc1_hi : c1 * (p1 ^ e1) ≤ n + k := by
        rw [Nat.mul_comm, ← hc1]
        exact hy1_bounds.2
      exact checkWitnesses_sound ws 1 hws hc1_pos hk7 hm ham hmb
        (Nat.le_min.mpr ⟨by omega, hk16⟩) heq hc1_lo hc1_hi

private def checkChunk : ℕ → List Step → ℕ → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, s :: rest, target => checkStep cur s && checkChunk (stepEnd s) rest target

private lemma checkChunk_sound :
    ∀ (xs : List Step) (cur target : ℕ),
      checkChunk cur xs target = true →
      ∀ (m n k : ℕ),
        7 ≤ k → k ≤ 16 → n + k ≤ m → cur ≤ m → m < target →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, _, hcur, htarget => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | s :: rest, cur, target, h, m, n, k, hk7, hk16, hm, hcur, htarget => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < stepEnd s
    · exact checkStep_sound h.1 hk7 hk16 hm hcur hmb
    · exact checkChunk_sound rest (stepEnd s) target h.2 m n k hk7 hk16 hm (by omega) htarget

private def chunk0 : List Step := [
  Step.pow 13 13 1, Step.pow 19 19 1, Step.pow 25 5 2, Step.pow 32 2 5,
  Step.pow 37 37 1, Step.pow 43 43 1, Step.pow 49 7 2, Step.pow 53 53 1,
  Step.pow 59 59 1, Step.pow 64 2 6, Step.pow 71 71 1, Step.pow 73 73 1,
  Step.pow 79 79 1, Step.pow 83 83 1, Step.pow 89 89 1,
  Step.gap 94 97 1 47 1 94 [(2, 5, 96, 1)],
  Step.pow 101 101 1, Step.pow 107 107 1, Step.pow 113 113 1,
  Step.gap 118 11 2 59 1 118 [(17, 1, 119, 3)],
  Step.pow 125 5 3, Step.pow 131 131 1, Step.pow 137 137 1, Step.pow 139 139 1,
  Step.gap 145 149 1 73 1 146 [(29, 1, 145, 2)],
  Step.pow 151 151 1, Step.pow 157 157 1, Step.pow 163 163 1, Step.pow 169 13 2,
  Step.pow 173 173 1, Step.pow 179 179 1, Step.pow 181 181 1,
  Step.gap 186 191 1 17 1 187 [(47, 1, 188, 0), (47, 1, 188, 0), (31, 1, 186, 1), (47, 1, 188, 1), (47, 1, 188, 1), (31, 1, 186, 3), (47, 1, 188, 2), (31, 1, 186, 4), (47, 1, 188, 3), (47, 1, 188, 3)],
  Step.pow 193 193 1, Step.pow 199 199 1,
  Step.gap 205 211 1 103 1 206 [(41, 1, 205, 2)],
  Step.pow 211 211 1,
  Step.gap 217 223 1 109 1 218 [(31, 1, 217, 3)],
  Step.pow 223 223 1, Step.pow 229 229 1, Step.pow 233 233 1, Step.pow 239 239 1
]
private lemma cert_chunk0 : checkChunk 7 chunk0 239 = true := by
  decide +kernel

private def chunk1 : List Step := [
  Step.pow 243 3 5,
  Step.gap 249 251 1 5 3 250 [(83, 1, 249, 1)],
  Step.pow 256 2 8, Step.pow 263 263 1, Step.pow 269 269 1, Step.pow 271 271 1,
  Step.pow 277 277 1, Step.pow 283 283 1, Step.pow 289 17 2, Step.pow 293 293 1,
  Step.gap 297 307 1 149 1 298 [(3, 3, 297, 5)],
  Step.gap 302 307 1 151 1 302 [(101, 1, 303, 1)],
  Step.pow 307 307 1, Step.pow 313 313 1, Step.pow 317 317 1,
  Step.gap 321 331 1 107 1 321 [(3, 4, 324, 1), (3, 4, 324, 2)],
  Step.gap 327 331 1 109 1 327 [(41, 1, 328, 2), (41, 1, 328, 5)],
  Step.pow 331 331 1, Step.pow 337 337 1, Step.pow 343 7 3, Step.pow 349 349 1,
  Step.pow 353 353 1, Step.pow 359 359 1, Step.pow 361 19 2, Step.pow 367 367 1,
  Step.pow 373 373 1, Step.pow 379 379 1, Step.pow 383 383 1, Step.pow 389 389 1,
  Step.gap 394 397 1 197 1 394 [(79, 1, 395, 2)],
  Step.pow 401 401 1,
  Step.gap 405 409 1 3 4 405 [(37, 1, 407, 2), (37, 1, 407, 4), (37, 1, 407, 6), (37, 1, 407, 8)],
  Step.pow 409 409 1,
  Step.gap 413 419 1 83 1 415 [(59, 1, 413, 1), (59, 1, 413, 2), (59, 1, 413, 4), (59, 1, 413, 5)],
  Step.pow 419 419 1, Step.pow 421 421 1,
  Step.gap 427 431 1 107 1 428 [(61, 1, 427, 1), (61, 1, 427, 3), (61, 1, 427, 5)],
  Step.pow 433 433 1
]
private lemma cert_chunk1 : checkChunk 239 chunk1 433 = true := by
  decide +kernel

private def chunk2 : List Step := [
  Step.pow 439 439 1, Step.pow 443 443 1, Step.pow 449 449 1,
  Step.gap 453 457 1 227 1 454 [(151, 1, 453, 1)],
  Step.pow 457 457 1, Step.pow 463 463 1, Step.pow 467 467 1,
  Step.gap 472 479 1 79 1 474 [(59, 1, 472, 1), (59, 1, 472, 2), (43, 1, 473, 5), (59, 1, 472, 5), (59, 1, 472, 6)],
  Step.pow 479 479 1,
  Step.gap 485 487 1 3 5 486 [(97, 1, 485, 2)],
  Step.pow 491 491 1,
  Step.gap 497 499 1 83 1 498 [(71, 1, 497, 1), (71, 1, 497, 2), (71, 1, 497, 3), (71, 1, 497, 4), (71, 1, 497, 5)],
  Step.pow 503 503 1, Step.pow 509 509 1, Step.pow 512 2 9,
  Step.gap 518 521 1 173 1 519 [(37, 1, 518, 4), (37, 1, 518, 9)],
  Step.pow 523 523 1, Step.pow 529 23 2,
  Step.gap 535 541 1 107 1 535 [(67, 1, 536, 1), (67, 1, 536, 3), (67, 1, 536, 4), (67, 1, 536, 6)],
  Step.pow 541 541 1, Step.pow 547 547 1,
  Step.gap 553 557 1 277 1 554 [(79, 1, 553, 3)],
  Step.pow 557 557 1, Step.pow 563 563 1, Step.pow 569 569 1, Step.pow 571 571 1,
  Step.pow 577 577 1,
  Step.gap 582 587 1 97 1 582 [(73, 1, 584, 1), (73, 1, 584, 2), (53, 1, 583, 5), (73, 1, 584, 5), (73, 1, 584, 6)],
  Step.pow 587 587 1, Step.pow 593 593 1, Step.pow 599 599 1, Step.pow 601 601 1
]
private lemma cert_chunk2 : checkChunk 433 chunk2 600 = true := by
  decide +kernel

private theorem erdos_677_k7_16_m_lt_600 (m n k : ℕ)
    (hk7 : 7 ≤ k) (hk16 : k ≤ 16) (hm_hi : m < 600)
    (hm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hlt0 : m < 239
  · exact checkChunk_sound chunk0 7 239 cert_chunk0
      m n k hk7 hk16 hm (by omega) hlt0
  ·
    by_cases hlt1 : m < 433
    · exact checkChunk_sound chunk1 239 433 cert_chunk1
        m n k hk7 hk16 hm (by omega) hlt1
    ·
      exact checkChunk_sound chunk2 433 600 cert_chunk2
        m n k hk7 hk16 hm (by omega) hm_hi

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1
  try dsimp only
  intro m n k hk7 hk16 _hn_lt hm_hi hm _hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_Proof.erdos_677_k7_16_m_lt_600 m n k hk7 hk16 hm_hi hm
