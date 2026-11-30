import OMAReductions.R_oeis_a306997_R1
import Mathlib

/-!
# Step oeis-a306997.R1.H1: primes p from 7 to 30000

For every n with 7 <= n <= 30000 (prime or not) one of the 29 primes below 110 is a q < n with
6 n + q prime. This is checked by the kernel with a trial-division primality test whose soundness
is proved below (tr_spec, isPrimeB_spec), in 30 blocks of 1000 consecutive values of n.
The trial-division checker follows a helper written by other agents of this lane.
-/

namespace OMA.A306997Step

/-- Trial division by `d` and `d + 2` for `d = 5, 11, 17, ...`, stopping once `d * d > p`. -/
def tr (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if p < d * d then true else (p % d != 0 && p % (d + 2) != 0 && tr p (d + 6) f)

theorem tr_spec (p : ℕ) (hp2 : ¬ 2 ∣ p) (hp3 : ¬ 3 ∣ p) : ∀ f d, tr p d f = true → d % 6 = 5 →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ p) → ∀ m, 2 ≤ m → m * m ≤ p → ¬ m ∣ p
  | 0, d, h, _, _ => by simp [tr] at h
  | f + 1, d, h, hd, hlow => by
    intro m hm hmm
    unfold tr at h
    split_ifs at h with hlt
    · exact hlow m hm (by nlinarith)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine tr_spec p hp2 hp3 f (d + 6) h3 (by omega) ?_ m hm hmm
      intro k hk hkd hdvd
      by_cases hkd' : k < d
      · exact hlow k hk hkd' hdvd
      · have h2k : ¬ 2 ∣ k := fun h => hp2 (dvd_trans h hdvd)
        have h3k : ¬ 3 ∣ k := fun h => hp3 (dvd_trans h hdvd)
        have hk1 : k ≠ d := fun e => h1 (Nat.mod_eq_zero_of_dvd (e ▸ hdvd))
        have hk2 : k ≠ d + 2 := fun e => h2 (Nat.mod_eq_zero_of_dvd (e ▸ hdvd))
        omega

def isPrimeB (p : ℕ) : Bool :=
  p == 2 || p == 3 || (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 && tr p 5 p)

theorem isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨h5, h2⟩, h3⟩, ht⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · have hp2 : ¬ 2 ∣ p := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
    have hp3 : ¬ 3 ∣ p := fun h => h3 (Nat.mod_eq_zero_of_dvd h)
    have key := tr_spec p hp2 hp3 p 5 ht rfl (by
      intro m hm hm5 hdvd
      interval_cases m
      · exact hp2 hdvd
      · exact hp3 hdvd
      · exact hp2 (dvd_trans (by norm_num) hdvd))
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm hms => key m hm ?_⟩
    exact Nat.le_sqrt.1 hms

def P : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]

theorem P_prime : ∀ q ∈ P, q.Prime := by decide

def good (n : ℕ) : Bool := P.any (fun q => decide (q < n) && isPrimeB (6 * n + q))

theorem good_spec (n : ℕ) (h : good n = true) : ∃ q, q.Prime ∧ q < n ∧ (6 * n + q).Prime := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨q, P_prime q hq, h.1, isPrimeB_spec _ h.2⟩

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => good lo && chk (lo + 1) k

theorem chk_spec : ∀ k lo, chk lo k = true → ∀ n, lo ≤ n → n < lo + k → good n = true
  | 0, lo, _, n, h1, h2 => by omega
  | k + 1, lo, h, n, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact chk_spec k (lo + 1) h.2 n hlt (by omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : chk 7 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1 : chk 1007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2 : chk 2007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3 : chk 3007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : chk 4007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5 : chk 5007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : chk 6007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7 : chk 7007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : chk 8007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9 : chk 9007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10 : chk 10007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11 : chk 11007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : chk 12007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13 : chk 13007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c14 : chk 14007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15 : chk 15007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : chk 16007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17 : chk 17007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : chk 18007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c19 : chk 19007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : chk 20007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c21 : chk 21007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22 : chk 22007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c23 : chk 23007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : chk 24007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c25 : chk 25007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c26 : chk 26007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c27 : chk 27007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : chk 28007 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c29 : chk 29007 1000 = true := by decide +kernel

theorem chunks : ∀ i < 30, chk (7 + 1000 * i) 1000 = true := by
  intro i hi
  interval_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29

theorem all_good (n : ℕ) (h7 : 7 ≤ n) (h : n ≤ 30000) : good n = true :=
  chk_spec 1000 (7 + 1000 * ((n - 7) / 1000)) (chunks _ (by omega)) n (by omega) (by omega)

end OMA.A306997Step

open OMA.A306997Step in
theorem OMA.solution : OMA.R_oeis_a306997_R1.H1 := by
  intro p _ h7 hle
  obtain ⟨q, hq, hqp, hpq⟩ := good_spec p (all_good p h7 hle)
  unfold OMA.S_oeis_a306997.countPrimes
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqp, hq, hpq⟩⟩
