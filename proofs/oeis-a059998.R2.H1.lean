import OMAReductions.R_oeis_a059998_R2
import Mathlib.Tactic

-- Step oeis-a059998.R2.H1: hypothesis H1 of reduction oeis-a059998.R2
-- Credit: @ehsanmok

namespace OMA.Aoeis_a059998Tab

/-- Primes below 135, enough for trial division of numbers below 18225. -/
def D : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

/-- Candidate second summands. -/
def Q : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179]

/-- Trial division by the primes in `D`. -/
def isP (r : ℕ) : Bool :=
  decide (2 ≤ r) && D.all (fun d => decide (r < d * d) || decide (r % d ≠ 0))

theorem D_complete : ∀ m, m < 135 → 2 ≤ m → (∀ d, d < m → 2 ≤ d → m % d ≠ 0) → m ∈ D := by
  decide +kernel

theorem isP_sound (r : ℕ) (hr : r < 18225) (h : isP r = true) : r.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hr1 : r ≠ 1 := by omega
  have hmp : r.minFac.Prime := Nat.minFac_prime hr1
  have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hm : r.minFac < 135 := by nlinarith
  have hmD : r.minFac ∈ D := D_complete r.minFac hm hmp.two_le (fun d hd h2d hmod => by
    have := hmp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
    omega)
  have hdvd := Nat.minFac_dvd r
  rcases hall r.minFac hmD with h | h
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- The first summand: `2` for even `n`, `3` for odd `n`. -/
def cst (n : ℕ) : ℕ := if n % 2 = 0 then 2 else 3

theorem cst_prime (n : ℕ) : (cst n).Prime := by
  unfold cst
  split
  · norm_num
  · norm_num

/-- Search for `q` in `Q` with `n - cst n - q` prime. -/
def good (n : ℕ) : Bool :=
  Q.any (fun q => decide (cst n + q < n) && isP q && isP (n - cst n - q))

theorem good_sound (n : ℕ) (hn : n ≤ 18005) (h : good n = true) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  simp only [good, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, _, ⟨hlt, hq⟩, hr⟩ := h
  exact ⟨cst n, q, n - cst n - q, cst_prime n, isP_sound q (by omega) hq,
    isP_sound _ (by omega) hr, by omega⟩

theorem from_chunk (s L n : ℕ) (h : (List.range' s L).all good = true) (h1 : s ≤ n)
    (h2 : n < s + L) : good n = true :=
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem ck0 : (List.range' 6 2000).all good = true := by decide +kernel

theorem ck1 : (List.range' 2006 2000).all good = true := by decide +kernel

theorem ck2 : (List.range' 4006 2000).all good = true := by decide +kernel

theorem ck3 : (List.range' 6006 2000).all good = true := by decide +kernel

theorem ck4 : (List.range' 8006 2000).all good = true := by decide +kernel

theorem ck5 : (List.range' 10006 2000).all good = true := by decide +kernel

theorem ck6 : (List.range' 12006 2000).all good = true := by decide +kernel

theorem ck7 : (List.range' 14006 2000).all good = true := by decide +kernel

theorem ck8 : (List.range' 16006 2000).all good = true := by decide +kernel

end OMA.Aoeis_a059998Tab

open OMA.Aoeis_a059998Tab in
theorem OMA.solution : OMA.R_oeis_a059998_R2.H1 := by
  intro n h5 hn
  apply good_sound n hn
  by_cases a0 : n < 2006
  · exact from_chunk 6 2000 n ck0 (by omega) (by omega)
  by_cases a1 : n < 4006
  · exact from_chunk 2006 2000 n ck1 (by omega) (by omega)
  by_cases a2 : n < 6006
  · exact from_chunk 4006 2000 n ck2 (by omega) (by omega)
  by_cases a3 : n < 8006
  · exact from_chunk 6006 2000 n ck3 (by omega) (by omega)
  by_cases a4 : n < 10006
  · exact from_chunk 8006 2000 n ck4 (by omega) (by omega)
  by_cases a5 : n < 12006
  · exact from_chunk 10006 2000 n ck5 (by omega) (by omega)
  by_cases a6 : n < 14006
  · exact from_chunk 12006 2000 n ck6 (by omega) (by omega)
  by_cases a7 : n < 16006
  · exact from_chunk 14006 2000 n ck7 (by omega) (by omega)
  exact from_chunk 16006 2000 n ck8 (by omega) (by omega)
