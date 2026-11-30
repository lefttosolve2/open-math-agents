import OMAReductions.R_oeis_a081391_R1
import Mathlib

/-!
# The finite range of oeis-a081391.R1 (step H3)

For `787 ≤ n < 2082` and for `n = 2^e` with `10 ≤ e < 8192`, a Boolean table checked by the kernel
gives two distinct primes `p, q ≤ 23`, each with two carry positions `0 < i < j < 30` when `n + n`
is added in base `p` (`p^i ≤ 2 (n mod p^i)`). The reduction's `square_of_two_carries` turns each
into `p² ∣ C(2n, n)`, and `two_squares_exclude` shows that `n` is not a term.
-/

namespace A5A081391

/-- Two carry positions `0 < i < j < 30` when adding `n + n` in base `p`. -/
def tc (p n : ℕ) : Bool :=
  (List.range 30).any fun i => decide (0 < i) && decide (p ^ i ≤ 2 * (n % p ^ i)) &&
    (List.range 30).any fun j => decide (i < j) && decide (p ^ j ≤ 2 * (n % p ^ j))

/-- The primes used by the certificate. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Two distinct listed primes, each with two carries. -/
def good (n : ℕ) : Bool :=
  PL.any fun p => tc p n && PL.any fun q => decide (p < q) && tc q n

theorem tc_sound {p n : ℕ} (h : tc p n = true) :
    ∃ i j, 0 < i ∧ i < j ∧ p ^ i ≤ 2 * (n % p ^ i) ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  simp only [tc, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, -, ⟨hi, ci⟩, j, -, hij, cj⟩ := h
  exact ⟨i, j, hi, hij, ci, cj⟩

theorem PL_prime {p : ℕ} (h : p ∈ PL) : p.Prime := by
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ tc p n = true ∧ tc q n = true := by
  simp only [good, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, hpc, q, hq, hpq, hqc⟩ := h
  exact ⟨p, q, PL_prime hp, PL_prime hq, ne_of_lt hpq, hpc, hqc⟩

def chkR (lo len : ℕ) : Bool := (List.range' lo len).all fun n => good n
def chkP (lo len : ℕ) : Bool := (List.range' lo len).all fun e => good (2 ^ e)

theorem cR : chkR 787 1295 = true := by decide +kernel
theorem cP1 : chkP 10 990 = true := by decide +kernel
theorem cP2 : chkP 1000 1000 = true := by decide +kernel
theorem cP3 : chkP 2000 1000 = true := by decide +kernel
theorem cP4 : chkP 3000 1000 = true := by decide +kernel
theorem cP5 : chkP 4000 1000 = true := by decide +kernel
theorem cP6 : chkP 5000 1000 = true := by decide +kernel
theorem cP7 : chkP 6000 1000 = true := by decide +kernel
theorem cP8 : chkP 7000 1000 = true := by decide +kernel
theorem cP9 : chkP 8000 192 = true := by decide +kernel

theorem of_chunk {lo len e : ℕ} (h : chkP lo len = true) (h1 : lo ≤ e) (h2 : e < lo + len) :
    good (2 ^ e) = true := by
  simp only [chkP, List.all_eq_true, List.mem_range'_1] at h
  exact h e ⟨h1, h2⟩

theorem good_of_range (n : ℕ)
    (hn : (787 ≤ n ∧ n < 2082) ∨ (∃ e : ℕ, 10 ≤ e ∧ e < 8192 ∧ n = 2 ^ e)) : good n = true := by
  rcases hn with ⟨h1, h2⟩ | ⟨e, he1, he2, rfl⟩
  · have h := cR
    simp only [chkR, List.all_eq_true, List.mem_range'_1] at h
    exact h n ⟨h1, by omega⟩
  · have hcase : e < 1000 ∨ (1000 ≤ e ∧ e < 2000) ∨ (2000 ≤ e ∧ e < 3000) ∨ (3000 ≤ e ∧ e < 4000) ∨ (4000 ≤ e ∧ e < 5000) ∨ (5000 ≤ e ∧ e < 6000) ∨ (6000 ≤ e ∧ e < 7000) ∨ (7000 ≤ e ∧ e < 8000) ∨ 8000 ≤ e := by omega
    rcases hcase with h | h | h | h | h | h | h | h | h
    all_goals first
      | exact of_chunk cP1 (by omega) (by omega)
      | exact of_chunk cP2 (by omega) (by omega)
      | exact of_chunk cP3 (by omega) (by omega)
      | exact of_chunk cP4 (by omega) (by omega)
      | exact of_chunk cP5 (by omega) (by omega)
      | exact of_chunk cP6 (by omega) (by omega)
      | exact of_chunk cP7 (by omega) (by omega)
      | exact of_chunk cP8 (by omega) (by omega)
      | exact of_chunk cP9 (by omega) (by omega)

end A5A081391

theorem OMA.solution : OMA.R_oeis_a081391_R1.H3 := by
  intro n hn
  obtain ⟨p, q, hp, hq, hne, hpc, hqc⟩ := A5A081391.good_sound (A5A081391.good_of_range n hn)
  obtain ⟨i, j, hi, hij, ci, cj⟩ := A5A081391.tc_sound hpc
  obtain ⟨i', j', hi', hij', ci', cj'⟩ := A5A081391.tc_sound hqc
  exact OMA.R_oeis_a081391_R1.two_squares_exclude hp hq hne
    (OMA.R_oeis_a081391_R1.square_of_two_carries hp hi hij ci cj)
    (OMA.R_oeis_a081391_R1.square_of_two_carries hq hi' hij' ci' cj')
