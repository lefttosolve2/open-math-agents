import OMAReductions.R_oeis_a189024_R1
import Mathlib

/-! Step H1 of oeis-a189024.R1: for `126 < n ≤ 5000` there is a prime `p` with `n - √n < p ≤ n`.
The kernel searches, for each `n`, a gap `g < 40` with `n - g` prime (trial division) and `g ^ 2 < n`;
then `p = n - g` works, since `g < √n` (`Real.lt_sqrt`). -/

namespace OMA.A189024H1

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) : isPB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m ⟨hm, hm2⟩ hmod => h m hm (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def okg (n g : ℕ) : Bool := decide (g ≤ n) && decide (g * g < n) && isPB (n - g)

def find (n : ℕ) : ℕ → Bool
  | 0 => okg n 0
  | g + 1 => okg n (g + 1) || find n g

theorem okg_sound (n g : ℕ) (h : okg n g = true) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n := by
  simp only [okg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨n - g, (isPB_iff _).mp h3, ?_, by omega⟩
  have hs : (g : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (show g ^ 2 < n by rw [sq]; exact h2)
  rw [Nat.cast_sub h1]
  linarith

theorem find_sound (n : ℕ) : ∀ g, find n g = true →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n := by
  intro g
  induction g with
  | zero => intro h; exact okg_sound n 0 h
  | succ g ih =>
    intro h
    simp only [find, Bool.or_eq_true] at h
    rcases h with h | h
    · exact okg_sound n _ h
    · exact ih h

def blk (a len : ℕ) : Bool := (List.range' a len).all (fun n => find n 40)

theorem blk_sound (a len : ℕ) (h : blk a len = true) (n : ℕ) (h1 : a ≤ n) (h2 : n < a + len) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n :=
  find_sound n 40 (List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩))

set_option maxRecDepth 100000 in
theorem b0 : blk 127 1300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem b1 : blk 1427 1300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem b2 : blk 2727 1300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem b3 : blk 4027 974 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a189024_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 1427
  · exact blk_sound 127 1300 b0 n (by omega) (by omega)
  by_cases e1 : n < 2727
  · exact blk_sound 1427 1300 b1 n (by omega) (by omega)
  by_cases e2 : n < 4027
  · exact blk_sound 2727 1300 b2 n (by omega) (by omega)
  · exact blk_sound 4027 974 b3 n (by omega) (by omega)

end OMA.A189024H1

theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := OMA.A189024H1.step
