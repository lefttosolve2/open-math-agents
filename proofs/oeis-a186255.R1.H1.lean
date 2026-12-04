import OMAReductions.R_oeis_a186255_R1
import Mathlib

/-! Step H1 of oeis-a186255.R1: for `2 < n ≤ 3000`, `u n = 0` implies `3 n + 2` prime.
One kernel pass (`run`) walks the pairs `(u n, u (n + 1))` for `n < 3001`, using the defining
recurrence (`u_succ`), and checks `u n ≠ 0 ∨ n ≤ 2 ∨ 3 n + 2` prime (trial division `isPB` ↔ `Nat.Prime`). -/

namespace OMA.A186255H1

open OMA.S_oeis_a186255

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

def nx (a n : ℕ) : ℕ := Int.natAbs ((a : ℤ) - (Nat.gcd a (3 * (n + 2) - 1) : ℤ))

theorem u_succ (n : ℕ) : u (n + 2) = nx (u (n + 1)) n := by
  rw [u]
  rfl

def okn (n a : ℕ) : Bool := (a != 0) || decide (n ≤ 2) || isPB (3 * n + 2)

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, a, a' => okn n a && run k (n + 1) a' (nx a' n)

theorem run_sound : ∀ k n, run k n (u n) (u (n + 1)) = true → ∀ m, n ≤ m → m < n + k → 2 < m →
    u m = 0 → (3 * m + 2).Prime := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2 h3 h4
    simp only [run, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      have h5 := h.1
      simp only [okn, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h5
      rcases h5 with (h5 | h5) | h5
      · exact absurd h4 h5
      · omega
      · exact (isPB_iff _).mp h5
    · have h' : run k (n + 1) (u (n + 1)) (u (n + 1 + 1)) = true := by
        rw [show n + 1 + 1 = n + 2 from rfl, u_succ]
        exact h.2
      exact ih (n + 1) h' m (by omega) (by omega) h3 h4

set_option maxRecDepth 100000 in
theorem run_ok : run 3001 0 1 1 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a186255_R1.H1 := by
  intro n h1 h2 h3
  have h : run 3001 0 (u 0) (u 1) = true := run_ok
  exact run_sound 3001 0 h n (by omega) (by omega) h1 h3

end OMA.A186255H1

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := OMA.A186255H1.step
