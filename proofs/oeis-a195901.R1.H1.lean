import OMAReductions.R_oeis_a195901_R1
import Mathlib

/-! Step H1 of oeis-a195901.R1: for `2 ≤ n ≤ 150` some `1 ≤ k < n` coprime to `n` has all partial quotients of `k / n` at most 5; the least such `k` is listed per `n` and the kernel runs the Euclidean algorithm (`quots`) in `decide +kernel`. -/

namespace OMA.A195901H1

open OMA.S_oeis_a195901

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

def ok (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k < n) && (Nat.gcd k n == 1) && decide ((quots n k).foldr max 0 ≤ 5)

theorem ok_sound (n k : ℕ) (h : ok n k = true) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨k, h1, h2, h3, h4⟩

def chk : ℕ → List (ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ)) (n : ℕ), chk n ws = true → ∀ m0, n ≤ m0 →
    m0 < n + ws.length → ∃ k : ℕ, 1 ≤ k ∧ k < m0 ∧ Nat.Coprime k m0 ∧ (quots m0 k).foldr max 0 ≤ 5 := by
  intro ws
  induction ws with
  | nil => intro n _ m0 h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m0 h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ _ h.1
    · exact ih (n + 1) h.2 m0 (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o0 : List (ℕ) :=
  [1, 1, 1, 1, 5, 2, 3, 2, 3, 2, 5, 3, 3, 4, 3, 3, 5, 4, 9, 4, 5, 4, 5, 7, 5, 5, 5, 5, 7, 7, 7, 7, 9, 6, 11, 7, 7, 7, 7, 9, 11, 8, 13, 8, 11, 9, 11, 9, 9, 11, 9, 10, 17, 12, 13, 10, 11, 11, 11, 11, 11, 11, 11, 12, 25, 12, 13, 13, 13, 15, 17, 13, 13, 13, 13, 16, 17, 14, 17, 14, 17, 16, 19, 16, 15, 16, 17, 16, 17, 16, 17, 16, 33, 17, 17, 17, 17, 17, 19, 18]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 2 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List (ℕ) :=
  [19, 18, 27, 22, 19, 19, 23, 19, 19, 19, 31, 21, 25, 22, 25, 20, 21, 22, 23, 21, 21, 22, 23, 23, 55, 22, 23, 23, 27, 23, 23, 23, 23, 26, 25, 24, 31, 24, 27, 25, 31, 25, 31, 26, 25, 41, 31, 26, 29]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 49 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 102 o1 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a195901_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 102
  · exact chk_sound o0 2 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 151
  · exact chk_sound o1 102 k1 n (by omega) (by rw [len1]; omega)
  omega

end OMA.A195901H1

theorem OMA.solution : OMA.R_oeis_a195901_R1.H1 := OMA.A195901H1.step
