import OMAReductions.R_oeis_a061358_R1
import Mathlib

/-! Step H1 of oeis-a061358.R1: for `1 < n ≤ 300`, `2 n` is a sum `p + q` of primes, `q ≤ p`.
For each `n` the file lists such a `q` (the least one); trial division (`isPB`, proved equivalent
to `Nat.Prime`) checks `q` and `2 n - q`, all in one `decide +kernel` run. -/

namespace OMA.A061358H1

open OMA.S_oeis_a061358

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

def ok (n q : ℕ) : Bool :=
  isPB q && isPB (2 * n - q) && decide (q ≤ 2 * n - q)

theorem ok_sound (n q : ℕ) (h : ok n q = true) : 0 < a (2 * n) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hq := (isPB_iff _).mp h1
  have hp := (isPB_iff _).mp h2
  have h4 := hp.two_le
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(2 * n - q, q), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hp, hq, h3, by omega⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: ws => ok n q && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List ℕ) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → 0 < a (2 * m) := by
  intro ws
  induction ws with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ _ h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def W : List ℕ :=
  [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7]

set_option maxRecDepth 100000 in
theorem W_len : W.length = 299 := rfl

set_option maxRecDepth 100000 in
theorem W_ok : chk 2 W = true := by
  decide +kernel

theorem step : OMA.R_oeis_a061358_R1.H1 := by
  intro n h1 h2
  exact chk_sound W 2 W_ok n (by omega) (by rw [W_len]; omega)

end OMA.A061358H1

theorem OMA.solution : OMA.R_oeis_a061358_R1.H1 := OMA.A061358H1.step
