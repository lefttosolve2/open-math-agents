import OMAReductions.R_oeis_a037020_R1
import Mathlib

/-! Step H1 of oeis-a037020.R1: every even `8 ≤ m ≤ 1000` is a sum of two distinct primes; one `q` per even `m` (computer search; `0` for odd `m`), `q` and `m - q` checked by trial division (`isPB` ↔ `Nat.Prime`) in `decide +kernel`. -/

namespace OMA.A037020H1

open OMA.S_oeis_a037020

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

def ok (m q : ℕ) : Bool :=
  (m % 2 == 1) || (isPB q && decide (q ≤ m) && isPB (m - q) && decide (q ≠ m - q))

theorem ok_sound (m q : ℕ) (h : ok m q = true) : Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r := by
  intro he
  simp only [ok, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact absurd h (by rcases he with ⟨k, hk⟩; omega)
  · exact ⟨q, m - q, (isPB_iff _).mp h1, (isPB_iff _).mp h3, h4, by omega⟩

def chk : ℕ → List (ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ)) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r := by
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
def o0 : List (ℕ) :=
  [3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 3, 0, 3, 0]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 8 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List (ℕ) :=
  [5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 108 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List (ℕ) :=
  [11, 0, 11, 0, 13, 0, 3, 0, 5, 0, 7, 0, 23, 0, 11, 0, 13, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0, 11, 0, 13, 0]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 208 o2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o3 : List (ℕ) :=
  [31, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 29, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 3, 0, 5, 0]

set_option maxRecDepth 100000 in
theorem len3 : o3.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k3 : chk 308 o3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o4 : List (ℕ) :=
  [7, 0, 13, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 3, 0, 5, 0, 7, 0, 31, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 3, 0, 5, 0, 3, 0]

set_option maxRecDepth 100000 in
theorem len4 : o4.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k4 : chk 408 o4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o5 : List (ℕ) :=
  [5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 11, 0, 13, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 13, 0, 17, 0, 17, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 47, 0, 11, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0]

set_option maxRecDepth 100000 in
theorem len5 : o5.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k5 : chk 508 o5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o6 : List (ℕ) :=
  [7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 13, 0, 3, 0, 5, 0, 7, 0, 23, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 13, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 3, 0, 5, 0]

set_option maxRecDepth 100000 in
theorem len6 : o6.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k6 : chk 608 o6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o7 : List (ℕ) :=
  [7, 0, 19, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 7, 0, 23, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0]

set_option maxRecDepth 100000 in
theorem len7 : o7.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k7 : chk 708 o7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o8 : List (ℕ) :=
  [11, 0, 13, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0, 11, 0, 13, 0, 31, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0]

set_option maxRecDepth 100000 in
theorem len8 : o8.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k8 : chk 808 o8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o9 : List (ℕ) :=
  [31, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 13, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 3, 0, 5, 0, 7, 0, 19, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 43, 0, 11, 0, 13, 0, 31, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 73, 0, 3, 0, 5, 0, 7, 0, 3]

set_option maxRecDepth 100000 in
theorem len9 : o9.length = 93 := rfl

set_option maxRecDepth 100000 in
theorem k9 : chk 908 o9 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a037020_R1.H1 := by
  intro n h1 he h2
  revert he
  by_cases e0 : n < 108
  · exact chk_sound o0 8 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 208
  · exact chk_sound o1 108 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 308
  · exact chk_sound o2 208 k2 n (by omega) (by rw [len2]; omega)
  by_cases e3 : n < 408
  · exact chk_sound o3 308 k3 n (by omega) (by rw [len3]; omega)
  by_cases e4 : n < 508
  · exact chk_sound o4 408 k4 n (by omega) (by rw [len4]; omega)
  by_cases e5 : n < 608
  · exact chk_sound o5 508 k5 n (by omega) (by rw [len5]; omega)
  by_cases e6 : n < 708
  · exact chk_sound o6 608 k6 n (by omega) (by rw [len6]; omega)
  by_cases e7 : n < 808
  · exact chk_sound o7 708 k7 n (by omega) (by rw [len7]; omega)
  by_cases e8 : n < 908
  · exact chk_sound o8 808 k8 n (by omega) (by rw [len8]; omega)
  by_cases e9 : n < 1001
  · exact chk_sound o9 908 k9 n (by omega) (by rw [len9]; omega)
  omega

end OMA.A037020H1

theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := OMA.A037020H1.step
