import OMAReductions.R_oeis_a282290_R1
import Mathlib

/-! Step H1 of oeis-a282290.R1: for `8 < n ≤ 200`, `n = u + v` with `u` a prime power that is not
prime and `v > 1` squarefree. For each `n` the file lists `(u, p, k)` with `u = p ^ k`, `p` prime,
`k ≥ 2` (so `p < u` and `p ∣ u`); `p` is checked by trial division (`isPB`) and `v = n - u` is
checked squarefree by testing `v % (d * d) ≠ 0` for `2 ≤ d ≤ v`, all in one `decide +kernel` run. -/

namespace OMA.A282290H1

open OMA.S_oeis_a282290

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

def sqf (v : ℕ) : Bool := (List.range' 2 v).all (fun d => v % (d * d) != 0)

theorem sqf_sound (v : ℕ) (h1 : 1 < v) (h : sqf v = true) : Squarefree v := by
  intro x hx
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · interval_cases x
    · simp at hx; omega
    · exact isUnit_one
  · exfalso
    have hle : x * x ≤ v := Nat.le_of_dvd (by omega) hx
    have hxv : x ≤ v := le_trans (Nat.le_mul_self x) hle
    simp only [sqf, List.all_eq_true, List.mem_range'_1, bne_iff_ne, ne_eq] at h
    exact h x ⟨hx2, by omega⟩ (Nat.mod_eq_zero_of_dvd hx)

def ok (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  decide (w.1 = w.2.1 ^ w.2.2) && isPB w.2.1 && decide (2 ≤ w.2.2) && decide (w.1 ≤ n) &&
    decide (1 < n - w.1) && sqf (n - w.1)

theorem ok_sound (n : ℕ) (w : ℕ × ℕ × ℕ) (h : ok n w = true) : 0 < a n := by
  obtain ⟨u, p, k⟩ := w
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hu, hp⟩, hk⟩, h1⟩, h2⟩, hs⟩ := h
  have hp' := (isPB_iff p).mp hp
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, h2, sqf_sound _ h2 hs⟩⟩
  subst hu
  have hlt : p < p ^ k := by
    calc p < p ^ 2 := by nlinarith [hp'.two_le]
      _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos hk
  refine ⟨⟨p, k, Nat.prime_iff.mp hp', by omega, rfl⟩, fun hpk => ?_⟩
  rcases hpk.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with e | e
  · exact hp'.one_lt.ne' e
  · omega

def chk : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, q :: ws => ok n q && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ × ℕ × ℕ)) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → 0 < a m := by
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
def W : List (ℕ × ℕ × ℕ) :=
  [(4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (8, 2, 3), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (25, 5, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (16, 2, 4), (8, 2, 3), (4, 2, 2), (9, 3, 2), (4, 2, 2), (16, 2, 4), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (25, 5, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (27, 3, 3), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (8, 2, 3), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (8, 2, 3), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (25, 5, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (16, 2, 4), (4, 2, 2), (4, 2, 2), (9, 3, 2), (16, 2, 4), (8, 2, 3), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (25, 5, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (8, 2, 3), (4, 2, 2), (27, 3, 3), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (8, 2, 3), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (8, 2, 3), (9, 3, 2), (4, 2, 2), (4, 2, 2), (16, 2, 4), (25, 5, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (27, 3, 3), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2), (8, 2, 3), (4, 2, 2), (4, 2, 2), (9, 3, 2), (4, 2, 2), (4, 2, 2), (4, 2, 2), (9, 3, 2)]

set_option maxRecDepth 100000 in
theorem W_len : W.length = 192 := rfl

set_option maxRecDepth 100000 in
theorem W_ok : chk 9 W = true := by
  decide +kernel

theorem step : OMA.R_oeis_a282290_R1.H1 := by
  intro n h1 h2
  exact chk_sound W 9 W_ok n (by omega) (by rw [W_len]; omega)

end OMA.A282290H1

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := OMA.A282290H1.step
