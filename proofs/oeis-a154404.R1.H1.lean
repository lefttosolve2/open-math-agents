import OMAReductions.R_oeis_a154404_R1
import Mathlib

/-! Step H1 of oeis-a154404.R1: for `4 < n ≤ 200`, `n = p + F s + C t` with `p` an odd prime,
`s ≥ 2`, `t ≥ 1`. The file lists one triple `(p, s, t)` for each `n`; Catalan numbers are computed
as `centralBinom t / (t + 1)` (`catalan_eq_centralBinom_div`) and `p` is checked by trial
division (`isPB`, proved equivalent to `Nat.Prime`), all in one `decide +kernel` run. -/

namespace OMA.A154404H1

open OMA.S_oeis_a154404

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

def ok (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  isPB w.1 && (w.1 % 2 == 1) && decide (2 ≤ w.2.1) && decide (w.2.1 ≤ n + 1) && decide (1 ≤ w.2.2) &&
    decide (w.2.2 ≤ n) && (w.1 + Nat.fib w.2.1 + Nat.centralBinom w.2.2 / (w.2.2 + 1) == n)

theorem ok_sound (n : ℕ) (w : ℕ × ℕ × ℕ) (h : ok n w = true) : 0 < a n := by
  obtain ⟨p, s, t⟩ := w
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [← catalan_eq_centralBinom_div] at h7
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(p, s, t), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  exact ⟨⟨by omega, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, (isPB_iff p).mp h1, Nat.odd_iff.mpr h2, h7⟩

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
  [(3, 2, 1), (3, 3, 1), (5, 2, 1), (5, 3, 1), (7, 2, 1), (7, 3, 1), (7, 4, 1), (3, 6, 1), (11, 2, 1), (11, 3, 1), (13, 2, 1), (13, 3, 1), (13, 4, 1), (13, 4, 2), (17, 2, 1), (17, 3, 1), (19, 2, 1), (19, 3, 1), (19, 4, 1), (19, 4, 2), (23, 2, 1), (23, 3, 1), (23, 4, 1), (19, 6, 1), (23, 5, 1), (23, 5, 2), (29, 2, 1), (29, 3, 1), (31, 2, 1), (31, 3, 1), (31, 4, 1), (31, 4, 2), (31, 5, 1), (29, 6, 1), (37, 2, 1), (37, 3, 1), (37, 4, 1), (7, 9, 1), (41, 2, 1), (41, 3, 1), (43, 2, 1), (43, 3, 1), (43, 4, 1), (13, 9, 1), (47, 2, 1), (47, 3, 1), (47, 4, 1), (43, 6, 1), (47, 5, 1), (19, 9, 1), (53, 2, 1), (53, 3, 1), (53, 4, 1), (23, 9, 1), (53, 5, 1), (53, 5, 2), (59, 2, 1), (59, 3, 1), (61, 2, 1), (61, 3, 1), (61, 4, 1), (31, 9, 1), (61, 5, 1), (59, 6, 1), (67, 2, 1), (67, 3, 1), (67, 4, 1), (37, 9, 1), (71, 2, 1), (71, 3, 1), (73, 2, 1), (73, 3, 1), (73, 4, 1), (43, 9, 1), (73, 5, 1), (71, 6, 1), (79, 2, 1), (79, 3, 1), (79, 4, 1), (79, 4, 2), (83, 2, 1), (83, 3, 1), (83, 4, 1), (79, 6, 1), (83, 5, 1), (83, 5, 2), (89, 2, 1), (89, 3, 1), (89, 4, 1), (59, 9, 1), (89, 5, 1), (61, 9, 1), (83, 7, 1), (89, 6, 1), (97, 2, 1), (97, 3, 1), (97, 4, 1), (67, 9, 1), (101, 2, 1), (101, 3, 1), (103, 2, 1), (103, 3, 1), (103, 4, 1), (73, 9, 1), (107, 2, 1), (107, 3, 1), (109, 2, 1), (109, 3, 1), (109, 4, 1), (79, 9, 1), (113, 2, 1), (113, 3, 1), (113, 4, 1), (109, 6, 1), (113, 5, 1), (113, 5, 2), (107, 7, 1), (113, 6, 1), (109, 7, 1), (89, 9, 1), (103, 8, 1), (103, 8, 2), (113, 7, 1), (113, 7, 2), (127, 2, 1), (127, 3, 1), (127, 4, 1), (97, 9, 1), (131, 2, 1), (131, 3, 1), (131, 4, 1), (127, 6, 1), (131, 5, 1), (103, 9, 1), (137, 2, 1), (137, 3, 1), (139, 2, 1), (139, 3, 1), (139, 4, 1), (109, 9, 1), (139, 5, 1), (137, 6, 1), (137, 6, 2), (139, 6, 1), (127, 8, 1), (5, 12, 1), (149, 2, 1), (149, 3, 1), (151, 2, 1), (151, 3, 1), (151, 4, 1), (11, 12, 1), (151, 5, 1), (149, 6, 1), (157, 2, 1), (157, 3, 1), (157, 4, 1), (127, 9, 1), (157, 5, 1), (19, 12, 1), (163, 2, 1), (163, 3, 1), (163, 4, 1), (23, 12, 1), (167, 2, 1), (167, 3, 1), (167, 4, 1), (163, 6, 1), (167, 5, 1), (139, 9, 1), (173, 2, 1), (173, 3, 1), (173, 4, 1), (173, 4, 2), (173, 5, 1), (173, 5, 2), (179, 2, 1), (179, 3, 1), (181, 2, 1), (181, 3, 1), (181, 4, 1), (151, 9, 1), (181, 5, 1), (179, 6, 1), (167, 8, 1), (181, 6, 1), (101, 11, 1), (157, 9, 1), (191, 2, 1), (191, 3, 1), (193, 2, 1), (193, 3, 1), (193, 4, 1), (163, 9, 1), (197, 2, 1), (197, 3, 1)]

set_option maxRecDepth 100000 in
theorem W_len : W.length = 196 := rfl

set_option maxRecDepth 100000 in
theorem W_ok : chk 5 W = true := by
  decide +kernel

theorem step : OMA.R_oeis_a154404_R1.H1 := by
  intro n h1 h2
  exact chk_sound W 5 W_ok n (by omega) (by rw [W_len]; omega)

end OMA.A154404H1

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := OMA.A154404H1.step
