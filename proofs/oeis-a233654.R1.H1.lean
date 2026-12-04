import OMAReductions.R_oeis_a233654_R1
import Mathlib

/-! Step H1 of oeis-a233654.R1: for `1 < n ≤ 300` there are a prime `p < 2 n` and `k > 0` with
`2 n - p = σ(k)`. For each `n` the file lists `(p, k)` (the least such `k`, found by a computer
search); the kernel checks `p` by trial division (`isPB` ↔ `Nat.Prime`) and evaluates the sum
of the divisors of `k` (`decide +kernel`, in blocks). -/

namespace OMA.A233654H1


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

def ok (n : ℕ) (w : ℕ × ℕ) : Bool :=
  isPB w.1 && decide (w.1 < 2 * n) && decide (0 < w.2) && (2 * n - w.1 == ∑ d ∈ w.2.divisors, d)

theorem ok_sound (n : ℕ) (w : ℕ × ℕ) (h : ok n w = true) : ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨w.1, (isPB_iff _).mp h1, h2, w.2, h3, h4⟩

def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ × ℕ)) (n : ℕ), chk n ws = true → ∀ m0, n ≤ m0 →
    m0 < n + ws.length → ∃ p : ℕ, p.Prime ∧ p < 2 * m0 ∧ ∃ k : ℕ, 0 < k ∧ 2 * m0 - p = ∑ d ∈ k.divisors, d := by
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
def o0 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (7, 1), (7, 2), (11, 1), (13, 1), (13, 2), (17, 1), (19, 1), (19, 2), (23, 1), (23, 2), (13, 8), (29, 1), (31, 1), (31, 2), (29, 4), (37, 1), (37, 2), (41, 1), (43, 1), (43, 2), (47, 1), (47, 2), (37, 8), (53, 1), (53, 2), (43, 8), (59, 1), (61, 1), (61, 2), (59, 4), (67, 1), (67, 2), (71, 1), (73, 1), (73, 2), (71, 4), (79, 1), (79, 2), (83, 1), (83, 2), (73, 8), (89, 1), (89, 2), (79, 8), (89, 4), (97, 1), (97, 2), (101, 1), (103, 1), (103, 2), (107, 1), (109, 1), (109, 2), (113, 1), (113, 2), (103, 8), (113, 4), (107, 8), (109, 8), (113, 9), (127, 1), (127, 2), (131, 1), (131, 2), (97, 18), (137, 1), (139, 1), (139, 2), (137, 4), (139, 4), (109, 18), (149, 1), (151, 1), (151, 2), (149, 4), (157, 1), (157, 2), (149, 9), (163, 1), (163, 2), (167, 1), (167, 2), (157, 8), (173, 1), (173, 2), (163, 8), (179, 1), (181, 1), (181, 2), (179, 4), (181, 4), (151, 18), (191, 1), (193, 1), (193, 2), (197, 1), (199, 1), (199, 2)]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 2 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List (ℕ × ℕ) :=
  [(197, 4), (199, 4), (193, 8), (197, 9), (211, 1), (211, 2), (89, 64), (211, 4), (181, 18), (191, 16), (223, 1), (223, 2), (227, 1), (229, 1), (229, 2), (233, 1), (233, 2), (223, 8), (239, 1), (241, 1), (241, 2), (239, 4), (241, 4), (211, 18), (251, 1), (251, 2), (241, 8), (257, 1), (257, 2), (223, 18), (263, 1), (263, 2), (229, 18), (269, 1), (271, 1), (271, 2), (269, 4), (277, 1), (277, 2), (281, 1), (283, 1), (283, 2), (281, 4), (283, 4), (277, 8), (293, 1), (293, 2), (283, 8), (293, 4), (271, 16), (241, 32), (293, 9), (307, 1), (307, 2), (311, 1), (313, 1), (313, 2), (317, 1), (317, 2), (307, 8), (317, 4), (311, 8), (313, 8), (317, 9), (331, 1), (331, 2), (29, 289), (337, 1), (337, 2), (311, 16), (337, 4), (331, 8), (347, 1), (349, 1), (349, 2), (353, 1), (353, 2), (163, 72), (359, 1), (359, 2), (349, 8), (359, 4), (367, 1), (367, 2), (359, 9), (373, 1), (373, 2), (347, 16), (379, 1), (379, 2), (383, 1), (383, 2), (373, 8), (389, 1), (389, 2), (379, 8), (389, 4), (397, 1), (397, 2), (401, 1)]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 100 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 102 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List (ℕ × ℕ) :=
  [(401, 2), (367, 18), (401, 4), (409, 1), (409, 2), (401, 9), (409, 4), (379, 18), (419, 1), (421, 1), (421, 2), (419, 4), (421, 4), (367, 32), (431, 1), (433, 1), (433, 2), (431, 4), (439, 1), (439, 2), (443, 1), (443, 2), (433, 8), (449, 1), (449, 2), (439, 8), (449, 4), (457, 1), (457, 2), (461, 1), (463, 1), (463, 2), (467, 1), (467, 2), (457, 8), (467, 4), (461, 8), (463, 8), (479, 1), (479, 2), (421, 32), (479, 4), (487, 1), (487, 2), (491, 1), (491, 2), (457, 18), (491, 4), (499, 1), (499, 2), (503, 1), (503, 2), (313, 72), (509, 1), (509, 2), (499, 8), (509, 4), (503, 8), (457, 32), (521, 1), (523, 1), (523, 2), (521, 4), (523, 4), (439, 50), (521, 9), (521, 8), (523, 8), (509, 16), (541, 1), (541, 2), (419, 64), (547, 1), (547, 2), (521, 16), (547, 4), (541, 8), (557, 1), (557, 2), (547, 8), (563, 1), (563, 2), (373, 72), (569, 1), (571, 1), (571, 2), (569, 4), (577, 1), (577, 2), (569, 9), (577, 4), (571, 8), (587, 1), (587, 2), (577, 8), (593, 1), (593, 2), (541, 49), (599, 1)]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 99 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 202 o2 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a233654_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 102
  · exact chk_sound o0 2 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 202
  · exact chk_sound o1 102 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 301
  · exact chk_sound o2 202 k2 n (by omega) (by rw [len2]; omega)
  omega

end OMA.A233654H1

theorem OMA.solution : OMA.R_oeis_a233654_R1.H1 := OMA.A233654H1.step
