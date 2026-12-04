import OMAReductions.R_oeis_a282570_R1
import Mathlib

/-! Step H1 of oeis-a282570.R1: for `51 < n ≤ 1000`, `n = i + j` with `i`, `j` multiplicatively perfect
(the product of the divisors is the square). For each `n` the file gives `i`; the products over
`Nat.divisors` are evaluated by the kernel (`decide +kernel`). -/

namespace OMA.A282570H1

open OMA.S_oeis_a282570

def mpB (k : ℕ) : Bool := decide (0 < k) && decide (∏ d ∈ k.divisors, d = k ^ 2)

theorem mpB_sound (k : ℕ) (h : mpB k = true) : MP k := by
  simp only [mpB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

def ok (n i : ℕ) : Bool := decide (i ≤ n) && mpB i && mpB (n - i)

theorem ok_sound (n i : ℕ) (h : ok n i = true) : 0 < a n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, h1⟩, h2⟩ := h
  unfold a
  have hfin : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
    refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
    intro t ht
    have := ht.1
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(i, n - i), by show i + (n - i) = n; omega, mpB_sound _ h1,
    mpB_sound _ h2⟩

def chk : ℕ → List (ℕ) → Bool
  | _, [] => true
  | n, i :: ws => ok n i && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ)) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → 0 < a m := by
  intro ws
  induction ws with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ w h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o0 : List (ℕ) :=
  [1, 14, 8, 21, 1, 6, 1, 1, 14, 6, 27, 1, 6, 8, 1, 10, 6, 14, 1, 6, 10, 8, 35, 1, 14, 8, 1, 10, 6, 26, 8, 1, 10, 8, 1, 1, 1, 15, 8, 6, 1, 6, 1, 1, 1, 6, 21, 6, 6, 6, 8, 8, 10, 10, 15, 1, 14, 14, 15, 26, 1, 22, 8, 21, 1, 6, 27, 1, 1, 6, 27, 1, 1, 6, 1, 8, 6, 6, 1, 6, 10, 8, 1, 1, 14, 8, 15, 6, 6, 8, 1, 1, 1, 22, 1, 1, 6, 6, 8, 6, 6, 8, 8, 10, 1, 14, 15, 1, 1, 6, 1, 8, 6, 6, 8, 1, 10, 8, 15, 10, 6, 14, 8, 14, 10, 22, 1, 1, 14, 15, 21, 6, 1, 8, 1, 10, 1, 6, 35, 6, 14, 6, 33, 1, 35, 10, 15, 14, 6, 14, 1, 1, 1, 22, 1, 1, 6, 6, 1, 6, 6, 8, 1, 1, 1, 8, 1, 1, 1, 6, 1, 6, 6, 6, 8, 1, 10, 8, 15, 10, 6, 14, 8, 14, 1, 22, 1, 21, 14, 6, 21, 6, 26, 8, 27, 10, 1, 14, 1, 14, 15, 6, 1, 1, 21, 8, 21, 6, 1, 8, 8, 1, 10, 6, 1, 8, 1, 10, 8, 6, 10, 6, 15, 1, 14, 10, 57, 1, 6, 14, 8, 21, 6, 26, 8, 22, 1, 15, 55, 26, 1, 6, 27, 8, 1, 6, 33, 1, 1, 6]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 52 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List (ℕ) :=
  [1, 1, 1, 6, 1, 6, 6, 6, 1, 6, 10, 8, 15, 1, 14, 8, 15, 10, 1, 22, 1, 14, 1, 6, 21, 1, 1, 6, 1, 8, 6, 6, 8, 1, 1, 8, 15, 10, 1, 6, 1, 8, 1, 6, 27, 1, 14, 6, 15, 8, 6, 10, 8, 14, 1, 14, 15, 1, 14, 6, 21, 1, 6, 10, 1, 21, 6, 14, 8, 6, 1, 8, 33, 10, 14, 6, 1, 8, 15, 10, 1, 1, 22, 8, 15, 1, 6, 8, 8, 10, 1, 22, 1, 1, 1, 6, 21, 1, 6, 6, 8, 8, 1, 10, 8, 14, 1, 6, 15, 8, 1, 6, 1, 8, 1, 6, 1, 6, 22, 6, 15, 1, 21, 8, 15, 10, 1, 14, 8, 14, 10, 6, 21, 8, 14, 10, 1, 22, 27, 14, 15, 6, 22, 8, 1, 1, 1, 22, 33, 6, 1, 6, 1, 1, 10, 6, 21, 1, 6, 8, 8, 10, 6, 14, 8, 1, 10, 15, 1, 26, 1, 15, 1, 6, 10, 6, 27, 1, 14, 8, 1, 1, 6, 14, 1, 6, 6, 8, 1, 6, 10, 8, 1, 6, 14, 8, 1, 6, 15, 8, 1, 1, 15, 8, 1, 6, 6, 8, 8, 6, 1, 8, 21, 1, 1, 6, 1, 8, 1, 6, 8, 6, 10, 6, 15, 1, 1, 10, 15, 14, 6, 6, 1, 8, 1, 10, 1, 1, 14, 6, 15, 1, 1, 8, 1, 10, 6, 6, 8, 6]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 302 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List (ℕ) :=
  [1, 8, 1, 1, 14, 6, 15, 6, 1, 8, 8, 1, 10, 6, 1, 1, 6, 10, 8, 6, 6, 8, 1, 10, 10, 15, 27, 6, 1, 8, 1, 10, 1, 6, 21, 1, 15, 6, 1, 8, 1, 10, 8, 6, 10, 6, 1, 8, 14, 10, 21, 6, 15, 8, 15, 10, 22, 26, 21, 14, 1, 22, 33, 1, 27, 6, 21, 8, 6, 10, 8, 1, 1, 14, 15, 1, 6, 6, 1, 8, 6, 10, 1, 1, 1, 8, 15, 6, 6, 6, 8, 8, 10, 10, 35, 14, 14, 14, 1, 22, 26, 27, 21, 6, 1, 8, 35, 10, 26, 6, 27, 1, 15, 10, 33, 33, 1, 14, 1, 22, 1, 6, 39, 1, 14, 6, 55, 8, 1, 10, 1, 14, 10, 6, 1, 6, 1, 8, 1, 6, 21, 6, 15, 1, 1, 8, 1, 1, 1, 6, 8, 6, 1, 6, 8, 1, 1, 6, 15, 8, 6, 6, 1, 8, 10, 10, 1, 1, 14, 8, 1, 6, 1, 8, 8, 6, 10, 6, 27, 8, 1, 10, 21, 1, 15, 6, 1, 8, 6, 10, 8, 6, 10, 8, 1, 1, 14, 15, 1, 6, 6, 8, 1, 6, 1, 8, 21, 1, 14, 6, 39, 8, 1, 10, 8, 1, 1, 6, 15, 8, 1, 6, 8, 8, 10, 6, 15, 1, 1, 10, 1, 34, 6, 6, 1, 6, 10, 8, 1, 6, 1, 8, 1, 1, 15, 6, 27, 6, 1, 8]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 552 o2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o3 : List (ℕ) :=
  [8, 1, 1, 6, 15, 8, 1, 6, 8, 8, 10, 6, 1, 8, 1, 10, 1, 1, 21, 6, 15, 6, 6, 8, 8, 10, 10, 14, 15, 14, 1, 15, 21, 22, 1, 6, 21, 1, 22, 6, 27, 1, 1, 10, 8, 34, 6, 6, 1, 8, 1, 10, 39, 6, 14, 6, 15, 8, 22, 10, 27, 1, 15, 14, 1, 1, 6, 26, 1, 6, 1, 8, 8, 6, 10, 6, 27, 1, 1, 10, 33, 14, 6, 6, 8, 1, 10, 10, 1, 22, 6, 14, 1, 6, 1, 8, 27, 1, 1, 6, 1, 8, 6, 6, 1, 6, 10, 8, 15, 6, 14, 8, 1, 1, 15, 22, 1, 6, 6, 8, 1, 1, 1, 8, 21, 1, 6, 6, 8, 8, 6, 10, 1, 1, 10, 14, 15, 6, 1, 8, 8, 10, 1, 6, 33, 8, 14, 6, 1, 8, 1, 10, 15, 6, 1, 6, 15, 1, 1, 6, 39, 8, 6, 6, 1, 8, 10, 10, 15, 6, 14, 8, 1, 1, 21, 22, 27, 6, 1, 8, 8, 1, 10, 6, 1, 8, 6, 10, 1, 6, 10, 8, 1, 6, 1, 8, 33, 1, 15]

set_option maxRecDepth 100000 in
theorem len3 : o3.length = 199 := rfl

set_option maxRecDepth 100000 in
theorem k3 : chk 802 o3 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a282570_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 302
  · exact chk_sound o0 52 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 552
  · exact chk_sound o1 302 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 802
  · exact chk_sound o2 552 k2 n (by omega) (by rw [len2]; omega)
  by_cases e3 : n < 1001
  · exact chk_sound o3 802 k3 n (by omega) (by rw [len3]; omega)
  omega

end OMA.A282570H1

theorem OMA.solution : OMA.R_oeis_a282570_R1.H1 := OMA.A282570H1.step
