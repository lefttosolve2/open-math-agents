import OMAStatements.S_oeis_a087847

/-!
OEIS A087847: the least n > 3 at which the sequence differs from A002024(n - 3) is 109.

The recursion is unfolded into `step`, which only reads values at smaller indices. The
first 110 values are listed in `T` and checked against `step` by `decide`; strong
induction then shows that `a` agrees with the table below 110. The values of A002024
are pinned down through the bounds `Nat.sqrt_le` and `Nat.lt_succ_sqrt` from core Lean.
Thanks to the Lean core and Mathlib contributors.
-/

namespace OMA.A087847Proof


open OMA.S_oeis_a087847

/-- One step of the recursion, with the recursive calls replaced by `f`. -/
def step (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if _h : n < 5 then 1 else
    (if _hx : Int.natAbs ((n : ℤ) - (f (n - 1) : ℤ)) < n then
        f (Int.natAbs ((n : ℤ) - (f (n - 1) : ℤ))) else 0) +
    (if _hy : Int.natAbs ((n : ℤ) - (f (n - 4) : ℤ)) < n then
      (if _hy2 : f (Int.natAbs ((n : ℤ) - (f (n - 4) : ℤ))) < n then
        (if _hy3 : f (f (Int.natAbs ((n : ℤ) - (f (n - 4) : ℤ)))) < n then
          f (f (f (Int.natAbs ((n : ℤ) - (f (n - 4) : ℤ))))) else 0)
       else 0)
     else 0)

theorem a_eq_step (n : ℕ) : a n = step a n := by
  rw [a]; rfl

theorem step_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ j, j < n → f j = g j) :
    step f n = step g n := by
  unfold step
  by_cases h5 : n < 5
  · rw [dif_pos h5, dif_pos h5]
  · rw [dif_neg h5, dif_neg h5]
    have e1 : f (n - 1) = g (n - 1) := h _ (by omega)
    have e4 : f (n - 4) = g (n - 4) := h _ (by omega)
    rw [e1, e4]
    congr 1
    · by_cases hx : Int.natAbs ((n : ℤ) - (g (n - 1) : ℤ)) < n
      · rw [dif_pos hx, dif_pos hx, h _ hx]
      · rw [dif_neg hx, dif_neg hx]
    · by_cases hy : Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ)) < n
      · rw [dif_pos hy, dif_pos hy, h _ hy]
        by_cases hy2 : g (Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ))) < n
        · rw [dif_pos hy2, dif_pos hy2, h _ hy2]
          by_cases hy3 : g (g (Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ)))) < n
          · rw [dif_pos hy3, dif_pos hy3, h _ hy3]
          · rw [dif_neg hy3, dif_neg hy3]
        · rw [dif_neg hy2, dif_neg hy2]
      · rw [dif_neg hy, dif_neg hy]

/-- The first 110 values, computed from the recursion. -/
def T : List ℕ :=
  [1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7,
   7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
   13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
   14, 14, 14, 14, 16]

def t (j : ℕ) : ℕ := T.getD j 0

theorem t_fix : ∀ n, n < 110 → step t n = t n := by decide

theorem a_eq_t : ∀ n, n < 110 → a n = t n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [a_eq_step, step_congr a t n (fun j hj => ih j hj (by omega)), t_fix n hn]

theorem sqrt_half (m v : ℕ) (h1 : (2 * v - 1) * (2 * v - 1) ≤ m)
    (h2 : m < (2 * v + 1) * (2 * v + 1)) (hv : 0 < v) : (Nat.sqrt m + 1) / 2 = v := by
  have s1 := Nat.sqrt_le m
  have s2 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have u : Nat.sqrt m < 2 * v + 1 := by
    apply Nat.lt_of_not_le
    intro hc
    have := Nat.mul_self_le_mul_self hc
    omega
  have l : 2 * v - 1 < Nat.sqrt m + 1 := by
    apply Nat.lt_of_not_le
    intro hc
    have := Nat.mul_self_le_mul_self hc
    omega
  omega

theorem bounds_ok : ∀ n, n < 109 → 3 < n →
    (2 * t n - 1) * (2 * t n - 1) ≤ 8 * (n - 3) ∧ 8 * (n - 3) < (2 * t n + 1) * (2 * t n + 1) ∧
      0 < t n := by decide

theorem agree (n : ℕ) (h1 : 3 < n) (h2 : n < 109) : a n = A002024 (n - 3) := by
  obtain ⟨b1, b2, b3⟩ := bounds_ok n h2 h1
  rw [a_eq_t n (by omega), A002024, sqrt_half _ _ b1 b2 b3]

theorem differ : a 109 ≠ A002024 (109 - 3) := by
  rw [a_eq_t 109 (by decide), A002024,
    sqrt_half (8 * (109 - 3)) 15 (by decide) (by decide) (by decide)]
  decide

end OMA.A087847Proof

open OMA.S_oeis_a087847

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  show (3 < 109 ∧ a 109 ≠ A002024 (109 - 3)) ∧
    ∀ m, (3 < m ∧ a m ≠ A002024 (m - 3)) → 109 ≤ m
  exact ⟨⟨by decide, OMA.A087847Proof.differ⟩, fun m hm =>
    Nat.le_of_not_lt fun hlt => hm.2 (OMA.A087847Proof.agree m hm.1 hlt)⟩
