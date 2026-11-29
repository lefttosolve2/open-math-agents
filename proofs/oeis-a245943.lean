import OMAStatements.S_oeis_a245943
import Mathlib

/-!
Proof of the row-length conjecture of OEIS A245943.

With s = b + b%2 = 2*(b - b/2) (an even shift) and y = x - s, the map of variation (a,b)
becomes y -> y/2 (y even) and y -> 3*y + 2*(b%2) + a^(a%2) (y odd), the start becomes r and
the halting value becomes 6^(b%2)*a. None of these depends on b except through b%2, so two
variations with equal a and equal parity of b have conjugate trajectories, and in particular
the same row lengths.
-/

namespace OMA.A245943Proof

open OMA.S_oeis_a245943

/-- The conjugated map, depending on b only through e = b % 2. -/
def stepY (a e y : ℤ) : ℤ := if y % 2 = 0 then y / 2 else 3 * y + 2 * e + a ^ (a % 2).toNat

theorem ceil_half (b : ℤ) : ⌈(b : ℚ) / 2⌉ = b - b / 2 := by
  rw [Int.ceil_eq_iff]
  have h : 2 * (b / 2) + b % 2 = b := by omega
  have hm : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hb : (b : ℚ) = 2 * ((b / 2 : ℤ) : ℚ) + ((b % 2 : ℤ) : ℚ) := by
    have h' : ((2 * (b / 2) + b % 2 : ℤ) : ℚ) = (b : ℚ) := by rw [h]
    push_cast at h'; linarith
  rcases hm with hm | hm
  · rw [hm] at hb
    have e : b - b / 2 = b / 2 := by omega
    rw [e, hb]; push_cast; constructor <;> linarith
  · rw [hm] at hb
    have e : b - b / 2 = b / 2 + 1 := by omega
    rw [e, hb]; push_cast; constructor <;> linarith

theorem step_conj (a b y : ℤ) :
    step a b (y + 2 * (b - b / 2)) = stepY a (b % 2) y + 2 * (b - b / 2) := by
  unfold step stepY
  rw [ceil_half]
  have hp : (y + 2 * (b - b / 2)) % 2 = y % 2 := by omega
  rw [hp]
  split_ifs with h
  · omega
  · have : 2 * (b / 2) + b % 2 = b := by omega
    ring_nf
    omega

theorem iter_conj (a b : ℤ) (n : ℕ) (y : ℤ) :
    (step a b)^[n] (y + 2 * (b - b / 2)) = (stepY a (b % 2))^[n] y + 2 * (b - b / 2) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_conj, ih]

theorem start_eq (b : ℤ) (r : ℕ) : start b r = (r : ℤ) + 2 * (b - b / 2) := by
  unfold start; omega

theorem halt_eq (a b : ℤ) : halt a b = 6 ^ (b % 2).toNat * a + 2 * (b - b / 2) := by
  unfold halt; omega

theorem iter_halt (a b : ℤ) (r j : ℕ) :
    (step a b)^[j] (start b r) = halt a b ↔
      (stepY a (b % 2))^[j] (r : ℤ) = 6 ^ (b % 2).toNat * a := by
  rw [start_eq, halt_eq, iter_conj]
  constructor <;> intro h <;> linarith

theorem rowLen_iff (a b : ℤ) (r L : ℕ) :
    RowLen a b r L ↔ 2 ≤ L ∧ (stepY a (b % 2))^[L - 1] (r : ℤ) = 6 ^ (b % 2).toNat * a ∧
      ∀ j, 1 ≤ j → j < L - 1 → (stepY a (b % 2))^[j] (r : ℤ) ≠ 6 ^ (b % 2).toNat * a := by
  unfold RowLen
  simp only [iter_halt, ne_eq]

end OMA.A245943Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245943.main := by
  intro a b b' hb r _ L
  rw [OMA.A245943Proof.rowLen_iff, OMA.A245943Proof.rowLen_iff, hb]
