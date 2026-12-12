import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TernaryExpandingBlocks

theorem repeated_block (x e : ℕ → ℤ)
    (step : ∀ t, 3 * x (t + 1) = 4 * x t + 7 * e t)
    (i j k : ℕ) (same : ∀ t < k, e (i + t) = e (j + t)) :
    (3 : ℤ)^k * (x (j + k) - x (i + k)) = 4^k * (x j - x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun t ht => same t (by omega))
    have si := step (i + k)
    have sj := step (j + k)
    have sd : 3 * (x (j + k + 1) - x (i + k + 1)) =
        4 * (x (j + k) - x (i + k)) := by
      rw [same k (by omega)] at si
      omega
    rw [pow_succ, pow_succ]
    change 3 ^ k * 3 * (x (j + k + 1) - x (i + k + 1)) =
      4 ^ k * 4 * (x j - x i)
    linear_combination (3 : ℤ)^k * sd + 4 * prev

theorem repeated_block_dvd (x e : ℕ → ℤ)
    (step : ∀ t, 3 * x (t + 1) = 4 * x t + 7 * e t)
    (i j k : ℕ) (same : ∀ t < k, e (i + t) = e (j + t)) :
    (3 : ℤ)^k ∣ x j - x i := by
  have h : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
  apply ((h.pow_left).pow_right : IsCoprime ((3 : ℤ)^k) (4^k)).dvd_of_dvd_mul_left
  exact ⟨_, (repeated_block x e step i j k same).symm⟩

theorem growth (x e : ℕ → ℤ)
    (step : ∀ t, 3 * x (t + 1) = 4 * x t + 7 * e t)
    (bit : ∀ t, e t ≤ 1) (t : ℕ) :
    (3 : ℤ)^t * (x t + 7) ≤ 4^t * (x 0 + 7) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : 3 * (x (t + 1) + 7) ≤ 4 * (x t + 7) := by
      have ht := step t
      have hb := bit t
      omega
    rw [pow_succ, pow_succ]
    calc
      3 ^ t * 3 * (x (t + 1) + 7) ≤ 3 ^ t * (4 * (x t + 7)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 4 * (3 ^ t * (x t + 7)) := by ring
      _ ≤ 4 ^ t * 4 * (x 0 + 7) := by
        simpa [show (4 : ℤ) * (4 ^ t * (x 0 + 7)) = 4 ^ t * 4 * (x 0 + 7) by ring]
          using mul_le_mul_of_nonneg_left ih (show (0 : ℤ) ≤ 4 by decide)

#print axioms repeated_block_dvd
#print axioms growth

end TernaryExpandingBlocks
