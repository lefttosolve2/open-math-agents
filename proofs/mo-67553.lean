import OMAStatements.S_mo_67553
import Mathlib

/-!
# Proof of MO 67553: Identity behind the product rule and covariance formula

1. Proves `(fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b` by `ring`.
2. Sums over `i : Fin n` (`0 < n`), expands bilinear sums, and divides by `n` via `field_simp`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  refine ⟨?_, ?_⟩
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    set S₁ : ℝ := ∑ i : Fin n, f i
    set S₂ : ℝ := ∑ i : Fin n, g i
    have hsum : (∑ i : Fin n, (f i - S₁ / n) * (g i - S₂ / n)) =
        (∑ i : Fin n, f i * g i) - S₁ * S₂ / n := by
      have hexp : (fun i : Fin n => (f i - S₁ / n) * (g i - S₂ / n)) =
          (fun i : Fin n => f i * g i - (S₁ / n) * g i - (S₂ / n) * f i + (S₁ / n) * (S₂ / n)) := by
        ext i; ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change (∑ i : Fin n, f i * g i) - S₁ / ↑n * S₂ - S₂ / ↑n * S₁ + ↑n * (S₁ / ↑n * (S₂ / ↑n)) =
        (∑ i : Fin n, f i * g i) - S₁ * S₂ / ↑n
      field_simp [hn0]
      ring
    rw [hsum]
    field_simp [hn0]
