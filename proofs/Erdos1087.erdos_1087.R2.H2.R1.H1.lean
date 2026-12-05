import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1

/-!
Bridge for `R2.H2.R1`: the integer-power bounds `I(P)^m ≤ C |P|^(2m+1)` (for `|P| ≥ 3`)
imply `I(P) ≤ C |P|^(2+ε)`. Given `ε > 0`, take `m = ⌈1/ε⌉` and the same `C ≥ 1`. If
`I > C n^(2+ε)` then `I^m > C^m n^((2+ε)m) ≥ C n^(2m+1)`, a contradiction. Sets with fewer
than three points have no three-point subsets, so `I = 0` there.
-/

namespace OMABridge1087

open Finset Erdos1087
open scoped EuclideanGeometry Classical

theorem bridge (h : ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², 3 ≤ P.card →
      ((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℝ²,
      (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ≤
        C * (P.card : ℝ) ^ (2 + ε) := by
  intro ε hε
  set m : ℕ := ⌈1 / ε⌉₊ with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have hεm : 1 ≤ ε * m := by
    have : 1 / ε ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨C, hC1, hC⟩ := h m hm1
  have hC1r : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  refine ⟨C, by linarith, fun P => ?_⟩
  have hn0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  by_cases h3 : 3 ≤ P.card
  · have hn1 : (1 : ℝ) ≤ P.card := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hb : ((((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ)) ^ m ≤
        (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) := by exact_mod_cast hC P h3
    by_contra hlt
    push Not at hlt
    have hy0 : 0 ≤ (C : ℝ) * (P.card : ℝ) ^ (2 + ε) := by positivity
    have hpow := pow_lt_pow_left₀ hlt hy0 (by omega : m ≠ 0)
    have hexp : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 + ε) * m := by push_cast; nlinarith
    have hnp : (P.card : ℝ) ^ (2 * m + 1) ≤ ((P.card : ℝ) ^ (2 + ε)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
    have hCm : (C : ℝ) ≤ (C : ℝ) ^ m := le_self_pow₀ hC1r (by omega)
    have : (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) ≤
        ((C : ℝ) * (P.card : ℝ) ^ (2 + ε)) ^ m := by
      rw [mul_pow]
      exact mul_le_mul hCm hnp (by positivity) (by positivity)
    linarith
  · have he : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [he]
    simp only [filter_empty, card_empty, Nat.cast_zero]
    positivity

end OMABridge1087

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 :=
  OMABridge1087.bridge
