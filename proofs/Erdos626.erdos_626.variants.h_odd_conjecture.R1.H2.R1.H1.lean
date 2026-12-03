import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1
import Mathlib

-- Step Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1

/-!
Bridge. Given `ε > 0`, take `r = max (m + 1) (⌈1 / ε⌉ + 1)`, so `1 / r < ε`. For `n ≥ max N 1`,
taking `(r (m + 1))`-th roots in `n ^ (2 r - (m + 1)) ≤ h ^ (r (m + 1))` gives
`n ^ (2 / (m + 1) - 1 / r) ≤ h`, and `n ^ (2 / (m + 1) - ε)` is smaller because `n ≥ 1`.
-/

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1
  intro h m hm hm5 ε hε
  set r : ℕ := max (m + 1) (⌈1 / ε⌉₊ + 1) with hrdef
  have hr1 : m + 1 ≤ r := le_max_left _ _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr : 1 / ε < (r : ℝ) := by
    have : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at this
    linarith [Nat.le_ceil (1 / ε)]
  have hinv : 1 / (r : ℝ) ≤ ε := by
    rw [div_le_iff₀ hrpos]
    rw [div_lt_iff₀ hε] at hr
    linarith
  obtain ⟨N, hN⟩ := h m hm hm5 r hr1
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast (le_of_max_le_right hn)
  set E : ℝ := (Erdos626.h m n : ℝ) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hc : X ^ (2 * r - (m + 1)) ≤ E ^ (r * (m + 1)) := by
    rw [hX, hE]; exact_mod_cast h1
  have hB : (0 : ℝ) < ((r * (m + 1) : ℕ) : ℝ) := by push_cast; positivity
  have hroot : (X ^ (2 * r - (m + 1))) ^ (1 / ((r * (m + 1) : ℕ) : ℝ)) ≤
      (E ^ (r * (m + 1))) ^ (1 / ((r * (m + 1) : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hc (by positivity)
  have hr1' : (E ^ (r * (m + 1))) ^ (1 / ((r * (m + 1) : ℕ) : ℝ)) = E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0, mul_one_div_cancel hB.ne', Real.rpow_one]
  have hexp : ((2 * r - (m + 1) : ℕ) : ℝ) * (1 / ((r * (m + 1) : ℕ) : ℝ)) =
      2 / ((m : ℝ) + 1) - 1 / (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hr2 : (X ^ (2 * r - (m + 1))) ^ (1 / ((r * (m + 1) : ℕ) : ℝ)) =
      X ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp]
  rw [hr1', hr2] at hroot
  calc X ^ (2 / ((m : ℝ) + 1) - ε) ≤ X ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    _ ≤ E := hroot
