import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1
import Mathlib

-- Step Erdos643.erdos_643.parts.ii.R4.H2.R1.H1: hypothesis H1 of reduction Erdos643.erdos_643.parts.ii.R4.H2.R1

/-!
Bridge. Given `ε > 0`, take `m = ⌈1 / ε⌉ + 1`, so `1 / m < ε`; then `m X ≤ C` gives
`X ≤ C / m ≤ ε C`.
-/

namespace OMAE643H1

lemma key (X C m : ℕ) (ε : ℝ) (hε : 0 < ε) (hm : 1 / ε < (m : ℝ)) (h : m * X ≤ C) :
    (X : ℝ) ≤ ε * (C : ℝ) := by
  have h' : (m : ℝ) * X ≤ C := by exact_mod_cast h
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hε] at hm
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith

end OMAE643H1

open scoped Classical in
open OMAE643H1 in
theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H1
  intro h t ht ε hε
  have hm : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  obtain ⟨N, hN⟩ := h t ht (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  exact ⟨N, fun n hn H hH hrep => key _ _ _ ε hε hm (hN n hn H hH hrep)⟩
