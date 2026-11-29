import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H2

Cover the cubic `W0`-V-pair set by the fibers over `p ∈ W0` and apply pigeonhole.

Credit: @DPS0340
-/

namespace Proof45944R3H2

open EuclideanGeometry
open scoped Classical

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H2 := by
  intro η hη S W0 hS1 hW0 B hV0
  let V := (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)
  let fib : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    fun p => (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ p ∈ P.1 ∧ p ∈ P.2)
  have hcov : V ⊆ W0.biUnion fib := by
    intro P hP
    obtain ⟨hmem, hne, p, hpW0, hp1, hp2⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_biUnion.mpr ⟨p, hpW0, Finset.mem_filter.mpr ⟨hmem, hne, hp1, hp2⟩⟩
  have hcard : V.card ≤ ∑ p ∈ W0, (fib p).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcardR : (V.card : ℝ) ≤ ∑ p ∈ W0, ((fib p).card : ℝ) := by exact_mod_cast hcard
  by_contra hnot
  push Not at hnot
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hVpos : (0 : ℝ) < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hV0
  have hW0ne : W0.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hcardR
    linarith
  have hsum_lt : ∑ p ∈ W0, ((fib p).card : ℝ) < ∑ _p ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hW0ne hnot
  have hW0le : (W0.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hW0
  have hconst : ∑ _p ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 ≤ (η ^ 3 / 2) * (S.card : ℝ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (W0.card : ℝ) * ((η ^ 3 / 2) * (S.card : ℝ) ^ 2)
        ≤ (S.card : ℝ) * ((η ^ 3 / 2) * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hW0le (by positivity)
      _ = (η ^ 3 / 2) * (S.card : ℝ) ^ 3 := by ring
  linarith

end Proof45944R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H2 :=
  Proof45944R3H2.h2
