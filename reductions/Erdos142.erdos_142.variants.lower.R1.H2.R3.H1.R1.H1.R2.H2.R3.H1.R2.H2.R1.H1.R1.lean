import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1
import Mathlib

-- Reduction of the base U^4 density-increment step for five-term progressions.
-- Credit: @khaledyusuf44

/-!
# The analytic U^4 increment and its elementary counting bridge

The hard input is the `k = 5` case of the quantitative inverse-theorem/density-increment
machinery of Leng--Sah--Sawhney.  We isolate it in `H1` in balanced-function form: a large
four-dimensional Gowers cube sum produces a long arithmetic progression on which the balanced
function has positive average.  This statement has no set-density conclusion.

`H2` is the elementary bridge from that positive balanced average to the exact relative-density
inequality in the target.  It is deliberately stated for an arbitrary increment `eps`; its proof
is only an evaluation of the balanced sum on a progression contained in `[0,N)` followed by
division by its positive length.

References:
* J. Leng, A. Sah, M. Sawhney, *Improved bounds for five-term arithmetic progressions*,
  arXiv:2312.10776, Theorem 1.3 and Proposition 3.1.
* J. Leng, A. Sah, M. Sawhney, *Improved Bounds for Szemeredi's Theorem*,
  arXiv:2402.17995, Theorem 3.2 and Lemmas 3.7--3.8.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1

open Finset Real

/-- Quantitative `U^4` inverse/density-increment input, with the conclusion expressed as a
positive average of the balanced function rather than as a density inequality. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      Nat.Prime p → 5 * N < p → p ≤ 2 * 5 * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (((A.card : ℝ) / (N : ℝ)) ^ 5 / (128 * (5 : ℝ) ^ 4)) ^ (2 ^ (5 - 1)) * (p : ℝ) ^ 5 ≤
        ∑ x : ZMod p, ∑ h : Fin (5 - 1) → ZMod p, ∏ ω : Fin (5 - 1) → Bool,
          ((if (x + ∑ j : Fin (5 - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            ((A.card : ℝ) / (N : ℝ)) *
              (if (x + ∑ j : Fin (5 - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q *
            ((A.card : ℝ) / (N : ℝ)) * (N' : ℝ) ≤
          ∑ i ∈ Finset.range N',
            ((if (((a + i * d : ℕ) : ZMod p).val) ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (((a + i * d : ℕ) : ZMod p).val) < N then (1 : ℝ) else 0))

/-- Evaluation of the balanced-function sum on a non-wrapping arithmetic progression. -/
def H2 : Prop :=
  ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ) (a d N' : ℕ) (eps : ℝ),
    A ⊆ Finset.range N → N < p → 0 < N' → a + (N' - 1) * d < N →
    eps * ((A.card : ℝ) / (N : ℝ)) * (N' : ℝ) ≤
      ∑ i ∈ Finset.range N',
        ((if (((a + i * d : ℕ) : ZMod p).val) ∈ A then (1 : ℝ) else 0) -
          ((A.card : ℝ) / (N : ℝ)) *
            (if (((a + i * d : ℕ) : ZMod p).val) < N then (1 : ℝ) else 0)) →
    (1 + eps) * ((A.card : ℝ) / (N : ℝ)) ≤
      (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1.H1 := by
  intro hcore hbridge
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hcore⟩ := hcore
  refine ⟨C, c, B, q, hC, hc, hc1, hB, ?_⟩
  intro N p _ A hA hApos _ hp hpN hp2 hlogN hU4
  obtain ⟨a, d, N', hd, hN'pos, hfit, hlength, hsum⟩ :=
    hcore N p A hA hApos hp hpN hp2 hlogN hU4
  refine ⟨a, d, N', hd, hN'pos, hfit, hlength, ?_⟩
  exact hbridge N p A a d N'
    (c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q)
    hA (by omega) hN'pos hfit hsum

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1
