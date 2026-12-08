import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1
import Mathlib

abbrev mono {V : ℕ} (G : SimpleGraph (Fin V)) (S : Finset (Fin V)) : Prop :=
  G.IsClique (S : Set (Fin V)) ∨ Gᶜ.IsClique (S : Set (Fin V))

-- Step Erdos1029.erdos_1029.R2.H1.R1.H1: weighted averaging over a graph family. Exchanging the order
-- of summation, the sum over k-sets S of the weight of the graphs in which S is monochromatic equals
-- the sum over graphs of their weight times their number of monochromatic k-sets. If every graph had
-- more than B monochromatic k-sets, this sum would be at least (B + 1) times the positive total
-- weight, contradicting the hypothesis.

namespace OMAStepE1029Averaging

open Finset SimpleGraph
open scoped Classical

theorem averaging (V k B T : ℕ) (g : Fin T → SimpleGraph (Fin V)) (w : Fin T → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hW : 0 < ∑ ω, w ω)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin V)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
         mono (g ω) S), w ω) ≤
      (B : ℝ) * (∑ ω, w ω)) :
    ∃ ω : Fin T,
      (((Finset.univ : Finset (Fin V)).powersetCard k).filter
        (fun S : Finset (Fin V) =>
          mono (g ω) S)).card ≤ B := by
  by_contra hcon
  push_neg at hcon
  have hdc : (∑ S ∈ (Finset.univ : Finset (Fin V)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
         mono (g ω) S), w ω) =
      ∑ ω, w ω * ((((Finset.univ : Finset (Fin V)).powersetCard k).filter
        (fun S : Finset (Fin V) =>
          mono (g ω) S)).card : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlow : ((B : ℝ) + 1) * (∑ ω, w ω) ≤ ∑ ω, w ω *
      ((((Finset.univ : Finset (Fin V)).powersetCard k).filter
        (fun S : Finset (Fin V) =>
          mono (g ω) S)).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 : ((B : ℝ) + 1) ≤ ((((Finset.univ : Finset (Fin V)).powersetCard k).filter
        (fun S : Finset (Fin V) =>
          mono (g ω) S)).card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hcon ω)
    nlinarith [hw ω]
  rw [hdc] at hsum
  linarith

end OMAStepE1029Averaging

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R1.H1 :=
  fun V k B T g w hw hW hsum => OMAStepE1029Averaging.averaging V k B T g w hw hW hsum
