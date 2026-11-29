import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Color-Class Pigeonhole (`R2.H1.R4.H2.R1.H1`)

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1` by fiberwise
partition of `L` over `Finset.range q` and maximizing color-class cardinality.
-/

namespace OMA.R_Erdos142_R2_H1_R4_H2_R1_H1Helper

open Finset
open scoped Classical

theorem color_class_pigeonhole :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1 := by
  intro L q f hq hf
  have hne : (Finset.range q).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum : L.card = ∑ col ∈ Finset.range q, (L.filter (fun x => f x = col)).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_range.mpr (hf x hx)
  obtain ⟨col, hcol_mem, hcol_max⟩ :=
    Finset.exists_max_image (Finset.range q) (fun c => (L.filter (fun x => f x = c)).card) hne
  refine ⟨col, Finset.mem_range.mp hcol_mem, ?_⟩
  calc L.card
      = ∑ c ∈ Finset.range q, (L.filter (fun x => f x = c)).card := hsum
    _ ≤ ∑ _c ∈ Finset.range q, (L.filter (fun x => f x = col)).card :=
        Finset.sum_le_sum fun c hc => hcol_max c hc
    _ = q * (L.filter (fun x => f x = col)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end OMA.R_Erdos142_R2_H1_R4_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1 :=
  OMA.R_Erdos142_R2_H1_R4_H2_R1_H1Helper.color_class_pigeonhole
