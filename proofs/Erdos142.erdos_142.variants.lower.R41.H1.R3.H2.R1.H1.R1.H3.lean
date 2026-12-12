import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R41.H1.R3.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R41.H1.R3.H2.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter Real
open Real
open scoped Pointwise


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1.H3 := by
  intro A
  suffices Finset.addEnergy A A ≤ ((A ×ˢ A) ×ˢ A).card by
    rw [Finset.card_product, Finset.card_product, ← sq, ← pow_succ] at this
    exact_mod_cast this
  unfold Finset.addEnergy
  apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1))
  · intro x hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_product.mpr ⟨hp, (Finset.mem_product.mp hq).1⟩
  · rintro ⟨p, c, d⟩ hx ⟨q, e, f⟩ hy h
    change (p, c) = (q, e) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hd : d = f := Nat.add_left_cancel
      ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    rw [hd]
