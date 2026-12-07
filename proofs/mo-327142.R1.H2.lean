import OMAReductions.R_mo_327142_R1
import Mathlib.Topology.Order.IntermediateValue

open Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_327142_R1.H2 := by
  intro U hU g hg hi
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, r, hxI, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨a, hla, hax⟩ := exists_between hxI.1
  obtain ⟨b, hxb, hbr⟩ := exists_between hxI.2
  have hab : a ≤ b := (hax.trans hxb).le
  have sub : Icc a b ⊆ U := fun t ht => hI ⟨hla.trans_le ht.1, ht.2.trans_lt hbr⟩
  have hga := hg.mono sub
  have hxa : x ∈ Icc a b := ⟨hax.le, hxb.le⟩
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rcases hga.strictMonoOn_of_injOn_Icc' hab (hi.mono sub) with hmono | hanti
  · apply Filter.mem_of_superset (Ioo_mem_nhds (hmono ha hxa hax) (hmono hxa hb hxb))
    exact fun _ ht => image_mono sub (intermediate_value_Icc hab hga ⟨ht.1.le, ht.2.le⟩)
  · apply Filter.mem_of_superset (Ioo_mem_nhds (hanti hxa hb hxb) (hanti ha hxa hax))
    exact fun _ ht => image_mono sub (intermediate_value_Icc' hab hga ⟨ht.1.le, ht.2.le⟩)
