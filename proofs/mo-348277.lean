import OMAStatements.S_mo_348277
import Mathlib
open OMA.S_mo_348277 Filter Topology Set
theorem OMA.solution : type_of% @OMA.S_mo_348277.main := by
  intro E _ _ _ _ _ _ _ _ ι p hp b c _ h K hK
  have eqc : UniformEquicontinuous (fun n x => proj b c n x) := by
    apply WithSeminorms.banach_steinhaus
    · exact hp
    · intro k x
      exact (((hp.continuous_seminorm k).continuousAt).tendsto.comp (h x)).bddAbove_range
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  intro u hu x hx
  obtain ⟨v,hv,hvu⟩ := comp_mem_uniformity_sets hu
  obtain ⟨w,hw,hwv⟩ := comp_mem_uniformity_sets hv
  have he := eqc.equicontinuous x
  have hloc := he v hv
  have hleft : ∀ᶠ y in 𝓝 x, (y,x) ∈ w := mem_nhds_right x hw
  have hlim : ∀ᶠ n in atTop, (x,proj b c n x) ∈ w := (h x).eventually (mem_nhds_left x hw)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem hleft hloc), ?_⟩
  filter_upwards [hlim] with n hn y hy
  exact hvu ⟨proj b c n x, hwv ⟨x, hy.1, hn⟩, hy.2 n⟩
