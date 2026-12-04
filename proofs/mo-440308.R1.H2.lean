import OMAReductions.R_mo_440308_R1
import Mathlib

-- Step mo-440308.R1.H2: hypothesis H2 of reduction mo-440308.R1

/-!
Isolation of local maxima. Let `U` be an open neighbourhood of `y` on which `f ≤ f y`. Any
`z ∈ U` with `f z = f y` is itself a local maximum, since `U` is a neighbourhood of `z` on
which `f ≤ f z`. The other local maxima form a finite set not containing `y`, which is closed in
a `T1` space; outside it and inside `U`, every `z ≠ y` therefore has `f z < f y`.
-/

open Filter Set Topology in
theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  unfold OMA.R_mo_440308_R1.H2
  intro X _ _ f hfin y hy
  have hF : IsClosed ({z | IsLocalMax f z} \ {y}) := (hfin.diff).isClosed
  have hyF : y ∉ ({z | IsLocalMax f z} \ {y}) := fun h => h.2 rfl
  obtain ⟨U, hUf, hUo, hyU⟩ := eventually_nhds_iff.mp hy
  have hn : U ∩ ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y :=
    Filter.inter_mem (hUo.mem_nhds hyU) (hF.isOpen_compl.mem_nhds hyF)
  have h2 : ∀ᶠ z in 𝓝[≠] y, z ∈ U ∩ ({z | IsLocalMax f z} \ {y})ᶜ :=
    mem_nhdsWithin_of_mem_nhds hn
  have h3 : ∀ᶠ z in 𝓝[≠] y, z ∈ ({y} : Set X)ᶜ := self_mem_nhdsWithin
  filter_upwards [h2, h3] with z hz hzy
  have hle := hUf z hz.1
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hz.2
    refine ⟨?_, hzy⟩
    show ∀ᶠ w in 𝓝 z, f w ≤ f z
    exact Filter.eventually_of_mem (hUo.mem_nhds hz.1) (fun w hw => by rw [heq]; exact hUf w hw)
