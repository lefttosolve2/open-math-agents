import OMAStatements.S_mo_85040
import Mathlib

open OMA.S_mo_85040

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  refine ⟨fun G _ _ _ f => ⟨fun ⟨hf, hcl⟩ => ⟨hf, fun S => ?_⟩, fun ⟨hf, hS⟩ => ⟨hf, ?_⟩⟩,
    fun G _ _ _ Y _ k => ⟨fun h x => ?_, fun h => ?_⟩⟩
  · have hc : Continuous fun g : G → G => fun x : S => g x :=
      continuous_pi fun x => continuous_apply (x : G)
    refine map_mem_closure hc hcl ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rw [mem_closure_iff_nhds]
    intro s hs
    rw [nhds_pi, Filter.mem_pi'] at hs
    obtain ⟨I, t, ht, hIs⟩ := hs
    have hW : (Set.univ.pi fun x : I => t x) ∈ nhds (fun x : I => f x) :=
      set_pi_mem_nhds Set.finite_univ fun x _ => ht x
    obtain ⟨g, hgW, ⟨n, rfl⟩⟩ := (mem_closure_iff_nhds.mp (hS I)) _ hW
    refine ⟨fun x => x ^ n, hIs ?_, ⟨n, rfl⟩⟩
    intro i hi
    exact hgW ⟨i, hi⟩ (Set.mem_univ _)
  · exact (continuous_apply x).comp (continuous_subtype_val.comp h)
  · exact continuous_induced_rng.mpr (continuous_pi h)
