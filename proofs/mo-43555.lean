import OMAStatements.S_mo_43555
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  classical
  intro n p history actual maxSize pastCost T B hT hB hp hpsum hex
  let s : Finset (Fin n) := Finset.univ.filter (fun b => OMA.S_mo_43555.feasible actual b maxSize pastCost T B)
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let f : Fin n → ℝ := fun b => OMA.S_mo_43555.relativeEntropyAfter p history b
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
  intro b' hb'
  apply hmax b'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
