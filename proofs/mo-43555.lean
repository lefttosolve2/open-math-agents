import OMAStatements.S_mo_43555
import Mathlib

open OMA.S_mo_43555 in
theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  intro n p history actual maxSize pastCost T B hT hB hp hsum hex
  classical
  obtain ⟨b0, hb0⟩ := hex
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun b : Fin n => feasible actual b maxSize pastCost T B)
    (fun b => relativeEntropyAfter p history b) ⟨b0, by simp [hb0]⟩
  refine ⟨b, by simpa using hb, fun b' hb' => hmax b' (by simp [hb'])⟩
