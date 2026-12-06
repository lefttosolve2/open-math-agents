import OMAStatements.S_mo_43555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  intro n p history actual maxSize pastCost T B _ _ _ _ hex
  classical
  let s := Finset.univ.filter (fun b : Fin n => OMA.S_mo_43555.feasible actual b maxSize pastCost T B)
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, by simp [s, hb]⟩
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image (fun b => OMA.S_mo_43555.relativeEntropyAfter p history b) hs
  refine ⟨b, by simpa [s] using hb, fun b' hb' => hmax b' (by simp [s, hb'])⟩
