import OMAStatements.S_mo_337620
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  refine ⟨fun hd h => ⟨?_, fun hinj => hd (hinj (show OMA.S_mo_337620.transform b d d = OMA.S_mo_337620.transform b d 0 by
    simp [OMA.S_mo_337620.transform, h]))⟩, fun h => ?_⟩
  · simp [OMA.S_mo_337620.transform, h]
  · simp only [OMA.S_mo_337620.transform, h, neg_smul, two_smul]
    abel
