import OMAStatements.S_mo_337620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  have key : ∀ n : ℤ, b d d = n → OMA.S_mo_337620.transform b d d = d + n • d := by
    intro n h
    unfold OMA.S_mo_337620.transform
    rw [h]
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have h1 : OMA.S_mo_337620.transform b d d = 0 := by
      rw [key _ h]
      simp
    have h0 : OMA.S_mo_337620.transform b d 0 = 0 := by
      unfold OMA.S_mo_337620.transform
      simp
    exact ⟨h1, fun hinj => hd (hinj (h1.trans h0.symm))⟩
  · rw [key _ h, neg_smul, two_smul]
    abel
