import OMAStatements.S_mo_231671
import Mathlib
open OMA.S_mo_231671 in
theorem OMA.solution : type_of% @OMA.S_mo_231671.main := by
  intro n points k ⟨t0, h0, hu⟩ tour ht other ho
  classical
  have hne : (tours n).Nonempty := by
    unfold tours
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (tours n) (tourLength points) hne
  have hmo : locallyOptimal points k m := ⟨hm, fun o ho _ => hmin o ho⟩
  have := hu m hmo
  have h2 := hu tour ht
  rw [h2, ← this] at *
  exact hmin other ho
