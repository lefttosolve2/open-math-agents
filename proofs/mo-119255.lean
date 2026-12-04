import OMAStatements.S_mo_119255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hiso ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hH
    have hinj := hH (g.comp f) (hg.comp hf)
    have hfi : Function.Injective f := fun a b h => hinj (by simp [h])
    exact hiso.false (MulEquiv.ofBijective f ⟨hfi, hf⟩)
  · intro hC
    have hsurj := hC (j.comp i) (hj.comp hi)
    have hjs : Function.Surjective j := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨i x, hx⟩
    exact hiso.false (MulEquiv.ofBijective j ⟨hj, hjs⟩).symm
  · intro hH
    have hinj := hH (f.comp g) (hf.comp hg)
    have hgi : Function.Injective g := fun a b h => hinj (by simp [h])
    exact hiso.false (MulEquiv.ofBijective g ⟨hgi, hg⟩).symm
  · intro hC
    have hsurj := hC (i.comp j) (hi.comp hj)
    have his : Function.Surjective i := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨j x, hx⟩
    exact hiso.false (MulEquiv.ofBijective i ⟨hi, his⟩)
