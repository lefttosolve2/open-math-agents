import OMAStatements.S_mo_466066
import Mathlib

open OMA.S_mo_466066 in
theorem OMA.solution : type_of% @OMA.S_mo_466066.main := by
  intro d ι _ _ c e s
  ext x
  simp only [Set.mem_iUnion]
  change (Finset.univ.image (term c e x)).max' _ = 0 ↔ _
  constructor
  · intro h
    have hm := Finset.max'_mem (Finset.univ.image (term c e x)) (Finset.univ_nonempty.image _)
    rw [h, Finset.mem_image] at hm
    obtain ⟨i, -, hi⟩ := hm
    refine ⟨i, fun j => ?_, hi⟩
    rw [← h]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · rintro ⟨i, hall, hi⟩
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hall j
    · rw [← hi]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
