import OMAStatements.S_mo_455721

namespace OMA.P_mo_455721

open OMA.S_mo_455721

theorem solution : type_of% @OMA.S_mo_455721.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [mul, inverse]
  · have h5 : ballOne = {(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} := by
      simp only [ballOne, generators, Finset.image_insert, Finset.image_singleton,
        Finset.insert_union, Finset.singleton_union]
      norm_num [inverse]
    rw [h5]
    decide
  · have h5 : ballOne = {(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} := by
      simp only [ballOne, generators, Finset.image_insert, Finset.image_singleton,
        Finset.insert_union, Finset.singleton_union]
      norm_num [inverse]
    rw [h5]
    decide

end OMA.P_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main :=
  OMA.P_mo_455721.solution
