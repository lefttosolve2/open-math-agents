import OMAStatements.S_mo_256450
import Mathlib

namespace OMA.B256450

open OMA.S_mo_256450

def alt : ℤ → ℝ := fun n => if Even n then 0 else 1

theorem shift_shift_alt : shift (shift alt) = alt := by
  funext n
  simp only [shift, alt]
  simp only [Int.even_add_one, not_not]

theorem alt_ne : alt ≠ shift alt := by
  intro h
  have := congrFun h 0
  simp [alt, shift] at this

end OMA.B256450

open OMA.S_mo_256450 OMA.B256450 in
theorem OMA.solution : type_of% @OMA.S_mo_256450.main := by
  intro h
  have key := h Unit (fun _ => {alt, shift alt}) (fun _ => ⟨alt, by simp⟩)
    (fun _ => (Set.toFinite _).isClosed)
    (fun _ _ => Subsingleton.measurableSet)
    (fun _ => by
      rw [Set.image_pair, shift_shift_alt, Set.pair_comm])
  obtain ⟨f, -, hf, hc⟩ := key
  set x0 : ℤ → Unit := fun _ => () with hx0
  have hs : shift x0 = x0 := Subsingleton.elim _ _
  have e := congrFun hc x0
  rw [Function.comp_apply, Function.comp_apply, hs] at e
  rcases hf x0 with h1 | h1
  · rw [h1] at e
    exact alt_ne e
  · simp only [Set.mem_singleton_iff] at h1
    rw [h1, shift_shift_alt] at e
    exact alt_ne e.symm
