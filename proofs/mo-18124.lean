import OMAStatements.S_mo_18124

namespace OMA.X_mo_18124

open OMA.S_mo_18124

theorem char {n : ℕ} (f : ZMod n → ZMod n) :
    FirstRow f ↔ f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y) := by
  constructor
  · rintro ⟨L, h0, hxx, hsym, hinv, htr⟩
    refine ⟨?_, fun y => ?_, fun y => ?_⟩
    · rw [← h0 0, hxx]
    · rw [← h0 y, ← h0 (L 0 y), hinv]
    · have := htr y 0 (-y)
      rw [add_zero, add_neg_cancel] at this
      rw [← h0 y, ← h0 (-y), hsym, this]
  · rintro ⟨h0, hinv, hsym⟩
    refine ⟨fun x y => x + f (y - x), fun y => by simp, fun x => by simp [h0],
      fun x y => ?_, fun x y => ?_, fun t x y => ?_⟩
    · have := hsym (y - x)
      show x + f (y - x) = y + f (x - y)
      rw [this, neg_sub]
      ring
    · show x + f (x + f (y - x) - x) = y
      rw [add_sub_cancel_left, hinv (y - x)]
      ring
    · show t + x + f (t + y - (t + x)) = t + (x + f (y - x))
      rw [add_sub_add_left_eq_sub]
      ring

end OMA.X_mo_18124

open OMA.S_mo_18124 OMA.X_mo_18124 in
theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  refine ⟨fun n _ f => char f, fun x => -x, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · decide
  · decide
  · intro h
    have := ((char (n := 7) _).mp h).2.2 1
    revert this
    decide
