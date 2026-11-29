import OMAStatements.S_oeis_a224300
import Mathlib

namespace OMA.A224300proof
open OMA.S_oeis_a224300

theorem numl (a : ℤ) (h : Nat.Coprime a.natAbs 7) : ((a : ℚ) / 7).num = a := by
  have := Rat.num_div_eq_of_coprime (a := a) (b := 7) (by norm_num) h
  simpa using this

theorem step (a : ℤ) (h : Nat.Coprime a.natAbs 7) :
    collatzRat ((a : ℚ) / 7) = if (2 : ℤ) ∣ a then (a : ℚ) / 7 / 2 else 3 * ((a : ℚ) / 7) + 1 := by
  unfold collatzRat
  rw [numl a h]

theorem thm : type_of% @OMA.S_oeis_a224300.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := step (-1) (by decide); push_cast at this; rw [show ((-1 / 7 : ℚ)) = -1 / 7 from rfl, this]; norm_num
  · have := step 4 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 2 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 1 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 10 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 5 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 22 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 11 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 40 (by decide); push_cast at this; rw [this]; norm_num
  · have := step 20 (by decide); push_cast at this; rw [this]; norm_num

end OMA.A224300proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224300.main := OMA.A224300proof.thm
