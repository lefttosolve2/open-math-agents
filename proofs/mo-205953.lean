import OMAStatements.S_mo_205953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hmono : StrictMono (fun n : ℕ => 2*n^3+1) := by
    intro a b hab
    have : a^3 < b^3 := Nat.pow_lt_pow_left hab (by norm_num)
    simp only
    omega
  refine ⟨?_, fun n => hmono.le_iff_le⟩
  unfold OMA.S_mo_205953.values
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]

