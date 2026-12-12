import OMAStatements.S_mo_179424
import Mathlib

open OMA.S_mo_179424

theorem OMA.mo179424.cast_inj (p : ℕ) (x y : ℕ) (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  have := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  refine ⟨?_, ?_, ?_⟩
  · rw [points, Finset.card_image_of_injective, Finset.card_range]
    intro x y h
    simpa using congrArg Prod.fst h
  · intro z hz
    simp only [points, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨hx, Nat.mod_lt _ hp0⟩
  · intro a ha b hb c hc hab hbc hca
    simp only [points, Finset.mem_image, Finset.mem_range] at ha hb hc
    obtain ⟨x1, hx1, rfl⟩ := ha
    obtain ⟨x2, hx2, rfl⟩ := hb
    obtain ⟨x3, hx3, rfl⟩ := hc
    have n12 : x1 ≠ x2 := fun h => hab (by rw [h])
    have n23 : x2 ≠ x3 := fun h => hbc (by rw [h])
    have n13 : x1 ≠ x3 := fun h => hca (by rw [h])
    intro h
    have h' := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at h'
    try simp only [ZMod.natCast_mod] at h'
    have key : -(((x1 : ZMod p) - x2) * ((x2 : ZMod p) - x3) * ((x1 : ZMod p) - x3)) = 0 := by
      linear_combination h'
    rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at key
    rcases key with (k | k) | k
    · exact n12 (OMA.mo179424.cast_inj p _ _ hx1 hx2 (sub_eq_zero.mp k))
    · exact n23 (OMA.mo179424.cast_inj p _ _ hx2 hx3 (sub_eq_zero.mp k))
    · exact n13 (OMA.mo179424.cast_inj p _ _ hx1 hx3 (sub_eq_zero.mp k))
