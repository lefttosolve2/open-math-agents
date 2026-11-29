import OMAStatements.S_mo_179424
import Mathlib

/-!
The determinant is `(x - y)(y - z)(z - x)` modulo `p`, a product of nonzero residues.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  haveI := Fact.mk hp
  have key : ∀ x y : ℕ, x < p → y < p → ((x : ZMod p) = y) → x = y := by
    intro x y hx hy h
    have := (ZMod.natCast_eq_natCast_iff' x y p).mp h
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_179424.points
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hx hy hz
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hyz : y ≠ z := fun h => hbc (by rw [h])
    have hzx : z ≠ x := fun h => hca (by rw [h])
    dsimp only at hD
    have h2 := congrArg (Int.cast : ℤ → ZMod p) hD
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_zero,
      ZMod.natCast_mod, Nat.cast_pow] at h2
    have h3 : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact hxy (key x y hx hy (sub_eq_zero.mp h5))
      · exact hyz (key y z hy hz (sub_eq_zero.mp h5))
    · exact hzx (key z x hz hx (sub_eq_zero.mp h4))
