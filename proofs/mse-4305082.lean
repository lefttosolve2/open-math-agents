import OMAStatements.S_mse_4305082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4305082.main := by
  intro a d ha hd
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (a + d) * (1 + d * (t + 1))) ?_ ?_
  · intro x y h
    simp only at h
    have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a + d) h
    have h2 : d * (x + 1) = d * (y + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hd h2
    omega
  · intro t
    have hpos := Nat.mul_pos hd (by omega : 0 < t + 1)
    simp only [Set.mem_setOf_eq]
    refine ⟨⟨1 + (a + d) * (t + 1), by ring⟩, ?_, ?_⟩
    · have h2 : 2 ≤ a + d := by omega
      have h3 : 2 ≤ 1 + d * (t + 1) := by omega
      nlinarith
    · intro hp
      rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
