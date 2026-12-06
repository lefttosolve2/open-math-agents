import OMAReductions.R_oeis_a023189_R1
import Mathlib

open OMA.S_oeis_a023189 in
theorem OMA.solution : OMA.R_oeis_a023189_R1.H1 := by
  intro p
  show recurring 1 p ↔ p ∈ ({{0}} : Finset (Finset ℕ))
  rw [Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, h0, -, -⟩
    apply Finset.Subset.antisymm
    · simpa using hsub
    · simpa using h0
  · rintro rfl
    refine ⟨by simp, by simp, by simp, ?_⟩
    have hP : {a : ℕ | 2 ≤ a ∧ ∀ i < 1, (a + i).Prime ↔ i ∈ ({0} : Finset ℕ)} =
        {a : ℕ | a.Prime} := by
      ext a
      simp only [Set.mem_setOf_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        simpa using (h 0 (by norm_num)).mpr rfl
      · intro ha
        refine ⟨ha.two_le, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        simpa using ha
    rw [hP]
    exact Nat.infinite_setOf_prime
