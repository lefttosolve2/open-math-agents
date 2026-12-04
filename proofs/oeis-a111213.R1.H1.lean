import OMAReductions.R_oeis_a111213_R1
import Mathlib.NumberTheory.PrimesCongruentOne

theorem OMA.solution : OMA.R_oeis_a111213_R1.H1 := by
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨p, hp, hlarge, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (k := 4) (2 * bound + 1) (by decide)
  have hrem : p % 4 = 1 := by simpa [Nat.ModEq] using hmod
  have hpform : 2 * (2 * (p / 4)) + 1 = p := by omega
  refine ⟨2 * (p / 4), ⟨even_two_mul _, ?_⟩, by omega⟩
  simpa only [hpform] using hp
