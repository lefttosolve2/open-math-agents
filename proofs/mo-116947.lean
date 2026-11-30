import OMAStatements.S_mo_116947
import Mathlib

open OMA.S_mo_116947

private theorem mass_single (x : ℝ) (n : ℕ) :
    massOf (Finsupp.single x n) = n := by
  simp [massOf]

private theorem mass_add (D E : ℝ →₀ ℕ) :
    massOf (D + E) = massOf D + massOf E := by
  simp [massOf, Finsupp.sum_add_index]

private theorem moment_single (x : ℝ) (n : ℕ) :
    momentOf (Finsupp.single x n) = (n : ℝ) * x := by
  simp [momentOf]

private theorem moment_add (D E : ℝ →₀ ℕ) :
    momentOf (D + E) = momentOf D + momentOf E := by
  simp [momentOf, Finsupp.sum_add_index, Nat.cast_add, add_mul]

private theorem mass_compress (D : ℝ →₀ ℕ) :
    massOf (compress D) = massOf D := by
  simp [compress, mass_single]

private theorem zero_of_mass_zero (D : ℝ →₀ ℕ) (h : massOf D = 0) :
    D = 0 := by
  apply Finsupp.ext
  intro x
  by_cases hz : D x = 0
  · simpa [hz]
  have hx : D x ≤ massOf D := by
    unfold massOf
    simpa only [Finsupp.sum] using Finset.single_le_sum
      (fun y hy => Nat.zero_le (D y)) (Finsupp.mem_support_iff.mpr
        hz)
  simp only [h] at hx
  omega

private theorem moment_compress (D : ℝ →₀ ℕ) :
    momentOf (compress D) = momentOf D := by
  simp only [compress, moment_single, center]
  by_cases h : massOf D = 0
  · have hzero := zero_of_mass_zero D h
    simp [hzero, momentOf, massOf]
  · have hreal : (massOf D : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp


private theorem center_add_comp (D E : ℝ →₀ ℕ) :
    center (D+E) = center (compress D + compress E) := by
  have hm : massOf (D+E) = massOf (compress D + compress E) := by
    simp only [mass_add, mass_compress]
  have hn : momentOf (D+E) = momentOf (compress D + compress E) := by
    simp only [moment_add, moment_compress]
  unfold center
  rw [hm, hn]

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨mass_compress, ?_, ?_⟩
  · intro D E
    have hcenter := center_add_comp D E
    have hmass : massOf (D+E) = massOf (compress D + compress E) := by
      simp only [mass_add, mass_compress]
    calc
      compress (D+E) = Finsupp.single (center (D+E)) (massOf (D+E)) := rfl
      _ = Finsupp.single (center (compress D+compress E))
          (massOf (compress D+compress E)) := by rw [hcenter, hmass]
      _ = compress (compress D+compress E) := rfl
  · intro p q
    have hm : massOf (Finsupp.single p 1 + Finsupp.single q 1) = 2 := by
      simp [mass_add, mass_single]
    have hn : momentOf (Finsupp.single p 1 + Finsupp.single q 1) = p + q := by
      simp [moment_add, moment_single]
    unfold compress center
    rw [hm, hn]
    congr 1
    ring

