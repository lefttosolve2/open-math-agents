import OMAStatements.S_mo_280031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  have hS : ∀ i, |a i| ≤ ∑ j : Fin n, |a j| := fun i =>
    Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hS0 : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  by_cases ha : a i0 = 0
  · refine ⟨Pi.single i0 1, ⟨i0, by simp⟩, ?_, fun i => ?_⟩
    · simp [Pi.single_apply, ha]
    · rw [Pi.single_apply]
      split_ifs
      · simp; linarith
      · simp; linarith
  · refine ⟨fun i => a i1 * (Pi.single i0 (1:ℤ) : Fin n → ℤ) i - a i0 * (Pi.single i1 (1:ℤ) : Fin n → ℤ) i, ⟨i1, ?_⟩, ?_, fun i => ?_⟩
    · simp [h01, ha]
    · simp only [Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · dsimp only
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs with h1 h2 h2
      · exact absurd (h2.symm.trans h1) h01
      · simp; linarith [hS i1]
      · simp; linarith [hS i0]
      · simp; linarith
