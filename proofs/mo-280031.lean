import OMAStatements.S_mo_280031
import Mathlib

/-!
# Proof of mo-280031

Uses only the first two coordinates `0, 1 : Fin n` (`2 ≤ n`). If `a 0 = 0 ∧ a 1 = 0`, takes
the first standard basis vector `Pi.single 0 1`; otherwise takes `x 0 = a 1`, `x 1 = -a 0`,
and `x i = 0` for `i ≥ 2`. Both choices satisfy `∑ i, a i * x i = 0` and
`|x i| ≤ 1 + 2 * ∑ j, |a j|`.
-/

open OMA.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  by_cases hz : a i0 = 0 ∧ a i1 = 0
  · let x : Fin n → ℤ := fun i => if i = i0 then 1 else 0
    refine ⟨x, ⟨i0, by simp [x]⟩, ?_, ?_⟩
    · rw [Finset.sum_eq_single i0]
      · simp [x, hz.1]
      · intro i _ hi
        simp [x, hi]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    · intro i
      have hnonneg : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      dsimp only [x]
      split_ifs <;> simp <;> linarith
  · let x : Fin n → ℤ := fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0
    refine ⟨x, ?_, ?_, ?_⟩
    · by_cases ha0 : a i0 = 0
      · have ha1 : a i1 ≠ 0 := fun h => hz ⟨ha0, h⟩
        exact ⟨i0, by simp [x, ha1]⟩
      · exact ⟨i1, by simp [x, h01.symm, ha0]⟩
    · have hsum : ∑ i : Fin n, a i * x i =
          a i0 * x i0 + ∑ i ∈ Finset.univ.erase i0, a i * x i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      have hsum2 : ∑ i ∈ Finset.univ.erase i0, a i * x i =
          a i1 * x i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, a i * x i := by
        rw [← Finset.add_sum_erase _ _ hi1_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, a i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        simp [x, hi.1, hi.2.1]
      rw [hsum, hsum2, hrest, add_zero]
      simp [x, h01.symm]
      ring
    · intro i
      have h0_le : |a i0| ≤ ∑ j : Fin n, |a j| :=
        Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i0)
      have h1_le : |a i1| ≤ ∑ j : Fin n, |a j| :=
        Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i1)
      have hnonneg : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      dsimp only [x]
      split_ifs
      · linarith
      · rw [abs_neg]; linarith
      · simp; linarith
