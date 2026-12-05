import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230

namespace OMA.P_arxiv_2306_09230

open Finset

theorem vanish (l : ℚ) (k i0 : ℕ) (hi : i0 ∈ Icc 1 k)
    (h0 : (((i0 : ℚ) - 1) * l - 4) * (((i0 : ℚ) - 2) * l - 5) * (((i0 : ℚ) - 2) * l - 6) = 0) :
    dimY l k = 0 := by
  unfold dimY
  rw [Finset.prod_eq_zero hi (by rw [h0, zero_div]), mul_zero]

end OMA.P_arxiv_2306_09230

open Finset OMA.P_arxiv_2306_09230 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [dimYstar, dimY]; rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · intro k hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact vanish _ k 5 (mem_Icc.mpr ⟨by norm_num, by omega⟩) (by norm_num)
    · exact vanish _ k 6 (mem_Icc.mpr ⟨by norm_num, by omega⟩) (by norm_num)
    · exact vanish _ k 4 (mem_Icc.mpr ⟨by norm_num, by omega⟩) (by norm_num)
    · exact vanish _ k 6 (mem_Icc.mpr ⟨by norm_num, by omega⟩) (by norm_num)
    · exact vanish _ k 7 (mem_Icc.mpr ⟨by norm_num, by omega⟩) (by norm_num)
  · simp only [dimYstar, dimY]; rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
  · simp only [dimYstar, dimY]; rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) from rfl]; norm_num [Nat.factorial]
