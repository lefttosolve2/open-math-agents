import OMAStatements.S_mo_217402
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  have hqn : IsCoprime (q * n) f := hq.mul_left hn
  rw [h] at hqn
  obtain ⟨u, v, huv⟩ := hqn
  exact isUnit_iff_exists_inv.mpr ⟨u * m + v, by linear_combination huv⟩
