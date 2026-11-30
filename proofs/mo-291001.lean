import OMAStatements.S_mo_291001
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic

-- Problem: tensor products of noetherian domains (MathOverflow 291001)
-- Credit: @yhay81
-- A finite-dimensional domain has all nonzero elements units, so the multiplication map
-- L ⊗ L → L would be injective, giving n² ≤ n for n = [L : K] > 1.

open OMA.S_mo_291001 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ hfin hn hD
  let f := Algebra.TensorProduct.lmul' (S := L) K
  have hinj : Function.Injective f.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hu := (FiniteDimensional.isUnit K hne).map f
    rw [show f x = 0 from hx] at hu
    exact not_isUnit_zero hu
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_tensorProduct] at h
  nlinarith
