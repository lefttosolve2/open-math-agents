import OMAStatements.S_mo_78215
import Mathlib.Tactic.Simproc.Factors

-- Problem: Euclid-style prime chains (MathOverflow 78215)
-- Upstream: formal-conjectures statements/mo-78215.lean (declaration OMA.S_mo_78215.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Each product is evaluated, each prime factor list is computed by the primeFactorsList simproc,
-- and the finite set equalities are decided. For the wrong -1 step: 67 does not divide
-- 2*3*5*7*11*47*151*719 - 1 = 11787336329, while 11787336331 = 67 * 79 * 1249 * 1783.

namespace OMA.P78215

open OMA.S_mo_78215

theorem step (S T : Finset ℕ) (n : ℕ) (hS : (∏ p ∈ S, p) = n + 1)
    (h : S ∪ (Nat.primeFactorsList n).toFinset = T) : stepMinus S = T := by
  rw [stepMinus, hS, Nat.add_sub_cancel, Nat.primeFactors]; exact h

theorem s1 : stepMinus {5, 7} = {2, 5, 7, 17} :=
  step _ _ 34 (by decide) (by simp only [Nat.primeFactorsList_ofNat]; decide)

theorem s2 : stepMinus {2, 5, 7, 17} = {2, 5, 7, 17, 29, 41} :=
  step _ _ 1189 (by decide) (by simp only [Nat.primeFactorsList_ofNat]; decide)

theorem s3 : stepMinus {5, 11} = {2, 3, 5, 11} :=
  step _ _ 54 (by decide) (by simp only [Nat.primeFactorsList_ofNat]; decide)

theorem s4 : stepMinus {2, 3, 5, 11} = {2, 3, 5, 7, 11, 47} :=
  step _ _ 329 (by decide) (by simp only [Nat.primeFactorsList_ofNat]; decide)

theorem s5 : stepMinus {2, 3, 5, 7, 11, 47} = {2, 3, 5, 7, 11, 47, 151, 719} :=
  step _ _ 108569 (by decide) (by simp only [Nat.primeFactorsList_ofNat]; decide)

theorem prod8 : (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) = 11787336330 := by
  decide

theorem s6 : stepMinus {2, 3, 5, 7, 11, 47, 151, 719} ≠
    {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} := by
  intro h
  have h67 : 67 ∈ stepMinus {2, 3, 5, 7, 11, 47, 151, 719} := by rw [h]; decide
  rw [stepMinus, prod8, Finset.mem_union, Nat.mem_primeFactors] at h67
  rcases h67 with h67 | ⟨-, hd, -⟩
  · revert h67; decide
  · revert hd; decide

theorem s7 : stepPlus {2, 3, 5, 7, 11, 47, 151, 719} =
    {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} := by
  rw [stepPlus, prod8, Nat.primeFactors]
  simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat]
  decide

end OMA.P78215

open OMA.P78215 in
theorem OMA.solution : type_of% @OMA.S_mo_78215.main :=
  ⟨s1, s2, s3, s4, s5, s6, s7⟩
