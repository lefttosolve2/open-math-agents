import OMAStatements.S_mo_234993
import Mathlib

namespace OMAH_mo_234993

open OMA.S_mo_234993

theorem part1 {M : Type} [CommMonoidWithZero M] (N : Type) [MonoidWithZero N] [IsCancelMulZero N]
    [Nontrivial N] (f : M →*₀ N) : PrimeIdeal {x | f x = 0} := by
  refine ⟨by simp, by simp, ?_⟩
  intro x y
  simp only [Set.mem_setOf_eq, map_mul]
  exact mul_eq_zero

open Classical in
noncomputable def chi {M : Type} [CommMonoidWithZero M] (P : Set M) (hP : PrimeIdeal P) :
    M →*₀ ZMod 2 where
  toFun x := if x ∈ P then 0 else 1
  map_zero' := by simp [hP.1]
  map_one' := by simp [hP.2.1]
  map_mul' x y := by
    have h := hP.2.2 x y
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp_all

end OMAH_mo_234993

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  refine ⟨fun N _ _ _ f => OMAH_mo_234993.part1 N f, ?_, ?_⟩
  · intro P
    constructor
    · intro hP
      refine ⟨OMAH_mo_234993.chi P hP, fun x => ?_⟩
      classical
      show (if x ∈ P then (0 : ZMod 2) else 1) = 0 ↔ x ∈ P
      by_cases hx : x ∈ P <;> simp [hx]
    · rintro ⟨χ, hχ⟩
      have h := OMAH_mo_234993.part1 (ZMod 2) χ
      have : {x | χ x = 0} = P := Set.ext fun x => hχ x
      rwa [this] at h
  · refine ⟨{x | x.1 = 0}, ⟨rfl, by simp, ?_⟩, (1, 0), (1, 0), (1, 1), ?_⟩
    · intro x y
      simp only [Set.mem_setOf_eq, Prod.fst_mul]
      exact mul_eq_zero
    · refine ⟨by simp, by simp, by simp, ?_, ?_⟩
      · decide
      · decide
