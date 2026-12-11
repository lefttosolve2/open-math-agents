/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @zaileron, based on MathOverflow question 112458.
Proof adapted from @Interne52105110, lefttosolve2/open-math-agents PR #228761.
Source head: c3c6a7f578515b6ad60869de98705ab9da9ebc9d.
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_112458
import Mathlib

/-!
Every 2-adic unit has a ninth root by Hensel lifting. Cover the valuation
classes divisible by three with scaled ninth powers and the remaining classes
with scaled cubes. Even after minimizing the cover, both degrees are needed
to represent the values one and two. Affine changes preserve the degree.
-/

open Polynomial OMA.S_mo_112458 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  intro claim
  have liftUnit (u : ℚ_[2]) (hu : ‖u‖ = 1) : ∃ w : ℚ_[2], w ^ 9 = u := by
    let a : ℤ_[2] := ⟨u, hu.le⟩
    let P : ℤ_[2][X] := X ^ 9 - C a
    have ha : ‖a‖ = 1 := hu
    have hker : a ^ 9 - a ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := by
      rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
      exact (by decide : ∀ z : ZMod 2, z ^ 9 = z) _
    rw [PadicInt.ker_toZMod] at hker
    have hsmall := PadicInt.mem_nonunits.mp hker
    have he (z : ℤ_[2]) : aeval z P = z ^ 9 - a := by simp [P]
    have hd : aeval a P.derivative = 9 * a ^ 8 := by
      norm_num [P, derivative_X_pow]
    have hnorm : ‖(9 : ℤ_[2])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 9)).2 (by decide)
    obtain ⟨z, hz, _⟩ := hensels_lemma (F := P) (a := a) (by
      rw [he, hd, norm_mul, norm_pow, hnorm, ha]
      norm_num
      exact hsmall)
    rw [he, sub_eq_zero] at hz
    exact ⟨z, congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz⟩
  classical
  let d (i : Fin 9) : ℕ := if i.val % 3 = 0 then 9 else 3
  let g (i : Fin 9) : ℚ_[2][X] := C ((2 : ℚ_[2]) ^ i.val) * X ^ d i
  let A := Finset.univ.image g
  have hA (i : Fin 9) : g i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have covers : IsCover ℚ_[2] A := by
    intro y
    by_cases hy : y = 0
    · exact ⟨g 0, hA 0, 0, by subst y; norm_num [g, d]⟩
    let v := y.valuation
    let i : Fin 9 := ⟨(v % 9).toNat, by omega⟩
    have hi : (i.val : ℤ) = v % 9 := by dsimp [i]; omega
    let s := (2 : ℚ_[2]) ^ v
    have hs : s ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hunit : ‖y / s‖ = 1 := by
      have hsnorm : ‖s‖ = (2 : ℝ) ^ (-v) := Padic.norm_p_zpow (p := 2) v
      rw [norm_div, Padic.norm_eq_zpow_neg_valuation hy, hsnorm]
      exact div_self (by positivity)
    obtain ⟨w, hw⟩ := liftUnit _ hunit
    let x := (2 : ℚ_[2]) ^ (v / 9) * w
    have hscale : (2 : ℚ_[2]) ^ i.val * ((2 : ℚ_[2]) ^ (v / 9)) ^ 9 = s := by
      have hv : (i.val : ℤ) + v / 9 * 9 = v := by omega
      change _ = (2 : ℚ_[2]) ^ v
      conv_rhs => rw [← hv, zpow_add₀ (by norm_num), zpow_mul]
      simp
    have hx : (2 : ℚ_[2]) ^ i.val * x ^ 9 = y := by
      dsimp only [x]
      rw [mul_pow, ← mul_assoc, hscale, hw, mul_comm, div_mul_cancel₀ _ hs]
    by_cases h : i.val % 3 = 0
    · exact ⟨g i, hA i, x, by simpa [g, d, h] using hx⟩
    · refine ⟨g i, hA i, x ^ 3, ?_⟩
      simpa [g, d, h, ← pow_mul] using hx
  obtain ⟨D, hD, hmin⟩ := exists_minimal_le_of_wellFoundedLT (IsCover ℚ_[2]) A covers
  have minimal : IsMinimalCover ℚ_[2] D :=
    ⟨hmin.1, fun J hJ hj => hJ.not_ge (hmin.2 hj hJ.le)⟩
  obtain ⟨n, _, S, hS, hf, _⟩ := claim 2 D minimal
  have degreeOf (f : ℚ_[2][X]) (h : f ∈ D) : f.natDegree = n := by
    obtain ⟨s, hs, α, β, γ, δ, hα, hγ, rfl⟩ := hf f h
    rw [natDegree_add_C, natDegree_C_mul hγ, natDegree_comp,
      natDegree_C_mul_X_pow _ _ (hS.1 s hs), natDegree_add_C, natDegree_C_mul_X _ hα, mul_one]
  have htwo : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p (p := 2)
  have represented (y : ℚ_[2]) (hy : y ≠ 0) :
      ∃ i : Fin 9, n = d i ∧ (y.valuation - (i.val : ℤ)) % 3 = 0 := by
    obtain ⟨f, hf', x, hx⟩ := hmin.1 y
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hD hf')
    have hdeg := degreeOf _ hf'
    have hcoeff : (2 : ℚ_[2]) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : (2 : ℚ_[2]) ^ i.val * x ^ d i = y := by simpa [g] using hx
    have hne : x ^ d i ≠ 0 := fun h => hy (by simpa [h] using heq.symm)
    have hv := congrArg Padic.valuation heq
    rw [Padic.valuation_mul hcoeff hne, Padic.valuation_pow, htwo, mul_one,
      Padic.valuation_pow] at hv
    refine ⟨i, hdeg.symm.trans (natDegree_C_mul_X_pow _ _ hcoeff), ?_⟩
    dsimp only [d] at hv
    split at hv <;> norm_num at hv <;> omega
  obtain ⟨i, hi, h₁⟩ := represented 1 one_ne_zero
  obtain ⟨j, hj, h₂⟩ := represented 2 (by norm_num)
  rw [Padic.valuation_one] at h₁
  rw [htwo] at h₂
  have h₃ : i.val % 3 = 0 := by omega
  have h₄ : j.val % 3 ≠ 0 := by omega
  simp [d, h₃] at hi
  simp [d, h₄] at hj
  omega
