import OMAStatements.S_mo_262348
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_262348

open OMA.S_mo_262348

/-- Any `g ∈ SL(2, ℂ)` fixing a nonzero vector satisfies `(g - 1)^2 = 0`. -/
private lemma sub_one_sq_eq_zero_of_fix
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) ^ 2 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := g
  let N : Matrix (Fin 2) (Fin 2) ℂ := A - 1
  have hdetA : A.det = 1 := g.prop
  have hNmul : N.mulVec v = 0 := by
    dsimp only [N, A]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hdetN : N.det = 0 := by
    by_contra hne
    have hinv : IsUnit N.det := isUnit_iff_ne_zero.mpr hne
    have h0 : N⁻¹.mulVec (N.mulVec v) = 0 := by rw [hNmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec] at h0
    exact hv h0
  -- For any 2×2 matrix A, det(A - 1) = det A - tr A + 1; since det A = 1 and det(A - 1) = 0, tr A = 2, so tr N = 0!
  have htrN : N 0 0 + N 1 1 = 0 := by
    have hdetA' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdetA
    have hdetN' : (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 = 0 := by
      simpa [N, Matrix.det_fin_two] using hdetN
    have : (A 0 0 - 1) + (A 1 1 - 1) = 0 := by
      linear_combination hdetA' - hdetN'
    simpa [N] using this
  have hdetN' : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdetN
  -- Cayley-Hamilton for 2×2 with tr N = 0 and det N = 0 gives N^2 = 0 directly
  ext i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first
    | linear_combination N 0 0 * htrN - hdetN'
    | linear_combination N 0 1 * htrN
    | linear_combination N 1 0 * htrN
    | linear_combination N 1 1 * htrN - hdetN'

/-- If `N^2 = 0`, then `(1 + N)^k = 1 + k • N` for all `k : ℕ`. -/
private lemma one_add_pow_of_sq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ^ 2 = 0) :
    ∀ k : ℕ, (1 + M) ^ k = 1 + (k : ℂ) • M
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hM k]
    have hMM : M * M = 0 := by simpa [pow_two] using hM
    simp only [mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc, hMM, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul, add_assoc]

/-- No element of finite order in `SL(2, ℂ)` is a pseudo-reflection. -/
private lemma not_isPseudoReflection_of_isOfFinOrder
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hfin : IsOfFinOrder g) :
    ¬ IsPseudoReflection g := by
  rintro ⟨hne1, v, hv, hfix⟩
  have hN2 : ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) ^ 2 = 0 :=
    sub_one_sq_eq_zero_of_fix g v hv hfix
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨k, hkpos, hgk⟩
  let N : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hA : (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 + N := by simp [N]
  have hpow : (1 + N) ^ k = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hA]
    have hcoe : ((g ^ k : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) ^ k := by
      simp
    rw [← hcoe, hgk]
    rfl
  rw [one_add_pow_of_sq_zero hN2 k] at hpow
  have hkN : (k : ℂ) • N = 0 := by
    have := congrArg (fun X => X - 1) hpow
    simpa using this
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkpos)
  have hN0 : N = 0 := (smul_eq_zero.mp hkN).resolve_left hk0
  apply hne1
  ext i j
  have hij := congrFun (congrFun hN0 i) j
  simp only [N, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at hij
  exact hij

theorem solution :
    ∀ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), Finite G → G ≠ ⊥ →
      ¬ ∃ S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (∀ s ∈ S, IsPseudoReflection s) ∧ Subgroup.closure S = G := by
  intro G hGfin hGne
  haveI : Finite G := hGfin
  rintro ⟨S, hS, hcl⟩
  have hS_empty : S = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hs
    have hsG : s ∈ G := by
      rw [← hcl]
      exact Subgroup.subset_closure hs
    have hfin_s : IsOfFinOrder (⟨s, hsG⟩ : G) := @isOfFinOrder_of_finite G _ hGfin ⟨s, hsG⟩
    have hfin : IsOfFinOrder s := by
      rcases isOfFinOrder_iff_pow_eq_one.mp hfin_s with ⟨m, hmpos, hsm⟩
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, ?_⟩
      simpa using congrArg Subtype.val hsm
    exact not_isPseudoReflection_of_isOfFinOrder s hfin (hS s hs)
  rw [hS_empty, Subgroup.closure_empty] at hcl
  exact hGne hcl.symm

end OMA.P_mo_262348

theorem OMA.solution : type_of% @OMA.S_mo_262348.main :=
  OMA.P_mo_262348.solution
