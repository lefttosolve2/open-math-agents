import OMAStatements.S_mo_207825
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_207825_helper

open OMA.S_mo_207825

private lemma matMul_matId {F : Type} [Field F] (A : Mat2 F) :
    matMul matId A = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matMul, matId]

private lemma shell_eq {F : Type} [Field F] (q z : F) (n : Nat) :
    shellWhittaker q z n =
      (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) := by
  have h₁ : 1 + (∑ k ∈ Finset.range (2 * n), z ^ (k + 1)) =
      ∑ k ∈ Finset.range (2 * n + 1), z ^ k := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have h₂ : (∑ k ∈ Finset.range (2 * n), q⁻¹ * z ^ (k + 1)) + q⁻¹ * z ^ (2 * n + 1) =
      (q⁻¹ * z) * ∑ k ∈ Finset.range (2 * n + 1), z ^ k := by
    rw [← Finset.sum_range_succ (fun k => q⁻¹ * z ^ (k + 1)) (2 * n), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [pow_succ', mul_assoc]
  have hsub : (∑ k ∈ Finset.range (2 * n), (1 - q⁻¹) * z ^ (k + 1)) =
      (∑ k ∈ Finset.range (2 * n), z ^ (k + 1)) -
        ∑ k ∈ Finset.range (2 * n), q⁻¹ * z ^ (k + 1) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [shellWhittaker, hsub]
  linear_combination h₁ - h₂

private lemma crystal_eq {F : Type} [Field F] {α : F} (hα : α ≠ 0) (n : Nat) :
    α ^ (2 * n) * (∑ k ∈ Finset.range (2 * n + 1), (α⁻¹ ^ 2) ^ k) =
      sl2CrystalSum α n := by
  rw [sl2CrystalSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : α ^ (2 * n) = α ^ (2 * n - k) * α ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hcancel : α ^ k * (α⁻¹) ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
  calc
    α ^ (2 * n) * (α⁻¹ ^ 2) ^ k =
        α ^ (2 * n - k) * (α ^ k * (α⁻¹) ^ k) * (α⁻¹) ^ k := by
      rw [hpow, ← pow_mul, two_mul k, pow_add]
      ac_rfl
    _ = α ^ (2 * n - k) * (α⁻¹) ^ k := by rw [hcancel, mul_one]

end OMA.S_mo_207825_helper

open OMA.S_mo_207825 OMA.S_mo_207825_helper in
theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro a u ha
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, slW0]
    · simp [matDet, slUpper]
    · simp [matDet, slLower]
    · simp [matDet, slDiag, mul_inv_cancel₀ ha]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slDiag, slLower] <;>
        field_simp [ha] <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slDiag, slLower] <;>
        field_simp [ha] <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slUpper, slW0Inv, slLower]
    · field_simp [ha] <;> ring
  · intro x hx
    have hdetL : matDet (slLower x) = 1 := by simp [matDet, slLower]
    have hdetB : matDet (slBorel x⁻¹ x) = 1 := by
      simp [matDet, slBorel, matMul, slDiag, slUpper, inv_mul_cancel₀ hx]
    have hdetK : matDet (iwasawaK x) = 1 := by simp [matDet, iwasawaK]
    have hfac : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [slLower, matMul, slBorel, slDiag, slUpper, iwasawaK,
          inv_mul_cancel₀ hx, mul_inv_cancel₀ hx]
    refine ⟨hdetB, hdetK, hfac, ?_⟩
    intro inO χ f0 h0 h1 hm1 hB hK
    constructor
    · intro hxO
      have hentries : ∀ i j, inO (slLower x i j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [slLower, h0, h1, hxO]
      simpa only [matMul_matId] using hK matId (slLower x) hdetL hentries
    · intro hxInvO
      have hentries : ∀ i j, inO (iwasawaK x i j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [iwasawaK, h0, h1, hm1, hxInvO]
      have hk : f0 (iwasawaK x) = f0 matId := by
        simpa only [matMul_matId] using hK matId (iwasawaK x) hdetK hentries
      rw [hfac, hB x⁻¹ x (iwasawaK x) (inv_ne_zero hx), hk]
  · intro q z n
    refine ⟨shell_eq q z n, ?_, ?_⟩
    · have hgeom : (1 - z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) =
          1 - z ^ (2 * n + 1) := by
        linear_combination -(mul_geom_sum z (2 * n + 1))
      rw [shell_eq, mul_left_comm (1 - z), hgeom]
    · intro α hα
      rw [shell_eq, mul_left_comm (α ^ (2 * n)), crystal_eq hα]
