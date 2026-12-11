import OMAStatements.S_mo_207825
import Mathlib.Tactic

open OMA.S_mo_207825
open Finset

namespace OMA.P_mo_207825
variable {F : Type} [Field F]

lemma id_mul (A : Mat2 F) : matMul matId A = A := by
  funext i j
  fin_cases i <;> simp [matMul, matId]

lemma mul_id (A : Mat2 F) : matMul A matId = A := by
  funext i j
  fin_cases j <;> simp [matMul, matId]

lemma lower_det (x : F) : matDet (slLower x) = 1 := by
  simp [matDet, slLower]

lemma shell_aux (c z : F) (m : Nat) :
    1 + (∑ k ∈ range m, (1 - c) * z ^ (k + 1)) - c * z ^ (m + 1) =
      (1 - c * z) * (∑ k ∈ range (m + 1), z ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ z (m + 1)]
    linear_combination ih

lemma geo_aux (z : F) (m : Nat) :
    (1 - z) * (∑ k ∈ range m, z ^ k) = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linear_combination ih

lemma crystal_aux (a : F) (ha : a ≠ 0) (m k : Nat) (hk : k ≤ m) :
    a ^ m * (a⁻¹ ^ 2) ^ k = a ^ (m - k) * (a⁻¹) ^ k := by
  have hm : a ^ m = a ^ (m - k) * a ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hc : a ^ k * (a⁻¹) ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  rw [hm, pow_two, mul_pow]
  calc
    a ^ (m - k) * a ^ k * ((a⁻¹) ^ k * (a⁻¹) ^ k) =
        a ^ (m - k) * (a ^ k * (a⁻¹) ^ k) * (a⁻¹) ^ k := by ring
    _ = _ := by rw [hc, mul_one]

end OMA.P_mo_207825

open OMA.P_mo_207825

theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro a u ha
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, slW0]
    · simp [matDet, slUpper]
    · exact lower_det _
    · simp [matDet, slDiag, ha]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slLower, slDiag] <;>
        field_simp <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slDiag, slLower, ha] <;>
        field_simp <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slW0Inv, slLower]
    · field_simp
      <;> ring
  · intro x hx
    have hB : matDet (slBorel x⁻¹ x) = 1 := by
      simp [matDet, slBorel, matMul, slDiag, slUpper, hx]
    have hK : matDet (iwasawaK x) = 1 := by
      simp [matDet, iwasawaK]
    have hfac : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [slLower, matMul, slBorel, slDiag, slUpper, iwasawaK, hx]
    refine ⟨hB, hK, hfac, ?_⟩
    intro inO χ f0 h0 h1 hn1 hL hR
    constructor
    · intro h
      have hi : ∀ i j, inO (slLower x i j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [slLower, h, h0, h1]
      simpa only [id_mul] using hR matId (slLower x) (lower_det _) hi
    · intro h
      have hi : ∀ i j, inO (iwasawaK x i j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [iwasawaK, h, h0, h1, hn1]
      rw [hfac, hR _ _ hK hi]
      simpa only [mul_id] using hL x⁻¹ x matId (inv_ne_zero hx)
  · intro q z n
    have hshell : shellWhittaker q z n =
        (1 - q⁻¹ * z) * (∑ k ∈ range (2 * n + 1), z ^ k) :=
      shell_aux q⁻¹ z (2 * n)
    refine ⟨hshell, ?_, ?_⟩
    · rw [hshell, ← mul_assoc, mul_comm (1 - z), mul_assoc, geo_aux]
    · intro a ha
      rw [show shellWhittaker q (a⁻¹ ^ 2) n =
          (1 - q⁻¹ * a⁻¹ ^ 2) * (∑ k ∈ range (2 * n + 1), (a⁻¹ ^ 2) ^ k)
        from shell_aux q⁻¹ (a⁻¹ ^ 2) (2 * n)]
      rw [← mul_assoc, mul_comm (a ^ (2 * n)), mul_assoc]
      congr 1
      rw [mul_sum, sl2CrystalSum]
      apply sum_congr rfl
      intro k hk
      exact crystal_aux a ha _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
