import OMAStatements.S_mo_66958
import Mathlib

/-!
Proof of mo-66958. `Γ(N)` contains `U = [[1, N], [0, 1]]` and `L = [[1, 0], [N, 1]]`. For `w ∈ W`,
`U w - w = (N w₁, 0)` and `L w - w = (0, N w₀)` lie in `W`. A nonzero `v ∈ W` therefore yields
one standard basis vector in `W`, and applying the other move to it yields the second one, so
`W = ⊤` unless `W = ⊥`.
-/

open OMA.S_mo_66958
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let U : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  let L : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hU : U ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [U]
  have hL : L ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [L]
  have hU' : ∀ w ∈ W, ![(N : ℚ) * w 1, 0] ∈ W := by
    intro w hw
    have h := W.sub_mem (hW U hU w hw) hw
    convert h using 1
    funext i
    fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL' : ∀ w ∈ W, ![0, (N : ℚ) * w 0] ∈ W := by
    intro w hw
    have h := W.sub_mem (hW L hL w hw) hw
    convert h using 1
    funext i
    fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have he : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    have from1 : (![1, 0] : Fin 2 → ℚ) ∈ W → (![0, 1] : Fin 2 → ℚ) ∈ W := by
      intro h1
      have := W.smul_mem ((N : ℚ)⁻¹) (hL' _ h1)
      convert this using 1
      funext i; fin_cases i <;> simp [hN0]
    have from2 : (![0, 1] : Fin 2 → ℚ) ∈ W → (![1, 0] : Fin 2 → ℚ) ∈ W := by
      intro h2
      have := W.smul_mem ((N : ℚ)⁻¹) (hU' _ h2)
      convert this using 1
      funext i; fin_cases i <;> simp [hN0]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have h2 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem (((N : ℚ) * v 0)⁻¹) (hL' v hv)
        convert this using 1
        funext i; fin_cases i <;> simp [hN0, h0] <;> field_simp
      exact ⟨from2 h2, h2⟩
    · have h2 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem (((N : ℚ) * v 1)⁻¹) (hU' v hv)
        convert this using 1
        funext i; fin_cases i <;> simp [hN0, h1] <;> field_simp
      exact ⟨h2, from1 h2⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • (![1, 0] : Fin 2 → ℚ) + x 1 • (![0, 1] : Fin 2 → ℚ) := by
    funext i; fin_cases i <;> simp
  rw [hx]
  exact W.add_mem (W.smul_mem _ he.1) (W.smul_mem _ he.2)
