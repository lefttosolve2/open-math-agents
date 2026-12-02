import OMAStatements.S_mo_66958
import Mathlib

-- The unipotent matrices [[1, N], [0, 1]] and [[1, 0], [N, 1]] lie in Gamma(N). A nonzero
-- invariant subspace W contains (T - 1) v = (N v1, 0) and (L - 1) v = (0, N v0) for v in W,
-- hence both standard basis vectors, so W is everything.

open scoped MatrixGroups

namespace OMA.P_mo_66958

def up (N : ℕ) : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
def lo (N : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩

theorem up_mem (N : ℕ) : up N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]; simp [up]

theorem lo_mem (N : ℕ) : lo N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]; simp [lo]

theorem up_mul (N : ℕ) (v : Fin 2 → ℚ) :
    ((up N).val.map (Int.castRingHom ℚ)).mulVec v = ![v 0 + N * v 1, v 1] := by
  ext i; fin_cases i <;> simp [up, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem lo_mul (N : ℕ) (v : Fin 2 → ℚ) :
    ((lo N).val.map (Int.castRingHom ℚ)).mulVec v = ![v 0, N * v 0 + v 1] := by
  ext i; fin_cases i <;> simp [lo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem key (N : ℕ) (hN : N ≠ 0) (W : Submodule ℚ (Fin 2 → ℚ))
    (hW : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma N →
        ∀ v ∈ W, (γ.val.map (Int.castRingHom ℚ)).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hU : ∀ v ∈ W, (![N * v 1, 0] : Fin 2 → ℚ) ∈ W := by
    intro v hv
    have h1 := W.sub_mem (hW _ (up_mem N) v hv) hv
    rw [up_mul] at h1
    convert h1 using 1
    ext i; fin_cases i <;> simp
  have hL : ∀ v ∈ W, (![0, N * v 0] : Fin 2 → ℚ) ∈ W := by
    intro v hv
    have h1 := W.sub_mem (hW _ (lo_mem N) v hv) hv
    rw [lo_mul] at h1
    convert h1 using 1
    ext i; fin_cases i <;> simp
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hb
  have e1e2 : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      have hb2 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem ((N : ℚ) * v 0)⁻¹ (hL v hv)
        convert this using 1
        ext i; fin_cases i <;> simp <;> field_simp
      have hb1 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem ((N : ℚ))⁻¹ (hU _ hb2)
        convert this using 1
        ext i; fin_cases i <;> simp [hNq]
      exact ⟨hb1, hb2⟩
    · have hb1 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem ((N : ℚ) * v 1)⁻¹ (hU v hv)
        convert this using 1
        ext i; fin_cases i <;> simp <;> field_simp
      have hb2 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
        have := W.smul_mem ((N : ℚ))⁻¹ (hL _ hb1)
        convert this using 1
        ext i; fin_cases i <;> simp [hNq]
      exact ⟨hb1, hb2⟩
  rw [eq_top_iff]
  intro x _
  have : x = x 0 • (![1, 0] : Fin 2 → ℚ) + x 1 • (![0, 1] : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> simp
  rw [this]
  exact W.add_mem (W.smul_mem _ e1e2.1) (W.smul_mem _ e1e2.2)

end OMA.P_mo_66958

theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  exact OMA.P_mo_66958.key N (by omega) W hW
