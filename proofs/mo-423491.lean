import OMAStatements.S_mo_423491
import Mathlib

namespace OMA.P_mo_423491

/-- The two linear conditions cutting out the counterexample subspace. -/
def phi : Matrix (Fin 3) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X := ![X 0 0 + X 1 1, X 1 0 + X 2 1]
  map_add' X Y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by
    ext i; fin_cases i <;> simp <;> ring

lemma phi_surj : Function.Surjective phi := by
  intro y
  refine ⟨Matrix.of ![![y 0, 0], ![y 1, 0], ![0, 0]], ?_⟩
  ext i; fin_cases i <;> simp [phi]

lemma finrank_ker : Module.finrank ℂ (LinearMap.ker phi) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker phi
  rw [LinearMap.range_eq_top.mpr phi_surj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_matrix] at h
  simp at h
  omega

lemma key (H : Submodule ℂ (Fin 3 → ℂ)) (v : Fin 2 → ℂ) (hv0 : v ≠ 0)
    (hH : ∀ h ∈ H, Matrix.vecMulVec h v ∈ LinearMap.ker phi) :
    Module.finrank ℂ H ≤ 1 := by
  have cond : ∀ h ∈ H, h 0 * v 0 + h 1 * v 1 = 0 ∧ h 1 * v 0 + h 2 * v 1 = 0 := by
    intro h hh
    have := hH h hh
    rw [LinearMap.mem_ker] at this
    have e0 := congrFun this 0
    have e1 := congrFun this 1
    simp [phi, Matrix.vecMulVec_apply] at e0 e1
    exact ⟨e0, e1⟩
  have hle : ∀ w : Fin 3 → ℂ, H ≤ Submodule.span ℂ {w} → Module.finrank ℂ H ≤ 1 := by
    intro w hw
    calc Module.finrank ℂ H ≤ Module.finrank ℂ (Submodule.span ℂ ({w} : Set (Fin 3 → ℂ))) :=
          Submodule.finrank_mono hw
      _ ≤ 1 := by
          have := finrank_span_le_card (R := ℂ) ({w} : Set (Fin 3 → ℂ))
          simpa using this
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
    apply hle ![1, 0, 0]
    intro h hh
    obtain ⟨c0, c1⟩ := cond h hh
    rw [h0] at c0 c1
    have a1 : h 1 = 0 := by
      have : h 1 * v 1 = 0 := by simpa using c0
      exact (mul_eq_zero.mp this).resolve_right h1
    have a2 : h 2 = 0 := by
      have : h 2 * v 1 = 0 := by simpa using c1
      exact (mul_eq_zero.mp this).resolve_right h1
    rw [Submodule.mem_span_singleton]
    refine ⟨h 0, ?_⟩
    ext i; fin_cases i <;> simp [a1, a2]
  · apply hle ![v 1 ^ 2, -(v 0 * v 1), v 0 ^ 2]
    intro h hh
    obtain ⟨c0, c1⟩ := cond h hh
    have a1 : h 1 = -(h 2 * v 1) / v 0 := by
      field_simp
      linear_combination c1
    have a0 : h 0 = -(h 1 * v 1) / v 0 := by
      field_simp
      linear_combination c0
    rw [Submodule.mem_span_singleton]
    refine ⟨h 2 / v 0 ^ 2, ?_⟩
    ext i; fin_cases i
    · simp; rw [a0, a1]; field_simp
    · simp; rw [a1]; field_simp
    · simp; field_simp

end OMA.P_mo_423491

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423491.main) := by
  intro hmain
  obtain ⟨H, hH, v, hv, hW⟩ := hmain 3 2 (by norm_num) (by norm_num)
    (LinearMap.ker OMA.P_mo_423491.phi) (by rw [OMA.P_mo_423491.finrank_ker])
  have := OMA.P_mo_423491.key H v hv hW
  omega
