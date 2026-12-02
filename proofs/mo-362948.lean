import OMAStatements.S_mo_362948

/-!
Disproof. `D = diag(1, 1, 1, -1, -1, -1)` satisfies `q (D v) = -q v`, so it preserves the cone
`q = 0`. If `D = B * (u • 1)` with `B` preserving `q`, then for `v = e₁₂ + e₃₄` (with `q v = 1`)
we get `-1 = q (D v) = q (u • v) = u² ≥ 0`, a contradiction. So the class of `D` in
`PGL(6, ℝ)` lies in the first image but not in the second.
-/

namespace OMA.P362948

open OMA.S_mo_362948 Matrix

/-- The diagonal sign matrix. -/
def d : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]

theorem d_sq : diagonal d * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [d]

def D : GL6 := ⟨diagonal d, diagonal d, d_sq, d_sq⟩

theorem q_D (v : Fin 6 → ℝ) : q (D.val *ᵥ v) = - q v := by
  simp only [D, mulVec_diagonal, q, d]
  simp
  ring

theorem D_mem : D ∈ preserves := by
  intro v
  rw [q_D, neg_eq_zero]

def v0 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]

theorem q_v0 : q v0 = 1 := by
  simp [q, v0]

end OMA.P362948

open OMA.S_mo_362948 OMA.P362948 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362948.main) := by
  intro h
  have hD : ProjGenLinGroup.mk D ∈ ProjGenLinGroup.mk '' preserves := ⟨D, D_mem, rfl⟩
  rw [h] at hD
  obtain ⟨B, hB, hBD⟩ := hD
  rw [ProjGenLinGroup.mk_eq_mk_iff] at hBD
  obtain ⟨u, hu⟩ := hBD
  have e := congrArg (fun M : GL6 => q (M.val *ᵥ v0)) hu
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar] at e
  rw [← mulVec_mulVec, hB, q_D, q_v0] at e
  have hs : (Matrix.scalar (Fin 6) (u : ℝ)) *ᵥ v0 = (u : ℝ) • v0 := by
    rw [Matrix.scalar_apply]
    funext i
    rw [mulVec_diagonal]
    simp
  rw [hs] at e
  simp only [q, Pi.smul_apply, smul_eq_mul] at e
  have h1 : v0 0 * v0 5 - v0 1 * v0 4 + v0 2 * v0 3 = 1 := q_v0
  nlinarith [sq_nonneg (u : ℝ)]
