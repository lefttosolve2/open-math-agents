import OMAStatements.S_mo_134127
import Mathlib

/-!
For the nilpotent Jordan block `J`: `J x = (x₁, x₂, 0)`, so `J x = c x` forces `x₁ = x₂ = 0`;
a matrix commuting with `J` and `Jᴴ` is scalar (entrywise comparison); and the plane `{x₂ = 0}`
is `J`-invariant and lies strictly between the axis and the whole space.
-/

open OMA.S_mo_134127

namespace OMA.P_mo_134127

theorem J0 (x : V) : (OMA.S_mo_134127.J.mulVec x) 0 = x 1 := by
  simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem J1 (x : V) : (OMA.S_mo_134127.J.mulVec x) 1 = x 2 := by
  simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem J2 (x : V) : (OMA.S_mo_134127.J.mulVec x) 2 = 0 := by
  simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem part1 (x : V) : (∃ c : ℂ, OMA.S_mo_134127.J.mulVec x = c • x) ↔ x ∈ axis := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    rw [J0, Pi.smul_apply, smul_eq_mul] at h0
    rw [J1, Pi.smul_apply, smul_eq_mul] at h1
    rw [J2, Pi.smul_apply, smul_eq_mul] at h2
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul] at h0 h1
      exact ⟨h0, h1⟩
    · have hx2 : x 2 = 0 := (mul_eq_zero.1 h2.symm).resolve_left hc0
      have hx1 : x 1 = 0 := by
        rw [hx2] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left hc0
      exact ⟨hx1, hx2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨0, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, J0, h1, Pi.smul_apply, zero_smul]
    · simp only [Fin.mk_one, J1, h2, Pi.smul_apply, zero_smul]
    · simp only [Fin.reduceFinMk, J2, Pi.smul_apply, zero_smul]

theorem part2 (T : M) (h1 : T * OMA.S_mo_134127.J = OMA.S_mo_134127.J * T)
    (h2 : T * OMA.S_mo_134127.J.conjTranspose = OMA.S_mo_134127.J.conjTranspose * T) :
    ∃ c : ℂ, T = c • (1 : M) := by
  refine ⟨T 0 0, ?_⟩
  have e := fun i j => congrFun (congrFun h1 i) j
  have f := fun i j => congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_134127.J,
    Matrix.conjTranspose_apply] at e f
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  have f00 := f 0 0
  have f01 := f 0 1
  have f02 := f 0 2
  have f10 := f 1 0
  have f11 := f 1 1
  have f12 := f 1 2
  have f20 := f 2 0
  have f21 := f 2 1
  have f22 := f 2 2
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22 f00 f01 f02 f10 f11 f12 f20 f21 f22
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, Matrix.one_apply] <;> grind

theorem final :
    (∀ x : V, (∃ c : ℂ, OMA.S_mo_134127.J.mulVec x = c • x) ↔ x ∈ axis) ∧
    (∀ T : M, T * OMA.S_mo_134127.J = OMA.S_mo_134127.J * T →
      T * OMA.S_mo_134127.J.conjTranspose = OMA.S_mo_134127.J.conjTranspose * T →
      ∃ c : ℂ, T = c • (1 : M)) ∧
    ∃ W : Submodule ℂ V, axis ⊂ (W : Set V) ∧ (W : Set V) ⊂ Set.univ ∧
      ∀ x ∈ W, OMA.S_mo_134127.J.mulVec x ∈ W := by
  refine ⟨part1, part2, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2),
    ?_, ?_, ?_⟩
  · have hsub : axis ⊆ (LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2) :
        Set V) := by
      intro x hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
      exact hx.2
    rw [Set.ssubset_iff_of_subset hsub]
    refine ⟨Pi.single 1 1, ?_, ?_⟩
    · simp [LinearMap.mem_ker]
    · simp [axis]
  · rw [Set.ssubset_iff_of_subset (Set.subset_univ _)]
    refine ⟨Pi.single 2 1, Set.mem_univ _, ?_⟩
    simp [LinearMap.mem_ker]
  · intro x _
    simp only [LinearMap.mem_ker, LinearMap.proj_apply]
    exact J2 x

end OMA.P_mo_134127

theorem OMA.solution : type_of% @OMA.S_mo_134127.main :=
  OMA.P_mo_134127.final
