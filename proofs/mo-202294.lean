import OMAStatements.S_mo_202294

/-!
Disproof of the proposed model (the statement asserts its impossibility, so this is `solution`).

Suppose `T` is complex linear, injective, and every `T v` is a.e. real valued. Then `T v` and
`T (I • v) = I • T v` are both a.e. real, which forces `T v = 0` a.e., hence `T v = 0` in `L^2`
and `v = 0` by injectivity. But the constant function `1` is a nonzero element of `induced`.
-/

namespace OMA.S_mo_202294
open MeasureTheory

theorem solution_aux : ¬ ∃ T : induced →ₗ[ℂ] Lp ℂ 2 (volume : Measure UpperHalfPlane),
    Function.Injective T ∧ ∀ v, ∃ (f : ℝ → ℝ) (u : ℂ → ℝ), dirichlet f u ∧
      ∀ᵐ z : UpperHalfPlane, T v z = (u z : ℂ) := by
  rintro ⟨T, hT, hreal⟩
  have hzero : ∀ v, T v = 0 := by
    intro v
    obtain ⟨_, u, _, hu⟩ := hreal v
    obtain ⟨_, u', _, hu'⟩ := hreal (Complex.I • v)
    rw [LinearMap.map_smul] at hu'
    apply Lp.ext
    filter_upwards [hu, hu', Lp.coeFn_smul Complex.I (T v), Lp.coeFn_zero ℂ 2
      (volume : Measure UpperHalfPlane)] with z h1 h2 h3 h4
    rw [h4, Pi.zero_apply, h1]
    rw [h3, Pi.smul_apply, h1, smul_eq_mul] at h2
    have := congrArg Complex.im h2
    simp at this
    simp [this]
  let one : induced := ⟨ContinuousMap.const G 1, fun _ _ _ => rfl⟩
  have h1 : one = 0 := hT (by rw [hzero, hzero])
  have := congrArg (fun F : induced => (F : C(G, ℂ)) 1) h1
  simp [one] at this

end OMA.S_mo_202294

theorem OMA.solution : type_of% @OMA.S_mo_202294.main :=
  OMA.S_mo_202294.solution_aux
