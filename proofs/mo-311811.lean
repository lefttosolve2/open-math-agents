import OMAStatements.S_mo_311811

open Set MeasureTheory Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace DirichletAux

open OMA.S_mo_311811

lemma energy_eq_norm_sq {n : ℕ} (g : Lp (Ambient n) 2 (ballMeasure n)) :
    (∫ x, ‖g x‖ ^ 2 ∂ballMeasure n) = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma affineGrad_ae {n : ℕ} (u : SobolevFunction n) :
    affineGrad u =ᵐ[ballMeasure n] (fun _ => meanGrad u) :=
  MemLp.coeFn_toLp (memLp_const (meanGrad u))

end DirichletAux

open OMA.S_mo_311811 DirichletAux

theorem OMA.solution : type_of% @OMA.S_mo_311811.main := by
  intro n u v hv hb
  let W := Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n)
  let K : Set W := {p | ⟪v.weakGrad, p.2⟫ = 0}
  have hClosed : IsClosed K := isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have hTest : testPairs n ⊆ K := by
    rintro p ⟨φ, hφ, _, hp⟩
    change ⟪v.weakGrad, p.2⟫ = 0
    rw [L2.inner_def, ← hv φ hφ]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [hx]
  have hz := closure_minimal hTest hClosed hb
  let g := u.weakGrad - affineGrad u
  have horth : ⟪v.weakGrad, g - v.weakGrad⟫ = 0 := hz
  have hPythag : ‖g‖ ^ 2 = ‖v.weakGrad‖ ^ 2 + ‖g - v.weakGrad‖ ^ 2 := by
    calc
      _ = ‖v.weakGrad + (g - v.weakGrad)‖ ^ 2 := by rw [add_sub_cancel]
      _ = _ := by rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hright : (∫ x, ‖g x‖ ^ 2 ∂ballMeasure n) =
      ∫ x, ‖u.weakGrad x - meanGrad u‖ ^ 2 ∂ballMeasure n := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u.weakGrad (affineGrad u), affineGrad_ae u] with x hx hx'
    change g x = u.weakGrad x - affineGrad u x at hx
    rw [hx, hx']
  rw [← hright, energy_eq_norm_sq, energy_eq_norm_sq, hPythag]
  exact le_add_of_nonneg_right (sq_nonneg _)
