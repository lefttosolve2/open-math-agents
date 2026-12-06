import OMAStatements.S_mo_366614
import Mathlib

namespace OMA.S_mo_366614_Proof

open OMA.S_mo_366614

private lemma not_diff_conj : ¬ Differentiable ℂ (fun z : ℂ => starRingEnd ℂ z) := by
  intro hd
  have hderiv : HasDerivAt (fun z : ℂ => starRingEnd ℂ z) (deriv (fun z : ℂ => starRingEnd ℂ z) 0) 0 :=
    (hd 0).hasDerivAt
  set c : ℂ := deriv (fun z : ℂ => starRingEnd ℂ z) 0
  have ho := Asymptotics.isLittleO_iff.mp hderiv.isLittleO (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Metric.eventually_nhds_iff] at ho
  rcases ho with ⟨δ, hδ, hbound⟩
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < δ := by dsimp [r]; linarith
  have h1 : ‖(1 : ℂ) - c‖ ≤ 1 / 2 := by
    have hdist : dist ((r : ℂ)) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      exact hr_lt
    have hb := hbound hdist
    simp only [sub_zero, map_zero, Complex.conj_ofReal, smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr_pos)] at hb
    have hfac : (r : ℂ) - (r : ℂ) * c = (r : ℂ) * (1 - c) := by ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)] at hb
    nlinarith
  have h2 : ‖(1 : ℂ) + c‖ ≤ 1 / 2 := by
    have hdist : dist ((r : ℂ) * Complex.I) 0 < δ := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
        Complex.norm_I, mul_one]
      exact hr_lt
    have hb := hbound hdist
    simp only [sub_zero, map_zero, map_mul, Complex.conj_ofReal, Complex.conj_I,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
      Complex.norm_I, mul_one] at hb
    have hfac : (r : ℂ) * -Complex.I - (r : ℂ) * Complex.I * c = -((r : ℂ) * Complex.I) * (1 + c) := by
      ring
    rw [hfac, norm_mul, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr_pos), Complex.norm_I, mul_one] at hb
    nlinarith
  have htri : ‖(2 : ℂ)‖ ≤ ‖(1 : ℂ) - c‖ + ‖(1 : ℂ) + c‖ := by
    have hsum : (2 : ℂ) = (1 - c) + (1 + c) := by ring
    rw [hsum]
    exact norm_add_le _ _
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

end OMA.S_mo_366614_Proof

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  let f : ℂ → ℂ := fun z => starRingEnd ℂ z
  refine ⟨f, Complex.continuous_conj, OMA.S_mo_366614_Proof.not_diff_conj, ?_, ?_, ?_⟩
  · intro A _ _ _ ε _ z
    exact
      { toFun := fun a => ⟨a.val + algebraMap ℂ A (f z - z), by
          rw [map_add, a.property, ε.commutes]
          change z + (f z - z) = f z
          ring⟩
        invFun := fun b => ⟨b.val - algebraMap ℂ A (f z - z), by
          rw [map_sub, b.property, ε.commutes]
          change f z - (f z - z) = z
          ring⟩
        left_inv := fun a => Subtype.ext (add_sub_cancel_right a.val _)
        right_inv := fun b => Subtype.ext (sub_add_cancel b.val _) }
  · intro A B _ _ _ _ _ _ ε δ _ _ g _ z a
    change g a.val + algebraMap ℂ B (f z - z) = g (a.val + algebraMap ℂ A (f z - z))
    rw [map_add, g.commutes]
  · intro ε _ z a
    change a.val.snd + 0 = a.val.snd
    exact add_zero _
