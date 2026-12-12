import OMAStatements.S_mo_192210
import Mathlib

/-!
# A chart inconsistency away from the singularity

Subtract the derivative of the density divided by the coordinate gap.
Its integral vanishes, leaving a multiple of a strictly chart-dependent
positive weighted mass. Consequently the two numerical coefficients must
agree in any formula valid for both origins on the same circle.
-/

namespace OMA.S_mo_192210

open Set Real intervalIntegral
noncomputable section

def mass (d : ℝ) := ∫ s in (1/4:ℝ)..1/2, bump s / (s-d)^2

lemma cb : Continuous bump := by unfold bump; fun_prop

lemma db : ContDiff ℝ 1 bump := by unfold bump; fun_prop

lemma normalize (K : ℝ → ℝ) (h : ContinuousOn K (Icc (1/4:ℝ) (1/2))) (a b d : ℝ)
    (hd : ∀ s ∈ Icc (1/4:ℝ) (1/2), s-d ≠ 0) :
    rhs K a b d = (∫ s in (1/4:ℝ)..1/2, K s * bump s) + (a-b)*mass d := by
  have hl : (1/4:ℝ) ≤ 1/2 := by norm_num
  let g (s : ℝ) := deriv bump s / (s-d) - bump s / (s-d)^2
  have cd : Continuous (deriv bump) := db.continuous_deriv (by norm_num)
  have c1 : ContinuousOn (fun s => bump s / (s-d)^2) (Icc (1/4:ℝ) (1/2)) :=
    cb.continuousOn.div (by fun_prop) (fun s hs => pow_ne_zero _ (hd s hs))
  have cg : ContinuousOn g (Icc (1/4:ℝ) (1/2)) :=
    (cd.continuousOn.div (by fun_prop) hd).sub c1
  have zero : (∫ s in (1/4:ℝ)..1/2, g s) = 0 := by
    have hg (s) (hs : s ∈ uIcc (1/4:ℝ) (1/2)) :
        HasDerivAt (fun x => bump x / (x-d)) (g s) s := by
      rw [uIcc_of_le hl] at hs
      have n := hd s hs
      have f := (db.differentiable (by norm_num) s).hasDerivAt
      convert f.div ((hasDerivAt_id' s).sub_const d) n using 1 <;> first | rfl | (unfold g; field_simp)
    rw [integral_eq_sub_of_hasDerivAt hg (cg.intervalIntegrable_of_Icc hl)]
    simp [bump]
  have e : (fun s => a * deriv bump s / (s-d) + (K s - b / (s-d)^2)*bump s) =
      fun s => K s * bump s + (a-b) * (bump s / (s-d)^2) + a * g s := by
    funext s
    unfold g
    ring
  have h1 : IntervalIntegrable (fun s => K s * bump s) MeasureTheory.volume (1/4) (1/2) := (h.mul cb.continuousOn).intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) hl
  have h2 := (c1.intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) hl).const_mul (a-b)
  unfold rhs mass
  rw [e,intervalIntegral.integral_add (h1.add h2) ((cg.intervalIntegrable_of_Icc hl).const_mul a),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero, mul_zero, add_zero]

end
end OMA.S_mo_192210

namespace OMA.S_mo_192210
open Set Real intervalIntegral

lemma mlt : mass 2 < mass 0 := by
  have h (d : ℝ) (hd : d=0 ∨ d=2) :
      ContinuousOn (fun s => bump s / (s-d)^2) (Icc (1/4:ℝ) (1/2)) := by
    apply cb.continuousOn.div (by fun_prop)
    intro s hs
    apply pow_ne_zero
    rcases hd with rfl|rfl <;> linarith [hs.1,hs.2]
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (h 2 (.inr rfl)) (h 0 (.inl rfl))
  · intro s hs
    have hp : 0 < s := by linarith [hs.1]
    exact div_le_div_of_nonneg_left (by unfold bump; positivity)
      (by rw [sub_zero]; positivity) (by nlinarith [hs.2])
  · exact ⟨3/8,by norm_num,by norm_num [bump]⟩

end OMA.S_mo_192210

open OMA.S_mo_192210 Real

theorem OMA.solution : type_of% @OMA.S_mo_192210.main := by
  constructor
  · intro s hs
    have e : π*(s-9/8-7/8) = π*s-2*π := by ring
    refine ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
    simp [point,tangent,e,Real.sin_sub_two_pi, Real.cos_sub_two_pi]
  · intro K h
    have eq (a b : ℝ) : rhs K a b 0 = rhs K a b 2 ↔ a=b := by
      rw [normalize K h a b 0 (by intro s hs; linarith [hs.1]),
        normalize K h a b 2 (by intro s hs; linarith [hs.2]), add_right_inj]
      constructor
      · intro e
        exact sub_eq_zero.mp (by_contra fun ne => mlt.ne' (mul_left_cancel₀ ne e))
      · rintro rfl
        simp
    refine ⟨eq,?_⟩
    rintro ⟨_,rfl,he⟩
    have bad := (eq _ _).mp he
    have hpi := Real.pi_pos
    field_simp at bad
    linarith
