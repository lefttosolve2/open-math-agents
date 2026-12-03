import OMAStatements.S_mo_343532
import Mathlib

namespace OMA.W204

open Filter Topology Set MeasureTheory

lemma gumbel_key (c a s : ℝ) :
    ∫ x in Ioi s, Real.exp (c + (x + a) - Real.exp (x + a)) = Real.exp (c - Real.exp (s + a)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => -Real.exp (c - Real.exp (x + a)))
      (Real.exp (c + (x + a) - Real.exp (x + a))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x + a) 1 x := (hasDerivAt_id x).add_const a
    have h2 := (h1.exp.const_sub c).exp.neg
    have h3 : HasDerivAt (fun x => -Real.exp (c - Real.exp (x + a)))
        (-(Real.exp (c - Real.exp (x + a)) * -(Real.exp (x + a) * 1))) x := h2
    refine h3.congr_deriv ?_
    rw [show c + (x + a) - Real.exp (x + a) = (c - Real.exp (x + a)) + (x + a) by ring,
      Real.exp_add (c - Real.exp (x + a)) (x + a)]
    ring
  have hlim : Tendsto (fun x => -Real.exp (c - Real.exp (x + a))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => x + a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
    have t2 : Tendsto (fun x : ℝ => c - Real.exp (x + a)) atTop atBot :=
      tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp t1))
    have t3 := Real.tendsto_exp_atBot.comp t2
    have t4 := t3.neg
    simpa using t4
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hderiv s).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    (fun x _ => (Real.exp_pos _).le) hlim]
  ring

end OMA.W204

open OMA.W204 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro α₁ α₂ a b h12 hba hd
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_343532.p
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_refl _
  · intro x
    have e1 : ∫ y in Iic x, OMA.S_mo_343532.p a x y =
        ∫ z in Ioi (-x), Real.exp (Real.exp (a - x) + (z + a) - Real.exp (z + a)) := by
      rw [← integral_comp_neg_Iic]
      apply setIntegral_congr_fun measurableSet_Iic
      intro y hy
      simp only [OMA.S_mo_343532.p, if_pos (show y ≤ x from hy)]
      congr 1
      rw [show -y + a = a - y by ring]
      ring
    rw [e1, gumbel_key, show -x + a = a - x by ring, sub_self, Real.exp_zero]
  · intro y
    have e1 : ∫ x in Ioi y, OMA.S_mo_343532.f12 α₁ α₂ a b x * OMA.S_mo_343532.p a x y =
        ∫ x in Ioi y, Real.exp ((α₂ * (a - b) + a - y - Real.exp (a - y)) + (x + -b) -
          Real.exp (x + -b)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [OMA.S_mo_343532.p, OMA.S_mo_343532.f12, if_pos (show y ≤ x from le_of_lt hx),
        ← Real.exp_add]
      congr 1
      rw [show α₁ = α₂ + 1 by linarith, show x + -b = x - b by ring]
      ring
    rw [e1, gumbel_key]
    unfold OMA.S_mo_343532.f21
    congr 1
    rw [show α₁ = α₂ + 1 by linarith, show y + -b = y - b by ring]
    ring
