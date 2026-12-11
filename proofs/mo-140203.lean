import OMAStatements.S_mo_140203
import Mathlib

-- Problem: mo-140203
-- Upstream: https://mathoverflow.net/questions/140203
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_140203

open OMA.S_mo_140203

theorem tangent (g : Rat × Rat) : dot2 g (sympJ g) = 0 := by
  unfold dot2 sympJ
  ring

theorem regular (g : Rat × Rat) (h : 0 < sqNorm2 g) :
    dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
  have hn := ne_of_gt h
  constructor
  · unfold dot2 dualNormal
    dsimp only
    field_simp [hn]
    simp only [sqNorm2, dot2]
    ring
  · unfold gelfandLeray omega2 dualNormal sympJ
    dsimp only
    field_simp [hn]
    simp only [sqNorm2, dot2]
    ring

end OMA.Aux_mo_140203

theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  open OMA.S_mo_140203 OMA.Aux_mo_140203 in
  refine ⟨⟨?_, ?_, ?_, tangent⟩, ⟨regular, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn
    omega
  · intro u v
    unfold omega2
    constructor <;> ring
  · intro u v
    unfold omega4
    constructor <;> ring
  · intro dSigma dE norm c hn hc
    constructor
    · ring
    · field_simp [ne_of_gt hn, ne_of_gt hc]
  · intro a b q p ha hb hqp
    have hg : 0 < sqNorm2 (oscGrad a b q p) := by
      change 0 < (a * q) * (a * q) + (b * p) * (b * p)
      rcases hqp with hq | hp
      · exact add_pos_of_pos_of_nonneg
          (mul_self_pos.mpr (mul_ne_zero (ne_of_gt ha) hq)) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos
          (mul_self_nonneg _) (mul_self_pos.mpr (mul_ne_zero (ne_of_gt hb) hp))
    exact ⟨hg, tangent _, (regular _ hg).2⟩
  · norm_num [oscH, oscGrad, sqNorm2, dot2, gelfandLeray, omega2, dualNormal, sympJ]
