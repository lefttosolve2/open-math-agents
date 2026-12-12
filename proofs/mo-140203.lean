import OMAStatements.S_mo_140203
import Mathlib.Tactic

open OMA.S_mo_140203

namespace OMA.P_mo_140203

theorem tangent (g : Rat × Rat) : dot2 g (sympJ g) = 0 := by
  simp only [dot2, sympJ]
  ring

theorem normalValues (g : Rat × Rat) (hg : 0 < sqNorm2 g) :
    dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
  have hn : g.1 * g.1 + g.2 * g.2 ≠ 0 := ne_of_gt hg
  constructor
  · simp only [dualNormal, sqNorm2, dot2]
    calc
      _ = (g.1 * g.1 + g.2 * g.2) / (g.1 * g.1 + g.2 * g.2) := by
        simp only [div_eq_mul_inv]
        ring
      _ = 1 := div_self hn
  · simp only [gelfandLeray, omega2, dualNormal, sympJ, sqNorm2, dot2]
    calc
      _ = -((g.1 * g.1 + g.2 * g.2) / (g.1 * g.1 + g.2 * g.2)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = -1 := by rw [div_self hn]

end OMA.P_mo_140203

open OMA.P_mo_140203

theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  refine ⟨⟨?_, ?_, ?_, tangent⟩, ⟨normalValues, ?_⟩, ?_, ?_⟩
  · intro n hn
    omega
  · intro u v
    constructor <;> unfold omega2 <;> ring
  · intro u v
    constructor <;> unfold omega4 <;> ring
  · intro dSigma dE norm c hn hc
    constructor
    · simp only [div_eq_mul_inv]
      ring
    · field_simp [ne_of_gt hn, ne_of_gt hc] <;> ring
  · intro a b q p ha hb hqp
    have hnorm : 0 < sqNorm2 (oscGrad a b q p) := by
      change 0 < (a * q) * (a * q) + (b * p) * (b * p)
      rcases hqp with hq | hp
      · have hq' : 0 < (a * q) * (a * q) := by
          simpa only [pow_two] using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) hq)
        exact add_pos_of_pos_of_nonneg hq' (mul_self_nonneg _)
      · have hp' : 0 < (b * p) * (b * p) := by
          simpa only [pow_two] using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hb) hp)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) hp'
    exact ⟨hnorm, tangent _, (normalValues _ hnorm).2⟩
  · norm_num [oscH, sqNorm2, oscGrad, dot2, gelfandLeray, omega2, dualNormal, sympJ]
