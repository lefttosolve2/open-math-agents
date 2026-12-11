import OMAStatements.S_mo_140203
import Mathlib

/-!
All parts are elementary identities over the rationals: the only non-polynomial
steps are the divisions by the squared norm, which is nonzero by hypothesis.
-/

open OMA.S_mo_140203 in
theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  have hdot : ∀ g : Rat × Rat, dot2 g (sympJ g) = 0 := by
    intro g
    show g.1 * g.2 + g.2 * (-g.1) = 0
    ring
  have hgl : ∀ g : Rat × Rat, 0 < sqNorm2 g →
      dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
    intro g hg
    have hne : g.1 * g.1 + g.2 * g.2 ≠ 0 := ne_of_gt hg
    constructor
    · show g.1 * (g.1 / (g.1 * g.1 + g.2 * g.2)) + g.2 * (g.2 / (g.1 * g.1 + g.2 * g.2)) = 1
      have h1 : g.1 * (g.1 / (g.1 * g.1 + g.2 * g.2)) + g.2 * (g.2 / (g.1 * g.1 + g.2 * g.2))
          = (g.1 * g.1 + g.2 * g.2) / (g.1 * g.1 + g.2 * g.2) := by ring
      rw [h1, div_self hne]
    · show g.1 / (g.1 * g.1 + g.2 * g.2) * (-g.1) - g.2 / (g.1 * g.1 + g.2 * g.2) * g.2 = -1
      have h1 : g.1 / (g.1 * g.1 + g.2 * g.2) * (-g.1) - g.2 / (g.1 * g.1 + g.2 * g.2) * g.2
          = -((g.1 * g.1 + g.2 * g.2) / (g.1 * g.1 + g.2 * g.2)) := by ring
      rw [h1, div_self hne]
  have hpos : ∀ a b q p : Rat, 0 < a → 0 < b → (q ≠ 0 ∨ p ≠ 0) →
      0 < sqNorm2 (oscGrad a b q p) := by
    intro a b q p ha hb h
    show 0 < (a * q) * (a * q) + (b * p) * (b * p)
    rcases h with hq | hp
    · have h1 := mul_self_pos.mpr (mul_ne_zero ha.ne' hq)
      have h2 := mul_self_nonneg (b * p)
      linarith
    · have h1 := mul_self_pos.mpr (mul_ne_zero hb.ne' hp)
      have h2 := mul_self_nonneg (a * q)
      linarith
  have hA : 0 < sqNorm2 (oscGrad 1 4 2 0) := by
    show (0 : Rat) < (1 * 2) * (1 * 2) + (4 * 0) * (4 * 0)
    norm_num
  have hB : 0 < sqNorm2 (oscGrad 1 4 0 1) := by
    show (0 : Rat) < (1 * 0) * (1 * 0) + (4 * 1) * (4 * 1)
    norm_num
  refine ⟨⟨?_, ?_, ?_, hdot⟩, ⟨hgl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, (hgl _ hA).2, (hgl _ hB).2⟩⟩
  · intro n hn
    omega
  · intro u v
    constructor
    · show u.1 * v.2 - u.2 * v.1 = -(v.1 * u.2 - v.2 * u.1)
      ring
    · show u.1 * u.2 - u.2 * u.1 = 0
      ring
  · intro u v
    constructor
    · show u.1 * v.2.1 - u.2.1 * v.1 + u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1
        = -(v.1 * u.2.1 - v.2.1 * u.1 + v.2.2.1 * u.2.2.2 - v.2.2.2 * u.2.2.1)
      ring
    · show u.1 * u.2.1 - u.2.1 * u.1 + u.2.2.1 * u.2.2.2 - u.2.2.2 * u.2.2.1 = 0
      ring
  · intro dSigma dE norm c hn hc
    constructor
    · ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_pos hc hn).ne' hn.ne']
      ring
  · intro a b q p ha hb h
    exact ⟨hpos a b q p ha hb h, hdot _, (hgl _ (hpos a b q p ha hb h)).2⟩
  · show ((1 : Rat) * 2 * 2 + 4 * 0 * 0) / 2 = 2
    norm_num
  · show ((1 : Rat) * 0 * 0 + 4 * 1 * 1) / 2 = 2
    norm_num
  · show ((1 : Rat) * 2) * (1 * 2) + (4 * 0) * (4 * 0) = 4
    norm_num
  · show ((1 : Rat) * 0) * (1 * 0) + (4 * 1) * (4 * 1) = 16
    norm_num
