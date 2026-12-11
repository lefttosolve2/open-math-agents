import OMAStatements.S_mo_22999
import Mathlib

/-!
Part 1 is the hypothesis applied to `ω`, plus the remark that `c = 0` forces `ω = 0`.
Part 2 is `mul_ne_zero`.  Part 3 is a list of polynomial identities in the four rational
coordinates of `p`, each a consequence of `|p|^2 = 1` (and of `p . v = 0` for the basic
curvature statement).
-/

open OMA.S_mo_22999 in
theorem OMA.solution : type_of% @OMA.S_mo_22999.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m W zeroW pull e ω h
    refine ⟨h ω, ?_⟩
    rintro ⟨i, hi⟩ c hc rfl
    exact hi (by rw [hc i, zero_mul])
  · intro c ωTop hω
    refine ⟨?_, by ring⟩
    exact ⟨fun h hc => h (by rw [hc, zero_mul]), fun hc => mul_ne_zero hc hω⟩
  · intro p hp
    obtain ⟨x1, y1, x2, y2⟩ := p
    simp only [onS3, dot4] at hp
    have hR : hopfAlpha ⟨x1, y1, x2, y2⟩ (hopfReeb ⟨x1, y1, x2, y2⟩) = 1 := by
      simp only [hopfAlpha, hopfReeb]
      linear_combination hp
    have hD : hopfDAlpha (hopfHoriz1 ⟨x1, y1, x2, y2⟩) (hopfHoriz2 ⟨x1, y1, x2, y2⟩) = 2 := by
      simp only [hopfDAlpha, hopfHoriz1, hopfHoriz2]
      linear_combination 2 * hp
    refine ⟨?_, ?_, ?_, hR, ?_, ?_, ?_, hD, ?_⟩
    · simp only [isTangentS3, dot4, hopfReeb]
      ring
    · simp only [isTangentS3, dot4, hopfHoriz1]
      ring
    · simp only [isTangentS3, dot4, hopfHoriz2]
      ring
    · simp only [hopfAlpha, hopfHoriz1]
      ring
    · simp only [hopfAlpha, hopfHoriz2]
      ring
    · intro v hv
      obtain ⟨a, b, c, d⟩ := v
      simp only [isTangentS3, dot4] at hv
      simp only [hopfDAlpha, hopfReeb]
      linear_combination (-2) * hv
    · intro c
      rw [hR, hD]
      refine ⟨by ring, ?_⟩
      constructor
      · intro h hc
        exact h (by rw [hc]; ring)
      · intro hc
        exact mul_ne_zero (mul_ne_zero hc one_ne_zero) (mul_ne_zero hc two_ne_zero)
