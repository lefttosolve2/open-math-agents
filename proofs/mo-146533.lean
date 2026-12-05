import OMAStatements.S_mo_146533
import Mathlib

/-!
Everything is computed componentwise from the explicit formula for `act`. The slice homeomorphism
is the identity. For the last part, any point of the required form has vanishing middle coordinate
(fixed points of the shear have `p.2.1 = 0`), while every neighbourhood of `0` contains points
`(0, (ε, 0))` with `ε ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (z.1.1 + z.2.1, (z.2.2.1, z.2.2.2 + z.1.2 * z.2.2.1 ^ 2)))
    fun_prop
  · intro p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (0 : ℝ) + p.1 = p.1
      rw [zero_add]
    · rfl
    · show p.2.2 + 0 * p.2.1 ^ 2 = p.2.2
      ring
  · intro g h p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show g.1 + h.1 + p.1 = g.1 + (h.1 + p.1)
      ring
    · rfl
    · show p.2.2 + (g.2 + h.2) * p.2.1 ^ 2 = p.2.2 + h.2 * p.2.1 ^ 2 + g.2 * p.2.1 ^ 2
      ring
  · intro g
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      change g.1 + 0 = 0 at h1
      rwa [add_zero] at h1
    · intro h
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change g.1 + 0 = 0
        rw [h, add_zero]
      · rfl
      · change (0 : ℝ) + g.2 * 0 ^ 2 = 0
        ring
  · show (0 : OMA.S_mo_146533.M).1 = 0
    rfl
  · intro g hg p hp
    change p.1 = 0 at hp
    change g.1 + p.1 = 0
    rw [hg, hp, add_zero]
  · rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    change p.1 = 0 at hp
    change g.1 + p.1 = 0 at hq
    linarith
  · refine ⟨Homeomorph.refl _, ?_, ?_, ?_⟩
    · intro t p
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (add_zero t).symm
      · rfl
      · change p.2 = p.2 + 0 * p.1 ^ 2
        ring
    · exact contDiff_id
    · exact contDiff_id
  · intro b
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).prodMk
      (hasFDerivAt_snd.add ((hasFDerivAt_fst.pow 2).const_mul b))
    exact (h2.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext (by simp) (by simp))).fderiv
  · rintro ⟨W, hW, h0, hall⟩
    have key : ∀ p ∈ W, p.2.1 = 0 := by
      intro p hp
      obtain ⟨t, v, hv, rfl⟩ := hall p hp
      have h1 := congrArg (fun q : OMA.S_mo_146533.M => q.2.2) (hv 1)
      change v.2.2 + 1 * v.2.1 ^ 2 = v.2.2 at h1
      have h2 : v.2.1 ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).mp h2
    have hγ : Continuous (fun ε : ℝ => (((0 : ℝ), (ε, (0 : ℝ))) : OMA.S_mo_146533.M)) := by
      fun_prop
    have h0' : (0 : ℝ) ∈ (fun ε : ℝ => (((0 : ℝ), (ε, (0 : ℝ))) : OMA.S_mo_146533.M)) ⁻¹' W := h0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hγ) 0 h0'
    have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have h3 := key ((0 : ℝ), (r / 2, (0 : ℝ))) (hball hmem)
    change r / 2 = 0 at h3
    linarith
