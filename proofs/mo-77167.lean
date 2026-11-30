import OMAStatements.S_mo_77167
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77167.main) := by
  intro h
  have hyp : ¬ ∃ (z : ℂ) (r s : ℝ), (1 : ℂ) = (r : ℂ) * z ∧ Complex.I = (s : ℂ) * z := by
    rintro ⟨z, r, s, h1, h2⟩
    have hz : z ≠ 0 := by
      rintro rfl
      simp at h1
    have h3 : ((s : ℂ) - Complex.I * r) * z = 0 := by
      rw [sub_mul, ← h2, mul_assoc, ← h1]; ring
    have h4 : (s : ℂ) - Complex.I * r = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hz
    have h5 := congrArg Complex.im h4
    simp at h5
    subst h5
    simp at h1
  have h1 := h 0 0 0 1 Complex.I hyp
  have hinj : Set.InjOn (fun t : ℝ => ((t, t + Real.pi) : ℝ × ℝ)) (Set.Ico 0 Real.pi) :=
    fun x _ y _ hxy => (Prod.mk.inj hxy).1
  have hinf : (Set.Ico (0:ℝ) Real.pi).Infinite := Set.Ico_infinite Real.pi_pos
  apply hinf.image hinj
  apply h1.subset
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hp := Real.pi_pos
  refine ⟨⟨ht0, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · simp only [OMA.S_mo_77167.trigPoly]
    have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp
  · simp only [ne_eq]
    intro hh
    linarith
