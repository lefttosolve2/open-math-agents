import OMAStatements.S_mo_323390
import Mathlib

open Set OMA.S_mo_323390

private lemma rotated (M : Circle → ℝ) (hc : Continuous M) (u v : Circle) (h : M u < M v) : {p | IsDoublePoint M p}.Infinite := by
  let z := u⁻¹ * v
  let s := (z : ℂ).arg
  have hs : -Real.pi < s := Complex.neg_pi_lt_arg _
  have hs' : s ≤ Real.pi := Complex.arg_le_pi _
  have ⟨t, ht, he⟩ : ∃ t ∈ Ico 0 (2*Real.pi), Circle.exp t = z := by
    by_cases H : 0 ≤ s
    · exact ⟨s, ⟨H, by linarith [Real.pi_pos]⟩, Circle.exp_arg z⟩
    · refine ⟨s + 2*Real.pi, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]; exact Circle.exp_arg z
  change Circle.exp t = u⁻¹ * v at he
  let f := fun x : ℝ => M (u * Circle.exp x)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have h0 : f 0 = M u := by simp [f]
  have hv : f t = M v := by simp [f, he]
  have h2 : f (2 * Real.pi) = M u := by simp [f]
  apply (Set.Ioo_infinite h).mono
  intro p hp
  obtain ⟨a, ha, ea⟩ := intermediate_value_Icc ht.1 cf.continuousOn (show p ∈ Icc (f 0) (f t) by rw [h0,hv]; exact ⟨hp.1.le,hp.2.le⟩)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Icc' ht.2.le cf.continuousOn (show p ∈ Icc (f (2 * Real.pi)) (f t) by rw [h2,hv]; exact ⟨hp.1.le,hp.2.le⟩)
  refine ⟨_, _, ?_, ea, eb⟩
  intro eq
  have e := mul_left_cancel eq

  have hb' : b ≠ 2 * Real.pi := by rintro rfl; exact hp.1.ne (h2.symm.trans eb)
  have ab := Circle.exp_injOn_Ico (by simp : 2*Real.pi - 0 ≤ 2*Real.pi) (show a ∈ Ico 0 (2*Real.pi) from ⟨ha.1, ha.2.trans_lt ht.2⟩) (show b ∈ Ico 0 (2*Real.pi) from ⟨ht.1.trans hb.1, lt_of_le_of_ne hb.2 hb'⟩) e
  have at' : a = t := le_antisymm ha.2 (ab ▸ hb.1)
  exact hp.2.ne (ea.symm.trans (at' ▸ hv))

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hc ⟨u,v,h⟩
  rcases lt_or_gt_of_ne h with hh | hh
  · exact rotated M hc u v hh
  · exact rotated M hc v u hh
