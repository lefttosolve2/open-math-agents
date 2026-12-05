import OMAStatements.S_mo_46692

namespace OMA.P_mo_46692

theorem solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have hd1 : ∀ z : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z z := by
    intro z
    have h := ((hasDerivAt_pow 2 z).add_const (y ^ 2)).div_const (2 : ℝ)
    rwa [show ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = z by norm_num] at h
  have hd2 : ∀ z : ℝ, HasDerivAt (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z z := by
    intro z
    have h := ((hasDerivAt_pow 2 z).const_add (x ^ 2)).div_const (2 : ℝ)
    rwa [show ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = z by norm_num] at h
  have hf1 : (fun z : ℝ => deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z) = id :=
    funext fun z => (hd1 z).deriv
  have hf2 : (fun z : ℝ => deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z) = id :=
    funext fun z => (hd2 z).deriv
  refine ⟨(hd1 x).deriv, (hd2 y).deriv, ?_, ?_⟩
  · rw [hf1]; exact (hasDerivAt_id x).deriv
  · rw [hf2]; exact (hasDerivAt_id y).deriv

end OMA.P_mo_46692

theorem OMA.solution : type_of% @OMA.S_mo_46692.main :=
  OMA.P_mo_46692.solution
