import OMAStatements.S_mo_60164

open Set

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hm
  have hzero : 0 ≤ f 0 := (hm (show (0:ℝ) ∈ Icc 0 1 by simp)).1
  have hone : f 1 ≤ 1 := (hm (show (1:ℝ) ∈ Icc 0 1 by simp)).2
  have hg : ContinuousOn (fun x => f x - x) (Icc 0 1) :=
    hf.sub continuous_id.continuousOn
  have hmem : (0:ℝ) ∈ Icc (f 1 - 1) (f 0 - 0) := by
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num) hg hmem
  exact ⟨x,hx,sub_eq_zero.mp he⟩
