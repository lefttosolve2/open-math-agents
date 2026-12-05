import OMAStatements.S_mo_427978

namespace OMA.P_mo_427978

open Set

theorem solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex : ∀ i : Fin k, ∃ x ∈ Icc (0 : ℝ) 1, f x = c i := by
    intro i
    have hmem : c i ∈ Icc (f 0) (f 1) := ⟨(hlo i).le, (hhi i).le⟩
    exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf hmem
  choose a ha_mem ha_eq using hex
  refine ⟨a, fun i => ⟨ha_mem i, ha_eq i⟩, fun i j hij => ?_⟩
  by_contra hle
  push_neg at hle
  have hfle : f (a j) ≤ f (a i) := hm (ha_mem j) (ha_mem i) hle
  rw [ha_eq i, ha_eq j] at hfle
  exact (hc hij).not_ge hfle

end OMA.P_mo_427978

theorem OMA.solution : type_of% @OMA.S_mo_427978.main :=
  OMA.P_mo_427978.solution
