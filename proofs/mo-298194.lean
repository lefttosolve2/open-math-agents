import OMAStatements.S_mo_298194

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra! h
  have hc : ({⊤} : Set L)ᶜ ⊆ ⋃ a ∈ J, (Set.Ici a)ᶜ := fun x hx =>
    by_contra fun h' => hx (top_unique (hSup ▸ sSup_le (by simpa using h')))
  have := measure_union_le (μ := μ) {⊤} {⊤}ᶜ
  rw [Set.union_compl_self, measure_univ, hTop, measure_mono_null hc
    ((measure_biUnion_null_iff J.to_countable).2 fun a ha => by
      rw [prob_compl_eq_one_sub (hm a ha), tsub_eq_zero_of_le (h a ha)])] at this
  simp at this
