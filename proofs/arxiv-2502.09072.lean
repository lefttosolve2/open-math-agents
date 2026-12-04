import OMAStatements.S_arxiv_2502_09072

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072.main := by
  classical
  intro n r s E _ u v _ _ hrefine
  let A := E.filter fun e => u e.1 < u e.2
  let B := E.filter fun e => v e.1 < v e.2
  let C := E.filter fun e => v e.1 = v e.2 ∧ u e.1 < u e.2
  have he : A = B ∪ C := by
    ext e
    simp only [A,B,C,mem_filter,mem_union]
    constructor
    · rintro ⟨hE,hu⟩
      rcases lt_trichotomy (v e.1) (v e.2) with hv | hv | hv
      · exact Or.inl ⟨hE,hv⟩
      · exact Or.inr ⟨hE,hv,hu⟩
      · exact ((hrefine _ _ hv).not_gt hu).elim
    · rintro (⟨hE,hv⟩ | ⟨hE,_,hu⟩)
      · exact ⟨hE,hrefine _ _ hv⟩
      · exact ⟨hE,hu⟩
  have hd : Disjoint B C := disjoint_left.mpr fun e hb hc =>
    (mem_filter.mp hb).2.ne (mem_filter.mp hc).2.1
  have hf := card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n => v e.1)
    (s := C) (t := univ) (fun e _ => mem_univ _)
  change A.card = B.card + _
  rw [he,card_union_of_disjoint hd,hf]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ext e
  simp only [C,mem_filter]
  constructor
  · rintro ⟨⟨he,hev,heu⟩,hej⟩
    exact ⟨he,hej,hev.symm.trans hej,heu⟩
  · rintro ⟨he,h₁,h₂,hu⟩
    exact ⟨⟨he,h₁.trans h₂.symm,hu⟩,h₁⟩
