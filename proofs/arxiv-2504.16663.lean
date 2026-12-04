import OMAStatements.S_arxiv_2504_16663

open Finset OMA.S_arxiv_2504_16663

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  classical
  intro B _ n a x
  let E := Fin (n+1) → Bool
  let term (e : E) (i : Fin (n+1)) := if e i then a i else (a i)ᶜ
  let c (e : E) := cell a e
  have hle (e : E) (i : Fin (n+1)) : c e ≤ term e i := inf_le (mem_univ i)
  have hc (S : Finset (Fin (n+1))) : (univ : Finset E).sup (fun e => S.inf (term e)) = ⊤ := by
    induction S using Finset.induction_on with
    | empty =>
      apply le_antisymm le_top
      simpa using (Finset.le_sup (s := (univ : Finset E)) (f := fun e => (∅ : Finset (Fin (n+1))).inf (term e))
        (mem_univ (fun _ => false)))
    | @insert i S hi ih =>
      apply top_unique
      rw [← ih]
      apply Finset.sup_le
      intro e _
      let e₁ := Function.update e i true
      let e₂ := Function.update e i false
      have hS (b : Bool) : S.inf (term (Function.update e i b)) = S.inf (term e) := by
        apply inf_congr rfl
        intro j hj
        have hj' : j ≠ i := fun he => hi (he ▸ hj)
        simp [term,Function.update_of_ne hj']
      have h₁ : (insert i S).inf (term e₁) = a i ⊓ S.inf (term e) := by
        rw [inf_insert,hS true]
        simp [e₁,term]
      have h₂ : (insert i S).inf (term e₂) = (a i)ᶜ ⊓ S.inf (term e) := by
        rw [inf_insert,hS false]
        simp [e₂,term]
      calc
        S.inf (term e) = (insert i S).inf (term e₁) ⊔ (insert i S).inf (term e₂) := by
          rw [h₁,h₂,← inf_sup_right,sup_compl_eq_top,top_inf_eq]
        _ ≤ _ := sup_le
          (Finset.le_sup (f := fun e : E => (insert i S).inf (term e)) (mem_univ e₁))
          (Finset.le_sup (f := fun e : E => (insert i S).inf (term e)) (mem_univ e₂))
  have htop : (univ : Finset E).sup c = ⊤ := hc univ
  have hdis (e f : E) (h : e ≠ f) : Disjoint (c e) (c f) := by
    have he : ∃ i, e i ≠ f i := by contrapose! h; exact funext h
    obtain ⟨i,hi⟩ := he
    have h₁ := hle e i
    have h₂ := hle f i
    cases he : e i <;> cases hf : f i <;> simp_all [term]
    · exact Disjoint.mono h₁ h₂ disjoint_compl_left
    · exact Disjoint.mono h₁ h₂ disjoint_compl_right
  let U := {u : B | ∃ s : Finset E, u = s.sup c}
  have hsup {u v : B} (hu : u ∈ U) (hv : v ∈ U) : u ⊔ v ∈ U := by
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    exact ⟨s ∪ t,(sup_union).symm⟩
  have hcompl {u : B} (hu : u ∈ U) : uᶜ ∈ U := by
    obtain ⟨s,rfl⟩ := hu
    let t := (univ : Finset E) \ s
    have he : s ∪ t = (univ : Finset E) := by
      ext e
      by_cases h : e ∈ s <;> simp [t,h]
    have hd : Disjoint (s.sup c) (t.sup c) := by
      apply Finset.disjoint_sup_left.mpr
      intro e he
      apply Finset.disjoint_sup_right.mpr
      intro f hf
      exact hdis e f (fun heq => (mem_sdiff.mp hf).2 (heq ▸ he))
    have hco : Codisjoint (s.sup c) (t.sup c) := codisjoint_iff_le_sup.mpr (by rw [← sup_union,he,htop])
    exact ⟨t,(IsCompl.eq_compl ⟨hd.symm,hco.symm⟩).symm⟩
  let L : BooleanSubalgebra B :=
    { carrier := U
      supClosed' := fun _ hu _ hv => hsup hu hv
      infClosed' := fun _ hu _ hv => by
        simpa only [compl_sup,compl_compl] using hcompl (hsup (hcompl hu) (hcompl hv))
      compl_mem' := fun hu => hcompl hu
      bot_mem' := ⟨∅,by simp⟩ }
  have hgen (i : Fin (n+1)) : a i ∈ L := by
    let s := (univ : Finset E).filter fun e => e i = true
    let t := (univ : Finset E).filter fun e => e i = false
    have he : s ∪ t = (univ : Finset E) := by
      ext e
      cases h : e i <;> simp [s,t,h]
    have h₁ : s.sup c ≤ a i := Finset.sup_le (fun e he => by
      have h : e i = true := (mem_filter.mp he).2
      simpa [term,h] using hle e i)
    have h₂ : t.sup c ≤ (a i)ᶜ := Finset.sup_le (fun e he => by
      have h : e i = false := (mem_filter.mp he).2
      simpa [term,h] using hle e i)
    refine ⟨s,?_⟩
    have htop' : s.sup c ⊔ t.sup c = ⊤ := by rw [← sup_union,he,htop]
    calc
      a i = a i ⊓ (s.sup c ⊔ t.sup c) := by simp [htop']
      _ = _ := by rw [inf_sup_left,inf_eq_right.mpr h₁,((disjoint_compl_right.mono_right h₂ : Disjoint (a i) (t.sup c)).eq_bot),sup_bot_eq]
  constructor
  · intro hx
    exact (BooleanSubalgebra.closure_le.mpr (by rintro _ ⟨i,rfl⟩; exact hgen i)) hx
  · rintro ⟨s,rfl⟩
    let R := BooleanSubalgebra.closure (Set.range a)
    apply Finset.sup_mem (R : Set B) R.bot_mem (fun u hu v hv => R.sup_mem hu hv)
    intro e _
    apply Finset.inf_mem (R : Set B) R.top_mem (fun u hu v hv => R.inf_mem hu hv)
    intro i _
    have hm : a i ∈ R := BooleanSubalgebra.subset_closure ⟨i,rfl⟩
    change term e i ∈ R
    cases h : e i <;> simp only [term,h,Bool.false_eq_true,if_false,if_true]
    · exact R.compl_mem hm
    · exact hm
