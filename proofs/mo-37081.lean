import OMAStatements.S_mo_37081

open OMA.S_mo_37081

theorem OMA.solution : type_of% @OMA.S_mo_37081.main := by
  intro P O rule
  refine ⟨?_, ?_, ?_⟩
  · intro U r
    apply Subtype.ext
    funext p
    rfl
  · intro U V W h k r
    apply Subtype.ext
    funext p
    rfl
  · intro I U V h hcov hrules r hcomp
    classical
    have agree (i j : I) (p : P) (hpi : p ∈ V i) (hpj : p ∈ V j) :
        (r i).val ⟨p, hpi⟩ = (r j).val ⟨p, hpj⟩ := by
      have e := congrArg
        (fun x : Record O rule (V i ∩ V j) => x.val) (hcomp i j)
      have e' := congrFun e ⟨p, by exact ⟨hpi, hpj⟩⟩
      simpa only [forget] using e'
    have hcov' : ∀ p : U, ∃ i, (p : P) ∈ V i := by
      intro p
      exact hcov (p : P) p.property
    choose idx hidx using hcov'
    let value : (p : U) → O p :=
      fun p => (r (idx p)).val ⟨(p : P), hidx p⟩
    have hvalid : ∀ (T : Set P) (hT : T ⊆ U),
        rule T (fun p => value ⟨(p : P), hT p.property⟩) := by
      intro T hT
      by_cases hr : rule T (fun p => value ⟨(p : P), hT p.property⟩)
      · exact hr
      · obtain ⟨i, hi⟩ :=
          hrules T hT ⟨(fun p => value ⟨(p : P), hT p.property⟩), hr⟩
        have heq : (fun p : T => value ⟨(p : P), hT p.property⟩) =
            (fun p : T => (r i).val ⟨(p : P), hi p.property⟩) := by
          funext p
          have h1 : (p : P) ∈ V (idx (⟨(p : P), hT p.property⟩ : U)) :=
            hidx (⟨(p : P), hT p.property⟩ : U)
          have h2 : (p : P) ∈ V i := hi p.property
          simpa only [value] using
            (agree (idx (⟨(p : P), hT p.property⟩ : U)) i (p : P) h1 h2)
        rw [heq]
        exact (r i).property T hi
    let s : Record O rule U := ⟨value, hvalid⟩
    refine ⟨s, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      funext p
      let p' : V i := ⟨(p : P), p.property⟩
      have hp : p = p' := by
        apply Subtype.ext
        rfl
      rw [hp]
      have h1 : (p' : P) ∈ V (idx (⟨(p' : P), h i p'.property⟩ : U)) :=
        hidx (⟨(p' : P), h i p'.property⟩ : U)
      have h2 : (p' : P) ∈ V i := p'.property
      simpa only [forget, s, value, p'] using
        (agree (idx (⟨(p' : P), h i p'.property⟩ : U)) i (p' : P) h1 h2)
    · intro s' hs'
      apply Subtype.ext
      funext p
      let y : V (idx p) := ⟨(p : P), hidx p⟩
      have e := congrArg
        (fun x : Record O rule (V (idx p)) => x.val) (hs' (idx p))
      have e' := congrFun e y
      have h_eq : (⟨(p : P), h (idx p) (hidx p)⟩ : U) = p := by
        apply Subtype.ext
        rfl
      simpa only [forget, s, value, h_eq, y] using e'
