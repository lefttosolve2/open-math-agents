import OMAStatements.S_mo_52328

-- Problem: Consistent r.e. extensions of non r.e. theories.
-- Upstream: formal-conjectures statements/mo-52328.lean:0 (declaration OMA.S_mo_52328.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_52328 FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_52328.main := by
  classical
  intro L _ T _ _
  constructor
  · rintro ⟨A, hTA, hAsat, e, rfl⟩
    refine ⟨{e}, ?_⟩
    intro F W hFT
    refine ⟨e, Finset.mem_singleton_self e, hFT.trans hTA, ?_⟩
    exact hAsat.mono Set.inter_subset_left
  · rintro ⟨C, hC⟩
    by_contra hnone
    have hall : ∀ e ∈ C, (∃ p ∈ T, p ∉ listed e) ∨
        (∃ W : Finset L.Sentence, (↑W : L.Theory) ⊆ listed e ∧ ¬ Theory.IsSatisfiable (↑W : L.Theory)) := by
      intro e _
      by_cases hsub : T ⊆ listed e
      · right
        have hunsat : ¬ (listed e).IsSatisfiable := fun hsat =>
          hnone ⟨listed e, hsub, hsat, e, rfl⟩
        rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
        by_contra hnoW
        apply hunsat
        intro W hWsub
        by_contra hWunsat
        exact hnoW ⟨W, hWsub, hWunsat⟩
      · left
        exact Set.not_subset.mp hsub
    let C1 : Finset Nat.Partrec.Code := C.filter (fun e => ∃ p ∈ T, p ∉ listed e)
    let C2 : Finset Nat.Partrec.Code :=
      C.filter (fun e => ∃ W : Finset L.Sentence,
        (↑W : L.Theory) ⊆ listed e ∧ ¬ Theory.IsSatisfiable (↑W : L.Theory))
    let F : Finset L.Sentence := C1.attach.image (fun e => (Finset.mem_filter.mp e.2).2.choose)
    let W : Finset L.Sentence := C2.attach.biUnion (fun e => (Finset.mem_filter.mp e.2).2.choose)
    have hFT : (↑F : L.Theory) ⊆ T := by
      intro p hp
      rw [Finset.mem_coe] at hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp e.2).2.choose_spec.1
    obtain ⟨e, heC, hFe, hWesat⟩ := hC F W hFT
    rcases hall e heC with h1 | h2
    · have he1 : e ∈ C1 := Finset.mem_filter.mpr ⟨heC, h1⟩
      let e' : {x // x ∈ C1} := ⟨e, he1⟩
      have hpF : (Finset.mem_filter.mp e'.2).2.choose ∈ F :=
        Finset.mem_image.mpr ⟨e', Finset.mem_attach _ _, rfl⟩
      have hpin : (Finset.mem_filter.mp e'.2).2.choose ∈ listed e := hFe hpF
      exact (Finset.mem_filter.mp e'.2).2.choose_spec.2 hpin
    · have he2 : e ∈ C2 := Finset.mem_filter.mpr ⟨heC, h2⟩
      let e' : {x // x ∈ C2} := ⟨e, he2⟩
      let We : Finset L.Sentence := (Finset.mem_filter.mp e'.2).2.choose
      have hWe_sub : (↑We : L.Theory) ⊆ listed e := (Finset.mem_filter.mp e'.2).2.choose_spec.1
      have hWe_unsat : ¬ Theory.IsSatisfiable (↑We : L.Theory) := (Finset.mem_filter.mp e'.2).2.choose_spec.2
      have hWe_W : (↑We : L.Theory) ⊆ (↑W : L.Theory) := by
        intro p hp
        rw [Finset.mem_coe] at hp ⊢
        exact Finset.mem_biUnion.mpr ⟨e', Finset.mem_attach _ _, hp⟩
      have hWe_inter : (↑We : L.Theory) ⊆ listed e ∩ ↑W :=
        Set.subset_inter hWe_sub hWe_W
      exact hWe_unsat (hWesat.mono hWe_inter)
