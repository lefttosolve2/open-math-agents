import OMAStatements.S_arxiv_2201_06543

namespace OMA.P_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

private lemma project_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  classical
  simp only [project, List.filter_append]

private lemma project_cons_mem {A : Type} {S : Set A} {a : A} (ha : a ∈ S) (u : List A) :
    project S (a :: u) = a :: project S u := by
  classical
  simp [project, ha]

private lemma project_cons_notMem {A : Type} {S : Set A} {a : A} (ha : a ∉ S) (u : List A) :
    project S (a :: u) = project S u := by
  classical
  simp [project, ha]

private lemma swap_preserves_project {A : Type} {I : SimpleGraph A} {S : Set A}
    (hcover : ∀ a b, a ∈ S → b ∈ S → ¬ I.Adj a b) {u v : List A} (h : Swap I u v) :
    project S u = project S v := by
  cases h with
  | step pre a b post hadj =>
    rw [project_append, project_append]
    congr 1
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun hb => hcover a b ha hb hadj
      rw [project_cons_mem ha, project_cons_notMem hb, project_cons_notMem hb, project_cons_mem ha]
    · by_cases hb : b ∈ S
      · rw [project_cons_notMem ha, project_cons_mem hb, project_cons_mem hb, project_cons_notMem ha]
      · rw [project_cons_notMem ha, project_cons_notMem hb, project_cons_notMem hb, project_cons_notMem ha]

private lemma eqvGen_swap_cons {A : Type} {I : SimpleGraph A} (a : A) {u v : List A}
    (h : Relation.EqvGen (Swap I) u v) : Relation.EqvGen (Swap I) (a :: u) (a :: v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | step pre x₁ x₂ post hadj =>
      exact Relation.EqvGen.rel _ _ (Swap.step (a :: pre) x₁ x₂ post hadj)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_swap_move_front {A : Type} {I : SimpleGraph A} (a : A)
    (pre post : List A) (hind : ∀ b ∈ pre, I.Adj a b) :
    Relation.EqvGen (Swap I) (a :: (pre ++ post)) (pre ++ a :: post) := by
  induction pre with
  | nil => exact Relation.EqvGen.refl _
  | cons b pre' ih =>
    have hab : I.Adj a b := hind b List.mem_cons_self
    have hstep : Swap I (a :: b :: (pre' ++ post)) (b :: a :: (pre' ++ post)) :=
      Swap.step [] a b (pre' ++ post) hab
    have htail : Relation.EqvGen (Swap I) (b :: a :: (pre' ++ post)) (b :: (pre' ++ a :: post)) :=
      eqvGen_swap_cons b (ih fun c hc => hind c (List.mem_cons_of_mem _ hc))
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) htail

private lemma mem_of_mem_project {A : Type} {S : Set A} {a : A} {w : List A}
    (h : a ∈ project S w) : a ∈ w := by
  classical
  exact (List.mem_filter.mp h).1

private lemma split_first_occ {A : Type} [DecidableEq A] {a : A} {v : List A} (hv : a ∈ v) :
    ∃ pre post : List A, v = pre ++ a :: post ∧ a ∉ pre := by
  induction v with
  | nil => cases hv
  | cons b v' ih =>
    by_cases hba : b = a
    · subst hba
      exact ⟨[], v', rfl, by simp⟩
    · have hv' : a ∈ v' := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact (hba rfl).elim
        · exact h
      obtain ⟨pre, post, rfl, hnot⟩ := ih hv'
      exact ⟨b :: pre, post, rfl, by simp [Ne.symm hba, hnot]⟩

theorem solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  classical
  intro A I k S hcover u v
  constructor
  · intro heqv i
    induction heqv with
    | rel x y hxy =>
      exact swap_preserves_project (fun a b ha hb => (hcover a b).mpr ⟨i, ha, hb⟩) hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hproj
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => exact Relation.EqvGen.refl []
      | cons b v' =>
        exfalso
        obtain ⟨i, hb, _⟩ := (hcover b b).mp (I.irrefl)
        have hi := hproj i
        rw [project_cons_mem hb] at hi
        simp [project] at hi
    | cons a u' ih =>
      -- Find an i with a ∈ S i (since ¬ I.Adj a a)
      obtain ⟨i₀, ha₀, _⟩ := (hcover a a).mp (I.irrefl)
      have ha_in_v : a ∈ v := by
        have hi := hproj i₀
        rw [project_cons_mem ha₀] at hi
        have hmem : a ∈ project (S i₀) v := by rw [← hi]; exact List.mem_cons_self
        exact mem_of_mem_project hmem
      obtain ⟨pre, post, rfl, ha_not_pre⟩ := split_first_occ ha_in_v
      have hind : ∀ b ∈ pre, I.Adj a b := by
        intro b hb
        by_contra hnotadj
        obtain ⟨i, haS, hbS⟩ := (hcover a b).mp hnotadj
        have hi := hproj i
        rw [project_cons_mem haS, project_append, project_cons_mem haS] at hi
        -- Wait: project (S i) pre is nonempty (contains b), so its head is in pre, hence ≠ a!
        have hb_proj : b ∈ project (S i) pre := by
          simp only [project, List.mem_filter, decide_eq_true_eq]
          exact ⟨hb, hbS⟩
        cases hpre : project (S i) pre with
        | nil => rw [hpre] at hb_proj; cases hb_proj
        | cons c rest =>
          rw [hpre] at hi
          have hca : c = a := (List.cons.inj hi).1.symm
          have hc_pre : c ∈ pre := mem_of_mem_project (by rw [hpre]; exact List.mem_cons_self)
          exact ha_not_pre (hca ▸ hc_pre)
      have hproj' : ∀ i, project (S i) u' = project (S i) (pre ++ post) := by
        intro i
        have hi := hproj i
        by_cases haS : a ∈ S i
        · have hpre_empty : project (S i) pre = [] := by
            by_contra hne
            cases hpre : project (S i) pre with
            | nil => exact hne hpre
            | cons c rest =>
              have hc_pre : c ∈ pre := mem_of_mem_project (by rw [hpre]; exact List.mem_cons_self)
              have hcS : c ∈ S i := by
                have hcm : c ∈ project (S i) pre := by rw [hpre]; exact List.mem_cons_self
                exact of_decide_eq_true (List.mem_filter.mp hcm).2
              exact (hcover a c).mpr ⟨i, haS, hcS⟩ (hind c hc_pre)
          rw [project_cons_mem haS, project_append, hpre_empty, List.nil_append,
            project_cons_mem haS] at hi
          rw [project_append, hpre_empty, List.nil_append]
          exact (List.cons.inj hi).2
        · rw [project_cons_notMem haS, project_append, project_cons_notMem haS] at hi
          rw [project_append]
          exact hi
      have h1 : Relation.EqvGen (Swap I) (a :: u') (a :: (pre ++ post)) :=
        eqvGen_swap_cons a (ih (pre ++ post) hproj')
      have h2 : Relation.EqvGen (Swap I) (a :: (pre ++ post)) (pre ++ a :: post) :=
        eqvGen_swap_move_front a pre post hind
      exact Relation.EqvGen.trans _ _ _ h1 h2

end OMA.P_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main :=
  OMA.P_arxiv_2201_06543.solution
