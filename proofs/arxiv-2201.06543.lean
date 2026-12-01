import OMAStatements.S_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

private lemma project_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  simp [project]

private lemma project_cons_mem {A : Type} {S : Set A} {a : A} (h : a ∈ S) (u : List A) :
    project S (a :: u) = a :: project S u := by
  simp [project, h]

private lemma project_cons_notMem {A : Type} {S : Set A} {a : A} (h : a ∉ S) (u : List A) :
    project S (a :: u) = project S u := by
  simp [project, h]

private lemma cons_equiv {A : Type} {I : SimpleGraph A} (a : A) {u v : List A}
    (h : Relation.EqvGen (Swap I) u v) :
    Relation.EqvGen (Swap I) (a :: u) (a :: v) := by
  induction h with
  | rel _ _ h =>
    cases h with
    | step pre b c post hbc =>
      exact .rel _ _ (.step (a :: pre) b c post hbc)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma move_to_front {A : Type} {I : SimpleGraph A} (a : A) (pre post : List A)
    (hind : ∀ b ∈ pre, I.Adj a b) :
    Relation.EqvGen (Swap I) (pre ++ a :: post) (a :: (pre ++ post)) := by
  induction pre with
  | nil => exact .refl _
  | cons b pre ih =>
    have h := cons_equiv b (ih (fun c hc => hind c (List.mem_cons_of_mem b hc)))
    exact .trans _ _ _ h (.rel _ _ (.step [] b a (pre ++ post)
      (hind b (List.mem_cons_self ..)).symm))

private lemma extract {A : Type} {I : SimpleGraph A} {k : ℕ} {S : Fin k → Set A}
    (hcover : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i)
    (a : A) (v : List A) (hv : ∀ i, a ∈ S i → ∃ w, project (S i) v = a :: w) :
    ∃ pre post, v = pre ++ a :: post ∧ ∀ b ∈ pre, I.Adj a b := by
  classical
  induction v with
  | nil =>
    obtain ⟨i, hi, _⟩ := (hcover a a).mp (I.irrefl (v := a))
    obtain ⟨w, hw⟩ := hv i hi
    simp [project] at hw
  | cons b v ih =>
    by_cases hba : b = a
    · subst b
      exact ⟨[], v, rfl, by simp⟩
    have hnot (i : Fin k) (ha : a ∈ S i) : b ∉ S i := by
      intro hb
      obtain ⟨w, hw⟩ := hv i ha
      rw [project_cons_mem hb] at hw
      exact hba (List.cons.inj hw).1
    have hab : I.Adj a b := by
      by_contra h
      obtain ⟨i, ha, hb⟩ := (hcover a b).mp h
      exact hnot i ha hb
    obtain ⟨pre, post, heq, hind⟩ := ih fun i ha => by
      obtain ⟨w, hw⟩ := hv i ha
      exact ⟨w, by simpa only [project_cons_notMem (hnot i ha)] using hw⟩
    refine ⟨b :: pre, post, by simp [heq], ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact hind c hc

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hcover
  classical
  have forward {u v} (h : Relation.EqvGen (Swap I) u v) (i : Fin k) :
      project (S i) u = project (S i) v := by
    induction h with
    | rel _ _ h =>
      cases h with
      | step pre a b post hab =>
        rw [project_append, project_append]
        congr 1
        by_cases ha : a ∈ S i
        · have hb : b ∉ S i := fun hb => (hcover a b).mpr ⟨i, ha, hb⟩ hab
          simp only [project_cons_mem ha, project_cons_notMem hb]
        · by_cases hb : b ∈ S i <;> simp [project_cons_mem, project_cons_notMem, ha, hb]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro u
  induction u with
  | nil =>
    intro v
    refine ⟨forward, ?_⟩
    intro h
    cases v with
    | nil => exact .refl _
    | cons a v =>
      obtain ⟨i, hi, _⟩ := (hcover a a).mp (I.irrefl (v := a))
      have hbad := h i
      rw [project_cons_mem hi] at hbad
      simp [project] at hbad
  | cons a u ih =>
    intro v
    refine ⟨forward, ?_⟩
    intro h
    obtain ⟨pre, post, rfl, hind⟩ := extract hcover a v fun i ha =>
      ⟨project (S i) u, by simpa only [project_cons_mem ha] using (h i).symm⟩
    have hmove := move_to_front a pre post hind
    have htail : ∀ i, project (S i) u = project (S i) (pre ++ post) := by
      intro i
      have heq := (h i).trans (forward hmove i)
      by_cases hi : a ∈ S i
      · exact List.cons.inj (by simpa only [project_cons_mem hi] using heq :
          a :: project (S i) u = a :: project (S i) (pre ++ post)) |>.2
      · simpa only [project_cons_notMem hi] using heq
    exact .trans _ _ _ (cons_equiv a ((ih _).mpr htail)) (.symm _ _ hmove)
