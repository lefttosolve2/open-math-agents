import OMAStatements.S_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

namespace OMA.X_arxiv_2201_06543

variable {A : Type} {I : SimpleGraph A}

private theorem append_project (S : Set A) (u v : List A) :
    project S (u++v) = project S u ++ project S v := by
  classical
  simp [project,List.filter_append]

private theorem cons_project (S : Set A) (a : A) (u : List A) [Decidable (a ∈ S)] :
    project S (a::u) = if a ∈ S then a::project S u else project S u := by
  classical
  by_cases h : a ∈ S <;> simp [project,h]

private theorem mem_project (S : Set A) (a : A) (u : List A) :
    a ∈ project S u ↔ a ∈ u ∧ a ∈ S := by
  classical
  simp [project]

private theorem first_split (a : A) (v : List A) (h : a ∈ v) :
    ∃ pre post, a ∉ pre ∧ v = pre ++ a::post := by
  induction v with
  | nil => simp at h
  | cons b v ih =>
    by_cases hb : a=b
    · subst b
      exact ⟨[],v,by simp,rfl⟩
    · obtain ⟨pre,post,hpre,hv⟩ := ih ((List.mem_cons.mp h).resolve_left hb)
      exact ⟨b::pre,post,by simp [hb,hpre],by simp [hv]⟩

private theorem cons_equiv (a : A) {u v : List A} (h : Relation.EqvGen (Swap I) u v) :
    Relation.EqvGen (Swap I) (a::u) (a::v) := by
  induction h with
  | rel _ _ h =>
    cases h with
    | step pre b c post hb => exact .rel _ _ (.step (a::pre) b c post hb)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem slide (a : A) (pre post : List A) (h : ∀ b ∈ pre, I.Adj b a) :
    Relation.EqvGen (Swap I) (pre++a::post) (a::(pre++post)) := by
  induction pre with
  | nil => exact .refl _
  | cons b pre ih =>
    have hh := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact .trans _ _ _ (cons_equiv b hh) (.rel _ _ (.step [] b a (pre++post) (h b (by simp))))

end OMA.X_arxiv_2201_06543

open OMA.X_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  classical
  intro A I k S hcover
  have forward (u v : List A) (h : Relation.EqvGen (Swap I) u v) :
      ∀ i, project (S i) u = project (S i) v := by
    intro i
    induction h with
    | rel _ _ h =>
      cases h with
      | step pre a b post hab =>
        have hx : ¬(a ∈ S i ∧ b ∈ S i) := fun h => (hcover a b).mpr ⟨i,h⟩ hab
        simp only [append_project,cons_project]
        by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i <;> simp_all
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hself (a : A) : ∃ i, a ∈ S i := by
    obtain ⟨i,hi,_⟩ := (hcover a a).mp (I.loopless.irrefl a)
    exact ⟨i,hi⟩
  intro u v
  refine ⟨forward u v,?_⟩
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ => .refl _
    | cons b v =>
      intro h
      obtain ⟨i,hi⟩ := hself b
      have hh := h i
      simp [cons_project,hi,project] at hh
  | cons a u ih =>
    intro h
    have hv : a ∈ v := by
      obtain ⟨i,hi⟩ := hself a
      have hm : a ∈ project (S i) (a::u) := (mem_project _ _ _).mpr ⟨by simp,hi⟩
      rw [h i] at hm
      exact ((mem_project _ _ _).mp hm).1
    obtain ⟨pre,post,hpre,rfl⟩ := first_split a v hv
    have hind (b : A) (hb : b ∈ pre) : I.Adj b a := by
      by_contra hn
      obtain ⟨i,hbi,hai⟩ := (hcover b a).mp hn
      have hmem := (mem_project (S i) b pre).mpr ⟨hb,hbi⟩
      have hh := h i
      rw [append_project,cons_project,if_pos hai,cons_project,if_pos hai] at hh
      cases hp : project (S i) pre with
      | nil => simp [hp] at hmem
      | cons c rest =>
        rw [hp] at hh
        have he := (List.cons.inj (show a::project (S i) u = c::(rest++a::project (S i) post) from hh)).1
        have hcp : c ∈ pre := ((mem_project _ _ _).mp (by rw [hp]; simp)).1
        exact hpre (he.symm ▸ hcp)
    have hs := slide a pre post hind
    have hl (i : Fin k) : project (S i) u = project (S i) (pre++post) := by
      have he := (h i).trans (forward _ _ hs i)
      by_cases ha : a ∈ S i <;> simpa [cons_project,ha] using he
    exact .trans _ _ _ (cons_equiv a (ih _ hl)) (.symm _ _ hs)
