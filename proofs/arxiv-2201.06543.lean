import OMAStatements.S_arxiv_2201_06543
import Mathlib

namespace OMA.P_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

lemma project_nil' {A : Type} (S : Set A) : project S ([] : List A) = [] := by
  simp [project]

lemma project_cons_mem' {A : Type} (S : Set A) (a : A) (w : List A) (h : a ∈ S) :
    project S (a :: w) = a :: project S w := by
  simp [project, h]

lemma project_cons_not_mem' {A : Type} (S : Set A) (a : A) (w : List A) (h : a ∉ S) :
    project S (a :: w) = project S w := by
  simp [project, h]

lemma project_append' {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  simp [project]

lemma mem_project_iff {A : Type} (S : Set A) (p : List A) (b : A) :
    b ∈ project S p ↔ b ∈ p ∧ b ∈ S := by
  simp [project]

lemma project_eq_nil' {A : Type} (S : Set A) (p : List A) (h : ∀ b ∈ p, b ∉ S) :
    project S p = [] := by
  cases hp : project S p with
  | nil => rfl
  | cons c r =>
    exfalso
    have hc : c ∈ project S p := by rw [hp]; exact List.mem_cons_self
    have hc' := (mem_project_iff S p c).mp hc
    exact h c hc'.1 hc'.2

lemma swap_cons {A : Type} (I : SimpleGraph A) (a : A) {x y : List A} (h : Swap I x y) :
    Swap I (a :: x) (a :: y) := by
  cases h with
  | step pre c d post h => exact Swap.step (a :: pre) c d post h

lemma eqv_cons {A : Type} (I : SimpleGraph A) (a : A) {x y : List A}
    (h : Relation.EqvGen (Swap I) x y) :
    Relation.EqvGen (Swap I) (a :: x) (a :: y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (swap_cons I a h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma eqv_move {A : Type} (I : SimpleGraph A) (a : A) (p q : List A)
    (h : ∀ b ∈ p, I.Adj a b) :
    Relation.EqvGen (Swap I) (p ++ a :: q) (a :: (p ++ q)) := by
  induction p with
  | nil => exact Relation.EqvGen.refl _
  | cons b p ih =>
    have h1 : Relation.EqvGen (Swap I) (b :: (p ++ a :: q)) (b :: a :: (p ++ q)) :=
      eqv_cons I b (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    have h2 : Swap I (b :: a :: (p ++ q)) (a :: b :: (p ++ q)) :=
      Swap.step [] b a (p ++ q) (h b List.mem_cons_self).symm
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)

lemma swap_project {A : Type} (I : SimpleGraph A) (S : Set A)
    (hS : ∀ a b, a ∈ S → b ∈ S → ¬ I.Adj a b) {x y : List A} (h : Swap I x y) :
    project S x = project S y := by
  cases h with
  | step pre a b post hab =>
    rw [project_append', project_append']
    congr 1
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun hb => hS a b ha hb hab
      rw [project_cons_mem' S a _ ha, project_cons_not_mem' S b _ hb,
        project_cons_not_mem' S b _ hb, project_cons_mem' S a _ ha]
    · rw [project_cons_not_mem' S a _ ha]
      by_cases hb : b ∈ S
      · rw [project_cons_mem' S b _ hb, project_cons_mem' S b _ hb,
          project_cons_not_mem' S a _ ha]
      · rw [project_cons_not_mem' S b _ hb, project_cons_not_mem' S b _ hb,
          project_cons_not_mem' S a _ ha]

lemma back {A : Type} (I : SimpleGraph A) (k : ℕ) (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) :
    ∀ u v : List A, (∀ i, project (S i) u = project (S i) v) →
      Relation.EqvGen (Swap I) u v := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => exact Relation.EqvGen.refl _
    | cons b v =>
      exfalso
      obtain ⟨i, hi, _⟩ := (hS b b).mp I.irrefl
      have h1 := h i
      rw [project_nil', project_cons_mem' _ _ _ hi] at h1
      exact List.cons_ne_nil _ _ h1.symm
  | cons a u ih =>
    intro v h
    obtain ⟨i0, hi0, _⟩ := (hS a a).mp I.irrefl
    have hav : a ∈ v := by
      have h1 := h i0
      rw [project_cons_mem' _ _ _ hi0] at h1
      have h2 : a ∈ project (S i0) v := by
        rw [← h1]; exact List.mem_cons_self
      exact ((mem_project_iff _ _ _).mp h2).1
    obtain ⟨p, q, rfl, hap⟩ := List.eq_append_cons_of_mem hav
    have hadj : ∀ b ∈ p, I.Adj a b := by
      intro b hb
      by_contra hnadj
      obtain ⟨j, haj, hbj⟩ := (hS a b).mp hnadj
      have h1 := h j
      rw [project_cons_mem' _ _ _ haj, project_append'] at h1
      have hbp : b ∈ project (S j) p := (mem_project_iff _ _ _).mpr ⟨hb, hbj⟩
      cases hpp : project (S j) p with
      | nil =>
        rw [hpp] at hbp
        exact List.not_mem_nil hbp
      | cons c r =>
        rw [hpp] at h1
        have hc : c ∈ project (S j) p := by rw [hpp]; exact List.mem_cons_self
        have hcp := ((mem_project_iff _ _ _).mp hc).1
        have hac : a = c := by
          have h3 := congrArg List.head? h1
          simpa using h3
        exact hap (hac ▸ hcp)
    have hproj : ∀ i, project (S i) u = project (S i) (p ++ q) := by
      intro i
      have hi := h i
      rw [project_append'] at hi
      rw [project_append']
      by_cases hai : a ∈ S i
      · have hp : project (S i) p = [] :=
          project_eq_nil' _ _ (fun b hb hbi => (hS a b).mpr ⟨i, hai, hbi⟩ (hadj b hb))
        rw [project_cons_mem' _ _ _ hai, project_cons_mem' _ _ _ hai, hp] at hi
        rw [hp]
        simpa using hi
      · rw [project_cons_not_mem' _ _ _ hai, project_cons_not_mem' _ _ _ hai] at hi
        exact hi
    have h1 := eqv_cons I a (ih (p ++ q) hproj)
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (eqv_move I a p q hadj))

end OMA.P_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hS u v
  constructor
  · intro h i
    induction h with
    | rel x y h =>
      exact OMA.P_arxiv_2201_06543.swap_project I (S i)
        (fun a b ha hb => (hS a b).mpr ⟨i, ha, hb⟩) h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · exact OMA.P_arxiv_2201_06543.back I k S hS u v
