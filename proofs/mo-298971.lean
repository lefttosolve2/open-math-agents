import OMAStatements.S_mo_298971
import Mathlib

namespace OMA.P298971
open OMA.S_mo_298971

lemma part1 {A : Type*} (f g : Operation A) (S : Set A)
    (hd : Distributes f g) (hg : ClosedUnder g S) : ClosedUnder g (closure f S) := by
  classical
  have P : ∀ m : ℕ, ∀ y : Fin g.1 → A, (∀ i, Generated f S (y i)) →
      (∀ i : Fin g.1, m ≤ i.val → y i ∈ S) → Generated f S (g.2 y) := by
    intro m
    induction m with
    | zero =>
      intro y _ hS
      exact Generated.base (hg y (fun i => hS i (Nat.zero_le _)))
    | succ m ih =>
      intro y hy hS
      by_cases hm : m < g.1
      · let i0 : Fin g.1 := ⟨m, hm⟩
        have inner : ∀ z, Generated f S z → ∀ y : Fin g.1 → A, (∀ i, Generated f S (y i)) →
            (∀ i : Fin g.1, m + 1 ≤ i.val → y i ∈ S) →
            Generated f S (g.2 (Function.update y i0 z)) := by
          intro z hz
          induction hz with
          | base hz =>
            intro y hy hS
            apply ih
            · intro i
              by_cases h : i = i0
              · subst h; simp only [Function.update_self]; exact Generated.base hz
              · rw [Function.update_of_ne h]; exact hy i
            · intro i hi
              by_cases h : i = i0
              · subst h; simp only [Function.update_self]; exact hz
              · rw [Function.update_of_ne h]
                apply hS i
                have : i.val ≠ m := fun h' => h (Fin.ext h')
                omega
          | step x hx ihx =>
            intro y hy hS
            rw [hd y i0 x]
            exact Generated.step _ (fun j => ihx j y hy hS)
        have := inner (y i0) (hy i0) y hy hS
        simpa using this
      · apply ih y hy
        intro i hi
        exact absurd (lt_of_le_of_lt hi i.isLt) hm
  intro y hy
  exact P g.1 y hy (fun i hi => absurd i.isLt (not_lt.mpr hi))

lemma selfClosed {A : Type*} (f : Operation A) (S : Set A) : ClosedUnder f (closure f S) :=
  fun x hx => Generated.step x hx

lemma foldClosed {A : Type*} (g : Operation A) (rest : List (Operation A))
    (hr : ∀ f ∈ rest, Distributes f g) : ∀ T : Set A, ClosedUnder g T →
    ClosedUnder g (rest.foldl (fun T f => closure f T) T) := by
  induction rest with
  | nil => intro T hT; simpa using hT
  | cons f rest ih =>
    intro T hT
    simp only [List.foldl_cons]
    apply ih (fun f' hf' => hr f' (List.mem_cons_of_mem _ hf'))
    exact part1 f g T (hr f List.mem_cons_self) hT

theorem X :
    (∀ {A : Type*} (f g : Operation A) (S : Set A),
      Distributes f g → ClosedUnder g S → ClosedUnder g (closure f S)) ∧
    (∀ {A : Type*} (fs : List (Operation A)) (S : Set A),
      fs.Pairwise (fun g f => Distributes f g) →
      ∀ g ∈ fs, ClosedUnder g (fs.foldl (fun T f => closure f T) S)) := by
  refine ⟨fun f g S hd hg => part1 f g S hd hg, ?_⟩
  intro A fs
  induction fs with
  | nil => intro S _ g hg; simp at hg
  | cons f0 rest ih =>
    intro S hp g hg
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact foldClosed g rest hp.1 _ (selfClosed g S)
    · exact ih _ hp.2 g hg'


end OMA.P298971

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := OMA.P298971.X
