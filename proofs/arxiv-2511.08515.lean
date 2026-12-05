import OMAStatements.S_arxiv_2511_08515
import Mathlib

open OMA.S_arxiv_2511_08515 FirstOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L _ A B _ _
  constructor
  · rintro ⟨f, hsurj, hfull⟩
    obtain ⟨g, hg⟩ := hsurj.hasRightInverse
    have hginj : Function.Injective g := hg.injective
    refine ⟨⟨⟨g, hginj⟩, fun {n} F x => isEmptyElim F, fun {n} r x => ?_⟩, ?_⟩
    · show Language.Structure.RelMap r (g ∘ x) ↔ Language.Structure.RelMap r x
      rw [← hfull r (g ∘ x)]
      have h : f ∘ g ∘ x = x := by funext i; exact hg (x i)
      rw [h]
    · intro a _
      refine ⟨f a, ?_⟩
      intro n r x i
      show Language.Structure.RelMap r (Function.update x i a)
        ↔ Language.Structure.RelMap r (Function.update x i (g (f a)))
      rw [← hfull r (Function.update x i a), ← hfull r (Function.update x i (g (f a)))]
      have h : f ∘ Function.update x i a = f ∘ Function.update x i (g (f a)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hg (f a)]
        · simp [Function.update_of_ne hj]
      rw [h]
  · rintro ⟨e, he⟩
    classical
    have hex : ∀ a : A, ∃ b : B, (a ∈ Set.range e → e b = a) ∧
        (a ∉ Set.range e → Indistinguishable (L := L) a (e b)) := by
      intro a
      by_cases ha : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := ha
        exact ⟨b, fun _ => rfl, fun h => absurd ⟨b, rfl⟩ h⟩
      · obtain ⟨b, hb⟩ := he a ha
        exact ⟨b, fun h => absurd h ha, fun _ => hb⟩
    choose f hf1 hf2 using hex
    have hfe : ∀ b, f (e b) = b := fun b => e.injective (hf1 (e b) ⟨b, rfl⟩)
    have hrep : ∀ (a : A) {n : ℕ} (r : L.Relations n) (x : Fin n → A) (i : Fin n),
        Language.Structure.RelMap r (Function.update x i a)
          ↔ Language.Structure.RelMap r (Function.update x i (e (f a))) := by
      intro a n r x i
      by_cases ha : a ∈ Set.range e
      · rw [hf1 a ha]
      · exact hf2 a ha r x i
    refine ⟨f, fun b => ⟨e b, hfe b⟩, ?_⟩
    intro n r x
    rw [← e.map_rel r (f ∘ x)]
    have hind : ∀ s : Finset (Fin n),
        Language.Structure.RelMap r (fun i => if i ∈ s then e (f (x i)) else x i)
          ↔ Language.Structure.RelMap r x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [← ih]
        have h1 : (fun j => if j ∈ insert i s then e (f (x j)) else x j)
            = Function.update (fun j => if j ∈ s then e (f (x j)) else x j) i (e (f (x i))) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hj]
        have h2 : (fun j => if j ∈ s then e (f (x j)) else x j)
            = Function.update (fun j => if j ∈ s then e (f (x j)) else x j) i (x i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [Function.update_of_ne hj]
        rw [h1]
        conv_rhs => rw [h2]
        exact (hrep (x i) r _ i).symm
    have h := hind Finset.univ
    simpa [Function.comp_def] using h
