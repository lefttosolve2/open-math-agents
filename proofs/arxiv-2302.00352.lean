import OMAStatements.S_arxiv_2302_00352
import Mathlib

open OMA.S_arxiv_2302_00352 in
lemma OMA.flip_of_compl {V : Type} (G H : SimpleGraph V) (k : ℕ) (h : IsFlip Gᶜ H k) :
    IsFlip G H k := by
  obtain ⟨part, toggle, hs, hH⟩ := h
  refine ⟨part, fun a b => ¬ toggle a b, ⟨fun a b hab hba => hab (hs.symm b a hba)⟩, ?_⟩
  intro v w hvw
  rw [hH v w hvw, SimpleGraph.compl_adj]
  by_cases h1 : G.Adj v w <;> by_cases h2 : toggle (part v) (part w) <;> simp [h1, h2, hvw]

open OMA.S_arxiv_2302_00352 in
lemma OMA.flip_compl_iff {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip Gᶜ H k ↔ IsFlip G H k := by
  constructor
  · exact OMA.flip_of_compl G H k
  · intro h
    apply OMA.flip_of_compl Gᶜ H k
    rwa [compl_compl]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold OMA.S_arxiv_2302_00352.flipWidth
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  have hl : (fun H => OMA.S_arxiv_2302_00352.IsFlip Gᶜ H k) =
      (fun H => OMA.S_arxiv_2302_00352.IsFlip G H k) :=
    funext fun H => propext (OMA.flip_compl_iff G H k)
  rw [hl]
  constructor
  · intro h v
    cases h v with
    | move G' v' H hH next =>
      obtain ⟨part, _, _, _⟩ := hH
      exact OMA.S_arxiv_2302_00352.Wins.move G v Gᶜ
        ⟨part, fun _ _ => True, ⟨fun _ _ _ => trivial⟩,
          fun a b hab => by simp [SimpleGraph.compl_adj, hab]⟩
        (fun w _ _ => h w)
  · intro h v
    cases h v with
    | move G' v' H hH next =>
      obtain ⟨part, _, _, _⟩ := hH
      exact OMA.S_arxiv_2302_00352.Wins.move Gᶜ v G
        ⟨part, fun _ _ => False, ⟨fun _ _ hf => hf⟩,
          fun a b hab => by simp⟩
        (fun w _ _ => h w)
