import OMAStatements.S_arxiv_2504_16663
import Mathlib

open OMA.S_arxiv_2504_16663

namespace OMA.Aux250416663

variable {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B)

lemma cell_le (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    cell a ε ≤ if ε i then a i else (a i)ᶜ :=
  Finset.inf_le (Finset.mem_univ i)

lemma cell_le_of_true {ε : Fin (n + 1) → Bool} {i : Fin (n + 1)} (h : ε i = true) :
    cell a ε ≤ a i := by
  have h1 := cell_le a ε i
  rwa [if_pos h] at h1

lemma cell_le_of_false {ε : Fin (n + 1) → Bool} {i : Fin (n + 1)} (h : ε i = false) :
    cell a ε ≤ (a i)ᶜ := by
  have h1 := cell_le a ε i
  rwa [if_neg (by simp [h])] at h1

-- distinct cells are disjoint
lemma cell_disjoint {ε δ : Fin (n + 1) → Bool} (h : ε ≠ δ) :
    Disjoint (cell a ε) (cell a δ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  cases hε : ε i <;> cases hδ : δ i
  · exact absurd (hε.trans hδ.symm) hi
  · exact disjoint_compl_left.mono (cell_le_of_false a hε) (cell_le_of_true a hδ)
  · exact disjoint_compl_right.mono (cell_le_of_true a hε) (cell_le_of_false a hδ)
  · exact absurd (hε.trans hδ.symm) hi

-- the cells cover the top element
lemma sup_cell_top : (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) = ⊤ := by
  have key := Finset.inf_sup (Finset.univ : Finset (Fin (n + 1)))
    (fun _ => (Finset.univ : Finset Bool)) (fun i b => if b then a i else (a i)ᶜ)
  have hl : (Finset.univ.inf fun i : Fin (n + 1) =>
      (Finset.univ : Finset Bool).sup (fun b => if b then a i else (a i)ᶜ)) = ⊤ := by
    simp
  rw [eq_top_iff]
  refine le_trans (le_of_eq (hl.symm.trans key)) ?_
  apply Finset.sup_le
  intro g _
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (fun i => g i (Finset.mem_univ i))))
  unfold cell
  apply Finset.le_inf
  intro i _
  exact Finset.inf_le (Finset.mem_attach _ ⟨i, Finset.mem_univ i⟩)

-- complement of a join of cells is the join of the remaining cells
lemma compl_sup_cell (s : Finset (Fin (n + 1) → Bool)) :
    (s.sup (cell a))ᶜ = sᶜ.sup (cell a) := by
  apply IsCompl.compl_eq
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_sup_left]
    intro ε hε
    rw [Finset.disjoint_sup_right]
    intro δ hδ
    apply cell_disjoint
    rintro rfl
    exact (Finset.mem_compl.mp hδ) hε
  · rw [codisjoint_iff, ← Finset.sup_union, Finset.union_compl, sup_cell_top]

-- each generator is the join of the cells having a positive sign at its coordinate
lemma gen_eq (i : Fin (n + 1)) :
    a i = (Finset.univ.filter (fun ε : Fin (n + 1) → Bool => ε i = true)).sup (cell a) := by
  apply le_antisymm
  · rw [← compl_le_compl_iff_le, compl_sup_cell]
    apply Finset.sup_le
    intro ε hε
    apply cell_le_of_false
    simpa using hε
  · apply Finset.sup_le
    intro ε hε
    apply cell_le_of_true
    simpa using hε

lemma cell_mem (ε : Fin (n + 1) → Bool) :
    cell a ε ∈ BooleanSubalgebra.closure (Set.range a) := by
  unfold cell
  refine Finset.inf_induction (p := fun x => x ∈ BooleanSubalgebra.closure (Set.range a))
    BooleanSubalgebra.top_mem (fun x hx y hy => BooleanSubalgebra.inf_mem hx hy) ?_
  intro i _
  have hi : a i ∈ BooleanSubalgebra.closure (Set.range a) :=
    BooleanSubalgebra.subset_closure (Set.mem_range_self i)
  by_cases h : ε i = true
  · simpa [h] using hi
  · simpa [h] using hi

end OMA.Aux250416663

open OMA.Aux250416663 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  constructor
  · intro hx
    induction hx using BooleanSubalgebra.closure_bot_sup_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨Finset.univ.filter (fun ε : Fin (n + 1) → Bool => ε i = true), gen_eq a i⟩
    | bot => exact ⟨∅, by simp⟩
    | sup y hy z hz ihy ihz =>
      obtain ⟨s, rfl⟩ := ihy
      obtain ⟨t, rfl⟩ := ihz
      exact ⟨s ∪ t, Finset.sup_union.symm⟩
    | compl y hy ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨sᶜ, compl_sup_cell a s⟩
  · rintro ⟨s, rfl⟩
    refine Finset.sup_induction (p := fun x => x ∈ BooleanSubalgebra.closure (Set.range a))
      BooleanSubalgebra.bot_mem (fun x hx y hy => BooleanSubalgebra.sup_mem hx hy) ?_
    intro ε _
    exact cell_mem a ε
