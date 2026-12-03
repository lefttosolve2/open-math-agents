import OMAStatements.S_arxiv_2504_16663
import Mathlib

/-!
Each cell is a meet of generators and complements, so finite joins of cells lie in the closure.
Conversely the cells cover the top element, and every element of the closure lies, for each cell,
either above the cell or above its complement (this set contains the generators and is stable
under bottom, join and complement). Such an element is the join of the cells below it.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  classical
  have hcell_mem : ∀ ε, OMA.S_arxiv_2504_16663.cell a ε ∈
      BooleanSubalgebra.closure (Set.range a) := by
    intro ε
    refine Finset.inf_induction (p := (· ∈ BooleanSubalgebra.closure (Set.range a)))
      BooleanSubalgebra.top_mem (fun _ h1 _ h2 => BooleanSubalgebra.inf_mem h1 h2)
      fun i _ => ?_
    split
    · exact BooleanSubalgebra.subset_closure ⟨i, rfl⟩
    · exact BooleanSubalgebra.compl_mem (BooleanSubalgebra.subset_closure ⟨i, rfl⟩)
  have cover : ∀ T : Finset (Fin (n + 1)), Finset.univ.sup
      (fun ε : Fin (n + 1) → Bool => T.inf fun i => if ε i then a i else (a i)ᶜ) = ⊤ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.inf_empty]
      exact Finset.sup_const Finset.univ_nonempty ⊤
    | insert j T hj ih =>
      refine top_le_iff.mp ?_
      rw [← ih]
      refine Finset.sup_le fun ε _ => ?_
      have hsplit : T.inf (fun i => if ε i then a i else (a i)ᶜ) =
          (a j ⊓ T.inf fun i => if ε i then a i else (a i)ᶜ) ⊔
            ((a j)ᶜ ⊓ T.inf fun i => if ε i then a i else (a i)ᶜ) := by
        rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
      have hT : ∀ v : Bool, (T.inf fun i => if Function.update ε j v i then a i else (a i)ᶜ) =
          T.inf fun i => if ε i then a i else (a i)ᶜ := by
        intro v
        refine Finset.inf_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      rw [hsplit]
      refine sup_le ?_ ?_
      · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun ε : Fin (n + 1) → Bool =>
          (insert j T).inf fun i => if ε i then a i else (a i)ᶜ)
          (Finset.mem_univ (Function.update ε j true)))
        rw [Finset.inf_insert, hT, Function.update_self]
        rfl
      · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun ε : Fin (n + 1) → Bool =>
          (insert j T).inf fun i => if ε i then a i else (a i)ᶜ)
          (Finset.mem_univ (Function.update ε j false)))
        rw [Finset.inf_insert, hT, Function.update_self]
        rfl
  have hcov : Finset.univ.sup (OMA.S_arxiv_2504_16663.cell a) = ⊤ := cover Finset.univ
  have hlit : ∀ ε i, OMA.S_arxiv_2504_16663.cell a ε ≤ if ε i then a i else (a i)ᶜ :=
    fun ε i => Finset.inf_le (Finset.mem_univ i)
  have hrep : ∀ y : B, (∀ ε, OMA.S_arxiv_2504_16663.cell a ε ≤ y ∨
      OMA.S_arxiv_2504_16663.cell a ε ≤ yᶜ) →
      y = (Finset.univ.filter fun ε => OMA.S_arxiv_2504_16663.cell a ε ≤ y).sup
        (OMA.S_arxiv_2504_16663.cell a) := by
    intro y hy
    apply le_antisymm
    · have h1 : y = Finset.univ.sup (fun ε => y ⊓ OMA.S_arxiv_2504_16663.cell a ε) := by
        rw [← Finset.sup_inf_distrib_left, hcov, inf_top_eq]
      refine h1.le.trans (Finset.sup_le fun ε _ => ?_)
      rcases hy ε with h | h
      · exact inf_le_right.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · calc y ⊓ OMA.S_arxiv_2504_16663.cell a ε ≤ y ⊓ yᶜ := inf_le_inf_left _ h
          _ = ⊥ := inf_compl_eq_bot
          _ ≤ _ := bot_le
    · exact Finset.sup_le fun ε hε => (Finset.mem_filter.mp hε).2
  constructor
  · intro hx
    have hD : ∀ ε, OMA.S_arxiv_2504_16663.cell a ε ≤ x ∨
        OMA.S_arxiv_2504_16663.cell a ε ≤ xᶜ := by
      refine BooleanSubalgebra.closure_bot_sup_induction
        (p := fun y _ => ∀ ε, OMA.S_arxiv_2504_16663.cell a ε ≤ y ∨
          OMA.S_arxiv_2504_16663.cell a ε ≤ yᶜ) ?_ ?_ ?_ ?_ hx
      · rintro y ⟨i, rfl⟩ ε
        have h := hlit ε i
        cases hε : ε i
        · rw [hε] at h
          exact Or.inr h
        · rw [hε] at h
          exact Or.inl h
      · intro ε
        right
        rw [compl_bot]
        exact le_top
      · intro y _ z _ hy hz ε
        rcases hy ε with h | h
        · exact Or.inl (le_sup_of_le_left h)
        rcases hz ε with h' | h'
        · exact Or.inl (le_sup_of_le_right h')
        right
        rw [compl_sup]
        exact le_inf h h'
      · intro y _ hy ε
        rcases hy ε with h | h
        · right
          rwa [compl_compl]
        · exact Or.inl h
    exact ⟨_, hrep x hD⟩
  · rintro ⟨s, rfl⟩
    exact Finset.sup_induction (p := (· ∈ BooleanSubalgebra.closure (Set.range a)))
      BooleanSubalgebra.bot_mem (fun _ h1 _ h2 => BooleanSubalgebra.sup_mem h1 h2)
      fun ε _ => hcell_mem ε
