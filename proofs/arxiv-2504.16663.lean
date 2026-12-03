import OMAStatements.S_arxiv_2504_16663

namespace OMA.S_arxiv_2504_16663

private lemma inf_finset_sup {B : Type} [BooleanAlgebra B] {ι : Type*}
    (x : B) (s : Finset ι) (f : ι → B) :
    x ⊓ s.sup f = s.sup fun i => x ⊓ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

private lemma cell_disjoint {B : Type} [BooleanAlgebra B] {n : ℕ}
    (a : Fin (n + 1) → B) {ε₁ ε₂ : Fin (n + 1) → Bool} (hne : ε₁ ≠ ε₂) :
    cell a ε₁ ⊓ cell a ε₂ = ⊥ := by
  have hex : ∃ i, ε₁ i ≠ ε₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  apply le_bot_iff.mp
  have h1 : cell a ε₁ ≤ if ε₁ i then a i else (a i)ᶜ :=
    Finset.inf_le (Finset.mem_univ i)
  have h2 : cell a ε₂ ≤ if ε₂ i then a i else (a i)ᶜ :=
    Finset.inf_le (Finset.mem_univ i)
  cases hε1 : ε₁ i <;> cases hε2 : ε₂ i
  · exact absurd (hε1.trans hε2.symm) hi
  · rw [hε1] at h1; rw [hε2] at h2
    calc cell a ε₁ ⊓ cell a ε₂ ≤ (a i)ᶜ ⊓ a i := inf_le_inf h1 h2
      _ = ⊥ := compl_inf_eq_bot
  · rw [hε1] at h1; rw [hε2] at h2
    calc cell a ε₁ ⊓ cell a ε₂ ≤ a i ⊓ (a i)ᶜ := inf_le_inf h1 h2
      _ = ⊥ := inf_compl_eq_bot
  · exact absurd (hε1.trans hε2.symm) hi

private lemma sup_inf_top {B : Type} [BooleanAlgebra B] :
    ∀ (m : ℕ) (f : Fin m → B),
      (Finset.univ : Finset (Fin m → Bool)).sup
        (fun ε => Finset.univ.inf fun i => if ε i then f i else (f i)ᶜ) = ⊤ := by
  intro m
  induction m with
  | zero =>
    intro f
    apply top_le_iff.mp
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (fun i : Fin 0 => Fin.elim0 i)))
    simp
  | succ m ih =>
    intro f
    let f' : Fin m → B := fun i => f i.succ
    have hih := ih f'
    apply top_le_iff.mp
    rw [show (⊤ : B) = (f 0 ⊔ (f 0)ᶜ) ⊓ ⊤ by simp]
    rw [← hih, inf_sup_right]
    refine sup_le ?_ ?_
    · rw [inf_finset_sup]
      refine Finset.sup_le fun ε' _ => ?_
      let ε : Fin (m + 1) → Bool := Fin.cons true ε'
      refine le_trans ?_ (Finset.le_sup (f := fun ε => Finset.univ.inf fun i =>
          if ε i then f i else (f i)ᶜ) (Finset.mem_univ ε))
      refine Finset.le_inf fun i _ => ?_
      refine Fin.cases ?_ ?_ i
      · simp [ε]
      · intro j
        simp only [ε, Fin.cons_succ]
        exact inf_le_of_right_le (Finset.inf_le (f := fun j => if ε' j then f' j else (f' j)ᶜ)
          (Finset.mem_univ j))
    · rw [inf_finset_sup]
      refine Finset.sup_le fun ε' _ => ?_
      let ε : Fin (m + 1) → Bool := Fin.cons false ε'
      refine le_trans ?_ (Finset.le_sup (f := fun ε => Finset.univ.inf fun i =>
          if ε i then f i else (f i)ᶜ) (Finset.mem_univ ε))
      refine Finset.le_inf fun i _ => ?_
      refine Fin.cases ?_ ?_ i
      · simp [ε]
      · intro j
        simp only [ε, Fin.cons_succ]
        exact inf_le_of_right_le (Finset.inf_le (f := fun j => if ε' j then f' j else (f' j)ᶜ)
          (Finset.mem_univ j))

private lemma cell_inf_sup {B : Type} [BooleanAlgebra B] {n : ℕ}
    (a : Fin (n + 1) → B) (ε : Fin (n + 1) → Bool) (t : Finset (Fin (n + 1) → Bool)) :
    cell a ε ⊓ t.sup (cell a) = if ε ∈ t then cell a ε else ⊥ := by
  classical
  rw [inf_finset_sup]
  split_ifs with hmem
  · apply le_antisymm
    · refine Finset.sup_le fun δ _ => ?_
      by_cases h : ε = δ
      · subst h; simp
      · rw [cell_disjoint a h]; exact bot_le
    · refine le_trans ?_ (Finset.le_sup hmem)
      simp
  · apply le_bot_iff.mp
    refine Finset.sup_le fun δ hδ => ?_
    have hne : ε ≠ δ := fun h => hmem (h ▸ hδ)
    rw [cell_disjoint a hne]

private lemma sup_inf_sup {B : Type} [BooleanAlgebra B] {n : ℕ}
    (a : Fin (n + 1) → B) (s t : Finset (Fin (n + 1) → Bool)) :
    s.sup (cell a) ⊓ t.sup (cell a) = (s ∩ t).sup (cell a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ε s hε ih =>
    rw [Finset.sup_insert, inf_sup_right, ih, cell_inf_sup]
    by_cases ht : ε ∈ t
    · rw [if_pos ht, Finset.insert_inter_of_mem ht, Finset.sup_insert]
    · rw [if_neg ht, bot_sup_eq, Finset.insert_inter_of_notMem ht]

private lemma compl_sup_cell {B : Type} [BooleanAlgebra B] {n : ℕ}
    (a : Fin (n + 1) → B) (s : Finset (Fin (n + 1) → Bool)) :
    (s.sup (cell a))ᶜ = sᶜ.sup (cell a) := by
  refine compl_unique (a := s.sup (cell a)) ?_ ?_
  · rw [sup_inf_sup, show s ∩ sᶜ = ∅ by ext x; simp, Finset.sup_empty]
  · rw [← Finset.sup_union, show s ∪ sᶜ = Finset.univ by ext x; simp]
    exact sup_inf_top (n + 1) a

private lemma w_main : ∀ (B : Type) [BooleanAlgebra B] (n : ℕ)
    (a : Fin (n + 1) → B) (x : B),
    x ∈ BooleanSubalgebra.closure (Set.range a) ↔
      ∃ s : Finset (Fin (n + 1) → Bool), x = s.sup (cell a) := by
  intro B _ n a x
  constructor
  · intro hx
    let T : BooleanSubalgebra B :=
      { carrier := {y | ∃ s : Finset (Fin (n + 1) → Bool), y = s.sup (cell a)}
        supClosed' := by
          rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
          exact ⟨s ∪ t, (Finset.sup_union).symm⟩
        infClosed' := by
          rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
          exact ⟨s ∩ t, (sup_inf_sup a s t)⟩
        compl_mem' := by
          rintro _ ⟨s, rfl⟩
          exact ⟨sᶜ, compl_sup_cell a s⟩
        bot_mem' := ⟨∅, by simp⟩ }
    have hrange : Set.range a ⊆ (T : Set B) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨Finset.univ.filter fun ε : Fin (n + 1) → Bool => ε i = true, ?_⟩
      have huniv : (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) = ⊤ :=
        sup_inf_top (n + 1) a
      have htop : a i = a i ⊓ (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) := by
        rw [huniv, inf_top_eq]
      rw [htop, inf_finset_sup]
      apply le_antisymm
      · refine Finset.sup_le fun ε _ => ?_
        cases hε : ε i
        · have hle : cell a ε ≤ (a i)ᶜ := by
            unfold cell
            have h := Finset.inf_le (f := fun j => if ε j then a j else (a j)ᶜ) (Finset.mem_univ i)
            simpa [hε] using h
          have hbot : a i ⊓ cell a ε ≤ ⊥ := calc
            a i ⊓ cell a ε ≤ a i ⊓ (a i)ᶜ := inf_le_inf_left _ hle
            _ = ⊥ := inf_compl_eq_bot
          exact le_trans hbot bot_le
        · have hmem : ε ∈ Finset.univ.filter fun ε : Fin (n + 1) → Bool => ε i = true := by
            simp [hε]
          exact le_trans inf_le_right (Finset.le_sup hmem)
      · refine Finset.sup_le fun ε hε => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
        have hle : cell a ε ≤ a i := by
          unfold cell
          have h := Finset.inf_le (f := fun j => if ε j then a j else (a j)ᶜ) (Finset.mem_univ i)
          simpa [hε] using h
        have heq : cell a ε = a i ⊓ cell a ε := (inf_eq_right.mpr hle).symm
        rw [heq]
        exact Finset.le_sup (f := fun δ => a i ⊓ cell a δ) (Finset.mem_univ ε)
    have hle : BooleanSubalgebra.closure (Set.range a) ≤ T :=
      BooleanSubalgebra.closure_le.mpr hrange
    exact hle hx
  · rintro ⟨s, rfl⟩
    let S := BooleanSubalgebra.closure (Set.range a)
    have hcell : ∀ ε : Fin (n + 1) → Bool, cell a ε ∈ S := fun ε => by
      unfold cell
      refine Finset.inf_induction (p := fun y => y ∈ S) S.top_mem
        (fun _ hx _ hy => S.inf_mem hx hy) (fun i _ => ?_)
      have hai : a i ∈ S := BooleanSubalgebra.subset_closure ⟨i, rfl⟩
      cases ε i
      · simpa using S.compl_mem hai
      · simpa using hai
    exact Finset.sup_induction (p := fun y => y ∈ S) S.bot_mem
      (fun _ hx _ hy => S.sup_mem hx hy) (fun ε _ => hcell ε)

end OMA.S_arxiv_2504_16663

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := OMA.S_arxiv_2504_16663.w_main
