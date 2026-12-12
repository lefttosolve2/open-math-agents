import OMAStatements.S_mo_286253

-- Reduction mo-286253.R1 of Disjoint covering number of an ideal
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_286253_R1

open Cardinal hiding univ
open Set OMA.S_mo_286253

private theorem singleton_partition {X : Type} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)) (hI : IsBorelSigmaIdeal I) :
    ∃ C : Set (Set X), #C = #X ∧ (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) ∧
      C.PairwiseDisjoint id ∧ ⋃₀ C = univ := by
  refine ⟨range singleton, mk_range_eq _ singleton_injective, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⋃₀ I := by rw [hI.2.2.2.2]; exact mem_univ x
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact ⟨measurableSet_singleton x, hI.2.1 _ A (singleton_subset_iff.mpr hxA) hA⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact disjoint_singleton.mpr (fun h => hxy (congrArg singleton h))
  · rw [sUnion_range]
    ext x
    simp

private theorem disjoint_bound {X : Type} [MeasurableSpace X] (I : Set (Set X))
    {ι : Type} (F : ι → Set X) (hF : ∀ i, MeasurableSet (F i) ∧ F i ∈ I)
    (hPair : Pairwise (fun i j => Disjoint (F i) (F j))) (hCover : (⋃ i, F i) = univ) :
    covDisjoint I ≤ #ι := by
  apply le_trans ?_ (mk_range_le (f := F))
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨range F, rfl, ?_, ?_, (sUnion_range F).trans hCover⟩
  · rintro _ ⟨i, rfl⟩
    exact hF i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hPair (fun h => hij (congrArg F h))

/-- In a well-order of cardinality at most ℵ₁, subtracting the preceding sets from each
set of a Borel cover still yields Borel sets. -/
private theorem disjoint_of_small_cover {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (I : Set (Set X)) (hDown : ∀ A B : Set X, A ⊆ B → B ∈ I → A ∈ I)
    (C : Set (Set X)) (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I)
    (hCover : ⋃₀ C = univ) (hSmall : #C ≤ ℵ_ 1) : covDisjoint I ≤ #C := by
  let J := (#C).ord.ToType
  let : IsWellOrder J (· < ·) := inferInstanceAs (IsWellOrder (#C).ord.ToType (· < ·))
  have hJ : #J = #C := (mk_toType _).trans (card_ord _)
  obtain ⟨e⟩ := Cardinal.eq.mp hJ
  let F : J → Set X := fun i => (e i).val
  let D : J → Set X := fun i => F i \ ⋃ j : Iio i, F j
  have hF (i : J) : MeasurableSet (F i) ∧ F i ∈ I := hC _ (e i).property
  have hD (i : J) : MeasurableSet (D i) ∧ D i ∈ I := by
    have hPred : #(Iio i) < ℵ_ 1 := by
      have hi : (Ordinal.typein (· < ·)).toRelEmbedding i < (#C).ord := by
        simpa only [Ordinal.type_toType] using
          (Ordinal.typein_lt_type (· < ·) (α := (#C).ord.ToType) i)
      have hCard := Cardinal.lt_ord.mp hi
      rw [Ordinal.card_typein (r := (· < ·))] at hCard
      exact hCard.trans_le hSmall
    let : Countable (Iio i) := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hPred)
    exact ⟨(hF i).1.diff (MeasurableSet.iUnion fun j : Iio i => (hF j).1),
      hDown _ (F i) sdiff_subset (hF i).2⟩
  have hPair : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact disjoint_left.mpr (fun x hx hy => hy.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hx.1⟩))
    · exact (disjoint_left.mpr
        (fun x (hy : x ∈ D j) (hx : x ∈ D i) => hx.2 (mem_iUnion.mpr ⟨⟨j, hlt⟩, hy.1⟩))).symm
  have hAll : (⋃ i, D i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ C := by rw [hCover]; exact mem_univ x
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    have hHit : {i : J | x ∈ F i}.Nonempty :=
      ⟨e.symm ⟨A, hA⟩, by change x ∈ (e (e.symm ⟨A, hA⟩)).val; simpa only [e.apply_symm_apply]⟩
    obtain ⟨i, hxi, hmin⟩ := (wellFounded_lt (α := J)).has_min _ hHit
    refine mem_iUnion.mpr ⟨i, hxi, ?_⟩
    rintro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact hmin j hj j.property
  rw [← hJ]
  exact disjoint_bound I D hD hPair hAll

/-- The remaining regular covering cardinals are strictly between ℵ₁ and the size of the space. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    Uncountable X → ∀ I : Set (Set X), IsBorelSigmaIdeal I →
    ℵ_ 1 < cov I → cov I < #X → (cov I).IsRegular → covDisjoint I ≤ cov I

/-- The remaining singular covering cardinals are strictly between ℵ₁ and the size of the space. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    Uncountable X → ∀ I : Set (Set X), IsBorelSigmaIdeal I →
    ℵ_ 1 < cov I → cov I < #X → (cov I).IsSingular → covDisjoint I ≤ cov I

theorem main : H1 → H2 → type_of% @OMA.S_mo_286253.main := by
  intro hRegular hSingular X _ _ _ _ hX I hI
  obtain ⟨S, hSize, hS, hPair, hUnion⟩ := singleton_partition I hI
  have hDisjointSize : covDisjoint I ≤ #X :=
    csInf_le (OrderBot.bddBelow _) ⟨S, hSize, hS, hPair, hUnion⟩
  have hLe : cov I ≤ covDisjoint I := by
    unfold covDisjoint
    refine le_csInf ?_ ?_
    · exact ⟨#X, S, hSize, hS, hPair, hUnion⟩
    · rintro κ ⟨C, hC, hB, _, hCover⟩
      exact csInf_le (OrderBot.bddBelow _) ⟨C, hC, hB, hCover⟩
  apply le_antisymm hLe
  rcases le_or_gt (cov I) (ℵ_ 1) with hSmall | hLarge
  · have hMem : cov I ∈ {κ : Cardinal | ∃ C : Set (Set X),
        #C = κ ∧ (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) ∧ ⋃₀ C = univ} :=
      csInf_mem ⟨#X, S, hSize, hS, hUnion⟩
    obtain ⟨C, hCard, hC, hCover⟩ := hMem
    exact (disjoint_of_small_cover I hI.2.1 C hC hCover (hCard.trans_le hSmall)).trans_eq hCard
  rcases lt_or_ge (cov I) #X with hBelow | hAtSize
  · have hInf : ℵ₀ ≤ cov I := (aleph0_le_aleph 1).trans hLarge.le
    rcases isRegular_or_isSingular hInf with hr | hs
    · exact hRegular X hX I hI hLarge hBelow hr
    · exact hSingular X hX I hI hLarge hBelow hs
  · exact hDisjointSize.trans hAtSize

end OMA.R_mo_286253_R1
