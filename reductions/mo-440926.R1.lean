import OMAStatements.S_mo_440926

-- Reduction mo-440926.R1 of Can every Borel set be partitioned into $\leq\!\aleph_1$ $F_{\sigma \delta}$ sets?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_440926_R1

open Cardinal Set OMA.S_mo_440926

/-- The covering step for Borel sets too large for the singleton partition. -/
def H1 : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → aleph 1 < #B →
    ∃ C : Set (Set ℝ), #C ≤ aleph 1 ∧ (∀ A ∈ C, IsFσδ A) ∧ ⋃₀ C = B

/-- The partition step only tests differences of one Π⁰₃ set and a countable union
of Π⁰₃ sets. Such differences lie in Π⁰₄. -/
def H2 : Prop :=
  ∀ (A : Set ℝ) (C : Set (Set ℝ)), IsFσδ A → C.Countable → (∀ S ∈ C, IsFσδ S) →
    aleph 1 < #↥(A \ ⋃₀ C) →
      ∃ P : Set (Set ℝ), #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
        P.PairwiseDisjoint id ∧ ⋃₀ P = A \ ⋃₀ C

private theorem singleton_partition (B : Set ℝ) (hB : #B ≤ aleph 1) :
    ∃ P : Set (Set ℝ), #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = B := by
  let F : B → Set ℝ := fun x => {x.val}
  refine ⟨range F, mk_range_le.trans hB, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨singleton_nonempty _, ⟨fun _ : ℕ => F x, ?_, (iInter_const (F x)).symm⟩⟩
    intro n
    exact ⟨fun _ : ℕ => F x, fun _ => isClosed_singleton, (iUnion_const (F x)).symm⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact disjoint_singleton.mpr (fun h => hxy (congrArg singleton h))
  · rw [sUnion_range]
    ext x
    simp [F]

theorem main : H1 → H2 → type_of% @OMA.S_mo_440926.main := by
  intro hCover hRefine B hB
  by_cases hSmall : #B ≤ aleph 1
  · exact singleton_partition B hSmall
  obtain ⟨C, hCard, hC, hUnion⟩ := hCover B hB (lt_of_not_ge hSmall)
  let J := (#C).ord.ToType
  let : IsWellOrder J (· < ·) := inferInstanceAs (IsWellOrder (#C).ord.ToType (· < ·))
  have hJ : #J = #C := (mk_toType _).trans (card_ord _)
  obtain ⟨e⟩ := Cardinal.eq.mp hJ
  let F : J → Set ℝ := fun i => (e i).val
  let E : J → Set (Set ℝ) := fun i => range (fun j : Iio i => F j.val)
  let D : J → Set ℝ := fun i => F i \ ⋃₀ E i
  have hF (i : J) : IsFσδ (F i) := hC _ (e i).property
  have hPast (i : J) : (E i).Countable := by
    have hRank : (Ordinal.typein (· < ·)).toRelEmbedding i < (#C).ord := by
      simpa only [Ordinal.type_toType] using
        (Ordinal.typein_lt_type (· < ·) (α := (#C).ord.ToType) i)
    have hPred := Cardinal.lt_ord.mp hRank
    rw [Ordinal.card_typein (r := (· < ·))] at hPred
    let : Countable (Iio i) := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (hPred.trans_le hCard))
    exact Set.countable_range _
  have hDPair : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    have orderedDisjoint : ∀ ⦃i j : J⦄, i < j → Disjoint (D i) (D j) := by
      intro i j hij
      exact disjoint_left.mpr (fun x hx hy =>
        hy.2 (mem_sUnion.mpr ⟨F i, ⟨⟨i, hij⟩, rfl⟩, hx.1⟩))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact orderedDisjoint h
    · exact (orderedDisjoint h).symm
  have hDB : (⋃ i, D i) = B := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [← hUnion]
      exact mem_sUnion.mpr ⟨F i, (e i).property, hi.1⟩
    · intro x hx
      rw [← hUnion] at hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      have hHit : {i : J | x ∈ F i}.Nonempty := by
        refine ⟨e.symm ⟨A, hA⟩, ?_⟩
        change x ∈ (e (e.symm ⟨A, hA⟩)).val
        simpa only [e.apply_symm_apply] using hxA
      obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := J)).has_min _ hHit
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      rintro hxE
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_sUnion.mp hxE
      exact hmin j.val hj j.property
  have hPart (i : J) :
      ∃ P : Set (Set ℝ), #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
        P.PairwiseDisjoint id ∧ ⋃₀ P = D i := by
    by_cases hi : #(D i) ≤ aleph 1
    · exact singleton_partition _ hi
    · exact hRefine (F i) (E i) (hF i) (hPast i)
        (by rintro _ ⟨j, rfl⟩; exact hF j.val) (lt_of_not_ge hi)
  choose P hP hPiece hPair hCell using hPart
  refine ⟨⋃ i, P i, ?_, ?_, ?_, ?_⟩
  · calc
      #↥(⋃ i, P i) ≤ #J * ⨆ i, #(P i) := mk_iUnion_le P
      _ ≤ aleph 1 * aleph 1 := mul_le_mul' (hJ.le.trans hCard) (ciSup_le' hP)
      _ = aleph 1 := mul_eq_self (aleph0_le_aleph 1)
  · intro S hS
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    exact hPiece i S hi
  · intro S hS T hT hST
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    obtain ⟨j, hj⟩ := mem_iUnion.mp hT
    by_cases hij : i = j
    · subst j
      exact hPair i hi hj hST
    · have hSubS : S ⊆ D i := hCell i ▸ subset_sUnion_of_mem hi
      have hSubT : T ⊆ D j := hCell j ▸ subset_sUnion_of_mem hj
      exact (hDPair hij).mono hSubS hSubT
  · rw [sUnion_iUnion, ← hDB]
    exact iUnion_congr hCell

end OMA.R_mo_440926_R1
