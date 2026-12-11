import OMAStatements.S_mo_336740

-- Reduction mo-336740.R1 of Almost disjoint families on $\omega_1$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_336740_R1

open Cardinal Set

/-- When the continuum is ℵ₂, find a family of uncountable subsets with
countable pairwise intersections from an obstruction to countable covering modulo countable sets. -/
def H1 : Prop :=
  ∀ (X : Type) (family : Set (Set X)), #X = ℵ₁ → #family = aleph 3 →
    continuum.{0} = aleph 2 →
    (∀ A ∈ family, ∀ cover : Set (Set X),
      cover ⊆ family \ {A} → cover.Countable → ¬ (A \ ⋃₀ cover).Countable) →
    ∃ almostDisjoint : Set (Set X),
      #almostDisjoint = aleph 3 ∧ (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      ∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable

/-- The remaining cardinal regime is continuum at least ℵ₃. -/
def H2 : Prop :=
  ∀ (X : Type) (family : Set (Set X)), #X = ℵ₁ → #family = aleph 3 →
    aleph 3 ≤ continuum.{0} →
    (∀ A ∈ family, ∀ cover : Set (Set X),
      cover ⊆ family \ {A} → cover.Countable → ¬ (A \ ⋃₀ cover).Countable) →
    ∃ almostDisjoint : Set (Set X),
      #almostDisjoint = aleph 3 ∧ (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      ∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable

section

/-- Distinct branches in the tree of countable initial segments share only countably many nodes. -/
private theorem almostDisjoint_of_ch (X : Type) (family : Set (Set X))
    (hX : #X = ℵ₁) (hFamily : #family = aleph 3) (hCH : continuum.{0} = ℵ₁) :
    ∃ almostDisjoint : Set (Set X),
      #almostDisjoint = aleph 3 ∧ (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      ∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable := by
  classical
  let O := (aleph 1 : Cardinal.{0}).ord.ToType
  have hO : #O = ℵ₁ := mk_ord_toType _
  have : NoMaxOrder O := Cardinal.noMaxOrder (aleph0_le_aleph 1)
  have hType : (#O).ord = Ordinal.type ((· < ·) : O → O → Prop) :=
    (congrArg Cardinal.ord hO).trans (Ordinal.type_toType _).symm
  have hIio (i : O) : #(Iio i) ≤ ℵ₀ := by
    exact lt_aleph_one_iff.mp ((mk_Iio_lt i hType).trans_le hO.le)
  let Node := Σ i : O, Set (Iio i)
  have hNodes : #Node ≤ #X := by
    change #(Σ i : O, Set (Iio i)) ≤ #X
    rw [mk_sigma, hX]
    calc
      Cardinal.sum (fun i : O => #(Set (Iio i))) ≤ Cardinal.sum (fun _ : O => ℵ₁) := by
        apply sum_le_sum
        intro i
        rw [mk_set]
        exact (power_le_power_left (by norm_num) (hIio i)).trans_eq hCH
      _ = ℵ₁ := by
        rw [sum_const', hO, mul_eq_max (aleph0_le_aleph 1) (aleph0_le_aleph 1), max_self]
  obtain ⟨embed⟩ := (Cardinal.le_def Node X).mp hNodes
  obtain ⟨index⟩ := Cardinal.eq.mp (hX.trans hO.symm)
  let node (A : Set X) (i : O) : Node := ⟨i, {j | index.symm j.val ∈ A}⟩
  let branch (A : Set X) : Set X := range (fun i => embed (node A i))
  have hUncountable (A : Set X) : ¬ (branch A).Countable := by
    intro hc
    have hInjective : Function.Injective (fun i => embed (node A i)) := by
      intro i j hij
      exact congrArg Sigma.fst (embed.injective hij)
    have hb := hc.le_aleph0
    change #(range (fun i => embed (node A i))) ≤ ℵ₀ at hb
    have hBranchCard : #(range (fun i => embed (node A i))) = #O := by
      simpa only [lift_id] using mk_range_eq_of_injective hInjective
    rw [hBranchCard, hO] at hb
    exact (aleph0_lt_aleph_one.not_ge hb)
  have hInter (A B : Set X) (hne : A ≠ B) : (branch A ∩ branch B).Countable := by
    have hDiff : ∃ x : X, ¬ (x ∈ A ↔ x ∈ B) := by
      by_contra! h
      exact hne (Set.ext h)
    obtain ⟨x, hx⟩ := hDiff
    obtain ⟨k, hk⟩ := exists_gt (index x)
    have : Countable (Iio k) := le_aleph0_iff_set_countable.mp (hIio k)
    refine (countable_range (fun i : Iio k => embed (node A i.val))).mono ?_
    rintro _ ⟨⟨i, rfl⟩, ⟨j, hji⟩⟩
    have hNode := embed.injective hji
    have hIndex : j = i := congrArg Sigma.fst hNode
    subst j
    refine ⟨⟨i, ?_⟩, rfl⟩
    by_contra! hi
    let t : Iio i := ⟨index x, hk.trans_le (le_of_not_gt hi)⟩
    have hPrefix : ({z : Iio i | index.symm z.val ∈ B} : Set (Iio i)) =
        {z : Iio i | index.symm z.val ∈ A} := by
      exact eq_of_heq (Sigma.mk.inj hNode).2
    apply hx
    have hp : t ∈ ({z : Iio i | index.symm z.val ∈ B} : Set (Iio i)) ↔
        t ∈ ({z : Iio i | index.symm z.val ∈ A} : Set (Iio i)) := by rw [hPrefix]
    simpa [t] using hp.symm
  let f (A : family) : Set X := branch A.val
  have hf : Function.Injective f := by
    intro A B heq
    by_contra hab
    have hc := hInter A.val B.val (fun h => hab (Subtype.ext h))
    change branch A.val = branch B.val at heq
    rw [← heq, inter_self] at hc
    exact hUncountable A.val hc
  have hRange : #(range f) = #family := by
    simpa only [lift_id] using mk_range_eq_of_injective hf
  refine ⟨range f, hRange.trans hFamily, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    exact hUncountable A.val
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    exact hInter A.val B.val (fun h => hne (congrArg branch h))

/-- A set without a private point can cover any countable remainder by countably many
other members of the original family. Only one set per private point can be discarded. -/
private theorem thin (X : Type) (family : Set (Set X)) (hX : #X = ℵ₁)
    (hFamily : #family = aleph 3)
    (hCover : ∀ A ∈ family, ∀ cover : Set (Set X),
      cover ⊆ family \ {A} → cover.Countable → ¬ (A ⊆ ⋃₀ cover)) :
    ∃ good : Set (Set X), #good = aleph 3 ∧
      ∀ A ∈ good, ∀ cover : Set (Set X),
      cover ⊆ good \ {A} → cover.Countable → ¬ (A \ ⋃₀ cover).Countable := by
  classical
  let good : Set (Set X) := {A | A ∈ family ∧ ∀ x ∈ A, ∃ B ∈ family \ {A}, x ∈ B}
  let bad := family \ good
  have hBadWitness (A : bad) : ∃ x ∈ A.val, ∀ B ∈ family \ {A.val}, x ∉ B := by
    by_contra! h
    exact A.property.2 ⟨A.property.1, h⟩
  choose witness hMember hPrivate using hBadWitness
  have hInjective : Function.Injective witness := by
    intro A B heq
    by_contra hab
    have hAB : B.val ∈ family \ {A.val} :=
      ⟨B.property.1, fun h => hab (Subtype.ext (mem_singleton_iff.mp h).symm)⟩
    exact hPrivate A B.val hAB (heq.symm ▸ hMember B)
  have hBad : #bad ≤ ℵ₁ := (mk_le_of_injective hInjective).trans_eq hX
  have hGoodSubset : good ⊆ family := fun _ h => h.1
  have hPartition : good ∪ bad = family := by
    ext A
    change (A ∈ good ∨ (A ∈ family ∧ A ∉ good)) ↔ A ∈ family
    exact ⟨fun h => h.elim (fun hg => hGoodSubset hg) And.left,
      fun h => (em (A ∈ good)).imp_right (And.intro h)⟩
  have hLower : aleph 3 ≤ #good + ℵ₁ := by
    rw [← hFamily, ← hPartition]
    exact (mk_union_le good bad).trans (add_le_add_right hBad _)
  rw [add_eq_max' (aleph0_le_aleph 1), le_max_iff] at hLower
  have hStrict : (ℵ₁ : Cardinal.{0}) < aleph 3 := aleph_lt_aleph.mpr (by norm_num)
  have hGood : #good = aleph 3 :=
    le_antisymm ((mk_le_mk_of_subset hGoodSubset).trans_eq hFamily)
      (hLower.resolve_right hStrict.not_ge)
  refine ⟨good, hGood, ?_⟩
  intro A hA cover hCoverSubset hCountable hRemainder
  let remainder : Set X := A \ ⋃₀ cover
  have : Countable remainder := hRemainder
  have hWitness (x : remainder) : ∃ B ∈ family \ {A}, x.val ∈ B :=
    hA.2 x.val x.property.1
  choose extend hExtend hInExtend using hWitness
  have hAll : cover ∪ range extend ⊆ family \ {A} := by
    rintro B (hB | ⟨x, rfl⟩)
    · exact ⟨hGoodSubset (hCoverSubset hB).1, (hCoverSubset hB).2⟩
    · exact hExtend x
  apply hCover A hA.1 _ hAll (hCountable.union (countable_range extend))
  intro x hx
  by_cases hc : x ∈ ⋃₀ cover
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hc
    exact mem_sUnion.mpr ⟨B, Or.inl hB, hxB⟩
  · let y : remainder := ⟨x, hx, hc⟩
    exact mem_sUnion.mpr ⟨extend y, Or.inr ⟨y, rfl⟩, hInExtend y⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_336740.main := by
  intro hTwo hThree X family hX hFamily _ hCover
  by_cases hCH : continuum.{0} = ℵ₁
  · exact almostDisjoint_of_ch X family hX hFamily hCH
  obtain ⟨good, hGood, hGoodCover⟩ := thin X family hX hFamily hCover
  have hAboveOne : (ℵ₁ : Cardinal.{0}) < continuum :=
    lt_of_le_of_ne aleph_one_le_continuum (Ne.symm hCH)
  have hAtLeastTwo : aleph 2 ≤ continuum := by
    have h := Order.succ_le_of_lt hAboveOne
    rw [succ_aleph, show (1 : Ordinal.{0}) + 1 = 2 by norm_num] at h
    exact h
  rcases lt_or_ge continuum (aleph 3) with hBelowThree | hAtLeastThree
  · have hAtMostTwo := (Order.lt_succ_iff.mp (show continuum < Order.succ (aleph 2) by
        rw [succ_aleph, show (2 : Ordinal.{0}) + 1 = 3 by norm_num]
        exact hBelowThree))
    exact hTwo X good hX hGood (le_antisymm hAtMostTwo hAtLeastTwo) hGoodCover
  · exact hThree X good hX hGood hAtLeastThree hGoodCover

end OMA.R_mo_336740_R1
