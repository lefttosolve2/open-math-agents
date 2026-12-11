import OMAStatements.S_mo_489665

-- Reduction mo-489665.R1 of Around Chertanov's problem
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_489665_R1

open Set Filter Topology OMA.S_mo_489665

/-- A locally compact candidate only needs to be radial for subsets with compact closure. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    LocallyCompactSpace X ∧ T2Space X ∧ IsCCC X ∧ ¬ TopologicalSpace.SeparableSpace X ∧
      ∀ (A : Set X), IsCompact (closure A) → ∀ x ∈ closure A,
        ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : Nonempty ι) (f : ι → X),
          (∀ i, f i ∈ A) ∧ Tendsto f atTop (𝓝 x)

/-- A relatively compact open subspace can witness nonseparability in a locally compact
Hausdorff space with the countable chain condition. A maximal disjoint family of relatively
compact open sets is countable and has dense union. If all its members were separable, the
union of their countable dense sets would be countable and dense in the ambient space. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X],
    IsCCC X → ¬ TopologicalSpace.SeparableSpace X →
      ∃ U : Set X, IsOpen U ∧ IsCompact (closure U) ∧ ¬ TopologicalSpace.SeparableSpace U

/-- Intersecting a nonempty relatively open subset of `closure U` with the dense open set
`U` gives a nonempty ambient open set. This preserves disjointness. -/
theorem ccc_closure_of_open {X : Type} [TopologicalSpace X] (hX : IsCCC X)
    {U : Set X} (hU : IsOpen U) : IsCCC (closure U) := by
  intro S hS hdisj
  let restrictOpen (W : Set (closure U)) : Set X := Subtype.val '' W ∩ U
  have hopen (W : Set (closure U)) (hW : W ∈ S) :
      IsOpen (restrictOpen W) ∧ (restrictOpen W).Nonempty := by
    obtain ⟨V, hV, rfl⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp (hS W hW).1
    have heq : restrictOpen (Subtype.val ⁻¹' V) = V ∩ U := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hxU⟩
        exact ⟨hy, hxU⟩
      · rintro ⟨hxV, hxU⟩
        exact ⟨⟨⟨x, subset_closure hxU⟩, hxV, rfl⟩, hxU⟩
    rw [heq]
    obtain ⟨y, hy⟩ := (hS _ hW).2
    exact ⟨hV.inter hU, mem_closure_iff.mp y.property V hV hy⟩
  have hpair (W Z : Set (closure U)) (hW : W ∈ S) (hZ : Z ∈ S) (hne : W ≠ Z) :
      Disjoint (restrictOpen W) (restrictOpen Z) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨⟨y, hy, rfl⟩, _⟩ ⟨⟨z, hz, e⟩, _⟩
    have hz' : z = y := Subtype.ext e
    subst z
    exact Set.disjoint_left.mp (hdisj hW hZ hne) hy hz
  have hinj : Set.InjOn restrictOpen S := by
    intro W hW Z hZ heq
    by_contra hne
    obtain ⟨x, hx⟩ := (hopen W hW).2
    exact Set.disjoint_left.mp (hpair W Z hW hZ hne) hx (heq ▸ hx)
  apply Set.countable_of_injective_of_countable_image hinj
  apply hX
  · rintro _ ⟨W, hW, rfl⟩
    exact hopen W hW
  · rintro _ ⟨W, hW, rfl⟩ _ ⟨Z, hZ, rfl⟩ hne
    exact hpair W Z hW hZ (fun e => hne (congrArg restrictOpen e))

theorem main : H1 → H2 → type_of% @OMA.S_mo_489665.main := by
  intro candidate extract
  obtain ⟨X, tX, hlocal, hHausdorff, hCCC, hnsep, hrad⟩ := candidate
  let _ : TopologicalSpace X := tX
  let _ : LocallyCompactSpace X := hlocal
  let _ : T2Space X := hHausdorff
  obtain ⟨U, hU, hK, hnsepU⟩ := extract X hCCC hnsep
  refine ⟨closure U, inferInstance, isCompact_iff_compactSpace.mp hK, inferInstance,
    ccc_closure_of_open hCCC hU, ?_, ?_⟩
  · intro A x hx
    have hsmall : IsCompact (closure (Subtype.val '' A : Set X)) := by
      apply hK.of_isClosed_subset isClosed_closure
      exact closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact y.property) isClosed_closure
    obtain ⟨ι, hι, hwf, hne, f, hf, ht⟩ :=
      hrad (Subtype.val '' A) hsmall x.val (closure_subtype.mp hx)
    let g (i : ι) : closure U := ⟨f i, by obtain ⟨y, _, e⟩ := hf i; exact e ▸ y.property⟩
    refine ⟨ι, hι, hwf, hne, g, ?_, tendsto_subtype_rng.mpr ht⟩
    intro i
    obtain ⟨y, hy, e⟩ := hf i
    exact (Subtype.ext e : y = g i) ▸ hy
  · intro hsep
    let _ : TopologicalSpace.SeparableSpace (closure U) := hsep
    exact hnsepU (IsOpenEmbedding.inclusion subset_closure
      (hU.preimage continuous_subtype_val)).separableSpace

end OMA.R_mo_489665_R1
