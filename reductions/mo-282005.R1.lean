import OMAStatements.S_mo_282005

-- Target: mo-282005
-- Source: https://mathoverflow.net/questions/282005 (Lydia Aussenhofer)
-- The compact detection hypothesis is the k-space theorem of Chasco and Aussenhofer.
-- See Lukács, On homomorphism spaces of metrizable groups, https://arxiv.org/abs/math/0208115.

namespace OMA.R_mo_282005_R1

open Set Filter
open scoped Topology

/-- Joint evaluation is continuous when its input is restricted to a compact set,
without any local compactness assumption on the whole group. -/
private theorem continuous_eval_compact {A : Type*} [Monoid A] [TopologicalSpace A]
    {K : Set A} (hK : IsCompact K) :
    Continuous (fun p : K × PontryaginDual A => p.2 (p.1 : A)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : C(K, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let R (χ : PontryaginDual A) : C(K, Circle) :=
    (χ : A →ₜ* Circle).toContinuousMap.comp ι
  have hR : Continuous R := ι.continuous_precomp.comp
    (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous
  exact continuous_eval.comp ((hR.comp continuous_snd).prodMk continuous_fst)

/-- Each point gives a continuous character on the dual. -/
private theorem exists_eval_hom (A : Type*) [Monoid A] [TopologicalSpace A] :
    ∃ e : A →* PontryaginDual (PontryaginDual A), ∀ a χ, e a χ = χ a := by
  refine ⟨{
    toFun := fun a => ({
      toFun := fun χ => χ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_eval_const a : Continuous (fun f : C(A, Circle) => f a)).comp
        (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous
    } : PontryaginDual A →ₜ* Circle)
    map_one' := PontryaginDual.ext fun χ => by exact map_one χ
    map_mul' := fun a b => PontryaginDual.ext fun χ => by exact map_mul χ a b
  }, fun _ _ => rfl⟩

/-- Evaluation into the bidual is continuous on every compact subspace. -/
private theorem continuousOn_eval_hom {A : Type*} [Monoid A] [TopologicalSpace A]
    (e : A →* PontryaginDual (PontryaginDual A)) (he : ∀ a χ, e a χ = χ a)
    {K : Set A} (hK : IsCompact K) : ContinuousOn e K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (ContinuousMonoidHom.isInducing_toContinuousMap (PontryaginDual A) Circle).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : K × PontryaginDual A => e p.1 p.2)
  simpa only [he] using continuous_eval_compact hK

/-- For sequential groups, restricting to compact subspaces suffices for continuity of evaluation. -/
theorem exists_continuous_eval_hom (A : Type*) [Monoid A] [TopologicalSpace A]
    [SequentialSpace A] :
    ∃ e : A →ₜ* PontryaginDual (PontryaginDual A), ∀ a χ, e a χ = χ a := by
  obtain ⟨e, he⟩ := exists_eval_hom A
  refine ⟨⟨e, continuous_iff_seqContinuous.mpr ?_⟩, he⟩
  intro u a hu
  have ha : a ∈ insert a (range u) := mem_insert _ _
  have hmem : ∀ᶠ n in atTop, u n ∈ insert a (range u) :=
    Eventually.of_forall fun n => mem_insert_of_mem _ (mem_range_self n)
  exact (continuousOn_eval_hom e he hu.isCompact_insert_range a ha).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu, hmem⟩)

/-- Density of the canonical image is a sufficient condition for a trivial annihilator. -/
theorem annihilator_eq_one_of_denseRange {A : Type*} [Monoid A] [TopologicalSpace A]
    {η : A → PontryaginDual (PontryaginDual A)} (hη : DenseRange η)
    (ψ : PontryaginDual (PontryaginDual (PontryaginDual A)))
    (hψ : ∀ a, ψ (η a) = 1) : ψ = 1 := by
  apply PontryaginDual.ext
  have hc : IsClosed {φ | ψ φ = 1} := isClosed_eq (map_continuous ψ) continuous_const
  have hall := closure_minimal (range_subset_iff.mpr hψ) hc
  intro φ
  exact hall (hη φ)

/-- The dual of a metrizable group has its topology detected by its compact subspaces. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.MetrizableSpace G],
    ∀ (F : Set (PontryaginDual G)),
      (∀ K : Set (PontryaginDual G), IsCompact K →
        IsClosed (((↑) : K → PontryaginDual G) ⁻¹' F)) → IsClosed F

/-- The canonical image of the group in its bidual has trivial annihilator. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.MetrizableSpace G],
    ∀ (η : G →ₜ* PontryaginDual (PontryaginDual G)),
      (∀ g χ, η g χ = χ g) →
      ∀ ψ : PontryaginDual (PontryaginDual (PontryaginDual G)),
        (∀ g, ψ (η g) = 1) → ψ = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_282005.main := by
  intro hcompact hann G _ _ _ _
  obtain ⟨η, hη⟩ := exists_continuous_eval_hom G
  obtain ⟨e, he⟩ := exists_eval_hom (PontryaginDual G)
  have hc : Continuous e := by
    apply continuous_iff_isClosed.mpr
    intro F hF
    refine hcompact G (e ⁻¹' F) ?_
    intro K hK
    exact hF.preimage (continuousOn_iff_continuous_domRestrict.mp (continuousOn_eval_hom e he hK))
  let r := PontryaginDual.map η
  have hleft : Function.LeftInverse r e := by
    intro χ
    exact PontryaginDual.ext fun g => (he χ (η g)).trans (hη g χ)
  have hright : Function.RightInverse r e := by
    intro ψ
    have htrivial : ψ / e (r ψ) = 1 := by
      apply hann G η hη
      intro g
      change ψ (η g) / e (r ψ) (η g) = 1
      rw [he, hη]
      change ψ (η g) / ψ (η g) = 1
      simp
    exact (div_eq_one.mp htrivial).symm
  refine ⟨⟨{
    toFun := e
    invFun := r
    left_inv := hleft
    right_inv := hright
    map_mul' := e.map_mul
  }, hc, map_continuous r⟩, he⟩

/-- Reflexivity also implies the annihilator condition, independently of compact detection. -/
theorem trivial_annihilator_of_reflexive (h : type_of% @OMA.S_mo_282005.main) : H2 := by
  intro G _ _ _ _ η hη ψ hψ
  obtain ⟨e, he⟩ := h G
  obtain ⟨χ, rfl⟩ := e.surjective ψ
  have hχ : χ = 1 := by
    apply PontryaginDual.ext
    intro g
    simpa only [he, hη, PontryaginDual.one_apply] using hψ g
  rw [hχ, map_one]

end OMA.R_mo_282005_R1
