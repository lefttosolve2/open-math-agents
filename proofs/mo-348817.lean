import OMAStatements.S_mo_348817
import Mathlib

open Set Topology OMA.S_mo_348817

namespace OMA.P_mo_348817

private lemma compact_iff_witness {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsCompact A ↔ FiniteWitness {D | IsClosed D} A := by
  classical
  constructor
  · intro hA D hD hempty
    have he : A ∩ ⋂ x : D, x.val = ∅ := by simpa only [sInter_eq_iInter] using hempty
    obtain ⟨F, hF⟩ := hA.elim_finite_subfamily_closed (fun x : D => x.val)
      (fun x => hD x.property) he
    refine ⟨F.image Subtype.val, ?_, ?_⟩
    · intro x hx
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
      exact d.property
    · have hEq : ⋂₀ (↑(F.image Subtype.val) : Set (Set X)) = ⋂ x ∈ F, x.val := by
        rw [Finset.coe_image, sInter_image]
        rfl
      rwa [hEq]
  · intro h
    apply isCompact_iff_finite_subfamily_closed.mpr
    intro ι D hD hempty
    have hsub : range D ⊆ {D | IsClosed D} := by
      rintro _ ⟨i, rfl⟩
      exact hD i
    obtain ⟨F, hF, hAvoid⟩ := h (range D) hsub (by rwa [sInter_range])
    have hpre (x : F) : ∃ i, D i = x.val := hF x.property
    choose g hg using hpre
    refine ⟨Finset.univ.image g, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxF : x ∈ ⋂₀ (↑F : Set (Set X)) := by
      apply mem_sInter.mpr
      intro B hB
      have hb : g ⟨B,hB⟩ ∈ Finset.univ.image g :=
        Finset.mem_image.mpr ⟨⟨B,hB⟩, Finset.mem_univ _, rfl⟩
      have hh := mem_iInter₂.mp hx.2 (g ⟨B,hB⟩) hb
      simpa only [hg ⟨B,hB⟩] using hh
    have he : x ∈ A ∩ ⋂₀ (↑F : Set (Set X)) := ⟨hx.1, hxF⟩
    simpa only [hAvoid, notMem_empty] using he

private def topologyOfCore {X : Type*} {C : Set (Set X)} (h : ClosedCore C) :
    TopologicalSpace X where
  IsOpen U := Uᶜ ∈ C
  isOpen_univ := by simpa only [compl_univ] using h.1
  isOpen_inter U V hU hV := by
    rw [compl_inter]
    exact h.2.2.1 _ hU _ hV
  isOpen_sUnion D hD := by
    rw [compl_sUnion]
    apply h.2.2.2
    rintro _ ⟨U, hU, rfl⟩
    exact hD U hU

private lemma core_criterion (X : Type*) (K : Set (Set X)) (hK : univ ∈ K) :
    (∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
      ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A := by
  constructor
  · rintro ⟨t, ht⟩
    letI : TopologicalSpace X := t
    let C : Set (Set X) := {D | IsClosed D}
    refine ⟨C, ?_, ?_, fun A => (ht A).symm.trans (compact_iff_witness A)⟩
    · intro D hD
      exact (ht D).mp (((ht univ).mpr hK).of_isClosed_subset hD (subset_univ _))
    · refine ⟨isClosed_empty, isClosed_univ, ?_, ?_⟩
      · exact fun U hU V hV => IsClosed.union hU hV
      · exact fun D hD => isClosed_sInter fun _ hU => hD hU
  · rintro ⟨C, _, hC, hK'⟩
    letI : TopologicalSpace X := topologyOfCore hC
    have he : {D : Set X | IsClosed D} = C := by
      ext D
      change IsClosed D ↔ D ∈ C
      rw [← isOpen_compl_iff]
      change Dᶜᶜ ∈ C ↔ D ∈ C
      rw [compl_compl]
    refine ⟨‹TopologicalSpace X›, fun A => ?_⟩
    have hA := compact_iff_witness A
    rw [he] at hA
    exact hA.trans (hK' A).symm

private lemma all_compact {X : Type*} [TopologicalSpace X]
    (hX : IsCompact (univ : Set X))
    (h : ∀ A : Set X, IsCompact A → A.Finite ∨ A = univ)
    (A : Set X) : IsCompact A := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hcover
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    have hC : (U i)ᶜ.Finite := by
      rcases h (U i)ᶜ (hX.of_isClosed_subset (ho i).isClosed_compl (subset_univ _)) with hf | hu
      · exact hf
      · have hx' : x ∈ (U i)ᶜ := hu.symm ▸ mem_univ x
        exact (hx' hi).elim
    have hsmall : IsCompact (A \ U i) := (hC.subset (fun _ hy => hy.2)).isCompact
    obtain ⟨s, hs⟩ := hsmall.elim_finite_subcover U ho (fun _ hy => hcover hy.1)
    refine ⟨insert i s, ?_⟩
    intro y hy
    by_cases hiy : y ∈ U i
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hiy⟩
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hs ⟨hy,hiy⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
  · exact ⟨∅, by simp [Set.not_nonempty_iff_eq_empty.mp hA]⟩

private def addPointTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen U := U = univ ∨ none ∉ U ∧ IsOpen (some ⁻¹' U)
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hnU, hoU⟩
    · simpa only [univ_inter] using hV
    · rcases hV with rfl | ⟨hnV, hoV⟩
      · simpa only [inter_univ] using Or.inr (a := U = univ) ⟨hnU, hoU⟩
      · exact Or.inr ⟨fun h => hnU h.1, hoU.inter hoV⟩
  isOpen_sUnion us hu := by
    by_cases h : univ ∈ us
    · exact Or.inl (univ_subset_iff.mp (subset_sUnion_of_mem h))
    · have h' (u : Set (Option X)) (hm : u ∈ us) :
          none ∉ u ∧ IsOpen (some ⁻¹' u) := (hu u hm).resolve_left (fun he => h (he ▸ hm))
      refine Or.inr ⟨fun hs => ?_, ?_⟩
      · obtain ⟨v, hv, hv'⟩ := mem_sUnion.mp hs
        exact (h' v hv).1 hv'
      · rw [preimage_sUnion]
        exact isOpen_iUnion fun v => isOpen_iUnion fun hv => (h' v hv).2

private lemma added_point {X : Type*} [TopologicalSpace X] :
    ∃ t' : TopologicalSpace (Option X), ∀ A : Set (Option X),
      @IsCompact (Option X) t' A ↔ none ∈ A ∨ IsCompact (Option.some ⁻¹' A) := by
  letI : TopologicalSpace (Option X) := addPointTopology X
  refine ⟨‹TopologicalSpace (Option X)›, ?_⟩
  have hi : IsInducing (Option.some : X → Option X) := by
    refine ⟨?_⟩
    apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    constructor
    · intro ho
      have hnone : (none : Option X) ∉ some '' U := by simp
      have he : some ⁻¹' (some '' U) = U :=
        preimage_image_eq U (Option.some_injective X)
      have hop : IsOpen ((some : X → Option X) '' U) :=
        Or.inr ⟨hnone, by simpa [he] using ho⟩
      exact ⟨some '' U, hop, he⟩
    · rintro ⟨V, hv, rfl⟩
      rcases (show V = univ ∨ none ∉ V ∧ IsOpen (some ⁻¹' V) from hv) with rfl | ⟨_, ho⟩
      · simp
      · exact ho
  intro A
  by_cases hn : none ∈ A
  · simp only [hn, true_or, iff_true]
    apply isCompact_iff_finite_subcover.mpr
    intro ι U ho hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu hn)
    have hei : U i = univ := (ho i).resolve_right (fun h => h.1 hi)
    exact ⟨{i}, by simp [hei]⟩
  · have hA : some '' (some ⁻¹' A) = A := by
      ext x
      cases x with
      | none => simp [hn]
      | some y => simp
    simpa only [hn, false_or, hA] using (hi.isCompact_iff (s := some ⁻¹' A)).symm

end OMA.P_mo_348817

open OMA.P_mo_348817

theorem OMA.solution : type_of% @OMA.S_mo_348817.main := by
  refine ⟨core_criterion, (fun X t => @all_compact X t), ?_, (fun X t => @added_point X t)⟩
  rintro ⟨t, ht⟩
  have hX : @IsCompact ℕ t univ := (ht univ).mpr (.inr rfl)
  have hall := @all_compact ℕ t hX (fun A h => (ht A).mp h)
  let E := Set.range (fun n : ℕ => n*2)
  have hinf : E.Infinite := Set.infinite_range_of_injective (by intro a b h; change a * 2 = b * 2 at h; omega)
  have hproper : E ≠ univ := by
    intro he
    obtain ⟨n, hn⟩ := (he.symm ▸ mem_univ 1 : 1 ∈ E)
    change n * 2 = 1 at hn
    omega
  exact ((ht E).mp (hall E)).elim hinf hproper
