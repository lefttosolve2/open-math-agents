import OMAStatements.S_mo_366523
import Mathlib

/-!
# Cofinite topology on `ℕ` and its countable power (MathOverflow 366523)

Proves `OMA.S_mo_366523.main`:
- `SecondCountableTopology (CofiniteTopology ℕ)`: every open set is `∅` or has finite
  complement, so the set of all open sets is a countable topological basis.
- `CompactSpace (CofiniteTopology ℕ)`: any open cover has a member covering `of 0`,
  leaving finitely many uncovered points.
- `ConnectedSpace (CofiniteTopology ℕ)`: any two nonempty open sets have finite
  complements, hence intersect because `CofiniteTopology ℕ` is infinite.
- Countable product properties follow automatically via Mathlib typeclass inference.
-/

namespace OMA.P_mo_366523

private lemma infinite_cofiniteNat : Infinite (CofiniteTopology ℕ) :=
  Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective

private lemma secondCountable_cofiniteNat : SecondCountableTopology (CofiniteTopology ℕ) := by
  let g : Option (Finset ℕ) → Set (CofiniteTopology ℕ)
    | none => ∅
    | some F => (CofiniteTopology.of '' (F : Set ℕ))ᶜ
  have hsub : {U : Set (CofiniteTopology ℕ) | IsOpen U} ⊆ Set.range g := by
    intro U hU
    by_cases hne : U.Nonempty
    · have hfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU hne
      have hfin' : (CofiniteTopology.of ⁻¹' Uᶜ).Finite :=
        hfin.preimage (CofiniteTopology.of.injective.injOn)
      refine ⟨some hfin'.toFinset, ?_⟩
      dsimp [g]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage,
        Finset.mem_coe]
      constructor
      · intro hx
        by_contra hnot
        exact hx ⟨CofiniteTopology.of.symm x, hnot, CofiniteTopology.of.apply_symm_apply x⟩
      · rintro hx ⟨y, hy, rfl⟩
        exact hy hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨none, by simp [g, hne]⟩
  have hcnt : ({U : Set (CofiniteTopology ℕ) | IsOpen U}).Countable :=
    (Set.countable_range g).mono hsub
  exact ⟨⟨{U | IsOpen U}, hcnt, TopologicalSpace.isTopologicalBasis_opens.eq_generateFrom⟩⟩

private lemma compact_cofiniteNat : CompactSpace (CofiniteTopology ℕ) := by
  refine CompactSpace.mk (isCompact_iff_finite_subcover.mpr ?_)
  intro ι U hU hcov
  have h0 : ∃ i₀ : ι, CofiniteTopology.of 0 ∈ U i₀ :=
    Set.mem_iUnion.mp (hcov (Set.mem_univ _))
  rcases h0 with ⟨i₀, hi₀⟩
  have hfin : (U i₀)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hU i₀) ⟨_, hi₀⟩
  classical
  let pick : ((U i₀)ᶜ : Set (CofiniteTopology ℕ)) → ι := fun x =>
    Classical.choose (Set.mem_iUnion.mp (hcov (Set.mem_univ x.1)))
  let t : Finset ι := insert i₀ (hfin.toFinset.attach.image (fun x => pick ⟨x.1, (hfin.mem_toFinset).mp x.2⟩))
  refine ⟨t, fun x _ => Set.mem_iUnion₂.mpr ?_⟩
  by_cases hx : x ∈ U i₀
  · exact ⟨i₀, Finset.mem_insert_self i₀ _, hx⟩
  · have hx' : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
    refine ⟨pick ⟨x, hx⟩, Finset.mem_insert_of_mem ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨x, hx'⟩, Finset.mem_attach _ _, rfl⟩
    · exact Classical.choose_spec (Set.mem_iUnion.mp (hcov (Set.mem_univ x)))

private lemma connected_cofiniteNat : ConnectedSpace (CofiniteTopology ℕ) := by
  have : Nonempty (CofiniteTopology ℕ) := ⟨CofiniteTopology.of 0⟩
  have : Infinite (CofiniteTopology ℕ) := infinite_cofiniteNat
  have : PreconnectedSpace (CofiniteTopology ℕ) := by
    refine ⟨?_⟩
    intro U V hU hV _ hneU hneV
    rcases hneU with ⟨u, _, hu⟩
    rcases hneV with ⟨v, _, hv⟩
    have hfinU : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU ⟨u, hu⟩
    have hfinV : Vᶜ.Finite := CofiniteTopology.isOpen_iff.mp hV ⟨v, hv⟩
    have hfin_compl : (U ∩ V)ᶜ.Finite := by
      rw [Set.compl_inter]
      exact hfinU.union hfinV
    by_contra hdisj
    have heq : U ∩ V = ∅ := Set.not_nonempty_iff_eq_empty.mp (by simpa [Set.univ_inter] using hdisj)
    have huniv : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
      simpa [heq] using hfin_compl
    exact Set.infinite_univ huniv
  exact ⟨inferInstance⟩

end OMA.P_mo_366523

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  have : SecondCountableTopology (CofiniteTopology ℕ) :=
    OMA.P_mo_366523.secondCountable_cofiniteNat
  have : CompactSpace (CofiniteTopology ℕ) :=
    OMA.P_mo_366523.compact_cofiniteNat
  have : ConnectedSpace (CofiniteTopology ℕ) :=
    OMA.P_mo_366523.connected_cofiniteNat
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩
