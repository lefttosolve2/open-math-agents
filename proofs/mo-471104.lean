import OMAStatements.S_mo_471104

namespace OMA.X_mo_471104

open OMA.S_mo_471104 Filter
open scoped SetRel Uniformity

universe u v w

variable {X : Type u} {I : Type v} {Y : I → Type w}
variable (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X)

def chainFilter : Filter (X × X) where
  sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  univ_sets := by
    refine ⟨fun _ => Set.univ, ⟨?_, ?_, ?_, ?_⟩, Set.Subset.rfl⟩
    · exact fun _ _ => Set.mem_univ _
    · exact fun _ _ _ _ => Set.mem_univ _
    · exact fun _ => Set.subset_univ _
    · intro n i
      rw [Set.preimage_univ]
      exact univ_mem
  sets_of_superset := by
    rintro R T ⟨E, hE, hR⟩ hRT
    exact ⟨E, hE, hR.trans hRT⟩
  inter_sets := by
    rintro R T ⟨E, ⟨hre, hse, hce, hpe⟩, hR⟩ ⟨D, ⟨hrd, hsd, hcd, hpd⟩, hT⟩
    refine ⟨fun n => E n ∩ D n, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun n x => ⟨hre n x, hrd n x⟩
    · exact fun n x y h => ⟨hse n x y h.1, hsd n x y h.2⟩
    · intro n
      exact Set.subset_inter
        ((SetRel.comp_subset_comp Set.inter_subset_left Set.inter_subset_left).trans (hce n))
        ((SetRel.comp_subset_comp Set.inter_subset_right Set.inter_subset_right).trans (hcd n))
    · intro n i
      rw [Set.preimage_inter]
      exact inter_mem (hpe n i) (hpd n i)
    · exact fun _ h => ⟨hR h.1, hT h.2⟩

lemma mem_chainFilter (R : SetRel X X) :
    R ∈ chainFilter U f ↔ ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := Iff.rfl

abbrev finalUniformity : UniformSpace X :=
  UniformSpace.ofCore (UniformSpace.Core.mk' (chainFilter U f)
    (by
      intro R hR x
      obtain ⟨E, hE, hs⟩ := (mem_chainFilter U f R).mp hR
      exact hs (hE.1 0 x))
    (by
      intro R hR
      obtain ⟨E, hE, hs⟩ := (mem_chainFilter U f R).mp hR
      refine (mem_chainFilter U f _).mpr ⟨E, hE, ?_⟩
      rintro ⟨x, y⟩ h
      exact hs (hE.2.1 0 x y h))
    (by
      intro R hR
      obtain ⟨E, ⟨hre, hse, hce, hpe⟩, hs⟩ := (mem_chainFilter U f R).mp hR
      refine ⟨E 1, (mem_chainFilter U f _).mpr ⟨fun n => E (n + 1),
        ⟨fun n => hre (n + 1), fun n => hse (n + 1), fun n => hce (n + 1),
          fun n => hpe (n + 1)⟩, Set.Subset.rfl⟩, (hce 0).trans hs⟩))

lemma uniformContinuous_final (i : I) :
    @UniformContinuous (Y i) X (U i) (finalUniformity U f) (f i) := by
  intro R hR
  obtain ⟨E, hE, hs⟩ := (mem_chainFilter U f R).mp hR
  exact mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono hs)

lemma exists_step [UniformSpace X] (R : SetRel X X) (hR : R ∈ 𝓤 X) :
    ∃ T : SetRel X X, T ∈ 𝓤 X ∧ SetRel.IsSymm T ∧ T ○ T ⊆ R := by
  obtain ⟨S, hS, hs⟩ := comp_mem_uniformity_sets hR
  obtain ⟨T, hT, ht, hts⟩ := symm_of_uniformity hS
  exact ⟨T, hT, ht, (SetRel.comp_subset_comp hts hts).trans hs⟩

lemma finest (W : UniformSpace X)
    (hW : ∀ i, @UniformContinuous (Y i) X (U i) W (f i)) :
    @uniformity X (finalUniformity U f) ≤ @uniformity X W := by
  let : UniformSpace X := W
  intro R hR
  change R ∈ 𝓤 X at hR
  obtain ⟨S, hS, hsymS, hs⟩ := symm_of_uniformity hR
  let SymmetricEntourage := {E : SetRel X X // E ∈ 𝓤 X ∧ SetRel.IsSymm E}
  have next_exists (E : SymmetricEntourage) :
      ∃ T : SymmetricEntourage, T.val ○ T.val ⊆ E.val := by
    obtain ⟨T, hT, hsymT, ht⟩ := exists_step E.val E.property.1
    exact ⟨⟨T, hT, hsymT⟩, ht⟩
  let E : ℕ → SymmetricEntourage :=
    Nat.rec ⟨S, hS, hsymS⟩ (fun _ T => (next_exists T).choose)
  refine (mem_chainFilter U f R).mpr ⟨fun n => (E n).val, ⟨?_, ?_, ?_, ?_⟩, hs⟩
  · intro n x
    exact refl_mem_uniformity (E n).property.1
  · intro n x y h
    have := (E n).property.2
    exact SetRel.symm (E n).val h
  · intro n
    exact (next_exists (E n)).choose_spec
  · intro n i
    exact (hW i) (E n).property.1

end OMA.X_mo_471104

open OMA.X_mo_471104 in
theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  exact ⟨finalUniformity U f, uniformContinuous_final U f, finest U f, mem_chainFilter U f⟩
