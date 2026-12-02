import OMAStatements.S_mo_348817
import Mathlib

namespace OMA.S_mo_348817
open Set

theorem cmp_iff {X : Type*} (t : TopologicalSpace X) (A : Set X) :
    @IsCompact X t A ↔ FiniteWitness {s | @IsClosed X t s} A := by
  classical
  constructor
  · intro hA D hD h
    have h2 : A ∩ ⋂ i : D, (i : Set X) = ∅ := by rw [← sInter_eq_iInter]; exact h
    obtain ⟨u, hu⟩ := hA.elim_finite_subfamily_closed (fun i : D => (i : Set X))
      (fun i => hD i.2) h2
    refine ⟨u.image Subtype.val, ?_, ?_⟩
    · intro s hs
      simp only [Finset.coe_image, mem_image] at hs
      obtain ⟨x, _, rfl⟩ := hs
      exact x.2
    · rw [← hu]; congr 1; ext x; simp
  · intro hW
    apply isCompact_of_finite_subcover
    intro ι U hU hcov
    have hD : (range (fun i => (U i)ᶜ)) ⊆ {s | @IsClosed X t s} := by
      rintro _ ⟨i, rfl⟩; exact (hU i).isClosed_compl
    have h0 : A ∩ ⋂₀ (range (fun i => (U i)ᶜ)) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_sInter, mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx h; have := hcov hx; simp at this; obtain ⟨i, hi⟩ := this; exact h i hi
    obtain ⟨F, hF, hF0⟩ := hW _ hD h0
    have : (F : Set (Set X)) ⊆ (fun i => (U i)ᶜ) '' Set.univ := by simpa using hF
    obtain ⟨u, -, hu⟩ := Finset.subset_set_image_iff.1 this
    refine ⟨u, ?_⟩
    intro x hx
    by_contra hn
    have : x ∈ A ∩ ⋂₀ (F : Set (Set X)) := by
      refine ⟨hx, ?_⟩
      rw [← hu]
      intro s hs
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      simp only [mem_compl_iff]
      intro h; exact hn (by simp only [mem_iUnion]; exact ⟨i, hi, h⟩)
    rw [hF0] at this; exact this

theorem p2 (X : Type*) (t : TopologicalSpace X) (hu : @IsCompact X t univ)
    (h : ∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) :
    ∀ A : Set X, @IsCompact X t A := by
  intro A
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  by_cases hj : ∃ j, (U j).Nonempty
  · obtain ⟨j, hj⟩ := hj
    have hc : IsCompact (U j)ᶜ := hu.of_isClosed_subset (hU j).isClosed_compl (subset_univ _)
    have hf : (U j)ᶜ.Finite := by
      rcases h _ hc with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨x, hx⟩ := hj
        have : x ∈ (U j)ᶜ := by rw [h1]; trivial
        exact this hx
    have hc2 : IsCompact (A ∩ (U j)ᶜ) := (hf.subset inter_subset_right).isCompact
    obtain ⟨u, hu'⟩ := hc2.elim_finite_subcover U hU
      (fun x hx => hcov hx.1)
    classical
    refine ⟨insert j u, ?_⟩
    intro x hx
    by_cases hxj : x ∈ U j
    · simp only [mem_iUnion]; exact ⟨j, by simp, hxj⟩
    · have := hu' ⟨hx, hxj⟩
      simp only [mem_iUnion] at this ⊢
      obtain ⟨i, hi, hx'⟩ := this
      exact ⟨i, by simp [hi], hx'⟩
  · push_neg at hj
    refine ⟨∅, ?_⟩
    intro x hx
    have := hcov hx
    simp only [mem_iUnion] at this
    obtain ⟨i, hi⟩ := this
    have h0 := hj i
    rw [h0] at hi
    exact hi.elim

theorem part4 (X : Type*) (t : TopologicalSpace X) : ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A) := by
  let t' : TopologicalSpace (Option X) :=
    { IsOpen := fun U => U = univ ∨ (none ∉ U ∧ @IsOpen X t (Option.some ⁻¹' U))
      isOpen_univ := Or.inl rfl
      isOpen_inter := by
        intro U V hU hV
        rcases hU with rfl | ⟨h1, h2⟩
        · simpa using hV
        rcases hV with rfl | ⟨h3, h4⟩
        · right; simpa using ⟨h1, h2⟩
        · right; exact ⟨fun h => h1 h.1, by rw [preimage_inter]; exact h2.inter h4⟩
      isOpen_sUnion := by
        intro S hS
        by_cases hu : ∃ U ∈ S, U = univ
        · obtain ⟨U, hU, rfl⟩ := hu
          left; exact eq_univ_of_univ_subset (subset_sUnion_of_mem hU)
        · push_neg at hu
          right
          refine ⟨?_, ?_⟩
          · rintro ⟨U, hU, hn⟩
            rcases hS U hU with h | h
            · exact hu U hU h
            · exact h.1 hn
          · rw [preimage_sUnion]
            exact @isOpen_biUnion _ _ t _ _ (fun U hU => by
              rcases hS U hU with h | h
              · exact absurd h (hu U hU)
              · exact h.2) }
  refine ⟨t', ?_⟩
  intro A
  have hopen : ∀ (U : Set (Option X)), t'.IsOpen U → @IsOpen X t (Option.some ⁻¹' U) := by
    intro U hU
    rcases hU with rfl | h
    · simp
    · exact h.2
  constructor
  · intro hA
    by_cases hn : none ∈ A
    · exact Or.inl hn
    right
    apply @isCompact_of_finite_subcover X t
    intro ι V hV hcov
    obtain ⟨u, hu⟩ := hA.elim_finite_subcover (fun i => Option.some '' V i)
      (fun i => Or.inr ⟨by simp, by rw [(Option.some_injective X).preimage_image]; exact hV i⟩)
      (by
        intro x hx
        cases x with
        | none => exact absurd hx hn
        | some y =>
          have := hcov (show y ∈ Option.some ⁻¹' A from hx)
          simp only [mem_iUnion] at this ⊢
          obtain ⟨i, hi⟩ := this
          exact ⟨i, ⟨y, hi, rfl⟩⟩)
    refine ⟨u, ?_⟩
    intro y hy
    have := hu (show Option.some y ∈ A from hy)
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, z, hz, hzy⟩ := this
    cases hzy
    exact ⟨i, hi, hz⟩
  · intro hh
    by_cases hn : none ∈ A
    · apply @isCompact_of_finite_subcover _ t'
      intro ι U hU hcov
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hn)
      refine ⟨{j}, ?_⟩
      have : U j = univ := by
        rcases hU j with h | h
        · exact h
        · exact absurd hj h.1
      intro x _
      simp [this]
    · have hc := hh.resolve_left hn
      apply @isCompact_of_finite_subcover _ t'
      intro ι U hU hcov
      obtain ⟨u, hu⟩ := hc.elim_finite_subcover (fun i => Option.some ⁻¹' U i)
        (fun i => hopen _ (hU i))
        (by
          intro y hy
          have := hcov (show Option.some y ∈ A from hy)
          simpa using this)
      refine ⟨u, ?_⟩
      intro x hx
      cases x with
      | none => exact absurd hx hn
      | some y =>
        have := hu (show y ∈ Option.some ⁻¹' A from hx)
        simpa using this

theorem main_ : (∀ (X : Type*) (K : Set (Set X)), univ ∈ K →
      ((∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
        ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A)) ∧
    (∀ (X : Type*) (t : TopologicalSpace X),
      @IsCompact X t univ →
      (∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) →
      ∀ A : Set X, @IsCompact X t A) ∧
    (¬ ∃ t : TopologicalSpace ℕ, ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ) ∧
    (∀ (X : Type*) (t : TopologicalSpace X), ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A)) := by
  refine ⟨?_, p2, ?_, part4⟩
  · intro X K hK
    constructor
    · rintro ⟨t, ht⟩
      have hu : @IsCompact X t univ := (ht _).2 hK
      refine ⟨{s | @IsClosed X t s}, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro s hs
        exact (ht s).1 (hu.of_isClosed_subset hs (subset_univ _))
      · exact isClosed_empty
      · exact isClosed_univ
      · intro U hU V hV; exact IsClosed.union hU hV
      · intro D hD; exact isClosed_sInter hD
      · intro A
        rw [← ht A]; exact cmp_iff t A
    · rintro ⟨C, hCK, ⟨h1, h2, h3, h4⟩, hW⟩
      let t : TopologicalSpace X := TopologicalSpace.ofClosed C h1 h4 h3
      have hc : ∀ s, @IsClosed X t s ↔ s ∈ C := fun s => by
        have : @IsClosed X t s ↔ @IsOpen X t sᶜ := isOpen_compl_iff.symm
        rw [this]; show sᶜᶜ ∈ C ↔ _; rw [compl_compl]
      refine ⟨t, fun A => ?_⟩
      rw [hW A, cmp_iff t A]
      have : {s | @IsClosed X t s} = C := by ext s; exact hc s
      rw [this]
  · rintro ⟨t, h⟩
    have := p2 ℕ t ((h _).2 (Or.inr rfl)) (fun A hA => (h A).1 hA) (Set.Ici 1)
    rcases (h _).1 this with h1 | h1
    · exact (Set.infinite_of_forall_exists_gt (fun a => ⟨a+1, by simp, by omega⟩)) h1
    · have : (0:ℕ) ∈ (Set.Ici 1 : Set ℕ) := by rw [h1]; trivial
      simp at this

end OMA.S_mo_348817
theorem OMA.solution : type_of% @OMA.S_mo_348817.main := OMA.S_mo_348817.main_
