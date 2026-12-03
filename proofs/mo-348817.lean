import OMAStatements.S_mo_348817

namespace D8CompactFamilies
open Set

open OMA.S_mo_348817

theorem compact_iff_witness {X : Type*} [TopologicalSpace X]
    (C : Set (Set X)) (hC : ∀ S, IsClosed S ↔ S ∈ C) (A : Set X) :
    IsCompact A ↔ FiniteWitness C A := by
  classical
  constructor
  · intro h D hD he
    obtain ⟨u, hu⟩ := h.elim_finite_subfamily_closed (fun S : D => (S : Set X))
      (fun S => (hC _).2 (hD S.property)) (by simpa [sInter_eq_iInter] using he)
    refine ⟨u.image Subtype.val, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact i.property
    · have hi : ⋂₀ (↑(u.image Subtype.val) : Set (Set X)) =
          ⋂ i ∈ u, (i : Set X) := by ext x; simp
      rwa [hi]
  · intro h
    apply isCompact_of_finite_subfamily_closed
    intro ι f hf he
    obtain ⟨F, hF, heF⟩ := h (range f) (by rintro S ⟨i, rfl⟩; exact (hC _).1 (hf i))
      (by simpa [sInter_range] using he)
    let pick : F → ι := fun S => Classical.choose (hF S.property)
    have hp (S : F) : f (pick S) = S := Classical.choose_spec (hF S.property)
    refine ⟨Finset.univ.image pick, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxF : x ∈ A ∩ ⋂₀ (↑F : Set (Set X)) := by
      refine ⟨hx.1, ?_⟩
      intro S hS
      have hi : pick ⟨S, hS⟩ ∈ Finset.univ.image pick := Finset.mem_image.mpr
        ⟨⟨S, hS⟩, Finset.mem_univ _, rfl⟩
      simpa only [hp] using mem_iInter₂.mp hx.2 (pick ⟨S, hS⟩) hi
    rw [heF] at hxF
    exact hxF

theorem characterize (X : Type*) (K : Set (Set X)) (hK : univ ∈ K) :
    (∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
      ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    letI := t
    have hc : IsCompact (univ : Set X) := (ht _).2 hK
    refine ⟨{S | IsClosed S}, ?_, ?_, ?_⟩
    · intro S hS
      exact (ht _).1 (by simpa using hc.inter_right hS)
    · exact ⟨isClosed_empty, isClosed_univ,
        fun U hU V hV => hU.union hV, fun D hD => isClosed_sInter fun S hS => hD hS⟩
    · intro A
      exact (ht A).symm.trans (compact_iff_witness _ (fun _ => Iff.rfl) A)
  · rintro ⟨C, _, hC, hA⟩
    let t := TopologicalSpace.ofClosed C hC.1 hC.2.2.2 hC.2.2.1
    letI := t
    have ht (S : Set X) : IsClosed S ↔ S ∈ C := by
      rw [← isOpen_compl_iff]
      change Sᶜᶜ ∈ C ↔ S ∈ C
      simp
    exact ⟨t, fun A => (compact_iff_witness C ht A).trans (hA A).symm⟩

theorem hereditary (X : Type*) (t : TopologicalSpace X)
    (hX : @IsCompact X t univ)
    (h : ∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) :
    ∀ A : Set X, @IsCompact X t A := by
  classical
  letI := t
  intro A
  by_cases he : A = ∅
  · rw [he]; exact isCompact_empty
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
  apply isCompact_of_finite_subcover
  intro ι U hU hcover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  have hc : IsCompact (U i)ᶜ := by simpa using hX.inter_right (hU i).isClosed_compl
  have hne : (U i)ᶜ ≠ univ := by
    intro heq
    have : x ∈ (U i)ᶜ := heq.symm ▸ mem_univ x
    exact this hi
  have hf : (U i)ᶜ.Finite := (h _ hc).resolve_right hne
  obtain ⟨F, hF⟩ := (hf.subset (show A \ U i ⊆ (U i)ᶜ from fun _ h => h.2)).isCompact
    |>.elim_finite_subcover U hU (fun y hy => hcover hy.1)
  refine ⟨insert i F, ?_⟩
  intro y hy
  by_cases hyi : y ∈ U i
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hyi⟩
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hF ⟨hy, hyi⟩)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hyj⟩

theorem no_nat : ¬ ∃ t : TopologicalSpace ℕ,
    ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ := by
  rintro ⟨t, ht⟩
  have hX := (ht univ).2 (Or.inr rfl)
  have h := hereditary ℕ t hX (fun A hA => (ht A).1 hA) (Ioi 0)
  rcases (ht _).1 h with hf | he
  · exact (Ioi_infinite (0 : ℕ)) hf
  · have : (0 : ℕ) ∈ Ioi 0 := he.symm ▸ mem_univ 0
    exact (lt_irrefl 0) this

def excluded {X : Type*} (t : TopologicalSpace X) : TopologicalSpace (Option X) where
  IsOpen U := U = univ ∨ (none ∉ U ∧ @IsOpen X t (Option.some ⁻¹' U))
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hnU, hU⟩
    · simpa using hV
    rcases hV with rfl | ⟨hnV, hV⟩
    · simpa using (Or.inr ⟨hnU, hU⟩ : U = univ ∨ _)
    exact Or.inr ⟨fun h => hnU h.1, by simpa using hU.inter hV⟩
  isOpen_sUnion S hS := by
    classical
    by_cases h : ∃ U ∈ S, U = univ
    · obtain ⟨U, hU, rfl⟩ := h
      exact Or.inl (eq_univ_of_forall (fun x => mem_sUnion.mpr ⟨univ, hU, mem_univ x⟩))
    · have h' : ∀ U ∈ S, none ∉ U ∧ @IsOpen X t (Option.some ⁻¹' U) := by
        intro U hU
        exact (hS U hU).resolve_left (fun he => h ⟨U, hU, he⟩)
      refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨U, hU, hn⟩
        exact (h' U hU).1 hn
      · rw [preimage_sUnion]
        exact isOpen_biUnion (fun U hU => (h' U hU).2)

theorem excluded_open {X : Type*} (t : TopologicalSpace X) (U : Set (Option X)) :
    @IsOpen (Option X) (excluded t) U ↔
      U = univ ∨ (none ∉ U ∧ @IsOpen X t (Option.some ⁻¹' U)) := Iff.rfl

theorem excluded_image_open {X : Type*} (t : TopologicalSpace X) (U : Set X)
    (hU : @IsOpen X t U) : @IsOpen (Option X) (excluded t) (Option.some '' U) := by
  apply Or.inr
  exact ⟨by simp, by simpa [Set.preimage_image_eq _ (Option.some_injective X)] using hU⟩

theorem excluded_compact {X : Type*} (t : TopologicalSpace X) (A : Set (Option X)) :
    @IsCompact (Option X) (excluded t) A ↔
      none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A) := by
  classical
  letI := t
  letI : TopologicalSpace (Option X) := excluded t
  constructor
  · intro h
    by_cases hn : none ∈ A
    · exact Or.inl hn
    right
    apply isCompact_of_finite_subcover
    intro ι U hU hcover
    have hc : A ⊆ ⋃ i, Option.some '' U i := by
      intro y hy
      cases y with
      | none => exact (hn hy).elim
      | some x =>
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
        exact mem_iUnion.mpr ⟨i, x, hi, rfl⟩
    obtain ⟨F, hF⟩ := h.elim_finite_subcover (fun i => Option.some '' U i)
      (fun i => excluded_image_open t _ (hU i)) hc
    refine ⟨F, ?_⟩
    intro x hx
    obtain ⟨i, hi, ⟨y, hy, hxy⟩⟩ := mem_iUnion₂.mp (hF hx)
    cases Option.some.inj hxy
    exact mem_iUnion₂.mpr ⟨i, hi, hy⟩
  · intro h
    apply @isCompact_of_finite_subcover (Option X) (excluded t) A
    intro ι U hU hcover
    by_cases hu : ∃ i, U i = univ
    · obtain ⟨i, hi⟩ := hu
      exact ⟨{i}, by simp [hi]⟩
    have hU' : ∀ i, none ∉ U i ∧ IsOpen (Option.some ⁻¹' U i) :=
      fun i => (hU i).resolve_left (fun hi => hu ⟨i, hi⟩)
    rcases h with hn | hc
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hn)
      exact ((hU' i).1 hi).elim
    · obtain ⟨F, hF⟩ := hc.elim_finite_subcover (fun i => Option.some ⁻¹' U i)
        (fun i => (hU' i).2) (fun x hx => by simpa using hcover hx)
      refine ⟨F, ?_⟩
      intro y hy
      cases y with
      | none =>
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
        exact ((hU' i).1 hi).elim
      | some x => simpa using hF hy

end D8CompactFamilies

theorem OMA.solution : type_of% @OMA.S_mo_348817.main := by
  exact ⟨D8CompactFamilies.characterize, D8CompactFamilies.hereditary,
    D8CompactFamilies.no_nat, fun X t => ⟨D8CompactFamilies.excluded t,
      D8CompactFamilies.excluded_compact t⟩⟩
