import OMAStatements.S_mo_348817
import Mathlib

namespace OMA.S_mo_348817

open Set

private lemma closedCore_of_top {X : Type*} (t : TopologicalSpace X) :
    ClosedCore {F : Set X | @IsClosed X t F} := by
  let _ := t
  exact ⟨isClosed_empty, isClosed_univ, fun _ hU _ hV => hU.union hV, fun _ hD => isClosed_sInter hD⟩

private lemma isCompact_iff_finiteWitness {X : Type*} (t : TopologicalSpace X) (A : Set X) :
    @IsCompact X t A ↔ FiniteWitness {F : Set X | @IsClosed X t F} A := by
  let _ := t
  constructor
  · intro hA D hD hEmpty
    have hcov : A ⊆ ⋃ U : D, (U : Set X)ᶜ := by
      intro x hx
      by_contra h
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at h
      have hxD : x ∈ ⋂₀ D := fun s hs => h ⟨s, hs⟩
      have : x ∈ A ∩ ⋂₀ D := ⟨hx, hxD⟩
      rw [hEmpty] at this
      exact this
    have hopen : ∀ U : D, IsOpen (U : Set X)ᶜ := fun U => (hD U.2).isOpen_compl
    obtain ⟨G, hG⟩ := hA.elim_finite_subcover (fun U : D => (U : Set X)ᶜ) hopen hcov
    refine ⟨G.image Subtype.val, ?_, ?_⟩
    · intro s hs
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hs
      rcases hs with ⟨u, _, rfl⟩
      exact u.2
    · ext x
      simp only [mem_inter_iff, mem_sInter, Finset.mem_coe, Finset.mem_image,
        mem_empty_iff_false, iff_false, not_and]
      intro hx hAll
      have hxG := hG hx
      simp only [mem_iUnion, mem_compl_iff] at hxG
      rcases hxG with ⟨u, huG, hxu⟩
      exact hxu (hAll u.1 ⟨u, huG, rfl⟩)
  · intro hFW
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    let D : Set (Set X) := range (fun i => (U i)ᶜ)
    have hD : D ⊆ {F : Set X | IsClosed F} := by
      rintro _ ⟨i, rfl⟩
      exact (hU i).isClosed_compl
    have hEmpty : A ∩ ⋂₀ D = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_sInter, mem_empty_iff_false, iff_false, not_and]
      intro hx hAll
      have hxU := hcov hx
      simp only [mem_iUnion] at hxU
      rcases hxU with ⟨i, hxi⟩
      exact hAll (U i)ᶜ ⟨i, rfl⟩ hxi
    obtain ⟨F, hFD, hFE⟩ := hFW D hD hEmpty
    classical
    let pick : {s // s ∈ F} → ι := fun s => Classical.choose (hFD s.2)
    have hpick : ∀ s : {s // s ∈ F}, (U (pick s))ᶜ = s.1 := fun s =>
      Classical.choose_spec (hFD s.2)
    refine ⟨F.attach.image pick, ?_⟩
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      not_exists] at hnot
    have hxF : x ∈ ⋂₀ (↑F : Set (Set X)) := by
      intro s hs
      have := hnot (pick ⟨s, hs⟩) ⟨s, hs, rfl⟩
      have hEq : (U (pick ⟨s, hs⟩))ᶜ = s := hpick ⟨s, hs⟩
      rw [← hEq]
      exact this
    have : x ∈ A ∩ ⋂₀ (↑F : Set (Set X)) := ⟨hx, hxF⟩
    rw [hFE] at this
    exact this

private def topOfClosedCore {X : Type*} {C : Set (Set X)} (hC : ClosedCore C) :
    TopologicalSpace X where
  IsOpen U := Uᶜ ∈ C
  isOpen_univ := by simpa using hC.1
  isOpen_inter s t hs ht := by
    rw [compl_inter]
    exact hC.2.2.1 _ hs _ ht
  isOpen_sUnion S hS := by
    rw [compl_sUnion]
    apply hC.2.2.2
    rintro _ ⟨u, hu, rfl⟩
    exact hS u hu

private lemma isClosed_topOfClosedCore {X : Type*} {C : Set (Set X)} (hC : ClosedCore C)
    (F : Set X) : @IsClosed X (topOfClosedCore hC) F ↔ F ∈ C := by
  let _ := topOfClosedCore hC
  rw [← isOpen_compl_iff]
  change Fᶜᶜ ∈ C ↔ F ∈ C
  rw [compl_compl]

private lemma part1 : ∀ (X : Type*) (K : Set (Set X)), univ ∈ K →
    ((∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
      ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A) := by
  intro X K huniv
  constructor
  · rintro ⟨t, ht⟩
    let _ := t
    have hU : IsCompact (univ : Set X) := (ht univ).mpr huniv
    refine ⟨{F : Set X | IsClosed F}, ?_, closedCore_of_top t, ?_⟩
    · intro F hF
      exact (ht F).mp (hU.of_isClosed_subset hF (subset_univ F))
    · intro A
      rw [← ht A]
      exact isCompact_iff_finiteWitness t A
  · rintro ⟨C, _, hC, hFW⟩
    refine ⟨topOfClosedCore hC, fun A => ?_⟩
    rw [isCompact_iff_finiteWitness (topOfClosedCore hC) A]
    have hEq : {F : Set X | @IsClosed X (topOfClosedCore hC) F} = C := by
      ext F; exact isClosed_topOfClosedCore hC F
    rw [hEq, hFW A]

private lemma part2 : ∀ (X : Type*) (t : TopologicalSpace X),
    @IsCompact X t univ →
    (∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) →
    ∀ A : Set X, @IsCompact X t A := by
  intro X t hU hK A
  let _ := t
  rw [isCompact_iff_finiteWitness t A]
  intro D hD hEmpty
  by_cases hAllUniv : ∀ F ∈ D, F = univ
  · refine ⟨∅, by simp, ?_⟩
    have hsI : ⋂₀ D = univ := by
      ext x; simp only [mem_sInter, mem_univ, iff_true]
      intro F hF; rw [hAllUniv F hF]; trivial
    rw [hsI, inter_univ] at hEmpty
    simp [hEmpty]
  · push Not at hAllUniv
    rcases hAllUniv with ⟨F₀, hF₀D, hF₀ne⟩
    have hF₀comp : IsCompact F₀ := hU.of_isClosed_subset (hD hF₀D) (subset_univ F₀)
    have hF₀fin : F₀.Finite := (hK F₀ hF₀comp).resolve_right hF₀ne
    have hAFfin : (A ∩ F₀).Finite := hF₀fin.subset inter_subset_right
    classical
    have hex : ∀ x : (A ∩ F₀ : Set X), ∃ F ∈ D, x.1 ∉ F := by
      intro x
      by_contra h
      push Not at h
      have hxI : x.1 ∈ ⋂₀ D := fun F hF => h F hF
      have : x.1 ∈ A ∩ ⋂₀ D := ⟨x.2.1, hxI⟩
      rw [hEmpty] at this
      exact this
    let pick : (A ∩ F₀ : Set X) → Set X := fun x => Classical.choose (hex x)
    have hpickD : ∀ x, pick x ∈ D := fun x => (Classical.choose_spec (hex x)).1
    have hpickNot : ∀ x, x.1 ∉ pick x := fun x => (Classical.choose_spec (hex x)).2
    let S : Finset (Set X) := insert F₀ (hAFfin.toFinset.attach.image (fun x =>
      pick ⟨x.1, (hAFfin.mem_toFinset).mp x.2⟩))
    refine ⟨S, ?_, ?_⟩
    · intro F hF
      simp only [S, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
        Finset.mem_coe, Finset.mem_attach, true_and] at hF
      rcases hF with rfl | ⟨x, rfl⟩
      · exact hF₀D
      · exact hpickD _
    · ext x
      simp only [mem_inter_iff, mem_sInter, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
      intro hxA hAll
      have hxF₀ : x ∈ F₀ := hAll F₀ (Finset.mem_insert_self F₀ _)
      have hxAF : x ∈ A ∩ F₀ := ⟨hxA, hxF₀⟩
      have hxMem : x ∈ hAFfin.toFinset := (hAFfin.mem_toFinset).mpr hxAF
      have hpickMem : pick ⟨x, hxAF⟩ ∈ S := by
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        exact ⟨⟨x, hxMem⟩, Finset.mem_attach _ _, rfl⟩
      exact hpickNot ⟨x, hxAF⟩ (hAll _ hpickMem)

private lemma part3 :
    ¬ ∃ t : TopologicalSpace ℕ, ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ := by
  rintro ⟨t, ht⟩
  have hU : @IsCompact ℕ t univ := (ht univ).mpr (Or.inr rfl)
  have hAll := part2 ℕ t hU (fun A hA => (ht A).mp hA)
  let E : Set ℕ := {n : ℕ | Even n}
  have hE : E.Finite ∨ E = univ := (ht E).mp (hAll E)
  rcases hE with hfin | huniv
  · have hinf : E.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
        (fun a b (h : 2 * a = 2 * b) => by omega) (fun n => ⟨n, by omega⟩)
    exact hinf hfin
  · have h1 : (1 : ℕ) ∈ E := by rw [huniv]; trivial
    rcases h1 with ⟨k, hk⟩
    omega

private def optionTop {X : Type*} (t : TopologicalSpace X) : TopologicalSpace (Option X) where
  IsOpen U := U = univ ∨ (none ∉ U ∧ @IsOpen X t (Option.some ⁻¹' U))
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    let _ := t
    rcases hU with rfl | ⟨hUn, hUo⟩
    · simpa using hV
    · rcases hV with rfl | ⟨hVn, hVo⟩
      · simpa using Or.inr ⟨hUn, hUo⟩
      · right
        exact ⟨fun h => hUn h.1, hUo.inter hVo⟩
  isOpen_sUnion S hS := by
    let _ := t
    by_cases hU : ∃ U ∈ S, U = univ
    · left
      rcases hU with ⟨U, hUS, rfl⟩
      ext x; simp only [mem_sUnion, mem_univ, iff_true]
      exact ⟨univ, hUS, trivial⟩
    · right
      push Not at hU
      constructor
      · rintro ⟨V, hVS, hnone⟩
        rcases hS V hVS with rfl | ⟨hVn, _⟩
        · exact hU univ hVS rfl
        · exact hVn hnone
      · rw [preimage_sUnion]
        apply isOpen_biUnion
        intro V hVS
        rcases hS V hVS with rfl | ⟨_, hVo⟩
        · exact absurd rfl (hU univ hVS)
        · exact hVo

private lemma part4 : ∀ (X : Type*) (t : TopologicalSpace X),
    ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A) := by
  intro X t
  refine ⟨optionTop t, fun A => ?_⟩
  let _ := optionTop t
  constructor
  · intro hA
    by_cases hnone : none ∈ A
    · exact Or.inl hnone
    · right
      rw [@isCompact_iff_finite_subcover X t]
      intro ι V hV hcov
      let U : ι → Set (Option X) := fun i => Option.some '' V i
      have hUopen : ∀ i, IsOpen (U i) := by
        intro i
        right
        refine ⟨?_, ?_⟩
        · rintro ⟨x, _, hx⟩; exact Option.some_ne_none x hx
        · have : Option.some ⁻¹' (Option.some '' V i) = V i :=
            preimage_image_eq _ (Option.some_injective X)
          rw [this]
          exact hV i
      have hUcov : A ⊆ ⋃ i, U i := by
        intro y hy
        cases y with
        | none => exact absurd hy hnone
        | some x =>
          have hx : x ∈ ⋃ i, V i := hcov hy
          simp only [mem_iUnion] at hx ⊢
          rcases hx with ⟨i, hxi⟩
          exact ⟨i, x, hxi, rfl⟩
      obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hUopen hUcov
      refine ⟨s, ?_⟩
      intro x hx
      have hxs := hs hx
      simp only [mem_iUnion] at hxs ⊢
      rcases hxs with ⟨i, his, y, hyV, hyx⟩
      exact ⟨i, his, Option.some.inj hyx ▸ hyV⟩
  · intro h
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    rcases h with hnone | hcomp
    · have hmem := hcov hnone
      simp only [mem_iUnion] at hmem
      rcases hmem with ⟨i, hi⟩
      rcases hU i with hUi | ⟨hni, _⟩
      · refine ⟨{i}, ?_⟩
        intro y _
        simp [hUi]
      · exact absurd hi hni
    · by_cases hex : ∃ i, U i = univ
      · rcases hex with ⟨i, hi⟩
        refine ⟨{i}, ?_⟩
        intro y _
        simp [hi]
      · push Not at hex
        have hVopen : ∀ i, @IsOpen X t (Option.some ⁻¹' U i) := by
          intro i
          rcases hU i with hi | ⟨_, hUo⟩
          · exact absurd hi (hex i)
          · exact hUo
        have hVcov : Option.some ⁻¹' A ⊆ ⋃ i, Option.some ⁻¹' U i := by
          intro x hx
          have := hcov hx
          simpa using this
        obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun i => Option.some ⁻¹' U i) hVopen hVcov
        refine ⟨s, ?_⟩
        intro y hy
        cases y with
        | none =>
          have hmem := hcov hy
          simp only [mem_iUnion] at hmem
          rcases hmem with ⟨i, hi⟩
          rcases hU i with hUi | ⟨hni, _⟩
          · exact absurd hUi (hex i)
          · exact absurd hi hni
        | some x =>
          have := hs hy
          simpa using this

private theorem w_main : type_of% @OMA.S_mo_348817.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_mo_348817

theorem OMA.solution : type_of% @OMA.S_mo_348817.main := OMA.S_mo_348817.w_main
