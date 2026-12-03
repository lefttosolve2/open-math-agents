import OMAStatements.S_mo_54348
import Mathlib

namespace OMA.X_mo_54348

open Set Topology

variable {X : Type} [TopologicalSpace X]

def rel (F : Set X) (x y : X) : Prop := x = y ∨ (x ∈ F ∧ y ∈ F)

def setoidF (F : Set X) : Setoid X where
  r := rel F
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (h | ⟨hx, hy⟩) (h' | ⟨hy', hz⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨hy', hz⟩
      · subst h'; exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

abbrev QF (F : Set X) := Quotient (setoidF F)

def mkF (F : Set X) : X → QF F := Quotient.mk (setoidF F)

lemma mkF_eq {F : Set X} {x y : X} : mkF F x = mkF F y ↔ rel F x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma mkF_quot (F : Set X) : IsQuotientMap (mkF F) := isQuotientMap_quot_mk

lemma mkF_surj (F : Set X) : Function.Surjective (mkF F) :=
  fun c => Quotient.inductionOn c fun x => ⟨x, rfl⟩

/-- Saturated sets: a set containing `F` or disjoint from it. -/
lemma pre_image {F : Set X} (U : Set X) (hU : F ⊆ U ∨ Disjoint U F) :
    mkF F ⁻¹' (mkF F '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases mkF_eq.1 hxy with h | ⟨hyF, hxF⟩
    · rwa [← h]
    · rcases hU with hU | hU
      · exact hU hxF
      · exact absurd hyF (Set.disjoint_left.1 hU hy)
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma open_image {F : Set X} {U : Set X} (hUo : IsOpen U) (hU : F ⊆ U ∨ Disjoint U F) :
    IsOpen (mkF F '' U) := by
  rw [← (mkF_quot F).isOpen_preimage, pre_image U hU]
  exact hUo

instance t1 [T1Space X] (F : Set X) [hF : Fact (IsClosed F)] : T1Space (QF F) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨x, rfl⟩ := mkF_surj F c
  rw [← (mkF_quot F).isClosed_preimage]
  by_cases hx : x ∈ F
  · have : mkF F ⁻¹' {mkF F x} = F := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mkF_eq, rel]
      constructor
      · rintro (h | ⟨hy, _⟩)
        · rw [h]; exact hx
        · exact hy
      · intro hy; exact Or.inr ⟨hy, hx⟩
    rw [this]; exact hF.out
  · have : mkF F ⁻¹' {mkF F x} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mkF_eq, rel]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact h
        · exact absurd h hx
      · intro h; exact Or.inl h
    rw [this]; exact isClosed_singleton

lemma sat_shrink {F A : Set X} (hA : mkF F ⁻¹' (mkF F '' A) = A) (U : Set X) (hU : A ⊆ U)
    (hF : IsClosed F) :
    ∃ U' : Set X, IsOpen U → (IsOpen U' ∧ A ⊆ U' ∧ U' ⊆ U ∧ (F ⊆ U' ∨ Disjoint U' F)) := by
  by_cases hFA : F ⊆ A
  · exact ⟨U, fun hUo => ⟨hUo, hU, subset_rfl, Or.inl (hFA.trans hU)⟩⟩
  · refine ⟨U \ F, fun hUo => ⟨hUo.sdiff hF, ?_, sdiff_subset, Or.inr disjoint_sdiff_left⟩⟩
    intro x hx
    refine ⟨hU hx, fun hxF => hFA fun y hy => ?_⟩
    rw [← hA]
    exact ⟨x, hx, mkF_eq.2 (Or.inr ⟨hxF, hy⟩)⟩

instance normal [NormalSpace X] (F : Set X) [hF : Fact (IsClosed F)] : NormalSpace (QF F) := by
  refine ⟨fun s t hs ht hst => ?_⟩
  let A := mkF F ⁻¹' s
  let B := mkF F ⁻¹' t
  have hAc : IsClosed A := hs.preimage (mkF_quot F).continuous
  have hBc : IsClosed B := ht.preimage (mkF_quot F).continuous
  have hAB : Disjoint A B := hst.preimage _
  obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation hAc hBc hAB
  have hA : mkF F ⁻¹' (mkF F '' A) = A := by
    rw [Set.image_preimage_eq _ (mkF_surj F)]
  have hB : mkF F ⁻¹' (mkF F '' B) = B := by
    rw [Set.image_preimage_eq _ (mkF_surj F)]
  obtain ⟨U', hU'⟩ := sat_shrink hA U hAU hF.out
  obtain ⟨V', hV'⟩ := sat_shrink hB V hBV hF.out
  obtain ⟨hU'o, hAU', hU'U, hU'F⟩ := hU' hUo
  obtain ⟨hV'o, hBV', hV'V, hV'F⟩ := hV' hVo
  refine ⟨mkF F '' U', mkF F '' V', open_image hU'o hU'F, open_image hV'o hV'F, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, rfl⟩ := mkF_surj F c
    exact ⟨x, hAU' hc, rfl⟩
  · intro c hc
    obtain ⟨x, rfl⟩ := mkF_surj F c
    exact ⟨x, hBV' hc, rfl⟩
  · rw [Set.disjoint_left]
    rintro c ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hy' : x ∈ mkF F ⁻¹' (mkF F '' V') := ⟨y, hy, hxy⟩
    rw [pre_image V' hV'F] at hy'
    exact Set.disjoint_left.1 hUV (hU'U hx) (hV'V hy')

end OMA.X_mo_54348

open OMA.X_mo_54348 Set in
theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  classical
  intro X _ _ hnc
  rw [isCompact_iff_finite_subcover] at hnc
  push Not at hnc
  obtain ⟨ι, U, hUo, hcov, hfin⟩ := hnc
  have hF : ∀ i, Fact (IsClosed (U i)ᶜ) := fun i => ⟨(hUo i).isClosed_compl⟩
  refine ⟨ι, fun i => QF (U i)ᶜ, fun i => inferInstance, fun i => ⟨⟩, fun i => mkF (U i)ᶜ,
    fun i => mkF_quot _, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ x))
    have := mkF_eq.1 (congrFun hxy i)
    rcases this with h | ⟨hx, _⟩
    · exact h
    · exact absurd hi hx
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ x))
    refine ⟨i, U i, hUo i, hi, fun a ha b hb hab => ?_⟩
    rcases mkF_eq.1 hab with h | ⟨h, _⟩
    · exact h
    · exact absurd ha h
  · intro s hinj
    obtain ⟨p, -, hp⟩ := not_subset.1 (hfin s)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (mem_univ p))
    obtain ⟨p', -, hp'⟩ := not_subset.1 (hfin (insert j s))
    have hne : p ≠ p' := by
      rintro rfl
      exact hp' (mem_biUnion (Finset.mem_insert_self j s) hj)
    apply hne
    apply hinj
    funext i
    apply mkF_eq.2
    refine Or.inr ⟨fun h => hp (mem_biUnion i.2 h), fun h => hp' ?_⟩
    exact mem_biUnion (Finset.mem_insert_of_mem i.2) h
