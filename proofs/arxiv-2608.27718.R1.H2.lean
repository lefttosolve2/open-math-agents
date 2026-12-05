import OMAReductions.R_arxiv_2608_27718_R1

-- Step arxiv-2608.27718.R1.H2: hypothesis H2 of reduction arxiv-2608.27718.R1
-- Credit: @green-notes

open OMA.S_arxiv_2608_27718

theorem OMA.solution : OMA.R_arxiv_2608_27718_R1.H2 := by
  intro n S hS
  classical
  have rep_spec (K : {K : ConjClasses (SymmetricGroup n) // ZeroFree K}) :
      ∃ σ : SymmetricGroup n, ConjClasses.mk σ = K.1 ∧
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S := by
    obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep K.1
    have hzf : ZeroFree (ConjClasses.mk σ) := hσ.symm ▸ K.2
    exact ⟨σ, hσ, hS σ hzf⟩
  let rep (K : {K : ConjClasses (SymmetricGroup n) // ZeroFree K}) : SymmetricGroup n :=
    Classical.choose (rep_spec K)
  have hrep (K : {K : ConjClasses (SymmetricGroup n) // ZeroFree K}) :=
    Classical.choose_spec (rep_spec K)
  let f : {K : ConjClasses (SymmetricGroup n) // ZeroFree K} → S :=
    fun K => ⟨((rep K).cycleType.count 2, (rep K).cycleType.count 3), (hrep K).2.2⟩
  have hf : Function.Injective f := by
    intro K₁ K₂ hEq
    have hpair : ((rep K₁).cycleType.count 2, (rep K₁).cycleType.count 3) =
        ((rep K₂).cycleType.count 2, (rep K₂).cycleType.count 3) :=
      congrArg Subtype.val hEq
    have h2 : (rep K₁).cycleType.count 2 = (rep K₂).cycleType.count 2 := congrArg Prod.fst hpair
    have h3 : (rep K₁).cycleType.count 3 = (rep K₂).cycleType.count 3 := congrArg Prod.snd hpair
    have hct : (rep K₁).cycleType = (rep K₂).cycleType := by
      ext m
      by_cases hm2 : m = 2
      · subst hm2; exact h2
      · by_cases hm3 : m = 3
        · subst hm3; exact h3
        · have hm1 : m ∉ (rep K₁).cycleType := fun hm =>
            (hrep K₁).2.1 m hm |>.elim hm2 hm3
          have hm2' : m ∉ (rep K₂).cycleType := fun hm =>
            (hrep K₂).2.1 m hm |>.elim hm2 hm3
          rw [Multiset.count_eq_zero.mpr hm1, Multiset.count_eq_zero.mpr hm2']
    have hconj : IsConj (rep K₁) (rep K₂) := Equiv.Perm.isConj_of_cycleType_eq hct
    have hmk : ConjClasses.mk (rep K₁) = ConjClasses.mk (rep K₂) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr hconj
    exact Subtype.ext ((hrep K₁).1.symm.trans (hmk.trans (hrep K₂).1))
  have hle : zeroFreeCount n ≤ Nat.card S := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hle
