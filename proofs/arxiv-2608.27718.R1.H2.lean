import OMAReductions.R_arxiv_2608_27718_R1

open OMA.S_arxiv_2608_27718

lemma OMA_H2_cycleType_eq_aux {n : ℕ} (g1 g2 : Equiv.Perm (Fin n))
    (a1 : ∀ m ∈ g1.cycleType, m = 2 ∨ m = 3)
    (a2 : ∀ m ∈ g2.cycleType, m = 2 ∨ m = 3)
    (h2 : g1.cycleType.count 2 = g2.cycleType.count 2)
    (h3 : g1.cycleType.count 3 = g2.cycleType.count 3) :
    g1.cycleType = g2.cycleType := by
  refine Multiset.ext' (fun a => ?_)
  by_cases ha2 : a = 2
  · subst ha2
    exact h2
  by_cases ha3 : a = 3
  · subst ha3
    exact h3
  have n1 : a ∉ g1.cycleType := fun hm => by
    rcases a1 a hm with h | h
    · exact ha2 h
    · exact ha3 h
  have n2 : a ∉ g2.cycleType := fun hm => by
    rcases a2 a hm with h | h
    · exact ha2 h
    · exact ha3 h
  rw [Multiset.count_eq_zero_of_notMem n1, Multiset.count_eq_zero_of_notMem n2]

theorem OMA.solution : OMA.R_arxiv_2608_27718_R1.H2 := by
  intro n S hS
  have hrep : ∀ K : ConjClasses (SymmetricGroup n),
      ConjClasses.mk (Classical.choose (ConjClasses.exists_rep K)) = K :=
    fun K => Classical.choose_spec (ConjClasses.exists_rep K)
  have hZ : ∀ K : {K : ConjClasses (SymmetricGroup n) // ZeroFree K},
      ZeroFree (ConjClasses.mk (Classical.choose (ConjClasses.exists_rep K.1))) := by
    intro K
    rw [hrep K.1]
    exact K.2
  let f : {K : ConjClasses (SymmetricGroup n) // ZeroFree K} → S := fun K =>
    ⟨((Classical.choose (ConjClasses.exists_rep K.1)).cycleType.count 2,
      (Classical.choose (ConjClasses.exists_rep K.1)).cycleType.count 3),
      (hS _ (hZ K)).2⟩
  have hf : Function.Injective f := by
    intro K1 K2 h
    have h' := congrArg Subtype.val h
    have h2 : (Classical.choose (ConjClasses.exists_rep K1.1)).cycleType.count 2 =
        (Classical.choose (ConjClasses.exists_rep K2.1)).cycleType.count 2 :=
      congrArg Prod.fst h'
    have h3 : (Classical.choose (ConjClasses.exists_rep K1.1)).cycleType.count 3 =
        (Classical.choose (ConjClasses.exists_rep K2.1)).cycleType.count 3 :=
      congrArg Prod.snd h'
    have hct := OMA_H2_cycleType_eq_aux _ _ (hS _ (hZ K1)).1 (hS _ (hZ K2)).1 h2 h3
    apply Subtype.ext
    calc K1.1 = ConjClasses.mk (Classical.choose (ConjClasses.exists_rep K1.1)) :=
          (hrep K1.1).symm
      _ = ConjClasses.mk (Classical.choose (ConjClasses.exists_rep K2.1)) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
      _ = K2.1 := hrep K2.1
  unfold zeroFreeCount
  exact (Nat.card_le_card_of_injective f hf).trans (Nat.card_eq_finsetCard S).le
