import OMAReductions.R_oeis_a345257_R1

open MeasureTheory OMA.S_oeis_a345257

private lemma measurable_hat_ite (i c : ℕ) :
    Measurable (fun h : Hats => if h i then c else 0) := by
  have hm : Measurable (fun h : Hats => h i) := measurable_pi_apply i
  have hs : MeasurableSet {h : Hats | h i = true} :=
    hm (measurableSet_singleton true)
  exact Measurable.ite hs measurable_const measurable_const

private lemma measurable_blockCode (b : ℕ) :
    Measurable (fun h : Hats => blockCode h b) := by
  unfold blockCode
  exact ((measurable_hat_ite (3 * b) 1).add (measurable_hat_ite (3 * b + 1) 2)).add
    (measurable_hat_ite (3 * b + 2) 4)

private lemma measurableSet_mixedBlock (b : ℕ) :
    MeasurableSet {h : Hats | mixedBlock h b} := by
  have h0 : MeasurableSet {h : Hats | blockCode h b ≠ 0} :=
    ((measurable_blockCode b) (measurableSet_singleton 0)).compl
  have h7 : MeasurableSet {h : Hats | blockCode h b ≠ 7} :=
    ((measurable_blockCode b) (measurableSet_singleton 7)).compl
  exact h0.inter h7

private lemma measurable_val (b : ℕ) :
    Measurable (fun h : Hats => 3 * b + positionInBlock (blockCode h b)) := by
  have hp : Measurable positionInBlock := fun _ _ => MeasurableSet.of_discrete
  exact measurable_const.add (hp.comp (measurable_blockCode b))

theorem OMA.solution : OMA.R_oeis_a345257_R1.H1 := by
  intro s hs
  let firstAt : ℕ → Set Hats := fun b =>
    {h : Hats | mixedBlock h b} ∩ ⋂ j : Fin b, {h : Hats | mixedBlock h j.1}ᶜ
  let noneMixed : Set Hats := ⋂ b : ℕ, {h : Hats | mixedBlock h b}ᶜ
  have hfirst : ∀ b, MeasurableSet (firstAt b) := fun b =>
    (measurableSet_mixedBlock b).inter
      (MeasurableSet.iInter fun j => (measurableSet_mixedBlock j.1).compl)
  have hnone : MeasurableSet noneMixed :=
    MeasurableSet.iInter fun b => (measurableSet_mixedBlock b).compl
  have hpre : tiefenbruck ⁻¹' s =
      (⋃ b : ℕ, firstAt b ∩ (fun h : Hats => 3 * b + positionInBlock (blockCode h b)) ⁻¹' s) ∪
      (noneMixed ∩ (fun _ : Hats => 0) ⁻¹' s) := by
    classical
    ext h
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, firstAt, noneMixed]
    by_cases hex : ∃ b, mixedBlock h b
    · have hnot : ¬ ∀ b, ¬ mixedBlock h b := fun hn => by
        obtain ⟨b, hb⟩ := hex
        exact hn b hb
      simp only [tiefenbruck, dif_pos hex, hnot, false_and, or_false]
      constructor
      · intro hmem
        refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j => ?_⟩, hmem⟩
        exact Nat.find_min hex j.isLt
      · rintro ⟨b, ⟨hb, hmin⟩, hmem⟩
        have hfind : Nat.find hex = b :=
          (Nat.find_eq_iff hex).mpr ⟨hb, fun j hj => hmin ⟨j, hj⟩⟩
        rw [hfind]
        exact hmem
    · have hall : ∀ b, ¬ mixedBlock h b := fun b hb => hex ⟨b, hb⟩
      simp only [tiefenbruck, dif_neg hex]
      constructor
      · intro h0
        exact Or.inr ⟨hall, h0⟩
      · rintro (⟨b, ⟨hb, _⟩, _⟩ | ⟨_, h0⟩)
        · exact False.elim (hex ⟨b, hb⟩)
        · exact h0
  rw [hpre]
  refine MeasurableSet.union ?_ (hnone.inter (measurable_const hs))
  exact MeasurableSet.iUnion fun b => (hfirst b).inter ((measurable_val b) hs)
