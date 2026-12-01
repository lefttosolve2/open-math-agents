import OMAStatements.S_mo_19750
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_19750

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ hCount hMeas hSing μ hμ Y π hY
  let Z := fun n x => π (Y n x)
  have hblock : ∀ (s n : ℕ) (w : Fin n → S),
      MeasurableSet (blockEvent Y s w) := by
    intro s n w
    show MeasurableSet {x | ∀ i : Fin n, Y (s + i.val) x = w i}
    rw [show {x | ∀ i : Fin n, Y (s + i.val) x = w i} =
        ⋂ i : Fin n, Y (s + i.val) ⁻¹' ({w i} : Set S) by
      ext x
      simp]
    exact MeasurableSet.iInter (fun i =>
      hY (s + i.val) (measurableSet_singleton (w i)))
  have hdisj : ∀ (s n : ℕ) (w : Fin n → T),
      Pairwise (Function.onFun Disjoint
        (fun v : {v : Fin n → S // ∀ i, π (v i) = w i} =>
          blockEvent Y s v.val)) := by
    intro s n w v u hvu
    apply Set.disjoint_left.2
    intro x hxv hxu
    apply hvu
    apply Subtype.ext
    funext i
    exact (hxv i).symm.trans (hxu i)
  have hunion : ∀ (s n : ℕ) (w : Fin n → T),
      blockEvent Z s w =
        ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockEvent Y s v.val := by
    intro s n w
    ext x
    constructor
    · intro hx
      let v : Fin n → S := fun i => Y (s + i.val) x
      have hv : ∀ i, π (v i) = w i := by
        intro i
        exact hx i
      refine Set.mem_iUnion.2 ⟨⟨v, hv⟩, ?_⟩
      intro i
      rfl
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨v, hv⟩
      intro i
      exact (congrArg π (hv i)).trans (v.property i)
  have hprob : ∀ (s n : ℕ) (w : Fin n → T),
      blockProb μ Z s w = liftedProb μ Y π s w := by
    intro s n w
    rw [blockProb, hunion s n w]
    rw [measure_iUnion (hdisj s n w) (fun v => hblock s n v.val)]
    rfl
  constructor
  · exact hprob
  · change isMarkov μ Z ↔ _
    constructor
    · intro hm s n w z
      simpa only [hprob] using hm s n w z
    · intro hm s n w z
      simpa only [hprob] using hm s n w z
