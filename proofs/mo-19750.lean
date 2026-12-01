import OMAStatements.S_mo_19750
import Mathlib

open MeasureTheory OMA.S_mo_19750

theorem OMA.Aux_mo_19750.lift {Ω S T : Type} [MeasurableSpace Ω] [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Ω) (Y : ℕ → Ω → S) (π : S → T)
    (hY : ∀ n, Measurable (Y n)) (s n : ℕ) (w : Fin n → T) :
    blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
  unfold blockProb liftedProb
  have hset : blockEvent (fun n x => π (Y n x)) s w =
      ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockEvent Y s v.val := by
    ext x
    simp only [blockEvent, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨fun i => Y (s + i.val) x, fun i => h i⟩, fun i => rfl⟩
    · rintro ⟨⟨v, hv⟩, h⟩ i
      rw [h i]; exact hv i
  have hmeas : ∀ v : Fin n → S, MeasurableSet (blockEvent Y s v) := by
    intro v
    have : blockEvent Y s v = ⋂ i : Fin n, Y (s + i.val) ⁻¹' {v i} := by
      ext x; simp [blockEvent]
    rw [this]
    exact MeasurableSet.iInter fun i => hY _ (measurableSet_singleton _)
  rw [hset, measure_iUnion]
  · rfl
  · intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    apply hab
    apply Subtype.ext
    funext i
    rw [← hxa i, ← hxb i]
  · exact fun v => hmeas v.val

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY Z
  have h1 := fun s n w => OMA.Aux_mo_19750.lift μ Y π hY s n w
  refine ⟨h1, ?_⟩
  unfold isMarkov
  simp only [Z, h1]
