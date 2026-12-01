import OMAStatements.S_mo_19750

-- Problem: mo-19750
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_19750.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory OMA.S_mo_19750

namespace MO19750

theorem measurable_blockEvent {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Y : ℕ → Ω → S} (hY : ∀ t, Measurable (Y t))
    (s : ℕ) {n : ℕ} (v : Fin n → S) : MeasurableSet (blockEvent Y s v) := by
  have heq : blockEvent Y s v = ⋂ i : Fin n, Y (s + i.val) ⁻¹' ({v i} : Set S) := by
    ext x
    simp only [blockEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i => (hY (s + i.val)) (measurableSet_singleton (v i))

theorem blockProb_eq_liftedProb {Ω S T : Type} [MeasurableSpace Ω] [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ : Measure Ω)
    (Y : ℕ → Ω → S) (π : S → T) (hY : ∀ t, Measurable (Y t))
    (s : ℕ) {n : ℕ} (w : Fin n → T) :
    blockProb μ (fun t x => π (Y t x)) s w = liftedProb μ Y π s w := by
  classical
  let L := {v : Fin n → S // ∀ i, π (v i) = w i}
  let E : L → Set Ω := fun v => blockEvent Y s v.val
  have hunion : blockEvent (fun t x => π (Y t x)) s w = ⋃ v, E v := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨fun i => Y (s + i.val) x, hx⟩, fun _ => rfl⟩
    · intro hx
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
      exact fun i => (congrArg π (hv i)).trans (v.property i)
  have hdisj : Pairwise (fun a b => Disjoint (E a) (E b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact hab (Subtype.ext (funext fun i => (hxa i).symm.trans (hxb i)))
  calc
    blockProb μ (fun t x => π (Y t x)) s w = μ (⋃ v, E v) :=
      congrArg (fun A : Set Ω => μ A) hunion
    _ = ∑' v, μ (E v) := measure_iUnion hdisj (fun v => measurable_blockEvent hY s v.val)
    _ = liftedProb μ Y π s w := rfl

end MO19750

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  dsimp only
  have h (s n : ℕ) (w : Fin n → T) :
      blockProb μ (fun t x => π (Y t x)) s w = liftedProb μ Y π s w :=
    MO19750.blockProb_eq_liftedProb μ Y π hY s w
  exact ⟨h, by simp only [isMarkov, h]⟩
