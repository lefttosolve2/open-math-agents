import OMAStatements.S_mo_330153
import Mathlib

universe uY vY

theorem Y_pext {A : Type uY} {o : OMA.S_mo_330153.Ops A} (p q : OMA.S_mo_330153.Point o)
    (h : ∀ a, p.val a ↔ q.val a) : p = q := by
  cases p; cases q
  simp only [OMA.S_mo_330153.Point.mk.injEq]
  funext a
  exact propext (h a)

theorem Y_hz {A : Type uY} (o : OMA.S_mo_330153.Ops A) :
    OMA.S_mo_330153.hat o o.zero = ∅ := by
  ext p; simp only [OMA.S_mo_330153.hat, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact p.zero

theorem Y_hn {A : Type uY} (o : OMA.S_mo_330153.Ops A) (a : A) :
    OMA.S_mo_330153.hat o (o.neg a) = (OMA.S_mo_330153.hat o a)ᶜ := by
  ext p; exact p.neg a

theorem Y_hj {A : Type uY} (o : OMA.S_mo_330153.Ops A) (s : ℕ → A) :
    OMA.S_mo_330153.hat o (o.join s) = ⋃ n, OMA.S_mo_330153.hat o (s n) := by
  ext p; simp only [Set.mem_iUnion]; exact p.join s

theorem Y_meas {A : Type uY} (o : OMA.S_mo_330153.Ops A) (s : Set (OMA.S_mo_330153.Point o)) :
    MeasurableSet s ↔ ∃ a, OMA.S_mo_330153.hat o a = s := by
  constructor
  · intro hs
    let m : MeasurableSpace (OMA.S_mo_330153.Point o) :=
      { MeasurableSet' := fun s => ∃ a, OMA.S_mo_330153.hat o a = s
        measurableSet_empty := ⟨o.zero, Y_hz o⟩
        measurableSet_compl := fun s ⟨a, h⟩ => ⟨o.neg a, by rw [Y_hn, h]⟩
        measurableSet_iUnion := fun f hf => by
          choose a ha using hf
          exact ⟨o.join a, by rw [Y_hj]; simp only [ha]⟩ }
    have hle : MeasurableSpace.generateFrom (Set.range (OMA.S_mo_330153.hat o)) ≤ m :=
      MeasurableSpace.generateFrom_le (by rintro t ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    exact hle s hs
  · rintro ⟨a, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩

theorem Y_part1 (A : Type uY) (o : OMA.S_mo_330153.Ops A) (X : Type vY) [MeasurableSpace X] :
    ∃ e : OMA.S_mo_330153.Rep o X ≃ {f : X → OMA.S_mo_330153.Point o // Measurable f},
      ∀ h x a, ((e h).val x).val a ↔ x ∈ h.val a := by
  let toF : OMA.S_mo_330153.Rep o X → {f : X → OMA.S_mo_330153.Point o // Measurable f} :=
    fun h => ⟨fun x => ⟨fun a => x ∈ h.val a, by simp [h.zero],
      fun a => by rw [h.neg]; rfl, fun s => by rw [h.join]; exact Set.mem_iUnion⟩, by
        apply measurable_generateFrom
        rintro t ⟨a, rfl⟩
        exact h.meas a⟩
  let invF : {f : X → OMA.S_mo_330153.Point o // Measurable f} → OMA.S_mo_330153.Rep o X :=
    fun f => { val := fun a => f.1 ⁻¹' OMA.S_mo_330153.hat o a
               meas := fun a => f.2 ((Y_meas o _).2 ⟨a, rfl⟩)
               zero := by rw [Y_hz]; rfl
               neg := fun a => by rw [Y_hn]; rfl
               join := fun s => by rw [Y_hj, Set.preimage_iUnion] }
  refine ⟨⟨toF, invF, fun h => ?_, fun f => ?_⟩, fun h x a => Iff.rfl⟩
  · cases h; rfl
  · apply Subtype.ext
    funext x
    exact Y_pext _ _ (fun a => Iff.rfl)

theorem Y_part2 (A : Type uY) (o : OMA.S_mo_330153.Ops A) :
    OMA.S_mo_330153.Sober (OMA.S_mo_330153.Point o) := by
  have hm : ∀ a, MeasurableSet (OMA.S_mo_330153.hat o a) := fun a => (Y_meas o _).2 ⟨a, rfl⟩
  constructor
  · intro p q hpq
    apply Y_pext
    intro a
    have := congrArg (fun P => P.val ⟨OMA.S_mo_330153.hat o a, hm a⟩) hpq
    simp only [OMA.S_mo_330153.evalPt] at this
    exact Iff.of_eq this
  · intro P
    let ev : A → OMA.S_mo_330153.Events (OMA.S_mo_330153.Point o) :=
      fun a => ⟨OMA.S_mo_330153.hat o a, hm a⟩
    have e0 : ev o.zero = (OMA.S_mo_330153.eventsOps _).zero := Subtype.ext (Y_hz o)
    have e1 : ∀ a, ev (o.neg a) = (OMA.S_mo_330153.eventsOps _).neg (ev a) :=
      fun a => Subtype.ext (Y_hn o a)
    have e2 : ∀ s, ev (o.join s) = (OMA.S_mo_330153.eventsOps _).join (fun n => ev (s n)) :=
      fun s => Subtype.ext (Y_hj o s)
    let p : OMA.S_mo_330153.Point o :=
      { val := fun a => P.val (ev a)
        zero := by rw [e0]; exact P.zero
        neg := fun a => by rw [e1]; exact P.neg _
        join := fun s => by rw [e2]; exact P.join _ }
    refine ⟨p, ?_⟩
    apply Y_pext
    intro s
    obtain ⟨a, ha⟩ := (Y_meas o s.val).1 s.2
    have : s = ev a := Subtype.ext ha.symm
    subst this
    exact Iff.rfl

theorem Y_part3 (X : Type vY) [MeasurableSpace X] :
    Function.Injective (OMA.S_mo_330153.hat (OMA.S_mo_330153.eventsOps X)) ∧
      (OMA.S_mo_330153.Sober X ↔ ∃ e : X ≃ᵐ OMA.S_mo_330153.Point (OMA.S_mo_330153.eventsOps X),
        ∀ x, e x = OMA.S_mo_330153.evalPt x) := by
  have hm : ∀ s, MeasurableSet (OMA.S_mo_330153.hat (OMA.S_mo_330153.eventsOps X) s) :=
    fun s => (Y_meas _ _).2 ⟨s, rfl⟩
  refine ⟨fun s t hst => ?_, ⟨fun hS => ?_, fun ⟨e, he⟩ => ?_⟩⟩
  · apply Subtype.ext
    ext x
    have := congrArg (fun S => OMA.S_mo_330153.evalPt x ∈ S) hst
    exact Iff.of_eq this
  · have hmeas : Measurable (OMA.S_mo_330153.evalPt (X := X)) := by
      apply measurable_generateFrom
      rintro t ⟨s, rfl⟩
      exact s.2
    let E := Equiv.ofBijective _ hS
    refine ⟨{ toEquiv := E, measurable_toFun := hmeas, measurable_invFun := ?_ }, fun x => rfl⟩
    intro u hu
    have : E.symm ⁻¹' u = OMA.S_mo_330153.hat (OMA.S_mo_330153.eventsOps X) ⟨u, hu⟩ := by
      ext P
      obtain ⟨x, rfl⟩ := hS.2 P
      have : E.symm (OMA.S_mo_330153.evalPt x) = x := E.symm_apply_apply x
      simp only [Set.mem_preimage, this]
      rfl
    rw [this]
    exact hm _
  · have : (OMA.S_mo_330153.evalPt : X → _) = e := funext fun x => (he x).symm
    unfold OMA.S_mo_330153.Sober
    rw [this]
    exact e.bijective

theorem OMA.solution : type_of% @OMA.S_mo_330153.main :=
  ⟨fun A o X _ => Y_part1 A o X, fun A o => ⟨Y_part2 A o, Y_meas o⟩, fun X _ => Y_part3 X⟩
