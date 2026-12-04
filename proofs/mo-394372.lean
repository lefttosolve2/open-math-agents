import OMAStatements.S_mo_394372
import Mathlib

universe u

theorem OMA.S_mo_394372_p1 : OMA.S_mo_394372.IsTestSpace PUnit.{u+1} := by
  refine Or.inr ⟨PEmpty.{u+1}, Set.univ, ⟨?_⟩⟩
  exact {
    toFun := fun _ => ⟨fun e => PEmpty.elim e, Set.mem_univ _⟩
    invFun := fun _ => PUnit.unit
    left_inv := fun _ => rfl
    right_inv := fun s => Subtype.ext (funext fun e => PEmpty.elim e)
    measurable_toFun := measurable_const
    measurable_invFun := measurable_const }

theorem OMA.S_mo_394372_p2 : ¬ @OMA.S_mo_394372.IsTestSpace (ULift.{u} (Fin 3)) ⊥ := by
  letI : MeasurableSpace (ULift.{u} (Fin 3)) := ⊥
  rintro (he | ⟨I, S, he⟩)
  · obtain ⟨e⟩ := he
    have := Fintype.card_congr (@MeasurableEquiv.toEquiv _ _ ⊥ ⊥ e)
    simp at this
  · obtain ⟨e⟩ := he
    have hinj := e.injective
    have h01 : e ⟨0⟩ ≠ e ⟨1⟩ := fun h => by
      have := hinj h
      simp at this
    obtain ⟨i, hi⟩ : ∃ i, (e ⟨0⟩ : I → Bool) i ≠ (e ⟨1⟩ : I → Bool) i := by
      by_contra hcon
      push Not at hcon
      exact h01 (Subtype.ext (funext hcon))
    have hB : MeasurableSet {s : S | (s : I → Bool) i = (e ⟨0⟩ : I → Bool) i} :=
      (measurable_pi_apply i |>.comp measurable_subtype_coe) (measurableSet_singleton _)
    have hpre := e.measurable hB
    rw [MeasurableSpace.measurableSet_bot_iff] at hpre
    rcases hpre with h | h
    · have : (⟨0⟩ : ULift (Fin 3)) ∈
          e ⁻¹' {s : S | (s : I → Bool) i = (e ⟨0⟩ : I → Bool) i} := rfl
      rw [h] at this
      simp at this
    · have : (⟨1⟩ : ULift (Fin 3)) ∈
          e ⁻¹' {s : S | (s : I → Bool) i = (e ⟨0⟩ : I → Bool) i} := by
        rw [h]; trivial
      exact hi this.symm

theorem OMA.S_mo_394372_p3 (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (h : ∀ (A : Type u) [MeasurableSpace A], OMA.S_mo_394372.IsTestSpace A →
      ∀ a : A → X, Measurable a → Measurable (f ∘ a)) : Measurable f := by
  classical
  have hsame : ∀ x x' : X, (∀ C : Set X, MeasurableSet C → (x ∈ C ↔ x' ∈ C)) →
      ∀ B : Set Y, MeasurableSet B → (f x ∈ B ↔ f x' ∈ B) := by
    intro x x' hxx B hB
    let a2 : ULift.{u} Bool → X := fun b => if b.down then x else x'
    have ha2 : @Measurable _ _ ⊥ _ a2 := by
      intro C hC
      rw [MeasurableSpace.measurableSet_bot_iff]
      by_cases hx : x ∈ C
      · have hx' : x' ∈ C := (hxx C hC).1 hx
        right
        ext ⟨b⟩
        cases b <;> simp [a2, hx, hx']
      · have hx' : x' ∉ C := fun h' => hx ((hxx C hC).2 h')
        left
        ext ⟨b⟩
        cases b <;> simp [a2, hx, hx']
    have hm := @h (ULift.{u} Bool) ⊥ (Or.inl ⟨@MeasurableEquiv.refl _ ⊥⟩) a2 ha2 B hB
    rw [MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with hm | hm
    · have h1 : (⟨true⟩ : ULift Bool) ∉ (f ∘ a2) ⁻¹' B := by rw [hm]; simp
      have h2 : (⟨false⟩ : ULift Bool) ∉ (f ∘ a2) ⁻¹' B := by rw [hm]; simp
      simp [a2] at h1 h2
      exact ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
    · have h1 : (⟨true⟩ : ULift Bool) ∈ (f ∘ a2) ⁻¹' B := by rw [hm]; simp
      have h2 : (⟨false⟩ : ULift Bool) ∈ (f ∘ a2) ⁻¹' B := by rw [hm]; simp
      simp [a2] at h1 h2
      exact ⟨fun _ => h2, fun _ => h1⟩
  let I : Type u := {s : Set X // MeasurableSet s}
  let e : X → (I → Bool) := fun x s => decide (x ∈ s.1)
  let S : Set (I → Bool) := Set.range e
  have he : Measurable e := by
    rw [measurable_pi_iff]
    intro s
    have hs : (fun x => e x s) ⁻¹' {true} = s.1 := by
      ext x
      simp [e]
    exact measurable_to_bool (by rw [hs]; exact s.2)
  let a : S → X := fun s => Classical.choose s.2
  have ha_spec : ∀ s : S, e (a s) = s.1 := fun s => Classical.choose_spec s.2
  have ha : Measurable a := by
    intro C hC
    have hC' : a ⁻¹' C = (fun s : S => (s : I → Bool) ⟨C, hC⟩) ⁻¹' {true} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← ha_spec s]
      simp [e]
    rw [hC']
    exact (measurable_pi_apply _ |>.comp measurable_subtype_coe) (measurableSet_singleton _)
  have hfa := h (↥S) (Or.inr ⟨I, S, ⟨MeasurableEquiv.refl _⟩⟩) a ha
  intro B hB
  have hT := hfa hB
  let e' : X → S := fun x => ⟨e x, x, rfl⟩
  have he' : Measurable e' := he.subtype_mk
  have hpre : f ⁻¹' B = e' ⁻¹' ((f ∘ a) ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, Function.comp]
    apply hsame x (a (e' x)) _ B hB
    intro C hC
    have h1 : decide (a (e' x) ∈ C) = decide (x ∈ C) := congrFun (ha_spec (e' x)) ⟨C, hC⟩
    simpa using h1.symm
  rw [hpre]
  exact he' hT

theorem OMA.solution : type_of% @OMA.S_mo_394372.main := by
  refine ⟨OMA.S_mo_394372_p1, OMA.S_mo_394372_p2, fun X Y _ _ f =>
    ⟨fun hf A _ _ a ha => hf.comp ha, OMA.S_mo_394372_p3 X Y f⟩⟩
