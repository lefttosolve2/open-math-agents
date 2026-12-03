import OMAStatements.S_mo_394372

open Function Set OMA.S_mo_394372

universe u v

private theorem indiscrete_same_membership {A : Type u} {B : Type v} [MeasurableSpace B]
    {f : A → B} (hf : @Measurable A B ⊥ _ f) (a b : A)
    {S : Set B} (hS : MeasurableSet S) : f a ∈ S ↔ f b ∈ S := by
  change a ∈ f ⁻¹' S ↔ b ∈ f ⁻¹' S
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hf hS) with h | h <;> simp [h]

private theorem punit_is_test : IsTestSpace PUnit.{u + 1} := by
  let : Unique (PEmpty.{u + 1} → Bool) :=
    ⟨⟨fun _ => false⟩, fun f => funext fun i => i.elim⟩
  refine Or.inr ⟨PEmpty.{u + 1}, univ, ⟨?_⟩⟩
  exact (MeasurableEquiv.ofUniqueOfUnique PUnit (PEmpty.{u + 1} → Bool)).trans
    (MeasurableEquiv.Set.univ _).symm

private theorem three_indiscrete_not_test : ¬ @IsTestSpace (ULift.{u} (Fin 3)) ⊥ := by
  intro ht
  let : MeasurableSpace (ULift.{u} (Fin 3)) := ⊥
  rcases ht with he | ⟨I, S, he⟩
  · obtain ⟨e⟩ := he
    let : MeasurableSpace (ULift.{u} Bool) := ⊥
    have h : (3 : ℕ) = 2 := by simpa using Fintype.card_congr e.toEquiv
    exact (by decide : (3 : ℕ) ≠ 2) h
  · obtain ⟨e⟩ := he
    let a : ULift.{u} (Fin 3) := ⟨0⟩
    let b : ULift.{u} (Fin 3) := ⟨1⟩
    have hab : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down h)
    apply hab
    apply e.injective
    apply Subtype.ext
    funext i
    let p : ULift.{u} (Fin 3) → Bool := fun v => (e v).val i
    have hp : @Measurable (ULift.{u} (Fin 3)) Bool ⊥ _ p :=
      ((measurable_pi_apply i).comp measurable_subtype_coe).comp e.measurable
    have he := indiscrete_same_membership hp a b (measurableSet_singleton (p a))
    exact (Set.mem_singleton_iff.mp (he.mp (Set.mem_singleton _))).symm

private theorem respects_membership {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y)
    (h : ∀ (A : Type u) [MeasurableSpace A], IsTestSpace A →
      ∀ a : A → X, Measurable a → Measurable (f ∘ a))
    {x y : X} (hsame : ∀ S : Set X, MeasurableSet S → (x ∈ S ↔ y ∈ S))
    {S : Set Y} (hS : MeasurableSet S) : f x ∈ S ↔ f y ∈ S := by
  let : MeasurableSpace (ULift.{u} Bool) := ⊥
  let probe (q : ULift.{u} Bool) : X := if q.down then y else x
  have hprobe : Measurable probe := by
    intro U hU
    apply MeasurableSpace.measurableSet_bot_iff.mpr
    by_cases hx : x ∈ U
    · have hy := (hsame U hU).mp hx
      right
      ext t
      rcases t with ⟨t⟩
      cases t <;> simp [probe, hx, hy]
    · have hy : y ∉ U := fun hy => hx ((hsame U hU).mpr hy)
      left
      ext t
      rcases t with ⟨t⟩
      cases t <;> simp [probe, hx, hy]
  have htest : IsTestSpace (ULift.{u} Bool) := Or.inl ⟨MeasurableEquiv.refl _⟩
  have hcomp := h (ULift.{u} Bool) htest probe hprobe
  exact indiscrete_same_membership hcomp (ULift.up false) (ULift.up true) hS

theorem OMA.solution : type_of% @OMA.S_mo_394372.main := by
  refine ⟨punit_is_test, three_indiscrete_not_test, ?_⟩
  intro X Y _ _ f
  constructor
  · intro hf A _ _ a ha
    exact hf.comp ha
  · intro h
    classical
    let I := {V : Set X // MeasurableSet V}
    let code (x : X) (i : I) : Bool := decide (x ∈ i.val)
    have hcode : Measurable code := by
      apply measurable_pi_lambda
      intro i
      have heq : (fun x => code x i) = fun x => if x ∈ i.val then true else false := by
        funext x
        by_cases hx : x ∈ i.val <;> simp [code, hx]
      rw [heq]
      exact measurable_const.ite i.property measurable_const
    let q := rangeFactorization code
    have hq : Measurable q := hcode.subtype_mk
    let sectionOfCode := surjInv (rangeFactorization_surjective (f := code))
    have hright (v : range code) : code (sectionOfCode v) = v.val :=
      congrArg Subtype.val (rightInverse_surjInv (rangeFactorization_surjective (f := code)) v)
    have hsection : Measurable sectionOfCode := by
      intro V hV
      let i : I := ⟨V, hV⟩
      have heq : sectionOfCode ⁻¹' V = (fun v : range code => v.val i) ⁻¹' {true} := by
        ext v
        change sectionOfCode v ∈ V ↔ v.val i = true
        rw [← congrFun (hright v) i]
        simp [code, i]
      rw [heq]
      exact ((measurable_pi_apply i).comp measurable_subtype_coe) (measurableSet_singleton true)
    have htest : IsTestSpace (range code) :=
      Or.inr ⟨I, range code, ⟨MeasurableEquiv.refl _⟩⟩
    have hcomp := (h (range code) htest sectionOfCode hsection).comp hq
    intro S hS
    have heq : f ⁻¹' S = ((f ∘ sectionOfCode) ∘ q) ⁻¹' S := by
      ext x
      apply respects_membership f h _ hS
      intro V hV
      rw [← decide_eq_decide]
      exact (congrFun (hright (q x)) (⟨V, hV⟩ : I)).symm
    rw [heq]
    exact hcomp hS
