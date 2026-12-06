import OMAStatements.S_mo_471474

universe u

private lemma ultrapower_small (M : Set ZFSet.{u}) (hM : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (I : Type u) (U : Ultrafilter I) (x : (U : Filter I).Germ M) :
    Small.{u} {y : (U : Filter I).Germ M |
      Filter.Germ.LiftRel (fun a b : M => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) y x} := by
  induction x using Filter.Germ.inductionOn with
  | h f =>
    let S : I → Type (u + 1) := fun i => {z : ZFSet.{u} // z ∈ (f i : ZFSet.{u})}
    have hS : ∀ i : I, Small.{u} (S i) := fun i => by
      dsimp only [S]
      infer_instance
    let T : Type (u + 1) := ∀ i : I, Option (S i)
    have hT : Small.{u} T := by
      refine ⟨∀ i : I, Option (Shrink.{u} (S i)), ⟨?_⟩⟩
      exact Equiv.piCongrRight fun i =>
        have := hS i
        Equiv.optionCongr (equivShrink (S i))
    let φ : T → (U : Filter I).Germ M := fun g =>
      ((fun i : I => match g i with
        | some z => (⟨z.1, hM (f i).1 (f i).2 z.1 z.2⟩ : M)
        | none => f i : I → M) : (U : Filter I).Germ M)
    let target := {y : (U : Filter I).Germ M |
      Filter.Germ.LiftRel (fun a b : M => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) y (f : (U : Filter I).Germ M)}
    have hsurj : ∀ y : target, ∃ g : T, φ g = y.1 := by
      rintro ⟨y, hy⟩
      induction y using Filter.Germ.inductionOn with
      | h g =>
        have hmem : ∀ᶠ i in (U : Filter I), (g i : ZFSet.{u}) ∈ (f i : ZFSet.{u}) := by
          simpa [target] using hy
        classical
        let g' : T := fun i =>
          if h : (g i : ZFSet.{u}) ∈ (f i : ZFSet.{u}) then some ⟨(g i).1, h⟩ else none
        refine ⟨g', ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hmem] with i hi
        simp only [g', hi, ↓reduceDIte]
    have : Small.{u} (Set.range φ) := small_range φ
    refine small_of_injective (f := fun y : target =>
      (⟨y.1, let ⟨g, hg⟩ := hsurj y; ⟨g, hg⟩⟩ : Set.range φ)) ?_
    intro a b hab
    exact Subtype.ext (by simpa using congrArg Subtype.val hab)

theorem OMA.solution : type_of% @OMA.S_mo_471474.main :=
  ultrapower_small
