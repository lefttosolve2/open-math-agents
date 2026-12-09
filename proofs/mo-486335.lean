import OMAStatements.S_mo_486335

/-!
# Proof of mo-486335: Diaconescu's theorem with and without propositional extensionality

All four parts are proved constructively (zero `Classical.choice`):
1. `TypeAC → PropExt → LEM`: encode subsets of `Bool` as pairs `p : Prop × Prop` so that
   `PropExt` alone (without `funext` or `Quot`) equates `(True, P)` and `(P, True)` under `P`.
2. `TypeAC → EffectiveBoolQuot → LEM`: quotient `Bool` by `R a b := a = b ∨ P`, take a section
   of the surjective quotient map via `TypeAC`, and compare its values on `π false` and `π true`.
3. `FinAC`: proved by induction on `n` using `Fin.lastCases`.
4. Intensional countermodel: `Prp := Nat × Prop` with `top := (0, True)` and `P := (1, True)`
   separates `(top, P)` from `(P, top)` even though `Holds P` is true, and admits a decidable
   choice function sending `(top, P)` to `false` and `(P, top)` to `true`.
-/

open OMA.S_mo_486335

private def pairSubset (p : Prop × Prop) : Type :=
  { b : Bool // match b with | false => p.1 | true => p.2 }

private theorem diaconescu_with_propext : TypeAC → PropExt → LEM := by
  intro hAC hPE P
  let I : Type := { p : Prop × Prop // Nonempty (pairSubset p) }
  let X : I → Type := fun p => pairSubset p.1
  have hInhab : ∀ i : I, Nonempty (X i) := fun i => i.2
  rcases hAC I X hInhab with ⟨f⟩
  let uP : I := ⟨(True, P), ⟨⟨false, trivial⟩⟩⟩
  let vP : I := ⟨(P, True), ⟨⟨true, trivial⟩⟩⟩
  cases hU : (f uP).1 with
  | true =>
    have hp : match (f uP).1 with | false => True | true => P := (f uP).2
    rw [hU] at hp
    exact Or.inl hp
  | false =>
    cases hV : (f vP).1 with
    | false =>
      have hp : match (f vP).1 with | false => P | true => True := (f vP).2
      rw [hV] at hp
      exact Or.inl hp
    | true =>
      refine Or.inr (fun hP => ?_)
      have hPeq : P = True := hPE P True ⟨fun _ => trivial, fun _ => hP⟩
      have hUV : uP = vP := by
        apply Subtype.ext
        change (True, P) = (P, True)
        rw [hPeq]
      have hval : (f uP).1 = (f vP).1 := congrArg (fun i => (f i).1) hUV
      rw [hU, hV] at hval
      exact Bool.noConfusion hval

private theorem diaconescu_with_quot : TypeAC → EffectiveBoolQuot → LEM := by
  intro hAC hQ P
  let R : Bool → Bool → Prop := fun a b => a = b ∨ P
  have hRefl : ∀ a, R a a := fun _ => Or.inl rfl
  have hSymm : ∀ a b, R a b → R b a := fun _ _ h =>
    match h with
    | Or.inl hab => Or.inl hab.symm
    | Or.inr hp => Or.inr hp
  have hTrans : ∀ a b c, R a b → R b c → R a c := fun _ _ _ h1 h2 =>
    match h1, h2 with
    | Or.inl hab, Or.inl hbc => Or.inl (hab.trans hbc)
    | Or.inr hp, _ => Or.inr hp
    | _, Or.inr hp => Or.inr hp
  rcases hQ R hRefl hSymm hTrans with ⟨Q, π, hSurj, hEff⟩
  rcases hAC Q (fun q => { b : Bool // π b = q }) hSurj with ⟨s⟩
  let b0 := (s (π false)).1
  let b1 := (s (π true)).1
  cases hb0 : b0 with
  | false =>
    cases hb1 : b1 with
    | false =>
      have hsec0 : π b0 = π false := (s (π false)).2
      have hsec1 : π b1 = π true := (s (π true)).2
      rw [hb0] at hsec0
      rw [hb1] at hsec1
      have heq : π false = π true := hsec0.symm.trans hsec1
      rcases (hEff false true).2 heq with hft | hp
      · exact Bool.noConfusion hft
      · exact Or.inl hp
    | true =>
      refine Or.inr (fun hP => ?_)
      have hpi : π false = π true := (hEff false true).1 (Or.inr hP)
      have heq : b0 = b1 := congrArg (fun q => (s q).1) hpi
      rw [hb0, hb1] at heq
      exact Bool.noConfusion heq
  | true =>
    cases hb1 : b1 with
    | false =>
      refine Or.inr (fun hP => ?_)
      have hpi : π false = π true := (hEff false true).1 (Or.inr hP)
      have heq : b0 = b1 := congrArg (fun q => (s q).1) hpi
      rw [hb0, hb1] at heq
      exact Bool.noConfusion heq
    | true =>
      have hsec0 : π b0 = π false := (s (π false)).2
      have hsec1 : π b1 = π true := (s (π true)).2
      rw [hb0] at hsec0
      rw [hb1] at hsec1
      have heq : π false = π true := hsec0.symm.trans hsec1
      rcases (hEff false true).2 heq with hft | hp
      · exact Bool.noConfusion hft
      · exact Or.inl hp

private theorem finAC_proof : FinAC := by
  intro n
  induction n with
  | zero =>
    intro X _
    exact ⟨fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro X hX
    rcases ih (fun j : Fin k => X j.castSucc) (fun j => hX j.castSucc) with ⟨g⟩
    rcases hX (Fin.last k) with ⟨xk⟩
    exact ⟨Fin.lastCases xk g⟩

private def taggedPropModel : IntensionalPropModel where
  Prp := Nat × Prop
  Holds := fun p => p.2
  top := (0, True)
  bot := (0, False)
  or := fun p q => (0, p.2 ∨ q.2)
  not := fun p => (0, ¬ p.2)
  holds_top := trivial
  not_holds_bot := fun h => h
  holds_or := fun _ _ => Iff.rfl
  holds_not := fun _ => Iff.rfl

private theorem intensional_countermodel :
    ∃ (M : IntensionalPropModel) (P : M.Prp),
      M.Holds P ∧
      (M.top, P) ≠ (P, M.top) ∧
      ∃ (f : ∀ p : { q : M.Prp × M.Prp // q = (M.top, P) ∨ q = (P, M.top) },
          IntensionalSubset M p.1),
        (f ⟨(M.top, P), Or.inl rfl⟩).1 = false ∧
        (f ⟨(P, M.top), Or.inr rfl⟩).1 = true := by
  let P : taggedPropModel.Prp := (1, True)
  refine ⟨taggedPropModel, P, trivial, ?_, ?_⟩
  · intro heq
    have h01 : (0 : Nat) = 1 := congrArg (fun q => q.1.1) heq
    exact Nat.noConfusion h01
  · let f : ∀ p : { q : taggedPropModel.Prp × taggedPropModel.Prp //
        q = (taggedPropModel.top, P) ∨ q = (P, taggedPropModel.top) },
        IntensionalSubset taggedPropModel p.1 := fun p =>
      if h : p.1.1.1 = 0 then
        ⟨false, by
          rcases p.2 with h1 | h2
          · rw [h1]; exact trivial
          · rw [h2] at h; exact Nat.noConfusion h⟩
      else
        ⟨true, by
          rcases p.2 with h1 | h2
          · rw [h1] at h; exact False.elim (h rfl)
          · rw [h2]; exact trivial⟩
    exact ⟨f, rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_486335.main :=
  ⟨diaconescu_with_propext, diaconescu_with_quot, finAC_proof, intensional_countermodel⟩
