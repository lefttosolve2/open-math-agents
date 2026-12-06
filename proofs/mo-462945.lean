import OMAStatements.S_mo_462945

namespace OMA.S_mo_462945

private def homId {S : Type v} {arity : S → ℕ} {n : ℕ} (X : Model.{u, v} arity n) : Hom X X where
  map := id
  op _ _ := rfl
  input _ _ := rfl

private def homComp {S : Type v} {arity : S → ℕ} {n : ℕ} {X Y Z : Model.{u, v} arity n}
    (ψ : Hom Y Z) (φ : Hom X Y) : Hom X Z where
  map x := ψ.map (φ.map x)
  op s x := by simp [φ.op, ψ.op]
  input i x := by simp [φ.input, ψ.input]

private lemma hom_ext {S : Type v} {arity : S → ℕ} {n : ℕ} {X Y : Model.{u, v} arity n}
    {φ ψ : Hom X Y} (h : ∀ x, φ.map x = ψ.map x) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact funext h

private lemma operation_ext {S : Type v} {arity : S → ℕ} {n : ℕ}
    {valid : Model.{u, v} arity n → Prop} {η₁ η₂ : Operation valid}
    (h : ∀ X hX x, η₁.apply X hX x = η₂.apply X hX x) : η₁ = η₂ := by
  cases η₁
  cases η₂
  congr 1
  funext X hX x
  exact h X hX x

private lemma eval_natural {S : Type v} {arity : S → ℕ} {n : ℕ}
    {valid : Model.{u, v} arity n → Prop} (F1 : Free valid 1) (t : F1.model.carrier)
    (X Y : Model.{u, v} arity n) (hX : valid X) (hY : valid Y) (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F1 t X hX x) = eval F1 t Y hY (φ.map x) := by
  unfold eval
  have hcomp : homComp φ (F1.lift X hX (fun _ => x)) = F1.lift Y hY (fun _ => φ.map x) := by
    apply F1.lift_unique
    intro j
    change φ.map ((F1.lift X hX (fun _ => x)).map (F1.gen j)) = φ.map x
    rw [F1.lift_gen]
  have hmap := congrArg (fun f : Hom F1.model Y => f.map t) hcomp
  exact hmap

private lemma eval_self_gen {S : Type v} {arity : S → ℕ} {n : ℕ}
    {valid : Model.{u, v} arity n → Prop} (F1 : Free valid 1) (t : F1.model.carrier) :
    eval F1 t F1.model F1.isValid (F1.gen 0) = t := by
  unfold eval
  have hid : homId F1.model = F1.lift F1.model F1.isValid (fun _ => F1.gen 0) := by
    apply F1.lift_unique
    intro j
    change F1.gen j = F1.gen 0
    rw [Fin.eq_zero j]
  have hmap := congrArg (fun f : Hom F1.model F1.model => f.map t) hid
  exact hmap.symm

private lemma op_apply_eq_eval {S : Type v} {arity : S → ℕ} {n : ℕ}
    {valid : Model.{u, v} arity n → Prop} (F1 : Free valid 1) (t : F1.model.carrier)
    (η : Operation valid) (hη : η.apply F1.model F1.isValid (F1.gen 0) = t)
    (X : Model.{u, v} arity n) (hX : valid X) (x : X.carrier) :
    η.apply X hX x = eval F1 t X hX x := by
  let φ := F1.lift X hX (fun _ => x)
  have hnat := η.natural F1.model X F1.isValid hX φ (F1.gen 0)
  rw [hη, F1.lift_gen] at hnat
  exact hnat.symm

end OMA.S_mo_462945

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro hpres
    refine ⟨{
      apply := fun X hX x => OMA.S_mo_462945.eval (F 1) t X hX x
      preserves := fun X hX s x => by
        let A := F (arity s)
        let ψ := A.lift X hX x
        have h1 : X.op s x = ψ.map (A.model.op s A.gen) := by
          rw [ψ.op]
          congr 1
          funext j
          exact (A.lift_gen X hX x j).symm
        rw [h1, ← OMA.S_mo_462945.eval_natural (F 1) t A.model X A.isValid hX ψ (A.model.op s A.gen)]
        rw [hpres s, ψ.op]
        congr 1
        funext j
        rw [OMA.S_mo_462945.eval_natural (F 1) t A.model X A.isValid hX ψ (A.gen j), A.lift_gen]
      natural := fun X Y hX hY φ x => OMA.S_mo_462945.eval_natural (F 1) t X Y hX hY φ x
    }, ?_, ?_⟩
    · exact OMA.S_mo_462945.eval_self_gen (F 1) t
    · intro η hη
      apply OMA.S_mo_462945.operation_ext
      intro X hX x
      exact OMA.S_mo_462945.op_apply_eq_eval (F 1) t η hη X hX x
  · rintro ⟨η, hη, _⟩ s
    dsimp only
    simp_rw [← OMA.S_mo_462945.op_apply_eq_eval (F 1) t η hη (F (arity s)).model (F (arity s)).isValid]
    exact η.preserves (F (arity s)).model (F (arity s)).isValid s (F (arity s)).gen
