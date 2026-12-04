import OMAStatements.S_mo_474637
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

open OMA.S_mo_474637

private def forcingClone (b : Bool) : BoolOpFam :=
  fun n => {f | ∃ i : Fin n, ∀ x, x i = b → f x = b}

private theorem forcingClone_isClone (b : Bool) : IsClone (forcingClone b) := by
  constructor
  · intro n i
    exact ⟨i, fun _ h => h⟩
  · intro m n f hf g hg
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg i
    exact ⟨j, fun x hx => hi (fun a => g a x) (hj x hx)⟩

private theorem meet_projection {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f ∈ cloneMeet (forcingClone true) (forcingClone false) n) :
    ∃ i : Fin n, ∀ x, f x = x i := by
  change f ∈ forcingClone true n ∧ f ∈ forcingClone false n at hf
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hf
  have hij : i = j := by
    by_contra h
    let x : Fin n → Bool := fun a => decide (a = i)
    have ht : f x = true := hi x (by simp [x])
    have hf : f x = false := hj x (by simp [x, Ne.symm h])
    simp [ht] at hf
  subst j
  refine ⟨i, fun x => ?_⟩
  cases hx : x i with
  | false => exact hj x hx
  | true => exact hi x hx

private instance : FirstOrder.Language.empty.Structure Bool :=
  FirstOrder.Language.emptyStructure

private abbrev EqFormula (C : BoolOpFam) (k : ℕ) :=
  FOLCloneFormula FirstOrder.Language.empty Bool C k

private def truthFormula {C : BoolOpFam} {k : ℕ} (b : Bool) : EqFormula C k :=
  .eq (.var (.inl b)) (.var (.inl true))

private theorem eval_truthFormula {C : BoolOpFam} {k : ℕ} (b : Bool) (v : Fin k → Bool) :
    evalFOLClone (truthFormula (C := C) b) v = b := by
  cases b <;> simp [truthFormula, evalFOLClone, FirstOrder.Language.Term.realize_var]

private def coordinateFormula {C : BoolOpFam} {k : ℕ} (i : Fin k) (b : Bool) :
    EqFormula C k :=
  .eq (.var (.inr i)) (.var (.inl b))

private theorem eval_coordinateFormula {C : BoolOpFam} {k : ℕ}
    (i : Fin k) (b : Bool) (v : Fin k → Bool) :
    evalFOLClone (coordinateFormula (C := C) i b) v = true ↔ v i = b := by
  simp only [coordinateFormula, evalFOLClone, decide_eq_true_eq]
  rfl

private def forcingGate (b : Bool) (x : Fin 3 → Bool) : Bool :=
  if b then x 0 || (x 1 && x 2) else x 0 && (x 1 || x 2)

private theorem forcingGate_mem (b : Bool) : forcingGate b ∈ forcingClone b 3 := by
  refine ⟨0, fun x hx => ?_⟩
  cases b <;> simp [forcingGate, hx]

private def gateFormula {b : Bool} {k : ℕ} (p q r : EqFormula (forcingClone b) k) :
    EqFormula (forcingClone b) k :=
  .conn (forcingGate b) (forcingGate_mem b) ![p, q, r]

private def andFormula {b : Bool} {k : ℕ} (p q : EqFormula (forcingClone b) k) :
    EqFormula (forcingClone b) k :=
  if b then gateFormula (truthFormula false) p q else gateFormula p q (truthFormula false)

private def orFormula {b : Bool} {k : ℕ} (p q : EqFormula (forcingClone b) k) :
    EqFormula (forcingClone b) k :=
  if b then gateFormula p q (truthFormula true) else gateFormula (truthFormula true) p q

private theorem eval_andFormula {b : Bool} {k : ℕ} (p q : EqFormula (forcingClone b) k)
    (v : Fin k → Bool) :
    evalFOLClone (andFormula p q) v = (evalFOLClone p v && evalFOLClone q v) := by
  cases b <;> simp [andFormula, gateFormula, forcingGate, evalFOLClone, eval_truthFormula]

private theorem eval_orFormula {b : Bool} {k : ℕ} (p q : EqFormula (forcingClone b) k)
    (v : Fin k → Bool) :
    evalFOLClone (orFormula p q) v = (evalFOLClone p v || evalFOLClone q v) := by
  cases b <;> simp [orFormula, gateFormula, forcingGate, evalFOLClone, eval_truthFormula]

private theorem finiteAnd {b : Bool} {k : ℕ} {α : Type} (s : Finset α)
    (p : α → EqFormula (forcingClone b) k) :
    ∃ φ : EqFormula (forcingClone b) k, ∀ v, evalFOLClone φ v = true ↔
      ∀ i ∈ s, evalFOLClone (p i) v = true := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨truthFormula true, fun v => by simp [eval_truthFormula]⟩
  | @insert a s ha ih =>
      obtain ⟨φ, hφ⟩ := ih
      exact ⟨andFormula (p a) φ, fun v => by
        simp [eval_andFormula, hφ]⟩

private theorem finiteOr {b : Bool} {k : ℕ} {α : Type} (s : Finset α)
    (p : α → EqFormula (forcingClone b) k) :
    ∃ φ : EqFormula (forcingClone b) k, ∀ v, evalFOLClone φ v = true ↔
      ∃ i ∈ s, evalFOLClone (p i) v = true := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨truthFormula false, fun v => by simp [eval_truthFormula]⟩
  | @insert a s ha ih =>
      obtain ⟨φ, hφ⟩ := ih
      exact ⟨orFormula (p a) φ, fun v => by
        simp [eval_orFormula, hφ]⟩

private theorem forcing_definable (b : Bool) {k : ℕ} (S : Set (Fin k → Bool)) :
    IsFOLCloneDefinable FirstOrder.Language.empty Bool (forcingClone b) S := by
  classical
  have singleton (a : Fin k → Bool) :
      ∃ φ : EqFormula (forcingClone b) k, ∀ v, evalFOLClone φ v = true ↔ v = a := by
    obtain ⟨φ, hφ⟩ := finiteAnd (Finset.univ : Finset (Fin k))
      (fun i => coordinateFormula (C := forcingClone b) i (a i))
    exact ⟨φ, fun v => by simp [hφ, eval_coordinateFormula, funext_iff]⟩
  choose p hp using singleton
  obtain ⟨φ, hφ⟩ := finiteOr (Finset.univ.filter fun a => a ∈ S) p
  refine ⟨φ, fun v => ?_⟩
  simp only [hφ, hp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hv => ⟨v, hv, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

private theorem realize_or {k : ℕ} (t : FirstOrder.Language.empty.Term (Bool ⊕ Fin k))
    (v w : Fin k → Bool) :
    t.realize (Sum.elim id (fun i => v i || w i)) =
      (t.realize (Sum.elim id v) || t.realize (Sum.elim id w)) := by
  cases t with
  | var a =>
      cases a with
      | inl b => cases b <;> rfl
      | inr i => rfl
  | func f ts => exact Empty.elim f

private theorem snoc_or {k : ℕ} (v w : Fin k → Bool) (a b : Bool) :
    (fun i : Fin (k + 1) =>
      (Fin.snoc v a : Fin (k + 1) → Bool) i || (Fin.snoc w b : Fin (k + 1) → Bool) i) =
      Fin.snoc (fun i => v i || w i) (a || b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

private theorem meet_preserves_or {k : ℕ}
    (φ : EqFormula (cloneMeet (forcingClone true) (forcingClone false)) k) :
    ∀ v w : Fin k → Bool, evalFOLClone φ v = true → evalFOLClone φ w = true →
      evalFOLClone φ (fun i => v i || w i) = true := by
  induction φ with
  | eq t u =>
      intro v w hv hw
      simp only [evalFOLClone, decide_eq_true_eq] at hv hw ⊢
      simp only [realize_or, hv, hw]
  | rel R ts => exact Empty.elim R
  | conn f hf fs ih =>
      obtain ⟨i, hi⟩ := meet_projection hf
      intro v w hv hw
      simp only [evalFOLClone, hi] at hv hw ⊢
      exact ih i v w hv hw
  | all φ ih =>
      intro v w hv hw
      simp only [evalFOLClone, decide_eq_true_eq] at hv hw ⊢
      intro a
      have h := ih (Fin.snoc v a) (Fin.snoc w a) (hv a) (hw a)
      rwa [snoc_or, Bool.or_self] at h
  | ex φ ih =>
      intro v w hv hw
      simp only [evalFOLClone, decide_eq_true_eq] at hv hw ⊢
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := hw
      refine ⟨a || b, ?_⟩
      rw [← snoc_or]
      exact ih (Fin.snoc v a) (Fin.snoc w b) ha hb

private def missingCorner : Set (Fin 2 → Bool) :=
  {v | v 0 = false ∨ v 1 = false}

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro h
  have htrue := forcingClone_isClone true
  have hfalse := forcingClone_isClone false
  have hequiv : EquiExpressive FirstOrder.Language.empty Bool
      (forcingClone true) (forcingClone false) :=
    fun _ S => ⟨fun _ => forcing_definable false S, fun _ => forcing_definable true S⟩
  have hmeet :=
    (h FirstOrder.Language.empty Bool (forcingClone true) (forcingClone true)
      (forcingClone true) (forcingClone false) htrue htrue htrue hfalse
      (fun _ _ => Iff.rfl) hequiv).1
  have hleft : IsFOLCloneDefinable FirstOrder.Language.empty Bool
      (cloneMeet (forcingClone true) (forcingClone true)) missingCorner := by
    rw [cloneMeet, inf_idem]
    exact forcing_definable true missingCorner
  obtain ⟨φ, hφ⟩ := (hmeet 2 missingCorner).mp hleft
  have hv : (![false, true] : Fin 2 → Bool) ∈ missingCorner := Or.inl rfl
  have hw : (![true, false] : Fin 2 → Bool) ∈ missingCorner := Or.inr rfl
  have hjoin := meet_preserves_or φ _ _ ((hφ _).mp hv) ((hφ _).mp hw)
  have hmem := (hφ _).mpr hjoin
  have hbad : ¬ (((false || true) = false) ∨ ((true || false) = false)) := by
    decide +kernel
  exact hbad hmem
