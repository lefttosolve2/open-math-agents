import OMAStatements.S_mo_474637

/- A singleton structure distinguishes the meet of the monotone and
self-dual Boolean clones from the meet of the monotone clone with itself.
Credit: @pmaster. -/

open OMA.S_mo_474637

namespace SingletonClones

private abbrev L := FirstOrder.Language.empty

private instance : L.Structure Unit := FirstOrder.Language.emptyStructure

private def mono : BoolOpFam := fun _ => { f |
  ∀ x y, (∀ i, x i = true → y i = true) → f x = true → f y = true }

private def dual : BoolOpFam := fun _ => { f |
  ∀ x, f (fun i => !(x i)) = !(f x) }

private theorem mono_clone : IsClone mono := by
  constructor
  · intro n i x y h
    exact h i
  · intro m n f hf g hg x y h
    exact hf _ _ (fun i => hg i x y h)

private theorem dual_clone : IsClone dual := by
  constructor
  · intro n i x
    rfl
  · intro m n f hf g hg x
    change f (fun i => g i (fun j => !(x j))) = !(f (fun i => g i x))
    have h : (fun i => g i (fun j => !(x j))) = (fun i => !(g i x)) :=
      funext (fun i => hg i x)
    rw [h]
    exact hf _

private def topFormula (C : BoolOpFam) (k : ℕ) : FOLCloneFormula L Unit C k :=
  .eq (.var (.inl ())) (.var (.inl ()))

private theorem eval_top (C : BoolOpFam) (k : ℕ) (v : Fin k → Unit) :
    evalFOLClone (topFormula C k) v = true := by
  simp [topFormula, evalFOLClone]

private theorem realizes_all (C : BoolOpFam)
    (bot : ∀ k, ∃ φ : FOLCloneFormula L Unit C k, ∀ v, evalFOLClone φ v = false)
    (k : ℕ) (S : Set (Fin k → Unit)) : IsFOLCloneDefinable L Unit C S := by
  classical
  let v₀ : Fin k → Unit := fun _ => ()
  by_cases hv : v₀ ∈ S
  · exact ⟨topFormula C k, fun v => by
        have h : v = v₀ := Subsingleton.elim _ _
        simp [h, hv, eval_top]⟩
  · obtain ⟨φ, hφ⟩ := bot k
    exact ⟨φ, fun v => by
        have h : v = v₀ := Subsingleton.elim _ _
        simp [h, hv, hφ]⟩

private theorem mono_bottom (k : ℕ) :
    ∃ φ : FOLCloneFormula L Unit mono k, ∀ v, evalFOLClone φ v = false := by
  let f : (Fin 0 → Bool) → Bool := fun _ => false
  have hf : f ∈ mono 0 := by intro x y h hx; exact hx
  exact ⟨.conn f hf Fin.elim0, fun _ => rfl⟩

private theorem dual_bottom (k : ℕ) :
    ∃ φ : FOLCloneFormula L Unit dual k, ∀ v, evalFOLClone φ v = false := by
  let f : (Fin 1 → Bool) → Bool := fun x => !(x 0)
  have hf : f ∈ dual 1 := by intro x; rfl
  refine ⟨.conn f hf (fun _ => topFormula dual k), fun v => ?_⟩
  change Bool.not (evalFOLClone (topFormula dual k) v) = false
  simp [eval_top]

private theorem meet_preserves_true {m : ℕ} (f : (Fin m → Bool) → Bool)
    (hf : f ∈ cloneMeet mono dual m) : f (fun _ => true) = true := by
  have hm : f ∈ mono m := hf.1
  have hd : f ∈ dual m := hf.2
  cases h : f (fun _ => true) with
  | true => rfl
  | false =>
    have hb : f (fun _ => false) = true := by
      simpa [h] using hd (fun _ => true)
    exact (Bool.noConfusion (h.symm.trans (hm _ _ (fun _ _ => rfl) hb)))

private theorem true_in_meet {k : ℕ} (φ : FOLCloneFormula L Unit (cloneMeet mono dual) k)
    (v : Fin k → Unit) : evalFOLClone φ v = true := by
  induction φ with
  | eq a b => simp [evalFOLClone]
  | rel R ts => exact Empty.elim R
  | conn f hf fs ih =>
    change f (fun i => evalFOLClone (fs i) v) = true
    have h : (fun i => evalFOLClone (fs i) v) = (fun _ => true) :=
      funext (fun i => ih i v)
    rw [h]
    exact meet_preserves_true f hf
  | all φ ih => simp [evalFOLClone, ih]
  | ex φ ih => simp [evalFOLClone, ih]

theorem refutation : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro claim
  have hmd : EquiExpressive L Unit mono dual := fun k S =>
    ⟨fun _ => realizes_all dual dual_bottom k S,
     fun _ => realizes_all mono mono_bottom k S⟩
  have hmm : EquiExpressive L Unit mono mono := fun _ _ => Iff.rfl
  have hm := (claim L Unit mono mono mono dual mono_clone mono_clone mono_clone
    dual_clone hmm hmd).1
  have he : IsFOLCloneDefinable L Unit (cloneMeet mono mono)
      (∅ : Set (Fin 0 → Unit)) := by
    simpa [cloneMeet] using realizes_all mono mono_bottom 0 (∅ : Set (Fin 0 → Unit))
  obtain ⟨φ, hφ⟩ := (hm 0 ∅).mp he
  exact (hφ (fun _ => ())).mpr (true_in_meet φ _)

end SingletonClones

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := SingletonClones.refutation
