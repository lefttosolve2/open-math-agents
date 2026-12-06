import OMAStatements.S_mo_474637

-- Problem: Are equi-expressivity relations always congruences on Post's lattice?
-- Upstream: formal-conjectures statements/mo-474637.lean (declaration OMA.S_mo_474637.main)
-- Credit: @nithinlw

open OMA.S_mo_474637

namespace Mo474637Proof

private abbrev L : FirstOrder.Language.{0, 0} := FirstOrder.Language.empty

private instance : L.Structure Unit where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

/-- The clone of projections and negated projections. -/
private def cloneNeg : BoolOpFam :=
  fun n => {f | ∃ i : Fin n, f = (fun x => x i) ∨ f = (fun x => !(x i))}

/-- The clone of projections and the constant `false` operation. -/
private def cloneFalse : BoolOpFam :=
  fun n => {f | (∃ i : Fin n, f = (fun x => x i)) ∨ f = (fun _ => false)}

private lemma isClone_cloneNeg : IsClone cloneNeg := by
  refine ⟨fun n i => ⟨i, Or.inl rfl⟩, fun m n f hf g hg => ?_⟩
  rcases hf with ⟨i, rfl | rfl⟩
  · exact hg i
  · rcases hg i with ⟨j, hj | hj⟩
    · refine ⟨j, Or.inr ?_⟩
      funext x
      simp [hj]
    · refine ⟨j, Or.inl ?_⟩
      funext x
      simp [hj]

private lemma isClone_cloneFalse : IsClone cloneFalse := by
  refine ⟨fun n i => Or.inl ⟨i, rfl⟩, fun m n f hf g hg => ?_⟩
  rcases hf with ⟨i, rfl⟩ | rfl
  · exact hg i
  · exact Or.inr rfl

private lemma definable_univ (C : BoolOpFam) {k : ℕ} :
    IsFOLCloneDefinable L Unit C (Set.univ : Set (Fin k → Unit)) := by
  refine ⟨.eq (.var (.inl ())) (.var (.inl ())), fun v => ?_⟩
  simp [evalFOLClone]

private lemma definable_empty_cloneNeg {k : ℕ} :
    IsFOLCloneDefinable L Unit cloneNeg (∅ : Set (Fin k → Unit)) := by
  have hmem : (fun x : Fin 1 → Bool => !(x 0)) ∈ cloneNeg 1 := ⟨0, Or.inr rfl⟩
  refine ⟨.conn (fun x : Fin 1 → Bool => !(x 0)) hmem
    (fun _ => .eq (.var (.inl ())) (.var (.inl ()))), fun v => ?_⟩
  simp [evalFOLClone]

private lemma definable_empty_cloneFalse {k : ℕ} :
    IsFOLCloneDefinable L Unit cloneFalse (∅ : Set (Fin k → Unit)) := by
  have hmem : (fun _ : Fin 0 → Bool => false) ∈ cloneFalse 0 := Or.inr rfl
  refine ⟨.conn (fun _ : Fin 0 → Bool => false) hmem Fin.elim0, fun v => ?_⟩
  simp [evalFOLClone]

private lemma set_eq_empty_or_univ {k : ℕ} (S : Set (Fin k → Unit)) :
    S = ∅ ∨ S = Set.univ := by
  by_cases h : (fun _ : Fin k => ()) ∈ S
  · right
    ext v
    have hv : v = fun _ => () := by funext i; exact Subsingleton.elim _ _
    simp [hv, h]
  · left
    ext v
    have hv : v = fun _ => () := by funext i; exact Subsingleton.elim _ _
    simp [hv, h]

private lemma equiExpressive_neg_false :
    EquiExpressive L Unit cloneNeg cloneFalse := by
  intro k S
  rcases set_eq_empty_or_univ S with rfl | rfl
  · exact ⟨fun _ => definable_empty_cloneFalse, fun _ => definable_empty_cloneNeg⟩
  · exact ⟨fun _ => definable_univ cloneFalse, fun _ => definable_univ cloneNeg⟩

private lemma meet_false_neg_eval_true {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : f ∈ (cloneMeet cloneFalse cloneNeg) n) :
    f (fun _ => true) = true := by
  rcases hf with ⟨hfF, hfN⟩
  rcases hfF with ⟨i, rfl⟩ | rfl
  · rfl
  · rcases hfN with ⟨j, hj | hj⟩
    · have := congr_fun hj (fun _ => true)
      simp at this
    · have := congr_fun hj (fun _ => false)
      simp at this

private lemma eval_meet_false_neg_true :
    ∀ {k : ℕ} (φ : FOLCloneFormula L Unit (cloneMeet cloneFalse cloneNeg) k)
      (v : Fin k → Unit),
      evalFOLClone φ v = true
  | _, .eq t₁ t₂, v => by
      simp [evalFOLClone]
  | _, .rel r _, _ => Empty.elim r
  | _, .conn f hf fs, v => by
      have hfs : (fun i => evalFOLClone (fs i) v) = fun _ => true := by
        funext i
        exact eval_meet_false_neg_true (fs i) v
      simp only [evalFOLClone, hfs]
      exact meet_false_neg_eval_true f hf
  | _, .all φ, v => by
      simp [evalFOLClone, eval_meet_false_neg_true φ]
  | _, .ex φ, v => by
      simp [evalFOLClone, eval_meet_false_neg_true φ]

end Mo474637Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro hmain
  have hres :=
    hmain Mo474637Proof.L Unit
      Mo474637Proof.cloneNeg Mo474637Proof.cloneFalse
      Mo474637Proof.cloneNeg Mo474637Proof.cloneNeg
      Mo474637Proof.isClone_cloneNeg Mo474637Proof.isClone_cloneFalse
      Mo474637Proof.isClone_cloneNeg Mo474637Proof.isClone_cloneNeg
      Mo474637Proof.equiExpressive_neg_false
      (fun _ _ => Iff.rfl)
  have hmeet := hres.1 0 (∅ : Set (Fin 0 → Unit))
  have hleft : IsFOLCloneDefinable Mo474637Proof.L Unit
      (cloneMeet Mo474637Proof.cloneNeg Mo474637Proof.cloneNeg)
      (∅ : Set (Fin 0 → Unit)) := by
    simpa [cloneMeet] using (Mo474637Proof.definable_empty_cloneNeg (k := 0))
  obtain ⟨φ, hφ⟩ := hmeet.mp hleft
  have h1 := (hφ (fun i => Fin.elim0 i)).mpr
    (Mo474637Proof.eval_meet_false_neg_true φ (fun i => Fin.elim0 i))
  exact h1
