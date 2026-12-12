import OMAStatements.S_mo_495560
namespace OMA.S_mo_495560

open FirstOrder
open FirstOrder.Language

private abbrev q0 : CyclicMatrix 0 :=
  .quantified .all
    (.binary .imp (.equal (.inr 0) (.inl (.inr 0)))
      (.binary .imp
        (.binary .imp (.equal (.inr 0) (.inl (.inr 1))) (.neg .falsum))
        (.neg (.quantified .all (.member (.inr 1) (.inr 0))))))

private abbrev q1 : Occurrence q0 := .inl true

private abbrev q2 : Occurrence q0 := .inr (.inl (.inl true))

private theorem q3 :
    ∀ i : Occurrence q0,
      (freeLabel q0 i = some (.inr 0) → i = q1) ∧
      (freeLabel q0 i = some (.inr 1) → i = q2) := by
  have noFreeLabel (i : Occurrence q0) (label : freeLabel q0 i = none) :
      (freeLabel q0 i = some (.inr 0) → i = q1) ∧
      (freeLabel q0 i = some (.inr 1) → i = q2) := by
    constructor <;> intro h <;> have impossible := label.symm.trans h <;> cases impossible
  intro i
  change Bool ⊕ ((Bool ⊕ Empty) ⊕ Fin 2) at i
  rcases i with i | ((i | i) | i)
  · cases i with
    | false => exact noFreeLabel _ rfl
    | true =>
      refine ⟨fun _ => rfl, fun h => ?_⟩
      have e : (0 : Fin 2) = 1 := Sum.inr.inj (Option.some.inj h)
      exact ((by decide : (0 : Fin 2) ≠ 1) e).elim
  · cases i with
    | false => exact noFreeLabel _ rfl
    | true =>
      refine ⟨fun h => ?_, fun _ => rfl⟩
      have e : (1 : Fin 2) = 0 := Sum.inr.inj (Option.some.inj h)
      exact ((by decide : (1 : Fin 2) ≠ 0) e).elim
  · exact i.elim
  · apply noFreeLabel
    fin_cases i <;> rfl

private def q4 : Occurrence q0 → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) Fin.val)

private theorem q5 : Stratifies q0 Fin.elim0 q4 := by
  refine ⟨1, ?_, ⟨?_, trivial⟩, ⟨0, ?_⟩⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · change (∀ i : Fin 2, _) ∧ _
    rw [Fin.forall_fin_two]
    exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem q6 : HasDistinguishedVariables q0 :=
  ⟨⟨q1, rfl⟩, ⟨q2, rfl⟩⟩

private theorem q7 (σ : Occurrence q0 → ℕ)
    (hσ : Stratifies q0 Fin.elim0 σ) : σ q1 = σ q2 := by
  rcases hσ with ⟨_, hx, ⟨hy, _⟩, _⟩
  exact hx.2.2.symm.trans (hx.1.trans (hy.1.symm.trans hy.2.2))

private theorem q8 : CyclicAdmissibleOcc q0 := by
  refine ⟨q6, ⟨q4, q5⟩, ?_⟩
  intro σ hσ i j hi hj
  rw [(q3 i).1 hi, (q3 j).2 hj]
  exact q7 σ hσ

private theorem q9 : CyclicAdmissibleSym q0 := by
  refine ⟨q6, ⟨q4, fun _ => 1, q5, ?_⟩, ?_⟩
  · intro i a hi
    rcases a with a | a
    · exact a.elim0
    · fin_cases a
      · rw [(q3 i).1 hi]
        rfl
      · rw [(q3 i).2 hi]
        rfl
  · intro σ types h
    rw [← h.2 q1 _ rfl, ← h.2 q2 _ rfl]
    exact q7 σ h.1

private def qa {M : Type} [membershipLanguage.Structure M] (y x : M) : Prop :=
  Structure.RelMap (L := membershipLanguage) SetRelation.mem ![y, x]

private theorem qb {M : Type} [membershipLanguage.Structure M] {α : Type} {n : ℕ}
    (left right : α ⊕ Fin n) (v : α → M) (xs : Fin n → M) :
    (member (urelements := false) left right).Realize v xs ↔
      qa (Sum.elim v xs left) (Sum.elim v xs right) := by
  have evaluated :
      (fun i : Fin 2 => Sum.elim v xs (![left, right] i)) =
        ![Sum.elim v xs left, Sum.elim v xs right] := by
    funext i
    fin_cases i <;> rfl
  change Structure.RelMap (L := membershipLanguage) SetRelation.mem
      (fun i => Sum.elim v xs (![left, right] i)) ↔ _
  rw [evaluated, qa]

private theorem qc {M : Type} [membershipLanguage.Structure M]
    (v : Fin 0 ⊕ Fin 2 → M) (xs : Fin 0 → M) :
    q0.toFormula.Realize v xs ↔ ¬ ∀ t : M, qa t (v (.inr 0)) := by
  change
    (((Term.bdEqual (.var (.inr 0)) (.var (.inl (.inr 0)))).imp
      (((Term.bdEqual (.var (.inr 0)) (.var (.inl (.inr 1)))).imp ⊤).imp
        (member (urelements := false) (.inr 1) (.inr 0)).all.not)).all.Realize v xs) ↔ _
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_top, BoundedFormula.realize_bdEqual,
    qb, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  change (∀ a : M, a = v (.inr 0) → (a = v (.inr 1) → True) →
    ¬ ∀ t : M, qa t a) ↔ _
  exact ⟨fun h => h _ rfl (fun _ => trivial), fun h _ e _ => e.symm ▸ h⟩

private theorem qd : ¬ cyclicTheory.IsSatisfiable := by
  rintro ⟨M⟩
  have h : M ⊨ cyclicSentence q0 :=
    Theory.realize_sentence_of_mem (M := (M : Type)) (T := cyclicTheory)
      ⟨0, q0, ⟨q8, q9⟩, rfl⟩
  change Formula.Realize (cyclicSentence q0) (default : Empty → M) at h
  rw [cyclicSentence, closeParameters, BoundedFormula.realize_alls] at h
  specialize h (Fin.elim0 : Fin 0 → M)
  rw [BoundedFormula.realize_relabel, BoundedFormula.realize_ex] at h
  obtain ⟨x, hx⟩ := h
  rw [BoundedFormula.realize_all] at hx
  have toggle (y : M) : qa y x ↔ ¬ ∀ t : M, qa t x := by
    specialize hx y
    rw [BoundedFormula.realize_iff, qb, BoundedFormula.realize_relabel,
      qc] at hx
    exact hx
  have notUniversal (universal : ∀ t : M, qa t x) : False :=
    (toggle x).mp (universal x) universal
  exact notUniversal (fun t => (toggle t).mpr notUniversal)

private theorem qe (reading : StratificationReading) :
    cyclicTheory ⊆ cyclicTheoryFor reading := by
  rintro s ⟨p, φ, ⟨hOcc, hSym⟩, rfl⟩
  refine ⟨p, φ, ?_, rfl⟩
  cases reading
  · exact hOcc
  · exact hSym

end OMA.S_mo_495560

open OMA.S_mo_495560 FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_495560.main := by
  intro reading
  have noModel : ¬ (cyclicTheoryFor reading).IsSatisfiable :=
    fun h => qd (h.mono (qe reading))
  refine ⟨noModel, ?_, ?_⟩
  · intro h
    exact noModel (h.mono Set.subset_union_right)
  · intro h
    exact noModel
      (Theory.isSatisfiable_of_isSatisfiable_onTheory intoNFU (h.mono Set.subset_union_right))
