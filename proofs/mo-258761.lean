import OMAStatements.S_mo_258761

namespace OMA.S_mo_258761

/-! ### Part 1: Semantic Characterization on `PeanoModel` -/

private theorem directlyInductive_iter (M : PeanoModel) (ψ : M.U → Prop)
    (hInd : DirectlyInductive M ψ) : ∀ n : Nat, ψ (M.iter n M.zero)
  | 0 => hInd.1
  | n + 1 => hInd.2 (M.iter n M.zero) (directlyInductive_iter M ψ hInd n)

private theorem reach_directlyInductive (M : PeanoModel) :
    DirectlyInductive M (Reach M) :=
  ⟨⟨0, rfl⟩, fun _ ⟨n, hn⟩ => ⟨n + 1, congrArg M.succ hn⟩⟩

private theorem reach_universal_strengthening (M : PeanoModel) (φ : M.U → Prop)
    (hAll : ∀ n : Nat, φ (M.iter n M.zero)) :
    StrengthenedInductive M φ (Reach M) :=
  ⟨reach_directlyInductive M, fun _ ⟨n, hn⟩ => hn ▸ hAll n⟩

private theorem strengthened_iff_all_iter (M : PeanoModel) (φ : M.U → Prop) :
    (∃ ψ : M.U → Prop, StrengthenedInductive M φ ψ) ↔
      ∀ n : Nat, φ (M.iter n M.zero) := by
  constructor
  · rintro ⟨ψ, hInd, hImp⟩ n
    exact hImp (M.iter n M.zero) (directlyInductive_iter M ψ hInd n)
  · intro hAll
    exact ⟨Reach M, reach_universal_strengthening M φ hAll⟩

private theorem requiresStrengthening_iff (M : PeanoModel) (φ : M.U → Prop) :
    RequiresStrengthening M φ ↔
      (∀ n : Nat, φ (M.iter n M.zero)) ∧ ¬ (∀ x : M.U, φ x → φ (M.succ x)) := by
  constructor
  · rintro ⟨hStr, hNotDir⟩
    have hAll : ∀ n : Nat, φ (M.iter n M.zero) :=
      (strengthened_iff_all_iter M φ).mp hStr
    exact ⟨hAll, fun hStep => hNotDir ⟨hAll 0, hStep⟩⟩
  · rintro ⟨hAll, hNotStep⟩
    exact ⟨(strengthened_iff_all_iter M φ).mpr hAll, fun hDir => hNotStep hDir.2⟩

private theorem requiresStrengthening_of_counterexample (M : PeanoModel) (φ : M.U → Prop)
    (hAll : ∀ n : Nat, φ (M.iter n M.zero))
    (hCx : ∃ x : M.U, φ x ∧ ¬ φ (M.succ x)) :
    RequiresStrengthening M φ := by
  rw [requiresStrengthening_iff]
  refine ⟨hAll, ?_⟩
  intro hStep
  obtain ⟨x, hx, hnsx⟩ := hCx
  exact hnsx (hStep x hx)

/-! ### Part 2: Deductive Strengthening & Model-Theoretic Obstruction -/

private theorem strengthenedTh_provAll (T : IndTheory) (φ ψ : T.Pred)
    (hInd : HasIndRule T) (hMP : HasUniversalMP T)
    (hStr : StrengthenedInductiveTh T φ ψ) : T.ProvAll φ :=
  hMP ψ φ (hInd ψ hStr.1) hStr.2

private theorem strengthenedTh_mono (T : IndTheory) (φ ψ ψ' : T.Pred)
    (hTrans : HasImpTrans T) (hDir : DirectlyInductiveTh T ψ')
    (hImp : T.ProvImp ψ' ψ) (hStr : StrengthenedInductiveTh T φ ψ) :
    StrengthenedInductiveTh T φ ψ' :=
  ⟨hDir, hTrans ψ' ψ φ hImp hStr.2⟩

private theorem stepSound_obstruction (T : IndTheory) (M : PeanoModel)
    (eval : T.Pred → M.U → Prop) (φ : T.Pred)
    (hSound : StepSound T M eval)
    (hCx : ∃ x : M.U, eval φ x ∧ ¬ eval φ (M.succ x)) :
    ¬ DirectlyInductiveTh T φ := by
  intro hDir
  obtain ⟨x, hx, hnsx⟩ := hCx
  exact hnsx (hSound φ hDir.2 x hx)

/-! ### Part 3: Concrete Semantic Witnesses on `stdPlusLoop` -/

private theorem stdPlusLoop_iter :
    ∀ n : Nat, stdPlusLoop.iter n stdPlusLoop.zero = Sum.inl n
  | 0 => rfl
  | n + 1 => congrArg stdPlusLoop.succ (stdPlusLoop_iter n)

private theorem ψ_std_directlyInductive : DirectlyInductive stdPlusLoop ψ_std := by
  refine ⟨trivial, ?_⟩
  intro x hx
  cases x with
  | inl _ => exact trivial
  | inr _ => exact False.elim hx

private theorem φ_req_strengthened_by_ψ_std :
    StrengthenedInductive stdPlusLoop φ_req ψ_std := by
  refine ⟨ψ_std_directlyInductive, ?_⟩
  intro x hx
  cases x with
  | inl _ => exact trivial
  | inr _ => exact False.elim hx

private theorem φ_req_requiresStrengthening :
    RequiresStrengthening stdPlusLoop φ_req := by
  apply requiresStrengthening_of_counterexample
  · intro n
    rw [stdPlusLoop_iter n]
    exact trivial
  · refine ⟨Sum.inr ⟨0, by decide⟩, rfl, ?_⟩
    intro h
    have h10 : (1 : Nat) = 0 := h
    cases h10

private theorem ψ_std_not_requiresStrengthening :
    ¬ RequiresStrengthening stdPlusLoop ψ_std :=
  fun h => h.2 ψ_std_directlyInductive

private theorem φ_fail_not_strengthened :
    ¬ ∃ ψ : stdPlusLoop.U → Prop, StrengthenedInductive stdPlusLoop φ_fail ψ := by
  intro hStr
  have h1 : φ_fail (stdPlusLoop.iter 1 stdPlusLoop.zero) :=
    (strengthened_iff_all_iter stdPlusLoop φ_fail).mp hStr 1
  exact h1

/-! ### Part 4: Concrete Syntactic Theory Witness `toyIndTheory` -/

private theorem toyIndTheory_part :
    HasIndRule toyIndTheory ∧ HasUniversalMP toyIndTheory ∧
    HasImpTrans toyIndTheory ∧ StepSound toyIndTheory stdPlusLoop toyEval ∧
    DirectlyInductiveTh toyIndTheory ⟨0, by decide⟩ ∧
    RequiresStrengtheningTh toyIndTheory ⟨1, by decide⟩ ∧
    StrengthenedInductiveTh toyIndTheory ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    toyIndTheory.ProvAll ⟨1, by decide⟩ ∧
    ¬ ∃ ψ : Fin 3, StrengthenedInductiveTh toyIndTheory ⟨2, by decide⟩ ψ := by
  have hInd : HasIndRule toyIndTheory :=
    fun p hDir => directlyInductive_iter stdPlusLoop (toyEval p) hDir
  have hMP : HasUniversalMP toyIndTheory :=
    fun p q hp hpq n => hpq (stdPlusLoop.iter n stdPlusLoop.zero) (hp n)
  have hTrans : HasImpTrans toyIndTheory :=
    fun _ _ _ hab hbc x hx => hbc x (hab x hx)
  have hSound : StepSound toyIndTheory stdPlusLoop toyEval :=
    fun _ hStep => hStep
  have hDir0 : DirectlyInductiveTh toyIndTheory ⟨0, by decide⟩ :=
    ψ_std_directlyInductive
  have hStr10 : StrengthenedInductiveTh toyIndTheory ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    φ_req_strengthened_by_ψ_std
  have hNotDir1 : ¬ DirectlyInductiveTh toyIndTheory ⟨1, by decide⟩ :=
    stepSound_obstruction toyIndTheory stdPlusLoop toyEval ⟨1, by decide⟩ hSound
      ⟨Sum.inr ⟨0, by decide⟩, rfl, fun h => by cases h⟩
  have hReq1 : RequiresStrengtheningTh toyIndTheory ⟨1, by decide⟩ :=
    ⟨⟨⟨0, by decide⟩, hStr10⟩, hNotDir1⟩
  have hAll1 : toyIndTheory.ProvAll ⟨1, by decide⟩ :=
    strengthenedTh_provAll toyIndTheory ⟨1, by decide⟩ ⟨0, by decide⟩ hInd hMP hStr10
  have hNoStr2 : ¬ ∃ ψ : Fin 3, StrengthenedInductiveTh toyIndTheory ⟨2, by decide⟩ ψ := by
    rintro ⟨ψ, hStr⟩
    exact φ_fail_not_strengthened ⟨toyEval ψ, hStr⟩
  exact ⟨hInd, hMP, hTrans, hSound, hDir0, hReq1, hStr10, hAll1, hNoStr2⟩

end OMA.S_mo_258761

theorem OMA.solution : type_of% @OMA.S_mo_258761.main :=
  ⟨⟨OMA.S_mo_258761.strengthened_iff_all_iter,
    OMA.S_mo_258761.reach_universal_strengthening,
    OMA.S_mo_258761.requiresStrengthening_iff,
    OMA.S_mo_258761.requiresStrengthening_of_counterexample⟩,
   ⟨OMA.S_mo_258761.strengthenedTh_provAll,
    OMA.S_mo_258761.strengthenedTh_mono,
    OMA.S_mo_258761.stepSound_obstruction⟩,
   ⟨⟨OMA.S_mo_258761.φ_req_requiresStrengthening,
     OMA.S_mo_258761.φ_req_strengthened_by_ψ_std⟩,
    ⟨OMA.S_mo_258761.ψ_std_directlyInductive,
     OMA.S_mo_258761.ψ_std_not_requiresStrengthening⟩,
    OMA.S_mo_258761.φ_fail_not_strengthened⟩,
   OMA.S_mo_258761.toyIndTheory_part⟩
