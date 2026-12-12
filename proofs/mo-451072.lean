import OMAStatements.S_mo_451072

/-!
# Proof of MathOverflow 451072: Can PA be acyclically complete?

Purely constructive proof of all four parts of `OMA.S_mo_451072.main`:
1. Universal flat star-acyclic reduction (`flattenForm` followed by `starify`).
2. Semantic completeness equivalence (`IsComplete T ↔ IsAcyclicallyComplete T`).
3. Transfer of independence from any sentence separating two models of `T` to a
   flat acyclic sentence separating those same models.
4. Concrete unconditional separation of Robinson arithmetic `Q` via `stdNatStruct`
   and the two-point-at-infinity non-commutative model `qNonCommStruct`, witnessed
   by the rectified, flat, 1-edge acyclic sentence `∀ x ∀ z, z = 0 → z + x = x`.
-/

namespace OMA.P_mo_451072

open OMA.S_mo_451072

/-! ## Section 1: Variable Bounds and Environment Congruence -/

private def termMaxVar : ArithTerm → Nat
  | .zero => 0
  | .var v => v + 1
  | .succ t => termMaxVar t
  | .add t1 t2 => Nat.max (termMaxVar t1) (termMaxVar t2)
  | .mul t1 t2 => Nat.max (termMaxVar t1) (termMaxVar t2)

private def formMaxVar : ArithForm → Nat
  | .eq t1 t2 => Nat.max (termMaxVar t1) (termMaxVar t2)
  | .lt t1 t2 => Nat.max (termMaxVar t1) (termMaxVar t2)
  | .bot => 0
  | .and f1 f2 => Nat.max (formMaxVar f1) (formMaxVar f2)
  | .or f1 f2 => Nat.max (formMaxVar f1) (formMaxVar f2)
  | .imp f1 f2 => Nat.max (formMaxVar f1) (formMaxVar f2)
  | .all w f => Nat.max (w + 1) (formMaxVar f)
  | .ex w f => Nat.max (w + 1) (formMaxVar f)

private theorem termHasVar_lt_maxVar : ∀ {t : ArithTerm} {v : Nat},
    TermHasVar t v → v < termMaxVar t
  | .zero, _, h => False.elim h
  | .var _, _, h => by cases h; exact Nat.lt_succ_self _
  | .succ t, _, h => termHasVar_lt_maxVar (t := t) h
  | .add t1 _, _, Or.inl h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar (t := t1) h) (Nat.le_max_left _ _)
  | .add _ t2, _, Or.inr h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar (t := t2) h) (Nat.le_max_right _ _)
  | .mul t1 _, _, Or.inl h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar (t := t1) h) (Nat.le_max_left _ _)
  | .mul _ t2, _, Or.inr h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar (t := t2) h) (Nat.le_max_right _ _)

private theorem formHasFreeVar_lt_maxVar : ∀ {f : ArithForm} {v : Nat},
    FormHasFreeVar f v → v < formMaxVar f
  | .eq _ _, _, Or.inl h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_max_left _ _)
  | .eq _ _, _, Or.inr h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .lt _ _, _, Or.inl h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_max_left _ _)
  | .lt _ _, _, Or.inr h => Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .bot, _, h => False.elim h
  | .and _ _, _, Or.inl h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_left _ _)
  | .and _ _, _, Or.inr h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .or _ _, _, Or.inl h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_left _ _)
  | .or _ _, _, Or.inr h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .imp _ _, _, Or.inl h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_left _ _)
  | .imp _ _, _, Or.inr h => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .all _ _, _, ⟨_, h⟩ => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_right _ _)
  | .ex _ _, _, ⟨_, h⟩ => Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) (Nat.le_max_right _ _)

private theorem updateEnv_same {α : Type} (ρ : Nat → α) (v : Nat) (d : α) :
    updateEnv ρ v d v = d := by
  change (if v = v then d else ρ v) = d
  exact if_pos rfl

private theorem updateEnv_ne {α : Type} (ρ : Nat → α) {v w : Nat} (h : w ≠ v) (d : α) :
    updateEnv ρ v d w = ρ w := by
  simp only [updateEnv, if_neg h]

private theorem evalTerm_congr (M : ArithStruct) {ρ1 ρ2 : Nat → M.Dom} :
    ∀ {t : ArithTerm}, (∀ v, TermHasVar t v → ρ1 v = ρ2 v) →
      evalTerm M ρ1 t = evalTerm M ρ2 t
  | .zero, _ => rfl
  | .var v, h => h v rfl
  | .succ _, h => congrArg M.succ (evalTerm_congr M h)
  | .add _ _, h =>
      congrArg₂ M.add
        (evalTerm_congr M (fun v hv => h v (Or.inl hv)))
        (evalTerm_congr M (fun v hv => h v (Or.inr hv)))
  | .mul _ _, h =>
      congrArg₂ M.mul
        (evalTerm_congr M (fun v hv => h v (Or.inl hv)))
        (evalTerm_congr M (fun v hv => h v (Or.inr hv)))

private theorem sat_congr (M : ArithStruct) :
    ∀ {f : ArithForm} {ρ1 ρ2 : Nat → M.Dom},
      (∀ v, FormHasFreeVar f v → ρ1 v = ρ2 v) →
      (Sat M ρ1 f ↔ Sat M ρ2 f)
  | .eq t1 t2, _, _, h => by
      have h1 := evalTerm_congr M (t := t1) (fun v hv => h v (Or.inl hv))
      have h2 := evalTerm_congr M (t := t2) (fun v hv => h v (Or.inr hv))
      change evalTerm M _ t1 = evalTerm M _ t2 ↔ evalTerm M _ t1 = evalTerm M _ t2
      rw [h1, h2]
  | .lt t1 t2, _, _, h => by
      have h1 := evalTerm_congr M (t := t1) (fun v hv => h v (Or.inl hv))
      have h2 := evalTerm_congr M (t := t2) (fun v hv => h v (Or.inr hv))
      change M.lt (evalTerm M _ t1) (evalTerm M _ t2) ↔ M.lt (evalTerm M _ t1) (evalTerm M _ t2)
      rw [h1, h2]
  | .bot, _, _, _ => Iff.rfl
  | .and f1 f2, _, _, h =>
      and_congr
        (sat_congr M (f := f1) (fun v hv => h v (Or.inl hv)))
        (sat_congr M (f := f2) (fun v hv => h v (Or.inr hv)))
  | .or f1 f2, _, _, h =>
      or_congr
        (sat_congr M (f := f1) (fun v hv => h v (Or.inl hv)))
        (sat_congr M (f := f2) (fun v hv => h v (Or.inr hv)))
  | .imp f1 f2, _, _, h =>
      imp_congr
        (sat_congr M (f := f1) (fun v hv => h v (Or.inl hv)))
        (sat_congr M (f := f2) (fun v hv => h v (Or.inr hv)))
  | .all w f, ρ1, ρ2, h => by
      constructor
      · intro hall d
        refine (sat_congr M (f := f) (ρ1 := updateEnv ρ1 w d) (ρ2 := updateEnv ρ2 w d) ?_).mp (hall d)
        intro v hv
        by_cases hvw : v = w
        · subst hvw; rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ hvw, updateEnv_ne _ hvw]; exact h v ⟨hvw, hv⟩
      · intro hall d
        refine (sat_congr M (f := f) (ρ1 := updateEnv ρ1 w d) (ρ2 := updateEnv ρ2 w d) ?_).mpr (hall d)
        intro v hv
        by_cases hvw : v = w
        · subst hvw; rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ hvw, updateEnv_ne _ hvw]; exact h v ⟨hvw, hv⟩
  | .ex w f, ρ1, ρ2, h => by
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d, (sat_congr M (f := f) (ρ1 := updateEnv ρ1 w d) (ρ2 := updateEnv ρ2 w d) ?_).mp hd⟩
        intro v hv
        by_cases hvw : v = w
        · subst hvw; rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ hvw, updateEnv_ne _ hvw]; exact h v ⟨hvw, hv⟩
      · rintro ⟨d, hd⟩
        refine ⟨d, (sat_congr M (f := f) (ρ1 := updateEnv ρ1 w d) (ρ2 := updateEnv ρ2 w d) ?_).mpr hd⟩
        intro v hv
        by_cases hvw : v = w
        · subst hvw; rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ hvw, updateEnv_ne _ hvw]; exact h v ⟨hvw, hv⟩

private theorem evalTerm_update_of_not_hasVar (M : ArithStruct) (ρ : Nat → M.Dom)
    {t : ArithTerm} {v : Nat} (d : M.Dom) (hv : ¬ TermHasVar t v) :
    evalTerm M (updateEnv ρ v d) t = evalTerm M ρ t :=
  evalTerm_congr M (fun w hw => updateEnv_ne ρ (fun (h : w = v) => hv (h ▸ hw)) d)

private theorem sat_update_of_not_free (M : ArithStruct) (ρ : Nat → M.Dom)
    {f : ArithForm} {v : Nat} (d : M.Dom) (hv : ¬ FormHasFreeVar f v) :
    Sat M (updateEnv ρ v d) f ↔ Sat M ρ f :=
  sat_congr M (fun w hw => updateEnv_ne ρ (fun (h : w = v) => hv (h ▸ hw)) d)

/-! ## Section 2: Flat Term and Formula Reduction -/

private def flattenTerm : ArithTerm → Nat → Nat → ArithForm × Nat
  | .zero, target, next => (.eq .zero (.var target), next)
  | .var v, target, next => (.eq (.var v) (.var target), next)
  | .succ t1, target, next =>
      let v1 := next
      let r1 := flattenTerm t1 v1 (next + 1)
      (.ex v1 (.and r1.1 (.eq (.succ (.var v1)) (.var target))), r1.2)
  | .add t1 t2, target, next =>
      let v1 := next
      let r1 := flattenTerm t1 v1 (next + 1)
      let v2 := r1.2
      let r2 := flattenTerm t2 v2 (r1.2 + 1)
      (.ex v1 (.ex v2 (.and r1.1 (.and r2.1 (.eq (.add (.var v1) (.var v2)) (.var target))))), r2.2)
  | .mul t1 t2, target, next =>
      let v1 := next
      let r1 := flattenTerm t1 v1 (next + 1)
      let v2 := r1.2
      let r2 := flattenTerm t2 v2 (r1.2 + 1)
      (.ex v1 (.ex v2 (.and r1.1 (.and r2.1 (.eq (.mul (.var v1) (.var v2)) (.var target))))), r2.2)

private theorem flattenTerm_spec : ∀ (t : ArithTerm) (target next : Nat),
    termMaxVar t ≤ next →
    target < next →
    next ≤ (flattenTerm t target next).2 ∧
    IsFlatAtom (flattenTerm t target next).1 ∧
    formMaxVar (flattenTerm t target next).1 ≤ (flattenTerm t target next).2 ∧
    (∀ v, FormHasFreeVar (flattenTerm t target next).1 v ↔ TermHasVar t v ∨ v = target) ∧
    (∀ (M : ArithStruct) (ρ : Nat → M.Dom),
      Sat M ρ (flattenTerm t target next).1 ↔ evalTerm M ρ t = ρ target)
  | .zero, target, next, _, htn => by
      refine ⟨Nat.le_refl _, ⟨trivial, Or.inr ⟨target, rfl⟩⟩, ?_, ?_, ?_⟩
      · exact Nat.max_le.mpr ⟨Nat.zero_le _, htn⟩
      · intro v
        constructor
        · rintro (h | h)
          · exact False.elim h
          · exact Or.inr h.symm
        · rintro (h | rfl)
          · exact False.elim h
          · exact Or.inr rfl
      · intro M ρ; exact Iff.rfl
  | .var u, target, next, hmax, htn => by
      refine ⟨Nat.le_refl _, ⟨trivial, Or.inr ⟨target, rfl⟩⟩, ?_, ?_, ?_⟩
      · exact Nat.max_le.mpr ⟨hmax, htn⟩
      · intro v
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr h.symm
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr rfl
      · intro M ρ; exact Iff.rfl
  | .succ t1, target, next, hmax, htn => by
      have ih := flattenTerm_spec t1 next (next + 1) (Nat.le_trans hmax (Nat.le_succ _)) (Nat.lt_succ_self _)
      rcases ih with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      refine ⟨Nat.le_trans (Nat.le_succ _) hle1, ⟨hflat1, trivial, Or.inr ⟨target, rfl⟩⟩, ?_, ?_, ?_⟩
      · refine Nat.max_le.mpr ⟨hle1, Nat.max_le.mpr ⟨hmax1, ?_⟩⟩
        exact Nat.max_le.mpr ⟨hle1, Nat.le_trans htn (Nat.le_trans (Nat.le_succ _) hle1)⟩
      · intro v
        constructor
        · rintro ⟨hne, h1 | h2 | h3⟩
          · rcases (hfree1 v).mp h1 with ht | rfl
            · exact Or.inl ht
            · exact False.elim (hne rfl)
          · exact False.elim (hne h2.symm)
          · exact Or.inr h3.symm
        · rintro (ht | rfl)
          · have hlt : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht) hmax
            exact ⟨Nat.ne_of_lt hlt, Or.inl ((hfree1 v).mpr (Or.inl ht))⟩
          · exact ⟨Nat.ne_of_lt htn, Or.inr (Or.inr rfl)⟩
      · intro M ρ
        constructor
        · rintro ⟨d1, h1, h2⟩
          have hd1 : evalTerm M (updateEnv ρ next d1) t1 = d1 := by
            have := (hsat1 M (updateEnv ρ next d1)).mp h1
            rw [updateEnv_same] at this
            exact this
          have ht1 : evalTerm M (updateEnv ρ next d1) t1 = evalTerm M ρ t1 :=
            evalTerm_update_of_not_hasVar M ρ d1 (fun h => Nat.lt_irrefl next (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hmax))
          rw [ht1] at hd1
          have h2' : M.succ d1 = ρ target := by
            change M.succ (updateEnv ρ next d1 next) = updateEnv ρ next d1 target at h2
            rw [updateEnv_same, updateEnv_ne ρ (Nat.ne_of_lt htn)] at h2
            exact h2
          rw [← hd1] at h2'
          exact h2'
        · intro heq
          refine ⟨evalTerm M ρ t1, ?_, ?_⟩
          · refine (hsat1 M (updateEnv ρ next (evalTerm M ρ t1))).mpr ?_
            rw [updateEnv_same]
            exact evalTerm_update_of_not_hasVar M ρ _ (fun h => Nat.lt_irrefl next (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hmax))
          · change M.succ (updateEnv ρ next (evalTerm M ρ t1) next) = updateEnv ρ next (evalTerm M ρ t1) target
            rw [updateEnv_same, updateEnv_ne ρ (Nat.ne_of_lt htn)]
            exact heq
  | .add t1 t2, target, next, hmax, htn => by
      have hm1 : termMaxVar t1 ≤ next := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hm2 : termMaxVar t2 ≤ next := Nat.le_trans (Nat.le_max_right _ _) hmax
      have ih1 := flattenTerm_spec t1 next (next + 1) (Nat.le_trans hm1 (Nat.le_succ _)) (Nat.lt_succ_self _)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenTerm t1 next (next + 1)
      have hm2' : termMaxVar t2 ≤ r1.2 + 1 :=
        Nat.le_trans hm2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle1 (Nat.le_succ _)))
      have ih2 := flattenTerm_spec t2 r1.2 (r1.2 + 1) hm2' (Nat.lt_succ_self _)
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      let r2 := flattenTerm t2 r1.2 (r1.2 + 1)
      have hnext_lt_r1 : next < r1.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle1
      have hnext_le_r2 : next ≤ r2.2 := Nat.le_trans (Nat.le_of_lt hnext_lt_r1) (Nat.le_trans (Nat.le_succ _) hle2)
      have hr1_lt_r2 : r1.2 < r2.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle2
      refine ⟨hnext_le_r2, ⟨hflat1, hflat2, trivial, Or.inr ⟨target, rfl⟩⟩, ?_, ?_, ?_⟩
      · refine Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2),
          Nat.max_le.mpr ⟨hle2, Nat.max_le.mpr ⟨Nat.le_trans hmax1 (Nat.le_trans (Nat.le_succ _) hle2),
            Nat.max_le.mpr ⟨hmax2, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2), hle2⟩,
              Nat.le_trans htn hnext_le_r2⟩⟩⟩⟩⟩
      · intro v
        constructor
        · rintro ⟨hne1, hne2, h1 | h2 | h3⟩
          · rcases (hfree1 v).mp h1 with ht1 | rfl
            · exact Or.inl (Or.inl ht1)
            · exact False.elim (hne1 rfl)
          · rcases (hfree2 v).mp h2 with ht2 | rfl
            · exact Or.inl (Or.inr ht2)
            · exact False.elim (hne2 rfl)
          · rcases h3 with (h3a | h3b) | h3c
            · exact False.elim (hne1 h3a.symm)
            · exact False.elim (hne2 h3b.symm)
            · exact Or.inr h3c.symm
        · rintro ((ht1 | ht2) | rfl)
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht1) hm1
            have hlt2 : v < r1.2 := Nat.lt_trans hlt1 hnext_lt_r1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt hlt2, Or.inl ((hfree1 v).mpr (Or.inl ht1))⟩
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht2) hm2
            have hlt2 : v < r1.2 := Nat.lt_trans hlt1 hnext_lt_r1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt hlt2, Or.inr (Or.inl ((hfree2 v).mpr (Or.inl ht2)))⟩
          · have hlt2 : v < r1.2 := Nat.lt_trans htn hnext_lt_r1
            exact ⟨Nat.ne_of_lt htn, Nat.ne_of_lt hlt2, Or.inr (Or.inr (Or.inr rfl))⟩
      · intro M ρ
        have hnot1_r1 : ¬ FormHasFreeVar r1.1 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) hmax1)
        have ht1_not_next : ¬ TermHasVar t1 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm1)
        have ht2_not_next : ¬ TermHasVar t2 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm2)
        have ht2_not_r1 : ¬ TermHasVar t2 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans hm2 (Nat.le_of_lt hnext_lt_r1)))
        constructor
        · rintro ⟨d1, d2, h1, h2, h3⟩
          have h1' := (sat_update_of_not_free M (updateEnv ρ next d1) d2 hnot1_r1).mp h1
          have hd1 : evalTerm M ρ t1 = d1 := by
            have := (hsat1 M (updateEnv ρ next d1)).mp h1'
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ d1 ht1_not_next] at this
            exact this
          have hd2 : evalTerm M ρ t2 = d2 := by
            have := (hsat2 M (updateEnv (updateEnv ρ next d1) r1.2 d2)).mp h2
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ d2 ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ d1 ht2_not_next] at this
            exact this
          change M.add (updateEnv (updateEnv ρ next d1) r1.2 d2 next)
            (updateEnv (updateEnv ρ next d1) r1.2 d2 r1.2) =
            updateEnv (updateEnv ρ next d1) r1.2 d2 target at h3
          rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same,
              updateEnv_ne _ (Nat.ne_of_lt (Nat.lt_trans htn hnext_lt_r1)),
              updateEnv_ne _ (Nat.ne_of_lt htn)] at h3
          rw [← hd1, ← hd2] at h3
          exact h3
        · intro heq
          refine ⟨evalTerm M ρ t1, evalTerm M ρ t2, ?_, ?_, ?_⟩
          · refine (sat_update_of_not_free M (updateEnv ρ next (evalTerm M ρ t1)) (evalTerm M ρ t2) hnot1_r1).mpr ?_
            refine (hsat1 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ _ ht1_not_next]
          · refine (hsat2 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ _ ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ _ ht2_not_next]
          · change M.add (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) next)
              (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) r1.2) =
              updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) target
            rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same,
                updateEnv_ne _ (Nat.ne_of_lt (Nat.lt_trans htn hnext_lt_r1)),
                updateEnv_ne _ (Nat.ne_of_lt htn)]
            exact heq
  | .mul t1 t2, target, next, hmax, htn => by
      have hm1 : termMaxVar t1 ≤ next := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hm2 : termMaxVar t2 ≤ next := Nat.le_trans (Nat.le_max_right _ _) hmax
      have ih1 := flattenTerm_spec t1 next (next + 1) (Nat.le_trans hm1 (Nat.le_succ _)) (Nat.lt_succ_self _)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenTerm t1 next (next + 1)
      have hm2' : termMaxVar t2 ≤ r1.2 + 1 :=
        Nat.le_trans hm2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle1 (Nat.le_succ _)))
      have ih2 := flattenTerm_spec t2 r1.2 (r1.2 + 1) hm2' (Nat.lt_succ_self _)
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      let r2 := flattenTerm t2 r1.2 (r1.2 + 1)
      have hnext_lt_r1 : next < r1.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle1
      have hnext_le_r2 : next ≤ r2.2 := Nat.le_trans (Nat.le_of_lt hnext_lt_r1) (Nat.le_trans (Nat.le_succ _) hle2)
      refine ⟨hnext_le_r2, ⟨hflat1, hflat2, trivial, Or.inr ⟨target, rfl⟩⟩, ?_, ?_, ?_⟩
      · refine Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2),
          Nat.max_le.mpr ⟨hle2, Nat.max_le.mpr ⟨Nat.le_trans hmax1 (Nat.le_trans (Nat.le_succ _) hle2),
            Nat.max_le.mpr ⟨hmax2, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2), hle2⟩,
              Nat.le_trans htn hnext_le_r2⟩⟩⟩⟩⟩
      · intro v
        constructor
        · rintro ⟨hne1, hne2, h1 | h2 | h3⟩
          · rcases (hfree1 v).mp h1 with ht1 | rfl
            · exact Or.inl (Or.inl ht1)
            · exact False.elim (hne1 rfl)
          · rcases (hfree2 v).mp h2 with ht2 | rfl
            · exact Or.inl (Or.inr ht2)
            · exact False.elim (hne2 rfl)
          · rcases h3 with (h3a | h3b) | h3c
            · exact False.elim (hne1 h3a.symm)
            · exact False.elim (hne2 h3b.symm)
            · exact Or.inr h3c.symm
        · rintro ((ht1 | ht2) | rfl)
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht1) hm1
            have hlt2 : v < r1.2 := Nat.lt_trans hlt1 hnext_lt_r1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt hlt2, Or.inl ((hfree1 v).mpr (Or.inl ht1))⟩
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht2) hm2
            have hlt2 : v < r1.2 := Nat.lt_trans hlt1 hnext_lt_r1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt hlt2, Or.inr (Or.inl ((hfree2 v).mpr (Or.inl ht2)))⟩
          · have hlt2 : v < r1.2 := Nat.lt_trans htn hnext_lt_r1
            exact ⟨Nat.ne_of_lt htn, Nat.ne_of_lt hlt2, Or.inr (Or.inr (Or.inr rfl))⟩
      · intro M ρ
        have hnot1_r1 : ¬ FormHasFreeVar r1.1 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) hmax1)
        have ht1_not_next : ¬ TermHasVar t1 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm1)
        have ht2_not_next : ¬ TermHasVar t2 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm2)
        have ht2_not_r1 : ¬ TermHasVar t2 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans hm2 (Nat.le_of_lt hnext_lt_r1)))
        constructor
        · rintro ⟨d1, d2, h1, h2, h3⟩
          have h1' := (sat_update_of_not_free M (updateEnv ρ next d1) d2 hnot1_r1).mp h1
          have hd1 : evalTerm M ρ t1 = d1 := by
            have := (hsat1 M (updateEnv ρ next d1)).mp h1'
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ d1 ht1_not_next] at this
            exact this
          have hd2 : evalTerm M ρ t2 = d2 := by
            have := (hsat2 M (updateEnv (updateEnv ρ next d1) r1.2 d2)).mp h2
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ d2 ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ d1 ht2_not_next] at this
            exact this
          change M.mul (updateEnv (updateEnv ρ next d1) r1.2 d2 next)
            (updateEnv (updateEnv ρ next d1) r1.2 d2 r1.2) =
            updateEnv (updateEnv ρ next d1) r1.2 d2 target at h3
          rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same,
              updateEnv_ne _ (Nat.ne_of_lt (Nat.lt_trans htn hnext_lt_r1)),
              updateEnv_ne _ (Nat.ne_of_lt htn)] at h3
          rw [← hd1, ← hd2] at h3
          exact h3
        · intro heq
          refine ⟨evalTerm M ρ t1, evalTerm M ρ t2, ?_, ?_, ?_⟩
          · refine (sat_update_of_not_free M (updateEnv ρ next (evalTerm M ρ t1)) (evalTerm M ρ t2) hnot1_r1).mpr ?_
            refine (hsat1 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ _ ht1_not_next]
          · refine (hsat2 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ _ ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ _ ht2_not_next]
          · change M.mul (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) next)
              (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) r1.2) =
              updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) target
            rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same,
                updateEnv_ne _ (Nat.ne_of_lt (Nat.lt_trans htn hnext_lt_r1)),
                updateEnv_ne _ (Nat.ne_of_lt htn)]
            exact heq

private def flattenForm : ArithForm → Nat → ArithForm × Nat
  | .eq t1 t2, next =>
      let v1 := next
      let r1 := flattenTerm t1 v1 (next + 1)
      let v2 := r1.2
      let r2 := flattenTerm t2 v2 (r1.2 + 1)
      (.ex v1 (.ex v2 (.and r1.1 (.and r2.1 (.eq (.var v1) (.var v2))))), r2.2)
  | .lt t1 t2, next =>
      let v1 := next
      let r1 := flattenTerm t1 v1 (next + 1)
      let v2 := r1.2
      let r2 := flattenTerm t2 v2 (r1.2 + 1)
      (.ex v1 (.ex v2 (.and r1.1 (.and r2.1 (.lt (.var v1) (.var v2))))), r2.2)
  | .bot, next => (.bot, next)
  | .and f1 f2, next =>
      let r1 := flattenForm f1 next
      let r2 := flattenForm f2 r1.2
      (.and r1.1 r2.1, r2.2)
  | .or f1 f2, next =>
      let r1 := flattenForm f1 next
      let r2 := flattenForm f2 r1.2
      (.or r1.1 r2.1, r2.2)
  | .imp f1 f2, next =>
      let r1 := flattenForm f1 next
      let r2 := flattenForm f2 r1.2
      (.imp r1.1 r2.1, r2.2)
  | .all w f, next =>
      let r := flattenForm f next
      (.all w r.1, r.2)
  | .ex w f, next =>
      let r := flattenForm f next
      (.ex w r.1, r.2)

private theorem flattenForm_spec : ∀ (f : ArithForm) (next : Nat),
    formMaxVar f ≤ next →
    next ≤ (flattenForm f next).2 ∧
    IsFlatAtom (flattenForm f next).1 ∧
    formMaxVar (flattenForm f next).1 ≤ (flattenForm f next).2 ∧
    (∀ v, FormHasFreeVar (flattenForm f next).1 v ↔ FormHasFreeVar f v) ∧
    (∀ (M : ArithStruct) (ρ : Nat → M.Dom),
      Sat M ρ (flattenForm f next).1 ↔ Sat M ρ f)
  | .eq t1 t2, next, hmax => by
      have hm1 : termMaxVar t1 ≤ next := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hm2 : termMaxVar t2 ≤ next := Nat.le_trans (Nat.le_max_right _ _) hmax
      have ih1 := flattenTerm_spec t1 next (next + 1) (Nat.le_trans hm1 (Nat.le_succ _)) (Nat.lt_succ_self _)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenTerm t1 next (next + 1)
      have hm2' : termMaxVar t2 ≤ r1.2 + 1 :=
        Nat.le_trans hm2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle1 (Nat.le_succ _)))
      have ih2 := flattenTerm_spec t2 r1.2 (r1.2 + 1) hm2' (Nat.lt_succ_self _)
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      let r2 := flattenTerm t2 r1.2 (r1.2 + 1)
      have hnext_lt_r1 : next < r1.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle1
      have hnext_le_r2 : next ≤ r2.2 := Nat.le_trans (Nat.le_of_lt hnext_lt_r1) (Nat.le_trans (Nat.le_succ _) hle2)
      refine ⟨hnext_le_r2, ⟨hflat1, hflat2, trivial, Or.inr ⟨r1.2, rfl⟩⟩, ?_, ?_, ?_⟩
      · refine Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2),
          Nat.max_le.mpr ⟨hle2, Nat.max_le.mpr ⟨Nat.le_trans hmax1 (Nat.le_trans (Nat.le_succ _) hle2),
            Nat.max_le.mpr ⟨hmax2, Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2), hle2⟩⟩⟩⟩⟩
      · intro v
        constructor
        · rintro ⟨hne1, hne2, h1 | h2 | h3⟩
          · rcases (hfree1 v).mp h1 with ht1 | rfl
            · exact Or.inl ht1
            · exact False.elim (hne1 rfl)
          · rcases (hfree2 v).mp h2 with ht2 | rfl
            · exact Or.inr ht2
            · exact False.elim (hne2 rfl)
          · rcases h3 with h3a | h3b
            · exact False.elim (hne1 h3a.symm)
            · exact False.elim (hne2 h3b.symm)
        · rintro (ht1 | ht2)
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht1) hm1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt (Nat.lt_trans hlt1 hnext_lt_r1), Or.inl ((hfree1 v).mpr (Or.inl ht1))⟩
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht2) hm2
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt (Nat.lt_trans hlt1 hnext_lt_r1), Or.inr (Or.inl ((hfree2 v).mpr (Or.inl ht2)))⟩
      · intro M ρ
        have hnot1_r1 : ¬ FormHasFreeVar r1.1 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) hmax1)
        have ht1_not_next : ¬ TermHasVar t1 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm1)
        have ht2_not_next : ¬ TermHasVar t2 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm2)
        have ht2_not_r1 : ¬ TermHasVar t2 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans hm2 (Nat.le_of_lt hnext_lt_r1)))
        constructor
        · rintro ⟨d1, d2, h1, h2, h3⟩
          have h1' := (sat_update_of_not_free M (updateEnv ρ next d1) d2 hnot1_r1).mp h1
          have hd1 : evalTerm M ρ t1 = d1 := by
            have := (hsat1 M (updateEnv ρ next d1)).mp h1'
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ d1 ht1_not_next] at this
            exact this
          have hd2 : evalTerm M ρ t2 = d2 := by
            have := (hsat2 M (updateEnv (updateEnv ρ next d1) r1.2 d2)).mp h2
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ d2 ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ d1 ht2_not_next] at this
            exact this
          change updateEnv (updateEnv ρ next d1) r1.2 d2 next =
            updateEnv (updateEnv ρ next d1) r1.2 d2 r1.2 at h3
          rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same] at h3
          exact hd1.trans (h3.trans hd2.symm)
        · intro heq
          refine ⟨evalTerm M ρ t1, evalTerm M ρ t2, ?_, ?_, ?_⟩
          · refine (sat_update_of_not_free M (updateEnv ρ next (evalTerm M ρ t1)) (evalTerm M ρ t2) hnot1_r1).mpr ?_
            refine (hsat1 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ _ ht1_not_next]
          · refine (hsat2 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ _ ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ _ ht2_not_next]
          · change updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) next =
              updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) r1.2
            rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same]
            exact heq
  | .lt t1 t2, next, hmax => by
      have hm1 : termMaxVar t1 ≤ next := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hm2 : termMaxVar t2 ≤ next := Nat.le_trans (Nat.le_max_right _ _) hmax
      have ih1 := flattenTerm_spec t1 next (next + 1) (Nat.le_trans hm1 (Nat.le_succ _)) (Nat.lt_succ_self _)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenTerm t1 next (next + 1)
      have hm2' : termMaxVar t2 ≤ r1.2 + 1 :=
        Nat.le_trans hm2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle1 (Nat.le_succ _)))
      have ih2 := flattenTerm_spec t2 r1.2 (r1.2 + 1) hm2' (Nat.lt_succ_self _)
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      let r2 := flattenTerm t2 r1.2 (r1.2 + 1)
      have hnext_lt_r1 : next < r1.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle1
      have hnext_le_r2 : next ≤ r2.2 := Nat.le_trans (Nat.le_of_lt hnext_lt_r1) (Nat.le_trans (Nat.le_succ _) hle2)
      refine ⟨hnext_le_r2, ⟨hflat1, hflat2, trivial, ⟨r1.2, rfl⟩⟩, ?_, ?_, ?_⟩
      · refine Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2),
          Nat.max_le.mpr ⟨hle2, Nat.max_le.mpr ⟨Nat.le_trans hmax1 (Nat.le_trans (Nat.le_succ _) hle2),
            Nat.max_le.mpr ⟨hmax2, Nat.max_le.mpr ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_succ _) hle2), hle2⟩⟩⟩⟩⟩
      · intro v
        constructor
        · rintro ⟨hne1, hne2, h1 | h2 | h3⟩
          · rcases (hfree1 v).mp h1 with ht1 | rfl
            · exact Or.inl ht1
            · exact False.elim (hne1 rfl)
          · rcases (hfree2 v).mp h2 with ht2 | rfl
            · exact Or.inr ht2
            · exact False.elim (hne2 rfl)
          · rcases h3 with h3a | h3b
            · exact False.elim (hne1 h3a.symm)
            · exact False.elim (hne2 h3b.symm)
        · rintro (ht1 | ht2)
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht1) hm1
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt (Nat.lt_trans hlt1 hnext_lt_r1), Or.inl ((hfree1 v).mpr (Or.inl ht1))⟩
          · have hlt1 : v < next := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar ht2) hm2
            exact ⟨Nat.ne_of_lt hlt1, Nat.ne_of_lt (Nat.lt_trans hlt1 hnext_lt_r1), Or.inr (Or.inl ((hfree2 v).mpr (Or.inl ht2)))⟩
      · intro M ρ
        have hnot1_r1 : ¬ FormHasFreeVar r1.1 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (formHasFreeVar_lt_maxVar h) hmax1)
        have ht1_not_next : ¬ TermHasVar t1 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm1)
        have ht2_not_next : ¬ TermHasVar t2 next := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) hm2)
        have ht2_not_r1 : ¬ TermHasVar t2 r1.2 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans hm2 (Nat.le_of_lt hnext_lt_r1)))
        constructor
        · rintro ⟨d1, d2, h1, h2, h3⟩
          have h1' := (sat_update_of_not_free M (updateEnv ρ next d1) d2 hnot1_r1).mp h1
          have hd1 : evalTerm M ρ t1 = d1 := by
            have := (hsat1 M (updateEnv ρ next d1)).mp h1'
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ d1 ht1_not_next] at this
            exact this
          have hd2 : evalTerm M ρ t2 = d2 := by
            have := (hsat2 M (updateEnv (updateEnv ρ next d1) r1.2 d2)).mp h2
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ d2 ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ d1 ht2_not_next] at this
            exact this
          change M.lt (updateEnv (updateEnv ρ next d1) r1.2 d2 next)
            (updateEnv (updateEnv ρ next d1) r1.2 d2 r1.2) at h3
          rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same] at h3
          rw [← hd1, ← hd2] at h3
          exact h3
        · intro hlt
          refine ⟨evalTerm M ρ t1, evalTerm M ρ t2, ?_, ?_, ?_⟩
          · refine (sat_update_of_not_free M (updateEnv ρ next (evalTerm M ρ t1)) (evalTerm M ρ t2) hnot1_r1).mpr ?_
            refine (hsat1 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M ρ _ ht1_not_next]
          · refine (hsat2 M _).mpr ?_
            rw [updateEnv_same, evalTerm_update_of_not_hasVar M _ _ ht2_not_r1,
                evalTerm_update_of_not_hasVar M _ _ ht2_not_next]
          · change M.lt (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) next)
              (updateEnv (updateEnv ρ next (evalTerm M ρ t1)) r1.2 (evalTerm M ρ t2) r1.2)
            rw [updateEnv_ne _ (Nat.ne_of_lt hnext_lt_r1), updateEnv_same, updateEnv_same]
            exact hlt
  | .bot, next, _ =>
      ⟨Nat.le_refl _, trivial, Nat.zero_le _, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | .and f1 f2, next, hmax => by
      have ih1 := flattenForm_spec f1 next (Nat.le_trans (Nat.le_max_left _ _) hmax)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenForm f1 next
      have ih2 := flattenForm_spec f2 r1.2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hmax hle1))
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      exact ⟨Nat.le_trans hle1 hle2, ⟨hflat1, hflat2⟩,
        Nat.max_le.mpr ⟨Nat.le_trans hmax1 hle2, hmax2⟩,
        fun v => or_congr (hfree1 v) (hfree2 v),
        fun M ρ => and_congr (hsat1 M ρ) (hsat2 M ρ)⟩
  | .or f1 f2, next, hmax => by
      have ih1 := flattenForm_spec f1 next (Nat.le_trans (Nat.le_max_left _ _) hmax)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenForm f1 next
      have ih2 := flattenForm_spec f2 r1.2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hmax hle1))
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      exact ⟨Nat.le_trans hle1 hle2, ⟨hflat1, hflat2⟩,
        Nat.max_le.mpr ⟨Nat.le_trans hmax1 hle2, hmax2⟩,
        fun v => or_congr (hfree1 v) (hfree2 v),
        fun M ρ => or_congr (hsat1 M ρ) (hsat2 M ρ)⟩
  | .imp f1 f2, next, hmax => by
      have ih1 := flattenForm_spec f1 next (Nat.le_trans (Nat.le_max_left _ _) hmax)
      rcases ih1 with ⟨hle1, hflat1, hmax1, hfree1, hsat1⟩
      let r1 := flattenForm f1 next
      have ih2 := flattenForm_spec f2 r1.2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hmax hle1))
      rcases ih2 with ⟨hle2, hflat2, hmax2, hfree2, hsat2⟩
      exact ⟨Nat.le_trans hle1 hle2, ⟨hflat1, hflat2⟩,
        Nat.max_le.mpr ⟨Nat.le_trans hmax1 hle2, hmax2⟩,
        fun v => or_congr (hfree1 v) (hfree2 v),
        fun M ρ => imp_congr (hsat1 M ρ) (hsat2 M ρ)⟩
  | .all w f, next, hmax => by
      have ih := flattenForm_spec f next (Nat.le_trans (Nat.le_max_right _ _) hmax)
      rcases ih with ⟨hle, hflat, hmax', hfree, hsat⟩
      exact ⟨hle, hflat,
        Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hmax hle), hmax'⟩,
        fun v => and_congr Iff.rfl (hfree v),
        fun M ρ => forall_congr' (fun d => hsat M (updateEnv ρ w d))⟩
  | .ex w f, next, hmax => by
      have ih := flattenForm_spec f next (Nat.le_trans (Nat.le_max_right _ _) hmax)
      rcases ih with ⟨hle, hflat, hmax', hfree, hsat⟩
      exact ⟨hle, hflat,
        Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hmax hle), hmax'⟩,
        fun v => and_congr Iff.rfl (hfree v),
        fun M ρ => exists_congr (fun d => hsat M (updateEnv ρ w d))⟩

/-! ## Section 3: Starification and Acyclicity -/

private def starify (hub : Nat) : ArithForm → ArithForm
  | .eq t1 t2 =>
      .all hub (.and (.imp (.eq t1 (.var hub)) (.eq t2 (.var hub)))
                     (.imp (.eq t2 (.var hub)) (.eq t1 (.var hub))))
  | .lt t1 t2 =>
      .all hub (.imp (.eq t2 (.var hub)) (.lt t1 (.var hub)))
  | .bot => .bot
  | .and f1 f2 => .and (starify hub f1) (starify hub f2)
  | .or f1 f2 => .or (starify hub f1) (starify hub f2)
  | .imp f1 f2 => .imp (starify hub f1) (starify hub f2)
  | .all w f => .all w (starify hub f)
  | .ex w f => .ex w (starify hub f)

private theorem starify_isFlat (hub : Nat) : ∀ (f : ArithForm),
    IsFlatAtom f → IsFlatAtom (starify hub f)
  | .eq _ t2, ⟨hf1, h2⟩ => by
      have hf2 : IsFlatTerm t2 := by
        rcases h2 with rfl | ⟨_, rfl⟩ <;> trivial
      exact ⟨⟨⟨hf1, Or.inr ⟨hub, rfl⟩⟩, ⟨hf2, Or.inr ⟨hub, rfl⟩⟩⟩,
             ⟨⟨hf2, Or.inr ⟨hub, rfl⟩⟩, ⟨hf1, Or.inr ⟨hub, rfl⟩⟩⟩⟩
  | .lt _ t2, ⟨hf1, ⟨_, h2⟩⟩ => by
      subst h2
      exact ⟨⟨trivial, Or.inr ⟨hub, rfl⟩⟩, ⟨hf1, ⟨hub, rfl⟩⟩⟩
  | .bot, _ => trivial
  | .and f1 f2, ⟨h1, h2⟩ => ⟨starify_isFlat hub f1 h1, starify_isFlat hub f2 h2⟩
  | .or f1 f2, ⟨h1, h2⟩ => ⟨starify_isFlat hub f1 h1, starify_isFlat hub f2 h2⟩
  | .imp f1 f2, ⟨h1, h2⟩ => ⟨starify_isFlat hub f1 h1, starify_isFlat hub f2 h2⟩
  | .all _ f, h => starify_isFlat hub f h
  | .ex _ f, h => starify_isFlat hub f h

private theorem starify_edges (hub : Nat) : ∀ (f : ArithForm) (u v : Nat),
    AcrossEdge (starify hub f) u v → u = hub ∨ v = hub
  | .eq _ _, _, _, h => by
      rcases h with (⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩ | ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩) |
                    (⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩ | ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩)
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
  | .lt _ _, _, _, h => by
      rcases h with ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩ | ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
  | .bot, _, _, h => False.elim h
  | .and f1 f2, u, v, Or.inl h => starify_edges hub f1 u v h
  | .and f1 f2, u, v, Or.inr h => starify_edges hub f2 u v h
  | .or f1 f2, u, v, Or.inl h => starify_edges hub f1 u v h
  | .or f1 f2, u, v, Or.inr h => starify_edges hub f2 u v h
  | .imp f1 f2, u, v, Or.inl h => starify_edges hub f1 u v h
  | .imp f1 f2, u, v, Or.inr h => starify_edges hub f2 u v h
  | .all _ f, u, v, h => starify_edges hub f u v h
  | .ex _ f, u, v, h => starify_edges hub f u v h

private theorem starGraph_isAcyclic {f : ArithForm} (hstar : IsStarGraph f) : IsAcyclic f := by
  rcases hstar with ⟨hub, hhub⟩
  intro c ⟨hlen, hnodup, hadj, hwrap⟩
  have h0 : 0 < c.length := Nat.lt_of_lt_of_le (by decide) hlen
  have h1 : 1 < c.length := Nat.lt_of_lt_of_le (by decide) hlen
  have h2 : 2 < c.length := Nat.lt_of_lt_of_le (by decide) hlen
  have hne : ∀ {i j : Nat} (hi : i < c.length) (hj : j < c.length), i ≠ j → c[i] ≠ c[j] := by
    have aux : ∀ (l : List Nat), l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
        i ≠ j → l[i] ≠ l[j] := by
      intro l
      induction l with
      | nil => intro _ i _ hi; cases hi
      | cons a as ih =>
          intro hnd i j hi hj hij
          rcases List.pairwise_cons.mp hnd with ⟨ha, hnd'⟩
          cases i with
          | zero =>
              cases j with
              | zero => exact False.elim (hij rfl)
              | succ j' => exact ha (as[j']'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
          | succ i' =>
              cases j with
              | zero => exact fun heq => ha (as[i']'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem _) heq.symm
              | succ j' =>
                  exact ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (fun h => hij (congrArg Nat.succ h))
    exact fun {_ _} hi hj hij => aux c hnodup hi hj hij
  rcases hhub c[0] c[1] (hadj 0 h1) with h0hub | h1hub
  · rcases hhub c[1] c[2] (hadj 1 h2) with h1' | h2'
    · exact hne h0 h1 (by decide) (h0hub.trans h1'.symm)
    · exact hne h0 h2 (by decide) (h0hub.trans h2'.symm)
  · by_cases hlen3 : c.length = 3
    · have hl : c.length - 1 < c.length := Nat.sub_lt h0 (by decide)
      have hlast : c[c.length - 1] = c[2] := by
        have hidx : c.length - 1 = 2 := by rw [hlen3]
        simp only [hidx]
      have hedge := hwrap h0 hl
      rw [hlast] at hedge
      rcases hhub c[2] c[0] hedge with h2' | h0'
      · exact hne h1 h2 (by decide) (h1hub.trans h2'.symm)
      · exact hne h1 h0 (by decide) (h1hub.trans h0'.symm)
    · have h3 : 3 < c.length := Nat.lt_of_le_of_ne hlen (fun h => hlen3 h.symm)
      rcases hhub c[2] c[3] (hadj 2 h3) with h2' | h3'
      · exact hne h1 h2 (by decide) (h1hub.trans h2'.symm)
      · exact hne h1 h3 (by decide) (h1hub.trans h3'.symm)

private theorem starify_freeVar (hub : Nat) : ∀ {f : ArithForm},
    formMaxVar f ≤ hub →
    ∀ v, FormHasFreeVar (starify hub f) v ↔ FormHasFreeVar f v
  | .eq t1 t2, hmax, v => by
      constructor
      · rintro ⟨hne, ((h1 | h1) | (h2 | h2)) | ((h2 | h2) | (h1 | h1))⟩
        · exact Or.inl h1
        · exact False.elim (hne h1.symm)
        · exact Or.inr h2
        · exact False.elim (hne h2.symm)
        · exact Or.inr h2
        · exact False.elim (hne h2.symm)
        · exact Or.inl h1
        · exact False.elim (hne h1.symm)
      · rintro (h1 | h2)
        · have hlt : v < hub := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h1) (Nat.le_trans (Nat.le_max_left _ _) hmax)
          exact ⟨Nat.ne_of_lt hlt, Or.inl (Or.inl (Or.inl h1))⟩
        · have hlt : v < hub := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h2) (Nat.le_trans (Nat.le_max_right _ _) hmax)
          exact ⟨Nat.ne_of_lt hlt, Or.inl (Or.inr (Or.inl h2))⟩
  | .lt t1 t2, hmax, v => by
      constructor
      · rintro ⟨hne, (h2 | h2) | (h1 | h1)⟩
        · exact Or.inr h2
        · exact False.elim (hne h2.symm)
        · exact Or.inl h1
        · exact False.elim (hne h1.symm)
      · rintro (h1 | h2)
        · have hlt : v < hub := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h1) (Nat.le_trans (Nat.le_max_left _ _) hmax)
          exact ⟨Nat.ne_of_lt hlt, Or.inr (Or.inl h1)⟩
        · have hlt : v < hub := Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h2) (Nat.le_trans (Nat.le_max_right _ _) hmax)
          exact ⟨Nat.ne_of_lt hlt, Or.inl (Or.inl h2)⟩
  | .bot, _, _ => Iff.rfl
  | .and _ _, hmax, v =>
      or_congr (starify_freeVar hub (Nat.le_trans (Nat.le_max_left _ _) hmax) v)
               (starify_freeVar hub (Nat.le_trans (Nat.le_max_right _ _) hmax) v)
  | .or _ _, hmax, v =>
      or_congr (starify_freeVar hub (Nat.le_trans (Nat.le_max_left _ _) hmax) v)
               (starify_freeVar hub (Nat.le_trans (Nat.le_max_right _ _) hmax) v)
  | .imp _ _, hmax, v =>
      or_congr (starify_freeVar hub (Nat.le_trans (Nat.le_max_left _ _) hmax) v)
               (starify_freeVar hub (Nat.le_trans (Nat.le_max_right _ _) hmax) v)
  | .all _ _, hmax, v =>
      and_congr Iff.rfl (starify_freeVar hub (Nat.le_trans (Nat.le_max_right _ _) hmax) v)
  | .ex _ _, hmax, v =>
      and_congr Iff.rfl (starify_freeVar hub (Nat.le_trans (Nat.le_max_right _ _) hmax) v)

private theorem starify_sat (hub : Nat) (M : ArithStruct) : ∀ {f : ArithForm},
    formMaxVar f ≤ hub →
    ∀ ρ : Nat → M.Dom, Sat M ρ (starify hub f) ↔ Sat M ρ f
  | .eq t1 t2, hmax, ρ => by
      have hnot1 : ¬ TermHasVar t1 hub := fun h =>
        Nat.lt_irrefl hub (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans (Nat.le_max_left _ _) hmax))
      have hnot2 : ¬ TermHasVar t2 hub := fun h =>
        Nat.lt_irrefl hub (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans (Nat.le_max_right _ _) hmax))
      constructor
      · intro hall
        have h := (hall (evalTerm M ρ t2)).2
        have h1 : evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t1 = evalTerm M ρ t1 :=
          evalTerm_update_of_not_hasVar M ρ _ hnot1
        have h2 : evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t2 = evalTerm M ρ t2 :=
          evalTerm_update_of_not_hasVar M ρ _ hnot2
        change (evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t2 = updateEnv ρ hub (evalTerm M ρ t2) hub →
          evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t1 = updateEnv ρ hub (evalTerm M ρ t2) hub) at h
        rw [h1, h2, updateEnv_same] at h
        exact h rfl
      · intro heq d
        have h1 : evalTerm M (updateEnv ρ hub d) t1 = evalTerm M ρ t1 :=
          evalTerm_update_of_not_hasVar M ρ d hnot1
        have h2 : evalTerm M (updateEnv ρ hub d) t2 = evalTerm M ρ t2 :=
          evalTerm_update_of_not_hasVar M ρ d hnot2
        constructor
        · intro h
          change evalTerm M (updateEnv ρ hub d) t1 = updateEnv ρ hub d hub at h
          change evalTerm M (updateEnv ρ hub d) t2 = updateEnv ρ hub d hub
          rw [h1] at h; rw [h2, ← heq]; exact h
        · intro h
          change evalTerm M (updateEnv ρ hub d) t2 = updateEnv ρ hub d hub at h
          change evalTerm M (updateEnv ρ hub d) t1 = updateEnv ρ hub d hub
          rw [h2] at h; rw [h1, heq]; exact h
  | .lt t1 t2, hmax, ρ => by
      have hnot1 : ¬ TermHasVar t1 hub := fun h =>
        Nat.lt_irrefl hub (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans (Nat.le_max_left _ _) hmax))
      have hnot2 : ¬ TermHasVar t2 hub := fun h =>
        Nat.lt_irrefl hub (Nat.lt_of_lt_of_le (termHasVar_lt_maxVar h) (Nat.le_trans (Nat.le_max_right _ _) hmax))
      constructor
      · intro hall
        have h := hall (evalTerm M ρ t2)
        have h1 : evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t1 = evalTerm M ρ t1 :=
          evalTerm_update_of_not_hasVar M ρ _ hnot1
        have h2 : evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t2 = evalTerm M ρ t2 :=
          evalTerm_update_of_not_hasVar M ρ _ hnot2
        change (evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t2 = updateEnv ρ hub (evalTerm M ρ t2) hub →
          M.lt (evalTerm M (updateEnv ρ hub (evalTerm M ρ t2)) t1) (updateEnv ρ hub (evalTerm M ρ t2) hub)) at h
        rw [h1, h2, updateEnv_same] at h
        exact h rfl
      · intro hlt d hd
        have h1 : evalTerm M (updateEnv ρ hub d) t1 = evalTerm M ρ t1 :=
          evalTerm_update_of_not_hasVar M ρ d hnot1
        have h2 : evalTerm M (updateEnv ρ hub d) t2 = evalTerm M ρ t2 :=
          evalTerm_update_of_not_hasVar M ρ d hnot2
        change evalTerm M (updateEnv ρ hub d) t2 = updateEnv ρ hub d hub at hd
        change M.lt (evalTerm M (updateEnv ρ hub d) t1) (updateEnv ρ hub d hub)
        rw [h2, updateEnv_same] at hd
        rw [h1, updateEnv_same, ← hd]
        exact hlt
  | .bot, _, _ => Iff.rfl
  | .and _ _, hmax, ρ =>
      and_congr (starify_sat hub M (Nat.le_trans (Nat.le_max_left _ _) hmax) ρ)
                (starify_sat hub M (Nat.le_trans (Nat.le_max_right _ _) hmax) ρ)
  | .or _ _, hmax, ρ =>
      or_congr (starify_sat hub M (Nat.le_trans (Nat.le_max_left _ _) hmax) ρ)
               (starify_sat hub M (Nat.le_trans (Nat.le_max_right _ _) hmax) ρ)
  | .imp _ _, hmax, ρ =>
      imp_congr (starify_sat hub M (Nat.le_trans (Nat.le_max_left _ _) hmax) ρ)
                (starify_sat hub M (Nat.le_trans (Nat.le_max_right _ _) hmax) ρ)
  | .all w _, hmax, ρ =>
      forall_congr' (fun d => starify_sat hub M (Nat.le_trans (Nat.le_max_right _ _) hmax) (updateEnv ρ w d))
  | .ex w _, hmax, ρ =>
      exists_congr (fun d => starify_sat hub M (Nat.le_trans (Nat.le_max_right _ _) hmax) (updateEnv ρ w d))

private theorem flat_star_reduction (f : ArithForm) :
    ∃ g : ArithForm,
      IsFlatAtom g ∧
      IsStarGraph g ∧
      IsAcyclic g ∧
      (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
      (∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f) := by
  have hfl := flattenForm_spec f (formMaxVar f) (Nat.le_refl _)
  rcases hfl with ⟨_, hflat, hmax, hfree, hsat⟩
  let r := flattenForm f (formMaxVar f)
  let hub := r.2
  refine ⟨starify hub r.1, starify_isFlat hub r.1 hflat, ⟨hub, starify_edges hub r.1⟩,
    starGraph_isAcyclic ⟨hub, starify_edges hub r.1⟩, ?_, ?_⟩
  · intro v
    exact (starify_freeVar hub hmax v).trans (hfree v)
  · intro M ρ
    exact (starify_sat hub M hmax ρ).trans (hsat M ρ)

/-! ## Section 4: Concrete Models of Robinson Arithmetic `Q` -/

private def stdNatStruct : ArithStruct where
  Dom := Nat
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  lt := Nat.lt

private theorem stdNat_models_Q : ModelsTheory stdNatStruct robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x h; exact Nat.noConfusion h
  · intro x y h; exact Nat.succ.inj h
  · intro x
    cases x with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, rfl⟩
  · intro x; exact Nat.add_zero x
  · intro x y; exact Nat.add_succ x y
  · intro x; exact Nat.mul_zero x
  · intro x y; exact Nat.mul_succ x y
  · intro x h; exact Nat.not_lt_zero x h
  · intro (x : Nat) (y : Nat)
    change (x < y + 1 → x < y ∨ x = y) ∧ (x < y ∨ x = y → x < y + 1)
    constructor
    · intro h
      exact Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)
    · rintro (h | rfl)
      · exact Nat.lt_succ_of_lt h
      · exact Nat.lt_succ_self x

private inductive QDom : Type where
  | fin : Nat → QDom
  | infA : QDom
  | infB : QDom

private def qSucc : QDom → QDom
  | .fin n => .fin (n + 1)
  | .infA => .infA
  | .infB => .infB

private def qAddFin (x : QDom) : Nat → QDom
  | 0 => x
  | n + 1 => qSucc (qAddFin x n)

private def qAdd : QDom → QDom → QDom
  | x, .fin n => qAddFin x n
  | _, .infA => .infB
  | _, .infB => .infA

private def qMulFin (x : QDom) : Nat → QDom
  | 0 => .fin 0
  | n + 1 => qAdd (qMulFin x n) x

private def qMul : QDom → QDom → QDom
  | x, .fin n => qMulFin x n
  | .fin _, .infA => .infA
  | .fin _, .infB => .infB
  | .infA, .infA => .infB
  | .infA, .infB => .infB
  | .infB, .infA => .infA
  | .infB, .infB => .infA

private def qLt : QDom → QDom → Prop
  | .fin m, .fin n => m < n
  | .fin _, .infA => True
  | .fin _, .infB => True
  | .infA, .fin _ => False
  | .infB, .fin _ => False
  | .infA, .infA => True
  | .infA, .infB => True
  | .infB, .infA => True
  | .infB, .infB => True

private def qNonCommStruct : ArithStruct where
  Dom := QDom
  zero := .fin 0
  succ := qSucc
  add := qAdd
  mul := qMul
  lt := qLt

private theorem qAdd_infA_fin (n : Nat) : qAdd .infA (.fin n) = .infA := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change qSucc (qAdd .infA (.fin k)) = .infA
      rw [ih]; rfl

private theorem qAdd_infB_fin (n : Nat) : qAdd .infB (.fin n) = .infB := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change qSucc (qAdd .infB (.fin k)) = .infB
      rw [ih]; rfl

private theorem qNonComm_models_Q : ModelsTheory qNonCommStruct robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x h
    change qSucc x = .fin 0 at h
    cases x <;> cases h
  · intro x y h
    change qSucc x = qSucc y at h
    change x = y
    cases x <;> cases y <;> cases h <;> rfl
  · intro x
    change x = .fin 0 ∨ ∃ y, x = qSucc y
    cases x with
    | fin n =>
        cases n with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨.fin k, rfl⟩
    | infA => exact Or.inr ⟨.infA, rfl⟩
    | infB => exact Or.inr ⟨.infB, rfl⟩
  · intro x
    change qAdd x (.fin 0) = x
    rfl
  · intro x y
    change qAdd x (qSucc y) = qSucc (qAdd x y)
    cases y <;> rfl
  · intro x
    change qMul x (.fin 0) = .fin 0
    rfl
  · intro x y
    change qMul x (qSucc y) = qAdd (qMul x y) x
    cases y with
    | fin n => rfl
    | infA =>
        cases x with
        | fin k => exact (qAdd_infA_fin k).symm
        | infA => rfl
        | infB => rfl
    | infB =>
        cases x with
        | fin k => exact (qAdd_infB_fin k).symm
        | infA => rfl
        | infB => rfl
  · intro x h
    change qLt x (.fin 0) at h
    cases x with
    | fin n => exact Nat.not_lt_zero n h
    | infA => exact h
    | infB => exact h
  · intro x y
    change (qLt x (qSucc y) → qLt x y ∨ x = y) ∧ (qLt x y ∨ x = y → qLt x (qSucc y))
    cases y with
    | fin n =>
        cases x with
        | fin m =>
            constructor
            · intro h
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr (congrArg QDom.fin heq)
            · rintro (h | h)
              · exact Nat.lt_succ_of_lt h
              · cases h; exact Nat.lt_succ_self _
        | infA =>
            constructor
            · intro h; exact False.elim h
            · rintro (h | h)
              · exact h
              · cases h
        | infB =>
            constructor
            · intro h; exact False.elim h
            · rintro (h | h)
              · exact h
              · cases h
    | infA =>
        cases x <;> exact ⟨fun _ => Or.inl trivial, fun _ => trivial⟩
    | infB =>
        cases x <;> exact ⟨fun _ => Or.inl trivial, fun _ => trivial⟩

/-- Rectified, flat, 1-edge acyclic sentence `∀ x ∀ z, z = 0 → z + x = x`. -/
private def leftZeroSentence : ArithForm :=
  .all 0 (.all 1 (.imp (.eq (.var 1) .zero) (.eq (.add (.var 1) (.var 0)) (.var 0))))

/-! ## Section 5: Main Theorem Proof -/

theorem main_proof : type_of% @OMA.S_mo_451072.main := by
  refine ⟨flat_star_reduction, ?_, ?_, ?_⟩
  · -- Part (2): IsComplete T ↔ IsAcyclicallyComplete T
    intro T
    constructor
    · intro hcomp f hsent _ _
      exact hcomp f hsent
    · intro hacomp f hsent
      rcases flat_star_reduction f with ⟨g, hflat, _, hacyc, hfree, hsat⟩
      have hgsent : IsSentence g := fun v hv => hsent v ((hfree v).mp hv)
      rcases hacomp g hgsent hflat hacyc with hent | hnent
      · left
        intro M hMT ρ
        exact (hsat M ρ).mp (hent M hMT ρ)
      · right
        intro M hMT ρ hf
        exact hnent M hMT ρ ((hsat M ρ).mpr hf)
  · -- Part (3): Transfer of independence to flat acyclic sentences
    intro T M1 M2 f hM1 hM2 hsent hf1 hf2
    rcases flat_star_reduction f with ⟨g, hflat, _, hacyc, hfree, hsat⟩
    have hgsent : IsSentence g := fun v hv => hsent v ((hfree v).mp hv)
    have hg1 : ModelsSentence M1 g := fun ρ => (hsat M1 ρ).mpr (hf1 ρ)
    have hg2 : ModelsSentence M2 (negForm g) := fun ρ hg => hf2 ρ ((hsat M2 ρ).mp hg)
    have hnot1 : ¬ Entails T g := fun hent => hg2 (fun _ => M2.zero) (hent M2 hM2 (fun _ => M2.zero))
    have hnot2 : ¬ Entails T (negForm g) := fun hent => hent M1 hM1 (fun _ => M1.zero) (hg1 (fun _ => M1.zero))
    refine ⟨g, hgsent, hflat, hacyc, hg1, hg2, hnot1, hnot2, ?_⟩
    intro hacomp
    rcases hacomp g hgsent hflat hacyc with h | h
    · exact hnot1 h
    · exact hnot2 h
  · -- Part (4): Concrete witness for Robinson arithmetic Q
    have hsent : IsSentence leftZeroSentence := by
      intro v ⟨hv0, hv1, h⟩
      rcases h with (h1 | h1) | ((h2 | h2) | h3)
      · exact hv1 h1.symm
      · exact h1
      · exact hv1 h2.symm
      · exact hv0 h2.symm
      · exact hv0 h3.symm
    have hflat : IsFlatAtom leftZeroSentence :=
      ⟨⟨trivial, Or.inl rfl⟩, ⟨trivial, Or.inr ⟨0, rfl⟩⟩⟩
    have hstar : IsStarGraph leftZeroSentence := by
      refine ⟨0, fun u v h => ?_⟩
      rcases h with ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩ | ⟨_, ⟨_, hv⟩ | ⟨hu, _⟩⟩
      · exact False.elim hv
      · exact False.elim hu
      · exact Or.inr hv.symm
      · exact Or.inl hu.symm
    have hacyc : IsAcyclic leftZeroSentence := starGraph_isAcyclic hstar
    have hrect : IsRectified leftZeroSentence := by
      refine ⟨⟨⟨trivial, trivial, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro _ ⟨h, _⟩; exact h
      · intro _ ⟨h, _⟩; exact h
      · intro _ ⟨_, h⟩; exact h
      · rintro (h | h) <;> exact h
      · intro h
        rcases h with h1 | h2
        · cases h1
        · rcases h2 with h2a | h2b
          · exact h2a
          · exact h2b
    have hm1 : ModelsSentence stdNatStruct leftZeroSentence := by
      intro ρ (x : Nat) (z : Nat) hz
      change z = (0 : Nat) at hz
      change z + x = x
      rw [hz]
      exact Nat.zero_add x
    have hm2 : ModelsSentence qNonCommStruct (negForm leftZeroSentence) := by
      intro ρ h
      have hbad := h .infA (.fin 0) rfl
      cases hbad
    have hnot : ¬ IsAcyclicallyComplete robinsonQ := by
      intro hacomp
      rcases hacomp leftZeroSentence hsent hflat hacyc with hent | hnent
      · exact hm2 (fun _ => .fin 0) (hent qNonCommStruct qNonComm_models_Q (fun _ => .fin 0))
      · exact hnent stdNatStruct stdNat_models_Q (fun _ => (0 : Nat)) (hm1 (fun _ => (0 : Nat)))
    exact ⟨stdNatStruct, qNonCommStruct, leftZeroSentence,
      stdNat_models_Q, qNonComm_models_Q, hsent, hflat, hacyc, hrect, hm1, hm2, hnot⟩

end OMA.P_mo_451072

theorem OMA.solution : type_of% @OMA.S_mo_451072.main :=
  OMA.P_mo_451072.main_proof
