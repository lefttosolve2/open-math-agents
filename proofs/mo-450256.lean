import OMAStatements.S_mo_450256

open OMA.S_mo_450256

theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  intro m arity positive
  let push (v : Fin m) (i : Fin (arity v)) (s : State m) : State m :=
    Function.update s v (i.val + arity v * s v)
  let pop (v : Fin m) (s : State m) : State m :=
    Function.update s v (s v / arity v)
  let label (v : Fin m) (s : State m) : Fin (arity v) :=
    ⟨s v % arity v, Nat.mod_lt _ (positive v)⟩
  have labelPush (v : Fin m) (i : Fin (arity v)) (s : State m) :
      label v (push v i s) = i := by
    apply Fin.ext
    change (push v i s v) % arity v = i.val
    simp [push, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have popPush (v : Fin m) (i : Fin (arity v)) (s : State m) :
      pop v (push v i s) = s := by
    funext u
    by_cases h : u = v
    · subst u
      simp [pop, push, Nat.add_mul_div_left _ _ (positive v), Nat.div_eq_of_lt i.isLt]
    · simp [pop, push, Function.update_of_ne h]
  have pushInj (v : Fin m) (i : Fin (arity v)) : Function.Injective (push v i) := by
    intro s t h
    exact (popPush v i s).symm.trans ((congrArg (pop v) h).trans (popPush v i t))
  have restore (v : Fin m) (s : State m) : push v (label v s) (pop v s) = s := by
    funext u
    by_cases h : u = v
    · subst u
      simpa [push, pop, label] using Nat.mod_add_div (s v) (arity v)
    · simp [push, pop, Function.update_of_ne h]
  have labelOther (v w : Fin m) (h : v ≠ w) (i : Fin (arity v)) (s : State m) :
      label w (push v i s) = label w s := by
    apply Fin.ext
    change (push v i s w) % arity w = s w % arity w
    simp [push, Function.update_of_ne h.symm]
  have commute (v w : Fin m) (h : v ≠ w) (i : Fin (arity v)) (j : Fin (arity w))
      (s : State m) : push v i (push w j s) = push w j (push v i s) := by
    funext u
    by_cases hv : u = v
    · subst u
      simp [push, Function.update_of_ne h]
    · by_cases hw : u = w
      · subst u
        simp [push, Function.update_of_ne h.symm]
      · simp [push, Function.update_of_ne hv, Function.update_of_ne hw]
  let C (v : Fin m) (i : Fin (arity v)) : SetRel (State m) (State m) :=
    {p | p.2 = push v i p.1}
  let D (v : Fin m) (i : Fin (arity v)) : SetRel (State m) (State m) :=
    {p | p.1 = push v i p.2}
  refine ⟨C, D, ?_, ?_, ?_, ?_⟩
  · intro v i j hij
    apply Set.ext
    rintro ⟨s, t⟩
    simp only [SetRel.mem_comp, Set.mem_setOf_eq, C, D, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, ht⟩
    apply hij
    have hl := congrArg (label v) (hu.symm.trans ht)
    simpa only [labelPush] using hl
  · intro v i
    apply Set.ext
    rintro ⟨s, t⟩
    simp only [SetRel.mem_comp, Set.mem_setOf_eq, C, D, SetRel.mem_id]
    constructor
    · rintro ⟨u, hu, ht⟩
      exact pushInj v i (hu.symm.trans ht)
    · rintro rfl
      exact ⟨push v i s, rfl, rfl⟩
  · intro v
    apply Set.ext
    rintro ⟨s, t⟩
    simp only [Set.mem_iUnion, SetRel.mem_comp, Set.mem_setOf_eq, C, D, SetRel.mem_id]
    constructor
    · rintro ⟨i, u, hs, ht⟩
      exact hs.trans ht.symm
    · rintro rfl
      exact ⟨label v s, pop v s, (restore v s).symm, (restore v s).symm⟩
  · intro v w hvw i j
    apply Set.ext
    rintro ⟨s, t⟩
    simp only [SetRel.mem_comp, Set.mem_setOf_eq, C, D]
    constructor
    · rintro ⟨u, hu, ht⟩
      have h := hu.symm.trans ht
      have hsLabel : label w s = j := by
        simpa only [labelOther v w hvw, labelPush] using congrArg (label w) h
      have hs : push w j (pop w s) = s := by
        simpa only [hsLabel] using restore w s
      have htarget : push v i (pop w s) = t := by
        apply pushInj w j
        rw [← commute v w hvw, hs]
        exact h
      exact ⟨pop w s, hs.symm, htarget.symm⟩
    · rintro ⟨u, hs, ht⟩
      refine ⟨push v i s, rfl, ?_⟩
      rw [hs, ht, commute v w hvw]
