import OMAStatements.S_mo_60829

open OMA.S_mo_60829
open scoped BigOperators

private def sinkEquiv {V : Type*} [DecidableEq V]
    {E s : Finset (V × V)} {v : V} (hs : s ⊆ E)
    (sink : ∀ w, (v, w) ∉ E) : Trail E s v ≃ Unit where
  toFun _ := ()
  invFun _ := Trail.stop sink
  left_inv t := by
    cases t with
    | stop => rfl
    | step w hw _ => exact (sink w (hs hw)).elim
  right_inv t := by cases t; rfl

private def stepEquiv {V : Type*} [DecidableEq V]
    {E s : Finset (V × V)} {v : V} (notSink : ¬ ∀ w, (v, w) ∉ E) :
    Trail E s v ≃ (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) where
  toFun t := by
    cases t with
    | stop sink => exact (notSink sink).elim
    | step w hw tail => exact ⟨⟨w, hw⟩, tail⟩
  invFun t := Trail.step t.1.val t.1.property t.2
  left_inv t := by
    cases t with
    | stop sink => exact (notSink sink).elim
    | step => rfl
  right_inv t := by
    rcases t with ⟨⟨w, hw⟩, tail⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  classical
  constructor
  · intro s
    refine Finset.strongInductionOn s ?_
    intro s ih hs v
    by_cases sink : ∀ w, (v, w) ∉ E
    · let e := sinkEquiv hs sink
      refine ⟨Finite.of_equiv _ e.symm, ?_⟩
      rw [if_pos sink, Nat.card_congr e]
      simp
    · have (w : Outgoing s v) : Finite (Trail E (s.erase (v, w.val)) w.val) :=
        (ih _ (Finset.erase_ssubset w.property)
          ((Finset.erase_subset _ _).trans hs) w.val).1
      let e := stepEquiv (s := s) sink
      refine ⟨Finite.of_equiv _ e.symm, ?_⟩
      rw [if_neg sink, Nat.card_congr e, Nat.card_sigma]
  · rw [Finset.card_powerset]
