import OMAStatements.S_mo_467259

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  classical
  intro G _ _
  let A := {x : G // x ≠ 1}
  let encode (H : Subgroup G) (x : A) : Bool := decide (x.val ∈ H)
  have hinj : Function.Injective encode := by
    intro H K h
    ext g
    by_cases hg : g = 1
    · subst g
      simp
    have e := congrFun h (⟨g, hg⟩ : A)
    change decide (g ∈ H) = decide (g ∈ K) at e
    simpa using e
  letI : Finite (Subgroup G) := Finite.of_injective encode hinj
  have hc := Nat.card_le_card_of_surjective
    (Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G))) Quotient.mk_surjective
  refine hc.trans ((Nat.card_le_card_of_injective encode hinj).trans_eq ?_)
  have hA : Fintype.card A = Fintype.card G - 1 := by
    unfold A
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, hA]
