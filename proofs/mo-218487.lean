import OMAStatements.S_mo_218487

namespace OMA.S_mo_218487

open scoped BigOperators

private def palette {E C D : Type} {R : E → E → Prop} (e : C ≃ D) :
    Colorings R C ≃ Colorings R D where
  toFun f := ⟨fun a => e (f.val a), fun {_ _} h he => f.property h (e.injective he)⟩
  invFun f := ⟨fun a => e.symm (f.val a), fun {_ _} h he => f.property h (e.symm.injective he)⟩
  left_inv f := Subtype.ext (funext fun a => e.symm_apply_apply (f.val a))
  right_inv f := Subtype.ext (funext fun a => e.apply_symm_apply (f.val a))

private def out {C : Type} (x : Option C) (h : x ≠ none) : C :=
  match x with
  | some y => y
  | none => (h rfl).elim

private theorem some_out {C : Type} (x : Option C) (h : x ≠ none) : some (out x h) = x := by
  cases x with
  | some y => rfl
  | none => exact (h rfl).elim

private def selected {E C : Type} [Fintype E] [DecidableEq C] {R : E → E → Prop}
    (f : Colorings R (Option C)) : Matchings R := by
  refine ⟨Finset.univ.filter (fun a => f.val a = none), ?_⟩
  intro a b ha hb hab
  exact f.property hab
    (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)

private theorem mem_selected {E C : Type} [Fintype E] [DecidableEq C] {R : E → E → Prop}
    (f : Colorings R (Option C)) (a : E) : a ∈ (selected f).val ↔ f.val a = none := by
  simp [selected]

private theorem mem_fiber {E C : Type} [Fintype E] [DecidableEq C] {R : E → E → Prop}
    {M : Matchings R} (f : {f : Colorings R (Option C) // selected f = M}) (a : E) :
    a ∈ M.val ↔ f.val.val a = none := by
  calc
    a ∈ M.val ↔ a ∈ (selected f.val).val :=
      Iff.of_eq (congrArg (fun S : Matchings R => a ∈ S.val) f.property).symm
    _ ↔ _ := mem_selected f.val a

private def restrict {E C : Type} [Fintype E] [DecidableEq E] [DecidableEq C] {R : E → E → Prop}
    {M : Matchings R} (f : {f : Colorings R (Option C) // selected f = M}) : Remaining M C := by
  let h (a : {a : E // a ∉ M.val}) : f.val.val a.val ≠ none :=
    fun hn => a.property ((mem_fiber f a.val).mpr hn)
  refine ⟨fun a => out (f.val.val a.val) (h a), ?_⟩
  intro a b hab he
  have hs := congrArg some he
  rw [some_out, some_out] at hs
  exact f.val.property hab hs

private def mergeVal {E C : Type} [DecidableEq E] {M : Finset E}
    (g : {a : E // a ∉ M} → C) (a : E) : Option C :=
  if h : a ∉ M then some (g ⟨a,h⟩) else none

private def merge {E C : Type} [DecidableEq E] {R : E → E → Prop}
    {M : Matchings R} (g : Remaining M C) : Colorings R (Option C) := by
  refine ⟨mergeVal g.val, ?_⟩
  intro a b hab
  by_cases ha : a ∈ M.val <;> by_cases hb : b ∈ M.val
  · exact ((M.property ha hb) hab).elim
  · simp [mergeVal, ha, hb]
  · simp [mergeVal, ha, hb]
  · have hne : g.val ⟨a,ha⟩ ≠ g.val ⟨b,hb⟩ := g.property hab
    simpa [mergeVal, ha, hb] using hne

private theorem selected_merge {E C : Type} [Fintype E] [DecidableEq E] [DecidableEq C]
    {R : E → E → Prop} {M : Matchings R} (g : Remaining M C) : selected (merge g) = M := by
  apply Subtype.ext
  ext a
  rw [mem_selected]
  by_cases ha : a ∈ M.val <;> simp [merge, mergeVal, ha]

private def fiber {E C : Type} [Fintype E] [DecidableEq E] [DecidableEq C] {R : E → E → Prop}
    (M : Matchings R) :
    {f : Colorings R (Option C) // selected f = M} ≃ Remaining M C where
  toFun := restrict
  invFun g := ⟨merge g, selected_merge g⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    change mergeVal (restrict f).val a = f.val.val a
    by_cases ha : a ∈ M.val
    · simpa [mergeVal, ha] using ((mem_fiber f a).mp ha).symm
    · simp [mergeVal, restrict, ha, some_out]
  right_inv g := by
    apply Subtype.ext
    funext a
    change out ((merge g).val a.val) _ = g.val a
    apply Option.some.inj
    rw [some_out]
    simp [merge, mergeVal, a.property]

private theorem recurrence {E : Type} [Fintype E] [DecidableEq E] (R : E → E → Prop) (q : ℕ) :
    Nat.card (Colorings R (Fin (q + 1))) =
      ∑ M : Matchings R, Nat.card (Remaining M (Fin q)) := by
  let e : Colorings R (Fin (q + 1)) ≃ Σ M : Matchings R, Remaining M (Fin q) :=
    (palette (finSuccEquiv q)).trans
      ((Equiv.sigmaFiberEquiv (@selected E (Fin q) _ _ R)).symm.trans
        (Equiv.sigmaCongrRight (fun M => fiber M)))
  exact (Nat.card_congr e).trans Nat.card_sigma

end OMA.S_mo_218487

open OMA.S_mo_218487 in
theorem OMA.solution : type_of% @OMA.S_mo_218487.main := by
  intro V G _ _ q
  exact recurrence (conflict G) q
