import OMAStatements.S_mo_306031

-- Credit: @Oceanswave
/-! Direct disproof of `mo-306031`: naturality under `Bool.not` forces `θ Bool {true, false} = []`,
so pushing `{true, false}` along `true ↦ {()}, false ↦ 0` gives `θ Unit {()} = []` via the monad
multiplication law, contradicting the unit law `θ Unit {()} = [()]`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306031.main) := by
  rintro ⟨θ, hnat, hunit, hjoin⟩
  let m : Multiset Bool := true ::ₘ false ::ₘ 0
  have hswap : m.map Bool.not = m := by
    dsimp only [m]; rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Bool.not_true,
      Bool.not_false, Multiset.cons_swap]
  have hnil : θ Bool m = [] := by
    have heq : (θ Bool m).map Bool.not = θ Bool m := (hnat Bool Bool Bool.not m).symm.trans (by rw [hswap])
    cases h : θ Bool m with
    | nil => rfl
    | cons b bs => rw [h, List.map_cons] at heq; cases b <;> cases (List.cons.inj heq).1
  let f : Bool → Multiset Unit := fun | true => {()} | false => 0
  have h1 : (m.map f).join = {()} := by
    dsimp only [m]; rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    change ({()} ::ₘ (0 : Multiset Unit) ::ₘ 0).join = {()}
    rw [Multiset.join_cons, Multiset.join_cons, Multiset.join_zero, add_zero, add_zero]
  have hbad : [()] = ([] : List Unit) := by
    rw [← hunit Unit (), ← h1, hjoin Unit (m.map f), hnat Bool (Multiset Unit) f m, hnil]; rfl
  cases hbad
