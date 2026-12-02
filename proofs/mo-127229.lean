import OMAStatements.S_mo_127229

open OMA.S_mo_127229

theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk _ _ hAdj S hS
  by_contra! hn
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hn
  have cyc (i j : Fin k) (hi : i ∈ Finset.univ.filter (fun t => c t ∈ S))
      (hj : j ∈ Finset.univ.filter (fun t => c t ∈ S)) (hne : i ≠ j) :
      CycAdj k i j := by
    by_contra hh
    exact hS (c i) (Finset.mem_filter.mp hi).2 (c j) (Finset.mem_filter.mp hj).2
      ((hAdj i j hne).mpr hh)
  have ab := cyc a b ha hb hab
  have ad := cyc a d ha hd had
  have bd := cyc b d hb hd hbd
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have ha' := a.isLt
  have hb' := b.isLt
  have hd' := d.isLt
  unfold CycAdj at ab ad bd
  rcases ab with h | h | h | h <;>
    rcases ad with h' | h' | h' | h' <;>
    rcases bd with h'' | h'' | h'' | h'' <;> omega
