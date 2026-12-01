import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

-- Credit: @dogaozden

open SimpleGraph in
theorem OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H1_holds : OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H1 := by
  intro V _ G hn _ ⟨u, w, huw, hu, hw⟩ H hHG ⟨φ⟩
  classical
  set n := Fintype.card V with hn_def
  -- adjacency in the cycle graph, by values
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔
      a.val = (if b.val + 1 < n then b.val + 1 else 0) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    by_cases hab : b ≤ a
    · rw [Fin.coe_sub_iff_le.2 hab]
      have : b.val ≤ a.val := hab
      split_ifs <;> omega
    · have hlt : a < b := lt_of_not_ge hab
      rw [Fin.coe_sub_iff_lt.2 hlt]
      have : a.val < b.val := hlt
      split_ifs <;> omega
  have hadj : ∀ a b : Fin n, (cycleGraph n).Adj a b ↔
      (a.val = (if b.val + 1 < n then b.val + 1 else 0) ∨
        b.val = (if a.val + 1 < n then a.val + 1 else 0)) := by
    intro a b
    rw [cycleGraph_adj', hsub, hsub]
  -- no triangles
  have hT : ∀ x y z : V, H.Adj x y → H.Adj y z → H.Adj x z → False := by
    intro x y z hxy hyz hxz
    rw [← φ.map_adj_iff, hadj] at hxy hyz hxz
    have := (φ x).isLt; have := (φ y).isLt; have := (φ z).isLt
    split_ifs at hxy hyz hxz <;> omega
  -- no two vertices with two common neighbours
  have hQ : ∀ x y z z' : V, x ≠ y → z ≠ z' → H.Adj x z → H.Adj y z → H.Adj x z' →
      H.Adj y z' → False := by
    intro x y z z' hxy hzz hxz hyz hxz' hyz'
    have hxy' : (φ x).val ≠ (φ y).val := fun h => hxy (φ.injective (Fin.ext h))
    have hzz' : (φ z).val ≠ (φ z').val := fun h => hzz (φ.injective (Fin.ext h))
    rw [← φ.map_adj_iff, hadj] at hxz hyz hxz' hyz'
    have := (φ x).isLt; have := (φ y).isLt; have := (φ z).isLt; have := (φ z').isLt
    split_ifs at hxz hyz hxz' hyz' <;> omega
  -- every vertex has two distinct neighbours
  have hD : ∀ x : V, ∃ z z', z ≠ z' ∧ H.Adj x z ∧ H.Adj x z' := by
    intro x
    have hc := (φ x).isLt
    let s : Fin n := ⟨if (φ x).val + 1 < n then (φ x).val + 1 else 0, by split_ifs <;> omega⟩
    let p : Fin n := ⟨if (φ x).val = 0 then n - 1 else (φ x).val - 1, by split_ifs <;> omega⟩
    refine ⟨φ.symm s, φ.symm p, ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun t => (φ t).val) h
      simp only [RelIso.apply_symm_apply, s, p] at h'
      split_ifs at h' <;> omega
    · rw [← φ.map_adj_iff, RelIso.apply_symm_apply, hadj]
      right
      simp only [s]
    · rw [← φ.map_adj_iff, RelIso.apply_symm_apply, hadj]
      left
      simp only [p]
      split_ifs <;> omega
  let τ : Equiv.Perm V := Equiv.swap u w
  let K : SimpleGraph V := H.comap τ
  let ψ : K ≃g H := SimpleGraph.Iso.comap τ H
  refine ⟨K, ?_, ⟨ψ.trans φ⟩, ?_⟩
  · intro a b hab
    have hne : a ≠ b := K.ne_of_adj hab
    by_cases hau : a = u
    · subst hau; exact hu b (Ne.symm hne)
    by_cases haw : a = w
    · subst haw; exact hw b (Ne.symm hne)
    by_cases hbu : b = u
    · subst hbu; exact (hu a hne).symm
    by_cases hbw : b = w
    · subst hbw; exact (hw a hne).symm
    have := hHG hab
    simpa [τ, Equiv.swap_apply_of_ne_of_ne hau haw, Equiv.swap_apply_of_ne_of_ne hbu hbw]
      using this
  · intro hKH
    have key : ∀ a b, H.Adj (τ a) (τ b) ↔ H.Adj a b := fun a b =>
      Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hKH) a) b)
    have hτu : τ u = w := Equiv.swap_apply_left u w
    have hτw : τ w = u := Equiv.swap_apply_right u w
    have hfix : ∀ z, z ≠ u → z ≠ w → τ z = z := fun z h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
    obtain ⟨z, z', hzz, huz, huz'⟩ := hD u
    have hzu : z ≠ u := fun h => H.irrefl (h ▸ huz)
    have hz'u : z' ≠ u := fun h => H.irrefl (h ▸ huz')
    by_cases hzw : z = w
    · subst hzw
      have hz'w : z' ≠ z := Ne.symm hzz
      have hwz' : H.Adj z z' := by
        have := (key u z').2 huz'
        rwa [hτu, hfix z' hz'u hz'w] at this
      exact hT u z z' huz hwz' huz'
    by_cases hz'w : z' = w
    · subst hz'w
      have hwz : H.Adj z' z := by
        have := (key u z).2 huz
        rwa [hτu, hfix z hzu hzw] at this
      exact hT u z' z huz' hwz huz
    have hwz : H.Adj w z := by
      have := (key u z).2 huz
      rwa [hτu, hfix z hzu hzw] at this
    have hwz' : H.Adj w z' := by
      have := (key u z').2 huz'
      rwa [hτu, hfix z' hz'u hz'w] at this
    exact hQ u w z z' huw hzz huz hwz huz' hwz'
