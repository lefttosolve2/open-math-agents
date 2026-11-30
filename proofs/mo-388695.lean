import OMAStatements.S_mo_388695

open Filter OMA.S_mo_388695

-- u = -1: for odd n every iterate is an odd function, so it vanishes at 0 along (2k+1, 2k+1), forcing c = 0
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388695.main) := fun h => by
  obtain ⟨_, _, _, _, hc, hlim⟩ := h (fun _ => -1) (by norm_num)
  have hodd (k m : ℕ) : (shifted (fun _ => -1) (2*k+1) m).Odd :=
    m.rec (Odd.neg_pow ⟨k, rfl⟩ ·) fun m ih z => by simp [shifted, ← ih.eq]; ring_nf
  simpa [Function.comp_def, Function.Odd.map_zero, hodd, hc.symm] using
    (hlim 0).comp (tendsto_atTop_diagonal.comp (tendsto_atTop_atTop.2 (⟨·, fun a h => (by omega : _ ≤ 2*a+1)⟩)))
