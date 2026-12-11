import OMAStatements.S_mo_344674

theorem OMA.solution : type_of% @OMA.S_mo_344674.main := fun X r =>
  ⟨fun ⟨hrefl, htrans⟩ x y => ⟨fun hxy a hax => htrans hax hxy, fun h => h x (hrefl x)⟩,
    fun h => ⟨fun x => (h x x).2 fun _ => id, fun a x y hax hxy => (h x y).1 hxy a hax⟩⟩
