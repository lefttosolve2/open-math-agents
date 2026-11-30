import OMAStatements.S_mo_277790

open OMA.S_mo_277790

theorem OMA.solution : type_of% @OMA.S_mo_277790.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold UniqueWindows windows
    decide +kernel
  · unfold UniqueWindows windows
    decide +kernel
  · unfold UniqueWindows windows
    decide +kernel
  · intro s hs h
    have windowLength (w : List (Fin 2)) (hw : w ∈ windows 2 s) : w.length = 2 := by
      rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [List.length_take, List.length_drop, min_eq_left]
      omega
    let asVector (w : {w // w ∈ windows 2 s}) : List.Vector (Fin 2) 2 :=
      ⟨w.val, windowLength w.val w.property⟩
    have hinj : Function.Injective asVector := by
      intro a b hab
      exact Subtype.ext (congrArg (fun v : List.Vector (Fin 2) 2 => v.val) hab)
    have hn : (windows 2 s).Nodup := h
    have hcard : (windows 2 s).length ≤ (2 : ℕ) ^ 2 := by
      simpa only [List.length_map, List.length_attach, card_vector, Fintype.card_fin] using
        (hn.attach.map hinj).length_le_card
    rw [windows, List.length_map, List.length_range] at hcard
    norm_num at hcard
    omega
