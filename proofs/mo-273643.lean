import OMAStatements.S_mo_273643

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  refine ⟨(rows.biUnion (fun i =>
    (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)))ᶜ, ?_, ?_⟩
  · have h1 : (rows.biUnion (fun i =>
        (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true))).card ≤ rows.card * d := by
      calc (rows.biUnion (fun i =>
            (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true))).card
          ≤ ∑ i ∈ rows, ((Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ rows, d := Finset.sum_le_sum (fun i _ => hA i)
        _ = rows.card * d := by simp
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro i hi j hj
    by_contra h
    have h' : A i j = true := by simpa using h
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, by simp [h']⟩)
