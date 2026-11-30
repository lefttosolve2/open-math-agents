import OMAStatements.S_mo_355622

/-! Juan's strict inequality already exceeds the number of columns, for
`n = 10`, `l = 2`, `k = 3`. This dimensional obstruction applies to *every*
`H` in those dimensions, including generic `H`. The coordinate matrices
below certify that the full-rank and block hypotheses are nonvacuous.
https://mathoverflow.net/questions/355622. Formalization: AndrewG179. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  classical
  intro h
  let e : Fin 3 → Fin 10 := fun i => ⟨i.val, by omega⟩
  let r : Fin 3 → Fin 10 × Fin 2 := fun i => (e i, 0)
  let c : Fin 10 → Fin 10 × Fin 2 := fun i => (i, 0)
  let H : Matrix (Fin 10 × Fin 2) (Fin 3) ℝ := fun i j => if i = r j then 1 else 0
  let W : Matrix (Fin 10) (Fin 10 × Fin 2) ℝ := fun i j => if c i = j then 1 else 0
  have hr : Function.Injective r := by
    intro i j hij
    exact Fin.ext (congrArg (fun t : Fin 10 × Fin 2 => t.1.val) hij)
  have hc : Function.Injective c := by
    intro i j hij
    exact congrArg Prod.fst hij
  have hId : H.submatrix r id = 1 := by
    ext i j
    change (if r i = r j then (1 : ℝ) else 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    simp [Matrix.one_apply, hr.eq_iff]
  have wId : W.submatrix id c = 1 := by
    ext i j
    change (if c i = c j then (1 : ℝ) else 0) = (1 : Matrix (Fin 10) (Fin 10) ℝ) i j
    simp [Matrix.one_apply, hc.eq_iff]
  have hR : H.rank = min (10 * 2) 3 := by
    have hlow := H.rank_submatrix_le r id
    rw [hId, Matrix.rank_one, Fintype.card_fin] at hlow
    have hu := H.rank_le_card_width
    simp only [Fintype.card_fin] at hu
    omega
  have wR : W.rank = 10 := by
    have hlow := W.rank_submatrix_le id c
    rw [wId, Matrix.rank_one, Fintype.card_fin] at hlow
    have hu := W.rank_le_card_height
    simp only [Fintype.card_fin] at hu
    omega
  have hoff : ∀ i j : Fin 10, ∀ u : Fin 2, i ≠ j → W i (j, u) = 0 := by
    intro i j u hij
    simp [W, c, hij]
  have hh := h 10 2 3 (by decide) (by decide) (by decide) H hR W wR hoff
  have hu : (W * H).rank ≤ 3 := by simpa using (W * H).rank_le_card_width
  have hur : ((W * H).rank : ℝ) ≤ 3 := by exact_mod_cast hu
  norm_num at hh
  linarith
