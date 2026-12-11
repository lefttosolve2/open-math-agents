import OMAStatements.S_mo_181336
open OMA.S_mo_181336 in
/-- With trivial (identity) rotation maps both adjacency matrices are identities, so both second
eigenvalues equal 1 and the strict inequality fails. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181336.main) := by
  intro h
  let G : RotationGraph (Fin 2) (Fin 2) := ⟨id, fun _ => rfl⟩
  let H : RotationGraph (Fin 2) (Fin 1) := ⟨id, fun _ => rfl⟩
  have key := h (n := 2) (D := 2) (d := 1) le_rfl le_rfl one_pos G H
  have hA : normalizedAdjacency G = fun u v => if u = v then 1 else 0 := by
    funext u v; simp [normalizedAdjacency, G]
    split_ifs <;> simp
  have hHA : normalizedAdjacency H = fun u v => if u = v then 1 else 0 := by
    funext u v; simp [normalizedAdjacency, H]
    split_ifs <;> simp
  have hZ : zigZagAdjacency G H = fun x y => if x = y then 1 else 0 := by
    funext x y
    simp only [zigZagAdjacency, hHA, G]
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    simp [Fin.sum_univ_two, Prod.ext_iff]
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp
  have hle : ∀ {V : Type} [Fintype V] [DecidableEq V],
      secondEigenvalue (fun u v : V => if u = v then (1:ℝ) else 0) ≤ 1 := by
    intro V _ _
    apply Real.sSup_le _ zero_le_one
    rintro r ⟨f, _, h2, rfl⟩
    have : (∑ u, ∑ v, f u * (if u = v then (1:ℝ) else 0) * f v) = ∑ v, f v ^ 2 := by
      simp [pow_two]
    rw [this, h2]; simp
  have hge : 1 ≤ secondEigenvalue (fun u v : Fin 2 => if u = v then (1:ℝ) else 0) := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨f, _, h2, rfl⟩
      have : (∑ u, ∑ v, f u * (if u = v then (1:ℝ) else 0) * f v) = ∑ v, f v ^ 2 := by
        simp [pow_two]
      rw [this, h2]; simp
    · refine ⟨![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)], ?_, ?_, ?_⟩
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two, div_pow]; norm_num
      · have hs : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
          rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
        simp [Fin.sum_univ_two, hs]; norm_num
  rw [hA, hZ] at key
  have := hle (V := Fin 2 × Fin 2)
  linarith
