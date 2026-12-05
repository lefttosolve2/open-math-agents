import OMAStatements.S_mo_403770

theorem OMA.solution : type_of% @OMA.S_mo_403770.main := by
  intro ℓ _ G A _ _ ρ hs q n v hv
  let S : GL (Fin 2) (PadicInt ℓ) :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
      by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
  let U : GL (Fin 2) (PadicInt ℓ) :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
      by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
  obtain ⟨g, hg⟩ := hs S
  obtain ⟨h, hh⟩ := hs U
  have hmem : g * h * g⁻¹ * h⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (q g),
      mul_inv_cancel, one_mul, mul_inv_cancel]
  have hc : (ρ (g * h * g⁻¹ * h⁻¹)).val = !![1, -1; 1, 0] := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg, hh]
    have : (S * U * S⁻¹ * U⁻¹).val
        = (!![0, 1; 1, 0] * !![1, 1; 0, 1] * !![0, 1; 1, 0] * !![1, -1; 0, 1] :
            Matrix (Fin 2) (Fin 2) (PadicInt ℓ)) := rfl
    rw [this]
    simp [Matrix.mul_fin_two]
  have key := hv _ hmem
  rw [hc] at key
  have h0 := congrFun key 0
  have h1 := congrFun key 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i
  · simpa [h0] using h1
  · simpa using h0
