import OMAStatements.S_mo_264313

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264313.main) := by
  classical
  intro h
  obtain ⟨N₀, hN₀⟩ := h 4 2
  let N := max N₀ 3
  have hN : 3 ≤ N := le_max_right _ _
  let f : MvPolynomial (Fin 4) ℚ := X 3 + X 0 * X 1
  have hf : f.totalDegree = 2 := by
    have he : (X 0 * X 1 : MvPolynomial (Fin 4) ℚ).totalDegree = 2 := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
    exact (totalDegree_add_eq_right_of_totalDegree_lt (by rw [totalDegree_X, he]; decide)).trans he
  let W : Submodule ℚ (Fin 4 → ℚ) := (LinearMap.proj (R := ℚ) (3 : Fin 4)).ker
  have hW (x : Fin 4 → ℚ) : x ∈ W ↔ x 3 = 0 := Iff.rfl
  have hdim : Module.finrank ℚ W < 4 := by
    have ht : W ≠ ⊤ := by
      intro he
      have hx : (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ W := by rw [he]; trivial
      have h := (hW _).mp hx
      exact (show (![0, 0, 0, 1] : Fin 4 → ℚ) 3 ≠ 0 by decide) h
    exact (Submodule.finrank_lt ht).trans_eq (by simp)
  have hval (x : Fin 4 → ℚ) : eval x f = x 3 + x 0 * x 1 := by simp [f]
  have h0 : eval (0 : Fin 4 → ℚ) f = 0 := by rw [hval]; simp
  have hp : ∃ i, eval (0 : Fin 4 → ℚ) (pderiv i f) ≠ 0 := by
    refine ⟨3, ?_⟩
    have h₀ : (0 : Fin 4) ≠ 3 := by decide
    have h₁ : (1 : Fin 4) ≠ 3 := by decide
    simp [f, pderiv_X_of_ne h₀, pderiv_X_of_ne h₁]
  let v (j : Fin N) : Fin 4 → ℚ :=
    if j.val = 0 then ![0, 1, 0, 0] else ![1, 0, (j.val : ℚ) - 1, 0]
  have hv (j : Fin N) : v j ≠ 0 := by
    intro he
    by_cases hj : j.val = 0
    · have hh := congrFun he (1 : Fin 4)
      norm_num [v, hj] at hh
    · have hh := congrFun he (0 : Fin 4)
      norm_num [v, hj] at hh
  have hsep (i j : Fin N) (hij : i ≠ j) (c : ℚ) : v i ≠ c • v j := by
    intro he
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact hij (Fin.ext (hi.trans hj.symm))
      · have hh := congrFun he (1 : Fin 4)
        norm_num [v, hi, hj] at hh
    · by_cases hj : j.val = 0
      · have hh := congrFun he (0 : Fin 4)
        norm_num [v, hi, hj] at hh
      · have hc := congrFun he (0 : Fin 4)
        norm_num [v, hi, hj] at hc
        have hh := congrFun he (2 : Fin 4)
        simp [v, hi, hj, ← hc] at hh
        exact hij (Fin.ext (by exact_mod_cast hh))
  have hline (j : Fin N) (t : ℚ) :
      t • v j ∈ W ∧ eval ((0 : Fin 4 → ℚ) + t • v j) f = 0 := by
    rw [hW, hval]
    by_cases hj : j.val = 0 <;> simp [v, hj]
  have hspan : Submodule.span ℚ (Set.range v) = W := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      simpa using (hline j 1).1
    · intro x hx
      let j₀ : Fin N := ⟨0, by omega⟩
      let j₁ : Fin N := ⟨1, by omega⟩
      let j₂ : Fin N := ⟨2, by omega⟩
      let S := Submodule.span ℚ (Set.range v)
      have hmem (j : Fin N) : v j ∈ S := Submodule.subset_span (Set.mem_range_self j)
      have hs : x 1 • v j₀ + (x 0 - x 2) • v j₁ + x 2 • v j₂ ∈ S :=
        S.add_mem (S.add_mem (S.smul_mem _ (hmem j₀)) (S.smul_mem _ (hmem j₁)))
          (S.smul_mem _ (hmem j₂))
      have he : x 1 • v j₀ + (x 0 - x 2) • v j₁ + x 2 • v j₂ = x := by
        have hx' := (hW x).mp hx
        funext j
        fin_cases j <;> norm_num [v, j₀, j₁, j₂] <;> ring_nf
        all_goals first | rfl | exact hx'.symm
      rw [he] at hs
      exact hs
  let w : Fin 4 → ℚ := ![1, 1, 0, 0]
  have hw : w ∈ W := (hW w).mpr (by simp [w])
  have hzero := hN₀ N (le_max_left _ _) ℚ f hf W hdim 0 h0 hp v hv hsep hline hspan w hw
  rw [zero_add, hval] at hzero
  rw [show w 3 = 0 by decide, show w 0 = 1 by decide, show w 1 = 1 by decide] at hzero
  norm_num at hzero
