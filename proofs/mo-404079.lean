import OMAStatements.S_mo_404079

open OMA.S_mo_404079

private def rodrigues (c s x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c + (1 - c) * x ^ 2, (1 - c) * x * y - s * z, (1 - c) * x * z + s * y;
     (1 - c) * x * y + s * z, c + (1 - c) * y ^ 2, (1 - c) * y * z - s * x;
     (1 - c) * x * z - s * y, (1 - c) * y * z + s * x, c + (1 - c) * z ^ 2]

private lemma so3_inv_eq_transpose {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) :
    h⁻¹ = h.transpose :=
  Matrix.inv_eq_left_inv hh.1

private lemma so3_mul_transpose {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) :
    h * h.transpose = 1 := by
  rw [← so3_inv_eq_transpose hh]
  exact Matrix.mul_nonsing_inv h (by rw [hh.2]; exact isUnit_one)

private lemma so3_adjugate_eq_transpose {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) :
    h.adjugate = h.transpose := by
  have h1 : h.adjugate * h = 1 := by
    rw [Matrix.adjugate_mul, hh.2, one_smul]
  calc h.adjugate = h.adjugate * (h * h.transpose) := by rw [so3_mul_transpose hh, mul_one]
    _ = (h.adjugate * h) * h.transpose := by rw [Matrix.mul_assoc]
    _ = h.transpose := by rw [h1, one_mul]

private lemma conj_eq_rodrigues (c s : ℂ) {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) :
    h * rot c s * h⁻¹ = rodrigues c s (h 0 2) (h 1 2) (h 2 2) := by
  rw [so3_inv_eq_transpose hh]
  have hht := so3_mul_transpose hh
  have hadj := so3_adjugate_eq_transpose hh
  have hrow : ∀ i j : Fin 3,
      h i 0 * h j 0 + h i 1 * h j 1 + h i 2 * h j 2 = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hht i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have hrow00 := hrow 0 0
  have hrow11 := hrow 1 1
  have hrow22 := hrow 2 2
  have hrow01 := hrow 0 1
  have hrow02 := hrow 0 2
  have hrow12 := hrow 1 2
  simp only [↓reduceIte, Fin.isValue] at hrow00 hrow11 hrow22
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hrow01 hrow02 hrow12
  have hadj0 : h 0 2 = h 1 0 * h 2 1 - h 1 1 * h 2 0 := by
    have := congrFun (congrFun hadj 2) 0
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this
    linear_combination -this
  have hadj1 : h 1 2 = h 2 0 * h 0 1 - h 2 1 * h 0 0 := by
    have := congrFun (congrFun hadj 2) 1
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this
    linear_combination -this
  have hadj2 : h 2 2 = h 0 0 * h 1 1 - h 0 1 * h 1 0 := by
    have := congrFun (congrFun hadj 2) 2
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this
    linear_combination -this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot, rodrigues, Fin.sum_univ_three]
  · linear_combination c * hrow00
  · linear_combination c * hrow01 + s * hadj2
  · linear_combination c * hrow02 - s * hadj1
  · linear_combination c * hrow01 - s * hadj2
  · linear_combination c * hrow11
  · linear_combination c * hrow12 + s * hadj0
  · linear_combination c * hrow02 + s * hadj1
  · linear_combination c * hrow12 - s * hadj0
  · linear_combination c * hrow22

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404079.main) := by
  rintro ⟨c, s, hcs, hs, hdeg⟩
  have h1c : 1 - c ≠ 0 := by
    intro h
    have hc1 : c = 1 := sub_eq_zero.mp h |>.symm
    rw [hc1] at hcs
    have hs2 : s ^ 2 = 0 := by linear_combination hcs
    exact hs (sq_eq_zero_iff.mp hs2)
  let f1 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f2 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X 1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf1_eq : ∀ X, f1 X = X 0 0 := fun _ => rfl
  have hf2_eq : ∀ X, f2 X = X 1 1 := fun _ => rfl
  have hlin : LinearIndependent ℂ ![f1, f2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ =>
      φ !![1, 0, 0; 0, 0, 0; 0, 0, 0]) hg
    have h1 := congrArg (fun φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ =>
      φ !![0, 0, 0; 0, 1, 0; 0, 0, 0]) hg
    simp [Fin.sum_univ_two, hf1_eq, hf2_eq] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  let a : ℂ := c + (1 - c) * (1 / 4 : ℂ)
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2
  have hr2 : r ^ 2 = 1 / 2 := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp only [r, div_pow, hsq]
    norm_num
  have hr_ne : r ≠ 0 := by
    intro h
    rw [h] at hr2
    norm_num at hr2
  let S : Set (Matrix (Fin 3) (Fin 3) ℂ) := cl (rot c s) ∩ {X | f1 X = a ∧ f2 X = a}
  have hfin : S.Finite := by
    let T : Finset (ℂ × ℂ × ℂ) :=
      ({(1 / 2 : ℂ), -(1 / 2 : ℂ)} : Finset ℂ) ×ˢ
        (({(1 / 2 : ℂ), -(1 / 2 : ℂ)} : Finset ℂ) ×ˢ ({r, -r} : Finset ℂ))
    have hsub : S ⊆ (T.image fun p => rodrigues c s p.1 p.2.1 p.2.2 : Set _) := by
      rintro X ⟨⟨h, hh, rfl⟩, hf1, hf2⟩
      rw [conj_eq_rodrigues c s hh] at hf1 hf2 ⊢
      have hx2 : (h 0 2) ^ 2 = (1 / 2 : ℂ) ^ 2 := by
        have : c + (1 - c) * (h 0 2) ^ 2 = c + (1 - c) * (1 / 4 : ℂ) := hf1
        have : (1 - c) * ((h 0 2) ^ 2 - 1 / 4) = 0 := by linear_combination this
        have : (h 0 2) ^ 2 - 1 / 4 = 0 := (mul_eq_zero.mp this).resolve_left h1c
        linear_combination this
      have hy2 : (h 1 2) ^ 2 = (1 / 2 : ℂ) ^ 2 := by
        have : c + (1 - c) * (h 1 2) ^ 2 = c + (1 - c) * (1 / 4 : ℂ) := hf2
        have : (1 - c) * ((h 1 2) ^ 2 - 1 / 4) = 0 := by linear_combination this
        have : (h 1 2) ^ 2 - 1 / 4 = 0 := (mul_eq_zero.mp this).resolve_left h1c
        linear_combination this
      have hcol : (h 0 2) ^ 2 + (h 1 2) ^ 2 + (h 2 2) ^ 2 = 1 := by
        have := congrFun (congrFun hh.1 2) 2
        simp [Matrix.mul_apply, Fin.sum_univ_three] at this
        linear_combination this
      have hz2 : (h 2 2) ^ 2 = r ^ 2 := by
        linear_combination hcol - hx2 - hy2 - hr2
      have hx : h 0 2 = 1 / 2 ∨ h 0 2 = -(1 / 2) := sq_eq_sq_iff_eq_or_eq_neg.mp hx2
      have hy : h 1 2 = 1 / 2 ∨ h 1 2 = -(1 / 2) := sq_eq_sq_iff_eq_or_eq_neg.mp hy2
      have hz : h 2 2 = r ∨ h 2 2 = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hz2
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨(h 0 2, h 1 2, h 2 2), ?_, rfl⟩
      simp only [T, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hx, hy, hz⟩
    exact (Finset.finite_toSet _).subset hsub
  have hbound := hdeg f1 f2 a a hlin hfin
  let h0 : Matrix (Fin 3) (Fin 3) ℂ := !![r, 1 / 2, 1 / 2; -r, 1 / 2, 1 / 2; 0, -r, r]
  have hh0 : h0 ∈ SO3 := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h0, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | linear_combination 2 * hr2 | linear_combination hr2 | linear_combination -hr2
    · simp [h0, Matrix.det_fin_three]
      linear_combination 2 * hr2
  let D1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let D2 : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hso3_mul : ∀ {A B : Matrix (Fin 3) (Fin 3) ℂ}, A ∈ SO3 → B ∈ SO3 → A * B ∈ SO3 := by
    intro A B hA hB
    refine ⟨?_, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩
    calc (A * B).transpose * (A * B)
        = B.transpose * (A.transpose * A) * B := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose]
      _ = B.transpose * B := by rw [hA.1, mul_one]
      _ = 1 := hB.1
  have hD1 : D1 ∈ SO3 := by
    refine ⟨?_, by simp [D1, Matrix.det_fin_three]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D1, Matrix.mul_apply, Fin.sum_univ_three]
  have hD2 : D2 ∈ SO3 := by
    refine ⟨?_, by simp [D2, Matrix.det_fin_three]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D2, Matrix.mul_apply, Fin.sum_univ_three]
  let X0 := h0 * rot c s * h0⁻¹
  let X1 := (D1 * h0) * rot c s * (D1 * h0)⁻¹
  let X2 := (D2 * h0) * rot c s * (D2 * h0)⁻¹
  have hX0_eq : X0 = rodrigues c s (1 / 2) (1 / 2) r := by
    simpa [X0, h0] using conj_eq_rodrigues c s hh0
  have hX1_eq : X1 = rodrigues c s (1 / 2) (-(1 / 2)) (-r) := by
    have h1 := conj_eq_rodrigues c s (hso3_mul hD1 hh0)
    have c0 : (D1 * h0) 0 2 = 1 / 2 := by simp [D1, h0, Matrix.mul_apply, Fin.sum_univ_three]
    have c1 : (D1 * h0) 1 2 = -(1 / 2) := by simp [D1, h0, Matrix.mul_apply, Fin.sum_univ_three]
    have c2 : (D1 * h0) 2 2 = -r := by simp [D1, h0, Matrix.mul_apply, Fin.sum_univ_three]
    rw [c0, c1, c2] at h1
    exact h1
  have hX2_eq : X2 = rodrigues c s (-(1 / 2)) (1 / 2) (-r) := by
    have h2 := conj_eq_rodrigues c s (hso3_mul hD2 hh0)
    have c0 : (D2 * h0) 0 2 = -(1 / 2) := by simp [D2, h0, Matrix.mul_apply, Fin.sum_univ_three]
    have c1 : (D2 * h0) 1 2 = 1 / 2 := by simp [D2, h0, Matrix.mul_apply, Fin.sum_univ_three]
    have c2 : (D2 * h0) 2 2 = -r := by simp [D2, h0, Matrix.mul_apply, Fin.sum_univ_three]
    rw [c0, c1, c2] at h2
    exact h2
  have hX0_mem : X0 ∈ S := by
    refine ⟨⟨h0, hh0, rfl⟩, ?_, ?_⟩
    · rw [hX0_eq, hf1_eq]; simp [rodrigues, a]; left; norm_num
    · rw [hX0_eq, hf2_eq]; simp [rodrigues, a]; left; norm_num
  have hX1_mem : X1 ∈ S := by
    refine ⟨⟨D1 * h0, hso3_mul hD1 hh0, rfl⟩, ?_, ?_⟩
    · rw [hX1_eq, hf1_eq]; simp [rodrigues, a]; left; norm_num
    · rw [hX1_eq, hf2_eq]; simp [rodrigues, a]; left; norm_num
  have hX2_mem : X2 ∈ S := by
    refine ⟨⟨D2 * h0, hso3_mul hD2 hh0, rfl⟩, ?_, ?_⟩
    · rw [hX2_eq, hf1_eq]; simp [rodrigues, a]; left; norm_num
    · rw [hX2_eq, hf2_eq]; simp [rodrigues, a]; left; norm_num
  have h01 : X0 ≠ X1 := by
    intro h
    have h01' := congrFun (congrFun h 0) 1
    have h10' := congrFun (congrFun h 1) 0
    rw [hX0_eq, hX1_eq] at h01' h10'
    simp [rodrigues] at h01' h10'
    have hsr : 4 * s * r = 0 := by linear_combination h10' - h01'
    have hsr' : s * r = 0 := by
      have : (4 : ℂ) * (s * r) = 0 := by linear_combination hsr
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact (mul_eq_zero.mp hsr').elim hs hr_ne
  have h02 : X0 ≠ X2 := by
    intro h
    have h01' := congrFun (congrFun h 0) 1
    have h10' := congrFun (congrFun h 1) 0
    rw [hX0_eq, hX2_eq] at h01' h10'
    simp [rodrigues] at h01' h10'
    have hsr : 4 * s * r = 0 := by linear_combination h10' - h01'
    have hsr' : s * r = 0 := by
      have : (4 : ℂ) * (s * r) = 0 := by linear_combination hsr
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact (mul_eq_zero.mp hsr').elim hs hr_ne
  have h12 : X1 ≠ X2 := by
    intro h
    have h02' := congrFun (congrFun h 0) 2
    have h20' := congrFun (congrFun h 2) 0
    rw [hX1_eq, hX2_eq] at h02' h20'
    simp [rodrigues] at h02' h20'
    have hs0 : 2 * s = 0 := by linear_combination h20' - h02'
    exact hs (by linear_combination (1 / 2 : ℂ) * hs0)
  have h3_le : 3 ≤ S.ncard := by
    have hsub3 : ({X0, X1, X2} : Set _) ⊆ S := by
      intro X hX
      rcases hX with rfl | rfl | rfl
      · exact hX0_mem
      · exact hX1_mem
      · exact hX2_mem
    have hcard3 : ({X0, X1, X2} : Set _).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]),
        Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub3 hfin
    omega
  change S.ncard ≤ 2 at hbound
  omega
