import OMAStatements.S_mo_316975

namespace OMA.S_mo_316975.Aux

open OMA.S_mo_316975

lemma ultra_add {a b : ℚ_[2]} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) : ‖a + b‖ ≤ M :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

lemma ultra_sub {a b : ℚ_[2]} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) : ‖a - b‖ ≤ M := by
  rw [sub_eq_add_neg]
  exact ultra_add ha (by rwa [norm_neg])

lemma tri {x y z : ℚ_[2]} {X Y Z : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hz : ‖z‖ ≤ Z) :
    ‖x * y * z‖ ≤ X * Y * Z := by
  have hX : 0 ≤ X := (norm_nonneg _).trans hx
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hX) hz (norm_nonneg _) (mul_nonneg hX hY)

lemma box_std_apply (c x : Fin 3 → ℚ_[2]) (j : Fin 3) :
    (∑ i, (x i * c i) • (Pi.basisFun ℚ_[2] (Fin 3)) i) j = x j * c j := by
  fin_cases j <;> simp [Pi.single_apply]

lemma mem_box (c : Fin 3 → ℚ_[2]) (hc : ∀ i, c i ≠ 0) (v : Fin 3 → ℚ_[2]) :
    v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c ↔ ∀ i, ‖v i‖ ≤ ‖c i‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [box_std_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx i)
  · intro h
    refine ⟨fun i => v i / c i, fun i => ?_, ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (h i) (norm_nonneg _)
    · funext j
      rw [box_std_apply]
      exact (div_mul_cancel₀ (v j) (hc j)).symm

lemma norm_two : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  have h := Padic.norm_p (p := 2)
  push_cast at h
  rw [h]
  norm_num

lemma norm_eight : ‖(8 : ℚ_[2])‖ = 1 / 8 := by
  rw [show (8 : ℚ_[2]) = 2 ^ 3 by norm_num, norm_pow, norm_two]
  norm_num

end OMA.S_mo_316975.Aux

open OMA.S_mo_316975 OMA.S_mo_316975.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro h
  let e := Pi.basisFun ℚ_[2] (Fin 3)
  let c1 : Fin 3 → ℚ_[2] := ![1, 1, 8]
  let c2 : Fin 3 → ℚ_[2] := ![1, 8, 8]
  have hone : ∀ i, (1 : Fin 3 → ℚ_[2]) i ≠ 0 := by intro i; simp
  have hc1 : ∀ i, c1 i ≠ 0 := by intro i; fin_cases i <;> simp [c1]
  have hc2 : ∀ i, c2 i ≠ 0 := by intro i; fin_cases i <;> simp [c2]
  have hT1 : SameType (box e 1) (box e c1) :=
    ⟨e, c1, hc1, rfl, rfl, 2, by norm_num, by
      simp [c1, Fin.prod_univ_three, norm_eight, norm_two]; norm_num⟩
  have hT0 : SameType (box e 1) (box e 1) :=
    ⟨e, 1, hone, rfl, rfl, 1, one_ne_zero, by simp⟩
  have hT2 : SameType (box e 1) (box e c2) :=
    ⟨e, c2, hc2, rfl, rfl, 4, by norm_num, by
      rw [show (4 : ℚ_[2]) = 2 * 2 by norm_num]
      simp [c2, Fin.prod_univ_three, norm_eight, norm_two]; norm_num⟩
  have hD : ∃ r : ℝ, SqDist (box e 1) (box e c1) r ∧ SqDist (box e 1) (box e c2) r := by
    refine ⟨_, ⟨e, c1, hc1, rfl, rfl, rfl⟩, ⟨e, c2, hc2, rfl, rfl, ?_⟩⟩
    simp [c1, c2, Fin.sum_univ_three]
    ring
  obtain ⟨g, a, b, ha, hb, hX, hY⟩ :=
    h 2 ℚ_[2] 3 (by norm_num) (box e 1) (box e c1) (box e 1) (box e c2) hT1 hT0 hT2 hD
  clear h hT1 hT0 hT2 hD
  set A : Matrix (Fin 3) (Fin 3) ℚ_[2] := (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) with hA
  have m1 : ∀ v, v ∈ box e 1 ↔ ∀ i, ‖v i‖ ≤ 1 := by
    intro v; rw [mem_box 1 hone v]; simp
  have m2 : ∀ v, v ∈ box e c2 → ∀ i, i ≠ 0 → ‖v i‖ ≤ 1 / 8 := by
    intro v hv i hi
    have := (mem_box c2 hc2 v).1 hv i
    fin_cases i
    · exact absurd rfl hi
    · simpa [c2, norm_eight] using this
    · simpa [c2, norm_eight] using this
  have s1 : ∀ j : Fin 3, Pi.single j (1 : ℚ_[2]) ∈ box e 1 := by
    intro j; rw [m1]; intro i; rw [Pi.single_apply]; split_ifs <;> simp
  have s01 : ∀ j : Fin 3, j ≠ 2 → Pi.single j (1 : ℚ_[2]) ∈ box e c1 := by
    intro j hj; rw [mem_box c1 hc1]; intro i
    fin_cases j
    · fin_cases i <;> simp [c1]
    · fin_cases i <;> simp [c1]
    · exact absurd rfl hj
  have s0 : Pi.single 0 (1 : ℚ_[2]) ∈ box e c2 := by
    rw [mem_box c2 hc2]; intro i
    fin_cases i <;> simp [c2]
  have sub1 : ∀ v, v ∈ box e c1 → v ∈ box e 1 := by
    intro v hv; rw [m1]; intro i
    have := (mem_box c1 hc1 v).1 hv i
    fin_cases i <;> simp [c1, norm_eight] at this ⊢ <;> linarith
  -- entries of A are bounded by ‖a‖
  have F1 : ∀ i j, ‖A i j‖ ≤ ‖a‖ := by
    intro i j
    have hm : A.mulVec (Pi.single j 1) ∈ (fun v => a • v) '' box e 1 := by
      rw [← hX]; exact Set.mem_image_of_mem _ (s1 j)
    obtain ⟨y, hy, hay⟩ := hm
    have := congrFun hay i
    rw [Matrix.mulVec_single_one] at this
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at this
    rw [← this, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((m1 y).1 hy i)
  -- small entries
  have F2 : ∀ i j : Fin 3, i ≠ 0 → j ≠ 2 → ‖A i j‖ ≤ ‖b‖ * (1 / 8) := by
    intro i j hi hj
    have hm : A.mulVec (Pi.single j 1) ∈ (fun v => b • v) '' box e c2 := by
      rw [← hY]; exact Set.mem_image_of_mem _ (s01 j hj)
    obtain ⟨y, hy, hby⟩ := hm
    have := congrFun hby i
    rw [Matrix.mulVec_single_one] at this
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at this
    rw [← this, norm_mul]
    exact mul_le_mul_of_nonneg_left (m2 y hy i hi) (norm_nonneg _)
  -- ‖b‖ ≤ ‖a‖
  have F3 : ‖b‖ ≤ ‖a‖ := by
    have hm : b • Pi.single 0 (1 : ℚ_[2]) ∈ A.mulVec '' box e c1 := by
      rw [hY]; exact Set.mem_image_of_mem (fun v => b • v) s0
    obtain ⟨y, hy, hAy⟩ := hm
    have hm2 : A.mulVec y ∈ (fun v => a • v) '' box e 1 := by
      rw [← hX]; exact Set.mem_image_of_mem _ (sub1 y hy)
    rw [hAy] at hm2
    obtain ⟨z, hz, haz⟩ := hm2
    have := congrFun haz 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at this
    rw [← this, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((m1 z).1 hz 0)
  -- a right inverse up to the scalar a
  have F4 : ∀ j : Fin 3, ∃ x, x ∈ box e 1 ∧ A.mulVec x = a • Pi.single j 1 := by
    intro j
    have hm : a • Pi.single j (1 : ℚ_[2]) ∈ A.mulVec '' box e 1 := by
      rw [hX]; exact Set.mem_image_of_mem (fun v => a • v) (s1 j)
    obtain ⟨x, hx, hAx⟩ := hm
    exact ⟨x, hx, hAx⟩
  choose x hx hAx using F4
  let B : Matrix (Fin 3) (Fin 3) ℚ_[2] := Matrix.of fun i j => x j i
  have hAB : A * B = a • (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) := by
    ext i j
    have := congrFun (hAx j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [B, Matrix.of_apply]
    rw [this, Pi.single_apply]
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := fun i j => (m1 (x j)).1 (hx j) i
  have hdetB : ‖B.det‖ ≤ 1 := by
    rw [Matrix.det_fin_three]
    have t : ∀ i j k l m n : Fin 3, ‖B i j * B k l * B m n‖ ≤ 1 := by
      intro i j k l m n
      have := tri (hB i j) (hB k l) (hB m n)
      simpa using this
    exact ultra_sub (ultra_add (ultra_add (ultra_sub (ultra_sub (t _ _ _ _ _ _) (t _ _ _ _ _ _))
      (t _ _ _ _ _ _)) (t _ _ _ _ _ _)) (t _ _ _ _ _ _)) (t _ _ _ _ _ _)
  have hdetA1 : A.det = 1 := g.2
  have ha3 : ‖a‖ ^ 3 ≤ 1 := by
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, hdetA1, one_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at h1
    rw [← norm_pow, ← h1]
    exact hdetB
  have hdetA : ‖A.det‖ ≤ ‖a‖ * ‖a‖ * (‖b‖ * (1 / 8)) := by
    rw [Matrix.det_fin_three]
    have s10 := F2 1 0 (by decide) (by decide)
    have s11 := F2 1 1 (by decide) (by decide)
    have s20 := F2 2 0 (by decide) (by decide)
    have s21 := F2 2 1 (by decide) (by decide)
    refine ultra_sub (ultra_add (ultra_add (ultra_sub (ultra_sub ?_ ?_) ?_) ?_) ?_) ?_
    · exact (tri (F1 0 0) s11 (F1 2 2)).trans (le_of_eq (by ring))
    · exact (tri (F1 0 0) (F1 1 2) s21).trans (le_of_eq (by ring))
    · exact (tri (F1 0 1) s10 (F1 2 2)).trans (le_of_eq (by ring))
    · exact (tri (F1 0 1) (F1 1 2) s20).trans (le_of_eq (by ring))
    · exact (tri (F1 0 2) s10 (F1 2 1)).trans (le_of_eq (by ring))
    · exact (tri (F1 0 2) s11 (F1 2 0)).trans (le_of_eq (by ring))
  rw [hdetA1, norm_one] at hdetA
  have hb0 := norm_nonneg b
  have ha0 := norm_nonneg a
  have h5 : ‖a‖ * ‖a‖ * ‖b‖ ≤ ‖a‖ * ‖a‖ * ‖a‖ :=
    mul_le_mul_of_nonneg_left F3 (mul_nonneg ha0 ha0)
  nlinarith
