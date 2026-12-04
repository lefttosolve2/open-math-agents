import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1

/-!
Proof of `OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1`:
reduces the lattice-square approximation property for an arbitrary null-area Jordan
embedding `γ : Circle → ℝ²` to the normalized case `γ' 1 = 0` and
`dist (γ' 1) (γ' (-1)) = 1`, transporting grid squares back via nearest-integer
lattice rounding.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal EuclideanGeometry Pointwise

private lemma dist_le_of_coord_le {p q : ℝ²} {h : ℝ} (hh : 0 ≤ h)
    (h0 : |p 0 - q 0| ≤ h / 2) (h1 : |p 1 - q 1| ≤ h / 2) :
    dist p q ≤ h := by
  have hsq : dist p q ^ 2 ≤ h ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq]
    have s0 : |p 0 - q 0| ^ 2 ≤ (h / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : |p 1 - q 1| ^ 2 ≤ (h / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma abs_round_mul_sub_le (x h : ℝ) (hh : 0 < h) :
    |((round (x / h) : ℤ) : ℝ) * h - x| ≤ h / 2 := by
  have h1 : |x / h - (round (x / h) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / h)
  have h2 : |(round (x / h) : ℝ) - x / h| ≤ 1 / 2 := by
    rwa [abs_sub_comm] at h1
  have eq : ((round (x / h) : ℤ) : ℝ) * h - x = ((round (x / h) : ℝ) - x / h) * h := by
    field_simp [hh.ne']
  rw [eq, abs_mul, abs_of_pos hh]
  linarith [mul_le_mul_of_nonneg_right h2 hh.le]

private lemma dist_add_add_le_aux (x₁ y₁ x₂ y₂ : ℝ²) :
    dist (x₁ + y₁) (x₂ + y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have eq : x₁ + y₁ - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by abel
  rw [eq]
  exact norm_add_le _ _

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1 := by
  intro hnorm γ hγ hvol
  have h1ne : (1 : Circle) ≠ (-1 : Circle) := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  let L : ℝ := dist (γ 1) (γ (-1))
  have hL : 0 < L := dist_pos.mpr (fun h => h1ne (hγ.injective h))
  let γ' : Circle → ℝ² := fun t => L⁻¹ • (γ t - γ 1)
  have hγ'1 : γ' 1 = 0 := by
    simp [γ']
  have hγ'dist : dist (γ' 1) (γ' (-1)) = 1 := by
    change dist (L⁻¹ • (γ 1 - γ 1)) (L⁻¹ • (γ (-1) - γ 1)) = 1
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    exact inv_mul_cancel₀ hL.ne'
  have hγ'emb : IsEmbedding γ' := by
    let φ : ℝ² ≃ₜ ℝ² :=
      { toFun := fun x => L⁻¹ • (x - γ 1)
        invFun := fun y => L • y + γ 1
        left_inv := fun x => by
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_add_cancel]
        right_inv := fun y => by
          dsimp only
          rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact φ.isEmbedding.comp hγ
  have hγ'vol : volume (Set.range γ') = 0 := by
    have hrange : Set.range γ' = L⁻¹ • ((-γ 1) +ᵥ Set.range γ) := by
      ext y
      simp only [Set.mem_range, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add, γ']
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨-γ 1 + γ t, ⟨γ t, ⟨t, rfl⟩, rfl⟩, by rw [sub_eq_add_neg, add_comm]⟩
      · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
        exact ⟨t, by rw [sub_eq_add_neg, add_comm]⟩
    rw [hrange, Measure.addHaar_smul, measure_vadd, hvol, mul_zero]
  obtain ⟨K, hK⟩ := hnorm γ' hγ'emb hγ'vol hγ'1 hγ'dist
  let ρ : ℝ := L / (2 * ((K : ℝ) + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  have hδ : 0 < min (ε / 4) ρ := lt_min (by positivity) hρ
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt hδ
  let h' : ℝ := 1 / ((m' : ℝ) + 1)
  have hh' : 0 < h' := by positivity
  have hh'ε : 4 * h' ≤ ε := by
    have h1 : h' ≤ ε / 4 := (hm'.le).trans (min_le_left _ _)
    linarith
  have hh'ρ : h' ≤ ρ := (hm'.le).trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hh' hL)
  have hLN : L * (1 / ((N : ℝ) + 1)) ≤ h' := by
    have h1 := mul_le_mul_of_nonneg_left hN.le hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at h1
  obtain ⟨m, i, j, u, v, hmesh, hside, hnear⟩ := hK N
  let h : ℝ := 1 / ((m : ℝ) + 1)
  let a : ℝ² := !₂[(i : ℝ) * h, (j : ℝ) * h]
  let b : ℝ² := !₂[(u : ℝ) * h, (v : ℝ) * h]
  let d : ℝ² := !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h]
  let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
  have hL4h : L * (4 * h) ≤ h' :=
    (mul_le_mul_of_nonneg_left hmesh hL.le).trans hLN
  let aw : ℝ² := L • a + γ 1
  let bw : ℝ² := L • b
  let dw : ℝ² := L • d
  let w : Fin 4 → ℝ² := fun k => L • z k + γ 1
  let i' : ℤ := round (aw 0 / h')
  let j' : ℤ := round (aw 1 / h')
  let u' : ℤ := round (bw 0 / h')
  let v' : ℤ := round (bw 1 / h')
  let a' : ℝ² := !₂[(i' : ℝ) * h', (j' : ℝ) * h']
  let b' : ℝ² := !₂[(u' : ℝ) * h', (v' : ℝ) * h']
  let d' : ℝ² := !₂[((-v' : ℤ) : ℝ) * h', (u' : ℝ) * h']
  let z' : Fin 4 → ℝ² := ![a', a' + b', a' + b' + d', a' + d']
  have hda : dist a' aw ≤ h' :=
    dist_le_of_coord_le hh'.le
      (by simpa [a', i'] using abs_round_mul_sub_le (aw 0) h' hh')
      (by simpa [a', j'] using abs_round_mul_sub_le (aw 1) h' hh')
  have hdb : dist b' bw ≤ h' :=
    dist_le_of_coord_le hh'.le
      (by simpa [b', u'] using abs_round_mul_sub_le (bw 0) h' hh')
      (by simpa [b', v'] using abs_round_mul_sub_le (bw 1) h' hh')
  have hdw0 : dw 0 = -bw 1 := by
    simp [dw, bw, d, b, PiLp.smul_apply]
  have hdw1 : dw 1 = bw 0 := by
    simp [dw, bw, d, b, PiLp.smul_apply]
  have hdd : dist d' dw ≤ h' := by
    apply dist_le_of_coord_le hh'.le
    · have h0 := abs_round_mul_sub_le (bw 1) h' hh'
      have eq : d' 0 - dw 0 = -(((v' : ℝ) * h') - bw 1) := by
        simp [d', hdw0, v']
        ring
      rw [eq, abs_neg]
      exact h0
    · simpa [d', hdw1, u'] using abs_round_mul_sub_le (bw 0) h' hh'
  refine ⟨m', i', j', u', v', hh'ε, ?_, ?_⟩
  · change ρ ≤ dist (z' 0) (z' 1)
    have hz'01 : dist (z' 0) (z' 1) = ‖b'‖ := by
      simp [z', dist_eq_norm]
    have hz01 : dist (z 0) (z 1) = ‖b‖ := by
      simp [z, dist_eq_norm]
    have hbw : ‖bw‖ = L * dist (z 0) (z 1) := by
      rw [hz01, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    have hbw_lb : L / ((K : ℝ) + 1) ≤ ‖bw‖ := by
      rw [hbw]
      have h1 := mul_le_mul_of_nonneg_left hside hL.le
      linarith [show L * (1 / ((K : ℝ) + 1)) = L / ((K : ℝ) + 1) by ring]
    have htri : ‖bw‖ - ‖b'‖ ≤ h' := by
      calc ‖bw‖ - ‖b'‖ ≤ ‖bw - b'‖ := norm_sub_norm_le bw b'
        _ = dist bw b' := (dist_eq_norm bw b').symm
        _ = dist b' bw := dist_comm bw b'
        _ ≤ h' := hdb
    rw [hz'01]
    have hρ2 : L / ((K : ℝ) + 1) - ρ = ρ := by
      dsimp [ρ]
      field_simp
      ring
    linarith
  · intro k
    obtain ⟨t, ht⟩ := hnear k
    refine ⟨t, ?_⟩
    have hwt : dist (w k) (γ t) ≤ h' := by
      have hγt : γ t = L • γ' t + γ 1 := by
        simp [γ', smul_smul, mul_inv_cancel₀ hL.ne']
      calc dist (w k) (γ t)
          = dist (L • z k + γ 1) (L • γ' t + γ 1) := by rw [← hγt]
        _ = dist (L • z k) (L • γ' t) := dist_add_right _ _ _
        _ = L * dist (z k) (γ' t) := by
            rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hL]
        _ ≤ L * (4 * h) := mul_le_mul_of_nonneg_left ht hL.le
        _ ≤ h' := hL4h
    have hzw : dist (z' k) (w k) ≤ 3 * h' := by
      fin_cases k
      · have hw0 : w 0 = aw := rfl
        change dist a' (w 0) ≤ 3 * h'
        rw [hw0]
        linarith
      · have hw1 : w 1 = aw + bw := by
          simp only [w, z, aw, bw, Matrix.cons_val_one, Matrix.cons_val_zero, smul_add]
          abel
        change dist (a' + b') (w 1) ≤ 3 * h'
        rw [hw1]
        linarith [dist_add_add_le_aux a' b' aw bw]
      · have hw2 : w 2 = aw + bw + dw := by
          simp only [w, z, aw, bw, dw, Matrix.cons_val, smul_add]
          abel
        change dist (a' + b' + d') (w 2) ≤ 3 * h'
        rw [hw2]
        have h1 := dist_add_add_le_aux (a' + b') d' (aw + bw) dw
        have h2 := dist_add_add_le_aux a' b' aw bw
        linarith
      · have hw3 : w 3 = aw + dw := by
          simp only [w, z, aw, dw, Matrix.cons_val, smul_add]
          abel
        change dist (a' + d') (w 3) ≤ 3 * h'
        rw [hw3]
        linarith [dist_add_add_le_aux a' d' aw dw]
    calc dist (z' k) (γ t)
        ≤ dist (z' k) (w k) + dist (w k) (γ t) := dist_triangle _ _ _
      _ ≤ 3 * h' + h' := add_le_add hzw hwt
      _ = 4 * h' := by ring
