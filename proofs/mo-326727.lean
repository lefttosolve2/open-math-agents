import OMAStatements.S_mo_326727

/-!
# The witness family generates `SL(2, ℂ)`

Squaring a product of two family values gives upper transvections with
coefficients on a circle. Sums of these coefficients fill a disk, and integer
multiples give arbitrary coefficients. Conjugation gives the lower transvections.
-/

open Matrix Metric
open scoped MatrixGroups

namespace Mo326727Group

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- The witness family on the complex unit circle. -/
noncomputable def family (z : Circle) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, (z : ℂ); -(z : ℂ)⁻¹, 0], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem coe_family (z : Circle) :
    (family z : Mat₂) = !![1, (z : ℂ); -(z : ℂ)⁻¹, 0] := rfl

private abbrev generated : Subgroup (SpecialLinearGroup (Fin 2) ℂ) :=
  Subgroup.closure (Set.range family)

private abbrev upper (t : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t

private abbrev lower (t : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t

private theorem coe_upper (t : ℂ) : (upper t : Mat₂) = !![1, t; 0, 1] := by
  rw [SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private theorem coe_lower (t : ℂ) : (lower t : Mat₂) = !![1, 0; t, 1] := by
  rw [SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private theorem family_mem (z : Circle) : family z ∈ generated := Subgroup.subset_closure ⟨z, rfl⟩

private theorem coe_pair (z : Circle) :
    ((family (-z) * (family z)⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Mat₂) =
      !![-1, -2 * (z : ℂ); 0, -1] := by
  change (family (-z) : Mat₂) * Matrix.adjugate (family z : Mat₂) = _
  rw [coe_family, coe_family, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

private theorem upper_circle_mem (z : Circle) : upper (4 * (z : ℂ)) ∈ generated := by
  let A := family (-z) * (family z)⁻¹
  have hA : A ∈ generated := generated.mul_mem (family_mem (-z)) (generated.inv_mem (family_mem z))
  have h : A * A = upper (4 * (z : ℂ)) := by
    apply Subtype.ext
    change (A : Mat₂) * (A : Mat₂) = (upper (4 * (z : ℂ)) : Mat₂)
    have hA_coe : (A : Mat₂) = !![-1, -2 * (z : ℂ); 0, -1] := coe_pair z
    rw [hA_coe, coe_upper, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  exact h ▸ generated.mul_mem hA hA

/-- A complex number of norm at most two is a sum of two unit complex numbers. -/
private theorem sum_circle (a : ℂ) (ha : ‖a‖ ≤ 2) :
    ∃ u v : Circle, (u : ℂ) + (v : ℂ) = a := by
  by_cases hz : a = 0
  · exact ⟨1, -1, by simp [hz]⟩
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr hz
  let phase : Circle := ⟨a / (‖a‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne'])⟩
  let r : ℝ := ‖a‖ / 2
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith
  have hsq : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := by
    apply Real.sq_sqrt
    nlinarith only [mul_self_le_mul_self hr₀ hr₁]
  let point : Circle := ⟨Complex.mk r (Real.sqrt (1 - r ^ 2)), mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (r * r + Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) = 1
    rw [← sq, ← sq, hsq, show r ^ 2 + (1 - r ^ 2) = 1 by ring, Real.sqrt_one])⟩
  have hsum : (point : ℂ) + (point⁻¹ : Circle) = (‖a‖ : ℂ) := by
    rw [Circle.coe_inv_eq_conj, Complex.add_conj]
    change ((2 * r : ℝ) : ℂ) = (‖a‖ : ℂ)
    congr 1
    dsimp [r]
    ring
  refine ⟨phase * point, phase * point⁻¹, ?_⟩
  rw [Circle.coe_mul, Circle.coe_mul, ← mul_add, hsum]
  change a / (‖a‖ : ℂ) * (‖a‖ : ℂ) = a
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

private theorem upper_disk_mem (t : ℂ) (ht : ‖t‖ ≤ 1) : upper t ∈ generated := by
  have h : ‖t / (4 : ℂ)‖ ≤ 2 := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith
  obtain ⟨u, v, huv⟩ := sum_circle (t / 4) h
  have he : 4 * (u : ℂ) + 4 * (v : ℂ) = t := by rw [← mul_add, huv]; ring
  have hm := generated.mul_mem (upper_circle_mem u) (upper_circle_mem v)
  rw [← SpecialLinearGroup.transvection_add, he] at hm
  exact hm

private theorem upper_nat_mul_mem (t : ℂ) (ht : upper t ∈ generated) (k : ℕ) :
    upper ((k : ℂ) * t) ∈ generated := by
  induction k with
  | zero => simp [upper]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    change SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((k : ℂ) * t + t)
      ∈ generated
    rw [SpecialLinearGroup.transvection_add]
    exact generated.mul_mem ih ht

private theorem upper_mem (t : ℂ) : upper t ∈ generated := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖t‖
  have hkpos : 0 < (k : ℝ) := (norm_nonneg t).trans_lt hk
  have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hkpos.ne')
  have hsmall : ‖t / (k : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_one hkpos).mpr hk.le
  have he : (k : ℂ) * (t / (k : ℂ)) = t := by field_simp
  simpa only [he] using upper_nat_mul_mem _ (upper_disk_mem _ hsmall) k

private theorem conjugate_upper (t : ℂ) : (family 1)⁻¹ * upper t * family 1 = lower (-t) := by
  apply Subtype.ext
  change Matrix.adjugate (family 1 : Mat₂) * (upper t : Mat₂) * (family 1 : Mat₂) =
    (lower (-t) : Mat₂)
  rw [coe_family, coe_upper, coe_lower, Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem lower_mem (t : ℂ) : lower t ∈ generated := by
  have h := generated.mul_mem
    (generated.mul_mem (generated.inv_mem (family_mem 1)) (upper_mem (-t))) (family_mem 1)
  rwa [conjugate_upper, neg_neg] at h

/-- The algebraic subgroup generated by the image of the witness is all of `SL(2, ℂ)`. -/
theorem closure_range_family : Subgroup.closure (Set.range family) = ⊤ := by
  refine le_antisymm le_top (fun A _ ↦ Matrix.SL2.transvection_induction
    (fun B ↦ B ∈ generated) ?_ (fun _ _ ↦ generated.mul_mem) A)
  intro i j hij t
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact upper_mem t
  · exact lower_mem t
  · exact (hij rfl).elim

end Mo326727Group

namespace Mo326727Spectrum

open Matrix Filter
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal Topology

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ

open Mo326727Group (family)

lemma family_laurent : ∀ i j, ∃ p : LaurentPolynomial ℂ, ∀ z : Circle,
    family z i j = LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p := by
  intro i j
  refine ⟨!![1, LaurentPolynomial.T 1; -LaurentPolynomial.T (-1), 0] i j, ?_⟩
  intro z
  fin_cases i <;> fin_cases j <;> simp [family, Circle.toUnits_apply]

private noncomputable def diagonalPhase (z : Circle) : Mat :=
  Matrix.diagonal ![(z : ℂ), 1]

private noncomputable def transition (s : ℂ) : Mat := !![s, s; -1, 0]

/-- One factor in the telescoping identity for the sampled product. -/
private lemma family_mul_diagonal_pow (z : Circle) (k : ℕ) :
    (family (z ^ k) : Mat) * diagonalPhase z ^ k =
      diagonalPhase z ^ (k + 1) * transition (z : ℂ)⁻¹ := by
  simp only [diagonalPhase, Matrix.diagonal_pow, family, Circle.coe_pow, transition]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, pow_succ, z.coe_ne_zero]

private lemma descending_prod (z : Circle) (k : ℕ) :
    (((List.range k).reverse).map fun j => (family (z ^ j) : Mat)).prod =
      diagonalPhase z ^ k * transition (z : ℂ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, ← mul_assoc, family_mul_diagonal_pow,
      mul_assoc, ← pow_succ']

private noncomputable def samplePhase (n : ℕ) : Circle := Circle.exp (2 * Real.pi / n)

private lemma samplePhase_pow (n k : ℕ) :
    samplePhase n ^ k = Circle.exp (2 * Real.pi * k / n) := by
  unfold samplePhase
  rw [← Circle.exp_natCast_mul]
  congr 1
  ring

private lemma samplePhase_pow_self {n : ℕ} (hn : n ≠ 0) : samplePhase n ^ n = 1 := by
  rw [samplePhase_pow, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
  apply Subtype.ext
  simp

private lemma sampledProduct_eq_pow {n : ℕ} (hn : n ≠ 0) :
    (OMA.S_mo_326727.sampledProduct family n : Mat) = transition (samplePhase n : ℂ)⁻¹ ^ n := by
  have hsample : (fun j : ℕ => family (Circle.exp (2 * Real.pi * j / n))) =
      (fun j => family (samplePhase n ^ j)) := by
    funext j
    rw [samplePhase_pow]
  let coeSL : SL →* Mat := Matrix.SpecialLinearGroup.coeMonoidHom
  change coeSL ((((List.range n).reverse.flatMap fun j : ℕ => [(j : ℝ)]).map
    fun j : ℝ => family (Circle.exp (2 * Real.pi * j / n))).prod) = _
  rw [← List.map_eq_flatMap, List.map_map]
  change coeSL (((List.range n).reverse.map
    fun j : ℕ => family (Circle.exp (2 * Real.pi * ↑j / n))).prod) = _
  rw [hsample]
  rw [map_list_prod, List.map_map]
  change (((List.range n).reverse.map fun j => (family (samplePhase n ^ j) : Mat))).prod = _
  rw [descending_prod]
  have hz : (samplePhase n : ℂ) ^ n = 1 := by
    exact_mod_cast congrArg (fun z : Circle => (z : ℂ)) (samplePhase_pow_self hn)
  have hd : diagonalPhase (samplePhase n) ^ n = 1 := by
    rw [diagonalPhase, Matrix.diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz]
  rw [hd, one_mul]

private lemma transition_one_cube : transition 1 ^ 3 = -(1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transition, pow_succ, Matrix.mul_fin_two, Matrix.one_apply]

private lemma continuous_transition : Continuous transition := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [transition] <;>
    first | exact continuous_id | exact continuous_const

private lemma transition_cube_norm_tendsto :
    Tendsto (fun n => ‖transition (samplePhase n : ℂ)⁻¹ ^ 3‖) atTop (𝓝 1) := by
  have hangle : Tendsto (fun n : ℕ => 2 * Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hphase : Tendsto samplePhase atTop (𝓝 1) := by
    unfold samplePhase
    simpa [Function.comp_def] using (Circle.exp.continuous.tendsto 0).comp hangle
  have hinv : Tendsto (fun n => ((samplePhase n)⁻¹ : Circle)) atTop (𝓝 1) := by
    simpa using hphase.inv
  have hs : Tendsto (fun n => (samplePhase n : ℂ)⁻¹) atTop (𝓝 1) := by
    have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    have hcoe : Tendsto (fun n => (((samplePhase n)⁻¹ : Circle) : ℂ))
        atTop (𝓝 ((1 : Circle) : ℂ)) := (hc.tendsto (1 : Circle)).comp hinv
    simpa only [Circle.coe_inv, Circle.coe_one] using hcoe
  have hcube := ((continuous_transition.tendsto 1).comp hs).pow 3
  simpa [transition_one_cube] using hcube.norm

theorem not_exponential :
    ¬ (∃ r : ℝ≥0, 1 < r ∧ ∀ᶠ n : ℕ in atTop,
      (r : ℝ≥0∞) ^ n ≤ spectralRadius ℂ (OMA.S_mo_326727.sampledProduct family n : Mat)) := by
  rintro ⟨r, hr, hgrowth⟩
  -- Cubing the transition matrix makes its limit scalar, with operator norm one.
  have hr3 : 1 < (r : ℝ) ^ 3 := one_lt_pow₀ (by exact_mod_cast hr) (by decide)
  have hnorm := transition_cube_norm_tendsto.eventually (gt_mem_nhds hr3)
  have hnz : ∀ᶠ n : ℕ in atTop, n ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => Nat.ne_of_gt hn
  obtain ⟨n, hn, hlow, hhigh⟩ := (hnz.and (hgrowth.and hnorm)).exists
  let T := transition (samplePhase n : ℂ)⁻¹
  have hnorm_lt : ‖T ^ 3‖₊ < r ^ 3 := by exact_mod_cast hhigh
  have hp : (T ^ n) ^ 3 = (T ^ 3) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcast : ((‖T ^ 3‖₊ : ℝ≥0∞) ^ n) < ((r : ℝ≥0∞) ^ n) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm n 3, pow_mul]
    rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ENNReal.coe_lt_coe]
    exact pow_lt_pow_left₀ hnorm_lt bot_le hn
  have hnorm_pow : ‖(T ^ 3) ^ n‖₊ ≤ ‖T ^ 3‖₊ ^ n := nnnorm_pow_le (T ^ 3) n
  rw [sampledProduct_eq_pow hn] at hlow
  exact hcast.not_ge (calc
    ((r : ℝ≥0∞) ^ n) ^ 3 ≤ (spectralRadius ℂ (T ^ n)) ^ 3 := pow_le_pow_left' hlow 3
    _ ≤ spectralRadius ℂ ((T ^ n) ^ 3) := spectrum.spectralRadius_pow_le _ 3 (by decide)
    _ = spectralRadius ℂ ((T ^ 3) ^ n) := by rw [hp]
    _ ≤ (‖(T ^ 3) ^ n‖₊ : ℝ≥0∞) := spectrum.spectralRadius_le_nnnorm _
    _ ≤ (‖T ^ 3‖₊ : ℝ≥0∞) ^ n := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr hnorm_pow)

theorem disproof_of_generation (hgen : Subgroup.closure (Set.range family) = ⊤) :
    ¬ (type_of% @OMA.S_mo_326727.main) := by
  intro h
  rcases h 2 (by decide) family family_laurent with hgrowth | ⟨H, hproper, _, hsub⟩
  · exact not_exponential hgrowth
  · apply hproper
    apply top_unique
    rw [← hgen]
    exact (Subgroup.closure_le H).mpr hsub

end Mo326727Spectrum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326727.main) :=
  Mo326727Spectrum.disproof_of_generation Mo326727Group.closure_range_family
