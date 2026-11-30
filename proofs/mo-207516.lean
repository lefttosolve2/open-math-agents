import OMAStatements.S_mo_207516
import Mathlib

open scoped Pointwise

namespace OMA.S_mo_207516

private lemma not_sqrt_half_le_half : ¬ ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) := by
  intro h
  have h1 : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 2) := (Real.sqrt_eq_rpow (1 / 2)).symm
  have h2 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 4) := (Real.sqrt_eq_rpow (1 / 4)).symm
  rw [h1, h2] at h
  have hsq : Real.sqrt (1 / 2) ^ 2 ≤ Real.sqrt (1 / 4) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg (1 / 4 : ℝ)]) h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private def E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
private def E1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

private lemma E0_posSemidef : E0.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i; fin_cases i <;> norm_num

private lemma E1_posSemidef : E1.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i; fin_cases i <;> norm_num

private lemma mixedDisc_diag (a : ℝ) :
    mixedDisc 2 (fill 2 1 1 (a • E0 + (1 - a) • E1) (a • E1 + (1 - a) • E0) (fun _ => E0)) =
      (a ^ 2 + (1 - a) ^ 2) / 2 := by
  unfold mixedDisc
  set d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1)
  have hd : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp [d]
  have hdet : Matrix.det (∑ k : Fin 2, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (fill 2 1 1 (a • E0 + (1 - a) • E1) (a • E1 + (1 - a) • E0) (fun _ => E0) k).map
        (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ)) =
      MvPolynomial.C (a * (1 - a)) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (a ^ 2 + (1 - a) ^ 2) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C ((1 - a) * a) * MvPolynomial.X 1 ^ 2 := by
    rw [Fin.sum_univ_two, Matrix.det_fin_two]
    have hF0 : fill 2 1 1 (a • E0 + (1 - a) • E1) (a • E1 + (1 - a) • E0) (fun _ => E0) 0 =
        a • E0 + (1 - a) • E1 := by simp [fill]
    have hF1 : fill 2 1 1 (a • E0 + (1 - a) • E1) (a • E1 + (1 - a) • E0) (fun _ => E0) 1 =
        a • E1 + (1 - a) • E0 := by simp [fill]
    rw [hF0, hF1]
    simp only [E0, E1, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_zero, map_add, map_mul, map_pow,
      Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte]
    ring
  rw [hdet]
  have hX0 : MvPolynomial.coeff d (MvPolynomial.C (a * (1 - a)) * (MvPolynomial.X (0 : Fin 2)) ^ 2) = 0 := by
    rw [MvPolynomial.coeff_C_mul, sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 ≠ d := by
      intro h
      have h1 := DFunLike.congr_fun h 1
      simp [d] at h1
    simp [hne]
  have hX1 : MvPolynomial.coeff d (MvPolynomial.C ((1 - a) * a) * (MvPolynomial.X (1 : Fin 2)) ^ 2) = 0 := by
    rw [MvPolynomial.coeff_C_mul, sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ d := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp [d] at h0
    simp [hne]
  have hX01 : MvPolynomial.coeff d (MvPolynomial.C (a ^ 2 + (1 - a) ^ 2) *
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) = a ^ 2 + (1 - a) ^ 2 := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul, ← hd, MvPolynomial.coeff_monomial]
    simp
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, hX0, hX1, hX01]
  simp [Nat.factorial]

private lemma not_discConcave_of_posSemidef
    {P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop}
    (h0 : P 2 E0) (h1 : P 2 E1) : ¬ DiscConcave P := by
  intro hconc
  have hc := hconc 2 1 1 le_rfl le_rfl (by norm_num) E0 E1 E1 E0 (fun _ => E0)
    h0 h1 h1 h0 (fun _ => h0)
  have hineq := hc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hineq
  simp only [mixedDisc_diag] at hineq
  have h0v : ((0 : ℝ) ^ 2 + (1 - 0) ^ 2) / 2 = 1 / 2 := by norm_num
  have h1v : ((1 : ℝ) ^ 2 + (1 - 1) ^ 2) / 2 = 1 / 2 := by norm_num
  have hmv : ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) / 2 = 1 / 4 := by norm_num
  have hexp : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  rw [h0v, h1v, hmv, hexp] at hineq
  apply not_sqrt_half_le_half
  linarith

private def box (u v : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ ![Set.Icc (0 : ℝ) u, Set.Icc (0 : ℝ) v]

private lemma isBody_box {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : IsBody 2 (box u v) := by
  refine ⟨⟨0, ?_⟩, ?_, ?_⟩
  · intro i _
    fin_cases i <;> simp [hu, hv]
  · exact isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  · exact convex_pi fun i _ => by fin_cases i <;> exact convex_Icc _ _

private lemma smul_box {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    c • box u v = box (c * u) (c * v) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i _
    have hyi := hy i (Set.mem_univ i)
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Set.mem_Icc] at hyi ⊢
      exact ⟨mul_nonneg hc hyi.1, mul_le_mul_of_nonneg_left hyi.2 hc⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Set.mem_Icc] at hyi ⊢
      exact ⟨mul_nonneg hc hyi.1, mul_le_mul_of_nonneg_left hyi.2 hc⟩
  · intro hx
    rcases eq_or_lt_of_le hc with rfl | hpos
    · refine ⟨0, fun i _ => by fin_cases i <;> simp [hu, hv], ?_⟩
      ext i
      have hxi := hx i (Set.mem_univ i)
      fin_cases i
      · simp only [Fin.zero_eta, zero_mul, Matrix.cons_val_zero, Set.mem_Icc] at hxi
        simp; linarith
      · simp only [Fin.mk_one, zero_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc] at hxi
        simp; linarith
    · refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hpos) x⟩
      intro i _
      have hxi := hx i (Set.mem_univ i)
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Set.mem_Icc] at hxi ⊢
        exact ⟨mul_nonneg (inv_nonneg.mpr hc) hxi.1,
          (inv_mul_le_iff₀ hpos).mpr hxi.2⟩
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Set.mem_Icc] at hxi ⊢
        exact ⟨mul_nonneg (inv_nonneg.mpr hc) hxi.1,
          (inv_mul_le_iff₀ hpos).mpr hxi.2⟩

private lemma add_box {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    box u₁ v₁ + box u₂ v₂ = box (u₁ + u₂) (v₁ + v₂) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ i _
    have hyi := hy i (Set.mem_univ i)
    have hzi := hz i (Set.mem_univ i)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Set.mem_Icc] at hyi hzi ⊢
      exact ⟨add_nonneg hyi.1 hzi.1, add_le_add hyi.2 hzi.2⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc] at hyi hzi ⊢
      exact ⟨add_nonneg hyi.1 hzi.1, add_le_add hyi.2 hzi.2⟩
  · intro hx
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ u₁ + u₂ := by simpa [box] using hx 0 (Set.mem_univ 0)
    have hx1 : 0 ≤ x 1 ∧ x 1 ≤ v₁ + v₂ := by simpa [box] using hx 1 (Set.mem_univ 1)
    let y : Fin 2 → ℝ := fun i => if i = 0 then min (x 0) u₁ else min (x 1) v₁
    let z : Fin 2 → ℝ := fun i => if i = 0 then x 0 - min (x 0) u₁ else x 1 - min (x 1) v₁
    refine ⟨y, ?_, z, ?_, ?_⟩
    · intro i _
      fin_cases i
      · simp [y, le_min hx0.1 hu₁]
      · simp [y, le_min hx1.1 hv₁]
    · intro i _
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Set.mem_Icc, z, ↓reduceIte]
        exact ⟨sub_nonneg.mpr (min_le_left _ _), by
          rcases le_total (x 0) u₁ with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith⟩
      · simp only [z]
        have h1 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc, h1, ↓reduceIte]
        exact ⟨sub_nonneg.mpr (min_le_left _ _), by
          rcases le_total (x 1) v₁ with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith⟩
    · ext i
      fin_cases i <;> simp [y, z]

private lemma volume_box_toReal {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (MeasureTheory.volume (box u v)).toReal = u * v := by
  unfold box
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul hu, ENNReal.toReal_ofReal (mul_nonneg hu hv)]

private lemma mixedVol_boxes {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    mixedVol 2 (fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0)) =
      ((u₁ + u₂) * (v₁ + v₂) - u₁ * v₁ - u₂ * v₂) / 2 := by
  unfold mixedVol
  have hpow : ((Finset.univ : Finset (Fin 2)).powerset) =
      {∅, {0}, {1}, {0, 1}} := by decide
  rw [hpow]
  have hF0 : fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) 0 = box u₁ v₁ := by
    simp [fill]
  have hF1 : fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) 1 = box u₂ v₂ := by
    simp [fill]
  have hsum4 : ∀ (g : Finset (Fin 2) → ℝ),
      ∑ S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))), g S =
      g ∅ + g {0} + g {1} + g {0, 1} := by
    intro g
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum4]
  have h00 : (MeasureTheory.volume (∑ k ∈ (∅ : Finset (Fin 2)),
      fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) k)).toReal = 0 := by
    have hzero : (0 : Set (Fin 2 → ℝ)) = {(0 : Fin 2 → ℝ)} := rfl
    simp [hzero]
  have h10 : (MeasureTheory.volume (∑ k ∈ ({0} : Finset (Fin 2)),
      fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) k)).toReal = u₁ * v₁ := by
    rw [Finset.sum_singleton, hF0, volume_box_toReal hu₁ hv₁]
  have h01 : (MeasureTheory.volume (∑ k ∈ ({1} : Finset (Fin 2)),
      fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) k)).toReal = u₂ * v₂ := by
    rw [Finset.sum_singleton, hF1, volume_box_toReal hu₂ hv₂]
  have h11 : (MeasureTheory.volume (∑ k ∈ ({0, 1} : Finset (Fin 2)),
      fill 2 1 1 (box u₁ v₁) (box u₂ v₂) (fun _ => box 1 0) k)).toReal =
      (u₁ + u₂) * (v₁ + v₂) := by
    rw [Finset.sum_pair (by decide), hF0, hF1,
      add_box hu₁ hv₁ hu₂ hv₂, volume_box_toReal (add_nonneg hu₁ hu₂) (add_nonneg hv₁ hv₂)]
  rw [h00, h10, h01, h11]
  have hc0 : (∅ : Finset (Fin 2)).card = 0 := by decide
  have hc1 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc2 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hc3 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hc0, hc1, hc2, hc3]
  norm_num [Nat.factorial]
  ring

private lemma not_volConcave : ¬ VolConcave := by
  intro hvol
  have hc := hvol 2 1 1 le_rfl le_rfl (by norm_num)
    (box 1 0) (box 0 1) (box 0 1) (box 1 0) (fun _ => box 1 0)
    (isBody_box zero_le_one le_rfl) (isBody_box le_rfl zero_le_one)
    (isBody_box le_rfl zero_le_one) (isBody_box zero_le_one le_rfl)
    (fun _ => isBody_box zero_le_one le_rfl)
  have hineq := hc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hineq
  have hmv : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      mixedVol 2 (fill 2 1 1 (a • box 1 0 + (1 - a) • box 0 1)
        (a • box 0 1 + (1 - a) • box 1 0) (fun _ => box 1 0)) =
        (1 - 2 * a * (1 - a)) / 2 := by
    intro a ha0 ha1
    have ha' : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    rw [smul_box ha0 zero_le_one le_rfl, smul_box ha' le_rfl zero_le_one,
      smul_box ha0 le_rfl zero_le_one, smul_box ha' zero_le_one le_rfl]
    simp only [mul_one, mul_zero]
    rw [add_box ha0 le_rfl le_rfl ha', add_box le_rfl ha0 ha' le_rfl]
    simp only [add_zero, zero_add]
    rw [mixedVol_boxes ha0 ha' ha' ha0]
    ring
  rw [hmv 0 le_rfl zero_le_one, hmv 1 zero_le_one le_rfl, hmv (1 / 2) (by norm_num) (by norm_num)]
    at hineq
  have h0v : (1 - 2 * (0 : ℝ) * (1 - 0)) / 2 = 1 / 2 := by norm_num
  have h1v : (1 - 2 * (1 : ℝ) * (1 - 1)) / 2 = 1 / 2 := by norm_num
  have hmv' : (1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2)) / 2 = 1 / 4 := by norm_num
  have hexp : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  rw [h0v, h1v, hmv', hexp] at hineq
  apply not_sqrt_half_le_half
  linarith

end OMA.S_mo_207516

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  rintro (h1 | h2 | h3)
  · exact OMA.S_mo_207516.not_discConcave_of_posSemidef
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) h1
  · exact OMA.S_mo_207516.not_discConcave_of_posSemidef
      OMA.S_mo_207516.E0_posSemidef OMA.S_mo_207516.E1_posSemidef h2
  · exact OMA.S_mo_207516.not_volConcave h3
