import OMAStatements.S_mo_207516
import Mathlib

-- Credit: @Oceanswave
/-! We refute all three concavity claims in MathOverflow 207516 at `n = 2, i = 1, j = 1`.
For mixed discriminants (both symmetric and positive semidefinite), take the diagonal PSD matrices
`A = B' = diag(1, 0)` and `A' = B = diag(0, 1)`; then
`D(a A + (1 - a) A', a B + (1 - a) B') = (a² + (1 - a)²) / 2`, so `h(a) = √((a² + (1 - a)²) / 2)`
has `h(0) = h(1) = 1 / √2 > 1 / 2 = h(1 / 2)`, violating concavity on `[0, 1]`.
For mixed volumes, take the segments `K = L' = [0, 1] × {0}` and `K' = L = {0} × [0, 1]` in `ℝ²`;
then `a K + (1 - a) K' = [0, a] × [0, 1 - a]` and `a L + (1 - a) L' = [0, 1 - a] × [0, a]`,
yielding the exact same formula `V = (a² + (1 - a)²) / 2` and the same concavity violation. -/

namespace OMA.RefutB44_mo_207516

open scoped Pointwise

private lemma not_concave_of_vals {g : ℝ → ℝ}
    (h0 : g 0 = (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)))
    (h1 : g 1 = (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)))
    (hmid : g (1 / 2) = (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g) : False := by
  have hle := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by
    simp only [smul_eq_mul]
    norm_num
  have hexp : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [harg, h0, h1, hmid, hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hle
  simp only [smul_eq_mul] at hle
  have hsqrt_le : Real.sqrt (1 / 2) ≤ Real.sqrt (1 / 4) := by linarith
  have hsq : Real.sqrt (1 / 2) ^ 2 ≤ Real.sqrt (1 / 4) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  linarith

private noncomputable def e11 : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1)

private lemma e11_eq_sum :
    Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ) = e11 := by
  ext k
  fin_cases k
  · change (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) (0 : Fin 2) =
      e11 (0 : Fin 2)
    simp [e11]
  · change (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) (1 : Fin 2) =
      e11 (1 : Fin 2)
    simp [e11]

private lemma single0_add_ne_e11 :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 ≠ e11 := by
  intro h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    add_zero, e11, Finsupp.coe_equivFunOnFinite_symm] at h1
  exact Nat.zero_ne_one h1

private lemma single1_add_ne_e11 :
    Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ e11 := by
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    add_zero, e11, Finsupp.coe_equivFunOnFinite_symm] at h0
  exact Nat.zero_ne_one h0

private lemma coeff_e11_X00 :
    MvPolynomial.coeff e11 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0) = 0 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
    if_neg single0_add_ne_e11]

private lemma coeff_e11_X01 :
    MvPolynomial.coeff e11 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1) = 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
    if_pos e11_eq_sum, mul_one]

private lemma coeff_e11_X11 :
    MvPolynomial.coeff e11 ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1) = 0 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
    if_neg single1_add_ne_e11]

private lemma mixedDisc_diag (m0 m1 n0 n1 : ℝ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    OMA.S_mo_207516.mixedDisc 2
      (OMA.S_mo_207516.fill 2 1 1 (Matrix.diagonal ![m0, m1]) (Matrix.diagonal ![n0, n1]) C) =
      (m0 * n1 + n0 * m1) / 2 := by
  unfold OMA.S_mo_207516.mixedDisc
  rw [Fin.sum_univ_two]
  have hf0 : OMA.S_mo_207516.fill 2 1 1 (Matrix.diagonal ![m0, m1]) (Matrix.diagonal ![n0, n1]) C 0 =
      Matrix.diagonal ![m0, m1] := by
    simp only [OMA.S_mo_207516.fill]
    rfl
  have hf1 : OMA.S_mo_207516.fill 2 1 1 (Matrix.diagonal ![m0, m1]) (Matrix.diagonal ![n0, n1]) C 1 =
      Matrix.diagonal ![n0, n1] := by
    simp only [OMA.S_mo_207516.fill]
    rfl
  rw [hf0, hf1]
  let P : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) •
        (Matrix.diagonal (![m0, m1] : Fin 2 → ℝ)).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) +
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) •
        (Matrix.diagonal (![n0, n1] : Fin 2 → ℝ)).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  have hP00 :
      P 0 0 = MvPolynomial.X 0 * MvPolynomial.C m0 + MvPolynomial.X 1 * MvPolynomial.C n0 := by
    simp [P]
  have hP11 :
      P 1 1 = MvPolynomial.X 0 * MvPolynomial.C m1 + MvPolynomial.X 1 * MvPolynomial.C n1 := by
    simp [P]
  have hP01 : P 0 1 = 0 := by simp [P]
  have hP10 : P 1 0 = 0 := by simp [P]
  change MvPolynomial.coeff e11 P.det / ((Nat.factorial 2 : ℕ) : ℝ) = (m0 * n1 + n0 * m1) / 2
  rw [Matrix.det_fin_two, hP00, hP11, hP01, hP10, zero_mul, sub_zero]
  have hpoly :
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C m0 +
          MvPolynomial.X (1 : Fin 2) * MvPolynomial.C n0) *
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C m1 +
          MvPolynomial.X (1 : Fin 2) * MvPolynomial.C n1) =
        MvPolynomial.C (m0 * m1) * (MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (m0 * n1 + n0 * m1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (n0 * n1) * (MvPolynomial.X 1 * MvPolynomial.X 1) := by
    simp only [map_mul, map_add]
    ring
  rw [hpoly]
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    coeff_e11_X00, coeff_e11_X01, coeff_e11_X11]
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac]
  ring

private def E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
private def E1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

private lemma comb_E0_E1 (a : ℝ) :
    a • E0 + (1 - a) • E1 = Matrix.diagonal ![a, 1 - a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E0, E1]

private lemma comb_E1_E0 (a : ℝ) :
    a • E1 + (1 - a) • E0 = Matrix.diagonal ![1 - a, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E0, E1]

private lemma not_discConcave_of_E0_E1 {P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop}
    (h0 : P 2 E0) (h1 : P 2 E1) : ¬ OMA.S_mo_207516.DiscConcave P := by
  intro H
  have hconc := H 2 1 1 (le_refl 1) (le_refl 1) (by decide) E0 E1 E1 E0 (fun _ => E0)
    h0 h1 h1 h0 (fun _ => h0)
  refine not_concave_of_vals ?_ ?_ ?_ hconc
  · rw [comb_E0_E1, comb_E1_E0, mixedDisc_diag]
    congr 1
    norm_num
  · rw [comb_E0_E1, comb_E1_E0, mixedDisc_diag]
    congr 1
    norm_num
  · rw [comb_E0_E1, comb_E1_E0, mixedDisc_diag]
    congr 1
    norm_num

private lemma E0_posSemidef : E0.PosSemidef := by
  rw [E0, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp

private lemma E1_posSemidef : E1.PosSemidef := by
  rw [E1, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp

private def box (u v : ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Icc 0 u else Set.Icc 0 v)

private lemma mem_box_iff {u v : ℝ} {x : Fin 2 → ℝ} :
    x ∈ box u v ↔ (0 ≤ x 0 ∧ x 0 ≤ u) ∧ (0 ≤ x 1 ∧ x 1 ≤ v) := by
  constructor
  · intro hx
    have h0 := hx 0 (Set.mem_univ 0)
    have h1 := hx 1 (Set.mem_univ 1)
    dsimp only at h0 h1
    rw [if_pos rfl] at h0
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i _
    fin_cases i
    · change x 0 ∈ if (0 : Fin 2) = 0 then Set.Icc 0 u else Set.Icc 0 v
      rw [if_pos rfl]
      exact h0
    · change x 1 ∈ if (1 : Fin 2) = 0 then Set.Icc 0 u else Set.Icc 0 v
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      exact h1

private lemma isBody_box {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    OMA.S_mo_207516.IsBody 2 (box u v) := by
  refine ⟨⟨0, mem_box_iff.mpr ⟨⟨le_refl 0, hu⟩, ⟨le_refl 0, hv⟩⟩⟩, ?_, ?_⟩
  · exact isCompact_univ_pi fun i => by
      fin_cases i <;> simp [isCompact_Icc]
  · exact convex_pi fun i _ => by
      fin_cases i <;> simp [convex_Icc]

private lemma box_zero_zero : box 0 0 = (0 : Set (Fin 2 → ℝ)) := by
  ext x
  rw [mem_box_iff, ← Set.singleton_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    ext i
    fin_cases i
    · exact le_antisymm h0b h0a
    · exact le_antisymm h1b h1a
  · rintro rfl
    exact ⟨⟨le_refl 0, le_refl 0⟩, ⟨le_refl 0, le_refl 0⟩⟩

private lemma smul_box {a u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a • box u v = box (a * u) (a * v) := by
  ext z
  rw [Set.mem_smul_set, mem_box_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_box_iff] at hy
    exact ⟨⟨mul_nonneg ha hy.1.1, mul_le_mul_of_nonneg_left hy.1.2 ha⟩,
      ⟨mul_nonneg ha hy.2.1, mul_le_mul_of_nonneg_left hy.2.2 ha⟩⟩
  · rintro ⟨⟨hz0a, hz0b⟩, ⟨hz1a, hz1b⟩⟩
    rcases eq_or_lt_of_le ha with rfl | hpos
    · refine ⟨0, mem_box_iff.mpr ⟨⟨le_refl 0, hu⟩, ⟨le_refl 0, hv⟩⟩, ?_⟩
      ext i
      fin_cases i
      · change 0 * (0 : ℝ) = z 0
        linarith
      · change 0 * (0 : ℝ) = z 1
        linarith
    · refine ⟨a⁻¹ • z, mem_box_iff.mpr ?_, ?_⟩
      · have hinv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha
        refine ⟨⟨mul_nonneg hinv hz0a, ?_⟩, ⟨mul_nonneg hinv hz1a, ?_⟩⟩
        · calc
            a⁻¹ * z 0 ≤ a⁻¹ * (a * u) := mul_le_mul_of_nonneg_left hz0b hinv
            _ = u := inv_mul_cancel_left₀ (ne_of_gt hpos) u
        · calc
            a⁻¹ * z 1 ≤ a⁻¹ * (a * v) := mul_le_mul_of_nonneg_left hz1b hinv
            _ = v := inv_mul_cancel_left₀ (ne_of_gt hpos) v
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]

private lemma add_box {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    box u₁ v₁ + box u₂ v₂ = box (u₁ + u₂) (v₁ + v₂) := by
  ext z
  rw [Set.mem_add, mem_box_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_box_iff] at hx hy
    simp only [Pi.add_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hz0a, hz0b⟩, ⟨hz1a, hz1b⟩⟩
    let x : Fin 2 → ℝ := fun i => if i = 0 then min (z 0) u₁ else min (z 1) v₁
    let y : Fin 2 → ℝ := fun i => z i - x i
    refine ⟨x, mem_box_iff.mpr ?_, y, mem_box_iff.mpr ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [x, if_pos rfl]
        exact ⟨le_min hz0a hu₁, min_le_right _ _⟩
      · simp only [x, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        exact ⟨le_min hz1a hv₁, min_le_right _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [y, x, ↓reduceIte]
        refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
        rcases le_total (z 0) u₁ with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · simp only [y, x, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
        rcases le_total (z 1) v₁ with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
    · ext i
      exact add_sub_cancel (x i) (z i)

private lemma volume_box {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (MeasureTheory.volume (box u v)).toReal = u * v := by
  rw [box, MeasureTheory.volume_pi_pi, Fin.prod_univ_two, if_pos rfl,
    if_neg (by decide : (1 : Fin 2) ≠ 0), Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul hu, ENNReal.toReal_ofReal (mul_nonneg hu hv)]

private lemma powerset_fin2 :
    (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by
  decide

private lemma mixedVol_box {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    OMA.S_mo_207516.mixedVol 2
      (OMA.S_mo_207516.fill 2 1 1 (box u₁ v₁) (box u₂ v₂) C) =
      (u₁ * v₂ + u₂ * v₁) / 2 := by
  unfold OMA.S_mo_207516.mixedVol
  rw [powerset_fin2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hf0 : OMA.S_mo_207516.fill 2 1 1 (box u₁ v₁) (box u₂ v₂) C 0 = box u₁ v₁ := by
    simp only [OMA.S_mo_207516.fill]
    rfl
  have hf1 : OMA.S_mo_207516.fill 2 1 1 (box u₁ v₁) (box u₂ v₂) C 1 = box u₂ v₂ := by
    simp only [OMA.S_mo_207516.fill]
    rfl
  rw [Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hf0, hf1, ← box_zero_zero,
    add_box hu₁ hv₁ hu₂ hv₂, volume_box (le_refl 0) (le_refl 0), volume_box hu₁ hv₁,
    volume_box hu₂ hv₂, volume_box (add_nonneg hu₁ hu₂) (add_nonneg hv₁ hv₂)]
  have hc0 : (∅ : Finset (Fin 2)).card = 0 := rfl
  have hc1 : ({0} : Finset (Fin 2)).card = 1 := rfl
  have hc2 : ({1} : Finset (Fin 2)).card = 1 := rfl
  have hc3 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hc0, hc1, hc2, hc3, hfac]
  norm_num
  ring

private lemma not_volConcave : ¬ OMA.S_mo_207516.VolConcave := by
  intro H
  have hK : OMA.S_mo_207516.IsBody 2 (box 1 0) := isBody_box zero_le_one (le_refl 0)
  have hK' : OMA.S_mo_207516.IsBody 2 (box 0 1) := isBody_box (le_refl 0) zero_le_one
  have hconc := H 2 1 1 (le_refl 1) (le_refl 1) (by decide)
    (box 1 0) (box 0 1) (box 0 1) (box 1 0) (fun _ => box 1 0) hK hK' hK' hK (fun _ => hK)
  have hcomb1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a • box 1 0 + (1 - a) • box 0 1 = box a (1 - a) := by
    intro a ha ha1
    rw [smul_box ha zero_le_one (le_refl 0), smul_box (by linarith) (le_refl 0) zero_le_one,
      mul_one, mul_zero, mul_zero, mul_one,
      add_box ha (le_refl 0) (le_refl 0) (by linarith), add_zero, zero_add]
  have hcomb2 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a • box 0 1 + (1 - a) • box 1 0 = box (1 - a) a := by
    intro a ha ha1
    rw [smul_box ha (le_refl 0) zero_le_one, smul_box (by linarith) zero_le_one (le_refl 0),
      mul_zero, mul_one, mul_one, mul_zero,
      add_box (le_refl 0) ha (by linarith) (le_refl 0), zero_add, add_zero]
  refine not_concave_of_vals ?_ ?_ ?_ hconc
  · rw [hcomb1 0 (le_refl 0) zero_le_one, hcomb2 0 (le_refl 0) zero_le_one,
      mixedVol_box (le_refl 0) (by norm_num) (by norm_num) (le_refl 0)]
    congr 1
    norm_num
  · rw [hcomb1 1 zero_le_one (le_refl 1), hcomb2 1 zero_le_one (le_refl 1),
      mixedVol_box zero_le_one (by norm_num) (by norm_num) zero_le_one]
    congr 1
    norm_num
  · rw [hcomb1 (1 / 2) (by norm_num) (by norm_num), hcomb2 (1 / 2) (by norm_num) (by norm_num),
      mixedVol_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 1
    norm_num

private lemma refutation :
    ¬ (OMA.S_mo_207516.DiscConcave (fun _ M => M.IsSymm) ∨
        OMA.S_mo_207516.DiscConcave (fun _ M => M.PosSemidef) ∨
        OMA.S_mo_207516.VolConcave) := by
  rintro (h1 | h2 | h3)
  · exact not_discConcave_of_E0_E1 (Matrix.isSymm_diagonal ![1, 0])
      (Matrix.isSymm_diagonal ![0, 1]) h1
  · exact not_discConcave_of_E0_E1 E0_posSemidef E1_posSemidef h2
  · exact not_volConcave h3

end OMA.RefutB44_mo_207516

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) :=
  OMA.RefutB44_mo_207516.refutation
