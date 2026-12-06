import OMAStatements.S_mo_207516

/-!
Disproof of all three: for n = 2, i = j = 1, the diagonal matrices diag(a,1-a), diag(1-a,a) (and the
boxes [0,a]x[0,1-a], [0,1-a]x[0,a]) give D = V = (a^2+(1-a)^2)/2, whose square root is not concave.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_207516

open OMA.S_mo_207516 MeasureTheory
open scoped Pointwise

/-- The shared final step: `g 0 = g 1 = 1/2` and `g (1/2) = 1/4` rule out concavity of `√g`. -/
lemma not_concave (g : ℝ → ℝ) (h0 : g 0 = 1 / 2) (h1 : g 1 = 1 / 2) (hh : g (1 / 2) = 1 / 4) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a : ℝ => (g a) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))) := by
  intro hc
  have := hc.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at this
  rw [show (1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2 by norm_num, h0, h1, hh] at this
  have hlt := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < (1 : ℝ) / ((1 + 1 : ℕ) : ℝ))
  linarith

/-! ### Mixed discriminants -/

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
noncomputable def A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

lemma monom_eq : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) =
    Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) := by
  ext i
  fin_cases i <;> simp

lemma coeff_X0X1 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1))
    ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) = 1 := by
  show MvPolynomial.coeff _ (MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℝ) *
    MvPolynomial.monomial (Finsupp.single 1 1) 1) = 1
  rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, if_pos monom_eq]
  norm_num

lemma coeff_X0sq : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1))
    ((MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)) = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
  intro h
  have := DFunLike.congr_fun h 1
  simp at this

lemma coeff_X1sq : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1))
    ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)) = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
  intro h
  have := DFunLike.congr_fun h 0
  simp at this

lemma disc_val (a : ℝ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc 2 (fill 2 1 1 (a • A + (1 - a) • A') (a • A' + (1 - a) • A) C) =
      (a ^ 2 + (1 - a) ^ 2) / 2 := by
  unfold mixedDisc
  have hdet : Matrix.det (∑ k, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (fill 2 1 1 (a • A + (1 - a) • A') (a • A' + (1 - a) • A) C k).map
        (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ)) =
      MvPolynomial.C (a ^ 2 + (1 - a) ^ 2) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (a * (1 - a)) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
    rw [Fin.sum_univ_two, Matrix.det_fin_two]
    simp [fill, A, A', Matrix.diagonal_apply]
    ring
  rw [hdet, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_add, coeff_X0X1, coeff_X0sq, coeff_X1sq]
  norm_num [Nat.factorial]

lemma not_disc (P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop) (hA : P 2 A) (hA' : P 2 A')
    (h0 : P 2 0) : ¬ DiscConcave P := by
  intro h
  have hc := h 2 1 1 (by norm_num) (by norm_num) (by norm_num) A A' A' A (fun _ => 0) hA hA' hA' hA (fun _ => h0)
  refine not_concave (fun a => mixedDisc 2
    (fill 2 1 1 (a • A + (1 - a) • A') (a • A' + (1 - a) • A) (fun _ => 0))) ?_ ?_ ?_ hc
  · simp only [disc_val]; norm_num
  · simp only [disc_val]; norm_num
  · simp only [disc_val]; norm_num

/-! ### Mixed volumes -/

noncomputable def K : Set (Fin 2 → ℝ) := Set.Icc 0 ![1, 0]
noncomputable def K' : Set (Fin 2 → ℝ) := Set.Icc 0 ![0, 1]

lemma K_nonempty : K.Nonempty := ⟨0, le_rfl, by intro i; fin_cases i <;> simp⟩
lemma K'_nonempty : K'.Nonempty := ⟨0, le_rfl, by intro i; fin_cases i <;> simp⟩

lemma K_body : IsBody 2 K := ⟨K_nonempty, isCompact_Icc, convex_Icc _ _⟩
lemma K'_body : IsBody 2 K' := ⟨K'_nonempty, isCompact_Icc, convex_Icc _ _⟩

lemma vol_K : volume K = 0 := by
  simp [K, Real.volume_Icc_pi, Fin.prod_univ_two]

lemma vol_K' : volume K' = 0 := by
  simp [K', Real.volume_Icc_pi, Fin.prod_univ_two]

lemma sum_KK' : K + K' = Set.Icc (0 : Fin 2 → ℝ) ![1, 1] := by
  ext x
  simp only [Set.mem_add, K, K', Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨y, ⟨⟨hy0, hy1⟩, hy2, hy3⟩, z, ⟨⟨hz0, hz1⟩, hz2, hz3⟩, rfl⟩
    simp only [Pi.add_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨hx0, hx1⟩, hx2, hx3⟩
    refine ⟨![x 0, 0], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ![0, x 1], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      simp [hx0, hx1, hx2, hx3]
    ext i
    fin_cases i <;> simp

lemma vol_S : volume (K + K') = 1 := by
  rw [sum_KK']
  simp [Real.volume_Icc_pi, Fin.prod_univ_two]

lemma S_convex : Convex ℝ (K + K') := by
  rw [sum_KK']; exact convex_Icc _ _

lemma vol_half_S : volume ((2 : ℝ)⁻¹ • (K + K')) = ENNReal.ofReal (1 / 4) := by
  rw [Measure.addHaar_smul, vol_S, Module.finrank_fin_fun]
  norm_num

lemma mixedVol_two (X : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 X = ((volume (X 0 + X 1)).toReal - (volume (X 0)).toReal -
      (volume (X 1)).toReal) / 2 := by
  unfold mixedVol
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hp]
  have n1 : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have n2 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have n3 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  have n4 : (0 : Fin 2) ≠ 1 := by decide
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton]
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.card_empty, Finset.card_singleton]
  rw [Finset.sum_pair n4, Finset.card_pair n4]
  rw [← Set.singleton_zero, measure_singleton]
  norm_num [Nat.factorial]
  ring

lemma fill_zero (X Y : Set (Fin 2 → ℝ)) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    fill 2 1 1 X Y C 0 = X := by simp [fill]

lemma fill_one (X Y : Set (Fin 2 → ℝ)) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    fill 2 1 1 X Y C 1 = Y := by simp [fill]

lemma vol_at_one (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 ((1 : ℝ) • K + (1 - 1 : ℝ) • K') ((1 : ℝ) • K' + (1 - 1 : ℝ) • K) C) =
      1 / 2 := by
  rw [mixedVol_two, fill_zero, fill_one]
  simp only [one_smul, sub_self, Set.zero_smul_set K_nonempty, Set.zero_smul_set K'_nonempty, add_zero]
  rw [vol_S, vol_K, vol_K']
  norm_num

lemma vol_at_zero (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 ((0 : ℝ) • K + (1 - 0 : ℝ) • K') ((0 : ℝ) • K' + (1 - 0 : ℝ) • K) C) =
      1 / 2 := by
  rw [mixedVol_two, fill_zero, fill_one]
  simp only [one_smul, sub_zero, Set.zero_smul_set K_nonempty, Set.zero_smul_set K'_nonempty, zero_add]
  rw [add_comm K' K, vol_S, vol_K, vol_K']
  norm_num

lemma vol_at_half (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 ((1 / 2 : ℝ) • K + (1 - 1 / 2 : ℝ) • K')
      ((1 / 2 : ℝ) • K' + (1 - 1 / 2 : ℝ) • K) C) = 1 / 4 := by
  rw [mixedVol_two, fill_zero, fill_one]
  have e1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have e2 : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [e2, e1, ← smul_add, ← smul_add, add_comm K' K, S_convex.add_half_self_eq_self, vol_S,
    vol_half_S, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

lemma not_vol : ¬ VolConcave := by
  intro h
  have hc := h 2 1 1 (by norm_num) (by norm_num) (by norm_num) K K' K' K (fun _ => K) K_body K'_body K'_body K_body
    (fun _ => K_body)
  refine not_concave (fun a => mixedVol 2
    (fill 2 1 1 (a • K + (1 - a) • K') (a • K' + (1 - a) • K) (fun _ => K))) ?_ ?_ ?_ hc
  · exact vol_at_zero _
  · exact vol_at_one _
  · exact vol_at_half _

end OMA.P_mo_207516

open OMA.S_mo_207516 OMA.P_mo_207516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  rintro (h | h | h)
  · exact not_disc (fun _ M => M.IsSymm) (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
      Matrix.isSymm_zero h
  · exact not_disc (fun _ M => M.PosSemidef)
      (Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> simp))
      (Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> simp)) Matrix.PosSemidef.zero h
  · exact not_vol h
