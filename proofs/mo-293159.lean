import OMAStatements.S_mo_293159

namespace OMA.X_mo_293159
open Real Matrix

noncomputable def W (n : ℕ) (a : Fin n → ℝ) : ℝ :=
  (∏ i, 1 / sin (2 * a i)) *
    ∏ i, ∏ j, if i < j then (sin (a j - a i) / sin (a i + a j))^2 else 1

theorem trig (x y z : ℝ) :
    sin (x + z) * sin (z + y) - sin (z + z) * sin (x + y) = sin (x - z) * sin (y - z) := by
  simp only [sin_add, sin_sub]; ring

theorem cauchy : ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i j, sin (a i + a j) ≠ 0) →
    (Matrix.of fun i j => 1 / sin (a i + a j)).det = W n a := by
  intro n
  induction n with
  | zero => intro a _; simp [W]
  | succ n ih =>
    intro a ha
    have h00 := ha 0 0
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
      if i = 0 then 1 / sin (a 0 + a j) else
        1 / sin (a i + a j) - (sin (a 0 + a 0) / sin (a i + a 0)) * (1 / sin (a 0 + a j))
    have hA : A.det = (Matrix.of fun i j => 1 / sin (a i + a j)).det := by
      apply det_eq_of_forall_row_eq_smul_add_const
        (fun i => if i = 0 then 0 else -(sin (a 0 + a 0) / sin (a i + a 0))) 0 (by simp)
      intro i j
      by_cases hi : i = 0
      · subst hi; simp [A]
      · simp [A, hi]; ring
    let b : Fin n → ℝ := fun i => a i.succ
    let d : Fin n → ℝ := fun i => sin (b i - a 0) / sin (b i + a 0)
    have hsub : A.submatrix Fin.succ Fin.succ =
        diagonal d * (Matrix.of fun i j => 1 / sin (b i + b j)) * diagonal d := by
      ext i j
      have h1 := ha i.succ 0
      have h2 := ha 0 j.succ
      have h3 := ha i.succ j.succ
      have key := trig (a i.succ) (a j.succ) (a 0)
      simp only [A, b, d, submatrix_apply, of_apply, Fin.succ_ne_zero, if_false,
        diagonal_mul, mul_diagonal]
      rw [show a 0 + a j.succ = a j.succ + a 0 from add_comm _ _] at h2 key ⊢
      generalize sin (a i.succ + a 0) = p at *
      generalize sin (a j.succ + a 0) = q at *
      generalize sin (a i.succ + a j.succ) = r at *
      generalize sin (a 0 + a 0) = s at *
      field_simp
      linear_combination key
    rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin n, A i.succ 0 = 0 := by
      intro i
      have h1 := ha i.succ 0
      simp only [A, of_apply, Fin.succ_ne_zero, if_false]
      generalize sin (a i.succ + a 0) = p at *
      generalize sin (a 0 + a 0) = s at *
      field_simp
      ring
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
      Fin.val_zero, pow_zero, one_mul, hsub, det_mul, det_diagonal]
    rw [ih b (fun i j => ha _ _)]
    simp only [W, Fin.prod_univ_succ, Fin.succ_pos, if_true, lt_irrefl, if_false,
      Fin.succ_lt_succ_iff, not_lt_zero, Finset.prod_const_one, one_mul, mul_one]
    simp only [A, of_apply, if_true, d, b, two_mul]
    simp only [add_comm (a 0)]
    rw [Finset.prod_pow]
    ring

open OMA.S_mo_293159

theorem angle_pos (m : ℕ) (i : Fin m) : 0 < angle m i := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold angle; positivity

theorem angle_lt (m : ℕ) (i : Fin m) : angle m i < π / 2 := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  unfold angle
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

theorem angle_mono (m : ℕ) (i j : Fin m) (h : i < j) : angle m i < angle m j := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  unfold angle
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith [pi_pos]

theorem sin_sum_pos (m : ℕ) (i j : Fin m) : 0 < sin (angle m i + angle m j) :=
  sin_pos_of_pos_of_lt_pi (by linarith [angle_pos m i, angle_pos m j])
    (by linarith [angle_lt m i, angle_lt m j])

theorem weight_pos (m : ℕ) (s : Finset (Fin m)) : 0 < weight s := by
  unfold weight
  apply mul_pos
  · apply Finset.prod_pos; intro i _
    have := sin_sum_pos m i.val i.val
    rw [← two_mul] at this; positivity
  · apply Finset.prod_pos; intro i _
    apply Finset.prod_pos; intro j _
    split_ifs with h
    · have h1 : 0 < sin (angle m j.val - angle m i.val) :=
        sin_pos_of_pos_of_lt_pi (by linarith [angle_mono m _ _ h])
          (by linarith [angle_lt m j.val, angle_pos m i.val, pi_pos])
      have := sin_sum_pos m i.val j.val
      positivity
    · exact one_pos

theorem minor (m : ℕ) (s : Finset (Fin m)) :
    ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det = weight s := by
  let e := s.orderIsoOfFin rfl
  rw [← det_submatrix_equiv_self e.toEquiv]
  let b : Fin s.card → ℝ := fun i => angle m (e i).val
  have hb : ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).submatrix e.toEquiv e.toEquiv
      = Matrix.of fun i j => 1 / sin (b i + b j) := by
    ext i j; simp [G, b]
  rw [hb, cauchy _ b (fun i j => (sin_sum_pos m _ _).ne')]
  unfold W weight
  congr 1
  · exact Fintype.prod_equiv e.toEquiv _ _ (fun i => by simp [b, two_mul])
  · refine Fintype.prod_equiv e.toEquiv _ _ (fun i => ?_)
    refine Fintype.prod_equiv e.toEquiv _ _ (fun j => ?_)
    simp [b, e.lt_iff_lt]

theorem minor_univ (m : ℕ) : (G m).det = weight (Finset.univ : Finset (Fin m)) := by
  rw [← minor m Finset.univ]
  exact (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) (G m)).symm


open Polynomial in
theorem rev_one : (1 : ℝ[X]).reverse = 1 := by simpa using reverse_C (1:ℝ)

open Polynomial in
theorem rev_lin (a : ℝ) : (X - C a).reverse = 1 - C a * X := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, natDegree_X]
  have : (X : ℝ[X]).reverse = 1 := by simpa [rev_one] using reverse_X_mul (1 : ℝ[X])
  rw [this, C_neg]; ring

open Polynomial in
theorem rev_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (X - C (f i))).reverse = ∏ i ∈ s, (1 - C (f i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rev_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih, rev_lin]

theorem herm (m : ℕ) : (G m).IsHermitian := by
  ext i j; simp [G, add_comm]

open Polynomial in
theorem P1 (m : ℕ) (j : ℕ) : (G m).charpolyRev.coeff j =
    (-1 : ℝ)^j * ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j, weight s := by
  have : (G m).charpolyRev = det (1 + (X : ℝ[X]) • (-(G m)).map C) := by
    simp only [charpolyRev, sub_eq_add_neg]
    congr 2
    rw [Matrix.map_neg C (map_neg C) (G m), smul_neg]
  rw [this, coeff_det_one_add_X_smul_eq_sum_minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show (-(G m)).submatrix (Subtype.val : s → Fin m) Subtype.val =
    -((G m).submatrix Subtype.val Subtype.val) from rfl, det_neg, Fintype.card_coe, (Finset.mem_powersetCard.1 hs).2, minor]

open Polynomial in
theorem P2 (m : ℕ) : (G m).charpolyRev = ∏ i, (1 - C ((herm m).eigenvalues i) * X) := by
  rw [← reverse_charpoly, (herm m).charpoly_eq]
  simpa using rev_prod Finset.univ (herm m).eigenvalues

theorem eig_pos (m : ℕ) (i : Fin m) : 0 < (herm m).eigenvalues i := by
  set ev := (herm m).eigenvalues
  have hev : ∀ y : ℝ, 0 ≤ y → 0 < ((G m).charpolyRev).eval (-y) := by
    intro y hy
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have h0 : ((G m).charpolyRev).coeff 0 = 1 := by
      rw [P1]; simp [weight]
    have hmem : 0 ∈ ((G m).charpolyRev).support := by
      rw [Polynomial.mem_support_iff, h0]; norm_num
    have hnn : ∀ e ∈ ((G m).charpolyRev).support,
        0 ≤ ((G m).charpolyRev).coeff e * (-y)^e := by
      intro e _
      rw [P1, neg_pow y, show ∀ (u v w : ℝ), (u * v) * (u * w) = (u*u) * (v * w) from
        fun u v w => by ring, ← mul_pow]
      norm_num
      exact mul_nonneg (Finset.sum_nonneg fun s _ => (weight_pos m s).le) (pow_nonneg hy _)
    calc (0:ℝ) < 1 := one_pos
      _ = ((G m).charpolyRev).coeff 0 * (-y)^0 := by rw [h0]; simp
      _ ≤ _ := Finset.single_le_sum hnn hmem
  have hne : ev i ≠ 0 := by
    intro h
    have hd := (herm m).det_eq_prod_eigenvalues
    rw [minor_univ] at hd
    have : (∏ j, ((herm m).eigenvalues j : ℝ)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
    simp only [RCLike.ofReal_real_eq_id, id] at hd
    linarith [weight_pos m Finset.univ]
  rcases lt_or_gt_of_ne hne with h | h
  · exfalso
    have hy0 : 0 ≤ -1 / ev i := div_nonneg_of_nonpos (by norm_num) h.le
    have := hev _ hy0
    rw [P2, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)] at this
    · exact lt_irrefl _ this
    · simp; field_simp; ring
  · exact h


theorem geo (a : ℝ) : (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ k) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [pow_succ']

theorem ld {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    PowerSeries.derivative ℝ (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) =
      -(∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) *
        ∑ i ∈ s, PowerSeries.C (f i) * PowerSeries.mk (fun k => f i ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih]
    have hg := geo (f a)
    simp only [smul_eq_mul, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_C]
    rw [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_sub]
    linear_combination (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) * PowerSeries.C (f a) * hg

theorem trace_cfc (m : ℕ) (f : ℝ → ℝ) :
    (cfc f (G m)).trace = ∑ i, f ((herm m).eigenvalues i) := by
  rw [(herm m).cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
  simp [trace_diagonal]

open scoped Matrix.Norms.L2Operator in
theorem log_part (m : ℕ) :
    (CFC.log (G m)).trace = Real.log (weight (Finset.univ : Finset (Fin m))) := by
  rw [CFC.log, trace_cfc, ← Real.log_prod (fun i _ => (eig_pos m i).ne'), ← minor_univ,
    (herm m).det_eq_prod_eigenvalues]
  simp

end OMA.X_mo_293159

theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m hm
  have hH := OMA.X_mo_293159.herm m
  refine ⟨hH.posDef_iff_eigenvalues_pos.mpr (OMA.X_mo_293159.eig_pos m), by simp, ?_, ?_⟩
  · intro k
    have hQ : OMA.S_mo_293159.Q m =
        ∏ i, (1 - PowerSeries.C (hH.eigenvalues i) * PowerSeries.X) := by
      have : OMA.S_mo_293159.Q m = ((OMA.S_mo_293159.G m).charpolyRev : PowerSeries ℝ) := by
        ext j; rw [Polynomial.coeff_coe, OMA.X_mo_293159.P1]; simp [OMA.S_mo_293159.Q]
      rw [this, OMA.X_mo_293159.P2, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    have hc : PowerSeries.constantCoeff (OMA.S_mo_293159.Q m) ≠ 0 := by
      rw [hQ, map_prod]; simp
    have hinv := PowerSeries.mul_inv_cancel _ hc
    rw [hQ] at hinv ⊢
    rw [OMA.X_mo_293159.ld]
    generalize (∏ i, (1 - PowerSeries.C (hH.eigenvalues i) * PowerSeries.X)) = P at hinv ⊢
    rw [show ∀ S : PowerSeries ℝ, -P * S * P⁻¹ = -(S * (P * P⁻¹)) from fun S => by ring,
      hinv, mul_one, map_neg, neg_neg, map_sum]
    rw [← cfc_pow_id (R := ℝ) (OMA.S_mo_293159.G m) (k+1) hH.isSelfAdjoint, OMA.X_mo_293159.trace_cfc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']
  · exact OMA.X_mo_293159.log_part m
