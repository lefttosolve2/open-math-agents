import OMAStatements.S_mo_186503

open Matrix Finset Filter
open scoped BigOperators

namespace OMA.S_mo_186503_Proof

private def quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, x i * A i j * y j

private lemma quad_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : Fin d → ℝ) : quad A x y = quad A y x := by
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : A i j = A j i := congrFun (congrFun hA j) i
  rw [hij]
  ring

private lemma quad_sub {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : Fin d → ℝ) :
    quad A (x - y) (x - y) = quad A x x + quad A y y - 2 * quad A x y := by
  have h1 : quad A (x - y) (x - y) =
      quad A x x - quad A x y - quad A y x + quad A y y := by
    unfold quad
    have hexp : ∀ i j : Fin d,
        (x i - y i) * A i j * (x j - y j) =
          x i * A i j * x j - x i * A i j * y j - y i * A i j * x j + y i * A i j * y j := by
      intro i j; ring
    simp only [Pi.sub_apply, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, quad_symm hA y x]
  ring

private lemma tensor_prod_quad {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (f g : Fin n → Fin d → ℝ) :
    (∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      (∏ k : Fin n, f k (u k)) * (∏ k : Fin n, A (u k) (v k)) * (∏ k : Fin n, g k (v k))) =
      ∏ k : Fin n, quad A (f k) (g k) := by
  unfold quad
  have h1 : ∀ k : Fin n,
      (∑ i : Fin d, ∑ j : Fin d, f k i * A i j * g k j) =
        ∑ p : Fin d × Fin d, f k p.1 * A p.1 p.2 * g k p.2 := fun k =>
    (Fintype.sum_prod_type (fun p : Fin d × Fin d => f k p.1 * A p.1 p.2 * g k p.2)).symm
  simp_rw [h1, Fintype.prod_sum]
  let e : (Fin n → Fin d × Fin d) ≃ (Fin n → Fin d) × (Fin n → Fin d) :=
    { toFun := fun h => (fun k => (h k).1, fun k => (h k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e.symm _ _ fun p => ?_
  simp only [e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]

private lemma copos_quad_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hcop : ∀ n : ℕ, 0 < n → ∀ x : (Fin n → Fin d) → ℝ,
      (∀ u, 0 ≤ x u) →
        0 ≤ ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
          x u * (∏ k : Fin n, A (u k) (v k)) * x v)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ quad A x x := by
  have h1 := hcop 1 zero_lt_one (fun u => x (u 0)) (fun u => hx (u 0))
  let e : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
  have heq : (∑ u : Fin 1 → Fin d, ∑ v : Fin 1 → Fin d,
      x (u 0) * (∏ k : Fin 1, A (u k) (v k)) * x (v 0)) = quad A x x := by
    unfold quad
    refine Fintype.sum_equiv e _ _ fun u => ?_
    refine Fintype.sum_equiv e _ _ fun v => ?_
    simp [e]
  rwa [heq] at h1

private lemma quad_basis_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    quad A (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0) = A i j := by
  unfold quad
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ => by simp [hki]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma two_vec_tensor_eval {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (i0 j0 : Fin d) (wp wm : Fin d → ℝ) (c1 c2 : ℝ) :
    let f1 : Fin (m + 1) → Fin d → ℝ :=
      Fin.cons (fun k => if k = i0 then 1 else 0) (fun _ => wp)
    let f2 : Fin (m + 1) → Fin d → ℝ :=
      Fin.cons (fun k => if k = j0 then 1 else 0) (fun _ => wm)
    let x : (Fin (m + 1) → Fin d) → ℝ :=
      fun u => c1 * (∏ k, f1 k (u k)) + c2 * (∏ k, f2 k (u k))
    (∑ u : Fin (m + 1) → Fin d, ∑ v : Fin (m + 1) → Fin d,
      x u * (∏ k, A (u k) (v k)) * x v) =
      c1 ^ 2 * A i0 i0 * (quad A wp wp) ^ m +
      c2 ^ 2 * A j0 j0 * (quad A wm wm) ^ m +
      2 * c1 * c2 * A i0 j0 * (quad A wp wm) ^ m := by
  intro f1 f2 x
  have hexp : ∀ u v : Fin (m + 1) → Fin d,
      x u * (∏ k, A (u k) (v k)) * x v =
        c1 ^ 2 * ((∏ k, f1 k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, f1 k (v k))) +
        c2 ^ 2 * ((∏ k, f2 k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, f2 k (v k))) +
        c1 * c2 * ((∏ k, f1 k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, f2 k (v k))) +
        c1 * c2 * ((∏ k, f2 k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, f1 k (v k))) := by
    intro u v
    simp only [x]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, tensor_prod_quad]
  have hp11 : (∏ k : Fin (m + 1), quad A (f1 k) (f1 k)) = A i0 i0 * (quad A wp wp) ^ m := by
    rw [Fin.prod_univ_succ]
    simp [f1, quad_basis_eq]
  have hp22 : (∏ k : Fin (m + 1), quad A (f2 k) (f2 k)) = A j0 j0 * (quad A wm wm) ^ m := by
    rw [Fin.prod_univ_succ]
    simp [f2, quad_basis_eq]
  have hp12 : (∏ k : Fin (m + 1), quad A (f1 k) (f2 k)) = A i0 j0 * (quad A wp wm) ^ m := by
    rw [Fin.prod_univ_succ]
    simp [f1, f2, quad_basis_eq]
  have hp21 : (∏ k : Fin (m + 1), quad A (f2 k) (f1 k)) = A i0 j0 * (quad A wp wm) ^ m := by
    rw [Fin.prod_univ_succ]
    simp only [f1, f2, Fin.cons_zero, Fin.cons_succ, quad_basis_eq, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hji : A j0 i0 = A i0 j0 := congrFun (congrFun hA i0) j0
    rw [hji, quad_symm hA wm wp]
  rw [hp11, hp22, hp12, hp21]
  ring

private lemma main_proof :
    ¬ (∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      A.IsSymm ∧
      (∀ n : ℕ, 0 < n → ∀ x : (Fin n → Fin d) → ℝ,
        (∀ u, 0 ≤ x u) →
          0 ≤ ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
            x u * (∏ k : Fin n, A (u k) (v k)) * x v) ∧
      (¬ A.PosSemidef) ∧ (¬ ∀ i j, 0 ≤ A i j)) := by
  rintro ⟨d, A, hAsymm, hcop, hnotpsd, hnotnn⟩
  have hneg_entry : ∃ i0 j0 : Fin d, A i0 j0 < 0 := by
    push Not at hnotnn
    exact hnotnn
  obtain ⟨i0, j0, hAij_neg⟩ := hneg_entry
  have hneg_vec : ∃ w : Fin d → ℝ, quad A w w < 0 := by
    by_contra hall
    push Not at hall
    apply hnotpsd
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAsymm, fun w => ?_⟩
    have hq := hall w
    have heq : star w ⬝ᵥ (A *ᵥ w) = quad A w w := by
      unfold quad
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rwa [heq]
  obtain ⟨w, hw_neg⟩ := hneg_vec
  let wp : Fin d → ℝ := fun i => max (w i) 0
  let wm : Fin d → ℝ := fun i => max (-w i) 0
  have hwp_nn : ∀ i, 0 ≤ wp i := fun i => le_max_right _ _
  have hwm_nn : ∀ i, 0 ≤ wm i := fun i => le_max_right _ _
  have hw_eq : w = wp - wm := by
    funext i
    simp only [Pi.sub_apply, wp, wm]
    rcases le_total (w i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  set P : ℝ := quad A wp wp
  set Q : ℝ := quad A wm wm
  set R : ℝ := quad A wp wm
  set a : ℝ := A i0 i0
  set b : ℝ := A j0 j0
  set r : ℝ := A i0 j0
  have hP_nn : 0 ≤ P := copos_quad_nonneg hcop wp hwp_nn
  have hQ_nn : 0 ≤ Q := copos_quad_nonneg hcop wm hwm_nn
  have ha_nn : 0 ≤ a := by
    have h := copos_quad_nonneg hcop (fun k => if k = i0 then 1 else 0)
      (fun k => by split_ifs <;> norm_num)
    rwa [quad_basis_eq] at h
  have hb_nn : 0 ≤ b := by
    have h := copos_quad_nonneg hcop (fun k => if k = j0 then 1 else 0)
      (fun k => by split_ifs <;> norm_num)
    rwa [quad_basis_eq] at h
  have hPQR : P + Q - 2 * R < 0 := by
    rw [hw_eq, quad_sub hAsymm] at hw_neg
    exact hw_neg
  have hR_pos : 0 < R := by linarith
  have hPQ_lt_R2 : P * Q < R ^ 2 := by
    have h1 : 4 * (P * Q) ≤ (P + Q) ^ 2 := by nlinarith [sq_nonneg (P - Q)]
    have h2 : (P + Q) ^ 2 < (2 * R) ^ 2 := by nlinarith
    nlinarith
  have htest : ∀ (m : ℕ) (c1 c2 : ℝ), 0 ≤ c1 → 0 ≤ c2 →
      0 ≤ c1 ^ 2 * a * P ^ m + c2 ^ 2 * b * Q ^ m + 2 * c1 * c2 * r * R ^ m := by
    intro m c1 c2 hc1 hc2
    let f1 : Fin (m + 1) → Fin d → ℝ :=
      Fin.cons (fun k => if k = i0 then 1 else 0) (fun _ => wp)
    let f2 : Fin (m + 1) → Fin d → ℝ :=
      Fin.cons (fun k => if k = j0 then 1 else 0) (fun _ => wm)
    let x : (Fin (m + 1) → Fin d) → ℝ :=
      fun u => c1 * (∏ k, f1 k (u k)) + c2 * (∏ k, f2 k (u k))
    have hx_nn : ∀ u, 0 ≤ x u := by
      intro u
      refine add_nonneg (mul_nonneg hc1 (Finset.prod_nonneg fun k _ => ?_))
        (mul_nonneg hc2 (Finset.prod_nonneg fun k _ => ?_))
      · refine Fin.cases ?_ (fun j => hwp_nn _) k
        simp only [f1, Fin.cons_zero]; split_ifs <;> norm_num
      · refine Fin.cases ?_ (fun j => hwm_nn _) k
        simp only [f2, Fin.cons_zero]; split_ifs <;> norm_num
    have h0 := hcop (m + 1) (Nat.succ_pos m) x hx_nn
    rw [two_vec_tensor_eval hAsymm i0 j0 wp wm c1 c2] at h0
    exact h0
  by_cases haP : a * P = 0
  · have hden_neg : 2 * r * R < 0 := by nlinarith
    let c1 : ℝ := (b * Q + 1) / (-(2 * r * R))
    have hc1_nn : 0 ≤ c1 := div_nonneg (by nlinarith) (by linarith)
    have h0 := htest 1 c1 1 hc1_nn zero_le_one
    have hmul : c1 * (-(2 * r * R)) = b * Q + 1 := div_mul_cancel₀ _ (by linarith)
    have hzero : c1 ^ 2 * a * P ^ 1 = 0 := by
      rw [pow_one, mul_assoc, haP, mul_zero]
    rw [hzero, zero_add, pow_one, pow_one, one_pow, one_mul, mul_one] at h0
    linarith
  · by_cases hbQ : b * Q = 0
    · have hden_neg : 2 * r * R < 0 := by nlinarith
      let c2 : ℝ := (a * P + 1) / (-(2 * r * R))
      have hc2_nn : 0 ≤ c2 := div_nonneg (by nlinarith) (by linarith)
      have h0 := htest 1 1 c2 zero_le_one hc2_nn
      have hmul : c2 * (-(2 * r * R)) = a * P + 1 := div_mul_cancel₀ _ (by linarith)
      have hzero : c2 ^ 2 * b * Q ^ 1 = 0 := by
        rw [pow_one, mul_assoc, hbQ, mul_zero]
      rw [hzero, add_zero, pow_one, pow_one, one_pow, one_mul, mul_one] at h0
      linarith
    · have haP_pos : 0 < a * P := lt_of_le_of_ne (mul_nonneg ha_nn hP_nn) (Ne.symm haP)
      have hbQ_pos : 0 < b * Q := lt_of_le_of_ne (mul_nonneg hb_nn hQ_nn) (Ne.symm hbQ)
      set ρ : ℝ := Real.sqrt (P * Q) / R
      have hρ_nn : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hR_pos)
      have hρ_lt1 : ρ < 1 := by
        rw [div_lt_one hR_pos]
        have hsq : Real.sqrt (P * Q) < Real.sqrt (R ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg hP_nn hQ_nn) hPQ_lt_R2
        rwa [Real.sqrt_sq (le_of_lt hR_pos)] at hsq
      have htend : Tendsto (fun m : ℕ => Real.sqrt (a * b) * ρ ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul (Real.sqrt (a * b))
      have hev := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < -r by linarith))).exists
      obtain ⟨m, hm⟩ := hev
      let c1 : ℝ := Real.sqrt (b * Q ^ m)
      let c2 : ℝ := Real.sqrt (a * P ^ m)
      have hc1_nn : 0 ≤ c1 := Real.sqrt_nonneg _
      have hc2_nn : 0 ≤ c2 := Real.sqrt_nonneg _
      have h0 := htest m c1 c2 hc1_nn hc2_nn
      have hc1_sq : c1 ^ 2 = b * Q ^ m := Real.sq_sqrt (mul_nonneg hb_nn (pow_nonneg hQ_nn m))
      have hc2_sq : c2 ^ 2 = a * P ^ m := Real.sq_sqrt (mul_nonneg ha_nn (pow_nonneg hP_nn m))
      have hsqrt_pow : ∀ (u : ℝ) (k : ℕ), 0 ≤ u → Real.sqrt (u ^ k) = Real.sqrt u ^ k := by
        intro u k hu
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hu k), ih, pow_succ]
      have hc1c2 : c1 * c2 = Real.sqrt (a * b) * (Real.sqrt (P * Q)) ^ m := by
        unfold c1 c2
        rw [← Real.sqrt_mul (mul_nonneg hb_nn (pow_nonneg hQ_nn m)),
            show b * Q ^ m * (a * P ^ m) = (a * b) * (P * Q) ^ m by rw [mul_pow]; ring,
            Real.sqrt_mul (mul_nonneg ha_nn hb_nn),
            hsqrt_pow (P * Q) m (mul_nonneg hP_nn hQ_nn)]
      have hPQ_pos : 0 < P * Q := by
        have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (fun h => haP (by rw [← h, mul_zero]))
        have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (fun h => hbQ (by rw [← h, mul_zero]))
        exact mul_pos hP_pos hQ_pos
      have hab_pos : 0 < a * b := by
        have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (fun h => haP (by rw [← h, zero_mul]))
        have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (fun h => hbQ (by rw [← h, zero_mul]))
        exact mul_pos ha_pos hb_pos
      have hfactor :
          c1 ^ 2 * a * P ^ m + c2 ^ 2 * b * Q ^ m + 2 * c1 * c2 * r * R ^ m =
            2 * Real.sqrt (a * b) * (Real.sqrt (P * Q)) ^ m * R ^ m *
              (Real.sqrt (a * b) * ρ ^ m + r) := by
        rw [hc1_sq, hc2_sq, mul_assoc 2 c1 c2, hc1c2]
        have hsq_ab : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
          Real.mul_self_sqrt (le_of_lt hab_pos)
        have hsq_PQ : (Real.sqrt (P * Q)) ^ m * (Real.sqrt (P * Q)) ^ m = P ^ m * Q ^ m := by
          rw [← mul_pow, Real.mul_self_sqrt (le_of_lt hPQ_pos), mul_pow]
        have hρm : ρ ^ m * R ^ m = (Real.sqrt (P * Q)) ^ m := by
          unfold ρ
          rw [div_pow, div_mul_cancel₀ _ (by positivity)]
        calc
          b * Q ^ m * a * P ^ m + a * P ^ m * b * Q ^ m +
              2 * (Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m) * r * R ^ m
              = 2 * (a * b) * (P ^ m * Q ^ m) +
                2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m * r := by ring
          _ = 2 * (Real.sqrt (a * b) * Real.sqrt (a * b)) *
                (Real.sqrt (P * Q) ^ m * Real.sqrt (P * Q) ^ m) +
                2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m * r := by
                rw [hsq_ab, hsq_PQ]
          _ = 2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m *
                (Real.sqrt (a * b) * (ρ ^ m * R ^ m)) +
                2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m * r := by
                rw [hρm]; ring
          _ = 2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m *
                (Real.sqrt (a * b) * ρ ^ m + r) := by ring
      rw [hfactor] at h0
      have hfront_pos : 0 < 2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m := by
        have h1 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
        have h2 : 0 < Real.sqrt (P * Q) ^ m := pow_pos (Real.sqrt_pos.mpr hPQ_pos) m
        have h3 : 0 < R ^ m := pow_pos hR_pos m
        positivity
      have hneg_prod : 2 * Real.sqrt (a * b) * Real.sqrt (P * Q) ^ m * R ^ m *
          (Real.sqrt (a * b) * ρ ^ m + r) < 0 :=
        mul_neg_of_pos_of_neg hfront_pos (by linarith)
      linarith

end OMA.S_mo_186503_Proof

theorem OMA.solution : type_of% @OMA.S_mo_186503.main :=
  OMA.S_mo_186503_Proof.main_proof
