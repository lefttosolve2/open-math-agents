import OMAStatements.S_mo_396914

namespace OMA.P_mo_396914

open OMA.S_mo_396914 HankelMinors HankelOneSided HankelPlain

private lemma strictMono_two {α : Type*} [Preorder α] {a b : α} (h : a < b) :
    StrictMono ![a, b] :=
  Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact h

private lemma tn_entry {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) (x : ι) (y : κ) : 0 ≤ M x y := by
  have h := hM 1 (fun _ => x) (fun _ => y) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
  change 0 ≤ Matrix.det (Matrix.of fun (_ _ : Fin 1) => M x y) at h
  rwa [Matrix.det_fin_one] at h

private lemma tn_minor2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) {x₀ x₁ : ι} {y₀ y₁ : κ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    0 ≤ M x₀ y₀ * M x₁ y₁ - M x₀ y₁ * M x₁ y₀ := by
  have h := hM 2 ![x₀, x₁] ![y₀, y₁] (strictMono_two hx) (strictMono_two hy)
  change 0 ≤ Matrix.det (Matrix.of fun i j => M (![x₀, x₁] i) (![y₀, y₁] j)) at h
  rwa [Matrix.det_fin_two] at h

private lemma det_eq_zero_of_col_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (j₀ : Fin k) (hj : ∀ i, A i j₀ = 0) : Matrix.det A = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hprod : ∏ i : Fin k, A (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (hj (σ j₀))
  rw [hprod, smul_zero]

private lemma tn_rank2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {u₀ u₁ : ι → ℝ} {v₀ v₁ : κ → ℝ}
    (h1 : ∀ x y, 0 ≤ u₀ x * v₀ y + u₁ x * v₁ y)
    (h2 : ∀ x₀ x₁ y₀ y₁, x₀ < x₁ → y₀ < y₁ →
      0 ≤ (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀) * (v₀ y₀ * v₁ y₁ - v₀ y₁ * v₁ y₀)) :
    TN (fun x y => u₀ x * v₀ y + u₁ x * v₁ y) := by
  intro k rows cols hrows hcols
  rcases k with _ | _ | _ | k
  · change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 0 => u₀ (rows i) * v₀ (cols j) +
        u₁ (rows i) * v₁ (cols j))
    rw [Matrix.det_isEmpty]
    exact zero_le_one
  · change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 1 => u₀ (rows i) * v₀ (cols j) +
        u₁ (rows i) * v₁ (cols j))
    rw [Matrix.det_fin_one]
    exact h1 (rows 0) (cols 0)
  · have hm := h2 (rows 0) (rows 1) (cols 0) (cols 1)
      (hrows (by decide : (0 : Fin 2) < 1)) (hcols (by decide : (0 : Fin 2) < 1))
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 2 => u₀ (rows i) * v₀ (cols j) +
        u₁ (rows i) * v₁ (cols j))
    rw [Matrix.det_fin_two]
    dsimp
    linarith [show (u₀ (rows 0) * v₀ (cols 0) + u₁ (rows 0) * v₁ (cols 0)) *
          (u₀ (rows 1) * v₀ (cols 1) + u₁ (rows 1) * v₁ (cols 1)) -
        (u₀ (rows 0) * v₀ (cols 1) + u₁ (rows 0) * v₁ (cols 1)) *
          (u₀ (rows 1) * v₀ (cols 0) + u₁ (rows 1) * v₁ (cols 0)) =
        (u₀ (rows 0) * u₁ (rows 1) - u₀ (rows 1) * u₁ (rows 0)) *
          (v₀ (cols 0) * v₁ (cols 1) - v₀ (cols 1) * v₁ (cols 0)) by ring]
  · let U : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
      Matrix.of fun i j => if j.val = 0 then u₀ (rows i) else if j.val = 1 then u₁ (rows i) else 0
    let V : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
      Matrix.of fun i j => if i.val = 0 then v₀ (cols j) else if i.val = 1 then v₁ (cols j) else 0
    have hUV : Matrix.of (fun i j : Fin (k + 3) => u₀ (rows i) * v₀ (cols j) +
        u₁ (rows i) * v₁ (cols j)) = U * V := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [U, V]
    have hdetU : Matrix.det U = 0 := by
      refine det_eq_zero_of_col_zero U ⟨2, by omega⟩ fun i => ?_
      simp [U]
    have hdet : Matrix.det (Matrix.of (fun i j : Fin (k + 3) =>
        u₀ (rows i) * v₀ (cols j) + u₁ (rows i) * v₁ (cols j))) = 0 := by
      rw [hUV, Matrix.det_mul, hdetU, zero_mul]
    exact hdet.ge

private lemma tn_rank1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {f : ι → ℝ} {g : κ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    TN (fun x y => f x * g y) := by
  have h := tn_rank2 (u₀ := f) (u₁ := fun _ => 0) (v₀ := g) (v₁ := fun _ => 0)
    (fun x y => by simpa using mul_nonneg (hf x) (hg y))
    (fun _ _ _ _ _ _ => by simp)
  simpa using h

private lemma plus_neg_right (a : ℤ → ℝ) (i j : ℤ) : plus a i (-j) = plus a i j := by
  simp only [plus]
  rw [show i + -j = i - j by ring, show i - -j = i + j by ring, add_comm]

private lemma plus_minor_zero {a : ℤ → ℝ} (hTN : TN (plus a)) {x₀ x₁ : ℤ} (hx : x₀ < x₁)
    {y : ℤ} (hy : 0 < y) :
    plus a x₀ 0 * plus a x₁ y - plus a x₀ y * plus a x₁ 0 = 0 := by
  have h1 := tn_minor2 hTN hx hy
  have h2 := tn_minor2 hTN hx (neg_lt_zero.mpr hy)
  simp only [plus_neg_right] at h2
  linarith

private lemma plus_rank_one_id {a : ℤ → ℝ} (hTN : TN (plus a)) :
    ∀ i j : ℤ, plus a 0 0 * plus a i j = plus a 0 j * plus a i 0 := by
  have hpos_j : ∀ i : ℤ, ∀ j : ℤ, 0 < j →
      plus a 0 0 * plus a i j = plus a 0 j * plus a i 0 := by
    intro i j hj
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have h := plus_minor_zero hTN hi hj
      linarith
    · ring
    · have h := plus_minor_zero hTN hi hj
      linarith
  intro i j
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h := hpos_j i (-j) (neg_pos.mpr hj)
    rwa [plus_neg_right, plus_neg_right] at h
  · ring
  · exact hpos_j i j hj

private lemma plus_geom_hasSum {r A B z : ℝ} {a : ℤ → ℝ}
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i))
    (hz1 : |r * z| < 1) (hz2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have h1 : HasSum (fun n : ℕ => A * (r * z) ^ n) (A / (1 - r * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hz1).mul_left A
  have h2 : HasSum (fun n : ℕ => B * (r⁻¹ * z) ^ n) (B / (1 - r⁻¹ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hz2).mul_left B
  refine (h1.add h2).congr_fun fun n => ?_
  rw [ha (n : ℤ), zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, mul_pow, mul_pow]
  ring

private lemma plus_tn_of_formula {r A B : ℝ} {a : ℤ → ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) : TN (plus a) := by
  have hr0 : r ≠ 0 := by linarith
  have hmul : ∀ i j : ℤ, plus a i j = (A * r ^ i + B * r ^ (-i)) * (r ^ j + r ^ (-j)) := by
    intro i j
    simp only [plus, ha]
    rw [zpow_add₀ hr0, show -(i + j) = -i + -j by ring, zpow_add₀ hr0,
      sub_eq_add_neg, zpow_add₀ hr0, show -(i + -j) = -i + j by ring, zpow_add₀ hr0]
    ring
  have hTN := tn_rank1
    (f := fun i : ℤ => A * r ^ i + B * r ^ (-i))
    (g := fun j : ℤ => r ^ j + r ^ (-j))
    (fun i => add_nonneg (mul_nonneg hA (zpow_nonneg (by linarith) i))
      (mul_nonneg hB (zpow_nonneg (by linarith) (-i))))
    (fun j => add_nonneg (zpow_nonneg (by linarith) j) (zpow_nonneg (by linarith) (-j)))
  simpa only [← hmul] using hTN

private lemma two_step_int_eq {f g : ℤ → ℝ} {c : ℝ}
    (hf : ∀ i : ℤ, f (i + 1) + f (i - 1) = c * f i)
    (hg : ∀ i : ℤ, g (i + 1) + g (i - 1) = c * g i)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : ∀ i : ℤ, f i = g i := by
  have hpos : ∀ n : ℕ, f (n : ℤ) = g (n : ℤ) ∧ f ((n : ℤ) + 1) = g ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hf' := hf ((n : ℤ) + 1)
      have hg' := hg ((n : ℤ) + 1)
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hf' hg'
      rw [ih.1, ih.2] at hf'
      push_cast
      linarith
  have hneg : ∀ n : ℕ, f (-(n : ℤ)) = g (-(n : ℤ)) ∧ f (-(n : ℤ) + 1) = g (-(n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨?_, by simpa [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] using ih.1⟩
      have hf' := hf (-(n : ℤ))
      have hg' := hg (-(n : ℤ))
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hf' hg'
      rw [ih.1, ih.2] at hf'
      linarith
  intro i
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact (hpos n).1
  · exact (hneg n).1

private lemma concave_ends_ge {a : ℤ → ℝ} {c : ℝ}
    (ha_nonneg : ∀ i : ℤ, 0 ≤ a i)
    (hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = c * a i)
    (hc_le : c ≤ 2) : a 0 ≤ a 1 ∧ a 0 ≤ a (-1) := by
  have hconc : ∀ i : ℤ, a (i + 1) - a i ≤ a i - a (i - 1) := fun i => by
    have := hrec i
    nlinarith [ha_nonneg i]
  have hinc_pos : ∀ n : ℕ, a ((n : ℤ) + 1) - a (n : ℤ) ≤ a 1 - a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hconc ((n : ℤ) + 1)
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at h
      push_cast
      linarith
  have hbound_pos : ∀ n : ℕ, a (n : ℤ) ≤ a 0 + (n : ℝ) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hinc_pos n
      push_cast
      linarith
  have hinc_neg : ∀ n : ℕ, a (-(n : ℤ) - 1) - a (-(n : ℤ)) ≤ a (-1) - a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hconc (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
      linarith
  have hbound_neg : ∀ n : ℕ, a (-(n : ℤ)) ≤ a 0 + (n : ℝ) * (a (-1) - a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hinc_neg n
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
      push_cast
      linarith
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (a 0 / (a 0 - a 1))
    have hmul : a 0 < (N : ℝ) * (a 0 - a 1) := (div_lt_iff₀ (by linarith)).mp hN
    linarith [hbound_pos N, ha_nonneg (N : ℤ)]
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (a 0 / (a 0 - a (-1)))
    have hmul : a 0 < (N : ℝ) * (a 0 - a (-1)) := (div_lt_iff₀ (by linarith)).mp hN
    linarith [hbound_neg N, ha_nonneg (-(N : ℤ))]

private lemma tn_plus_iff (a : ℤ → ℝ) :
    TN (plus a) ↔ ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  constructor
  · intro hTN
    have ha_nonneg : ∀ i : ℤ, 0 ≤ a i := fun i => by
      have h := tn_entry hTN i 0
      simp only [plus, add_zero, sub_zero] at h
      linarith
    have hid := plus_rank_one_id hTN
    by_cases ha0 : a 0 = 0
    · have hzero : ∀ i : ℤ, a i = 0 := by
        intro i
        have h := hid i i
        simp only [plus, add_zero, sub_zero, zero_add, zero_sub, ha0, zero_mul] at h
        have hsq : 2 * (a i) ^ 2 ≤ (a i + a (-i)) * (2 * a i) := by
          nlinarith [ha_nonneg i, ha_nonneg (-i)]
        nlinarith [sq_nonneg (a i)]
      refine ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, fun i => by simp [hzero i], fun z _ _ => ?_⟩
      simp [hzero]
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nonneg 0) (Ne.symm ha0)
      let c : ℝ := (a 1 + a (-1)) / a 0
      have hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = c * a i := by
        intro i
        have h := hid i 1
        simp only [plus, add_zero, sub_zero, zero_add, zero_sub] at h
        have hc : c * a 0 = a 1 + a (-1) := div_mul_cancel₀ _ ha0
        have h2 : 2 * a 0 * (a (i + 1) + a (i - 1)) = 2 * a 0 * (c * a i) := by
          calc 2 * a 0 * (a (i + 1) + a (i - 1))
              = (a 0 + a 0) * (a (i + 1) + a (i - 1)) := by ring
            _ = (a 1 + a (-1)) * (a i + a i) := h
            _ = (c * a 0) * (2 * a i) := by rw [hc]; ring
            _ = 2 * a 0 * (c * a i) := by ring
        exact mul_left_cancel₀ (by positivity) h2
      have hge2 : 2 ≤ c := by
        by_contra hc_lt
        push Not at hc_lt
        obtain ⟨h1, hm1⟩ := concave_ends_ge ha_nonneg hrec hc_lt.le
        have hsum : 2 * a 0 ≤ c * a 0 := by
          calc 2 * a 0 ≤ a 1 + a (-1) := by linarith
            _ = c * a 0 := (div_mul_cancel₀ _ ha0).symm
        nlinarith
      rcases eq_or_lt_of_le hge2 with hc2 | hc2
      · obtain ⟨h1, hm1⟩ := concave_ends_ge ha_nonneg hrec hc2.symm.le
        have hsum : a 1 + a (-1) = 2 * a 0 := by
          have := div_mul_cancel₀ (a 1 + a (-1)) ha0
          change c * a 0 = a 1 + a (-1) at this
          rw [← hc2] at this
          linarith
        have ha1 : a 1 = a 0 := by linarith
        have hconst : ∀ i : ℤ, a i = a 0 := two_step_int_eq hrec (fun _ => by rw [← hc2]; ring) rfl ha1
        have ha_form : ∀ i : ℤ, a i = a 0 * (1 : ℝ) ^ i + 0 * (1 : ℝ) ^ (-i) := fun i => by
          rw [hconst i]; simp
        exact ⟨1, a 0, 0, le_rfl, ha_nonneg 0, le_rfl, ha_form,
          fun z hz1 hz2 => plus_geom_hasSum ha_form hz1 hz2⟩
      · let s : ℝ := Real.sqrt (c ^ 2 - 4)
        let r : ℝ := (c + s) / 2
        have hs2 : s ^ 2 = c ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
        have hr1 : 1 < r := by dsimp [r]; linarith
        have hr0 : r ≠ 0 := by linarith
        have hquad : r ^ 2 - c * r + 1 = 0 := by
          have hq : r ^ 2 - c * r + 1 = (s ^ 2 - (c ^ 2 - 4)) / 4 := by dsimp [r]; ring
          rw [hq, hs2]
          ring
        have hr_inv : r + r⁻¹ = c := by
          have hmul : (r + r⁻¹) * r = c * r := by
            rw [add_mul, inv_mul_cancel₀ hr0]
            linarith [hquad]
          exact mul_right_cancel₀ hr0 hmul
        have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
        have hrr : r - r⁻¹ ≠ 0 := sub_ne_zero.mpr (by linarith)
        let A : ℝ := (a 1 - r⁻¹ * a 0) / (r - r⁻¹)
        let B : ℝ := (r * a 0 - a 1) / (r - r⁻¹)
        have hg_rec : ∀ i : ℤ, (A * r ^ (i + 1) + B * r ^ (-(i + 1))) +
            (A * r ^ (i - 1) + B * r ^ (-(i - 1))) = c * (A * r ^ i + B * r ^ (-i)) := by
          intro i
          rw [zpow_add₀ hr0, zpow_one, zpow_sub₀ hr0, zpow_one,
            show -(i + 1) = -i - 1 by ring, zpow_sub₀ hr0, zpow_one,
            show -(i - 1) = -i + 1 by ring, zpow_add₀ hr0, zpow_one, ← hr_inv]
          ring
        have hg0 : a 0 = A * r ^ (0 : ℤ) + B * r ^ (-(0 : ℤ)) := by
          simp only [zpow_zero, mul_one, neg_zero]
          dsimp [A, B]
          have : A + B = a 0 := by
            rw [← add_div, show a 1 - r⁻¹ * a 0 + (r * a 0 - a 1) = (r - r⁻¹) * a 0 by ring,
              mul_div_cancel_left₀ _ hrr]
          dsimp [A, B] at this
          exact this.symm
        have hg1 : a 1 = A * r ^ (1 : ℤ) + B * r ^ (-(1 : ℤ)) := by
          simp only [zpow_one, zpow_neg]
          have : A * r + B * r⁻¹ = a 1 := by
            dsimp [A, B]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
            have hnum : (a 1 - r⁻¹ * a 0) * r + (r * a 0 - a 1) * r⁻¹ = (r - r⁻¹) * a 1 := by
              rw [sub_mul, sub_mul, mul_assoc r⁻¹ (a 0) r, mul_comm (a 0) r, ← mul_assoc r⁻¹,
                inv_mul_cancel₀ hr0, one_mul, mul_assoc r (a 0) r⁻¹, mul_comm (a 0) r⁻¹,
                ← mul_assoc r, mul_inv_cancel₀ hr0, one_mul]
              ring
            rw [hnum]
            exact mul_div_cancel_left₀ _ hrr
          exact this.symm
        have ha_form : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) :=
          two_step_int_eq hrec hg_rec hg0 hg1
        have hr2 : 1 < r ^ 2 := by nlinarith
        have hA : 0 ≤ A := by
          by_contra hlt
          push Not at hlt
          obtain ⟨N, hN⟩ :=
            ((tendsto_pow_atTop_atTop_of_one_lt hr2).eventually_gt_atTop (B / (-A))).exists
          have hmul : B < (-A) * (r ^ 2) ^ N := by
            rw [div_lt_iff₀ (by linarith : 0 < -A)] at hN
            linarith
          have hval := ha_form (N : ℤ)
          have h1 : r ^ (N : ℤ) * (A * r ^ (N : ℤ)) = A * (r ^ 2) ^ N := by
            rw [mul_left_comm, ← zpow_add₀ hr0,
              show (N : ℤ) + (N : ℤ) = (2 * N : ℕ) by push_cast; ring, zpow_natCast, pow_mul]
          have h2 : r ^ (N : ℤ) * (B * r ^ (-(N : ℤ))) = B := by
            rw [mul_left_comm, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, mul_one]
          have hpow : r ^ (N : ℤ) * a (N : ℤ) = A * (r ^ 2) ^ N + B := by
            rw [hval, mul_add, h1, h2]
          have hpos : 0 ≤ r ^ (N : ℤ) * a (N : ℤ) :=
            mul_nonneg (zpow_nonneg (by linarith) _) (ha_nonneg _)
          linarith
        have hB : 0 ≤ B := by
          by_contra hlt
          push Not at hlt
          obtain ⟨N, hN⟩ :=
            ((tendsto_pow_atTop_atTop_of_one_lt hr2).eventually_gt_atTop (A / (-B))).exists
          have hmul : A < (-B) * (r ^ 2) ^ N := by
            rw [div_lt_iff₀ (by linarith : 0 < -B)] at hN
            linarith
          have hval := ha_form (-(N : ℤ))
          have h1 : r ^ (N : ℤ) * (A * r ^ (-(N : ℤ))) = A := by
            rw [mul_left_comm, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, mul_one]
          have h2 : r ^ (N : ℤ) * (B * r ^ (-(-(N : ℤ)))) = B * (r ^ 2) ^ N := by
            rw [neg_neg, mul_left_comm, ← zpow_add₀ hr0,
              show (N : ℤ) + (N : ℤ) = (2 * N : ℕ) by push_cast; ring, zpow_natCast, pow_mul]
          have hpow : r ^ (N : ℤ) * a (-(N : ℤ)) = A + B * (r ^ 2) ^ N := by
            rw [hval, mul_add, h1, h2]
          have hpos : 0 ≤ r ^ (N : ℤ) * a (-(N : ℤ)) :=
            mul_nonneg (zpow_nonneg (by linarith) _) (ha_nonneg _)
          linarith
        exact ⟨r, A, B, hr1.le, hA, hB, ha_form,
          fun z hz1 hz2 => plus_geom_hasSum ha_form hz1 hz2⟩
  · rintro ⟨r, A, B, hr, hA, hB, ha, _⟩
    exact plus_tn_of_formula hr hA hB ha

private lemma periodic2_add {a : ℤ → ℝ} (hper : ∀ i : ℤ, a (i + 2) = a i) (x : ℤ) :
    ∀ m : ℤ, a (x + 2 * m) = a x := by
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + 2 * (k + 1 : ℤ) = (x + 2 * k) + 2 by ring, hper, ih]
  | pred k ih =>
    have h := hper (x + 2 * (-k - 1))
    rw [show x + 2 * (-k - 1) + 2 = x + 2 * (-k) by ring] at h
    rw [← h, ih]

private lemma tn_minus_iff (a : ℤ → ℝ) :
    TN (minus a) ↔ (∀ i : ℤ, a (i + 2) = a i) ∧
      ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  constructor
  · intro hTN
    have hper : ∀ i : ℤ, a (i + 2) = a i := by
      intro i
      have h1 := tn_entry hTN (i + 1) 1
      have h2 := tn_entry hTN (i + 1) (-1)
      simp only [minus] at h1 h2
      rw [show i + 1 + 1 = i + 2 by ring, show i + 1 - 1 = i by ring] at h1
      rw [show i + 1 + -1 = i by ring, show i + 1 - -1 = i + 2 by ring] at h2
      linarith
    refine ⟨hper, fun z hz => ?_⟩
    have hz2 : |z ^ 2| < 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg z]
    let f0 : ℕ → ℝ := fun n => if Even n then a 0 * z ^ n else 0
    let f1 : ℕ → ℝ := fun n => if Odd n then a 1 * z ^ n else 0
    have hf0 : HasSum f0 (a 0 / (1 - z ^ 2)) := by
      have hg : HasSum (fun k : ℕ => a 0 * (z ^ 2) ^ k) (a 0 / (1 - z ^ 2)) := by
        simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 0)
      refine (Function.Injective.hasSum_iff (f := f0) (g := fun k : ℕ => 2 * k)
        (fun a b h => by dsimp at h; omega) ?_).mp ?_
      · intro n hn
        have hne : ¬ Even n := fun ⟨k, hk⟩ => hn ⟨k, by dsimp; omega⟩
        simp [f0, hne]
      · refine hg.congr_fun fun k => ?_
        have hev : Even (2 * k) := ⟨k, two_mul k⟩
        simp [f0, hev, pow_mul]
    have hf1 : HasSum f1 (a 1 * z / (1 - z ^ 2)) := by
      have hg : HasSum (fun k : ℕ => a 1 * z * (z ^ 2) ^ k) (a 1 * z / (1 - z ^ 2)) := by
        simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 1 * z)
      refine (Function.Injective.hasSum_iff (f := f1) (g := fun k : ℕ => 2 * k + 1)
        (fun a b h => by dsimp at h; omega) ?_).mp ?_
      · intro n hn
        have hno : ¬ Odd n := fun ⟨k, hk⟩ => hn ⟨k, by dsimp; omega⟩
        simp [f1, hno]
      · refine hg.congr_fun fun k => ?_
        have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
        simp [f1, ho, pow_add, pow_mul]
        ring
    have hadd := hf0.add hf1
    have hsum_eq : a 0 / (1 - z ^ 2) + a 1 * z / (1 - z ^ 2) = (a 0 + a 1 * z) / (1 - z ^ 2) := by
      ring
    rw [hsum_eq] at hadd
    refine hadd.congr_fun fun n => ?_
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even n := ⟨k, hk⟩
      have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
      have ha_eq : a (n : ℤ) = a 0 := by
        rw [hk, show ((k + k : ℕ) : ℤ) = 0 + 2 * (k : ℤ) by push_cast; ring]
        exact periodic2_add hper 0 k
      simp [f0, f1, hev, hno, ha_eq]
    · have ho : Odd n := ⟨k, hk⟩
      have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      have ha_eq : a (n : ℤ) = a 1 := by
        rw [hk, show ((2 * k + 1 : ℕ) : ℤ) = 1 + 2 * (k : ℤ) by push_cast; ring]
        exact periodic2_add hper 1 k
      simp [f0, f1, hne, ho, ha_eq]
  · rintro ⟨hper, _⟩
    have hzero : ∀ i j : ℤ, minus a i j = 0 := by
      intro i j
      simp only [minus]
      have h := periodic2_add hper (i - j) j
      rw [show i - j + 2 * j = i + j by ring] at h
      linarith
    have hTN := tn_rank1 (ι := ℤ) (κ := ℤ)
      (f := fun _ => (0 : ℝ)) (g := fun _ => (0 : ℝ)) (fun _ => le_rfl) (fun _ => le_rfl)
    have heq : minus a = fun _ _ => (0 : ℝ) := funext fun i => funext fun j => hzero i j
    rw [heq]
    simpa using hTN

private lemma not_summable_of_lower {f : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (φ : ℕ → ℤ) (hφ : Function.Injective φ) (hle : ∀ n : ℕ, c ≤ f (φ n)) :
    ¬ Summable f := by
  intro hf
  have hev : ∀ᶠ i : ℤ in Filter.cofinite, f i < c :=
    hf.tendsto_cofinite_zero (Iio_mem_nhds hc)
  rw [Filter.eventually_cofinite] at hev
  have hfin : {i : ℤ | c ≤ f i}.Finite := by
    convert hev using 1
    ext i
    simp [not_lt]
  exact (Set.infinite_range_of_injective hφ).not_finite
    (hfin.subset (Set.range_subset_iff.mpr hle))

private lemma not_summable_of_tn (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0)
    (htn : TN (HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a))
    (z : ℝ) (hz : 0 < z) : ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  rcases hne with ⟨i₀, hi₀⟩
  rcases htn with hH | hP | hM
  · have ha_nonneg : ∀ i : ℤ, 0 ≤ a i := fun i => by
      simpa [HankelPlain.hankel] using tn_entry hH i 0
    have ha_conv : ∀ i : ℤ, a i ^ 2 ≤ a (i - 1) * a (i + 1) := fun i => by
      have hm := tn_minor2 hH (sub_one_lt i) (zero_lt_one)
      simp only [HankelPlain.hankel, add_zero] at hm
      rw [show i - 1 + 1 = i by ring] at hm
      nlinarith
    have hstep_pos : ∀ m : ℤ, 0 < a m → 0 < a (m + 1) ∧ 0 < a (m - 1) := by
      intro m hm
      have hc := ha_conv m
      have hmul : 0 < a (m - 1) * a (m + 1) := by nlinarith
      refine ⟨?_, ?_⟩
      · exact lt_of_le_of_ne (ha_nonneg _) (fun heq => by rw [← heq, mul_zero] at hmul; linarith)
      · exact lt_of_le_of_ne (ha_nonneg _) (fun heq => by rw [← heq, zero_mul] at hmul; linarith)
    have ha_pos : ∀ i : ℤ, 0 < a i := by
      have hshift : ∀ k : ℤ, 0 < a (i₀ + k) := by
        intro k
        induction k using Int.induction_on with
        | zero => simpa using lt_of_le_of_ne (ha_nonneg i₀) (Ne.symm hi₀)
        | succ m ih =>
          rw [show i₀ + ((m : ℤ) + 1) = (i₀ + m) + 1 by ring]
          exact (hstep_pos _ ih).1
        | pred m ih =>
          rw [show i₀ + (-(m : ℤ) - 1) = (i₀ + (-m : ℤ)) - 1 by ring]
          exact (hstep_pos _ ih).2
      intro i
      simpa using hshift (i - i₀)
    let b : ℤ → ℝ := fun i => |a i| * z ^ i
    have hb_eq : ∀ i : ℤ, b i = a i * z ^ i := fun i => by
      dsimp [b]; rw [abs_of_pos (ha_pos i)]
    have hb_pos : ∀ i : ℤ, 0 < b i := fun i => by
      rw [hb_eq]; exact mul_pos (ha_pos i) (zpow_pos hz i)
    have hb_conv : ∀ i : ℤ, b i ^ 2 ≤ b (i - 1) * b (i + 1) := fun i => by
      rw [hb_eq, hb_eq, hb_eq]
      have hz0 : z ≠ 0 := hz.ne'
      have hzpow : z ^ (i - 1) * z ^ (i + 1) = (z ^ i) ^ 2 := by
        rw [← zpow_add₀ hz0, show i - 1 + (i + 1) = i + i by ring, zpow_add₀ hz0, sq]
      calc (a i * z ^ i) ^ 2 = (a i ^ 2) * (z ^ i) ^ 2 := by ring
        _ ≤ (a (i - 1) * a (i + 1)) * (z ^ i) ^ 2 :=
            mul_le_mul_of_nonneg_right (ha_conv i) (sq_nonneg _)
        _ = (a (i - 1) * z ^ (i - 1)) * (a (i + 1) * z ^ (i + 1)) := by
            rw [← hzpow]; ring
    by_cases h01 : b 0 ≤ b 1
    · have hmon : ∀ n : ℕ, b (n : ℤ) ≤ b ((n : ℤ) + 1) := by
        intro n
        induction n with
        | zero => simpa using h01
        | succ n ih =>
          have hc := hb_conv ((n : ℤ) + 1)
          rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hc
          have hbn1 : 0 < b ((n : ℤ) + 1) := hb_pos _
          have hbn2 : 0 < b ((n : ℤ) + 1 + 1) := hb_pos _
          have hle : b ((n : ℤ) + 1) * b ((n : ℤ) + 1) ≤ b ((n : ℤ) + 1) * b ((n : ℤ) + 1 + 1) := by
            calc b ((n : ℤ) + 1) * b ((n : ℤ) + 1) = b ((n : ℤ) + 1) ^ 2 := (sq _).symm
              _ ≤ b (n : ℤ) * b ((n : ℤ) + 1 + 1) := hc
              _ ≤ b ((n : ℤ) + 1) * b ((n : ℤ) + 1 + 1) := mul_le_mul_of_nonneg_right ih hbn2.le
          push_cast
          exact le_of_mul_le_mul_left hle hbn1
      have hge0 : ∀ n : ℕ, b 0 ≤ b (n : ℤ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          calc b 0 ≤ b (n : ℤ) := ih
            _ ≤ b ((n : ℤ) + 1) := hmon n
            _ = b ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      exact not_summable_of_lower (hb_pos 0) (fun n : ℕ => (n : ℤ)) Nat.cast_injective hge0
    · push Not at h01
      have hmon : ∀ n : ℕ, b (-(n : ℤ)) ≤ b (-(n : ℤ) - 1) := by
        intro n
        induction n with
        | zero =>
          have hc := hb_conv 0
          simp only [zero_sub, zero_add] at hc
          have hbm1 : 0 < b (-1) := hb_pos (-1)
          have hle : b 0 * b 0 ≤ b (-1) * b 0 := by
            calc b 0 * b 0 = b 0 ^ 2 := (sq _).symm
              _ ≤ b (-1) * b 1 := hc
              _ ≤ b (-1) * b 0 := mul_le_mul_of_nonneg_left h01.le hbm1.le
          simpa using le_of_mul_le_mul_right hle (hb_pos 0)
        | succ n ih =>
          have hc := hb_conv (-((n + 1 : ℕ) : ℤ))
          have hpos_m : 0 < b (-((n + 1 : ℕ) : ℤ)) := hb_pos _
          have hpos_p : 0 < b (-((n + 1 : ℕ) : ℤ) - 1) := hb_pos _
          have hprev : b (-((n + 1 : ℕ) : ℤ) + 1) ≤ b (-((n + 1 : ℕ) : ℤ)) := by
            rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]
            rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
            exact ih
          have hle : b (-((n + 1 : ℕ) : ℤ)) * b (-((n + 1 : ℕ) : ℤ)) ≤
              b (-((n + 1 : ℕ) : ℤ) - 1) * b (-((n + 1 : ℕ) : ℤ)) := by
            calc b (-((n + 1 : ℕ) : ℤ)) * b (-((n + 1 : ℕ) : ℤ)) =
                  b (-((n + 1 : ℕ) : ℤ)) ^ 2 := (sq _).symm
              _ ≤ b (-((n + 1 : ℕ) : ℤ) - 1) * b (-((n + 1 : ℕ) : ℤ) + 1) := hc
              _ ≤ b (-((n + 1 : ℕ) : ℤ) - 1) * b (-((n + 1 : ℕ) : ℤ)) :=
                  mul_le_mul_of_nonneg_left hprev hpos_p.le
          exact le_of_mul_le_mul_right hle hpos_m
      have hge0 : ∀ n : ℕ, b 0 ≤ b (-(n : ℤ)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          calc b 0 ≤ b (-(n : ℤ)) := ih
            _ ≤ b (-(n : ℤ) - 1) := hmon n
            _ = b (-((n + 1 : ℕ) : ℤ)) := by push_cast; ring_nf
      exact not_summable_of_lower (hb_pos 0) (fun n : ℕ => -(n : ℤ))
        (fun _ _ h => Nat.cast_injective (neg_inj.mp h)) hge0
  · obtain ⟨r, A, B, hr, hA, hB, ha, _⟩ := (tn_plus_iff a).mp hP
    have ha_ge : ∀ i : ℤ, 0 ≤ a i := fun i => by
      rw [ha i]
      exact add_nonneg (mul_nonneg hA (zpow_nonneg (by linarith) i))
        (mul_nonneg hB (zpow_nonneg (by linarith) (-i)))
    have habs : ∀ i : ℤ, |a i| * z ^ i = (A * r ^ i + B * r ^ (-i)) * z ^ i := fun i => by
      rw [abs_of_nonneg (ha_ge i), ha i]
    have hAB : 0 < A ∨ 0 < B := by
      by_contra h0
      push Not at h0
      have hA0 : A = 0 := le_antisymm h0.1 hA
      have hB0 : B = 0 := le_antisymm h0.2 hB
      exact hi₀ (by rw [ha i₀, hA0, hB0]; simp)
    rcases hAB with hAp | hBp
    · have hleA : ∀ i : ℤ, A * (r * z) ^ i ≤ |a i| * z ^ i := fun i => by
        rw [habs i, mul_zpow]
        have hBn : 0 ≤ B * r ^ (-i) * z ^ i :=
          mul_nonneg (mul_nonneg hB (zpow_nonneg (by linarith) _)) (zpow_nonneg hz.le _)
        linarith
      by_cases hrz : 1 ≤ r * z
      · exact not_summable_of_lower hAp (fun n : ℕ => (n : ℤ)) Nat.cast_injective fun n => by
          calc A ≤ A * (r * z) ^ n := le_mul_of_one_le_right hAp.le (one_le_pow₀ hrz)
            _ = A * (r * z) ^ (n : ℤ) := by rw [zpow_natCast]
            _ ≤ |a (n : ℤ)| * z ^ (n : ℤ) := hleA _
      · push Not at hrz
        have hinv : 1 ≤ (r * z)⁻¹ := (one_le_inv₀ (mul_pos (by linarith) hz)).mpr hrz.le
        exact not_summable_of_lower hAp (fun n : ℕ => -(n : ℤ))
          (fun _ _ h => Nat.cast_injective (neg_inj.mp h)) fun n => by
          calc A ≤ A * ((r * z)⁻¹) ^ n := le_mul_of_one_le_right hAp.le (one_le_pow₀ hinv)
            _ = A * (r * z) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
            _ ≤ |a (-(n : ℤ))| * z ^ (-(n : ℤ)) := hleA _
    · have hleB : ∀ i : ℤ, B * (r⁻¹ * z) ^ i ≤ |a i| * z ^ i := fun i => by
        rw [habs i, mul_zpow, inv_zpow, ← zpow_neg]
        have hAn : 0 ≤ A * r ^ i * z ^ i :=
          mul_nonneg (mul_nonneg hA (zpow_nonneg (by linarith) _)) (zpow_nonneg hz.le _)
        linarith
      by_cases hrz : 1 ≤ r⁻¹ * z
      · exact not_summable_of_lower hBp (fun n : ℕ => (n : ℤ)) Nat.cast_injective fun n => by
          calc B ≤ B * (r⁻¹ * z) ^ n := le_mul_of_one_le_right hBp.le (one_le_pow₀ hrz)
            _ = B * (r⁻¹ * z) ^ (n : ℤ) := by rw [zpow_natCast]
            _ ≤ |a (n : ℤ)| * z ^ (n : ℤ) := hleB _
      · push Not at hrz
        have hinv : 1 ≤ (r⁻¹ * z)⁻¹ :=
          (one_le_inv₀ (mul_pos (inv_pos.mpr (by linarith)) hz)).mpr hrz.le
        exact not_summable_of_lower hBp (fun n : ℕ => -(n : ℤ))
          (fun _ _ h => Nat.cast_injective (neg_inj.mp h)) fun n => by
          calc B ≤ B * ((r⁻¹ * z)⁻¹) ^ n := le_mul_of_one_le_right hBp.le (one_le_pow₀ hinv)
            _ = B * (r⁻¹ * z) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
            _ ≤ |a (-(n : ℤ))| * z ^ (-(n : ℤ)) := hleB _
  · obtain ⟨hper, _⟩ := (tn_minus_iff a).mp hM
    let c₀ : ℝ := |a i₀| * z ^ i₀
    have hc₀ : 0 < c₀ := mul_pos (abs_pos.mpr hi₀) (zpow_pos hz i₀)
    by_cases hz1 : 1 ≤ z
    · refine not_summable_of_lower hc₀ (fun n : ℕ => i₀ + 2 * (n : ℤ))
        (fun m n h => by dsimp at h; omega) fun n => ?_
      rw [periodic2_add hper i₀ n, zpow_add₀ hz.ne']
      dsimp [c₀]
      have hpow : 1 ≤ z ^ (2 * (n : ℤ)) := by
        rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact one_le_pow₀ hz1
      calc |a i₀| * z ^ i₀ = (|a i₀| * z ^ i₀) * 1 := (mul_one _).symm
        _ ≤ (|a i₀| * z ^ i₀) * z ^ (2 * (n : ℤ)) := mul_le_mul_of_nonneg_left hpow hc₀.le
        _ = |a i₀| * (z ^ i₀ * z ^ (2 * (n : ℤ))) := by ring
    · push Not at hz1
      have hinv : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr hz1.le
      refine not_summable_of_lower hc₀ (fun n : ℕ => i₀ - 2 * (n : ℤ))
        (fun m n h => by dsimp at h; omega) fun n => ?_
      rw [show i₀ - 2 * (n : ℤ) = i₀ + 2 * (-(n : ℤ)) by ring, periodic2_add hper i₀ (-n),
        zpow_add₀ hz.ne']
      dsimp [c₀]
      have hpow : 1 ≤ z ^ (2 * (-(n : ℤ))) := by
        rw [show 2 * (-(n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          ← inv_pow]
        exact one_le_pow₀ hinv
      calc |a i₀| * z ^ i₀ = (|a i₀| * z ^ i₀) * 1 := (mul_one _).symm
        _ ≤ (|a i₀| * z ^ i₀) * z ^ (2 * (-(n : ℤ))) := mul_le_mul_of_nonneg_left hpow hc₀.le
        _ = |a i₀| * (z ^ i₀ * z ^ (2 * (-(n : ℤ)))) := by ring

private lemma zpow_nat_ge_neg {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    r ^ (-(n : ℤ)) ≤ r ^ (n : ℤ) := by
  have h1 : (r : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  have h2 : 1 ≤ (r : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact one_le_pow₀ hr
  exact h1.trans h2

private lemma pos_neg_kernel_iff (c A B r : ℝ) (a : ℤ → ℝ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr0 : r ≠ 0 := by linarith
  constructor
  · rintro ⟨_, hneg⟩
    have h01 := tn_entry hneg 0 1
    simp only [negKernel, minus, Nat.cast_zero, Nat.cast_one, zero_add, zero_sub, ha] at h01
    have hinv : r⁻¹ < r := (inv_lt_one_of_one_lt₀ hr).trans hr
    have hfac : (A - B) * (r - r⁻¹) =
        (c + A * r ^ (1 : ℤ) + B * r ^ (-(1 : ℤ))) -
          (c + A * r ^ (-1 : ℤ) + B * r ^ (-(-1 : ℤ))) := by
      simp only [zpow_one, zpow_neg, neg_neg]
      ring
    rw [← hfac] at h01
    have hrsub : 0 < r - r⁻¹ := sub_pos.mpr hinv
    linarith [nonneg_of_mul_nonneg_left h01 hrsub]
  · intro hBA
    have hA : 0 ≤ A := hB.trans hBA
    have hpos_eq : ∀ i j : ℕ, posKernel a i j =
        (2 * c) * 1 + (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) + r ^ (-(j : ℤ))) := by
      intro i j
      simp only [posKernel, plus, ha]
      rw [show (i : ℤ) - (j : ℤ) = (i : ℤ) + -(j : ℤ) by ring,
        show -((i : ℤ) + (j : ℤ)) = -(i : ℤ) + -(j : ℤ) by ring,
        show -((i : ℤ) + -(j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring]
      simp only [zpow_add₀ hr0]
      ring
    have hneg_eq : ∀ i j : ℕ, negKernel a i j =
        (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) := by
      intro i j
      simp only [negKernel, minus, ha]
      rw [show (i : ℤ) - (j : ℤ) = (i : ℤ) + -(j : ℤ) by ring,
        show -((i : ℤ) + (j : ℤ)) = -(i : ℤ) + -(j : ℤ) by ring,
        show -((i : ℤ) + -(j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring]
      simp only [zpow_add₀ hr0]
      ring
    refine ⟨?_, ?_⟩
    · have hTN := tn_rank2 (ι := ℕ) (κ := ℕ)
        (u₀ := fun _ => 2 * c) (u₁ := fun i => A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ)))
        (v₀ := fun _ => 1) (v₁ := fun j => r ^ (j : ℤ) + r ^ (-(j : ℤ)))
        (fun x y => add_nonneg (mul_nonneg (by linarith) zero_le_one)
          (mul_nonneg (add_nonneg (mul_nonneg hA (zpow_nonneg (by linarith) _))
            (mul_nonneg hB (zpow_nonneg (by linarith) _)))
            (add_nonneg (zpow_nonneg (by linarith) _) (zpow_nonneg (by linarith) _))))
        (fun x₀ x₁ y₀ y₁ hx hy => by
          have hrx : (r : ℝ) ^ (x₀ : ℤ) < r ^ (x₁ : ℤ) := by
            rw [zpow_natCast, zpow_natCast]; exact pow_lt_pow_right₀ hr hx
          have hry : (r : ℝ) ^ (y₀ : ℤ) < r ^ (y₁ : ℤ) := by
            rw [zpow_natCast, zpow_natCast]; exact pow_lt_pow_right₀ hr hy
          have hu : 0 ≤ (2 * c) * ((A * r ^ (x₁ : ℤ) + B * r ^ (-(x₁ : ℤ))) -
              (A * r ^ (x₀ : ℤ) + B * r ^ (-(x₀ : ℤ)))) := by
            refine mul_nonneg (by linarith) ?_
            have hdiff : (A * r ^ (x₁ : ℤ) + B * r ^ (-(x₁ : ℤ))) -
                (A * r ^ (x₀ : ℤ) + B * r ^ (-(x₀ : ℤ))) =
                (r ^ (x₁ : ℤ) - r ^ (x₀ : ℤ)) * (A - B * r ^ (-(x₀ : ℤ) + -(x₁ : ℤ))) := by
              rw [zpow_add₀ hr0]
              have hmul_x : r ^ (x₀ : ℤ) * r ^ (-(x₀ : ℤ)) = 1 := by
                rw [← zpow_add₀ hr0, add_neg_cancel, zpow_zero]
              have hmul_y : r ^ (x₁ : ℤ) * r ^ (-(x₁ : ℤ)) = 1 := by
                rw [← zpow_add₀ hr0, add_neg_cancel, zpow_zero]
              linear_combination -B * r ^ (-(x₁ : ℤ)) * hmul_x + B * r ^ (-(x₀ : ℤ)) * hmul_y
            rw [hdiff]
            refine mul_nonneg (sub_nonneg.mpr hrx.le) ?_
            have hr_inv : r ^ (-(x₀ : ℤ) + -(x₁ : ℤ)) ≤ 1 := by
              rw [show -(x₀ : ℤ) + -(x₁ : ℤ) = -((x₀ + x₁ : ℕ) : ℤ) by push_cast; ring,
                zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)
            nlinarith
          have hv : 0 ≤ 1 * (r ^ (y₁ : ℤ) + r ^ (-(y₁ : ℤ))) -
              (r ^ (y₀ : ℤ) + r ^ (-(y₀ : ℤ))) * 1 := by
            have hdiff : 1 * (r ^ (y₁ : ℤ) + r ^ (-(y₁ : ℤ))) -
                (r ^ (y₀ : ℤ) + r ^ (-(y₀ : ℤ))) * 1 =
                (r ^ (y₁ : ℤ) - r ^ (y₀ : ℤ)) * (1 - r ^ (-(y₀ : ℤ) + -(y₁ : ℤ))) := by
              rw [zpow_add₀ hr0]
              have hmul_x : r ^ (y₀ : ℤ) * r ^ (-(y₀ : ℤ)) = 1 := by
                rw [← zpow_add₀ hr0, add_neg_cancel, zpow_zero]
              have hmul_y : r ^ (y₁ : ℤ) * r ^ (-(y₁ : ℤ)) = 1 := by
                rw [← zpow_add₀ hr0, add_neg_cancel, zpow_zero]
              linear_combination -r ^ (-(y₁ : ℤ)) * hmul_x + r ^ (-(y₀ : ℤ)) * hmul_y
            rw [hdiff]
            refine mul_nonneg (sub_nonneg.mpr hry.le) ?_
            have hr_inv : r ^ (-(y₀ : ℤ) + -(y₁ : ℤ)) ≤ 1 := by
              rw [show -(y₀ : ℤ) + -(y₁ : ℤ) = -((y₀ + y₁ : ℕ) : ℤ) by push_cast; ring,
                zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)
            linarith
          have hs := mul_nonneg hu hv
          linarith)
      simpa only [← hpos_eq] using hTN
    · have hTN := tn_rank1 (ι := ℕ) (κ := ℕ)
        (f := fun i => A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ)))
        (g := fun j => r ^ (j : ℤ) - r ^ (-(j : ℤ)))
        (fun i => sub_nonneg.mpr <| by
          have hge := zpow_nat_ge_neg hr.le i
          calc B * r ^ (-(i : ℤ)) ≤ B * r ^ (i : ℤ) := mul_le_mul_of_nonneg_left hge hB
            _ ≤ A * r ^ (i : ℤ) := mul_le_mul_of_nonneg_right hBA (zpow_nonneg (by linarith) _))
        (fun j => sub_nonneg.mpr (zpow_nat_ge_neg hr.le j))
      simpa only [← hneg_eq] using hTN

end OMA.P_mo_396914

open OMA.S_mo_396914 HankelMinors HankelOneSided HankelPlain OMA.P_mo_396914 in
theorem OMA.solution : type_of% @OMA.S_mo_396914.main := by
  refine ⟨tn_plus_iff, tn_minus_iff, not_summable_of_tn, pos_neg_kernel_iff, ?_⟩
  have hex : ∀ i : ℤ, exampleSeq i = (1 : ℝ) + (1 : ℝ) * (2 : ℝ) ^ i + (0 : ℝ) * (2 : ℝ) ^ (-i) := by
    intro i; simp [exampleSeq]
  have h12 := (pos_neg_kernel_iff 1 1 0 2 exampleSeq zero_le_one le_rfl one_lt_two hex).mpr zero_le_one
  refine ⟨h12.1, h12.2, ?_, ?_⟩
  · intro hplus
    have hm := tn_minor2 hplus (zero_lt_one : (0 : ℤ) < 1) (by decide : (-1 : ℤ) < 0)
    simp only [plus, exampleSeq] at hm
    norm_num at hm
  · intro hminus
    have he := tn_entry hminus (0 : ℤ) (-1 : ℤ)
    simp only [minus, exampleSeq] at he
    norm_num at he
