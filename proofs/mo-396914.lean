import OMAStatements.S_mo_396914
import Mathlib

namespace OMA.P_mo_396914

open OMA.S_mo_396914 OMA.S_mo_396914.HankelMinors OMA.S_mo_396914.HankelPlain
  OMA.S_mo_396914.HankelOneSided Filter Topology

private lemma TN_one {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) (i : ι) (j : κ) : 0 ≤ M i j := by
  have h := hM 1 (fun _ => i) (fun _ => j)
    (fun a b hab => absurd hab (by omega))
    (fun a b hab => absurd hab (by omega))
  change 0 ≤ Matrix.det (Matrix.of fun _ _ : Fin 1 => M i j) at h
  rw [Matrix.det_fin_one] at h
  exact h

private lemma TN_two {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 ≤ M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ := by
  have h := hM 2 ![i₁, i₂] ![j₁, j₂]
    (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
  change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 2 => M (![i₁, i₂] i) (![j₁, j₂] j)) at h
  rw [Matrix.det_fin_two] at h
  simpa using h

private lemma det_rank_one_eq_zero {k : ℕ} (hk : 2 ≤ k) (u v : Fin k → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin k => u i * v j) = 0 := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  by_cases hu0 : u i0 = 0
  · apply Matrix.det_eq_zero_of_row_eq_zero i0
    intro j
    simp [hu0]
  · let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => u i * v j
    let c : ℝ := -(u i1 / u i0)
    have hdet : A.det = (A.updateRow i1 (A i1 + c • A i0)).det :=
      (Matrix.det_updateRow_add_smul_self A hne c).symm
    rw [hdet]
    apply Matrix.det_eq_zero_of_row_eq_zero i1
    intro j
    simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply, c]
    field_simp [hu0]
    ring

private lemma det_rank_two_eq_zero {k : ℕ} (hk : 3 ≤ k) (C : ℝ) (u v : Fin k → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin k => C + u i * v j) = 0 := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  have h20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
  have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => C + u i * v j
  by_cases hu : u i0 = u i1
  · exact Matrix.det_zero_of_row_eq h01 (funext fun j => by simp [A, hu])
  · have hden : u i0 - u i1 ≠ 0 := sub_ne_zero.mpr hu
    let α : ℝ := -(u i2 - u i1) / (u i0 - u i1)
    let β : ℝ := -(u i0 - u i2) / (u i0 - u i1)
    let B := A.updateRow i2 (A i2 + α • A i0)
    have hdet1 : A.det = B.det := (Matrix.det_updateRow_add_smul_self A h20 α).symm
    have hdet2 : B.det = (B.updateRow i2 (B i2 + β • B i1)).det :=
      (Matrix.det_updateRow_add_smul_self B h21 β).symm
    rw [hdet1, hdet2]
    apply Matrix.det_eq_zero_of_row_eq_zero i2
    intro j
    have hB1 : B i1 j = A i1 j := by simp [B, Matrix.updateRow_ne h21.symm]
    simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB1, B, A,
      Matrix.of_apply, α, β]
    field_simp [hden]
    ring

private lemma TN_rank_one {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    TN (fun i j => u i * v j) := by
  intro k rows cols _ _
  match k with
  | 0 =>
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 0 => u (rows i) * v (cols j))
    rw [Matrix.det_isEmpty]
    norm_num
  | 1 =>
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 1 => u (rows i) * v (cols j))
    rw [Matrix.det_fin_one]
    exact mul_nonneg (hu _) (hv _)
  | k + 2 =>
    have h := det_rank_one_eq_zero (by omega : 2 ≤ k + 2) (fun i => u (rows i)) (fun j => v (cols j))
    exact le_of_eq h.symm

private lemma TN_const_add_rank_one {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (C : ℝ) (u : ι → ℝ) (v : κ → ℝ) (hC : 0 ≤ C)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hmu : Monotone u) (hmv : Monotone v) :
    TN (fun i j => C + u i * v j) := by
  intro k rows cols hr hc
  match k with
  | 0 =>
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 0 => C + u (rows i) * v (cols j))
    rw [Matrix.det_isEmpty]
    norm_num
  | 1 =>
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 1 => C + u (rows i) * v (cols j))
    rw [Matrix.det_fin_one]
    exact add_nonneg hC (mul_nonneg (hu _) (hv _))
  | 2 =>
    change 0 ≤ Matrix.det (Matrix.of fun i j : Fin 2 => C + u (rows i) * v (cols j))
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    have h1 : u (rows 0) ≤ u (rows 1) := hmu (hr (by decide : (0 : Fin 2) < 1)).le
    have h2 : v (cols 0) ≤ v (cols 1) := hmv (hc (by decide : (0 : Fin 2) < 1)).le
    have hfac :
        (C + u (rows 0) * v (cols 0)) * (C + u (rows 1) * v (cols 1)) -
        (C + u (rows 0) * v (cols 1)) * (C + u (rows 1) * v (cols 0)) =
        C * (u (rows 1) - u (rows 0)) * (v (cols 1) - v (cols 0)) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg hC (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)
  | k + 3 =>
    have h := det_rank_two_eq_zero (by omega : 3 ≤ k + 3) C (fun i => u (rows i)) (fun j => v (cols j))
    exact le_of_eq h.symm

private lemma plus_neg_right (a : ℤ → ℝ) (i j : ℤ) : plus a i (-j) = plus a i j := by
  unfold plus
  have h1 : i + -j = i - j := by ring
  have h2 : i - -j = i + j := by ring
  rw [h1, h2, add_comm]

private lemma plus_rank_one {a : ℤ → ℝ} (hTN : TN (plus a)) (i₁ i₂ j₁ j₂ : ℤ) :
    plus a i₁ j₁ * plus a i₂ j₂ = plus a i₁ j₂ * plus a i₂ j₁ := by
  have hlt : ∀ u₁ u₂ v₁ v₂ : ℤ, u₁ < u₂ → v₁ < v₂ →
      plus a u₁ v₁ * plus a u₂ v₂ = plus a u₁ v₂ * plus a u₂ v₁ := by
    intro u₁ u₂ v₁ v₂ hu hv
    have h1 := TN_two hTN hu hv
    have h2 := TN_two hTN hu (show -v₂ < -v₁ by omega)
    rw [plus_neg_right, plus_neg_right, plus_neg_right, plus_neg_right] at h2
    linarith
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact hlt i₁ i₂ j₁ j₂ hi hj
    · ring
    · exact (hlt i₁ i₂ j₂ j₁ hi hj).symm
  · ring
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · have h := hlt i₂ i₁ j₁ j₂ hi hj
      linarith
    · ring
    · have h := hlt i₂ i₁ j₂ j₁ hi hj
      linarith

private lemma hasSum_exp_pair (r A B z : ℝ) (hrz : |r * z| < 1) (hrz' : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => (A * r ^ (n : ℤ) + B * r ^ (-(n : ℤ))) * z ^ n)
      (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have h1 : HasSum (fun n : ℕ => A * (r * z) ^ n) (A / (1 - r * z)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_abs_lt_one hrz).mul_left A
  have h2 : HasSum (fun n : ℕ => B * (r⁻¹ * z) ^ n) (B / (1 - r⁻¹ * z)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_abs_lt_one hrz').mul_left B
  have heq : (fun n : ℕ => (A * r ^ (n : ℤ) + B * r ^ (-(n : ℤ))) * z ^ n) =
      (fun n : ℕ => A * (r * z) ^ n + B * (r⁻¹ * z) ^ n) := by
    funext n
    rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, mul_pow, mul_pow]
    ring
  rw [heq]
  exact h1.add h2

private lemma part1_mpr (a : ℤ → ℝ)
    (h : ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z))) :
    TN (plus a) := by
  rcases h with ⟨r, A, B, hr1, hA, hB, ha, _⟩
  have hr0 : 0 < r := by linarith
  have hfac : plus a = fun i j => (A * r ^ i + B * r ^ (-i)) * (r ^ j + r ^ (-j)) := by
    funext i j
    simp only [plus, ha]
    have h1 : r ^ (i + j) = r ^ i * r ^ j := zpow_add₀ hr0.ne' i j
    have h2 : r ^ (i - j) = r ^ i * r ^ (-j) := by rw [sub_eq_add_neg, zpow_add₀ hr0.ne']
    have h3 : r ^ (-(i + j)) = r ^ (-i) * r ^ (-j) := by rw [neg_add, zpow_add₀ hr0.ne']
    have h4 : r ^ (-(i - j)) = r ^ (-i) * r ^ j := by
      rw [show -(i - j) = -i + j by ring, zpow_add₀ hr0.ne']
    rw [h1, h2, h3, h4]; ring
  rw [hfac]
  exact TN_rank_one _ _
    (fun i => add_nonneg (mul_nonneg hA (zpow_nonneg hr0.le _)) (mul_nonneg hB (zpow_nonneg hr0.le _)))
    (fun j => add_nonneg (zpow_nonneg hr0.le _) (zpow_nonneg hr0.le _))

private lemma part1_mp_gt2 (a : ℤ → ℝ) (c : ℝ) (ha_nn : ∀ i : ℤ, 0 ≤ a i)
    (hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = c * a i) (hc_gt2 : 2 < c) :
    ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
        have hdisc : 0 < c ^ 2 - 4 := by nlinarith
        set r : ℝ := (c + Real.sqrt (c ^ 2 - 4)) / 2
        have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
        have hr_gt1 : 1 < r := by dsimp only [r]; linarith
        have hr_pos : 0 < r := by linarith
        have hr_quad : r ^ 2 - c * r + 1 = 0 := by
          dsimp only [r]
          have hsq : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt hdisc.le
          nlinarith
        have hr_sum : r + r⁻¹ = c := by
          field_simp [hr_pos.ne']
          linarith
        have hdiff_pos : 0 < r - r⁻¹ := by
          have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
          linarith
        set A : ℝ := (a 1 - r⁻¹ * a 0) / (r - r⁻¹)
        set B : ℝ := (r * a 0 - a 1) / (r - r⁻¹)
        have h0_eq : A + B = a 0 := by
          have h0 : A + B = ((a 1 - r⁻¹ * a 0) + (r * a 0 - a 1)) / (r - r⁻¹) := by
            dsimp only [A, B]; ring
          rw [h0, div_eq_iff hdiff_pos.ne']
          ring
        have h1_eq : A * r + B * r⁻¹ = a 1 := by
          have h1 : A * r + B * r⁻¹ = ((a 1 - r⁻¹ * a 0) * r + (r * a 0 - a 1) * r⁻¹) / (r - r⁻¹) := by
            dsimp only [A, B]; ring
          rw [h1, div_eq_iff hdiff_pos.ne']
          ring
        have hpos_form : ∀ n : ℕ, a (n : ℤ) = A * r ^ (n : ℤ) + B * r ^ (-(n : ℤ)) := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            match n with
            | 0 => simp [h0_eq]
            | 1 => simp [h1_eq]
            | m + 2 =>
              have h1 := ih (m + 1) (by omega)
              have h0 := ih m (by omega)
              have hr := hrec (m + 1 : ℕ)
              have hA : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
              have hB : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
              rw [hA, hB] at hr
              have hrm2 : r ^ ((m + 2 : ℕ) : ℤ) = r ^ (m : ℤ) * r ^ 2 := by
                rw [zpow_natCast, zpow_natCast, pow_add]
              have hrm1 : r ^ ((m + 1 : ℕ) : ℤ) = r ^ (m : ℤ) * r := by
                rw [zpow_natCast, zpow_natCast, pow_succ]
              have hrn2 : r ^ (-((m + 2 : ℕ) : ℤ)) = r ^ (-(m : ℤ)) * (r⁻¹) ^ 2 := by
                rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, pow_add]
              have hrn1 : r ^ (-((m + 1 : ℕ) : ℤ)) = r ^ (-(m : ℤ)) * r⁻¹ := by
                rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, pow_succ]
              have hinv_quad : (r⁻¹) ^ 2 - c * r⁻¹ + 1 = 0 := by
                have := hr_sum
                field_simp [hr_pos.ne'] at this ⊢
                nlinarith
              rw [hrm2, hrn2]
              rw [hrm1, hrn1] at h1
              calc
                a ((m + 2 : ℕ) : ℤ) = c * a ((m + 1 : ℕ) : ℤ) - a (m : ℤ) := by linarith
                _ = c * (A * (r ^ (m : ℤ) * r) + B * (r ^ (-(m : ℤ)) * r⁻¹)) -
                    (A * r ^ (m : ℤ) + B * r ^ (-(m : ℤ))) := by rw [h1, h0]
                _ = A * (r ^ (m : ℤ) * (c * r - 1)) + B * (r ^ (-(m : ℤ)) * (c * r⁻¹ - 1)) := by ring
                _ = A * (r ^ (m : ℤ) * r ^ 2) + B * (r ^ (-(m : ℤ)) * r⁻¹ ^ 2) := by
                    rw [show c * r - 1 = r ^ 2 by linarith, show c * r⁻¹ - 1 = r⁻¹ ^ 2 by linarith]
        have hneg_form : ∀ n : ℕ, a (-(n : ℤ)) = A * r ^ (-(n : ℤ)) + B * r ^ (n : ℤ) := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            match n with
            | 0 => simp [h0_eq]
            | 1 =>
              have hr := hrec 0
              simp only [zero_add, zero_sub] at hr
              have hrm : A * r⁻¹ + B * r = c * (A + B) - (A * r + B * r⁻¹) := by
                rw [← hr_sum]; ring
              rw [h0_eq, h1_eq] at hrm
              simp only [Nat.cast_one, zpow_neg, zpow_one]
              linarith
            | m + 2 =>
              have h1 := ih (m + 1) (by omega)
              have h0 := ih m (by omega)
              have hr := hrec (-(m + 1 : ℕ))
              have hA : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
              have hB : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by omega
              rw [hA, hB] at hr
              have hrm2 : r ^ ((m + 2 : ℕ) : ℤ) = r ^ (m : ℤ) * r ^ 2 := by
                rw [zpow_natCast, zpow_natCast, pow_add]
              have hrm1 : r ^ ((m + 1 : ℕ) : ℤ) = r ^ (m : ℤ) * r := by
                rw [zpow_natCast, zpow_natCast, pow_succ]
              have hrn2 : r ^ (-((m + 2 : ℕ) : ℤ)) = r ^ (-(m : ℤ)) * (r⁻¹) ^ 2 := by
                rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, pow_add]
              have hrn1 : r ^ (-((m + 1 : ℕ) : ℤ)) = r ^ (-(m : ℤ)) * r⁻¹ := by
                rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, pow_succ]
              have hinv_quad : (r⁻¹) ^ 2 - c * r⁻¹ + 1 = 0 := by
                have := hr_sum
                field_simp [hr_pos.ne'] at this ⊢
                nlinarith
              rw [hrm2, hrn2]
              rw [hrm1, hrn1] at h1
              calc
                a (-((m + 2 : ℕ) : ℤ)) = c * a (-((m + 1 : ℕ) : ℤ)) - a (-(m : ℤ)) := by linarith
                _ = c * (A * (r ^ (-(m : ℤ)) * r⁻¹) + B * (r ^ (m : ℤ) * r)) -
                    (A * r ^ (-(m : ℤ)) + B * r ^ (m : ℤ)) := by rw [h1, h0]
                _ = A * (r ^ (-(m : ℤ)) * (c * r⁻¹ - 1)) + B * (r ^ (m : ℤ) * (c * r - 1)) := by ring
                _ = A * (r ^ (-(m : ℤ)) * r⁻¹ ^ 2) + B * (r ^ (m : ℤ) * r ^ 2) := by
                    rw [show c * r - 1 = r ^ 2 by linarith, show c * r⁻¹ - 1 = r⁻¹ ^ 2 by linarith]
        have hall_form : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
          intro i
          cases i with
          | ofNat n => exact hpos_form n
          | negSucc n =>
            have h := hneg_form (n + 1)
            have hi : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
            rw [hi, neg_neg]
            exact h
        have hA_nn : 0 ≤ A := by
          by_contra hlt
          push Not at hlt
          obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually_gt_atTop ((|B| + 1) / (-A))).exists
          have h1 : |B| + 1 < r ^ n * (-A) := (div_lt_iff₀ (by linarith)).mp hn
          have h2 := ha_nn (n : ℤ)
          rw [hall_form (n : ℤ), zpow_natCast, zpow_neg, zpow_natCast] at h2
          have hinv_le : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr_gt1.le)
          have hB_le : B * (r ^ n)⁻¹ ≤ |B| := by
            calc B * (r ^ n)⁻¹ ≤ |B| * (r ^ n)⁻¹ :=
                  mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
              _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg B)
              _ = |B| := mul_one _
          linarith
        have hB_nn : 0 ≤ B := by
          by_contra hlt
          push Not at hlt
          obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually_gt_atTop ((|A| + 1) / (-B))).exists
          have h1 : |A| + 1 < r ^ n * (-B) := (div_lt_iff₀ (by linarith)).mp hn
          have h2 := ha_nn (-(n : ℤ))
          rw [hall_form (-(n : ℤ)), neg_neg, zpow_neg, zpow_natCast] at h2
          have hinv_le : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr_gt1.le)
          have hA_le : A * (r ^ n)⁻¹ ≤ |A| := by
            calc A * (r ^ n)⁻¹ ≤ |A| * (r ^ n)⁻¹ :=
                  mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
              _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg A)
              _ = |A| := mul_one _
          linarith
        refine ⟨r, A, B, hr_gt1.le, hA_nn, hB_nn, hall_form, ?_⟩
        intro z hrz hrz'
        have hsum := hasSum_exp_pair r A B z hrz hrz'
        have hfun : (fun n : ℕ => a (n : ℤ) * z ^ n) =
            (fun n : ℕ => (A * r ^ (n : ℤ) + B * r ^ (-(n : ℤ))) * z ^ n) :=
          funext fun n => by rw [hall_form]
        rw [hfun]
        exact hsum

private lemma part1_mp (a : ℤ → ℝ) (hTN : TN (plus a)) :
    ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
    have ha_nn : ∀ i : ℤ, 0 ≤ a i := by
      intro i
      have h := TN_one hTN i 0
      simp only [plus, add_zero, sub_zero] at h
      linarith
    by_cases hall0 : ∀ i : ℤ, a i = 0
    · refine ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, fun i => by simp [hall0 i], ?_⟩
      intro z _ _
      simp [hall0, hasSum_zero]
    · push Not at hall0
      obtain ⟨i₀, hi₀⟩ := hall0
      have hi₀_pos : 0 < a i₀ := lt_of_le_of_ne (ha_nn i₀) (Ne.symm hi₀)
      set c : ℝ := (a (i₀ + 1) + a (i₀ - 1)) / a i₀
      have hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = c * a i := by
        intro i
        have hr1 := plus_rank_one hTN i i₀ 1 0
        simp only [plus, add_zero, sub_zero] at hr1
        dsimp only [c]
        have h2 : 2 * a i₀ ≠ 0 := by linarith
        field_simp [hi₀_pos.ne']
        linarith
      have hc_nn : 0 ≤ c := div_nonneg (add_nonneg (ha_nn _) (ha_nn _)) hi₀_pos.le
      have hc_ge2 : 2 ≤ c := by
        by_contra hlt2
        push Not at hlt2
        have hc2_lo : 0 ≤ c / 2 := by linarith
        have hc2_hi : c / 2 < 1 := by linarith
        set θ := Real.arccos (c / 2)
        have hcosθ : Real.cos θ = c / 2 := Real.cos_arccos (by linarith) (by linarith)
        have hθ_pos : 0 < θ := by
          rw [Real.arccos_pos]
          exact hc2_hi
        have hθ_le : θ ≤ Real.pi / 2 := by
          have : Real.arccos (c / 2) ≤ Real.arccos 0 := Real.arccos_le_arccos hc2_lo
          rwa [Real.arccos_zero] at this
        have hcheb : ∀ k : ℕ, a (i₀ + k) + a (i₀ - k) = 2 * Real.cos ((k : ℝ) * θ) * a i₀ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            match k with
            | 0 => simp; ring
            | 1 =>
              simp only [Nat.cast_one, one_mul, hcosθ]
              have h1 := hrec i₀
              linarith
            | m + 2 =>
              have ihm := ih m (by omega)
              have ihm1 := ih (m + 1) (by omega)
              have hr1 := hrec (i₀ + (m + 1 : ℕ))
              have hr2 := hrec (i₀ - (m + 1 : ℕ))
              have hidx1 : i₀ + (m + 1 : ℕ) + 1 = i₀ + ((m + 2 : ℕ) : ℤ) := by omega
              have hidx2 : i₀ + (m + 1 : ℕ) - 1 = i₀ + (m : ℤ) := by omega
              have hidx3 : i₀ - (m + 1 : ℕ) + 1 = i₀ - (m : ℤ) := by omega
              have hidx4 : i₀ - (m + 1 : ℕ) - 1 = i₀ - ((m + 2 : ℕ) : ℤ) := by omega
              rw [hidx1, hidx2] at hr1
              rw [hidx3, hidx4] at hr2
              have htrig : Real.cos (((m + 2 : ℕ) : ℝ) * θ) + Real.cos ((m : ℝ) * θ) =
                  2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
                have hA : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
                have hB : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
                rw [hA, hB, Real.cos_add, Real.cos_sub]
                ring
              have hc2 : c = 2 * Real.cos θ := by linarith
              calc
                a (i₀ + ((m + 2 : ℕ) : ℤ)) + a (i₀ - ((m + 2 : ℕ) : ℤ))
                  = (a (i₀ + ((m + 2 : ℕ) : ℤ)) + a (i₀ + (m : ℤ))) +
                    (a (i₀ - (m : ℤ)) + a (i₀ - ((m + 2 : ℕ) : ℤ))) -
                    (a (i₀ + (m : ℤ)) + a (i₀ - (m : ℤ))) := by ring
                _ = c * a (i₀ + (m + 1 : ℕ)) + c * a (i₀ - (m + 1 : ℕ)) -
                    2 * Real.cos ((m : ℝ) * θ) * a i₀ := by rw [hr1, hr2, ihm]
                _ = c * (a (i₀ + (m + 1 : ℕ)) + a (i₀ - (m + 1 : ℕ))) -
                    2 * Real.cos ((m : ℝ) * θ) * a i₀ := by ring
                _ = 2 * Real.cos θ * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * a i₀) -
                    2 * Real.cos ((m : ℝ) * θ) * a i₀ := by rw [ihm1, hc2]
                _ = 2 * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
                    Real.cos ((m : ℝ) * θ)) * a i₀ := by ring
                _ = 2 * Real.cos (((m + 2 : ℕ) : ℝ) * θ) * a i₀ := by
                    linear_combination -2 * a i₀ * htrig
        let k : ℕ := Nat.floor (Real.pi / (2 * θ)) + 1
        have hk_gt : Real.pi / (2 * θ) < (k : ℝ) := by
          simpa [k] using Nat.lt_floor_add_one (Real.pi / (2 * θ))
        have hk_le : ((Nat.floor (Real.pi / (2 * θ)) : ℕ) : ℝ) ≤ Real.pi / (2 * θ) :=
          Nat.floor_le (by positivity)
        have hlo : Real.pi / 2 < (k : ℝ) * θ := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * θ)).mp hk_gt
          linarith
        have hhi : (k : ℝ) * θ ≤ Real.pi := by
          have h1 : ((Nat.floor (Real.pi / (2 * θ)) : ℕ) : ℝ) * (2 * θ) ≤ Real.pi :=
            (le_div_iff₀ (by positivity : 0 < 2 * θ)).mp hk_le
          have hk_eq : (k : ℝ) = ((Nat.floor (Real.pi / (2 * θ)) : ℕ) : ℝ) + 1 := by
            simp [k]
          rw [hk_eq]
          linarith
        have hcos_neg : Real.cos ((k : ℝ) * θ) < 0 := by
          have hsin : Real.cos ((k : ℝ) * θ) = -Real.sin ((k : ℝ) * θ - Real.pi / 2) := by
            have := Real.sin_sub_pi_div_two ((k : ℝ) * θ)
            linarith
          rw [hsin]
          have hpos : 0 < Real.sin ((k : ℝ) * θ - Real.pi / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          linarith
        have hneg : a (i₀ + k) + a (i₀ - k) < 0 := by
          rw [hcheb k]
          nlinarith
        linarith [ha_nn (i₀ + k), ha_nn (i₀ - k)]
      rcases eq_or_lt_of_le hc_ge2 with hc2 | hc_gt2
      · -- c = 2: a is affine on ℤ and ≥ 0, hence constant!
        set d : ℝ := a 1 - a 0
        have hstep : ∀ i : ℤ, a (i + 1) - a i = a i - a (i - 1) := by
          intro i; have := hrec i; rw [← hc2] at this; linarith
        have hpos_ind : ∀ n : ℕ, a (n : ℤ) = a 0 + d * (n : ℝ) := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            match n with
            | 0 => simp
            | 1 => simp [d]
            | m + 2 =>
              have h1 := ih (m + 1) (by omega)
              have h0 := ih m (by omega)
              have hs := hstep (m + 1 : ℕ)
              have hA : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
              have hB : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
              rw [hA, hB] at hs
              push_cast at hs h1 ⊢
              linarith
        have hneg_ind : ∀ n : ℕ, a (-(n : ℤ)) = a 0 - d * (n : ℝ) := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            match n with
            | 0 => simp
            | 1 =>
              have hs := hstep 0
              simp only [zero_add, zero_sub] at hs
              simp only [Nat.cast_one, mul_one, d]
              linarith
            | m + 2 =>
              have h1 := ih (m + 1) (by omega)
              have h0 := ih m (by omega)
              have hs := hstep (-(m + 1 : ℕ))
              have hA : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
              have hB : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by omega
              rw [hA, hB] at hs
              push_cast at hs h1 ⊢
              linarith
        have hd0 : d = 0 := by
          rcases lt_trichotomy d 0 with hd | hd | hd
          · obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / (-d))
            have hlt : a 0 < (n : ℝ) * (-d) := (div_lt_iff₀ (by linarith)).mp hn
            have hge := ha_nn (n : ℤ)
            rw [hpos_ind n] at hge
            linarith
          · exact hd
          · obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / d)
            have hlt : a 0 < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
            have hge := ha_nn (-(n : ℤ))
            rw [hneg_ind n] at hge
            linarith
        have ha_const : ∀ i : ℤ, a i = a 0 := by
          intro i
          cases i with
          | ofNat n =>
            simpa [hd0] using hpos_ind n
          | negSucc n =>
            have h := hneg_ind (n + 1)
            have : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := by omega
            rw [this, h, hd0]; ring
        refine ⟨1, a 0, 0, le_rfl, ha_nn 0, le_rfl, fun i => by simp [ha_const i], ?_⟩
        intro z hrz hrz'
        have hsum := hasSum_exp_pair 1 (a 0) 0 z hrz hrz'
        simpa [ha_const] using hsum
      · exact part1_mp_gt2 a c ha_nn hrec hc_gt2

private lemma part1 (a : ℤ → ℝ) :
    TN (plus a) ↔ ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) :=
  ⟨part1_mp a, part1_mpr a⟩

private lemma periodic_two_eq {a : ℤ → ℝ} (hper : ∀ i : ℤ, a (i + 2) = a i) (i : ℤ) (k : ℤ) :
    a (i + 2 * k) = a i := by
  have hpos : ∀ m : ℕ, ∀ x : ℤ, a (x + 2 * (m : ℤ)) = a x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have : x + 2 * ((m + 1 : ℕ) : ℤ) = (x + 2 * (m : ℤ)) + 2 := by omega
      rw [this, hper, ih]
  cases k with
  | ofNat m => exact hpos m i
  | negSucc m =>
    have h := hpos (m + 1) (i + 2 * Int.negSucc m)
    have heq : i + 2 * Int.negSucc m + 2 * ((m + 1 : ℕ) : ℤ) = i := by omega
    rw [heq] at h
    exact h.symm

private lemma part2 (a : ℤ → ℝ) :
    TN (minus a) ↔ (∀ i : ℤ, a (i + 2) = a i) ∧
      ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  constructor
  · intro hTN
    have hzero : ∀ i j : ℤ, minus a i j = 0 := by
      intro i j
      have h1 := TN_one hTN i j
      have h2 := TN_one hTN i (-j)
      simp only [minus] at h1 h2 ⊢
      have hA : i + -j = i - j := by ring
      have hB : i - -j = i + j := by ring
      rw [hA, hB] at h2
      linarith
    have hper : ∀ i : ℤ, a (i + 2) = a i := by
      intro i
      have h := hzero (i + 1) 1
      simp only [minus] at h
      have h1 : i + 1 + 1 = i + 2 := by omega
      have h2 : i + 1 - 1 = i := by omega
      rw [h1, h2] at h
      linarith
    refine ⟨hper, ?_⟩
    intro z hz
    have hz2 : |z ^ 2| < 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg z]
    have hden : 1 - z ^ 2 ≠ 0 := by
      have : z ^ 2 < 1 := lt_of_le_of_lt (le_abs_self _) hz2
      linarith
    have heven : ∀ k : ℕ, a ((2 * k : ℕ) : ℤ) = a 0 := by
      intro k
      have := periodic_two_eq hper 0 k
      simpa using this
    have hodd : ∀ k : ℕ, a ((2 * k + 1 : ℕ) : ℤ) = a 1 := by
      intro k
      have := periodic_two_eq hper 1 k
      have hidx : (1 : ℤ) + 2 * (k : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by omega
      rwa [hidx] at this
    have hsum_even : ∀ k : ℕ,
        ∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n =
        (a 0 + a 1 * z) * ((1 - (z ^ 2) ^ k) / (1 - z ^ 2)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih, heven m, hodd m]
        have hpow1 : z ^ (2 * m) = (z ^ 2) ^ m := by rw [pow_mul]
        have hpow2 : z ^ (2 * m + 1) = (z ^ 2) ^ m * z := by rw [pow_succ, pow_mul]
        rw [hpow1, hpow2, pow_succ]
        field_simp [hden]
        ring
    have hsable : Summable (fun n : ℕ => a (n : ℤ) * z ^ n) := by
      let M : ℝ := max |a 0| |a 1|
      have hbound : Summable (fun n : ℕ => M * |z| ^ n) :=
        (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left M
      apply Summable.of_norm_bounded (g := fun n : ℕ => M * |z| ^ n) hbound
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : k + k = 2 * k := by omega
        rw [this, heven k]
        exact le_max_left _ _
      · rw [hodd k]
        exact le_max_right _ _
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsable.norm]
    have hpow0 : Tendsto (fun k : ℕ => (z ^ 2) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hz2
    have hlim_even : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n) atTop
        (nhds ((a 0 + a 1 * z) / (1 - z ^ 2))) := by
      simp_rw [hsum_even]
      have hlim : Tendsto (fun k : ℕ => (a 0 + a 1 * z) * ((1 - (z ^ 2) ^ k) / (1 - z ^ 2))) atTop
          (nhds ((a 0 + a 1 * z) * ((1 - 0) / (1 - z ^ 2)))) :=
        ((tendsto_const_nhds.sub hpow0).div_const _).const_mul _
      simpa [div_eq_mul_inv] using hlim
    have hlim_z : Tendsto (fun n : ℕ => a (n : ℤ) * z ^ n) atTop (nhds 0) :=
      hsable.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim_even hlim_z ⊢
    intro ε hε
    obtain ⟨K1, hK1⟩ := hlim_even (ε / 2) (by linarith)
    obtain ⟨K2, hK2⟩ := hlim_z (ε / 2) (by linarith)
    refine ⟨max (2 * K1) (K2 + 1), fun N hN => ?_⟩
    have hN1 : 2 * K1 ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : K2 + 1 ≤ N := le_trans (le_max_right _ _) hN
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hN2k : N = 2 * k := by omega
      rw [hN2k]
      have hk1 : K1 ≤ k := by omega
      exact lt_trans (hK1 k hk1) (by linarith)
    · rw [hk, Finset.sum_range_succ]
      have hk1 : K1 ≤ k := by omega
      have h2k : K2 ≤ 2 * k := by omega
      have h1 := hK1 k hk1
      have h2 := hK2 (2 * k) h2k
      rw [Real.dist_eq] at h1 h2 ⊢
      simp only [sub_zero] at h2
      have htri : |∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n + a ((2 * k : ℕ) : ℤ) * z ^ (2 * k) -
          (a 0 + a 1 * z) / (1 - z ^ 2)| ≤
          |∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n - (a 0 + a 1 * z) / (1 - z ^ 2)| +
          |a ((2 * k : ℕ) : ℤ) * z ^ (2 * k)| := by
        have : ∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n + a ((2 * k : ℕ) : ℤ) * z ^ (2 * k) -
            (a 0 + a 1 * z) / (1 - z ^ 2) =
            (∑ n ∈ Finset.range (2 * k), a (n : ℤ) * z ^ n - (a 0 + a 1 * z) / (1 - z ^ 2)) +
            a ((2 * k : ℕ) : ℤ) * z ^ (2 * k) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
  · rintro ⟨hper, _⟩
    have hzero : minus a = fun _ _ => 0 := by
      funext i j
      simp only [minus]
      have h := periodic_two_eq hper (i - j) j
      have hidx : i - j + 2 * j = i + j := by omega
      rw [hidx] at h
      linarith
    rw [hzero]
    simpa using TN_rank_one (fun _ : ℤ => (0 : ℝ)) (fun _ : ℤ => (0 : ℝ))
      (fun _ => le_rfl) (fun _ => le_rfl)

private lemma not_summable_of_inf_ge {f : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (hinf : ∀ N : ℕ, ∃ i : ℤ, N ≤ i.natAbs ∧ c ≤ f i) : ¬ Summable f := by
  intro hs
  have h0 : Tendsto f cofinite (nhds 0) := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h0
  have hev := h0 c hc
  rw [Filter.eventually_cofinite] at hev
  have hfin : {i : ℤ | ¬ dist (f i) 0 < c}.Finite := hev
  have hbdd : ∃ N : ℕ, ∀ i ∈ {i : ℤ | ¬ dist (f i) 0 < c}, i.natAbs < N := by
    let s := hfin.toFinset
    refine ⟨(s.sup Int.natAbs) + 1, fun i hi => ?_⟩
    have hmem : i ∈ s := hfin.mem_toFinset.mpr hi
    have hle : i.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hmem
    omega
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨i, hiN, hic⟩ := hinf N
  have hmem : i ∈ {j : ℤ | ¬ dist (f j) 0 < c} := by
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt]
    exact le_trans hic (le_abs_self _)
  exact absurd (hN i hmem) (not_lt.mpr hiN)

private lemma part3 (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0)
    (hTN : TN (hankel a) ∨ TN (plus a) ∨ TN (minus a)) (z : ℝ) (hz : 0 < z) :
    ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  rcases hTN with hH | hP | hM
  · -- TN (hankel a): b i = a i * z ^ i is nonneg and log-convex
    have ha_nn : ∀ i : ℤ, 0 ≤ a i := by
      intro i
      have h := TN_one hH i 0
      simpa [hankel] using h
    have hlogconv : ∀ i : ℤ, a i ^ 2 ≤ a (i - 1) * a (i + 1) := by
      intro i
      have h := TN_two hH (show (0 : ℤ) < 1 by omega) (show i - 1 < i by omega)
      simp only [hankel, zero_add] at h
      have h1 : 1 + (i - 1) = i := by omega
      have h2 : 1 + i = i + 1 := by omega
      rw [h1, h2] at h
      nlinarith
    let b : ℤ → ℝ := fun i => a i * z ^ i
    have hb_eq : (fun i : ℤ => |a i| * z ^ i) = b := by
      funext i; simp [b, abs_of_nonneg (ha_nn i)]
    rw [hb_eq]
    have hb_nn : ∀ i : ℤ, 0 ≤ b i := fun i => mul_nonneg (ha_nn i) (zpow_nonneg hz.le _)
    have hb_lc : ∀ i : ℤ, b i ^ 2 ≤ b (i - 1) * b (i + 1) := by
      intro i
      have h1 : b i ^ 2 = a i ^ 2 * z ^ (2 * i) := by
        dsimp only [b]
        rw [mul_pow, ← zpow_natCast (z ^ i) 2, ← zpow_mul]
        congr 2; push_cast; ring
      have h2 : b (i - 1) * b (i + 1) = (a (i - 1) * a (i + 1)) * z ^ (2 * i) := by
        dsimp only [b]
        have hmul : z ^ (i - 1) * z ^ (i + 1) = z ^ (2 * i) := by
          rw [← zpow_add₀ hz.ne']; congr 1; omega
        calc a (i - 1) * z ^ (i - 1) * (a (i + 1) * z ^ (i + 1))
            = (a (i - 1) * a (i + 1)) * (z ^ (i - 1) * z ^ (i + 1)) := by ring
          _ = (a (i - 1) * a (i + 1)) * z ^ (2 * i) := by rw [hmul]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (hlogconv i) (zpow_nonneg hz.le _)
    obtain ⟨i₀, hi₀⟩ := hne
    have hb0 : 0 < b i₀ := mul_pos (lt_of_le_of_ne (ha_nn i₀) (Ne.symm hi₀)) (zpow_pos hz _)
    by_cases hdir : b i₀ ≤ b (i₀ + 1)
    · have hright : ∀ k : ℕ, b i₀ ≤ b (i₀ + k) ∧ b (i₀ + k) ≤ b (i₀ + k + 1) := by
        intro k
        induction k with
        | zero => simpa using hdir
        | succ m ih =>
          have hidx1 : i₀ + ((m + 1 : ℕ) : ℤ) = i₀ + (m : ℤ) + 1 := by omega
          have hidx2 : i₀ + ((m + 1 : ℕ) : ℤ) - 1 = i₀ + (m : ℤ) := by omega
          have hge : b i₀ ≤ b (i₀ + ((m + 1 : ℕ) : ℤ)) := by
            rw [hidx1]; exact le_trans ih.1 ih.2
          refine ⟨hge, ?_⟩
          have hlc := hb_lc (i₀ + ((m + 1 : ℕ) : ℤ))
          rw [hidx2] at hlc
          have hbm : b (i₀ + (m : ℤ)) ≤ b (i₀ + ((m + 1 : ℕ) : ℤ)) := by
            rw [hidx1]; exact ih.2
          have hpos : 0 < b (i₀ + ((m + 1 : ℕ) : ℤ)) := lt_of_lt_of_le hb0 hge
          have hpos_prev : 0 < b (i₀ + (m : ℤ)) := lt_of_lt_of_le hb0 ih.1
          nlinarith
      apply not_summable_of_inf_ge hb0
      intro N
      refine ⟨i₀ + (N + i₀.natAbs : ℕ), ?_, (hright (N + i₀.natAbs)).1⟩
      omega
    · push Not at hdir
      have hleft0 : b i₀ ≤ b (i₀ - 1) := by
        have hlc := hb_lc i₀
        have hbm : b (i₀ + 1) < b i₀ := hdir
        nlinarith [hb_nn (i₀ - 1), hb_nn (i₀ + 1)]
      have hleft : ∀ k : ℕ, b i₀ ≤ b (i₀ - k) ∧ b (i₀ - k) ≤ b (i₀ - k - 1) := by
        intro k
        induction k with
        | zero => simpa using hleft0
        | succ m ih =>
          have hidx1 : i₀ - ((m + 1 : ℕ) : ℤ) = i₀ - (m : ℤ) - 1 := by omega
          have hidx2 : i₀ - ((m + 1 : ℕ) : ℤ) + 1 = i₀ - (m : ℤ) := by omega
          have hge : b i₀ ≤ b (i₀ - ((m + 1 : ℕ) : ℤ)) := by
            rw [hidx1]; exact le_trans ih.1 ih.2
          refine ⟨hge, ?_⟩
          have hlc := hb_lc (i₀ - ((m + 1 : ℕ) : ℤ))
          rw [hidx2] at hlc
          have hbm : b (i₀ - (m : ℤ)) ≤ b (i₀ - ((m + 1 : ℕ) : ℤ)) := by
            rw [hidx1]; exact ih.2
          have hpos : 0 < b (i₀ - ((m + 1 : ℕ) : ℤ)) := lt_of_lt_of_le hb0 hge
          nlinarith
      apply not_summable_of_inf_ge hb0
      intro N
      refine ⟨i₀ - (N + i₀.natAbs : ℕ), ?_, (hleft (N + i₀.natAbs)).1⟩
      omega
  · -- TN (plus a): a i = A r^i + B r^(-i) with A > 0 or B > 0
    obtain ⟨r, A, B, hr1, hA, hB, ha, _⟩ := (part1 a).mp hP
    have hr0 : 0 < r := by linarith
    have hAB : 0 < A ∨ 0 < B := by
      obtain ⟨i₀, hi₀⟩ := hne
      by_contra h
      push Not at h
      have hA0 : A = 0 := le_antisymm h.1 hA
      have hB0 : B = 0 := le_antisymm h.2 hB
      exact hi₀ (by simp [ha i₀, hA0, hB0])
    rcases hAB with hApos | hBpos
    · apply not_summable_of_inf_ge hApos
      intro N
      by_cases hrz : 1 ≤ r * z
      · refine ⟨(N : ℤ), by simp, ?_⟩
        have ha_nn : 0 ≤ a (N : ℤ) := by
          rw [ha]; positivity
        rw [abs_of_nonneg ha_nn, ha]
        have h1 : A * (r * z) ^ N ≤ (A * r ^ (N : ℤ) + B * r ^ (-(N : ℤ))) * z ^ (N : ℤ) := by
          rw [zpow_natCast, zpow_natCast, mul_pow]
          have hBterm : 0 ≤ B * r ^ (-(N : ℤ)) * z ^ N := by positivity
          linarith
        have h2 : A ≤ A * (r * z) ^ N := by
          nlinarith [one_le_pow₀ (n := N) hrz]
        linarith
      · push Not at hrz
        have hrz_inv : 1 ≤ (r * z)⁻¹ := (one_le_inv₀ (by positivity)).mpr hrz.le
        refine ⟨-(N : ℤ), by simp, ?_⟩
        have ha_nn : 0 ≤ a (-(N : ℤ)) := by
          rw [ha]; positivity
        rw [abs_of_nonneg ha_nn, ha]
        have h1 : A * ((r * z)⁻¹) ^ N ≤ (A * r ^ (-(N : ℤ)) + B * r ^ (-(-(N : ℤ)))) * z ^ (-(N : ℤ)) := by
          simp only [neg_neg, zpow_neg, zpow_natCast, mul_inv, mul_pow, inv_pow]
          have hBterm : 0 ≤ B * r ^ N * (z ^ N)⁻¹ := by positivity
          linarith
        have h2 : A ≤ A * ((r * z)⁻¹) ^ N := by
          nlinarith [one_le_pow₀ (n := N) hrz_inv]
        linarith
    · apply not_summable_of_inf_ge hBpos
      intro N
      by_cases hrz : 1 ≤ r⁻¹ * z
      · refine ⟨(N : ℤ), by simp, ?_⟩
        have ha_nn : 0 ≤ a (N : ℤ) := by
          rw [ha]; positivity
        rw [abs_of_nonneg ha_nn, ha]
        have h1 : B * (r⁻¹ * z) ^ N ≤ (A * r ^ (N : ℤ) + B * r ^ (-(N : ℤ))) * z ^ (N : ℤ) := by
          simp only [zpow_neg, zpow_natCast, mul_pow, inv_pow]
          have hAterm : 0 ≤ A * r ^ N * z ^ N := by positivity
          linarith
        have h2 : B ≤ B * (r⁻¹ * z) ^ N := by
          nlinarith [one_le_pow₀ (n := N) hrz]
        linarith
      · push Not at hrz
        have hrz_inv : 1 ≤ (r⁻¹ * z)⁻¹ := (one_le_inv₀ (by positivity)).mpr hrz.le
        refine ⟨-(N : ℤ), by simp, ?_⟩
        have ha_nn : 0 ≤ a (-(N : ℤ)) := by
          rw [ha]; positivity
        rw [abs_of_nonneg ha_nn, ha]
        have h1 : B * ((r⁻¹ * z)⁻¹) ^ N ≤ (A * r ^ (-(N : ℤ)) + B * r ^ (-(-(N : ℤ)))) * z ^ (-(N : ℤ)) := by
          simp only [neg_neg, zpow_neg, zpow_natCast, mul_inv, inv_inv, mul_pow, inv_pow]
          have hAterm : 0 ≤ A * (r ^ N)⁻¹ * (z ^ N)⁻¹ := by positivity
          linarith
        have h2 : B ≤ B * ((r⁻¹ * z)⁻¹) ^ N := by
          nlinarith [one_le_pow₀ (n := N) hrz_inv]
        linarith
  · -- TN (minus a): a(i+2) = a i
    obtain ⟨hper, _⟩ := (part2 a).mp hM
    obtain ⟨i₀, hi₀⟩ := hne
    have hc : 0 < |a i₀| * z ^ i₀ := mul_pos (abs_pos.mpr hi₀) (zpow_pos hz _)
    apply not_summable_of_inf_ge hc
    intro N
    by_cases hz1 : 1 ≤ z
    · refine ⟨i₀ + 2 * (N + i₀.natAbs : ℕ), by omega, ?_⟩
      rw [periodic_two_eq hper i₀ (N + i₀.natAbs : ℕ), zpow_add₀ hz.ne']
      have hpow : 1 ≤ z ^ (2 * ((N + i₀.natAbs : ℕ) : ℤ)) := by
        have : (2 * ((N + i₀.natAbs : ℕ) : ℤ)) = ((2 * (N + i₀.natAbs) : ℕ) : ℤ) := by omega
        rw [this, zpow_natCast]
        exact one_le_pow₀ hz1
      calc |a i₀| * z ^ i₀ = |a i₀| * z ^ i₀ * 1 := (mul_one _).symm
        _ ≤ |a i₀| * z ^ i₀ * z ^ (2 * ((N + i₀.natAbs : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hpow hc.le
        _ = |a i₀| * (z ^ i₀ * z ^ (2 * ((N + i₀.natAbs : ℕ) : ℤ))) := by ring
    · push Not at hz1
      have hinv : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr hz1.le
      refine ⟨i₀ + 2 * (-((N + i₀.natAbs : ℕ) : ℤ)), by omega, ?_⟩
      rw [periodic_two_eq hper i₀ (-((N + i₀.natAbs : ℕ) : ℤ)), zpow_add₀ hz.ne']
      have hpow : 1 ≤ z ^ (2 * (-((N + i₀.natAbs : ℕ) : ℤ))) := by
        have : 2 * (-((N + i₀.natAbs : ℕ) : ℤ)) = -((2 * (N + i₀.natAbs) : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast, ← inv_pow]
        exact one_le_pow₀ hinv
      calc |a i₀| * z ^ i₀ = |a i₀| * z ^ i₀ * 1 := (mul_one _).symm
        _ ≤ |a i₀| * z ^ i₀ * z ^ (2 * (-((N + i₀.natAbs : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hpow hc.le
        _ = |a i₀| * (z ^ i₀ * z ^ (2 * (-((N + i₀.natAbs : ℕ) : ℤ)))) := by ring

private lemma part4 (c A B r : ℝ) (a : ℤ → ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr0 : 0 < r := by linarith
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  constructor
  · rintro ⟨_, hneg⟩
    have h01 := TN_one hneg 0 1
    simp only [negKernel, minus, Nat.cast_zero, Nat.cast_one, zero_add, zero_sub, ha,
      zpow_one, zpow_neg, neg_neg] at h01
    have hfac : c + A * r + B * r⁻¹ - (c + A * r⁻¹ + B * r) = (A - B) * (r - r⁻¹) := by ring
    rw [hfac] at h01
    have hdiff : 0 < r - r⁻¹ := by linarith
    have : 0 ≤ A - B := nonneg_of_mul_nonneg_left h01 hdiff
    linarith
  · intro hBA
    have hA : 0 ≤ A := le_trans hB hBA
    have hpos_eq : posKernel a = fun i j : ℕ =>
        (2 * c) + (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) + r ^ (-(j : ℤ))) := by
      funext i j
      simp only [posKernel, plus, ha]
      have h1 : r ^ ((i : ℤ) + (j : ℤ)) = r ^ (i : ℤ) * r ^ (j : ℤ) := zpow_add₀ hr0.ne' _ _
      have h2 : r ^ ((i : ℤ) - (j : ℤ)) = r ^ (i : ℤ) * r ^ (-(j : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ hr0.ne']
      have h3 : r ^ (-((i : ℤ) + (j : ℤ))) = r ^ (-(i : ℤ)) * r ^ (-(j : ℤ)) := by rw [neg_add, zpow_add₀ hr0.ne']
      have h4 : r ^ (-((i : ℤ) - (j : ℤ))) = r ^ (-(i : ℤ)) * r ^ (j : ℤ) := by
        rw [show -((i : ℤ) - (j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring, zpow_add₀ hr0.ne']
      rw [h1, h2, h3, h4]; ring
    have hneg_eq : negKernel a = fun i j : ℕ =>
        (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) := by
      funext i j
      simp only [negKernel, minus, ha]
      have h1 : r ^ ((i : ℤ) + (j : ℤ)) = r ^ (i : ℤ) * r ^ (j : ℤ) := zpow_add₀ hr0.ne' _ _
      have h2 : r ^ ((i : ℤ) - (j : ℤ)) = r ^ (i : ℤ) * r ^ (-(j : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ hr0.ne']
      have h3 : r ^ (-((i : ℤ) + (j : ℤ))) = r ^ (-(i : ℤ)) * r ^ (-(j : ℤ)) := by rw [neg_add, zpow_add₀ hr0.ne']
      have h4 : r ^ (-((i : ℤ) - (j : ℤ))) = r ^ (-(i : ℤ)) * r ^ (j : ℤ) := by
        rw [show -((i : ℤ) - (j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring, zpow_add₀ hr0.ne']
      rw [h1, h2, h3, h4]; ring
    have hmono_u : Monotone (fun i : ℕ => A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) := by
      apply monotone_nat_of_le_succ
      intro n
      simp only [zpow_natCast, zpow_neg, pow_succ, mul_inv, ← inv_pow]
      have hrn : (r⁻¹) ^ n * r⁻¹ ≤ r ^ n := by
        have h1 : (r⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) hinv_lt.le
        have h2 : 1 ≤ r ^ n := one_le_pow₀ hr.le
        nlinarith [pow_nonneg (inv_nonneg.mpr hr0.le) n, inv_pos.mpr hr0]
      have hfac : (A * (r ^ n * r) + B * ((r⁻¹) ^ n * r⁻¹)) - (A * r ^ n + B * (r⁻¹) ^ n) =
          (r - 1) * (A * r ^ n - B * ((r⁻¹) ^ n * r⁻¹)) := by
        have : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
        calc (A * (r ^ n * r) + B * ((r⁻¹) ^ n * r⁻¹)) - (A * r ^ n + B * (r⁻¹) ^ n)
            = (r - 1) * (A * r ^ n) - B * (r⁻¹) ^ n * (1 - r⁻¹) := by ring
          _ = (r - 1) * (A * r ^ n) - B * (r⁻¹) ^ n * (r⁻¹ * (r - 1)) := by
              congr 2; linear_combination -this
          _ = (r - 1) * (A * r ^ n - B * ((r⁻¹) ^ n * r⁻¹)) := by ring
      have hsub : 0 ≤ (r - 1) * (A * r ^ n - B * ((r⁻¹) ^ n * r⁻¹)) := by
        apply mul_nonneg (by linarith)
        nlinarith [pow_nonneg hr0.le n, pow_nonneg (inv_nonneg.mpr hr0.le) n]
      linarith
    have hmono_v : Monotone (fun j : ℕ => r ^ (j : ℤ) + r ^ (-(j : ℤ))) := by
      apply monotone_nat_of_le_succ
      intro n
      simp only [zpow_natCast, zpow_neg, pow_succ, mul_inv, ← inv_pow]
      have hrn : (r⁻¹) ^ n * r⁻¹ ≤ r ^ n := by
        have h1 : (r⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) hinv_lt.le
        have h2 : 1 ≤ r ^ n := one_le_pow₀ hr.le
        nlinarith [pow_nonneg (inv_nonneg.mpr hr0.le) n, inv_pos.mpr hr0]
      have hfac : (r ^ n * r + (r⁻¹) ^ n * r⁻¹) - (r ^ n + (r⁻¹) ^ n) =
          (r - 1) * (r ^ n - (r⁻¹) ^ n * r⁻¹) := by
        have : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
        calc (r ^ n * r + (r⁻¹) ^ n * r⁻¹) - (r ^ n + (r⁻¹) ^ n)
            = (r - 1) * r ^ n - (r⁻¹) ^ n * (1 - r⁻¹) := by ring
          _ = (r - 1) * r ^ n - (r⁻¹) ^ n * (r⁻¹ * (r - 1)) := by
              congr 2; linear_combination -this
          _ = (r - 1) * (r ^ n - (r⁻¹) ^ n * r⁻¹) := by ring
      have hsub : 0 ≤ (r - 1) * (r ^ n - (r⁻¹) ^ n * r⁻¹) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    constructor
    · rw [hpos_eq]
      exact TN_const_add_rank_one (2 * c) _ _ (by linarith)
        (fun i => by positivity) (fun j => by positivity) hmono_u hmono_v
    · rw [hneg_eq]
      refine TN_rank_one _ _ ?_ ?_
      · intro i
        simp only [zpow_natCast, zpow_neg, ← inv_pow]
        have h1 : (r⁻¹) ^ i ≤ 1 := pow_le_one₀ (by positivity) hinv_lt.le
        have h2 : 1 ≤ r ^ i := one_le_pow₀ hr.le
        nlinarith
      · intro j
        simp only [zpow_natCast, zpow_neg, ← inv_pow]
        have h1 : (r⁻¹) ^ j ≤ 1 := pow_le_one₀ (by positivity) hinv_lt.le
        have h2 : 1 ≤ r ^ j := one_le_pow₀ hr.le
        linarith

private lemma part5 :
    TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
      ¬ TN (plus exampleSeq) ∧ ¬ TN (minus exampleSeq) := by
  have hex : ∀ i : ℤ, exampleSeq i = 1 + 1 * (2 : ℝ) ^ i + 0 * (2 : ℝ) ^ (-i) := by
    intro i; simp [exampleSeq]
  have h4 := (part4 1 1 0 2 exampleSeq (by norm_num) (by norm_num) (by norm_num) hex).mpr (by norm_num)
  refine ⟨h4.1, h4.2, ?_, ?_⟩
  · intro hTN
    have h2 := TN_two hTN (show (0 : ℤ) < 1 by omega) (show (-1 : ℤ) < 0 by omega)
    simp only [plus, exampleSeq] at h2
    norm_num at h2
  · intro hTN
    have h1 := TN_one hTN 0 (-1)
    simp only [minus, exampleSeq] at h1
    norm_num at h1

end OMA.P_mo_396914

theorem OMA.solution : type_of% @OMA.S_mo_396914.main := by
  exact ⟨OMA.P_mo_396914.part1, OMA.P_mo_396914.part2, OMA.P_mo_396914.part3,
    OMA.P_mo_396914.part4, OMA.P_mo_396914.part5⟩
