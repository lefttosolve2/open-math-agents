import OMAStatements.S_mo_396914
import Mathlib

-- Problem: Positivity of sequences
-- Upstream: formal-conjectures statements/mo-396914.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_396914_Proof

open OMA.S_mo_396914
open OMA.S_mo_396914.HankelMinors
open OMA.S_mo_396914.HankelPlain
open OMA.S_mo_396914.HankelOneSided

private lemma det_rank_one_eq_zero {k : ℕ} (hk : 2 ≤ k) (u v : Fin k → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin k => u i * v j) = 0 := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t => if t.1 = 0 then u i else 0
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun t j => if t.1 = 0 then v j else 0
  have hLR : Matrix.of (fun i j : Fin k => u i * v j) = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L, R]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
    · simp
    · intro t _ ht
      have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
      simp [ht0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hLR, Matrix.det_mul]
  have hR : Matrix.det R = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨1, by omega⟩
    intro j
    simp [R]
  rw [hR, mul_zero]

private lemma det_rank_two_eq_zero {k : ℕ} (hk : 3 ≤ k) (u1 v1 u2 v2 : Fin k → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin k => u1 i * v1 j + u2 i * v2 j) = 0 := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t =>
    if t.1 = 0 then u1 i else if t.1 = 1 then u2 i else 0
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun t j =>
    if t.1 = 0 then v1 j else if t.1 = 1 then v2 j else 0
  have hLR : Matrix.of (fun i j : Fin k => u1 i * v1 j + u2 i * v2 j) = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L, R]
    have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      norm_num at this
    have hsum :
        (∑ t : Fin k,
          (if t.1 = 0 then u1 i else if t.1 = 1 then u2 i else 0) *
          (if t.1 = 0 then v1 j else if t.1 = 1 then v2 j else 0)) =
        ((if (⟨0, by omega⟩ : Fin k).1 = 0 then u1 i else if (⟨0, by omega⟩ : Fin k).1 = 1 then u2 i else 0) *
          (if (⟨0, by omega⟩ : Fin k).1 = 0 then v1 j else if (⟨0, by omega⟩ : Fin k).1 = 1 then v2 j else 0)) +
        ((if (⟨1, by omega⟩ : Fin k).1 = 0 then u1 i else if (⟨1, by omega⟩ : Fin k).1 = 1 then u2 i else 0) *
          (if (⟨1, by omega⟩ : Fin k).1 = 0 then v1 j else if (⟨1, by omega⟩ : Fin k).1 = 1 then v2 j else 0)) := by
      apply Finset.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ hne
      · intro t _ ⟨ht0, ht1⟩
        have h0 : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
        have h1 : t.1 ≠ 1 := fun h => ht1 (Fin.ext h)
        simp [h0, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp
  rw [hLR, Matrix.det_mul]
  have hR : Matrix.det R = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨2, by omega⟩
    intro j
    simp [R]
  rw [hR, mul_zero]

private lemma tn_of_rank_one {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hM : ∀ i j, M i j = u i * v j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    TN M := by
  intro k rows cols _ _
  have hmat : (fun i j : Fin k => M (rows i) (cols j)) =
      Matrix.of (fun i j : Fin k => u (rows i) * v (cols j)) := by
    ext i j
    exact hM (rows i) (cols j)
  rw [hmat]
  match k with
  | 0 =>
    rw [Matrix.det_isEmpty]
    norm_num
  | 1 =>
    rw [Matrix.det_fin_one]
    exact mul_nonneg (hu (rows 0)) (hv (cols 0))
  | k + 2 =>
    rw [det_rank_one_eq_zero (by omega)]

private lemma tn_minor_1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) (i : ι) (j : κ) : 0 ≤ M i j := by
  have h1 := hM 1 (fun _ => i) (fun _ => j)
    (fun a b hab => by omega) (fun a b hab => by omega)
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => M i j
  change 0 ≤ Matrix.det A at h1
  simpa [A, Matrix.det_fin_one] using h1

private lemma tn_minor_2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : ι → κ → ℝ} (hM : TN M) {i1 i2 : ι} {j1 j2 : κ}
    (hi : i1 < i2) (hj : j1 < j2) :
    0 ≤ M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1 := by
  have hrow : StrictMono ![i1, i2] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hcol : StrictMono ![j1, j2] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h2 := hM 2 ![i1, i2] ![j1, j2] hrow hcol
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => M (![i1, i2] a) (![j1, j2] b)
  change 0 ≤ Matrix.det A at h2
  simpa [A, Matrix.det_fin_two] using h2

private lemma recurrence_unique {a b : ℤ → ℝ} {c : ℝ}
    (ha : ∀ i, a (i + 1) + a (i - 1) = 2 * c * a i)
    (hb : ∀ i, b (i + 1) + b (i - 1) = 2 * c * b i)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) : ∀ i, a i = b i := by
  have hpos : ∀ n : ℕ, a (n : ℤ) = b (n : ℤ) ∧ a ((n : ℤ) + 1) = b ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
      have h1a := ha ((n : ℤ) + 1)
      have h1b := hb ((n : ℤ) + 1)
      have heq1 : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
      have heq2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 := by push_cast; ring
      rw [heq1] at h1a h1b
      rw [ih.1, ih.2] at h1a
      rw [heq2]
      linarith
  have hneg : ∀ n : ℕ, a (-(n : ℤ)) = b (-(n : ℤ)) ∧ a (1 - (n : ℤ)) = b (1 - (n : ℤ)) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      have hstep : a (-(n : ℤ) - 1) = b (-(n : ℤ) - 1) := by
        have h1a := ha (-(n : ℤ))
        have h1b := hb (-(n : ℤ))
        have heq1 : -(n : ℤ) + 1 = 1 - (n : ℤ) := by ring
        rw [heq1] at h1a h1b
        rw [ih.1, ih.2] at h1a
        linarith
      refine ⟨?_, ?_⟩
      · have heq : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
        rw [heq]
        exact hstep
      · have heq : 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
        rw [heq]
        exact ih.1
  intro i
  cases i with
  | ofNat n => exact (hpos n).1
  | negSucc n =>
    have heq : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [heq]
    exact (hneg (n + 1)).1

private lemma hasSum_ab_geom {r A B z : ℝ} (h1 : |r * z| < 1) (h2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => (A * r ^ (n : ℤ) + B * r ^ (-(n : ℤ))) * z ^ n)
      (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have hs1 : HasSum (fun n : ℕ => A * (r * z) ^ n) (A / (1 - r * z)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_abs_lt_one h1).mul_left A
  have hs2 : HasSum (fun n : ℕ => B * (r⁻¹ * z) ^ n) (B / (1 - r⁻¹ * z)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_abs_lt_one h2).mul_left B
  have hadd := hs1.add hs2
  refine hadd.congr_fun ?_
  intro n
  rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, mul_pow, mul_pow]
  ring

private lemma c_ge_one_of_nonneg_recurrence {a : ℤ → ℝ} {c : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_nz : ∃ i, a i ≠ 0)
    (hc0 : 0 ≤ c) (hrec : ∀ i, a (i + 1) + a (i - 1) = 2 * c * a i) :
    1 ≤ c := by
  by_contra hc_lt
  push Not at hc_lt
  let θ : ℝ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos (by linarith) (by linarith)
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne hθ_nonneg ?_
    intro h0
    have : c = 1 := by rw [← hcos, ← h0, Real.cos_zero]
    linarith
  have hθ_le_half : θ ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hpi : 0 < Real.pi := Real.pi_pos
    have hneg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
    linarith
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let P : ℝ := a 0
  let Q : ℝ := (a 1 - a 0 * c) / Real.sin θ
  let b : ℤ → ℝ := fun i => P * Real.cos ((i : ℝ) * θ) + Q * Real.sin ((i : ℝ) * θ)
  have hb_rec : ∀ i, b (i + 1) + b (i - 1) = 2 * c * b i := by
    intro i
    simp only [b]
    have h1 : (((i + 1 : ℤ) : ℝ) * θ) = (i : ℝ) * θ + θ := by push_cast; ring
    have h2 : (((i - 1 : ℤ) : ℝ) * θ) = (i : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, hcos]
    ring
  have hb0 : a 0 = b 0 := by simp [b, P]
  have hb1 : a 1 = b 1 := by
    simp only [b, Int.cast_one, one_mul, hcos, P, Q]
    field_simp [ne_of_gt hsin_pos]
    ring
  have hab : ∀ i, a i = b i := recurrence_unique hrec hb_rec hb0 hb1
  have hPQ_pos : 0 < P ^ 2 + Q ^ 2 := by
    rcases ha_nz with ⟨i0, hi0⟩
    by_contra hle
    push Not at hle
    have hP0 : P = 0 := by nlinarith [sq_nonneg P, sq_nonneg Q]
    have hQ0 : Q = 0 := by nlinarith [sq_nonneg P, sq_nonneg Q]
    have : a i0 = 0 := by rw [hab i0]; simp [b, hP0, hQ0]
    exact hi0 this
  let R : ℝ := Real.sqrt (P ^ 2 + Q ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hPQ_pos
  have hR_sq : R ^ 2 = P ^ 2 + Q ^ 2 := Real.sq_sqrt (le_of_lt hPQ_pos)
  let p : ℝ := P / R
  let q : ℝ := Q / R
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    simp only [p, q]
    field_simp [ne_of_gt hR_pos]
    linarith [hR_sq]
  have hp_le : p ≤ 1 := by nlinarith [sq_nonneg q, sq_nonneg (p - 1)]
  have hp_ge : -1 ≤ p := by nlinarith [sq_nonneg q, sq_nonneg (p + 1)]
  let φ : ℝ := if 0 ≤ q then Real.arccos p else -Real.arccos p
  have hcos_φ : Real.cos φ = p := by
    by_cases hq : 0 ≤ q
    · simp only [φ, hq, ↓reduceIte]
      exact Real.cos_arccos hp_ge hp_le
    · simp only [φ, hq, ↓reduceIte, Real.cos_neg]
      exact Real.cos_arccos hp_ge hp_le
  have hsin_φ : Real.sin φ = q := by
    have h1mp : 1 - p ^ 2 = q ^ 2 := by linarith [hpq]
    by_cases hq : 0 ≤ q
    · simp only [φ, hq, ↓reduceIte, Real.sin_arccos, h1mp, Real.sqrt_sq hq]
    · push Not at hq
      simp only [φ, not_le.mpr hq, ↓reduceIte, Real.sin_neg, Real.sin_arccos, h1mp]
      have hq' : 0 ≤ -q := by linarith
      have hsq : q ^ 2 = (-q) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hq']
      ring
  have ha_cos : ∀ i : ℤ, a i = R * Real.cos ((i : ℝ) * θ - φ) := by
    intro i
    rw [hab i, Real.cos_sub, hcos_φ, hsin_φ]
    simp only [b, p, q]
    field_simp [ne_of_gt hR_pos]
  let k : ℤ := ⌈(φ + 2 * Real.pi / 3) / θ⌉
  have hk_ge : (φ + 2 * Real.pi / 3) / θ ≤ (k : ℝ) := Int.le_ceil _
  have hk_lt : (k : ℝ) < (φ + 2 * Real.pi / 3) / θ + 1 := Int.ceil_lt_add_one _
  have hmul1 : φ + 2 * Real.pi / 3 ≤ (k : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hθ_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hθ_pos)] at this
  have hmul2 : (k : ℝ) * θ < φ + 2 * Real.pi / 3 + θ := by
    have := mul_lt_mul_of_pos_right hk_lt hθ_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hθ_pos)] at this
    exact this
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_neg : Real.cos ((k : ℝ) * θ - φ) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hak_neg : a k < 0 := by
    rw [ha_cos k]
    exact mul_neg_of_pos_of_neg hR_pos hcos_neg
  linarith [ha_nonneg k]

private lemma bernoulli_pow_ge {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1 : 0 ≤ r - 1 := by linarith
    have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h3 : 0 ≤ (n : ℝ) * (r - 1) ^ 2 := mul_nonneg h2 (sq_nonneg (r - 1))
    have hexp : (1 + (n : ℝ) * (r - 1)) * r - (1 + ((n : ℝ) + 1) * (r - 1)) =
        (n : ℝ) * (r - 1) ^ 2 := by ring
    calc 1 + ((n : ℝ) + 1) * (r - 1)
        ≤ (1 + (n : ℝ) * (r - 1)) * r := by linarith
      _ ≤ r ^ n * r := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = r ^ (n + 1) := by rw [pow_succ]

private lemma part1 (a : ℤ → ℝ) :
    TN (plus a) ↔ ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
      ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
        HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  constructor
  · intro hTN
    have ha_nonneg : ∀ i : ℤ, 0 ≤ a i := by
      intro i
      have h1 := tn_minor_1 hTN i 0
      simp only [plus, add_zero, sub_zero] at h1
      linarith
    by_cases haz : ∀ i : ℤ, a i = 0
    · refine ⟨1, 0, 0, le_refl 1, le_refl 0, le_refl 0, ?_, ?_⟩
      · intro i; simp [haz i]
      · intro z _ _
        simp [haz, hasSum_zero]
    · push Not at haz
      rcases haz with ⟨i0, hi0⟩
      have hi0_pos : 0 < a i0 := lt_of_le_of_ne (ha_nonneg i0) (Ne.symm hi0)
      have hcross : ∀ i1 i2 : ℤ, a i1 * plus a i2 1 = a i2 * plus a i1 1 := by
        have hlt : ∀ i1 i2 : ℤ, i1 < i2 → a i1 * plus a i2 1 = a i2 * plus a i1 1 := by
          intro i1 i2 hlt
          have hm1 := tn_minor_2 hTN hlt (by norm_num : (0 : ℤ) < 1)
          have hm2 := tn_minor_2 hTN hlt (by norm_num : (-1 : ℤ) < 0)
          have hsym : ∀ i : ℤ, plus a i (-1) = plus a i 1 := by
            intro i; simp only [plus]; ring_nf
          have hzero : ∀ i : ℤ, plus a i 0 = 2 * a i := by
            intro i; simp only [plus, add_zero, sub_zero]; ring
          rw [hzero, hzero] at hm1 hm2
          rw [hsym, hsym] at hm2
          linarith
        intro i1 i2
        rcases lt_trichotomy i1 i2 with h | rfl | h
        · exact hlt i1 i2 h
        · rfl
        · exact (hlt i2 i1 h).symm
      let c : ℝ := plus a i0 1 / (2 * a i0)
      have hc0 : 0 ≤ c := by
        apply div_nonneg
        · simp only [plus]; linarith [ha_nonneg (i0 + 1), ha_nonneg (i0 - 1)]
        · linarith
      have hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = 2 * c * a i := by
        intro i
        have hc_eq := hcross i0 i
        have hne : (2 * a i0) ≠ 0 := by linarith
        change plus a i 1 = 2 * (plus a i0 1 / (2 * a i0)) * a i
        field_simp [hne]
        linarith
      have hc1 : 1 ≤ c := c_ge_one_of_nonneg_recurrence ha_nonneg ⟨i0, hi0⟩ hc0 hrec
      rcases eq_or_lt_of_le hc1 with hc_eq | hc_gt
      · let d : ℝ := a 1 - a 0
        let b : ℤ → ℝ := fun i => a 0 + (i : ℝ) * d
        have hb_rec : ∀ i, b (i + 1) + b (i - 1) = 2 * c * b i := by
          intro i
          simp only [b, ← hc_eq]
          push_cast
          ring
        have hab : ∀ i, a i = b i := recurrence_unique hrec hb_rec (by simp [b]) (by simp [b, d])
        have hd0 : d = 0 := by
          rcases lt_trichotomy d 0 with hlt | heq | hgt
          · let m : ℤ := ⌈a 0 / (-d)⌉ + 1
            have hm : a 0 / (-d) < (m : ℝ) := by
              have := Int.le_ceil (a 0 / (-d))
              simp only [m, Int.cast_add, Int.cast_one]
              linarith
            have hmul : a 0 < (m : ℝ) * (-d) := by
              have := mul_lt_mul_of_pos_right hm (by linarith : 0 < -d)
              rwa [div_mul_cancel₀ _ (by linarith : -d ≠ 0)] at this
            have ham : a m < 0 := by rw [hab m]; simp only [b]; linarith
            linarith [ha_nonneg m]
          · exact heq
          · let m : ℤ := -(⌈a 0 / d⌉ + 1)
            have hm : a 0 / d < (⌈a 0 / d⌉ : ℝ) + 1 := by
              linarith [Int.le_ceil (a 0 / d)]
            have hmul : a 0 < ((⌈a 0 / d⌉ : ℝ) + 1) * d := by
              have := mul_lt_mul_of_pos_right hm hgt
              rwa [div_mul_cancel₀ _ (ne_of_gt hgt)] at this
            have ham : a m < 0 := by
              rw [hab m]
              simp only [b, m, Int.cast_neg, Int.cast_add, Int.cast_one]
              linarith
            linarith [ha_nonneg m]
        refine ⟨1, a 0, 0, le_refl 1, ha_nonneg 0, le_refl 0, ?_, ?_⟩
        · intro i
          rw [hab i]
          simp [b, hd0]
        · intro z h1 h2
          have hsum := hasSum_ab_geom (r := 1) (A := a 0) (B := 0) (z := z) h1 h2
          refine hsum.congr_fun ?_
          intro n
          rw [hab (n : ℤ)]
          simp [b, hd0]
      · let s : ℝ := Real.sqrt (c ^ 2 - 1)
        have hs_sq : s ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
        let r : ℝ := c + s
        have hr_gt : 1 < r := by linarith
        have hr_pos : 0 < r := by linarith
        have hr_inv : r⁻¹ = c - s := by
          apply inv_eq_of_mul_eq_one_right
          have : (c + s) * (c - s) = c ^ 2 - s ^ 2 := by ring
          rw [this, hs_sq]
          ring
        have hr_sum : r + r⁻¹ = 2 * c := by rw [hr_inv]; ring
        have hr_diff : r - r⁻¹ = 2 * s := by rw [hr_inv]; ring
        have hr_diff_pos : 0 < r - r⁻¹ := by linarith
        let A : ℝ := (a 1 - a 0 * r⁻¹) / (r - r⁻¹)
        let B : ℝ := (a 0 * r - a 1) / (r - r⁻¹)
        let b : ℤ → ℝ := fun i => A * r ^ i + B * r ^ (-i)
        have hb_rec : ∀ i, b (i + 1) + b (i - 1) = 2 * c * b i := by
          intro i
          simp only [b]
          have hrne : r ≠ 0 := ne_of_gt hr_pos
          have h1 : r ^ (i + 1) = r ^ i * r := by rw [zpow_add_one₀ hrne]
          have h2 : r ^ (i - 1) = r ^ i * r⁻¹ := by rw [zpow_sub_one₀ hrne]
          have h3 : r ^ (-(i + 1)) = r ^ (-i) * r⁻¹ := by
            have : -(i + 1) = -i - 1 := by ring
            rw [this, zpow_sub_one₀ hrne]
          have h4 : r ^ (-(i - 1)) = r ^ (-i) * r := by
            have : -(i - 1) = -i + 1 := by ring
            rw [this, zpow_add_one₀ hrne]
          rw [h1, h2, h3, h4]
          calc A * (r ^ i * r) + B * (r ^ (-i) * r⁻¹) + (A * (r ^ i * r⁻¹) + B * (r ^ (-i) * r))
              = (r + r⁻¹) * (A * r ^ i + B * r ^ (-i)) := by ring
            _ = 2 * c * (A * r ^ i + B * r ^ (-i)) := by rw [hr_sum]
        have hb0 : a 0 = b 0 := by
          simp only [b, zpow_zero, neg_zero, mul_one, A, B]
          have hne : r - r⁻¹ ≠ 0 := ne_of_gt hr_diff_pos
          have hnum : (a 1 - a 0 * r⁻¹) + (a 0 * r - a 1) = a 0 * (r - r⁻¹) := by ring
          rw [← add_div, hnum, mul_div_cancel_right₀ _ hne]
        have hb1 : a 1 = b 1 := by
          simp only [b, zpow_one, zpow_neg_one, A, B]
          have hne : r - r⁻¹ ≠ 0 := ne_of_gt hr_diff_pos
          have hnum : (a 1 - a 0 * r⁻¹) * r + (a 0 * r - a 1) * r⁻¹ = a 1 * (r - r⁻¹) := by
            have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)
            have hrr' : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr_pos)
            calc (a 1 - a 0 * r⁻¹) * r + (a 0 * r - a 1) * r⁻¹
                = a 1 * r - a 0 * (r⁻¹ * r) + a 0 * (r * r⁻¹) - a 1 * r⁻¹ := by ring
              _ = a 1 * r - a 0 * 1 + a 0 * 1 - a 1 * r⁻¹ := by rw [hrr, hrr']
              _ = a 1 * (r - r⁻¹) := by ring
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum, mul_div_cancel_right₀ _ hne]
        have hab : ∀ i, a i = b i := recurrence_unique hrec hb_rec hb0 hb1
        have hA_nonneg : 0 ≤ A := by
          by_contra hA_lt
          push Not at hA_lt
          let n : ℕ := Nat.ceil ((|B| / (-A)) / (r - 1)) + 1
          have hn_ge : (|B| / (-A)) / (r - 1) < (n : ℝ) := by
            have := Nat.le_ceil ((|B| / (-A)) / (r - 1))
            simp only [n, Nat.cast_add, Nat.cast_one]
            linarith
          have hrn_gt : |B| / (-A) < r ^ n := by
            have h1 : |B| / (-A) < (n : ℝ) * (r - 1) := by
              have := mul_lt_mul_of_pos_right hn_ge (by linarith : 0 < r - 1)
              rwa [div_mul_cancel₀ _ (by linarith : r - 1 ≠ 0)] at this
            have h2 := bernoulli_pow_ge (le_of_lt hr_gt) n
            linarith
          have hr2n_gt : |B| / (-A) < r ^ (2 * n) := by
            have hge : r ^ n ≤ r ^ (2 * n) := pow_le_pow_right₀ (le_of_lt hr_gt) (by omega)
            linarith
          have hmul : |B| < (-A) * r ^ (2 * n) := by
            have := mul_lt_mul_of_pos_left hr2n_gt (by linarith : 0 < -A)
            rwa [mul_div_cancel₀ _ (by linarith : -A ≠ 0)] at this
          have hneg_num : A * r ^ (2 * n) + B < 0 := by
            have hBle : B ≤ |B| := le_abs_self B
            linarith
          have han : a (n : ℤ) = r ^ (-(n : ℤ)) * (A * r ^ (2 * n) + B) := by
            have hpne : r ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hr_pos)
            have h2n : r ^ (2 * n) = r ^ n * r ^ n := by rw [two_mul, pow_add]
            have hinv : (r ^ n)⁻¹ * r ^ n = 1 := inv_mul_cancel₀ hpne
            rw [hab (n : ℤ)]
            simp only [b, zpow_neg, zpow_natCast, h2n]
            calc A * r ^ n + B * (r ^ n)⁻¹
                = A * ((r ^ n)⁻¹ * r ^ n * r ^ n) + B * (r ^ n)⁻¹ := by rw [hinv, one_mul]
              _ = (r ^ n)⁻¹ * (A * (r ^ n * r ^ n) + B) := by ring
          have han_neg : a (n : ℤ) < 0 := by
            rw [han]
            exact mul_neg_of_pos_of_neg (zpow_pos hr_pos _) hneg_num
          linarith [ha_nonneg (n : ℤ)]
        have hB_nonneg : 0 ≤ B := by
          by_contra hB_lt
          push Not at hB_lt
          let n : ℕ := Nat.ceil ((|A| / (-B)) / (r - 1)) + 1
          have hn_ge : (|A| / (-B)) / (r - 1) < (n : ℝ) := by
            have := Nat.le_ceil ((|A| / (-B)) / (r - 1))
            simp only [n, Nat.cast_add, Nat.cast_one]
            linarith
          have hrn_gt : |A| / (-B) < r ^ n := by
            have h1 : |A| / (-B) < (n : ℝ) * (r - 1) := by
              have := mul_lt_mul_of_pos_right hn_ge (by linarith : 0 < r - 1)
              rwa [div_mul_cancel₀ _ (by linarith : r - 1 ≠ 0)] at this
            have h2 := bernoulli_pow_ge (le_of_lt hr_gt) n
            linarith
          have hr2n_gt : |A| / (-B) < r ^ (2 * n) := by
            have hge : r ^ n ≤ r ^ (2 * n) := pow_le_pow_right₀ (le_of_lt hr_gt) (by omega)
            linarith
          have hmul : |A| < (-B) * r ^ (2 * n) := by
            have := mul_lt_mul_of_pos_left hr2n_gt (by linarith : 0 < -B)
            rwa [mul_div_cancel₀ _ (by linarith : -B ≠ 0)] at this
          have hneg_num : A + B * r ^ (2 * n) < 0 := by
            have hAle : A ≤ |A| := le_abs_self A
            linarith
          have han : a (-(n : ℤ)) = r ^ (-(n : ℤ)) * (A + B * r ^ (2 * n)) := by
            have hpne : r ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hr_pos)
            have h2n : r ^ (2 * n) = r ^ n * r ^ n := by rw [two_mul, pow_add]
            have hinv : (r ^ n)⁻¹ * r ^ n = 1 := inv_mul_cancel₀ hpne
            rw [hab (-(n : ℤ))]
            dsimp only [b]
            rw [neg_neg]
            simp only [zpow_neg, zpow_natCast, h2n]
            calc A * (r ^ n)⁻¹ + B * r ^ n
                = A * (r ^ n)⁻¹ + B * ((r ^ n)⁻¹ * r ^ n * r ^ n) := by rw [hinv, one_mul]
              _ = (r ^ n)⁻¹ * (A + B * (r ^ n * r ^ n)) := by ring
          have han_neg : a (-(n : ℤ)) < 0 := by
            rw [han]
            exact mul_neg_of_pos_of_neg (zpow_pos hr_pos _) hneg_num
          linarith [ha_nonneg (-(n : ℤ))]
        refine ⟨r, A, B, le_of_lt hr_gt, hA_nonneg, hB_nonneg, hab, ?_⟩
        intro z h1 h2
        have hsum := hasSum_ab_geom (A := A) (B := B) h1 h2
        refine hsum.congr_fun ?_
        intro n
        rw [hab (n : ℤ)]
  · rintro ⟨r, A, B, hr, hA, hB, ha, _⟩
    have hr_pos : 0 < r := by linarith
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    refine tn_of_rank_one (u := fun i => A * r ^ i + B * r ^ (-i))
      (v := fun j => r ^ j + r ^ (-j)) ?_ ?_ ?_
    · intro i j
      simp only [plus, ha]
      rw [zpow_add₀ hrne, zpow_sub₀ hrne, show -(i + j) = -i - j by ring,
          show -(i - j) = -i + j by ring, zpow_sub₀ hrne, zpow_add₀ hrne]
      simp only [zpow_neg]
      ring
    · intro i
      exact add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
        (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
    · intro j
      exact add_nonneg (zpow_nonneg (le_of_lt hr_pos) _) (zpow_nonneg (le_of_lt hr_pos) _)

private lemma hasSum_period_two {a : ℤ → ℝ} (hper : ∀ i : ℤ, a (i + 2) = a i)
    {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  have heven_val : ∀ k : ℕ, a ((2 * k : ℕ) : ℤ) = a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 2 := by push_cast; ring
      rw [this, hper, ih]
  have hodd_val : ∀ k : ℕ, a ((2 * k + 1 : ℕ) : ℤ) = a 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : ((2 * (k + 1) + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
      rw [this, hper, ih]
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg z]
  let fEven : ℕ → ℝ := fun n => if n % 2 = 0 then a (n : ℤ) * z ^ n else 0
  let fOdd : ℕ → ℝ := fun n => if n % 2 = 1 then a (n : ℤ) * z ^ n else 0
  have hsEven_comp : HasSum (fun k : ℕ => fEven (2 * k)) (a 0 / (1 - z ^ 2)) := by
    have h0 : HasSum (fun k : ℕ => a 0 * (z ^ 2) ^ k) (a 0 / (1 - z ^ 2)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 0)
    refine h0.congr_fun ?_
    intro k
    simp only [fEven, Nat.mul_mod_right, ↓reduceIte, heven_val k, pow_mul]
  have hsOdd_comp : HasSum (fun k : ℕ => fOdd (2 * k + 1)) (a 1 * z / (1 - z ^ 2)) := by
    have h1 : HasSum (fun k : ℕ => (a 1 * z) * (z ^ 2) ^ k) (a 1 * z / (1 - z ^ 2)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 1 * z)
    refine h1.congr_fun ?_
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [fOdd, hmod, ↓reduceIte, hodd_val k, pow_succ, pow_mul]
    ring
  have hsEven : HasSum fEven (a 0 / (1 - z ^ 2)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun k1 k2 h => by dsimp only at h; omega
    rw [← Function.Injective.hasSum_iff hinj]
    · exact hsEven_comp
    · intro n hn
      simp only [fEven]
      have hne : n % 2 ≠ 0 := by
        intro h0
        exact hn ⟨n / 2, by dsimp only; omega⟩
      simp [hne]
  have hsOdd : HasSum fOdd (a 1 * z / (1 - z ^ 2)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun k1 k2 h => by dsimp only at h; omega
    rw [← Function.Injective.hasSum_iff hinj]
    · exact hsOdd_comp
    · intro n hn
      simp only [fOdd]
      have hne : n % 2 ≠ 1 := by
        intro h1
        exact hn ⟨n / 2, by dsimp only; omega⟩
      simp [hne]
  have hsum := hsEven.add hsOdd
  rw [← add_div] at hsum
  refine hsum.congr_fun ?_
  intro n
  simp only [fEven, fOdd]
  by_cases h0 : n % 2 = 0
  · simp [h0]
  · have h1 : n % 2 = 1 := by omega
    simp [h1]

private lemma part2 (a : ℤ → ℝ) :
    TN (minus a) ↔ (∀ i : ℤ, a (i + 2) = a i) ∧
      ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  constructor
  · intro hTN
    have hper : ∀ i : ℤ, a (i + 2) = a i := by
      intro i
      have h1 := tn_minor_1 hTN (i + 1) 1
      have h2 := tn_minor_1 hTN (i + 1) (-1)
      simp only [minus] at h1 h2
      have e1 : i + 1 + 1 = i + 2 := by ring
      have e2 : i + 1 - 1 = i := by ring
      have e3 : i + 1 + -1 = i := by ring
      have e4 : i + 1 - -1 = i + 2 := by ring
      rw [e1, e2] at h1
      rw [e3, e4] at h2
      linarith
    exact ⟨hper, fun z hz => hasSum_period_two hper hz⟩
  · rintro ⟨hper, _⟩
    have hper_mul : ∀ (i : ℤ) (k : ℕ), a (i + 2 * (k : ℤ)) = a i := by
      intro i k
      induction k with
      | zero => simp
      | succ k ih =>
        have : i + 2 * ((k + 1 : ℕ) : ℤ) = (i + 2 * (k : ℤ)) + 2 := by push_cast; ring
        rw [this, hper, ih]
    have hper_int : ∀ (i k : ℤ), a (i + 2 * k) = a i := by
      intro i k
      cases k with
      | ofNat n => exact hper_mul i n
      | negSucc n =>
        have h1 := hper_mul (i + 2 * Int.negSucc n) (n + 1)
        have heq : i + 2 * Int.negSucc n + 2 * ((n + 1 : ℕ) : ℤ) = i := by
          rw [Int.negSucc_eq]; push_cast; ring
        rw [heq] at h1
        exact h1.symm
    refine tn_of_rank_one (u := fun _ => 0) (v := fun _ => 0) ?_ (fun _ => le_refl 0) (fun _ => le_refl 0)
    intro i j
    simp only [minus, mul_zero]
    have heq : i + j = (i - j) + 2 * j := by ring
    rw [heq, hper_int]
    ring

private lemma not_summable_of_inj_pos_bound {f : ℤ → ℝ} (g : ℕ → ℤ)
    (hg : Function.Injective g) {c : ℝ} (hc : 0 < c) (hb : ∀ n : ℕ, c ≤ f (g n)) :
    ¬ Summable f := by
  intro hs
  have hcomp : Summable (fun n : ℕ => f (g n)) := hs.comp_injective hg
  have htend : Filter.Tendsto (fun n : ℕ => f (g n)) Filter.atTop (nhds 0) :=
    hcomp.tendsto_atTop_zero
  have hle : c ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hb)
  linarith

private lemma part3 (a : ℤ → ℝ) (h_nz : ∃ i, a i ≠ 0)
    (hTN : TN (hankel a) ∨ TN (plus a) ∨ TN (minus a))
    (z : ℝ) (hz : 0 < z) :
    ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  rcases hTN with hH | hP | hM
  · have ha_nonneg : ∀ i : ℤ, 0 ≤ a i := by
      intro i
      have h1 := tn_minor_1 hH i 0
      simpa [hankel] using h1
    have hlogconv : ∀ k : ℤ, a k ^ 2 ≤ a (k - 1) * a (k + 1) := by
      intro k
      have h2 := tn_minor_2 hH (by omega : k - 1 < k) (by omega : (0 : ℤ) < 1)
      simp only [hankel, add_zero, sub_add_cancel] at h2
      nlinarith
    rcases h_nz with ⟨i0, hi0⟩
    have hi0_pos : 0 < a i0 := lt_of_le_of_ne (ha_nonneg i0) (Ne.symm hi0)
    have hpos_fwd : ∀ n : ℕ, 0 < a (i0 + (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using hi0_pos
      | succ n ih =>
        have hlc := hlogconv (i0 + (n : ℤ))
        have heq : i0 + ((n + 1 : ℕ) : ℤ) = (i0 + (n : ℤ)) + 1 := by push_cast; ring
        rw [heq]
        by_contra hle
        push Not at hle
        have h0 : a ((i0 + (n : ℤ)) + 1) = 0 := le_antisymm hle (ha_nonneg _)
        rw [h0, mul_zero] at hlc
        nlinarith
    have hpos_bwd : ∀ n : ℕ, 0 < a (i0 - (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using hi0_pos
      | succ n ih =>
        have hlc := hlogconv (i0 - (n : ℤ))
        have heq : i0 - ((n + 1 : ℕ) : ℤ) = (i0 - (n : ℤ)) - 1 := by push_cast; ring
        rw [heq]
        by_contra hle
        push Not at hle
        have h0 : a ((i0 - (n : ℤ)) - 1) = 0 := le_antisymm hle (ha_nonneg _)
        rw [h0, zero_mul] at hlc
        nlinarith
    have ha_pos : ∀ k : ℤ, 0 < a k := by
      intro k
      by_cases hk : i0 ≤ k
      · have h := hpos_fwd (k - i0).toNat
        have heq : i0 + ((k - i0).toNat : ℤ) = k := by omega
        rwa [heq] at h
      · have h := hpos_bwd (i0 - k).toNat
        have heq : i0 - ((i0 - k).toNat : ℤ) = k := by omega
        rwa [heq] at h
    let q : ℤ → ℝ := fun k => a (k + 1) / a k
    have hq_pos : ∀ k : ℤ, 0 < q k := fun k => div_pos (ha_pos (k + 1)) (ha_pos k)
    have hq_step : ∀ k : ℤ, q (k - 1) ≤ q k := by
      intro k
      simp only [q, sub_add_cancel]
      rw [div_le_div_iff₀ (ha_pos (k - 1)) (ha_pos k)]
      nlinarith [hlogconv k]
    have hq_mono : ∀ {j k : ℤ}, j ≤ k → q j ≤ q k := by
      intro j k hjk
      have h : ∀ n : ℕ, q j ≤ q (j + (n : ℤ)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep := hq_step (j + (n : ℤ) + 1)
          have e1 : j + (n : ℤ) + 1 - 1 = j + (n : ℤ) := by ring
          have e2 : j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 := by push_cast; ring
          rw [e1] at hstep
          rw [e2]
          exact le_trans ih hstep
      have heq : j + ((k - j).toNat : ℤ) = k := by omega
      have hres := h (k - j).toNat
      rwa [heq] at hres
    have ha_fwd : ∀ n : ℕ, a 0 * (q 0) ^ n ≤ a (n : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hqle : q 0 ≤ q (n : ℤ) := hq_mono (by omega)
        have hmul : q (n : ℤ) * a (n : ℤ) = a ((n + 1 : ℕ) : ℤ) := by
          simp only [q]
          rw [div_mul_cancel₀ _ (ne_of_gt (ha_pos (n : ℤ)))]
          push_cast; rfl
        rw [pow_succ, ← mul_assoc, ← hmul]
        calc a 0 * q 0 ^ n * q 0
            ≤ a (n : ℤ) * q 0 := mul_le_mul_of_nonneg_right ih (le_of_lt (hq_pos 0))
          _ ≤ a (n : ℤ) * q (n : ℤ) := mul_le_mul_of_nonneg_left hqle (le_of_lt (ha_pos (n : ℤ)))
          _ = q (n : ℤ) * a (n : ℤ) := mul_comm _ _
    have ha_bwd : ∀ n : ℕ, a 0 * (q (-1))⁻¹ ^ n ≤ a (-(n : ℤ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hqle : q (-(n : ℤ) - 1) ≤ q (-1) := hq_mono (by omega)
        have hinv : (q (-1))⁻¹ ≤ (q (-(n : ℤ) - 1))⁻¹ :=
          inv_anti₀ (hq_pos _) hqle
        have hmul : a (-(n : ℤ)) * (q (-(n : ℤ) - 1))⁻¹ = a (-((n + 1 : ℕ) : ℤ)) := by
          simp only [q, sub_add_cancel]
          rw [inv_div, mul_div_cancel₀ _ (ne_of_gt (ha_pos (-(n : ℤ))))]
          have : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
          rw [this]
        rw [pow_succ, ← hmul]
        calc a 0 * ((q (-1))⁻¹ ^ n * (q (-1))⁻¹)
            = (a 0 * (q (-1))⁻¹ ^ n) * (q (-1))⁻¹ := by ring
          _ ≤ a (-(n : ℤ)) * (q (-1))⁻¹ :=
              mul_le_mul_of_nonneg_right ih (le_of_lt (inv_pos.mpr (hq_pos (-1))))
          _ ≤ a (-(n : ℤ)) * (q (-(n : ℤ) - 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (le_of_lt (ha_pos _))
    by_cases hqz : 1 ≤ q 0 * z
    · refine not_summable_of_inj_pos_bound (fun n : ℕ => (n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
        (ha_pos 0) ?_
      intro n
      rw [abs_of_pos (ha_pos (n : ℤ)), zpow_natCast]
      have hpow : 1 ≤ (q 0 * z) ^ n := one_le_pow₀ hqz
      calc a 0 = a 0 * 1 := (mul_one _).symm
        _ ≤ a 0 * (q 0 * z) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt (ha_pos 0))
        _ = (a 0 * q 0 ^ n) * z ^ n := by rw [mul_pow]; ring
        _ ≤ a (n : ℤ) * z ^ n := mul_le_mul_of_nonneg_right (ha_fwd n) (pow_nonneg (le_of_lt hz) n)
    · push Not at hqz
      have hq1z : q (-1) * z ≤ 1 := by
        have hle := hq_mono (by norm_num : (-1 : ℤ) ≤ 0)
        nlinarith
      have hinv_ge : 1 ≤ (q (-1))⁻¹ * z⁻¹ := by
        rw [← mul_inv]
        exact (one_le_inv₀ (mul_pos (hq_pos (-1)) hz)).mpr hq1z
      refine not_summable_of_inj_pos_bound (fun n : ℕ => -(n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
        (ha_pos 0) ?_
      intro n
      rw [abs_of_pos (ha_pos (-(n : ℤ))), zpow_neg, zpow_natCast, ← inv_pow]
      have hpow : 1 ≤ ((q (-1))⁻¹ * z⁻¹) ^ n := one_le_pow₀ hinv_ge
      calc a 0 = a 0 * 1 := (mul_one _).symm
        _ ≤ a 0 * ((q (-1))⁻¹ * z⁻¹) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt (ha_pos 0))
        _ = (a 0 * (q (-1))⁻¹ ^ n) * z⁻¹ ^ n := by rw [mul_pow]; ring
        _ ≤ a (-(n : ℤ)) * z⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right (ha_bwd n) (pow_nonneg (le_of_lt (inv_pos.mpr hz)) n)
  · rcases (part1 a).mp hP with ⟨r, A, B, hr, hA, hB, ha, _⟩
    have hr_pos : 0 < r := by linarith
    have hAB : 0 < A ∨ 0 < B := by
      rcases h_nz with ⟨i0, hi0⟩
      by_contra h
      push Not at h
      have hA0 : A = 0 := le_antisymm h.1 hA
      have hB0 : B = 0 := le_antisymm h.2 hB
      exact hi0 (by simp [ha i0, hA0, hB0])
    rcases hAB with hA_pos | hB_pos
    · by_cases hrz : 1 ≤ r * z
      · refine not_summable_of_inj_pos_bound (fun n : ℕ => (n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
          hA_pos ?_
        intro n
        have han : 0 ≤ a (n : ℤ) := by
          rw [ha]
          exact add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
            (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
        rw [abs_of_nonneg han, ha]
        simp only [zpow_neg, zpow_natCast]
        have hBterm : 0 ≤ B * (r ^ n)⁻¹ :=
          mul_nonneg hB (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) n))
        have hpow : 1 ≤ (r * z) ^ n := one_le_pow₀ hrz
        calc A = A * 1 := (mul_one _).symm
          _ ≤ A * (r * z) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt hA_pos)
          _ = A * r ^ n * z ^ n := by rw [mul_pow]; ring
          _ ≤ (A * r ^ n + B * (r ^ n)⁻¹) * z ^ n :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hz) n)
      · push Not at hrz
        have hinv_ge : 1 ≤ (r * z)⁻¹ := (one_le_inv₀ (mul_pos hr_pos hz)).mpr (le_of_lt hrz)
        refine not_summable_of_inj_pos_bound (fun n : ℕ => -(n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
          hA_pos ?_
        intro n
        have han : 0 ≤ a (-(n : ℤ)) := by
          rw [ha]
          exact add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
            (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
        rw [abs_of_nonneg han, ha]
        simp only [neg_neg, zpow_neg, zpow_natCast]
        have hBterm : 0 ≤ B * r ^ n := mul_nonneg hB (pow_nonneg (le_of_lt hr_pos) n)
        have hpow : 1 ≤ ((r * z)⁻¹) ^ n := one_le_pow₀ hinv_ge
        calc A = A * 1 := (mul_one _).symm
          _ ≤ A * ((r * z)⁻¹) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt hA_pos)
          _ = A * (r ^ n)⁻¹ * (z ^ n)⁻¹ := by
              rw [mul_inv, mul_pow, inv_pow, inv_pow]; ring
          _ ≤ (A * (r ^ n)⁻¹ + B * r ^ n) * (z ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (pow_nonneg (le_of_lt hz) n))
    · by_cases hrz : 1 ≤ r⁻¹ * z
      · refine not_summable_of_inj_pos_bound (fun n : ℕ => (n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
          hB_pos ?_
        intro n
        have han : 0 ≤ a (n : ℤ) := by
          rw [ha]
          exact add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
            (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
        rw [abs_of_nonneg han, ha]
        simp only [zpow_neg, zpow_natCast]
        have hAterm : 0 ≤ A * r ^ n := mul_nonneg hA (pow_nonneg (le_of_lt hr_pos) n)
        have hpow : 1 ≤ (r⁻¹ * z) ^ n := one_le_pow₀ hrz
        calc B = B * 1 := (mul_one _).symm
          _ ≤ B * (r⁻¹ * z) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt hB_pos)
          _ = B * (r ^ n)⁻¹ * z ^ n := by rw [mul_pow, inv_pow]; ring
          _ ≤ (A * r ^ n + B * (r ^ n)⁻¹) * z ^ n :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hz) n)
      · push Not at hrz
        have hinv_ge : 1 ≤ (r⁻¹ * z)⁻¹ :=
          (one_le_inv₀ (mul_pos (inv_pos.mpr hr_pos) hz)).mpr (le_of_lt hrz)
        refine not_summable_of_inj_pos_bound (fun n : ℕ => -(n : ℤ)) (fun _ _ h => by dsimp only at h; omega)
          hB_pos ?_
        intro n
        have han : 0 ≤ a (-(n : ℤ)) := by
          rw [ha]
          exact add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
            (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
        rw [abs_of_nonneg han, ha]
        simp only [neg_neg, zpow_neg, zpow_natCast]
        have hAterm : 0 ≤ A * (r ^ n)⁻¹ :=
          mul_nonneg hA (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) n))
        have hpow : 1 ≤ ((r⁻¹ * z)⁻¹) ^ n := one_le_pow₀ hinv_ge
        calc B = B * 1 := (mul_one _).symm
          _ ≤ B * ((r⁻¹ * z)⁻¹) ^ n := mul_le_mul_of_nonneg_left hpow (le_of_lt hB_pos)
          _ = B * r ^ n * (z ^ n)⁻¹ := by
              rw [mul_inv, inv_inv, mul_pow, inv_pow]; ring
          _ ≤ (A * (r ^ n)⁻¹ + B * r ^ n) * (z ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (pow_nonneg (le_of_lt hz) n))
  · rcases (part2 a).mp hM with ⟨hper, _⟩
    rcases h_nz with ⟨i0, hi0⟩
    have hper_mul : ∀ (i : ℤ) (k : ℕ), a (i + 2 * (k : ℤ)) = a i := by
      intro i k
      induction k with
      | zero => simp
      | succ k ih =>
        have : i + 2 * ((k + 1 : ℕ) : ℤ) = (i + 2 * (k : ℤ)) + 2 := by push_cast; ring
        rw [this, hper, ih]
    have hper_sub : ∀ (i : ℤ) (k : ℕ), a (i - 2 * (k : ℤ)) = a i := by
      intro i k
      have h1 := hper_mul (i - 2 * (k : ℤ)) k
      have : i - 2 * (k : ℤ) + 2 * (k : ℤ) = i := by ring
      rw [this] at h1
      exact h1.symm
    have hc_pos : 0 < |a i0| * z ^ i0 := mul_pos (abs_pos.mpr hi0) (zpow_pos hz i0)
    have hzne : z ≠ 0 := ne_of_gt hz
    by_cases hz1 : 1 ≤ z
    · refine not_summable_of_inj_pos_bound (fun n : ℕ => i0 + 2 * (n : ℤ))
        (fun _ _ h => by dsimp only at h; omega) hc_pos ?_
      intro n
      rw [hper_mul, zpow_add₀ hzne]
      have hz2 : 1 ≤ z ^ (2 * (n : ℤ)) := by
        rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact one_le_pow₀ hz1
      calc |a i0| * z ^ i0 = (|a i0| * z ^ i0) * 1 := (mul_one _).symm
        _ ≤ (|a i0| * z ^ i0) * z ^ (2 * (n : ℤ)) :=
            mul_le_mul_of_nonneg_left hz2 (le_of_lt hc_pos)
        _ = |a i0| * (z ^ i0 * z ^ (2 * (n : ℤ))) := by ring
    · push Not at hz1
      refine not_summable_of_inj_pos_bound (fun n : ℕ => i0 - 2 * (n : ℤ))
        (fun _ _ h => by dsimp only at h; omega) hc_pos ?_
      intro n
      rw [hper_sub, zpow_sub₀ hzne]
      have hz2 : 1 ≤ (z ^ (2 * (n : ℤ)))⁻¹ := by
        rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact (one_le_inv₀ (pow_pos hz _)).mpr (pow_le_one₀ (le_of_lt hz) (le_of_lt hz1))
      calc |a i0| * z ^ i0 = (|a i0| * z ^ i0) * 1 := (mul_one _).symm
        _ ≤ (|a i0| * z ^ i0) * (z ^ (2 * (n : ℤ)))⁻¹ :=
            mul_le_mul_of_nonneg_left hz2 (le_of_lt hc_pos)
        _ = |a i0| * (z ^ i0 / z ^ (2 * (n : ℤ))) := by rw [div_eq_mul_inv]; ring

private lemma part4 (c A B r : ℝ) (a : ℤ → ℝ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr_pos : 0 < r := by linarith
  have hrne : r ≠ 0 := ne_of_gt hr_pos
  constructor
  · rintro ⟨_, hneg⟩
    have h1 := tn_minor_1 hneg 0 1
    simp only [negKernel, minus, Nat.cast_zero, Nat.cast_one, zero_add, zero_sub, ha,
      zpow_one, zpow_neg_one, neg_neg] at h1
    have hdiff : 0 < r - r⁻¹ := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      linarith
    have hfact : (A - B) * (r - r⁻¹) =
        c + A * r + B * r⁻¹ - (c + A * r⁻¹ + B * r) := by ring
    rw [← hfact] at h1
    have hAB : 0 ≤ A - B := nonneg_of_mul_nonneg_left h1 hdiff
    linarith
  · intro hBA
    have hA : 0 ≤ A := le_trans hB hBA
    have hpow_ge : ∀ n : ℕ, (1 : ℝ) ≤ r ^ (n : ℤ) := by
      intro n; rw [zpow_natCast]; exact one_le_pow₀ (le_of_lt hr)
    have hinv_le : ∀ n : ℕ, r ^ (-(n : ℤ)) ≤ 1 := by
      intro n
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_lt hr))
    let f : ℕ → ℝ := fun i => A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))
    let g : ℕ → ℝ := fun j => r ^ (j : ℤ) + r ^ (-(j : ℤ))
    have hpos_eq : ∀ i j : ℕ, posKernel a i j = 2 * c + f i * g j := by
      intro i j
      simp only [posKernel, plus, ha, f, g]
      rw [zpow_add₀ hrne, zpow_sub₀ hrne,
          show -((i : ℤ) + (j : ℤ)) = -(i : ℤ) - (j : ℤ) by ring,
          show -((i : ℤ) - (j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring,
          zpow_sub₀ hrne, zpow_add₀ hrne]
      simp only [zpow_neg]
      ring
    have hneg_eq : ∀ i j : ℕ,
        negKernel a i j = (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) := by
      intro i j
      simp only [negKernel, minus, ha]
      rw [zpow_add₀ hrne, zpow_sub₀ hrne,
          show -((i : ℤ) + (j : ℤ)) = -(i : ℤ) - (j : ℤ) by ring,
          show -((i : ℤ) - (j : ℤ)) = -(i : ℤ) + (j : ℤ) by ring,
          zpow_sub₀ hrne, zpow_add₀ hrne]
      simp only [zpow_neg]
      ring
    have hf_mono : Monotone f := by
      apply monotone_nat_of_le_succ
      intro i
      simp only [f]
      have h1 : r ^ ((i + 1 : ℕ) : ℤ) = r ^ (i : ℤ) * r := by
        push_cast; rw [zpow_add_one₀ hrne]
      have h2 : r ^ (-((i + 1 : ℕ) : ℤ)) = r ^ (-(i : ℤ)) * r⁻¹ := by
        have : -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 := by push_cast; ring
        rw [this, zpow_sub_one₀ hrne]
      rw [h1, h2]
      have hdiff : A * (r ^ (i : ℤ) * r) + B * (r ^ (-(i : ℤ)) * r⁻¹) -
          (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) =
          (r - 1) * (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ)) * r⁻¹) := by
        field_simp [hrne]; ring
      have hterm : 0 ≤ A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ)) * r⁻¹ := by
        have hri : 1 ≤ r ^ (i : ℤ) := hpow_ge i
        have hrinv : r ^ (-(i : ℤ)) * r⁻¹ ≤ 1 := by
          have := hinv_le i
          have hr1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hr)
          nlinarith [zpow_nonneg (le_of_lt hr_pos) (-(i : ℤ))]
        nlinarith
      have hnonneg : 0 ≤ (r - 1) * (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ)) * r⁻¹) :=
        mul_nonneg (by linarith) hterm
      linarith
    have hg_mono : Monotone g := by
      apply monotone_nat_of_le_succ
      intro j
      simp only [g]
      have h1 : r ^ ((j + 1 : ℕ) : ℤ) = r ^ (j : ℤ) * r := by
        push_cast; rw [zpow_add_one₀ hrne]
      have h2 : r ^ (-((j + 1 : ℕ) : ℤ)) = r ^ (-(j : ℤ)) * r⁻¹ := by
        have : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 := by push_cast; ring
        rw [this, zpow_sub_one₀ hrne]
      rw [h1, h2]
      have hdiff : r ^ (j : ℤ) * r + r ^ (-(j : ℤ)) * r⁻¹ - (r ^ (j : ℤ) + r ^ (-(j : ℤ))) =
          (r - 1) * (r ^ (j : ℤ) - r ^ (-(j : ℤ)) * r⁻¹) := by
        field_simp [hrne]; ring
      have hterm : 0 ≤ r ^ (j : ℤ) - r ^ (-(j : ℤ)) * r⁻¹ := by
        have hrj : 1 ≤ r ^ (j : ℤ) := hpow_ge j
        have hrjinv : r ^ (-(j : ℤ)) * r⁻¹ ≤ 1 := by
          have := hinv_le j
          have hr1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hr)
          nlinarith [zpow_nonneg (le_of_lt hr_pos) (-(j : ℤ))]
        linarith
      have hnonneg : 0 ≤ (r - 1) * (r ^ (j : ℤ) - r ^ (-(j : ℤ)) * r⁻¹) :=
        mul_nonneg (by linarith) hterm
      linarith
    constructor
    · intro k rows cols hrow hcol
      have hmat : (fun i j : Fin k => posKernel a (rows i) (cols j)) =
          Matrix.of (fun i j : Fin k => (2 * c) * 1 + f (rows i) * g (cols j)) := by
        ext i j
        simp only [Matrix.of_apply, mul_one]
        exact hpos_eq (rows i) (cols j)
      rw [hmat]
      match k with
      | 0 =>
        rw [Matrix.det_isEmpty]
        norm_num
      | 1 =>
        rw [Matrix.det_fin_one]
        simp only [Matrix.of_apply, mul_one]
        have hf0 : 0 ≤ f (rows 0) :=
          add_nonneg (mul_nonneg hA (zpow_nonneg (le_of_lt hr_pos) _))
            (mul_nonneg hB (zpow_nonneg (le_of_lt hr_pos) _))
        have hg0 : 0 ≤ g (cols 0) :=
          add_nonneg (zpow_nonneg (le_of_lt hr_pos) _) (zpow_nonneg (le_of_lt hr_pos) _)
        nlinarith
      | 2 =>
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, mul_one]
        have hdet :
            (2 * c + f (rows 0) * g (cols 0)) * (2 * c + f (rows 1) * g (cols 1)) -
            (2 * c + f (rows 0) * g (cols 1)) * (2 * c + f (rows 1) * g (cols 0)) =
            2 * c * (f (rows 1) - f (rows 0)) * (g (cols 1) - g (cols 0)) := by ring
        rw [hdet]
        have hf1 : f (rows 0) ≤ f (rows 1) := hf_mono (le_of_lt (hrow (by decide : (0 : Fin 2) < 1)))
        have hg1 : g (cols 0) ≤ g (cols 1) := hg_mono (le_of_lt (hcol (by decide : (0 : Fin 2) < 1)))
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      | k + 3 =>
        rw [det_rank_two_eq_zero (by omega)]
    · refine tn_of_rank_one hneg_eq ?_ ?_
      · intro i
        have h1 : 1 ≤ r ^ (i : ℤ) := hpow_ge i
        have h2 : r ^ (-(i : ℤ)) ≤ 1 := hinv_le i
        nlinarith
      · intro j
        have h1 : 1 ≤ r ^ (j : ℤ) := hpow_ge j
        have h2 : r ^ (-(j : ℤ)) ≤ 1 := hinv_le j
        linarith

private lemma part5 :
    TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
      ¬ TN (plus exampleSeq) ∧ ¬ TN (minus exampleSeq) := by
  have hex : ∀ i : ℤ, exampleSeq i = 1 + 1 * (2 : ℝ) ^ i + 0 * (2 : ℝ) ^ (-i) := by
    intro i
    simp [exampleSeq]
  have h12 : TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) :=
    (part4 1 1 0 2 exampleSeq (by norm_num) (by norm_num) (by norm_num) hex).mpr (by norm_num)
  have h3 : ¬ TN (plus exampleSeq) := by
    intro hTN
    have h2 := tn_minor_2 hTN (by norm_num : (0 : ℤ) < 1) (by norm_num : (-1 : ℤ) < 0)
    simp only [plus, exampleSeq] at h2
    norm_num at h2
  have h4 : ¬ TN (minus exampleSeq) := by
    intro hTN
    have h1 := tn_minor_1 hTN 0 (-1)
    simp only [minus, exampleSeq] at h1
    norm_num at h1
  exact ⟨h12.1, h12.2, h3, h4⟩

end OMA_mo_396914_Proof

theorem OMA.solution : type_of% @OMA.S_mo_396914.main :=
  ⟨OMA_mo_396914_Proof.part1, OMA_mo_396914_Proof.part2,
   OMA_mo_396914_Proof.part3, OMA_mo_396914_Proof.part4,
   OMA_mo_396914_Proof.part5⟩
