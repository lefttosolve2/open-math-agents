import OMAStatements.S_mo_396914
import Mathlib

namespace OMAHelp396914

open OMA.S_mo_396914 OMA.S_mo_396914.HankelMinors OMA.S_mo_396914.HankelOneSided

lemma det_rank_two {n : ℕ} (hn : 3 ≤ n) (c : ℝ) (u v : Fin n → ℝ) :
    Matrix.det (Matrix.of fun i j => c + u i * v j : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  let P : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i l => if l = 0 then c else u i
  let Q : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun l j => if l = 0 then 1 else v j
  have hM : (Matrix.of fun i j => c + u i * v j : Matrix (Fin n) (Fin n) ℝ) = P * Q := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, P, Q]
  rw [hM]
  by_contra hdet
  have hunit : IsUnit (P * Q) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have h1 := Matrix.rank_of_isUnit (P * Q) hunit
  have h2 := Matrix.rank_mul_le_left P Q
  have h3 := Matrix.rank_le_width P
  simp only [Fintype.card_fin] at h1
  omega

lemma TN_iff {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (M : ι → κ → ℝ) :
    TN M ↔ ∀ k : ℕ, ∀ (rows : Fin k → ι) (cols : Fin k → κ),
    StrictMono rows → StrictMono cols →
      0 ≤ Matrix.det (Matrix.of fun i j => M (rows i) (cols j)) := Iff.rfl

lemma TN_aux {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (c : ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (h1 : ∀ i j, 0 ≤ c + u i * v j)
    (h2 : ∀ i i' j j', i < i' → j < j' → 0 ≤ c * ((u i' - u i) * (v j' - v j))) :
    TN (fun i j => c + u i * v j) := by
  rw [TN_iff]
  intro k rows cols hr hc
  rcases k with _ | _ | _ | k
  · rw [Matrix.det_isEmpty]
    exact zero_le_one
  · rw [Matrix.det_fin_one]
    exact h1 _ _
  · rw [Matrix.det_fin_two]
    have h := h2 (rows 0) (rows 1) (cols 0) (cols 1) (hr (by decide)) (hc (by decide))
    simp only [Matrix.of_apply]
    nlinarith [h]
  · rw [det_rank_two (by omega) c (fun i => u (rows i)) (fun j => v (cols j))]

lemma TN_entry {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M) (i : ι)
    (j : κ) : 0 ≤ M i j := by
  rw [TN_iff] at h
  have := h 1 (fun _ => i) (fun _ => j) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
  rwa [Matrix.det_fin_one] at this

lemma TN_two {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M) {i i' : ι}
    {j j' : κ} (hi : i < i') (hj : j < j') : 0 ≤ M i j * M i' j' - M i j' * M i' j := by
  rw [TN_iff] at h
  have hr : StrictMono (![i, i'] : Fin 2 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hc : StrictMono (![j, j'] : Fin 2 → κ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have := h 2 ![i, i'] ![j, j'] hr hc
  rw [Matrix.det_fin_two] at this
  simpa using this

-- zpow identities and closed forms

lemma zp (r : ℝ) (hr : r ≠ 0) (i j : ℤ) :
    r ^ (i + j) = r ^ i * r ^ j ∧ r ^ (i - j) = r ^ i * (r ^ j)⁻¹ ∧
    r ^ (-(i + j)) = (r ^ i)⁻¹ * (r ^ j)⁻¹ ∧ r ^ (-(i - j)) = (r ^ i)⁻¹ * r ^ j := by
  refine ⟨zpow_add₀ hr i j, ?_, ?_, ?_⟩
  · rw [zpow_sub₀ hr, div_eq_mul_inv]
  · rw [zpow_neg, zpow_add₀ hr, mul_inv]
  · rw [zpow_neg, zpow_sub₀ hr, inv_div, div_eq_mul_inv, mul_comm]

lemma plus_closed (c A B r : ℝ) (hr : r ≠ 0) (a : ℤ → ℝ)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) (i j : ℤ) :
    plus a i j = 2 * c + (A * r ^ i + B * r ^ (-i)) * (r ^ j + r ^ (-j)) := by
  obtain ⟨e1, e2, e3, e4⟩ := zp r hr i j
  unfold plus
  rw [ha, ha, e1, e2, e3, e4, zpow_neg, zpow_neg]
  ring

lemma minus_closed (c A B r : ℝ) (hr : r ≠ 0) (a : ℤ → ℝ)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) (i j : ℤ) :
    minus a i j = 0 + (A * r ^ i - B * r ^ (-i)) * (r ^ j - r ^ (-j)) := by
  obtain ⟨e1, e2, e3, e4⟩ := zp r hr i j
  unfold minus
  rw [ha, ha, e1, e2, e3, e4, zpow_neg, zpow_neg]
  ring

-- Conjunct 1

lemma TN_plus_of_closed (a : ℤ → ℝ) (r A B : ℝ) (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) : TN (plus a) := by
  have hr0 : 0 < r := by linarith
  have ha' : ∀ i : ℤ, a i = 0 + A * r ^ i + B * r ^ (-i) := by
    intro i; rw [ha]; ring
  have e : plus a = fun i j => 2 * 0 + (A * r ^ i + B * r ^ (-i)) * (r ^ j + r ^ (-j)) := by
    funext i j
    exact plus_closed 0 A B r hr0.ne' a ha' i j
  rw [e]
  apply TN_aux
  · intro i j
    have hu : 0 ≤ A * r ^ i + B * r ^ (-i) :=
      add_nonneg (mul_nonneg hA (zpow_pos hr0 i).le) (mul_nonneg hB (zpow_pos hr0 _).le)
    have hv : 0 ≤ r ^ j + r ^ (-j) := (add_pos (zpow_pos hr0 j) (zpow_pos hr0 _)).le
    have := mul_nonneg hu hv
    linarith
  · intro i i' j j' _ _
    simp

lemma hasSum_closed (a : ℤ → ℝ) (r A B : ℝ)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) (z : ℝ) (h1 : |r * z| < 1)
    (h2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have s1 := (hasSum_geometric_of_abs_lt_one h1).mul_left A
  have s2 := (hasSum_geometric_of_abs_lt_one h2).mul_left B
  have s := s1.add s2
  have e : (fun n : ℕ => a (n : ℤ) * z ^ n) = fun n : ℕ => A * (r * z) ^ n + B * (r⁻¹ * z) ^ n := by
    funext n
    rw [ha, zpow_neg, zpow_natCast, mul_pow, mul_pow, inv_pow]
    ring
  rw [e, div_eq_mul_inv, div_eq_mul_inv]
  exact s

lemma concave_mono (a : ℤ → ℝ) (hpos : ∀ i, 0 ≤ a i)
    (hc : ∀ i, a (i + 1) + a (i - 1) ≤ 2 * a i) : ∀ i, a i ≤ a (i + 1) := by
  intro i0
  by_contra hlt
  push Not at hlt
  have key : ∀ n : ℕ, a (i0 + n + 1) ≤ a (i0 + n) - (a i0 - a (i0 + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hc (i0 + n + 1)
      rw [add_sub_cancel_right] at h
      simp only [Nat.cast_succ, ← add_assoc]
      linarith
  have key2 : ∀ n : ℕ, a (i0 + n) ≤ a i0 - n * (a i0 - a (i0 + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := key n
      simp only [Nat.cast_succ, ← add_assoc]
      linarith
  have hd : 0 < a i0 - a (i0 + 1) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (a i0 / (a i0 - a (i0 + 1)))
  rw [div_lt_iff₀ hd] at hn
  have h1 := key2 n
  have h2 := hpos (i0 + n)
  linarith

lemma concave_const (a : ℤ → ℝ) (hpos : ∀ i, 0 ≤ a i)
    (hc : ∀ i, a (i + 1) + a (i - 1) ≤ 2 * a i) : ∀ i, a i = a 0 := by
  have h1 := concave_mono a hpos hc
  have h2 : ∀ i : ℤ, a (-i) ≤ a (-(i + 1)) := by
    apply concave_mono (fun i => a (-i)) (fun i => hpos _)
    intro i
    have h := hc (-i)
    have e1 : -(i + 1) = -i - 1 := by ring
    have e2 : -(i - 1) = -i + 1 := by ring
    simp only [e1, e2]
    linarith
  have h3 : ∀ i, a (i + 1) = a i := by
    intro i
    have h := h2 (-(i + 1))
    have e : -(-(i + 1) + 1) = i := by ring
    rw [neg_neg, e] at h
    exact le_antisymm h (h1 i)
  intro i
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h3]; exact ih
  | pred n ih =>
    have h := h3 (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h]; exact ih

lemma rec_zero (g : ℤ → ℝ) (w : ℝ) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hrec : ∀ i, g (i + 1) + g (i - 1) = 2 * w * g i) : ∀ i, g i = 0 := by
  have key : ∀ i : ℤ, g i = 0 ∧ g (i + 1) = 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (n + 1)
      rw [add_sub_cancel_right, ih.1, ih.2] at h
      linarith
    | pred n ih =>
      have h := hrec (-(n : ℤ))
      rw [ih.1, ih.2] at h
      refine ⟨by linarith, ?_⟩
      rw [sub_add_cancel]; exact ih.1
  exact fun i => (key i).1

lemma coef_nonneg (A B r : ℝ) (hr : 1 < r)
    (h : ∀ n : ℕ, 0 ≤ A * r ^ n + B * (r ^ n)⁻¹) : 0 ≤ A := by
  by_contra hA
  push Not at hA
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|B| / (-A)) hr
  have hn' : |B| < r ^ n * (-A) := by rwa [div_lt_iff₀ (by linarith)] at hn
  have h1 : 1 ≤ r ^ n := one_le_pow₀ hr.le
  have h2 : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 0 < (r ^ n)⁻¹ := by positivity
  have h4 : B * (r ^ n)⁻¹ ≤ |B| := by
    calc B * (r ^ n)⁻¹ ≤ |B| * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self B) h3.le
      _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
      _ = |B| := mul_one _
  have h5 := h n
  linarith

lemma exists_r (w : ℝ) (hw : 1 < w) : ∃ r : ℝ, 1 < r ∧ r⁻¹ = 2 * w - r := by
  have hw2 : 0 ≤ w ^ 2 - 1 := by nlinarith
  have hq0 : 0 ≤ Real.sqrt (w ^ 2 - 1) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hw2
  refine ⟨w + Real.sqrt (w ^ 2 - 1), by linarith, ?_⟩
  apply inv_eq_of_mul_eq_one_right
  linear_combination -hq2

lemma exists_AB (r a0 a1 : ℝ) (hr : 1 < r) :
    ∃ A B : ℝ, A + B = a0 ∧ A * r + B * r⁻¹ = a1 := by
  have hr0 : r ≠ 0 := by linarith
  have hD : r ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨(a1 * r - a0) / (r ^ 2 - 1), r * (a0 * r - a1) / (r ^ 2 - 1), ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

lemma closed_of_TN_plus (a : ℤ → ℝ) (h : TN (plus a)) :
    ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
  have hpos : ∀ i, 0 ≤ a i := by
    intro i
    have h1 := TN_entry h i 0
    simp only [plus, add_zero, sub_zero] at h1
    linarith
  have hs : ∀ i i', i < i' →
      a i * (a (i' + 1) + a (i' - 1)) = (a (i + 1) + a (i - 1)) * a i' := by
    intro i i' hii
    have h1 := TN_two h hii (show (0 : ℤ) < 1 by norm_num)
    have h2 := TN_two h hii (show (-1 : ℤ) < 0 by norm_num)
    simp only [plus, add_zero, sub_zero, ← sub_eq_add_neg, sub_neg_eq_add] at h1 h2
    linarith
  have hs' : ∀ i i', a i * (a (i' + 1) + a (i' - 1)) = (a (i + 1) + a (i - 1)) * a i' := by
    intro i i'
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · exact hs _ _ hlt
    · ring
    · have h1 := hs _ _ hlt
      linarith
  by_cases hz : ∀ i, a i = 0
  · exact ⟨1, 0, 0, le_refl _, le_refl _, le_refl _, fun i => by rw [hz]; simp⟩
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  have hi0pos : 0 < a i0 := lt_of_le_of_ne (hpos i0) (Ne.symm hi0)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (a (i0 + 1) + a (i0 - 1)) / (2 * a i0) := ⟨_, rfl⟩
  have hrec : ∀ i, a (i + 1) + a (i - 1) = 2 * w * a i := by
    intro i
    have h1 := hs' i0 i
    rw [hw]
    field_simp
    linarith
  by_cases hw1 : w ≤ 1
  · have hconst := concave_const a hpos (by
      intro i
      rw [hrec]
      nlinarith [hpos i])
    exact ⟨1, a 0, 0, le_refl _, hpos 0, le_refl _, fun i => by rw [hconst i]; simp⟩
  push Not at hw1
  obtain ⟨r, hr1, hinv⟩ := exists_r w hw1
  have hr0 : r ≠ 0 := by linarith
  obtain ⟨A, B, hAB0, hAB1⟩ := exists_AB r (a 0) (a 1) hr1
  have hcl : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
    have hg := rec_zero (fun i => a i - (A * r ^ i + B * r ^ (-i))) w
      (by simp; linarith) (by simp; linarith) (by
        intro i
        obtain ⟨e1, e2, e3, e4⟩ := zp r hr0 i 1
        simp only [zpow_one] at e1 e2 e3 e4
        rw [e1, e2, e3, e4, zpow_neg, hinv]
        linear_combination hrec i)
    intro i
    have h1 := hg i
    linarith
  refine ⟨r, A, B, hr1.le, ?_, ?_, hcl⟩
  · apply coef_nonneg A B r hr1
    intro n
    have h1 := hpos n
    rw [hcl, zpow_neg, zpow_natCast] at h1
    exact h1
  · apply coef_nonneg B A r hr1
    intro n
    have h1 := hpos (-(n : ℤ))
    rw [hcl, neg_neg, zpow_neg, zpow_natCast] at h1
    linarith

-- Conjunct 2

lemma per_of_TN_minus (a : ℤ → ℝ) (h : TN (minus a)) : ∀ i : ℤ, a (i + 2) = a i := by
  intro i
  have h1 := TN_entry h (i + 1) 1
  have h2 := TN_entry h (i + 1) (-1)
  simp only [minus, ← sub_eq_add_neg, sub_neg_eq_add, add_sub_cancel_right] at h1 h2
  have e : i + 2 = i + 1 + 1 := by ring
  rw [e]
  linarith

lemma per_mul (a : ℤ → ℝ) (hper : ∀ i : ℤ, a (i + 2) = a i) :
    ∀ i j : ℤ, a (i + 2 * j) = a i := by
  intro i j
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : i + 2 * ((n : ℤ) + 1) = i + 2 * n + 2 := by ring
    rw [e, hper, ih]
  | pred n ih =>
    have h := hper (i + 2 * (-(n : ℤ) - 1))
    have e : i + 2 * (-(n : ℤ) - 1) + 2 = i + 2 * (-(n : ℤ)) := by ring
    rw [e] at h
    rw [← h, ih]

lemma TN_minus_of_per (a : ℤ → ℝ) (hper : ∀ i : ℤ, a (i + 2) = a i) : TN (minus a) := by
  have key := TN_aux (ι := ℤ) (κ := ℤ) 0 (fun _ => 0) (fun _ => 0)
    (by intro i j; simp) (by intro i i' j j' _ _; simp)
  have e : minus a = fun i j => 0 + (fun _ : ℤ => (0 : ℝ)) i * (fun _ : ℤ => (0 : ℝ)) j := by
    funext i j
    have h := per_mul a hper (i - j) j
    have e1 : i - j + 2 * j = i + j := by ring
    rw [e1] at h
    simp [minus, h]
  rw [e]
  exact key

lemma hasSum_per (a : ℤ → ℝ) (hper : ∀ i : ℤ, a (i + 2) = a i) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg z) hz (by norm_num)
  have g := hasSum_geometric_of_abs_lt_one hz2
  have he : HasSum (fun k : ℕ => a ((2 * k : ℕ) : ℤ) * z ^ (2 * k)) (a 0 * (1 - z ^ 2)⁻¹) := by
    have e : (fun k : ℕ => a ((2 * k : ℕ) : ℤ) * z ^ (2 * k)) =
        fun k : ℕ => a 0 * (z ^ 2) ^ k := by
      funext k
      have h := per_mul a hper 0 k
      rw [zero_add] at h
      push_cast
      rw [h, pow_mul]
    rw [e]
    exact g.mul_left _
  have ho : HasSum (fun k : ℕ => a ((2 * k + 1 : ℕ) : ℤ) * z ^ (2 * k + 1))
      (a 1 * z * (1 - z ^ 2)⁻¹) := by
    have e : (fun k : ℕ => a ((2 * k + 1 : ℕ) : ℤ) * z ^ (2 * k + 1)) =
        fun k : ℕ => a 1 * z * (z ^ 2) ^ k := by
      funext k
      have h := per_mul a hper 1 k
      push_cast
      rw [add_comm (2 * (k : ℤ)) 1, h, pow_succ, pow_mul]
      ring
    rw [e]
    exact g.mul_left _
  have e : (a 0 + a 1 * z) / (1 - z ^ 2) = a 0 * (1 - z ^ 2)⁻¹ + a 1 * z * (1 - z ^ 2)⁻¹ := by
    ring
  rw [e]
  exact HasSum.even_add_odd (f := fun n : ℕ => a (n : ℤ) * z ^ n) he ho

-- Conjunct 3

lemma not_summable_of_ge (f : ℤ → ℝ) (c : ℝ) (hc : 0 < c) (g : ℕ → ℤ)
    (hg : Function.Injective g) (h : ∀ n, c ≤ f (g n)) : ¬ Summable f := by
  intro hs
  have h1 := (hs.comp_injective hg).tendsto_atTop_zero
  have h2 : c ≤ 0 := ge_of_tendsto' h1 (fun n => h n)
  linarith

lemma inj_pos : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => by simpa using h

lemma inj_neg : Function.Injective (fun n : ℕ => -(n : ℤ)) := fun _ _ h => by simpa using h

lemma not_summable_geo (f : ℤ → ℝ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (h : ∀ i : ℤ, c * q ^ i ≤ f i) : ¬ Summable f := by
  by_cases h1 : 1 ≤ q
  · apply not_summable_of_ge f c hc (fun n : ℕ => (n : ℤ)) inj_pos
    intro n
    have h2 := h n
    rw [zpow_natCast] at h2
    have h3 : 1 ≤ q ^ n := one_le_pow₀ h1
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * q ^ n := mul_le_mul_of_nonneg_left h3 hc.le
      _ ≤ f n := h2
  · push Not at h1
    apply not_summable_of_ge f c hc (fun n : ℕ => -(n : ℤ)) inj_neg
    intro n
    have h2 := h (-(n : ℤ))
    rw [zpow_neg, zpow_natCast] at h2
    have h3 : q ^ n ≤ 1 := pow_le_one₀ hq.le h1.le
    have h4 : 1 ≤ (q ^ n)⁻¹ := (one_le_inv₀ (by positivity)).2 h3
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (q ^ n)⁻¹ := mul_le_mul_of_nonneg_left h4 hc.le
      _ ≤ f (-(n : ℤ)) := h2

lemma lc_not_summable (b : ℤ → ℝ) (hb : ∀ i, 0 < b i)
    (hlc : ∀ m, b m ^ 2 ≤ b (m - 1) * b (m + 1)) : ¬ Summable b := by
  by_cases h01 : b 0 ≤ b 1
  · have key : ∀ n : ℕ, b n ≤ b (n + 1) := by
      intro n
      induction n with
      | zero => simpa using h01
      | succ n ih =>
        have h := hlc ((n : ℤ) + 1)
        rw [add_sub_cancel_right] at h
        have h1 := hb ((n : ℤ) + 1)
        have h2 := hb ((n : ℤ) + 1 + 1)
        push_cast
        by_contra hlt
        push Not at hlt
        nlinarith [mul_nonneg (sub_nonneg.2 ih) h2.le, mul_pos (sub_pos.2 hlt) h1]
    have key2 : ∀ n : ℕ, b 0 ≤ b n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := key n
        push_cast
        linarith
    exact not_summable_of_ge b (b 0) (hb 0) (fun n : ℕ => (n : ℤ)) inj_pos key2
  · push Not at h01
    have key : ∀ n : ℕ, b (-(n : ℤ) + 1) ≤ b (-(n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using h01.le
      | succ n ih =>
        have h := hlc (-(n : ℤ))
        have h1 := hb (-(n : ℤ))
        have h2 := hb (-(n : ℤ) - 1)
        have e1 : -(((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by push_cast; ring
        have e2 : -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by push_cast; ring
        rw [e1, e2]
        by_contra hlt
        push Not at hlt
        nlinarith [mul_nonneg (sub_nonneg.2 ih) h2.le, mul_pos (sub_pos.2 hlt) h1]
    have key2 : ∀ n : ℕ, b 0 ≤ b (-(n : ℤ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := key (n + 1)
        have e1 : -(((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by push_cast; ring
        rw [e1] at h
        linarith
    exact not_summable_of_ge b (b 0) (hb 0) (fun n : ℕ => -(n : ℤ)) inj_neg key2

lemma pos_all (a : ℤ → ℝ) (hpos : ∀ i, 0 ≤ a i)
    (hlc : ∀ m, a m ^ 2 ≤ a (m - 1) * a (m + 1)) (i0 : ℤ) (h0 : 0 < a i0) :
    ∀ i, 0 < a i := by
  have step : ∀ m, 0 < a m → 0 < a (m - 1) ∧ 0 < a (m + 1) := by
    intro m hm
    have h := hlc m
    have h1 := hpos (m - 1)
    have h2 := hpos (m + 1)
    have h3 : 0 < a (m - 1) * a (m + 1) := lt_of_lt_of_le (pow_pos hm 2) h
    constructor
    · rcases h1.lt_or_eq with h4 | h4
      · exact h4
      · rw [← h4] at h3
        simp at h3
    · rcases h2.lt_or_eq with h4 | h4
      · exact h4
      · rw [← h4] at h3
        simp at h3
  have key : ∀ j : ℤ, 0 < a (i0 + j) := by
    intro j
    induction j using Int.induction_on with
    | zero => simpa using h0
    | succ n ih =>
      have h := (step _ ih).2
      rwa [add_assoc] at h
    | pred n ih =>
      have h := (step _ ih).1
      rwa [add_sub_assoc] at h
  intro i
  have h := key (i - i0)
  have e : i0 + (i - i0) = i := by ring
  rwa [e] at h

lemma hankel_not_summable (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0) (h : TN (HankelPlain.hankel a))
    (z : ℝ) (hz : 0 < z) : ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  have hpos : ∀ i, 0 ≤ a i := by
    intro i
    have h1 := TN_entry h i 0
    simpa [HankelPlain.hankel] using h1
  have hlc : ∀ m, a m ^ 2 ≤ a (m - 1) * a (m + 1) := by
    intro m
    have h1 := TN_two h (show m - 1 < m by linarith) (show (0 : ℤ) < 1 by norm_num)
    simp only [HankelPlain.hankel, add_zero, sub_add_cancel] at h1
    rw [sq]
    linarith
  obtain ⟨i0, hi0⟩ := hne
  have hall := pos_all a hpos hlc i0 (lt_of_le_of_ne (hpos i0) (Ne.symm hi0))
  apply lc_not_summable
  · intro i
    exact mul_pos (abs_pos.2 (hall i).ne') (zpow_pos hz i)
  · intro m
    show (|a m| * z ^ m) ^ 2 ≤ |a (m - 1)| * z ^ (m - 1) * (|a (m + 1)| * z ^ (m + 1))
    obtain ⟨e1, e2, _, _⟩ := zp z hz.ne' m 1
    simp only [zpow_one] at e1 e2
    rw [e1, e2, abs_of_pos (hall m), abs_of_pos (hall _), abs_of_pos (hall _)]
    have h1 := hlc m
    have hx := zpow_pos hz m
    have e3 : a (m - 1) * (z ^ m * z⁻¹) * (a (m + 1) * (z ^ m * z)) =
        a (m - 1) * a (m + 1) * (z ^ m) ^ 2 := by
      field_simp
    rw [e3, mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma plus_not_summable (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0) (h : TN (plus a))
    (z : ℝ) (hz : 0 < z) : ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  obtain ⟨r, A, B, hr, hA, hB, hcl⟩ := closed_of_TN_plus a h
  have hr0 : 0 < r := by linarith
  have hpos : ∀ i, 0 ≤ a i := by
    intro i
    rw [hcl]
    exact add_nonneg (mul_nonneg hA (zpow_pos hr0 i).le) (mul_nonneg hB (zpow_pos hr0 _).le)
  have hAB : 0 < A ∨ 0 < B := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hne
    apply hi
    have hA0 : A = 0 := le_antisymm hcon.1 hA
    have hB0 : B = 0 := le_antisymm hcon.2 hB
    rw [hcl, hA0, hB0]
    simp
  rcases hAB with hA' | hB'
  · apply not_summable_geo _ A (r * z) hA' (mul_pos hr0 hz)
    intro i
    show A * (r * z) ^ i ≤ |a i| * z ^ i
    rw [mul_zpow, abs_of_nonneg (hpos i), hcl, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hz i).le
    have h1 := mul_nonneg hB (zpow_pos hr0 (-i)).le
    linarith
  · apply not_summable_geo _ B (r⁻¹ * z) hB' (mul_pos (inv_pos.2 hr0) hz)
    intro i
    show B * (r⁻¹ * z) ^ i ≤ |a i| * z ^ i
    rw [mul_zpow, abs_of_nonneg (hpos i), hcl, ← mul_assoc, inv_zpow, ← zpow_neg]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hz i).le
    have h1 := mul_nonneg hA (zpow_pos hr0 i).le
    linarith

lemma minus_not_summable (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0) (h : TN (minus a))
    (z : ℝ) (hz : 0 < z) : ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  have hper := per_of_TN_minus a h
  obtain ⟨i0, hi0⟩ := hne
  intro hs
  have hinj : Function.Injective (fun j : ℤ => i0 + 2 * j) := by
    intro x y hxy
    have hxy' : i0 + 2 * x = i0 + 2 * y := hxy
    omega
  have hs' := hs.comp_injective hinj
  refine not_summable_geo _ (|a i0| * z ^ i0) (z ^ 2)
    (mul_pos (abs_pos.2 hi0) (zpow_pos hz i0)) (by positivity) ?_ hs'
  intro j
  show |a i0| * z ^ i0 * (z ^ 2) ^ j ≤ |a (i0 + 2 * j)| * z ^ (i0 + 2 * j)
  have e2 : z ^ (2 : ℤ) = z ^ (2 : ℕ) := by norm_cast
  have e3 : |a (i0 + 2 * j)| * z ^ (i0 + 2 * j) = |a i0| * z ^ i0 * (z ^ 2) ^ j := by
    rw [per_mul a hper i0 j, zpow_add₀ hz.ne', zpow_mul, e2, mul_assoc]
  exact le_of_eq e3.symm

-- Conjunct 4

lemma mono_aux {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x + x⁻¹ ≤ y + y⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e : y + y⁻¹ - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by
    field_simp
    ring
  have h1 : 0 ≤ (y - x) * (x * y - 1) / (x * y) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

lemma TN_pos_neg (c A B r : ℝ) (a : ℤ → ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr0 : 0 < r := by linarith
  constructor
  · rintro ⟨_, hneg⟩
    have h1 := TN_entry hneg 0 1
    have h2 : negKernel a 0 1 = 0 + (A * r ^ ((0 : ℕ) : ℤ) - B * r ^ (-((0 : ℕ) : ℤ))) *
        (r ^ ((1 : ℕ) : ℤ) - r ^ (-((1 : ℕ) : ℤ))) :=
      minus_closed c A B r hr0.ne' a ha _ _
    rw [h2] at h1
    simp only [Nat.cast_zero, Nat.cast_one, zpow_zero, zpow_one, neg_zero, zpow_neg, mul_one,
      zero_add] at h1
    have h3 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < r - r⁻¹ by linarith)]
  · intro hBA
    have hA : 0 ≤ A := le_trans hB hBA
    have hx : ∀ n : ℕ, 1 ≤ r ^ (n : ℤ) := by
      intro n
      rw [zpow_natCast]
      exact one_le_pow₀ hr.le
    have hxm : ∀ m n : ℕ, m < n → r ^ (m : ℤ) ≤ r ^ (n : ℤ) := by
      intro m n hmn
      rw [zpow_natCast, zpow_natCast]
      exact pow_le_pow_right₀ hr.le hmn.le
    constructor
    · have e : posKernel a = fun i j : ℕ => 2 * c +
          (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) + r ^ (-(j : ℤ))) := by
        funext i j
        exact plus_closed c A B r hr0.ne' a ha _ _
      rw [e]
      apply TN_aux (2 * c) (fun i : ℕ => A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ)))
        (fun j : ℕ => r ^ (j : ℤ) + r ^ (-(j : ℤ)))
      · intro i j
        have hu : 0 ≤ A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ)) :=
          add_nonneg (mul_nonneg hA (zpow_pos hr0 _).le) (mul_nonneg hB (zpow_pos hr0 _).le)
        have hv : 0 ≤ r ^ (j : ℤ) + r ^ (-(j : ℤ)) :=
          (add_pos (zpow_pos hr0 _) (zpow_pos hr0 _)).le
        have h1 := mul_nonneg hu hv
        show 0 ≤ 2 * c + (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))
        linarith
      · intro i i' j j' hi hj
        show 0 ≤ 2 * c * (((A * r ^ (i' : ℤ) + B * r ^ (-(i' : ℤ))) -
          (A * r ^ (i : ℤ) + B * r ^ (-(i : ℤ)))) *
          ((r ^ (j' : ℤ) + r ^ (-(j' : ℤ))) - (r ^ (j : ℤ) + r ^ (-(j : ℤ)))))
        have hV := mono_aux (hx j) (hxm j j' hj)
        have hU0 := mono_aux (hx i) (hxm i i' hi)
        simp only [zpow_neg]
        have hU : 0 ≤ A * r ^ (i' : ℤ) + B * (r ^ (i' : ℤ))⁻¹ -
            (A * r ^ (i : ℤ) + B * (r ^ (i : ℤ))⁻¹) := by
          nlinarith [mul_nonneg hB (sub_nonneg.2 hU0),
            mul_nonneg (sub_nonneg.2 hBA) (sub_nonneg.2 (hxm i i' hi))]
        exact mul_nonneg (by linarith) (mul_nonneg hU (by linarith))
    · have e : negKernel a = fun i j : ℕ => 0 +
          (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) := by
        funext i j
        exact minus_closed c A B r hr0.ne' a ha _ _
      rw [e]
      apply TN_aux 0 (fun i : ℕ => A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ)))
        (fun j : ℕ => r ^ (j : ℤ) - r ^ (-(j : ℤ)))
      · intro i j
        show 0 ≤ 0 + (A * r ^ (i : ℤ) - B * r ^ (-(i : ℤ))) * (r ^ (j : ℤ) - r ^ (-(j : ℤ)))
        have hxi := hx i
        have hxj := hx j
        have hi1 : (r ^ (i : ℤ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxi
        have hj1 : (r ^ (j : ℤ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxj
        have hu : 0 ≤ A * r ^ (i : ℤ) - B * (r ^ (i : ℤ))⁻¹ := by
          nlinarith [mul_nonneg hA (sub_nonneg.2 hxi), mul_nonneg hB (sub_nonneg.2 hi1)]
        have hv : 0 ≤ r ^ (j : ℤ) - (r ^ (j : ℤ))⁻¹ := by linarith
        have h1 := mul_nonneg hu hv
        simp only [zpow_neg]
        linarith
      · intro i i' j j' _ _
        simp

-- Conjunct 5

lemma example_closed : ∀ i : ℤ, exampleSeq i = 1 + 1 * (2 : ℝ) ^ i + 0 * (2 : ℝ) ^ (-i) := by
  intro i
  simp [exampleSeq]

lemma example_plus : ¬ TN (plus exampleSeq) := by
  intro h
  have h1 := TN_two h (show (0 : ℤ) < 1 by norm_num) (show (-1 : ℤ) < 0 by norm_num)
  simp only [plus, exampleSeq] at h1
  norm_num at h1

lemma example_minus : ¬ TN (minus exampleSeq) := by
  intro h
  have h1 := TN_entry h 0 (-1)
  simp only [minus, exampleSeq] at h1
  norm_num at h1

end OMAHelp396914

theorem OMA.solution : type_of% @OMA.S_mo_396914.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro h
      obtain ⟨r, A, B, hr, hA, hB, hcl⟩ := OMAHelp396914.closed_of_TN_plus a h
      exact ⟨r, A, B, hr, hA, hB, hcl,
        fun z h1 h2 => OMAHelp396914.hasSum_closed a r A B hcl z h1 h2⟩
    · rintro ⟨r, A, B, hr, hA, hB, hcl, _⟩
      exact OMAHelp396914.TN_plus_of_closed a r A B hr hA hB hcl
  · intro a
    constructor
    · intro h
      have hper := OMAHelp396914.per_of_TN_minus a h
      exact ⟨hper, fun z hz => OMAHelp396914.hasSum_per a hper z hz⟩
    · rintro ⟨hper, _⟩
      exact OMAHelp396914.TN_minus_of_per a hper
  · intro a hne h z hz
    rcases h with h | h | h
    · exact OMAHelp396914.hankel_not_summable a hne h z hz
    · exact OMAHelp396914.plus_not_summable a hne h z hz
    · exact OMAHelp396914.minus_not_summable a hne h z hz
  · intro c A B r a hc hB hr ha
    exact OMAHelp396914.TN_pos_neg c A B r a hc hB hr ha
  · have h := (OMAHelp396914.TN_pos_neg 1 1 0 2 OMA.S_mo_396914.HankelOneSided.exampleSeq
      (by norm_num) (le_refl _) (by norm_num) OMAHelp396914.example_closed).2 (by norm_num)
    exact ⟨h.1, h.2, OMAHelp396914.example_plus, OMAHelp396914.example_minus⟩
