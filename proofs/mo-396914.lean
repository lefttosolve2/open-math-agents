import OMAStatements.S_mo_396914
import Mathlib

namespace OMA.X_mo_396914

open OMA.S_mo_396914 HankelMinors HankelOneSided

lemma det_lowrank {k p : ℕ} (hk : p < k) (U : Matrix (Fin k) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) : (U * V).det = 0 := by
  by_contra h
  have h1 : (U * V).rank = k := by
    have := Matrix.rank_of_isUnit (U * V) ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    simpa using this
  have h2 : (U * V).rank ≤ p := by
    have := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)
    simpa using this
  omega

lemma sm2 {ι : Type*} [Preorder ι] {a b : ι} (h : a < b) : StrictMono ![a, b] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

lemma tn_entry {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M)
    (i : ι) (j : κ) : 0 ≤ M i j := by
  have := h 1 (fun _ => i) (fun _ => j) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
  change 0 ≤ Matrix.det (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => M i j) at this
  rwa [Matrix.det_unique] at this

lemma tn_two {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M)
    {i1 i2 : ι} {j1 j2 : κ} (hi : i1 < i2) (hj : j1 < j2) :
    M i1 j2 * M i2 j1 ≤ M i1 j1 * M i2 j2 := by
  have := h 2 ![i1, i2] ![j1, j2] (sm2 hi) (sm2 hj)
  change 0 ≤ Matrix.det (Matrix.of fun (a : Fin 2) (b : Fin 2) => M (![i1, i2] a) (![j1, j2] b)) at this
  rw [Matrix.det_fin_two] at this
  simp at this
  linarith

lemma tn_rank1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) : TN (fun i j => u i * v j) := by
  intro k rows cols _ _
  change 0 ≤ (Matrix.of fun i j => u (rows i) * v (cols j)).det
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_unique]; exact mul_nonneg (hu _) (hv _)
  · have : (Matrix.of fun i j => u (rows i) * v (cols j) : Matrix (Fin k) (Fin k) ℝ) =
        (Matrix.of fun i (_ : Fin 1) => u (rows i)) * (Matrix.of fun (_ : Fin 1) j => v (cols j)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, det_lowrank (by omega)]

lemma tn_rank2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (c : ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (hc : 0 ≤ c) (hf : Monotone f) (hg : Monotone g) (hpos : ∀ i j, 0 ≤ c + f i * g j) :
    TN (fun i j => c + f i * g j) := by
  intro k rows cols hr hcl
  change 0 ≤ (Matrix.of fun i j => c + f (rows i) * g (cols j)).det
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_unique]; exact hpos _ _
    · rw [Matrix.det_fin_two]
      have h1 := hf (hr.monotone (show (0 : Fin 2) ≤ 1 by decide))
      have h2 := hg (hcl.monotone (show (0 : Fin 2) ≤ 1 by decide))
      have e : (c + f (rows 0) * g (cols 0)) * (c + f (rows 1) * g (cols 1)) -
          (c + f (rows 0) * g (cols 1)) * (c + f (rows 1) * g (cols 0)) =
          c * ((f (rows 1) - f (rows 0)) * (g (cols 1) - g (cols 0))) := by ring
      simp only [Matrix.of_apply]
      rw [e]
      exact mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  · have : (Matrix.of fun i j => c + f (rows i) * g (cols j) : Matrix (Fin k) (Fin k) ℝ) =
        (Matrix.of fun i (l : Fin 2) => if l = 0 then 1 else f (rows i)) *
          (Matrix.of fun (l : Fin 2) j => if l = 0 then c else g (cols j)) := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, det_lowrank (by omega)]

lemma ns_nat (g : ℤ → ℝ) (hs : Summable g) (c : ℝ) (hc : 0 < c) (hg : ∀ n : ℕ, c ≤ g n) :
    False := by
  have h1 : Summable (g ∘ (fun n : ℕ => (n : ℤ))) := hs.comp_injective Nat.cast_injective
  have h2 := h1.tendsto_atTop_zero
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hc)).exists
  have := hg n
  simp only [Function.comp] at hn
  linarith

lemma ns_neg (g : ℤ → ℝ) (hs : Summable g) (c : ℝ) (hc : 0 < c) (hg : ∀ n : ℕ, c ≤ g (-n)) :
    False := by
  have hi : Function.Injective (fun n : ℕ => -(n : ℤ)) := by
    intro x y h; simpa using h
  have h1 : Summable (g ∘ (fun n : ℕ => -(n : ℤ))) := hs.comp_injective hi
  have h2 := h1.tendsto_atTop_zero
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hc)).exists
  have := hg n
  simp only [Function.comp] at hn
  linarith

lemma ns_geom (g : ℤ → ℝ) (hs : Summable g) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hg : ∀ i : ℤ, c * q ^ i ≤ g i) : False := by
  rcases le_or_gt 1 q with h1 | h1
  · refine ns_nat g hs c hc fun n => le_trans ?_ (hg n)
    rw [zpow_natCast]
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ h1)
  · refine ns_neg g hs c hc fun n => le_trans ?_ (hg (-n))
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ (one_le_inv₀ hq |>.2 h1.le))


lemma per2 (a : ℤ → ℝ) (h : ∀ i, a (i + 2) = a i) : ∀ m x : ℤ, a (x + 2 * m) = a x := by
  intro m
  refine Int.induction_on m ?_ ?_ ?_
  · intro x; simp
  · intro k ih x
    rw [show x + 2 * ((k : ℤ) + 1) = (x + 2 * k) + 2 by ring, h, ih]
  · intro k ih x
    have := h (x + 2 * (-(k : ℤ) - 1))
    rw [show x + 2 * (-(k : ℤ) - 1) + 2 = x + 2 * (-(k : ℤ)) by ring, ih] at this
    exact this.symm

lemma minus_iff (a : ℤ → ℝ) : TN (minus a) ↔ ∀ i, a (i + 2) = a i := by
  constructor
  · intro h i
    have h1 := tn_entry h (i + 1) 1
    have h2 := tn_entry h (i + 1) (-1)
    simp only [minus] at h1 h2
    rw [show i + 1 + 1 = i + 2 by ring, show i + 1 - 1 = i by ring] at h1
    rw [show i + 1 + -1 = i by ring, show i + 1 - -1 = i + 2 by ring] at h2
    linarith
  · intro h
    have hz : minus a = fun i j => (0 : ℝ) * 0 := by
      funext i j
      simp only [minus, mul_zero]
      have := per2 a h j (i - j)
      rw [show i - j + 2 * j = i + j by ring] at this
      rw [this, sub_self]
    rw [hz]
    exact tn_rank1 (fun _ : ℤ => (0 : ℝ)) (fun _ : ℤ => (0 : ℝ)) (fun _ => le_rfl) (fun _ => le_rfl)

lemma minus_sum (a : ℤ → ℝ) (h : ∀ i, a (i + 2) = a i) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => a n * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz two_ne_zero
  have hg := hasSum_geometric_of_abs_lt_one hz2
  have he : HasSum (fun k : ℕ => (fun n : ℕ => a n * z ^ n) (2 * k)) (a 0 * (1 - z ^ 2)⁻¹) := by
    have e : (fun k : ℕ => (fun n : ℕ => a n * z ^ n) (2 * k)) = fun k => a 0 * (z ^ 2) ^ k := by
      funext k
      simp only
      rw [← pow_mul]
      have := per2 a h k 0
      push_cast
      rw [zero_add] at this
      rw [this]
    rw [e]; exact hg.mul_left _
  have ho : HasSum (fun k : ℕ => (fun n : ℕ => a n * z ^ n) (2 * k + 1)) (a 1 * z * (1 - z ^ 2)⁻¹) := by
    have e : (fun k : ℕ => (fun n : ℕ => a n * z ^ n) (2 * k + 1)) = fun k => a 1 * z * (z ^ 2) ^ k := by
      funext k
      simp only
      rw [← pow_mul, pow_succ]
      have := per2 a h k 1
      push_cast
      rw [show (1 : ℤ) + 2 * k = 2 * k + 1 by ring] at this
      rw [this]; ring
    rw [e]; exact hg.mul_left _
  have := HasSum.even_add_odd (f := fun n : ℕ => a n * z ^ n) he ho
  have e2 : (a 0 + a 1 * z) / (1 - z ^ 2) = a 0 * (1 - z ^ 2)⁻¹ + a 1 * z * (1 - z ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [e2]; exact this

lemma plus_symm (a : ℤ → ℝ) (i j : ℤ) : plus a i (-j) = plus a i j := by
  unfold plus
  rw [show i + -j = i - j by ring, show i - -j = i + j by ring, add_comm]

lemma plus_minor (a : ℤ → ℝ) (h : TN (plus a)) (i1 i2 j1 j2 : ℤ) :
    plus a i1 j1 * plus a i2 j2 = plus a i1 j2 * plus a i2 j1 := by
  have key : ∀ i1 i2 j1 j2 : ℤ, i1 < i2 → j1 < j2 →
      plus a i1 j1 * plus a i2 j2 = plus a i1 j2 * plus a i2 j1 := by
    intro i1 i2 j1 j2 hi hj
    have h1 := tn_two h hi hj
    have h2 := tn_two h hi (neg_lt_neg hj)
    rw [plus_symm, plus_symm, plus_symm, plus_symm] at h2
    linarith
  rcases lt_trichotomy i1 i2 with hi | rfl | hi <;> rcases lt_trichotomy j1 j2 with hj | rfl | hj
  · exact key _ _ _ _ hi hj
  · ring
  · have := key _ _ _ _ hi hj
    first | linear_combination this | linear_combination -this
  · ring
  · ring
  · ring
  · have := key _ _ _ _ hi hj
    first | linear_combination this | linear_combination -this
  · ring
  · have := key _ _ _ _ hi hj
    first | linear_combination this | linear_combination -this

lemma rec_zero (e : ℤ → ℝ) (t : ℝ) (h : ∀ i, e (i + 1) + e (i - 1) = t * e i) (h0 : e 0 = 0)
    (h1 : e 1 = 0) : ∀ i, e i = 0 := by
  have key : ∀ i, e i = 0 ∧ e (i + 1) = 0 := by
    intro i
    refine Int.induction_on i ⟨h0, by simpa using h1⟩ ?_ ?_
    · intro k ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have := h ((k : ℤ) + 1)
      rw [show (k : ℤ) + 1 - 1 = k by ring, ha, hb] at this
      linarith
    · intro k ⟨ha, hb⟩
      refine ⟨?_, by rw [show -(k : ℤ) - 1 + 1 = -k by ring]; exact ha⟩
      have := h (-(k : ℤ))
      rw [show -(k : ℤ) - 1 = -k - 1 by ring, ha, hb] at this
      linarith
  exact fun i => (key i).1

lemma form_sum (a : ℤ → ℝ) (r A B : ℝ) (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) (z : ℝ)
    (h1 : |r * z| < 1) (h2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => a n * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have e : (fun n : ℕ => a n * z ^ n) = fun n => A * (r * z) ^ n + B * (r⁻¹ * z) ^ n := by
    funext n; rw [ha, zpow_neg, zpow_natCast, mul_pow, mul_pow, inv_pow]; ring
  rw [e, div_eq_mul_inv, div_eq_mul_inv]
  exact ((hasSum_geometric_of_abs_lt_one h1).mul_left A).add
    ((hasSum_geometric_of_abs_lt_one h2).mul_left B)

lemma plus_tn (a : ℤ → ℝ) (r A B : ℝ) (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) : TN (plus a) := by
  have hr0 : r ≠ 0 := by positivity
  have hr0' : 0 ≤ r := by linarith
  have e : plus a = fun i j => (A * r ^ i + B * r ^ (-i)) * (r ^ j + r ^ (-j)) := by
    funext i j
    simp only [plus, ha, zpow_neg, zpow_add₀ hr0, zpow_sub₀ hr0]
    field_simp
    ring
  rw [e]
  exact tn_rank1 _ _ (fun i => add_nonneg (mul_nonneg hA (zpow_nonneg hr0' _))
    (mul_nonneg hB (zpow_nonneg hr0' _))) (fun j => add_nonneg (zpow_nonneg hr0' _) (zpow_nonneg hr0' _))


lemma plus_form (a : ℤ → ℝ) (h : TN (plus a)) :
    ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
  have apos : ∀ i, 0 ≤ a i := fun i => by
    have := tn_entry h i 0
    simp only [plus, add_zero, sub_zero] at this
    linarith
  by_cases hz : ∀ i, a i = 0
  · exact ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, fun i => by simp [hz i]⟩
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  have hpos : 0 < a i0 := lt_of_le_of_ne (apos i0) (Ne.symm hi0)
  set φ : ℤ → ℝ := fun j => plus a i0 j / a i0 with hφdef
  have hφ : ∀ i j, a (i + j) + a (i - j) = a i * φ j := by
    intro i j
    have := plus_minor a h i i0 j 0
    simp only [plus, add_zero, sub_zero] at this
    simp only [φ, plus]
    rw [mul_div_assoc', eq_div_iff hpos.ne']
    linear_combination (1 / 2 : ℝ) * this
  have φ0 : φ 0 = 2 := by
    have := hφ i0 0
    simp only [add_zero, sub_zero] at this
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have φnn : ∀ j, 0 ≤ φ j := fun j => div_nonneg (tn_entry h i0 j) hpos.le
  have dal : ∀ j k, φ (j + k) + φ (j - k) = φ j * φ k := by
    intro j k
    have e1 := hφ i0 (j + k)
    have e2 := hφ i0 (j - k)
    have e3 := hφ (i0 + j) k
    have e4 := hφ (i0 - j) k
    have e5 := hφ i0 j
    rw [show i0 + (j + k) = (i0 + j) + k by ring, show i0 - (j + k) = (i0 - j) - k by ring] at e1
    rw [show i0 + (j - k) = (i0 + j) - k by ring, show i0 - (j - k) = (i0 - j) + k by ring] at e2
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -e1 - e2 + e3 + e4 + φ k * e5
  set t := φ 1 with ht
  have hrec : ∀ i, a (i + 1) + a (i - 1) = t * a i := fun i => by rw [hφ i 1]; ring
  have ht2 : 2 ≤ t := by
    by_contra hlt
    push Not at hlt
    set x : ℕ → ℝ := fun n => φ (2 ^ n) with hx
    have hx0 : x 0 = t := by simp [x, t]
    have hxs : ∀ n, x (n + 1) = x n ^ 2 - 2 := by
      intro n
      have := dal (2 ^ n) (2 ^ n)
      rw [sub_self, φ0] at this
      simp only [x]
      rw [pow_succ, mul_two, sq]
      linarith
    have hxnn : ∀ n, 0 ≤ x n := fun n => φnn _
    have hxlt : ∀ n, x n < 2 := by
      intro n
      induction n with
      | zero => rw [hx0]; exact hlt
      | succ n ih => rw [hxs]; nlinarith [hxnn n]
    have hx1 : ∀ n, 1 ≤ x n := by
      intro n
      have := hxnn (n + 1)
      rw [hxs] at this
      nlinarith [hxnn n]
    have hd : ∀ n, (2 - t) * 3 ^ n ≤ 2 - x n := by
      intro n
      induction n with
      | zero => simp [hx0]
      | succ n ih =>
        rw [hxs, pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.2 (hxlt n).le) (sub_nonneg.2 (hx1 n))]
    have h2t : 0 < 2 - t := by linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / (2 - t)) (by norm_num : (1 : ℝ) < 3)
    have h1 := hd n
    have h2 := hxnn n
    rw [div_lt_iff₀ h2t] at hn
    nlinarith
  set s := Real.sqrt (t ^ 2 - 4) with hsdef
  have hs : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set r := (t + s) / 2 with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef]; linarith
  have hr0 : r ≠ 0 := by linarith
  have hrr : r * ((t - s) / 2) = 1 := by rw [hrdef]; linear_combination (-1 / 4 : ℝ) * hs
  have hrinv : r⁻¹ = (t - s) / 2 := inv_eq_of_mul_eq_one_right hrr
  have htr : t = r + r⁻¹ := by rw [hrinv, hrdef]; ring
  rcases eq_or_lt_of_le hr1 with hr1' | hr1'
  · have ht' : t = 2 := by rw [htr, ← hr1']; norm_num
    set D := a 1 - a 0 with hD
    have hlin : ∀ i : ℤ, a i = a 0 + D * i := by
      have := rec_zero (fun i => a i - (a 0 + D * i)) 2 ?_ (by simp) (by simp [D])
      · intro i; linarith [this i]
      · intro i
        have := hrec i
        rw [ht'] at this
        push_cast
        linear_combination this
    have hD0 : D = 0 := by
      by_contra hD0
      have hDabs : 0 < |D| := abs_pos.2 hD0
      obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / |D|)
      rw [div_lt_iff₀ hDabs] at hn
      rcases lt_or_gt_of_ne hD0 with hneg | hpos'
      · have := apos n
        rw [hlin] at this
        push_cast at this
        rw [abs_of_neg hneg] at hn
        nlinarith
      · have := apos (-n)
        rw [hlin] at this
        push_cast at this
        rw [abs_of_pos hpos'] at hn
        nlinarith
    exact ⟨1, a 0, 0, le_rfl, apos 0, le_rfl, fun i => by rw [hlin i, hD0]; simp⟩
  · have hrpos : 0 < r := by linarith
    have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1'
    have hden : r - r⁻¹ ≠ 0 := by linarith
    set A := (a 1 - a 0 * r⁻¹) / (r - r⁻¹) with hA
    set B := (a 0 * r - a 1) / (r - r⁻¹) with hB
    have hAB : A + B = a 0 := by
      rw [hA, hB, ← add_div, div_eq_iff hden]; ring
    have hAB1 : A * r + B * r⁻¹ = a 1 := by
      rw [hA, hB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]
      field_simp
      ring
    clear_value A B r s t φ
    have hform : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
      have := rec_zero (fun i => a i - (A * r ^ i + B * r ^ (-i))) t ?_ ?_ ?_
      · intro i; linarith [this i]
      · intro i
        have := hrec i
        rw [zpow_neg, zpow_neg, zpow_neg, zpow_add_one₀ hr0, zpow_sub_one₀ hr0]
        rw [htr] at this ⊢
        simp only [mul_inv, inv_inv]
        linear_combination this
      · simp only [zpow_zero, neg_zero, mul_one]
        linarith
      · simp only [zpow_one, zpow_neg]
        linarith
    have hAnn : 0 ≤ A := by
      by_contra hA0
      push Not at hA0
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|B| / (-A)) hr1'
      rw [div_lt_iff₀ (by linarith)] at hn
      have := apos n
      rw [hform, zpow_neg, zpow_natCast] at this
      have hp : 1 ≤ r ^ n := one_le_pow₀ hr1
      have hq : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
      have hq0 : 0 ≤ (r ^ n)⁻¹ := by positivity
      have hb : B * (r ^ n)⁻¹ ≤ |B| := by
        calc B * (r ^ n)⁻¹ ≤ |B| * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self B) hq0
          _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left hq (abs_nonneg B)
          _ = |B| := mul_one _
      nlinarith
    have hBnn : 0 ≤ B := by
      by_contra hB0
      push Not at hB0
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|A| / (-B)) hr1'
      rw [div_lt_iff₀ (by linarith)] at hn
      have := apos (-n)
      rw [hform, neg_neg, zpow_neg, zpow_natCast] at this
      have hp : 1 ≤ r ^ n := one_le_pow₀ hr1
      have hq : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
      have hq0 : 0 ≤ (r ^ n)⁻¹ := by positivity
      have hb : A * (r ^ n)⁻¹ ≤ |A| := by
        calc A * (r ^ n)⁻¹ ≤ |A| * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self A) hq0
          _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left hq (abs_nonneg A)
          _ = |A| := mul_one _
      nlinarith
    exact ⟨r, A, B, hr1, hAnn, hBnn, hform⟩


lemma part3 (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0)
    (hTN : TN (HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a)) (z : ℝ) (hz : 0 < z) :
    ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  intro hs
  obtain ⟨i0, hi0⟩ := hne
  rcases hTN with hH | hP | hM
  · have hnn : ∀ i, 0 ≤ a i := fun i => by
      have := tn_entry hH i 0
      simpa [HankelPlain.hankel] using this
    have logc : ∀ i : ℤ, a i ^ 2 ≤ a (i - 1) * a (i + 1) := by
      intro i
      have := tn_two hH (show i - 1 < i by omega) (show (0 : ℤ) < 1 by norm_num)
      simp only [HankelPlain.hankel, sub_add_cancel, add_zero] at this
      nlinarith
    have hpos0 : 0 < a i0 := lt_of_le_of_ne (hnn i0) (Ne.symm hi0)
    have step_up : ∀ i, 0 < a i → 0 < a (i + 1) := by
      intro i hi
      have := logc i
      by_contra hc
      have h0 : a (i + 1) = 0 := le_antisymm (not_lt.1 hc) (hnn _)
      rw [h0, mul_zero] at this
      nlinarith
    have step_down : ∀ i, 0 < a i → 0 < a (i - 1) := by
      intro i hi
      have := logc i
      by_contra hc
      have h0 : a (i - 1) = 0 := le_antisymm (not_lt.1 hc) (hnn _)
      rw [h0, zero_mul] at this
      nlinarith
    have allpos : ∀ i, 0 < a i := by
      intro i
      have key : ∀ m : ℤ, 0 < a (i0 + m) := by
        intro m
        refine Int.induction_on m (by simpa using hpos0) ?_ ?_
        · intro k hk
          have := step_up _ hk
          rwa [add_assoc] at this
        · intro k hk
          have := step_down _ hk
          rwa [show i0 + -(k : ℤ) - 1 = i0 + (-(k : ℤ) - 1) by ring] at this
      have := key (i - i0)
      rwa [add_sub_cancel] at this
    have hg : ∀ i, |a i| * z ^ i = a i * z ^ i := fun i => by rw [abs_of_pos (allpos i)]
    rcases le_or_gt (a 0) (a 1 * z) with hcase | hcase
    · have H : ∀ n : ℕ, a n ≤ a ((n : ℤ) + 1) * z := by
        intro n
        induction n with
        | zero => simpa using hcase
        | succ n ih =>
          have := logc ((n : ℤ) + 1)
          push_cast
          rw [show (n : ℤ) + 1 - 1 = n by ring] at this
          have p1 := allpos ((n : ℤ) + 1)
          have p2 := allpos ((n : ℤ) + 1 + 1)
          nlinarith [mul_le_mul_of_nonneg_right ih p2.le]
      have G : ∀ n : ℕ, a 0 ≤ (fun i : ℤ => |a i| * z ^ i) n := by
        intro n
        induction n with
        | zero => simp [abs_of_pos (allpos 0)]
        | succ n ih =>
          simp only [hg] at ih ⊢
          push_cast
          rw [zpow_add_one₀ hz.ne']
          have h1 := H n
          have h2 := zpow_pos hz (n : ℤ)
          nlinarith [mul_le_mul_of_nonneg_right h1 h2.le]
      exact ns_nat _ hs (a 0) (allpos 0) G
    · have H : ∀ n : ℕ, a (-(n : ℤ) + 1) * z ≤ a (-(n : ℤ)) := by
        intro n
        induction n with
        | zero => simpa using hcase.le
        | succ n ih =>
          have := logc (-(n : ℤ))
          push_cast
          rw [show -((n : ℤ) + 1) + 1 = -n by ring, show -((n : ℤ) + 1) = -n - 1 by ring]
          have q0 := allpos (-(n : ℤ))
          have q1 := allpos (-(n : ℤ) - 1)
          have q2 := allpos (-(n : ℤ) + 1)
          nlinarith [mul_le_mul_of_nonneg_left ih q1.le]
      have G : ∀ n : ℕ, a 0 ≤ (fun i : ℤ => |a i| * z ^ i) (-(n : ℤ)) := by
        intro n
        induction n with
        | zero => simp [abs_of_pos (allpos 0)]
        | succ n ih =>
          simp only [hg] at ih ⊢
          push_cast
          rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, zpow_sub_one₀ hz.ne']
          have h1 := H (n + 1)
          push_cast at h1
          rw [show -((n : ℤ) + 1) + 1 = -n by ring, show -((n : ℤ) + 1) = -n - 1 by ring] at h1
          have hzp := zpow_pos hz (-(n : ℤ))
          have hzi : 0 < z⁻¹ := inv_pos.2 hz
          calc a 0 ≤ a (-n) * z ^ (-(n : ℤ)) := ih
            _ = (a (-n) * z) * (z ^ (-(n : ℤ)) * z⁻¹) := by field_simp
            _ ≤ a (-(n : ℤ) - 1) * (z ^ (-(n : ℤ)) * z⁻¹) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
      exact ns_neg _ hs (a 0) (allpos 0) G
  · obtain ⟨r, A, B, hr, hA, hB, ha⟩ := plus_form a hP
    have hr0 : 0 < r := by linarith
    rcases eq_or_lt_of_le hA with hA0 | hA0
    · rcases eq_or_lt_of_le hB with hB0 | hB0
      · exact hi0 (by rw [ha, ← hA0, ← hB0]; ring)
      · refine ns_geom _ hs B (r⁻¹ * z) hB0 (by positivity) fun i => ?_
        have h1 : B * r ^ (-i) ≤ a i := by
          rw [ha]; exact le_add_of_nonneg_left (mul_nonneg hA (zpow_pos hr0 i).le)
        rw [mul_zpow, inv_zpow', ← mul_assoc]
        calc B * r ^ (-i) * z ^ i ≤ a i * z ^ i := mul_le_mul_of_nonneg_right h1 (zpow_pos hz i).le
          _ ≤ |a i| * z ^ i := mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_pos hz i).le
    · refine ns_geom _ hs A (r * z) hA0 (by positivity) fun i => ?_
      have h1 : A * r ^ i ≤ a i := by
        rw [ha]; exact le_add_of_nonneg_right (mul_nonneg hB (zpow_pos hr0 (-i)).le)
      rw [mul_zpow, ← mul_assoc]
      calc A * r ^ i * z ^ i ≤ a i * z ^ i := mul_le_mul_of_nonneg_right h1 (zpow_pos hz i).le
        _ ≤ |a i| * z ^ i := mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_pos hz i).le
  · have hper := (minus_iff a).1 hM
    have hinj : Function.Injective (fun m : ℤ => i0 + 2 * m) := by
      intro x y h; simp only at h; omega
    have hs' := hs.comp_injective hinj
    refine ns_geom _ hs' (|a i0| * z ^ i0) (z ^ 2) (mul_pos (abs_pos.2 hi0) (zpow_pos hz _))
      (by positivity) fun m => le_of_eq ?_
    simp only [Function.comp]
    rw [per2 a hper m i0, zpow_add₀ hz.ne', zpow_mul]
    norm_cast
    ring

lemma mono_f (r A B : ℝ) (hr : 1 < r) (hB : 0 ≤ B) (hBA : B ≤ A) :
    Monotone (fun n : ℕ => A * r ^ n + B * (r ^ n)⁻¹) := by
  apply monotone_nat_of_le_succ
  intro n
  have hA : 0 ≤ A := le_trans hB hBA
  have hx : 1 ≤ r ^ n := one_le_pow₀ hr.le
  have hxi : (r ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hxi0 : 0 ≤ (r ^ n)⁻¹ := by positivity
  have hri : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
  have hr2 : 1 - r⁻¹ ≤ r - 1 := by
    have : r + r⁻¹ ≥ 2 := by
      have h0 : 0 < r := by linarith
      have : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
      nlinarith [sq_nonneg (r - 1), mul_pos h0 (inv_pos.2 h0)]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_nonneg (mul_nonneg hB (sub_nonneg.2 hri)) (sub_nonneg.2 hxi),
    mul_nonneg hB (sub_nonneg.2 hr2), mul_nonneg (sub_nonneg.2 hBA) (show 0 ≤ r - 1 by linarith),
    mul_nonneg (mul_nonneg hA (show 0 ≤ r - 1 by linarith)) (sub_nonneg.2 hx)]

lemma part4 (c A B r : ℝ) (a : ℤ → ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr0 : r ≠ 0 := by positivity
  have hrp : 0 < r := by linarith
  have epos : posKernel a = fun i j => 2 * c + (A * r ^ i + B * (r ^ i)⁻¹) *
      (1 * r ^ j + 1 * (r ^ j)⁻¹) := by
    funext i j
    simp only [posKernel, plus, ha, zpow_neg, zpow_add₀ hr0, zpow_sub₀ hr0, zpow_natCast]
    field_simp
    ring
  have eneg : negKernel a = fun i j => (A * r ^ i - B * (r ^ i)⁻¹) * (r ^ j - (r ^ j)⁻¹) := by
    funext i j
    simp only [negKernel, minus, ha, zpow_neg, zpow_add₀ hr0, zpow_sub₀ hr0, zpow_natCast]
    field_simp
    ring
  constructor
  · rintro ⟨_, hn⟩
    have := tn_entry hn 0 1
    rw [eneg] at this
    simp only [pow_zero, inv_one, mul_one, pow_one] at this
    have hri : r⁻¹ < r := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      linarith
    by_contra hBA
    push Not at hBA
    nlinarith [mul_pos (sub_pos.2 hBA) (sub_pos.2 hri)]
  · intro hBA
    have hA : 0 ≤ A := le_trans hB hBA
    have fnn : ∀ n : ℕ, 0 ≤ A * r ^ n + B * (r ^ n)⁻¹ := fun n => by positivity
    have gnn : ∀ n : ℕ, 0 ≤ 1 * r ^ n + 1 * (r ^ n)⁻¹ := fun n => by positivity
    refine ⟨?_, ?_⟩
    · rw [epos]
      exact tn_rank2 (2 * c) _ _ (by positivity) (mono_f r A B hr hB hBA)
        (mono_f r 1 1 hr zero_le_one le_rfl) (fun i j => by
          have := mul_nonneg (fnn i) (gnn j); linarith)
    · rw [eneg]
      refine tn_rank1 _ _ (fun i => ?_) (fun j => ?_)
      · have hx : 1 ≤ r ^ i := one_le_pow₀ hr.le
        have hxi : (r ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
        have hxi0 : 0 ≤ (r ^ i)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hxi hB, mul_le_mul_of_nonneg_left hx hA]
      · have hx : 1 ≤ r ^ j := one_le_pow₀ hr.le
        have hxi : (r ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
        linarith

lemma part5 : TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
    ¬TN (plus exampleSeq) ∧ ¬TN (minus exampleSeq) := by
  have h4 := (part4 1 1 0 2 exampleSeq zero_le_one le_rfl (by norm_num)
    (fun i => by simp [exampleSeq])).2 zero_le_one
  refine ⟨h4.1, h4.2, ?_, ?_⟩
  · intro h
    have := tn_two h (show (0 : ℤ) < 1 by norm_num) (show (-1 : ℤ) < 0 by norm_num)
    norm_num [plus, exampleSeq] at this
  · intro h
    have := tn_entry h 0 (-1)
    norm_num [minus, exampleSeq] at this

end OMA.X_mo_396914

open OMA.S_mo_396914 OMA.X_mo_396914 HankelMinors HankelOneSided in
theorem OMA.solution : type_of% @OMA.S_mo_396914.main := by
  refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, fun a => ?_, fun a hne hTN z hz => part3 a hne hTN z hz,
    fun c A B r a hc hB hr ha => part4 c A B r a hc hB hr ha, part5⟩
  · obtain ⟨r, A, B, hr, hA, hB, ha⟩ := plus_form a h
    exact ⟨r, A, B, hr, hA, hB, ha, fun z h1 h2 => form_sum a r A B ha z h1 h2⟩
  · obtain ⟨r, A, B, hr, hA, hB, ha, -⟩ := h
    exact plus_tn a r A B hr hA hB ha
  · rw [minus_iff]
    exact ⟨fun h => ⟨h, fun z hz => minus_sum a h z hz⟩, fun h => h.1⟩
