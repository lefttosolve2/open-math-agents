import OMAStatements.S_mo_394533
import Mathlib

namespace OMA.H394533

open Set Filter

noncomputable def E (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
noncomputable def h (x : ℝ) : ℝ := (x⁻¹ - x⁻¹ ^ 3) * E x
noncomputable def h1 (x : ℝ) : ℝ := (-1 + 3 * x⁻¹ ^ 4) * E x
noncomputable def h2 (x : ℝ) : ℝ := (x - 3 * x⁻¹ ^ 3 - 12 * x⁻¹ ^ 5) * E x
noncomputable def h3 (x : ℝ) : ℝ :=
  (-x ^ 2 + 1 + 3 * x⁻¹ ^ 2 + 21 * x⁻¹ ^ 4 + 60 * x⁻¹ ^ 6) * E x

lemma hasDerivAt_E (x : ℝ) : HasDerivAt E (-x * E x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have h2 := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine h2.congr_deriv ?_
    norm_num
    ring
  exact (h1.exp).congr_deriv (by unfold E; ring)

lemma hasDerivAt_mulE {p : ℝ → ℝ} {p' x : ℝ} (hp : HasDerivAt p p' x) :
    HasDerivAt (fun y => p y * E y) ((p' - x * p x) * E x) x :=
  (hp.mul (hasDerivAt_E x)).congr_deriv (by ring)

lemma hasDerivAt_h {x : ℝ} (hx : x ≠ 0) : HasDerivAt h (h1 x) x := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hp : HasDerivAt (fun y : ℝ => y⁻¹ - y⁻¹ ^ 3)
      (-(x ^ 2)⁻¹ - 3 * x⁻¹ ^ 2 * -(x ^ 2)⁻¹) x :=
    (hi.sub (hi.pow 3)).congr_deriv (by norm_num)
  refine (hasDerivAt_mulE hp).congr_deriv ?_
  simp only [h1]
  field_simp
  ring

lemma hasDerivAt_h1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt h1 (h2 x) x := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hp : HasDerivAt (fun y : ℝ => -1 + 3 * y⁻¹ ^ 4)
      (3 * (4 * x⁻¹ ^ 3 * -(x ^ 2)⁻¹)) x :=
    (((hi.pow 4).const_mul 3).const_add (-1)).congr_deriv (by norm_num)
  refine (hasDerivAt_mulE hp).congr_deriv ?_
  simp only [h2]
  field_simp
  ring

lemma hasDerivAt_h2 {x : ℝ} (hx : x ≠ 0) : HasDerivAt h2 (h3 x) x := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hp : HasDerivAt (fun y : ℝ => y - 3 * y⁻¹ ^ 3 - 12 * y⁻¹ ^ 5)
      (1 - 3 * (3 * x⁻¹ ^ 2 * -(x ^ 2)⁻¹) - 12 * (5 * x⁻¹ ^ 4 * -(x ^ 2)⁻¹)) x :=
    (((hasDerivAt_id x).sub ((hi.pow 3).const_mul 3)).sub
      ((hi.pow 5).const_mul 12)).congr_deriv (by norm_num)
  refine (hasDerivAt_mulE hp).congr_deriv ?_
  simp only [h3]
  field_simp
  ring

lemma h3_gt {x : ℝ} (hx : 0 < x) : 0 < h3 x + x ^ 3 * h x := by
  have e : h3 x + x ^ 3 * h x = (3 * x⁻¹ ^ 2 + 21 * x⁻¹ ^ 4 + 60 * x⁻¹ ^ 6) * E x := by
    simp only [h3, h]
    field_simp
    ring
  rw [e]
  have := Real.exp_pos (-x ^ 2 / 2)
  unfold E
  positivity

lemma h_pos {x : ℝ} (hx : 1 < x) : 0 < h x := by
  have h1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have h0 : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  have : 0 < x⁻¹ - x⁻¹ ^ 3 := by nlinarith [mul_pos h0 (sub_pos.mpr h1), mul_pos h0 h0]
  exact mul_pos this (Real.exp_pos _)

lemma f_derivs {f : ℝ → ℝ} (hc : ContDiffOn ℝ (3 : ℕ) f (Ioi 0)) (k : ℕ) (hk : k < 3) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (iteratedDerivWithin k f (Ioi 0)) (iteratedDerivWithin (k + 1) f (Ioi 0) x) x := by
  have hd := hc.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk)
    (uniqueDiffOn_Ioi 0)
  have hda := (hd x hx).differentiableAt (Ioi_mem_nhds hx)
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
  exact hda.hasDerivAt

lemma profile_eq {x : ℝ} (hx : 0 < x) : OMA.S_mo_394533.profile 3 3 x = (√x)⁻¹ * E x := by
  unfold OMA.S_mo_394533.profile E
  have e1 : (-((3 : ℝ) / (2 * ((3 : ℕ) : ℝ)))) = -(1 / 2) := by norm_num
  have e2 : (1 + (3 : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
  rw [e1, e2, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, Real.rpow_two]

lemma lin_bound {g g1 : ℝ → ℝ} {a δ : ℝ} (hg : ∀ x, a ≤ x → HasDerivAt g (g1 x) x)
    (hb : ∀ x, a < x → g1 x ≤ -δ) {y : ℝ} (hy : a ≤ y) : g y ≤ g a - δ * (y - a) := by
  have := (convex_Ici a).image_sub_le_mul_sub_of_deriv_le (f := g) (C := -δ)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hg x (interior_subset hx)).deriv]
      rw [interior_Ici] at hx
      exact hb x hx)
    a self_mem_Ici y hy hy
  linarith

lemma key {w w1 w2 w3 : ℝ → ℝ} {c B : ℝ}
    (h0 : ∀ x, c < x → HasDerivAt w (w1 x) x) (h1 : ∀ x, c < x → HasDerivAt w1 (w2 x) x)
    (h2 : ∀ x, c < x → HasDerivAt w2 (w3 x) x) (h3 : ∀ x, c < x → w3 x ≤ 0)
    (hlo : ∀ x, c < x → 0 ≤ w x) (hhi : ∀ x, c < x → w x ≤ B) :
    ∀ x, c < x → w1 x ≤ 0 := by
  have anti2 : AntitoneOn w2 (Ioi c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi c)
    · exact fun x hx => (h2 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (h2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h2 x (interior_subset hx)).deriv]
      exact h3 x (interior_subset hx)
  have nonneg2 : ∀ x, c < x → 0 ≤ w2 x := by
    intro x₁ hx₁
    by_contra hneg
    have hneg := not_le.mp hneg
    have hδ : 0 < -w2 x₁ := by linarith
    have A : ∀ y, x₁ ≤ y → w1 y ≤ w1 x₁ - (-w2 x₁) * (y - x₁) := fun y hy =>
      lin_bound (fun x hx => h1 x (lt_of_lt_of_le hx₁ hx))
        (fun x hx => by
          have := anti2 hx₁ (lt_trans hx₁ hx) hx.le
          linarith) hy
    have hq : 0 ≤ (|w1 x₁| + 1) / (-w2 x₁) := by positivity
    have A' : ∀ y, x₁ + (|w1 x₁| + 1) / (-w2 x₁) < y → w1 y ≤ -1 := by
      intro y hy
      have h4 := A y (by linarith)
      have h5 : (|w1 x₁| + 1) ≤ (-w2 x₁) * (y - x₁) := by
        have h6 : (|w1 x₁| + 1) / (-w2 x₁) ≤ y - x₁ := by linarith
        rw [div_le_iff₀ hδ] at h6
        linarith
      have := le_abs_self (w1 x₁)
      linarith
    have hx2 : c < x₁ + (|w1 x₁| + 1) / (-w2 x₁) := by linarith
    have hB : 0 ≤ B := (hlo _ hx2).trans (hhi _ hx2)
    have C := lin_bound (g := w) (g1 := w1) (a := x₁ + (|w1 x₁| + 1) / (-w2 x₁)) (δ := 1)
      (fun x hx => h0 x (lt_of_lt_of_le hx2 hx)) (fun x hx => A' x hx)
      (y := x₁ + (|w1 x₁| + 1) / (-w2 x₁) + (B + 1)) (by linarith)
    have := hlo (x₁ + (|w1 x₁| + 1) / (-w2 x₁) + (B + 1)) (by linarith)
    have := hhi _ hx2
    linarith
  have mono1 : MonotoneOn w1 (Ioi c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi c)
    · exact fun x hx => (h1 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (h1 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h1 x (interior_subset hx)).deriv]
      exact nonneg2 x (interior_subset hx)
  intro x₁ hx₁
  by_contra hpos
  have hpos := not_le.mp hpos
  have hB : 0 ≤ B := (hlo x₁ hx₁).trans (hhi x₁ hx₁)
  have hq : 0 ≤ (B + 1) / w1 x₁ := by positivity
  have C := lin_bound (g := fun x => -w x) (g1 := fun x => -w1 x) (a := x₁) (δ := w1 x₁)
    (fun x hx => (h0 x (lt_of_lt_of_le hx₁ hx)).neg)
    (fun x hx => by
      have := mono1 hx₁ (lt_trans hx₁ hx) hx.le
      linarith)
    (y := x₁ + (B + 1) / w1 x₁) (by linarith)
  have e : w1 x₁ * (x₁ + (B + 1) / w1 x₁ - x₁) = B + 1 := by
    field_simp
    ring
  have := hhi (x₁ + (B + 1) / w1 x₁) (by linarith)
  have := hlo x₁ hx₁
  linarith

lemma no_solution (f : ℝ → ℝ) (hf : OMA.S_mo_394533.IsHigherAiry 3 3 f) : False := by
  obtain ⟨hc, hode, hasym⟩ := hf
  have hf0 : ∀ x, 0 < x → HasDerivAt f (iteratedDerivWithin 1 f (Ioi 0) x) x := by
    intro x hx
    have := f_derivs hc 0 (by norm_num) hx
    rwa [iteratedDerivWithin_zero] at this
  have hf1 : ∀ x, 0 < x → HasDerivAt (iteratedDerivWithin 1 f (Ioi 0))
      (iteratedDerivWithin 2 f (Ioi 0) x) x :=
    fun x hx => f_derivs hc 1 (by norm_num) hx
  have hf2 : ∀ x, 0 < x → HasDerivAt (iteratedDerivWithin 2 f (Ioi 0)) (-(x ^ 3 * f x)) x := by
    intro x hx
    have h1 := f_derivs hc 2 (by norm_num) hx
    have e : iteratedDerivWithin (2 + 1) f (Ioi 0) x = -(x ^ 3 * f x) := by
      rw [hode x hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rwa [e] at h1
  -- asymptotic bounds
  have hev := Asymptotics.isLittleO_iff.mp hasym.isLittleO (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  obtain ⟨X, hXX₀, hX2⟩ : ∃ X : ℝ, X₀ ≤ X ∧ 2 ≤ X := ⟨max X₀ 2, le_max_left _ _, le_max_right _ _⟩
  have hX0 : 0 < X := by linarith
  have hfb : ∀ x, X ≤ x → (√x)⁻¹ * E x / 2 ≤ f x ∧ f x ≤ 3 / 2 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 := hX₀ x (hXX₀.trans hx)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
    rw [profile_eq hx0] at h1
    have hP : 0 < (√x)⁻¹ * E x := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx0)) (Real.exp_pos _)
    have hP1 : (√x)⁻¹ * E x ≤ 1 := by
      have a1 : (√x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
      have a2 : E x ≤ 1 := by
        unfold E
        exact Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)
      exact mul_le_one₀ a1 (Real.exp_pos _).le a2
    rw [abs_of_pos hP, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hhX : 0 < h X := h_pos (by linarith)
  have hfX : 0 < f X := by
    have h1 := (hfb X le_rfl).1
    have hP : 0 < (√X)⁻¹ * E X := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hX0)) (Real.exp_pos _)
    linarith
  obtain ⟨m, hmpos, hmX⟩ : ∃ m : ℝ, 0 < m ∧ f X - m * h X = 0 :=
    ⟨f X / h X, div_pos hfX hhX, by field_simp; ring⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ x, w x = f x - m * h x := ⟨_, fun _ => rfl⟩
  have hwf : w = fun x => f x - m * h x := funext hw
  have hwpos : ∀ x, X + 4 * m ^ 2 ≤ x → 0 < w x := by
    intro x hx
    have hxX : X ≤ x := by nlinarith [sq_nonneg m]
    have hx0 : 0 < x := by linarith
    have hs0 : 0 < √x := Real.sqrt_pos.mpr hx0
    have hs : 2 * m < √x := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [sq_nonneg m]
    have hxs : x⁻¹ = (√x)⁻¹ * (√x)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hx0.le]
    have hE : 0 < E x := Real.exp_pos _
    have h1 := (hfb x hxX).1
    have h2 : m * h x ≤ m * (x⁻¹ * E x) := by
      apply mul_le_mul_of_nonneg_left _ hmpos.le
      unfold h
      apply mul_le_mul_of_nonneg_right _ hE.le
      have : 0 ≤ x⁻¹ ^ 3 := by positivity
      linarith
    have h3 : m * (x⁻¹ * E x) < (√x)⁻¹ * E x / 2 := by
      rw [hxs]
      have hi : 0 < (√x)⁻¹ := inv_pos.mpr hs0
      have h4 : m * (√x)⁻¹ < 1 / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hs0]
        linarith
      have h5 : m * ((√x)⁻¹ * (√x)⁻¹ * E x) = (m * (√x)⁻¹) * ((√x)⁻¹ * E x) := by ring
      rw [h5]
      have h6 : 0 < (√x)⁻¹ * E x := mul_pos hi hE
      nlinarith
    rw [hw x]
    linarith
  have hwd0 : ∀ x, 0 < x → HasDerivAt w (iteratedDerivWithin 1 f (Ioi 0) x - m * h1 x) x := by
    intro x hx
    rw [hwf]
    exact (hf0 x hx).sub ((hasDerivAt_h hx.ne').const_mul m)
  have hwd1 : ∀ x, 0 < x → HasDerivAt (fun x => iteratedDerivWithin 1 f (Ioi 0) x - m * h1 x)
      (iteratedDerivWithin 2 f (Ioi 0) x - m * h2 x) x :=
    fun x hx => (hf1 x hx).sub ((hasDerivAt_h1 hx.ne').const_mul m)
  have hwd2 : ∀ x, 0 < x → HasDerivAt (fun x => iteratedDerivWithin 2 f (Ioi 0) x - m * h2 x)
      (-(x ^ 3 * f x) - m * h3 x) x :=
    fun x hx => (hf2 x hx).sub ((hasDerivAt_h2 hx.ne').const_mul m)
  -- the last point of [X, ∞) where w ≤ 0
  have hScl : IsClosed (Ici X ∩ w ⁻¹' Iic 0) := by
    apply ContinuousOn.preimage_isClosed_of_isClosed _ isClosed_Ici isClosed_Iic
    exact fun x hx => (hwd0 x (lt_of_lt_of_le hX0 hx)).continuousAt.continuousWithinAt
  have hXS : X ∈ Ici X ∩ w ⁻¹' Iic 0 := ⟨self_mem_Ici, by
    show w X ≤ 0
    rw [hw X, hmX]⟩
  have hSb : BddAbove (Ici X ∩ w ⁻¹' Iic 0) := ⟨X + 4 * m ^ 2, fun x hx => by
    by_contra hn
    have h1 := hwpos x (not_le.mp hn).le
    exact absurd hx.2 (not_le.mpr h1)⟩
  obtain ⟨x₁, hx₁S, hx₁ub⟩ : ∃ x₁, x₁ ∈ Ici X ∩ w ⁻¹' Iic 0 ∧
      ∀ x ∈ Ici X ∩ w ⁻¹' Iic 0, x ≤ x₁ :=
    ⟨_, hScl.csSup_mem ⟨X, hXS⟩ hSb, fun x hx => le_csSup hSb hx⟩
  have hXx₁ : X ≤ x₁ := hx₁S.1
  have hwx₁ : w x₁ ≤ 0 := hx₁S.2
  have hgt : ∀ x, x₁ < x → 0 < w x := by
    intro x hx
    by_contra hn
    have h1 : x ≤ x₁ := hx₁ub x ⟨hXx₁.trans hx.le, not_lt.mp hn⟩
    linarith
  have hw1 := key (w := w) (w1 := fun x => iteratedDerivWithin 1 f (Ioi 0) x - m * h1 x)
    (w2 := fun x => iteratedDerivWithin 2 f (Ioi 0) x - m * h2 x)
    (w3 := fun x => -(x ^ 3 * f x) - m * h3 x) (c := x₁) (B := 3 / 2)
    (fun x hx => hwd0 x (by linarith)) (fun x hx => hwd1 x (by linarith))
    (fun x hx => hwd2 x (by linarith))
    (fun x hx => by
      show -(x ^ 3 * f x) - m * h3 x ≤ 0
      have hx0 : 0 < x := by linarith
      have a1 := mul_pos (pow_pos hx0 3) (hgt x hx)
      have a2 := mul_pos hmpos (h3_gt hx0)
      rw [hw x] at a1
      nlinarith)
    (fun x hx => (hgt x hx).le)
    (fun x hx => by
      have a1 := (hfb x (by linarith)).2
      have a2 := mul_pos hmpos (h_pos (x := x) (by linarith))
      rw [hw x]
      linarith)
  have hfin := lin_bound (g := w) (g1 := fun x => iteratedDerivWithin 1 f (Ioi 0) x - m * h1 x)
    (a := x₁) (δ := 0) (fun x hx => hwd0 x (by linarith))
    (fun x hx => by simpa using hw1 x hx) (y := x₁ + 1) (by linarith)
  have h7 := hgt (x₁ + 1) (by linarith)
  linarith

end OMA.H394533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro hmain
  obtain ⟨f, hf, -⟩ := hmain 3 (by norm_num) 3 (by norm_num)
  exact OMA.H394533.no_solution f hf
