import OMAStatements.S_arxiv_2004_12025
import Mathlib

open OMA.S_arxiv_2004_12025
open scoped ContDiff

theorem OMA.L12025.zpos (χ : ℝ → ℝ) (h1 : ∀ s ≥ 1, χ s = 1) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) : regularize χ a b = b := by
  unfold regularize
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := by linarith
    have hu : 1 ≤ (b + a) / (b - a) := by rw [le_div_iff₀ hpos]; linarith
    rw [h1 _ hu]
    ring

theorem OMA.L12025.zneg (χ : ℝ → ℝ) (h1 : ∀ s ≤ -1, χ s = -1) (a b : ℝ) (hb : b ≤ 0)
    (hab : a ≤ b) : regularize χ a b = a := by
  unfold regularize
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := by linarith
    have hu : (b + a) / (b - a) ≤ -1 := by rw [div_le_iff₀ hpos]; linarith
    rw [h1 _ hu]
    ring

theorem OMA.L12025.symm (χ : ℝ → ℝ) (hodd : Function.Odd χ) (a b : ℝ) :
    regularize χ a b = -regularize χ (-b) (-a) := by
  unfold regularize
  have : (-a + -b) / (-a - -b) = -((b + a) / (b - a)) := by ring
  rw [this, hodd]
  ring

theorem OMA.L12025.lip (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hb1 : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hd : ∀ s, deriv χ s ∈ Set.Icc 0 2) (hle : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (a : ℝ) (ha : a < 0) (b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) :
    0 ≤ regularize χ a c - regularize χ a b ∧
      regularize χ a c - regularize χ a b ≤ 2 * (c - b) := by
  have hdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have key : ∀ t : ℝ, 0 ≤ t → ∃ D, HasDerivAt (fun t => regularize χ a t) D t ∧ 0 ≤ D ∧ D ≤ 2 := by
    intro t ht
    have hta : t - a ≠ 0 := by intro h; linarith
    have hs : 0 < t - a := by linarith
    have hu : HasDerivAt (fun t => (t + a) / (t - a))
        ((1 * (t - a) - (t + a) * 1) / (t - a) ^ 2) t :=
      ((hasDerivAt_id t).add_const a).div ((hasDerivAt_id t).sub_const a) hta
    have hc := (hdiff ((t + a) / (t - a))).hasDerivAt.comp t hu
    have hg := (((hasDerivAt_id t).add_const a).div_const 2).add
      ((((hasDerivAt_id t).sub_const a).div_const 2).mul hc)
    refine ⟨_, hg, ?_⟩
    set u := (t + a) / (t - a) with hudef
    have hu1 : u ≤ 1 := by rw [hudef, div_le_iff₀ hs]; linarith
    have hu2 : -1 ≤ u := by rw [hudef, le_div_iff₀ hs]; linarith
    have hform : (1 : ℝ) / 2 + ((t - a) / 2 * (deriv χ u * ((1 * (t - a) - (t + a) * 1) / (t - a) ^ 2))
        + 1 / 2 * χ u) = 1 / 2 + χ u / 2 + deriv χ u * (1 - u) / 2 := by
      rw [hudef]
      field_simp
      ring
    simp only [id, Function.comp] at hg ⊢
    have e1 : (1 : ℝ) / 2 = 1 / 2 := rfl
    obtain ⟨c1, c2⟩ := hb1 u
    obtain ⟨d1, d2⟩ := hd u
    constructor
    · have : 0 ≤ deriv χ u * (1 - u) := mul_nonneg d1 (by linarith)
      nlinarith [hform]
    · rcases le_or_gt u 0 with h | h
      · have := hle u ⟨hu2, h⟩
        nlinarith [hform, mul_le_mul_of_nonneg_right d2 (show 0 ≤ 1 - u by linarith)]
      · nlinarith [hform, mul_le_mul_of_nonneg_right d2 (show 0 ≤ 1 - u by linarith)]
  have hmono : MonotoneOn (fun t => regularize χ a t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      obtain ⟨D, hD, -⟩ := key t ht
      exact hD.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨D, hD, -⟩ := key t (le_of_lt ht)
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨D, hD, h0, -⟩ := key t (le_of_lt ht)
      rw [hD.deriv]
      exact h0
  have key2 : ∀ t : ℝ, 0 ≤ t → ∃ D, HasDerivAt (fun t => 2 * t - regularize χ a t) D t ∧ 0 ≤ D := by
    intro t ht
    obtain ⟨D, hD, -, h2⟩ := key t ht
    refine ⟨2 * 1 - D, ((hasDerivAt_id t).const_mul 2).sub hD, by linarith⟩
  have hmono2 : MonotoneOn (fun t => 2 * t - regularize χ a t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      obtain ⟨D, hD, -⟩ := key2 t ht
      exact hD.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨D, hD, -⟩ := key2 t (le_of_lt ht)
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨D, hD, h0⟩ := key2 t (le_of_lt ht)
      rw [hD.deriv]
      exact h0
  have m1 := hmono (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (hb.trans hbc)) hbc
  have m2 := hmono2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (hb.trans hbc)) hbc
  simp only at m1 m2
  constructor <;> linarith

theorem OMA.L12025.up (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hb1 : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (h1n : ∀ s ≤ -1, χ s = -1) (h1p : ∀ s ≥ 1, χ s = 1)
    (hd : ∀ s, deriv χ s ∈ Set.Icc 0 2) (hle : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (a b z : ℝ) (hab : a ≤ b) (hz : b < z) :
    |regularize χ a z - regularize χ a b| ≤ 2 * |z| := by
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [OMA.L12025.zneg χ h1n a z hz0 (hab.trans hz.le),
      OMA.L12025.zneg χ h1n a b (by linarith) hab]
    simp
  · rcases le_or_gt 0 a with ha | ha
    · rw [OMA.L12025.zpos χ h1p a z ha (hab.trans hz.le), OMA.L12025.zpos χ h1p a b ha hab,
        abs_of_pos hz0, abs_le]
      constructor <;> linarith
    · have hF : regularize χ a b = regularize χ a (max b 0) := by
        rcases le_or_gt 0 b with hb | hb
        · rw [max_eq_left hb]
        · rw [max_eq_right hb.le, OMA.L12025.zneg χ h1n a b hb.le hab,
            OMA.L12025.zneg χ h1n a 0 le_rfl ha.le]
      obtain ⟨l1, l2⟩ := OMA.L12025.lip χ hχ hb1 hd hle a ha (max b 0) z (le_max_right _ _)
        (max_le hz.le hz0.le)
      rw [hF, abs_of_pos hz0, abs_le]
      constructor <;> linarith [le_max_left b 0, le_max_right b 0]

theorem OMA.L12025.bound (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hodd : Function.Odd χ)
    (hb1 : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (h1n : ∀ s ≤ -1, χ s = -1) (h1p : ∀ s ≥ 1, χ s = 1)
    (hd : ∀ s, deriv χ s ∈ Set.Icc 0 2) (hle : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (a b z : ℝ) (hab : a ≤ b) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * |z| := by
  rcases le_or_gt z b with hzb | hzb
  · rcases le_or_gt a z with haz | haz
    · rw [min_eq_right haz, max_eq_right hzb]
      simp
    · rw [min_eq_left haz.le, max_eq_right (haz.le.trans hab),
        OMA.L12025.symm χ hodd z b, OMA.L12025.symm χ hodd a b]
      have := OMA.L12025.up χ hχ hb1 h1n h1p hd hle (-b) (-a) (-z) (by linarith) (by linarith)
      rw [abs_neg] at this
      rw [show -regularize χ (-b) (-z) - -regularize χ (-b) (-a) =
        -(regularize χ (-b) (-z) - regularize χ (-b) (-a)) by ring, abs_neg]
      exact this
  · rw [min_eq_right (hab.trans hzb.le), max_eq_left hzb.le]
    exact OMA.L12025.up χ hχ hb1 h1n h1p hd hle a b z hab hzb

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ hχ hodd hb1 h1n h1p hd hle hge z xs
  cases xs with
  | nil =>
    simp [multiplier, regularize]
    linarith [abs_nonneg z]
  | cons y ys =>
    obtain ⟨a, ha⟩ : ∃ a, (y :: ys).min? = some a := Option.isSome_iff_exists.1 (by simp)
    obtain ⟨b, hb⟩ : ∃ b, (y :: ys).max? = some b := Option.isSome_iff_exists.1 (by simp)
    have ha' := List.min?_eq_some_iff.1 ha
    have hb' := List.max?_eq_some_iff.1 hb
    have hab : a ≤ b := ha'.2 b hb'.1
    have hma : (z :: y :: ys).min? = some (min z a) := by
      refine List.min?_eq_some_iff.2 ⟨?_, ?_⟩
      · rcases min_choice z a with h | h <;> rw [h]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ha'.1
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ha'.2 x hx)
    have hmb : (z :: y :: ys).max? = some (max z b) := by
      refine List.max?_eq_some_iff.2 ⟨?_, ?_⟩
      · rcases max_choice z b with h | h <;> rw [h]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hb'.1
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_max_left _ _
        · exact (hb'.2 x hx).trans (le_max_right _ _)
    simp only [multiplier, hma, hmb, ha, hb]
    exact OMA.L12025.bound χ hχ hodd hb1 h1n h1p hd hle a b z hab
