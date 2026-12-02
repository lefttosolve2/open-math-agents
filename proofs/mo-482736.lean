import OMAStatements.S_mo_482736
import Mathlib

open OMA.S_mo_482736 in
lemma pisot_iff (a b : ℤ) : IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x1, x2, hx1, hx2, hid⟩
    have h0 : (b : ℂ) = x1 * x2 := by linear_combination hid 0
    have h1 : (1 : ℂ) + a + b = (1 - x1) * (1 - x2) := by linear_combination hid 1
    have hm : (1 : ℂ) - a + b = (1 + x1) * (1 + x2) := by linear_combination hid (-1)
    have him : x1 * x2.im = 0 := by
      have := congrArg Complex.im h0
      rw [Complex.intCast_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have him' : x2.im = 0 := (mul_eq_zero.mp him).resolve_left (by linarith)
    have ht := abs_lt.mp ((Complex.abs_re_le_norm x2).trans_lt hx2)
    have r1 := congrArg Complex.re h1
    have rm := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.intCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
      him'] at r1 rm
    have e1 : (1 : ℝ) + a + b < 0 := by nlinarith [mul_pos (sub_pos.mpr hx1) (sub_pos.mpr ht.2)]
    have e2 : (0 : ℝ) < 1 - a + b := by
      nlinarith [mul_pos (show (0 : ℝ) < 1 + x1 by linarith) (show (0 : ℝ) < 1 + x2.re by linarith)]
    have e1' : (1 : ℤ) + a + b < 0 := by exact_mod_cast e1
    have e2' : (0 : ℤ) < 1 - a + b := by exact_mod_cast e2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have h1r : (a : ℝ) ≤ b := by exact_mod_cast h1
    have h2r : (b : ℝ) ≤ -a - 2 := by exact_mod_cast h2
    have hD : ((a : ℝ) + 2) ^ 2 < (a : ℝ) ^ 2 - 4 * b := by nlinarith
    have hr2 : Real.sqrt ((a : ℝ) ^ 2 - 4 * b) ^ 2 = (a : ℝ) ^ 2 - 4 * b :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ((a : ℝ) + 2)])
    have hr0 : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 - 4 * b) := Real.sqrt_nonneg _
    generalize Real.sqrt ((a : ℝ) ^ 2 - 4 * b) = r at hr2 hr0
    have lo1 : (a : ℝ) + 2 < r := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ a + 2 + r by linarith)]
    have lo2 : -(a : ℝ) - 2 < r := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ -a - 2 + r by linarith)]
    have hi : r < 2 - (a : ℝ) := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ r + (2 - a) by linarith)]
    refine ⟨(-a + r) / 2, (((-a - r) / 2 : ℝ) : ℂ), by linarith, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · intro z
      have hrc : ((r : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 - 4 * b := by
        have := congrArg Complex.ofReal hr2
        push_cast at this
        exact this
      push_cast
      linear_combination (1 / 4 : ℂ) * hrc

noncomputable def pisotF (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ioo (-(M : ℤ)) M) ×ˢ (Finset.Ioo (-(M : ℤ)) M)).filter
    (fun p => p.1 ≤ p.2 ∧ p.2 ≤ -p.1 - 2)

lemma pisotF_card (M : ℕ) : ((pisotF (M + 1)).card : ℤ) = (M : ℤ) ^ 2 := by
  induction M with
  | zero => decide
  | succ M ih =>
    have hU : pisotF (M + 1 + 1) = pisotF (M + 1) ∪
        (({-((M : ℤ) + 1)} : Finset ℤ) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) - 1)) := by
      ext ⟨a, b⟩
      simp only [pisotF, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo,
        Finset.mem_singleton, Finset.mem_Icc]
      push_cast
      omega
    have hd : Disjoint (pisotF (M + 1))
        (({-((M : ℤ) + 1)} : Finset ℤ) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) - 1)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [pisotF, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo,
        Finset.mem_singleton, Finset.mem_Icc] at h1 h2
      push_cast at h1
      omega
    rw [hU, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_singleton,
      Int.card_Icc]
    push_cast
    rw [ih, Int.toNat_of_nonneg (by omega)]
    ring

open OMA.S_mo_482736 in
theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  have hset : ∀ M : ℕ, {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2}
      = ↑(pisotF M) := by
    intro M
    ext ⟨a, b⟩
    change (|a| < (M : ℤ) ∧ |b| < (M : ℤ) ∧ IsPisot2 a b) ↔ (a, b) ∈ pisotF M
    simp only [pisotF, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, pisot_iff, abs_lt]
    tauto
  have hval : ∀ k : ℕ,
      (Set.ncard {p : ℤ × ℤ | |p.1| < ((k + 1 : ℕ) : ℤ) ∧ |p.2| < ((k + 1 : ℕ) : ℤ) ∧
        IsPisot2 p.1 p.2} : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2
      = ((1 - 1 / ((k : ℝ) + 1)) / (2 - 1 / ((k : ℝ) + 1))) ^ 2 := by
    intro k
    rw [hset, Set.ncard_coe_finset]
    have hc : ((pisotF (k + 1)).card : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast pisotF_card k
    rw [hc]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have e1 : 1 - 1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
    have e2 : 2 - 1 / ((k : ℝ) + 1) = (2 * k + 1) / (k + 1) := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hk, div_pow]
    push_cast
    congr 2
    ring
  have hu := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Filter.Tendsto
      (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 1)) / (2 - 1 / ((k : ℝ) + 1))) ^ 2) Filter.atTop
      (nhds (((1 - 0) / (2 - 0)) ^ 2)) :=
    ((tendsto_const_nhds.sub hu).div (tendsto_const_nhds.sub hu) (by norm_num)).pow 2
  have h14 : (((1 : ℝ) - 0) / (2 - 0)) ^ 2 = 1 / 4 := by norm_num
  rw [h14] at hlim
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact Filter.Tendsto.congr (fun k => (hval k).symm) hlim
