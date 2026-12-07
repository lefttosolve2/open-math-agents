import OMAStatements.S_mo_290597

open Filter
open scoped Topology

namespace TropicalBinomial

open OMA.S_mo_290597

def base (p : Plane) : ℝ :=
  min 0 p.1 + min 0 p.2 + min p.1 p.2 + (p.1 + p.2)

def triangle (p : Plane) : ℝ := min 0 (min p.1 p.2)

def extra (p : Plane) : ℝ := base p + triangle p

def IsEnvelope (f : Plane → ℝ) : Prop :=
  ∃ terms : Finset (ℕ × ℕ × ℝ), ∀ p,
    (∃ t ∈ terms, f p = affine t.1 t.2.1 t.2.2 p) ∧
    ∀ t ∈ terms, f p ≤ affine t.1 t.2.1 t.2.2 p

theorem monomial (a b : ℕ) (c : ℝ) :
    IsEnvelope (affine a b c) := by
  classical
  refine ⟨{(a, b, c)}, fun p => ⟨⟨(a, b, c), by simp, rfl⟩, ?_⟩⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]

theorem envelope_min {f g : Plane → ℝ}
    (hf : IsEnvelope f) (hg : IsEnvelope g) :
    IsEnvelope (fun p => min (f p) (g p)) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun p => ⟨?_, ?_⟩⟩
  · rcases le_total (f p) (g p) with h | h
    · obtain ⟨i, hi, he⟩ := (hs p).1
      exact ⟨i, Finset.mem_union_left t hi, (min_eq_left h).trans he⟩
    · obtain ⟨i, hi, he⟩ := (ht p).1
      exact ⟨i, Finset.mem_union_right s hi, (min_eq_right h).trans he⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (min_le_left _ _).trans ((hs p).2 i hi)
    · exact (min_le_right _ _).trans ((ht p).2 i hi)

def combine (s t : ℕ × ℕ × ℝ) : ℕ × ℕ × ℝ :=
  (s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)

theorem affine_combine (s t : ℕ × ℕ × ℝ) (p : Plane) :
    affine (combine s t).1 (combine s t).2.1 (combine s t).2.2 p =
      affine s.1 s.2.1 s.2.2 p + affine t.1 t.2.1 t.2.2 p := by
  simp only [combine, affine, Nat.cast_add]
  ring

theorem envelope_add {f g : Plane → ℝ}
    (hf : IsEnvelope f) (hg : IsEnvelope g) :
    IsEnvelope (fun p => f p + g p) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun i => combine i.1 i.2), fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi, he⟩ := (hs p).1
    obtain ⟨j, hj, hf⟩ := (ht p).1
    exact ⟨combine i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩,
      by rw [affine_combine, ← he, ← hf]⟩
  · intro z hz
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    rw [affine_combine]
    exact add_le_add ((hs p).2 i hi) ((ht p).2 j hj)

theorem poly_zero : IsEnvelope (fun _ => 0) := by
  have h : affine 0 0 0 = (fun _ => 0) := by ext p; simp [affine]
  rw [← h]
  simpa only [Nat.cast_zero] using monomial 0 0 0

theorem poly_x : IsEnvelope (fun p => p.1) := by
  have h : affine 1 0 0 = (fun p => p.1) := by ext p; simp [affine]
  rw [← h]
  simpa only [Nat.cast_one, Nat.cast_zero] using monomial 1 0 0

theorem poly_y : IsEnvelope (fun p => p.2) := by
  have h : affine 0 1 0 = (fun p => p.2) := by ext p; simp [affine]
  rw [← h]
  simpa only [Nat.cast_one, Nat.cast_zero] using monomial 0 1 0

theorem envelope_base :
    IsEnvelope (fun p => min 0 p.1 + min 0 p.2 + min p.1 p.2) :=
  envelope_add (envelope_add (envelope_min poly_zero poly_x) (envelope_min poly_zero poly_y))
    (envelope_min poly_x poly_y)

theorem positive_shift {f : Plane → ℝ} (hf : IsEnvelope f) :
    IsTropicalPolynomial (fun p => f p + (p.1 + p.2)) := by
  obtain ⟨s, hs⟩ := hf
  have shift (t : ℕ × ℕ × ℝ) (p : Plane) :
      affine (t.1 + 1) (t.2.1 + 1) t.2.2 p = affine t.1 t.2.1 t.2.2 p + (p.1 + p.2) := by
    unfold affine
    ring
  refine ⟨s, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, he⟩ := (hs p).1
    exact ⟨t, ht, by rw [shift]; exact congrArg (fun x => x + (p.1 + p.2)) he⟩
  · intro t ht
    rw [shift]
    exact add_le_add ((hs p).2 t ht) le_rfl

theorem poly_base : IsTropicalPolynomial base := positive_shift envelope_base

theorem poly_extra : IsTropicalPolynomial extra := by
  have he := positive_shift
    (envelope_add envelope_base (envelope_min poly_zero (envelope_min poly_x poly_y)))
  convert he using 1
  funext p
  unfold extra base triangle
  ring

theorem factor_base : HasBinomialFactorization base := by
  refine ⟨4, ![0,0,1,1], ![0,0,0,1], fun _ => 0,
    ![1,0,0,1], ![0,1,1,1], fun _ => 0, fun p => ?_⟩
  simp [base, affine, Fin.sum_univ_succ, add_assoc]

theorem extra_homogeneous (t : ℝ) (ht : 0 ≤ t) (p : Plane) :
    extra (t * p.1, t * p.2) = t * extra p := by
  simp only [extra, base, triangle]
  rw [← mul_zero t, ← mul_min_of_nonneg _ _ ht, ← mul_min_of_nonneg _ _ ht,
    ← mul_min_of_nonneg _ _ ht, ← mul_min_of_nonneg _ _ ht]
  ring

theorem scaled_min (a b c d e g : ℝ) (p : Plane) :
    Tendsto (fun n : ℕ =>
      min (affine a b c ((n : ℝ) * p.1, (n : ℝ) * p.2))
        (affine d e g ((n : ℝ) * p.1, (n : ℝ) * p.2)) / (n : ℝ))
      atTop (𝓝 (min (affine a b 0 p) (affine d e 0 p))) := by
  have h (a b c : ℝ) :
      Tendsto (fun n : ℕ => affine a b 0 p + c / (n : ℝ))
        atTop (𝓝 (affine a b 0 p)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) c)
        : Tendsto (fun n : ℕ => affine a b 0 p + c / (n : ℝ)) atTop
            (𝓝 (affine a b 0 p + 0)))
  refine ((h a b c).min (h d e g)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  conv_rhs => rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hn'.le)]
  congr 1 <;> simp only [affine] <;> field_simp <;> ring

theorem odd_min (a b d e : ℝ) (p : Plane) :
    min (affine a b 0 p) (affine d e 0 p) -
        min (affine a b 0 (-p)) (affine d e 0 (-p)) =
      affine a b 0 p + affine d e 0 p := by
  simp only [affine, Prod.fst_neg, Prod.snd_neg, add_zero, mul_neg]
  rw [← neg_add, ← neg_add, min_neg_neg]
  linarith [min_add_max (a * p.1 + b * p.2) (d * p.1 + e * p.2)]

theorem factor_extra_impossible : ¬ HasBinomialFactorization extra := by
  rintro ⟨k, a, b, c, d, e, g, hfac⟩
  have hlinear (p : Plane) : extra p =
      ∑ i, min (affine (a i) (b i) 0 p) (affine (d i) (e i) 0 p) := by
    have ht := tendsto_finsetSum Finset.univ (fun i _ =>
      scaled_min (a i) (b i) (c i) (d i) (e i) (g i) p)
    refine tendsto_nhds_unique ?_ ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← Finset.sum_div, ← hfac, extra_homogeneous _ hn'.le, mul_comm,
      mul_div_cancel_right₀ _ hn'.ne']
  have hadd (p q : Plane) :
      extra (p + q) - extra (-(p + q)) =
        (extra p - extra (-p)) + (extra q - extra (-q)) := by
    simp only [hlinear, ← Finset.sum_sub_distrib, odd_min, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [affine, Prod.fst_add, Prod.snd_add]
    ring
  have h := hadd ((1 : ℝ), 0) ((0 : ℝ), 1)
  norm_num [extra, base, triangle, min_def] at h

def gap (f : Plane → ℝ) (p v : Plane) : ℝ :=
  2 * f p - f (p + v) - f (p - v)

def minimumGap (a b u v : ℝ) : ℝ :=
  2 * min a b - min (a + u) (b + v) - min (a - u) (b - v)

theorem minimum_gap_nonnegative (a b u v : ℝ) : 0 ≤ minimumGap a b u v := by
  unfold minimumGap
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (a + u) (b + v), min_le_left (a - u) (b - v)]
  · rw [min_eq_right h]
    linarith [min_le_right (a + u) (b + v), min_le_right (a - u) (b - v)]

theorem minimum_gap_tie (a u v : ℝ) : minimumGap a a u v = |u - v| := by
  unfold minimumGap
  rw [min_self]
  rcases le_total u v with h | h
  · rw [min_eq_left (by linarith : a + u ≤ a + v),
      min_eq_right (by linarith : a - v ≤ a - u), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right (by linarith : a + v ≤ a + u),
      min_eq_left (by linarith : a - u ≤ a - v), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem gap_base_eq (p v : Plane) :
    gap base p v = minimumGap 0 p.1 0 v.1 + minimumGap 0 p.2 0 v.2 +
      minimumGap p.1 p.2 v.1 v.2 := by
  simp only [gap, base, minimumGap, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    add_zero, sub_zero]
  ring

theorem gap_triangle_nonnegative (p v : Plane) : 0 ≤ gap triangle p v := by
  simp only [gap, triangle, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rcases le_total (min p.1 p.2) 0 with h | h
  · rw [min_eq_right h]
    have h₁ := min_le_right 0 (min (p.1 + v.1) (p.2 + v.2))
    have h₂ := min_le_right 0 (min (p.1 - v.1) (p.2 - v.2))
    have h₃ := minimum_gap_nonnegative p.1 p.2 v.1 v.2
    unfold minimumGap at h₃
    linarith
  · rw [min_eq_left h]
    linarith [min_le_left 0 (min (p.1 + v.1) (p.2 + v.2)),
      min_le_left 0 (min (p.1 - v.1) (p.2 - v.2))]

theorem gap_extra_eq (p v : Plane) : gap extra p v = gap base p v + gap triangle p v := by
  unfold gap extra
  ring

theorem stable_order (a b u v : ℝ) (h : |u - v| < |a - b|) :
    ((a + u ≤ b + v) ↔ a ≤ b) ∧ ((a - u ≤ b - v) ↔ a ≤ b) := by
  rcases le_or_gt a b with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
    have hh := abs_lt.mp h
    simp [h', show a + u ≤ b + v by linarith, show a - u ≤ b - v by linarith]
  · rw [abs_of_pos (sub_pos.mpr h')] at h
    have hh := abs_lt.mp h
    simp [not_le.mpr h', show ¬ a + u ≤ b + v by linarith,
      show ¬ a - u ≤ b - v by linarith]

theorem minimum_gap_stable (a b u v : ℝ) (h : |u - v| < |a - b|) :
    minimumGap a b u v = 0 := by
  obtain ⟨hp, hm⟩ := stable_order a b u v h
  rcases le_or_gt a b with hab | hab
  · simp only [minimumGap, min_eq_left hab, min_eq_left (hp.mpr hab),
      min_eq_left (hm.mpr hab)]
    ring
  · simp only [minimumGap, min_eq_right hab.le, min_eq_right (le_of_not_ge (hp.not.mpr
      (not_le.mpr hab))), min_eq_right (le_of_not_ge (hm.not.mpr (not_le.mpr hab)))]
    ring

theorem triangle_gap_stable (p v : Plane)
    (hx : |v.1| < |p.1|) (hy : |v.2| < |p.2|) (hd : |v.1 - v.2| < |p.1 - p.2|) :
    gap triangle p v = 0 := by
  obtain ⟨hxp,hxm⟩ := stable_order 0 p.1 0 v.1 (by simpa using hx)
  obtain ⟨hyp,hym⟩ := stable_order 0 p.2 0 v.2 (by simpa using hy)
  obtain ⟨hdp,hdm⟩ := stable_order p.1 p.2 v.1 v.2 hd
  simp only [zero_add, zero_sub] at hxp hxm hyp hym
  have hxm : (0 ≤ p.1 - v.1) ↔ 0 ≤ p.1 := by
    constructor <;> intro h
    · exact hxm.mp (by linarith)
    · have := hxm.mpr h
      linarith
  have hym : (0 ≤ p.2 - v.2) ↔ 0 ≤ p.2 := by
    constructor <;> intro h
    · exact hym.mp (by linarith)
    · have := hym.mpr h
      linarith
  simp only [gap, triangle, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rcases le_or_gt p.1 p.2 with h | h
  · rw [min_eq_left h, min_eq_left (hdp.mpr h), min_eq_left (hdm.mpr h)]
    rcases le_or_gt 0 p.1 with h | h
    · rw [min_eq_left h, min_eq_left (hxp.mpr h), min_eq_left (hxm.mpr h)]
      norm_num
    · rw [min_eq_right h.le, min_eq_right (le_of_not_ge (hxp.not.mpr (not_le.mpr h))),
        min_eq_right (le_of_not_ge (hxm.not.mpr (not_le.mpr h)))]
      ring
  · rw [min_eq_right h.le, min_eq_right (le_of_not_ge (hdp.not.mpr (not_le.mpr h))),
      min_eq_right (le_of_not_ge (hdm.not.mpr (not_le.mpr h)))]
    rcases le_or_gt 0 p.2 with h | h
    · rw [min_eq_left h, min_eq_left (hyp.mpr h), min_eq_left (hym.mpr h)]
      norm_num
    · rw [min_eq_right h.le, min_eq_right (le_of_not_ge (hyp.not.mpr (not_le.mpr h))),
        min_eq_right (le_of_not_ge (hym.not.mpr (not_le.mpr h)))]
      ring

theorem wall_positive (p : Plane) (h : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Plane, |v.1| + |v.2| < ε ∧ 0 < gap base p v := by
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < ε := by dsimp [r]; linarith
  rcases h with h | h | h
  · refine ⟨(r, 0), by simpa [abs_of_pos hr] using hlt, ?_⟩
    rw [gap_base_eq, h, minimum_gap_tie]
    simp only [zero_sub, abs_neg, abs_of_pos hr]
    linarith [minimum_gap_nonnegative 0 p.2 0 0, minimum_gap_nonnegative 0 p.2 r 0]
  · refine ⟨(0, r), by simpa [abs_of_pos hr] using hlt, ?_⟩
    rw [gap_base_eq, h, minimum_gap_tie]
    simp only [zero_sub, abs_neg, abs_of_pos hr]
    linarith [minimum_gap_nonnegative 0 p.1 0 0, minimum_gap_nonnegative p.1 0 0 r]
  · refine ⟨(r, 0), by simpa [abs_of_pos hr] using hlt, ?_⟩
    rw [gap_base_eq, h, minimum_gap_tie]
    simp only [sub_zero, abs_of_pos hr]
    linarith [minimum_gap_nonnegative 0 p.2 0 r, minimum_gap_nonnegative 0 p.2 0 0]

theorem mem_corner (f : Plane → ℝ) (p : Plane) :
    p ∈ cornerLocus f ↔
      ∀ ε : ℝ, 0 < ε → ∃ v : Plane, |v.1| + |v.2| < ε ∧ 0 < gap f p v := by
  change (∀ ε : ℝ, 0 < ε →
    ∃ v : Plane, |v.1| + |v.2| < ε ∧ f (p + v) + f (p - v) < 2 * f p) ↔ _
  constructor <;> intro h ε hε <;>
    obtain ⟨v, hv, hh⟩ := h ε hε <;> exact ⟨v, hv, by unfold gap at *; linarith⟩

theorem same_corners : cornerLocus base = cornerLocus extra := by
  ext p
  rw [mem_corner, mem_corner]
  by_cases h : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2
  · refine ⟨fun _ ε hε => ?_, fun _ => wall_positive p h⟩
    obtain ⟨v, hv, hg⟩ := wall_positive p h ε hε
    exact ⟨v, hv, by rw [gap_extra_eq]; linarith [gap_triangle_nonnegative p v]⟩
  · push Not at h
    let ε := min |p.1| (min |p.2| |p.1 - p.2|)
    have hε : 0 < ε := lt_min (abs_pos.mpr h.1)
      (lt_min (abs_pos.mpr h.2.1) (abs_pos.mpr (sub_ne_zero.mpr h.2.2)))
    have gaps (v : Plane) (hv : |v.1| + |v.2| < ε) :
        gap base p v = 0 ∧ gap extra p v = 0 := by
      have hx : |v.1| < |p.1| := (le_add_of_nonneg_right (abs_nonneg v.2)).trans_lt
        (hv.trans_le (min_le_left _ _))
      have hy : |v.2| < |p.2| := (le_add_of_nonneg_left (abs_nonneg v.1)).trans_lt
        (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hd : |v.1 - v.2| < |p.1 - p.2| := (abs_sub_le v.1 0 v.2).trans_lt (by
        simpa using hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hb : gap base p v = 0 := by
        rw [gap_base_eq, minimum_gap_stable _ _ _ _ (by simpa using hx),
          minimum_gap_stable _ _ _ _ (by simpa using hy), minimum_gap_stable _ _ _ _ hd]
        norm_num
      exact ⟨hb, by rw [gap_extra_eq, hb, triangle_gap_stable p v hx hy hd, add_zero]⟩
    constructor
    · intro hb
      obtain ⟨v, hv, hg⟩ := hb ε hε
      exact False.elim ((ne_of_gt hg) (gaps v hv).1)
    · intro he
      obtain ⟨v, hv, hg⟩ := he ε hε
      exact False.elim ((ne_of_gt hg) (gaps v hv).2)

end TropicalBinomial

theorem OMA.solution : type_of% @OMA.S_mo_290597.main := by
  open TropicalBinomial in
  exact ⟨base, extra, poly_base, poly_extra, same_corners, factor_base,
    factor_extra_impossible⟩
