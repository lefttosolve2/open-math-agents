import OMAStatements.S_mo_359735
import Mathlib

/-!
MathOverflow question 359735 (https://mathoverflow.net/questions/359735): the area common to the
three focal ellipses of a triangle, as a one-dimensional quadrature in the side lengths.

Proof: Tonelli on vertical slices. For an ellipse with focal displacement `h` and focal sum `L`
with `|h| < L`, write `s₁, s₂` for the two focal distances. Since `|s₁ - s₂| ≤ |h| < L`, the
identity `((s₁+s₂)² - L²)(L² - (s₁-s₂)²) = 4 s₁² s₂² - (s₁² + s₂² - L²)²` turns `s₁ + s₂ ≤ L`
into a quadratic inequality in the vertical coordinate, whose solution set is the closed interval
with the endpoints `bounds` (empty when the discriminant is negative). The three ellipses of a
nondegenerate triangle all satisfy `|h| < L` by the strict triangle inequalities, and an
intersection of three closed intervals is a closed interval whose length is `width`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P359735

open OMA.S_mo_359735 MeasureTheory Set

theorem sum_le_iff {u v L s1 s2 : ℝ} (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (hu : s1 ^ 2 = u)
    (hv : s2 ^ 2 = v) (hL : 0 < L) (hd : (s1 - s2) ^ 2 < L ^ 2) :
    s1 + s2 ≤ L ↔ 4 * u * v ≤ (u + v - L ^ 2) ^ 2 := by
  subst hu hv
  have key : ((s1 + s2) ^ 2 - L ^ 2) * (L ^ 2 - (s1 - s2) ^ 2)
      = 4 * s1 ^ 2 * s2 ^ 2 - (s1 ^ 2 + s2 ^ 2 - L ^ 2) ^ 2 := by ring
  constructor
  · intro h
    have h3 : (s1 + s2) ^ 2 ≤ L ^ 2 := by nlinarith
    have h4 : ((s1 + s2) ^ 2 - L ^ 2) * (L ^ 2 - (s1 - s2) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · intro h
    by_contra hc
    push_neg at hc
    have h3 : L ^ 2 < (s1 + s2) ^ 2 := by nlinarith
    have h4 : 0 < ((s1 + s2) ^ 2 - L ^ 2) * (L ^ 2 - (s1 - s2) ^ 2) :=
      mul_pos (by linarith) (by linarith)
    linarith

theorem core (hx hy L X Y : ℝ) (hL : 0 < L) (hK : hx ^ 2 + hy ^ 2 < L ^ 2) :
    Real.sqrt ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2) +
      Real.sqrt ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) ≤ L ↔
    (hx * hy * X - Y * (L ^ 2 - hy ^ 2)) ^ 2 ≤
      L ^ 2 * (L ^ 2 - hx ^ 2 - hy ^ 2) * ((L ^ 2 - hy ^ 2) / 4 - X ^ 2) := by
  have hA : 0 < L ^ 2 - hy ^ 2 := by nlinarith [sq_nonneg hx]
  have hu : 0 ≤ (X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2 := by positivity
  have hv : 0 ≤ (X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2 := by positivity
  generalize hus : Real.sqrt ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2) = s1
  generalize hvs : Real.sqrt ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) = s2
  have hs1 : 0 ≤ s1 := hus ▸ Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2 := hvs ▸ Real.sqrt_nonneg _
  have e1 : s1 ^ 2 = (X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2 := by
    rw [← hus]; exact Real.sq_sqrt hu
  have e2 : s2 ^ 2 = (X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2 := by
    rw [← hvs]; exact Real.sq_sqrt hv
  have ht : X ^ 2 + Y ^ 2 - (hx ^ 2 + hy ^ 2) / 4 ≤ s1 * s2 := by
    by_contra hc
    push_neg at hc
    have h0 : 0 ≤ s1 * s2 := mul_nonneg hs1 hs2
    have h5 : (s1 * s2) ^ 2 < (X ^ 2 + Y ^ 2 - (hx ^ 2 + hy ^ 2) / 4) ^ 2 := by nlinarith
    have h6 : (s1 * s2) ^ 2 - (X ^ 2 + Y ^ 2 - (hx ^ 2 + hy ^ 2) / 4) ^ 2
        = (X * hy - Y * hx) ^ 2 := by
      rw [mul_pow, e1, e2]; ring
    nlinarith [sq_nonneg (X * hy - Y * hx)]
  have hd : (s1 - s2) ^ 2 < L ^ 2 := by
    have h7 : (s1 - s2) ^ 2 = s1 ^ 2 + s2 ^ 2 - 2 * (s1 * s2) := by ring
    have h8 : s1 ^ 2 + s2 ^ 2 = 2 * (X ^ 2 + Y ^ 2) + (hx ^ 2 + hy ^ 2) / 2 := by
      rw [e1, e2]; ring
    linarith
  rw [sum_le_iff hs1 hs2 e1 e2 hL hd]
  have h9 : (hx * hy * X - Y * (L ^ 2 - hy ^ 2)) ^ 2 -
      L ^ 2 * (L ^ 2 - hx ^ 2 - hy ^ 2) * ((L ^ 2 - hy ^ 2) / 4 - X ^ 2) =
      (L ^ 2 - hy ^ 2) / 4 * (4 * ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2) *
        ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) -
        ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2 + ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) - L ^ 2) ^ 2) := by
    ring
  have hA4 : 0 < (L ^ 2 - hy ^ 2) / 4 := by linarith
  constructor
  · intro h
    have := mul_nonpos_of_nonneg_of_nonpos hA4.le (sub_nonpos.mpr h)
    linarith
  · intro h
    have h10 : (L ^ 2 - hy ^ 2) / 4 * (4 * ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2) *
        ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) -
        ((X + hx / 2) ^ 2 + (Y + hy / 2) ^ 2 + ((X - hx / 2) ^ 2 + (Y - hy / 2) ^ 2) - L ^ 2) ^ 2)
        ≤ 0 := by linarith
    by_contra hc
    push_neg at hc
    have := mul_pos hA4 (sub_pos.mpr hc)
    linarith

theorem filled_iff (e : Oval) (hL : 0 < e.major) (hK : e.hx ^ 2 + e.hy ^ 2 < e.major ^ 2)
    (x y : ℝ) : filled e (x, y) ↔ y ∈ Icc (bounds e x).1 (bounds e x).2 := by
  obtain ⟨mx, my, hx, hy, L⟩ := e
  simp only at hL hK
  have hA : 0 < L ^ 2 - hy ^ 2 := by nlinarith [sq_nonneg hx]
  have hc := core hx hy L (x - mx) (y - my) hL hK
  simp only [filled, bounds, mem_Icc]
  rw [hc]
  by_cases hD : L ^ 2 * (L ^ 2 - hx ^ 2 - hy ^ 2) * ((L ^ 2 - hy ^ 2) / 4 - (x - mx) ^ 2) < 0
  · rw [if_pos hD]
    constructor
    · intro h
      nlinarith [sq_nonneg (hx * hy * (x - mx) - (y - my) * (L ^ 2 - hy ^ 2))]
    · rintro ⟨h1, h2⟩
      linarith
  · rw [if_neg hD]
    push_neg at hD
    have hs := Real.sq_sqrt hD
    have hs0 := Real.sqrt_nonneg
      (L ^ 2 * (L ^ 2 - hx ^ 2 - hy ^ 2) * ((L ^ 2 - hy ^ 2) / 4 - (x - mx) ^ 2))
    generalize Real.sqrt
      (L ^ 2 * (L ^ 2 - hx ^ 2 - hy ^ 2) * ((L ^ 2 - hy ^ 2) / 4 - (x - mx) ^ 2)) = s at hs hs0 ⊢
    have hb1 : my + (hx * hy * (x - mx) - s) / (L ^ 2 - hy ^ 2) ≤ y ↔
        hx * hy * (x - mx) - s ≤ (y - my) * (L ^ 2 - hy ^ 2) := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hA]
    have hb2 : y ≤ my + (hx * hy * (x - mx) + s) / (L ^ 2 - hy ^ 2) ↔
        (y - my) * (L ^ 2 - hy ^ 2) ≤ hx * hy * (x - mx) + s := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hA]
    rw [hb1, hb2, ← hs]
    constructor
    · intro h
      have := abs_le_of_sq_le_sq' h hs0
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      exact sq_le_sq' (by linarith) (by linarith)

theorem measurable_filled (e : Oval) : MeasurableSet {p : Pt | filled e p} := by
  unfold filled
  exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem apex_facts (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : c < a + b)
    (h2 : a < b + c) (h3 : b < c + a) :
    apexX a b c * (2 * c) = b ^ 2 + c ^ 2 - a ^ 2 ∧
      apexY a b c ^ 2 = b ^ 2 - apexX a b c ^ 2 := by
  have hp : apexX a b c * (2 * c) = b ^ 2 + c ^ 2 - a ^ 2 := by
    unfold apexX
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨hp, ?_⟩
  unfold apexY
  apply Real.sq_sqrt
  generalize apexX a b c = p at hp ⊢
  have h4 : 0 < (a - b + c) * (a + b - c) := mul_pos (by linarith) (by linarith)
  have h5 : 0 < (b + c - a) * (b + c + a) := mul_pos (by linarith) (by linarith)
  have h6 : 0 < ((a - b + c) * (a + b - c)) * ((b + c - a) * (b + c + a)) := mul_pos h4 h5
  have h7 : (2 * c) ^ 2 * (b ^ 2 - p ^ 2) =
      ((a - b + c) * (a + b - c)) * ((b + c - a) * (b + c + a)) := by
    have : (p * (2 * c)) ^ 2 = (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by rw [hp]
    linear_combination -this
  have h8 : 0 < (2 * c) ^ 2 := by positivity
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg h8 hneg
  linarith

theorem ab_ok (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : c < a + b) :
    0 < (abOval a b c).major ∧
      (abOval a b c).hx ^ 2 + (abOval a b c).hy ^ 2 < (abOval a b c).major ^ 2 := by
  simp only [abOval, oval]
  constructor <;> nlinarith

theorem bc_ok (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : c < a + b)
    (h2 : a < b + c) (h3 : b < c + a) :
    0 < (bcOval a b c).major ∧
      (bcOval a b c).hx ^ 2 + (bcOval a b c).hy ^ 2 < (bcOval a b c).major ^ 2 := by
  obtain ⟨hp, hq⟩ := apex_facts a b c ha hb hc h1 h2 h3
  simp only [bcOval, oval]
  refine ⟨by linarith, ?_⟩
  have : (apexX a b c - c) ^ 2 + (apexY a b c - 0) ^ 2 = a ^ 2 := by
    linear_combination hq - hp
  rw [this]
  nlinarith

theorem ca_ok (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : c < a + b)
    (h2 : a < b + c) (h3 : b < c + a) :
    0 < (caOval a b c).major ∧
      (caOval a b c).hx ^ 2 + (caOval a b c).hy ^ 2 < (caOval a b c).major ^ 2 := by
  obtain ⟨hp, hq⟩ := apex_facts a b c ha hb hc h1 h2 h3
  simp only [caOval, oval]
  refine ⟨by linarith, ?_⟩
  have : (0 - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2 = b ^ 2 := by
    linear_combination hq
  rw [this]
  nlinarith

theorem slice (e f g : Oval) (he : 0 < e.major ∧ e.hx ^ 2 + e.hy ^ 2 < e.major ^ 2)
    (hf : 0 < f.major ∧ f.hx ^ 2 + f.hy ^ 2 < f.major ^ 2)
    (hg : 0 < g.major ∧ g.hx ^ 2 + g.hy ^ 2 < g.major ^ 2) (x : ℝ) :
    volume (Prod.mk x ⁻¹' common e f g) = width e f g x := by
  have hs : Prod.mk x ⁻¹' common e f g =
      Icc (max (bounds e x).1 (max (bounds f x).1 (bounds g x).1))
        (min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)) := by
    ext y
    simp only [mem_preimage, common, mem_setOf_eq]
    rw [filled_iff e he.1 he.2, filled_iff f hf.1 hf.2, filled_iff g hg.1 hg.2]
    simp only [mem_Icc, max_le_iff, le_min_iff]
    tauto
  rw [hs, Real.volume_Icc]
  rfl

end OMA.P359735

open OMA.S_mo_359735 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc h1 h2 h3
  have hmeas : MeasurableSet (common (abOval a b c) (bcOval a b c) (caOval a b c)) :=
    (OMA.P359735.measurable_filled _).inter
      ((OMA.P359735.measurable_filled _).inter (OMA.P359735.measurable_filled _))
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  unfold areaFromSides
  refine lintegral_congr fun x => ?_
  exact OMA.P359735.slice _ _ _ (OMA.P359735.ab_ok a b c ha hb hc h1)
    (OMA.P359735.bc_ok a b c ha hb hc h1 h2 h3) (OMA.P359735.ca_ok a b c ha hb hc h1 h2 h3) x
