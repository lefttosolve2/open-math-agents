import OMAStatements.S_arxiv_2309_09961

namespace OMA.P2309_09961

/-- clamp to `[lo, hi]` -/
noncomputable def cl (lo hi z : ℝ) : ℝ := max lo (min z hi)

/-- the Huber-type potential with derivative `cl lo hi` -/
noncomputable def φ (lo hi z : ℝ) : ℝ := z * cl lo hi z - cl lo hi z ^ 2 / 2

lemma cl_cases {lo hi : ℝ} (hlh : lo ≤ hi) (z : ℝ) :
    (cl lo hi z = z ∧ lo ≤ z ∧ z ≤ hi) ∨ (cl lo hi z = lo ∧ z ≤ lo) ∨
      (cl lo hi z = hi ∧ hi ≤ z) := by
  unfold cl
  rcases le_total z hi with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total lo z with h2 | h2
    · left; exact ⟨max_eq_right h2, h2, h1⟩
    · right; left; exact ⟨max_eq_left h2, h2⟩
  · rw [min_eq_right h1, max_eq_right hlh]
    right; right; exact ⟨rfl, h1⟩

lemma taylor {lo hi : ℝ} (hlh : lo ≤ hi) (z w : ℝ) :
    0 ≤ φ lo hi w - φ lo hi z - cl lo hi z * (w - z) ∧
      φ lo hi w - φ lo hi z - cl lo hi z * (w - z) ≤ (w - z) ^ 2 / 2 := by
  unfold φ
  rcases cl_cases hlh z with ⟨hz, h1, h2⟩ | ⟨hz, h1⟩ | ⟨hz, h1⟩ <;>
  rcases cl_cases hlh w with ⟨hw, h3, h4⟩ | ⟨hw, h3⟩ | ⟨hw, h3⟩ <;>
  rw [hz, hw] <;> constructor <;>
  nlinarith [sq_nonneg (w - z), sq_nonneg (w - lo), sq_nonneg (w - hi), sq_nonneg (z - lo),
    sq_nonneg (z - hi)]

lemma cl_lip {lo hi : ℝ} (hlh : lo ≤ hi) (z w : ℝ) : |cl lo hi z - cl lo hi w| ≤ |z - w| := by
  rw [abs_le]
  have := abs_le.1 (le_refl |z - w|)
  rcases cl_cases hlh z with ⟨hz, h1, h2⟩ | ⟨hz, h1⟩ | ⟨hz, h1⟩ <;>
  rcases cl_cases hlh w with ⟨hw, h3, h4⟩ | ⟨hw, h3⟩ | ⟨hw, h3⟩ <;>
  rw [hz, hw] <;> constructor <;>
  cases abs_cases (z - w) <;> linarith

lemma hasDerivAt_φ {lo hi : ℝ} (hlh : lo ≤ hi) (z : ℝ) :
    HasDerivAt (φ lo hi) (cl lo hi z) z := by
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun w => φ lo hi w - φ lo hi z - (w - z) • cl lo hi z) =O[nhds z]
      (fun w => (w - z) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun w => ?_)
    obtain ⟨h1, h2⟩ := taylor hlh z w
    have hs : 0 ≤ (w - z) ^ 2 := sq_nonneg _
    have hc : (w - z) * cl lo hi z = cl lo hi z * (w - z) := mul_comm _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hs, hc, abs_le]
    constructor <;> linarith
  refine hO.trans_isLittleO ?_
  have := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto
    (tendsto_sub_nhds_zero_iff.2 (Filter.tendsto_id (x := nhds z)))
  simpa [Function.comp_def] using this

lemma convex_φ {lo hi : ℝ} (hlh : lo ≤ hi) : ConvexOn ℝ Set.univ (φ lo hi) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z := a • x + b • y
  have h1 := (taylor hlh z x).1
  have h2 := (taylor hlh z y).1
  simp only [smul_eq_mul] at *
  have hz : z = a * x + b * y := rfl
  have e : a * (x - z) + b * (y - z) = 0 := by rw [hz]; linear_combination (-(a * x) - b * y) * hab
  have key : a * φ lo hi x + b * φ lo hi y - φ lo hi z =
      a * (φ lo hi x - φ lo hi z - cl lo hi z * (x - z)) +
        b * (φ lo hi y - φ lo hi z - cl lo hi z * (y - z)) +
        cl lo hi z * (a * (x - z) + b * (y - z)) + (a + b - 1) * φ lo hi z := by ring
  rw [e, hab] at key
  nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]

end OMA.P2309_09961

namespace OMA.P2309_09961
open OMA.S_arxiv_2309_09961

/-- the unit vector of `ℝ^1` -/
noncomputable def e1 : E 1 := EuclideanSpace.single 0 1

/-- the lift of `φ` to `ℝ^1` -/
noncomputable def F (lo hi : ℝ) (x : E 1) : ℝ := φ lo hi (x 0)

lemma hasGradientAt_F {lo hi : ℝ} (hlh : lo ≤ hi) (x : E 1) :
    HasGradientAt (F lo hi) (cl lo hi (x 0) • e1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : E 1 => y 0) (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hasDerivAt_φ hlh (x 0)).comp_hasFDerivAt x h1
  have h3 : F lo hi = φ lo hi ∘ fun y : E 1 => y 0 := rfl
  rw [h3]
  refine h2.congr_fderiv ?_
  ext y
  simp [e1, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    EuclideanSpace.inner_single_left]

lemma gradient_F {lo hi : ℝ} (hlh : lo ≤ hi) (x : E 1) :
    gradient (F lo hi) x = cl lo hi (x 0) • e1 :=
  (hasGradientAt_F hlh x).gradient

lemma norm_E1 (v : E 1) : ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

lemma smooth_F {lo hi : ℝ} (hlh : lo ≤ hi) : IsSmoothConvex 1 (F lo hi) := by
  refine ⟨?_, fun x => (hasGradientAt_F hlh x).differentiableAt, fun x y => ?_⟩
  · have := (convex_φ hlh).comp_linearMap
      ((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) : E 1 →ₗ[ℝ] ℝ)
    rw [Set.preimage_univ] at this
    exact this
  · rw [gradient_F hlh, gradient_F hlh, ← sub_smul, norm_smul, e1, EuclideanSpace.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, one_mul, norm_E1]
    simpa using cl_lip hlh (x 0) (y 0)


lemma cl_zero {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) : cl lo hi 0 = 0 := by
  unfold cl; rw [min_eq_left hhi, max_eq_right hlo]

lemma φ_zero {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) : φ lo hi 0 = 0 := by
  simp [φ, cl_zero hlo hhi]

lemma iter_succ {lo hi : ℝ} (hlh : lo ≤ hi) {t : ℕ} (h : Fin t → ℝ) (x₀ : E 1) (k : ℕ)
    (hk : k < t) :
    (gdIter (F lo hi) 1 h x₀ (k + 1)) 0 =
      (gdIter (F lo hi) 1 h x₀ k) 0 - h ⟨k, hk⟩ * cl lo hi ((gdIter (F lo hi) 1 h x₀ k) 0) := by
  simp [gdIter, hk, gradient_F hlh, e1]

lemma iter_zero (lo hi : ℝ) {t : ℕ} (h : Fin t → ℝ) (r : ℝ) :
    (gdIter (F lo hi) 1 h (EuclideanSpace.single 0 r) 0) 0 = r := by
  simp [gdIter]

/-- a one-dimensional instance without descent rules out straightforwardness -/
lemma not_sf {t : ℕ} (h : Fin t → ℝ) (hH : 0 < ∑ i, h i) (lo hi r₀ : ℝ) (hlo : lo ≤ 0)
    (hhi : 0 ≤ hi) (hpos : 0 < φ lo hi r₀)
    (hbad : φ lo hi r₀ ≤ φ lo hi ((gdIter (F lo hi) 1 h (EuclideanSpace.single 0 r₀) t) 0)) :
    ¬ Straightforward h := by
  rintro ⟨Δ, hΔ, hS⟩
  have hlh : lo ≤ hi := hlo.trans hhi
  set δ := φ lo hi r₀ with hδ
  set D := |r₀| + δ / Δ + 1 with hD
  have hdΔ : 0 ≤ δ / Δ := div_nonneg hpos.le hΔ.le
  have hD1 : 1 ≤ D := by have := abs_nonneg r₀; linarith
  have hD0 : 0 < D := by linarith
  have hDD : δ ≤ 1 * D ^ 2 * Δ := by
    have h1 : D ≤ D ^ 2 := by nlinarith
    have h2 : δ / Δ ≤ D := by have := abs_nonneg r₀; linarith
    have h3 : δ = δ / Δ * Δ := by field_simp
    rw [h3]; nlinarith
  have key := hS 1 D one_pos hD0 δ ⟨hpos.le, hDD⟩ 1 (F lo hi) (EuclideanSpace.single 0 r₀) 0
    (smooth_F hlh) ?_ ?_ ?_
  · have hF0 : F lo hi 0 = 0 := by simpa [F] using φ_zero hlo hhi
    have hq : 0 < (∑ i, h i) / (1 * D ^ 2) * δ ^ 2 := by positivity
    rw [hF0] at key
    have hx : F lo hi (gdIter (F lo hi) 1 h (EuclideanSpace.single 0 r₀) t) =
        φ lo hi ((gdIter (F lo hi) 1 h (EuclideanSpace.single 0 r₀) t) 0) := rfl
    rw [hx] at key
    linarith
  · rw [sub_zero, norm_E1]; simp; linarith [abs_nonneg r₀, hdΔ]
  · have hF0 : F lo hi 0 = 0 := by simpa [F] using φ_zero hlo hhi
    rw [hF0, sub_zero]; simp [F, hδ]
  · rw [gradient_F hlh]; simp [cl_zero hlo hhi]

end OMA.P2309_09961

namespace OMA.P2309_09961
open OMA.S_arxiv_2309_09961

lemma cl_lo {lo hi z : ℝ} (hlh : lo ≤ hi) (hz : z ≤ lo) : cl lo hi z = lo := by
  unfold cl; rw [min_eq_left (hz.trans hlh), max_eq_left hz]

lemma cl_hi {lo hi z : ℝ} (hlh : lo ≤ hi) (hz : hi ≤ z) : cl lo hi z = hi := by
  unfold cl; rw [min_eq_right hz, max_eq_right hlh]

lemma cl_mid {lo hi z : ℝ} (h1 : lo ≤ z) (h2 : z ≤ hi) : cl lo hi z = z := by
  unfold cl; rw [min_eq_left h2, max_eq_right h1]

lemma case3 (a b lo hi r₀ r₁ r₂ r₃ : ℝ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hH : 0 < 2 * a + b)
    (e₁ : r₁ = r₀ - a * cl lo hi r₀) (e₂ : r₂ = r₁ - b * cl lo hi r₁)
    (e₃ : r₃ = r₂ - a * cl lo hi r₂) (hpos : 0 < φ lo hi r₀) (hbad : φ lo hi r₀ ≤ φ lo hi r₃) :
    ¬ Straightforward ![a, b, a] := by
  have hlh : lo ≤ hi := hlo.trans hhi
  refine not_sf ![a, b, a] (by simp [Fin.sum_univ_three]; linarith) lo hi r₀ hlo hhi hpos ?_
  set x₀ : E 1 := EuclideanSpace.single 0 r₀
  have s0 := iter_zero lo hi ![a, b, a] r₀
  have s1 := iter_succ hlh ![a, b, a] x₀ 0 (by norm_num)
  have s2 := iter_succ hlh ![a, b, a] x₀ 1 (by norm_num)
  have s3 := iter_succ hlh ![a, b, a] x₀ 2 (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Matrix.head_cons] at s1 s2 s3
  have q1 : (gdIter (F lo hi) 1 ![a, b, a] x₀ 1) 0 = r₁ := by rw [s1, s0, e₁]; rfl
  have q2 : (gdIter (F lo hi) 1 ![a, b, a] x₀ 2) 0 = r₂ := by rw [s2, q1, e₂]; rfl
  have q3 : (gdIter (F lo hi) 1 ![a, b, a] x₀ 3) 0 = r₃ := by rw [s3, q2, e₃]; rfl
  rw [q3]; exact hbad

lemma case1 (c lo hi r₀ r₁ : ℝ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hH : 0 < c)
    (e₁ : r₁ = r₀ - c * cl lo hi r₀) (hpos : 0 < φ lo hi r₀) (hbad : φ lo hi r₀ ≤ φ lo hi r₁) :
    ¬ Straightforward ![c] := by
  have hlh : lo ≤ hi := hlo.trans hhi
  refine not_sf ![c] (by simpa using hH) lo hi r₀ hlo hhi hpos ?_
  have s0 := iter_zero lo hi ![c] r₀
  have s1 := iter_succ hlh ![c] (EuclideanSpace.single 0 r₀) 0 (by norm_num)
  simp only [Matrix.cons_val_fin_one] at s1
  rw [s1, s0, ← e₁]; exact hbad

lemma alg (a b : ℝ) (h8 : 8 ≤ 2 * a + b) (hQ : (a - 1) ^ 2 * |b - 1| < 1)
    (hA : ¬ (0 ≤ a ∧ 2 * a + 2 ≤ b)) (hG : ¬ (1 < a ∧ 0 ≤ b ∧ (1 + b) ^ 2 ≤ (a - 1) ^ 4)) :
    False := by
  have ha : 0 < a := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ (a - 1) ^ 2 := by nlinarith
    have h2 : |b - 1| = b - 1 := abs_of_nonneg (by linarith)
    rw [h2] at hQ
    nlinarith
  have hb : b < 2 * a + 2 := by
    by_contra hcon
    exact hA ⟨ha.le, by linarith⟩
  rcases le_or_gt b 1 with hb1 | hb1
  · have h2 : |b - 1| = 1 - b := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h2] at hQ
    have ha35 : 7 / 2 ≤ a := by linarith
    have hu : 25 / 4 ≤ (a - 1) ^ 2 := by nlinarith
    have hb0 : 0 ≤ b := by nlinarith
    apply hG
    refine ⟨by linarith, hb0, ?_⟩
    have : (1 + b) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have h2 : |b - 1| = b - 1 := abs_of_nonneg (by linarith)
    rw [h2] at hQ
    set u := a - 1 with hu
    have hu0 : 1 / 2 < u := by linarith
    rcases le_or_gt 0 (1 + 2 * u - u ^ 2) with hc | hc
    · have hb5 : 5 - 2 * u ≤ b - 1 := by linarith
      have h52 : 0 ≤ 5 - 2 * u := by nlinarith
      have key : u ^ 2 * (5 - 2 * u) - 1 = 2 * (u - 1 / 2) * (1 + 2 * u - u ^ 2) := by ring
      have k2 : 0 ≤ 2 * (u - 1 / 2) * (1 + 2 * u - u ^ 2) := by
        have : 0 ≤ u - 1 / 2 := by linarith
        positivity
      have k3 : u ^ 2 * (5 - 2 * u) ≤ u ^ 2 * (b - 1) :=
        mul_le_mul_of_nonneg_left hb5 (sq_nonneg u)
      linarith
    · have hu2 : 2 ≤ u := by nlinarith
      have hu4 : 4 ≤ u ^ 2 := by nlinarith
      have hb125 : b - 1 ≤ 1 / 4 := by nlinarith
      apply hG
      refine ⟨by linarith, by linarith, ?_⟩
      have : (1 + b) ^ 2 ≤ 6 := by nlinarith
      have : 16 ≤ u ^ 4 := by nlinarith
      nlinarith

end OMA.P2309_09961

open OMA.P2309_09961 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := by
  constructor
  · intro h hS
    by_contra hcon
    push Not at hcon
    have hh : h = ![h 0] := by ext i; fin_cases i; rfl
    have h2 : 2 ≤ h 0 := by simpa using hcon
    rw [hh] at hS
    refine case1 (h 0) (-1) 1 (-1) (-1 + h 0) (by norm_num) (by norm_num) (by linarith) ?_ ?_ ?_ hS
    · rw [cl_lo (by norm_num) (le_refl _)]; ring
    · unfold φ; rw [cl_lo (by norm_num) (le_refl _)]; norm_num
    · unfold φ
      rw [cl_lo (by norm_num) (le_refl _), cl_hi (by norm_num) (by linarith)]
      nlinarith
  · intro a b hS
    by_contra hcon
    push Not at hcon
    have hH : 0 < 2 * a + b := by linarith
    by_cases hQ : 1 ≤ (a - 1) ^ 2 * |b - 1|
    · set K := 1 + |1 - a| + |(1 - a) * (1 - b)| + |(1 - a) * (1 - b) * (1 - a)| with hK
      have k1 := abs_nonneg (1 - a)
      have k2 := abs_nonneg ((1 - a) * (1 - b))
      have k3 := abs_nonneg ((1 - a) * (1 - b) * (1 - a))
      have m0 : cl (-K) K 1 = 1 := cl_mid (by linarith) (by linarith)
      have m1 : cl (-K) K (1 - a) = 1 - a :=
        cl_mid (by linarith [neg_abs_le (1 - a)]) (by linarith [le_abs_self (1 - a)])
      have m2 : cl (-K) K ((1 - a) * (1 - b)) = (1 - a) * (1 - b) :=
        cl_mid (by linarith [neg_abs_le ((1 - a) * (1 - b))])
          (by linarith [le_abs_self ((1 - a) * (1 - b))])
      have m3 : cl (-K) K ((1 - a) * (1 - b) * (1 - a)) = (1 - a) * (1 - b) * (1 - a) :=
        cl_mid (by linarith [neg_abs_le ((1 - a) * (1 - b) * (1 - a))])
          (by linarith [le_abs_self ((1 - a) * (1 - b) * (1 - a))])
      refine case3 a b (-K) K 1 (1 - a) ((1 - a) * (1 - b)) ((1 - a) * (1 - b) * (1 - a))
        (by linarith) (by linarith) hH ?_ ?_ ?_ ?_ ?_ hS
      · rw [m0]; ring
      · rw [m1]; ring
      · rw [m2]; ring
      · unfold φ; rw [m0]; norm_num
      · unfold φ; rw [m0, m3]
        have e : ((1 - a) * (1 - b) * (1 - a)) ^ 2 = ((a - 1) ^ 2 * |b - 1|) ^ 2 := by
          rw [show ((a - 1) ^ 2 * |b - 1|) ^ 2 = ((a - 1) ^ 2) ^ 2 * (b - 1) ^ 2 by
            rw [mul_pow, sq_abs]]
          ring
        have : 1 ≤ ((a - 1) ^ 2 * |b - 1|) ^ 2 := by nlinarith
        nlinarith
    by_cases hA : 0 ≤ a ∧ 2 * a + 2 ≤ b
    · obtain ⟨ha, hb⟩ := hA
      have c0 : cl (-1) 1 (-a - 1) = -1 := cl_lo (by norm_num) (by linarith)
      have c1 : cl (-1) 1 (-1) = -1 := cl_lo (by norm_num) (le_refl _)
      have c2 : cl (-1) 1 (b - 1) = 1 := cl_hi (by norm_num) (by linarith)
      have c3 : cl (-1) 1 (b - 1 - a) = 1 := cl_hi (by norm_num) (by linarith)
      refine case3 a b (-1) 1 (-a - 1) (-1) (b - 1) (b - 1 - a)
        (by norm_num) (by norm_num) hH ?_ ?_ ?_ ?_ ?_ hS
      · rw [c0]; ring
      · rw [c1]; ring
      · rw [c2]; ring
      · unfold φ; rw [c0]; nlinarith
      · unfold φ; rw [c0, c3]; nlinarith
    by_cases hG : 1 < a ∧ 0 ≤ b ∧ (1 + b) ^ 2 ≤ (a - 1) ^ 4
    · obtain ⟨ha, hb, hq⟩ := hG
      have hu : 0 < a - 1 := by linarith
      set r := -(1 + b) / (a - 1) with hr
      have hr0 : r < 0 := div_neg_of_neg_of_pos (by linarith) hu
      set K := (1 + b) / (a - 1) + (a - 1) + 1 with hK
      have hK1 : (1 + b) / (a - 1) = -r := by rw [hr, neg_div, neg_neg]
      have c0 : cl (-K) 1 r = r := cl_mid (by linarith) (by linarith)
      have e1 : r - a * r = 1 + b := by
        have : r * (a - 1) = -(1 + b) := by rw [hr]; field_simp
        linarith
      have c1 : cl (-K) 1 (1 + b) = 1 := cl_hi (by linarith) (by linarith)
      have c2 : cl (-K) 1 1 = 1 := cl_hi (by linarith) (le_refl _)
      have c3 : cl (-K) 1 (1 - a) = 1 - a := cl_mid (by linarith) (by linarith)
      refine case3 a b (-K) 1 r (1 + b) 1 (1 - a) (by linarith) (by norm_num) hH ?_ ?_ ?_ ?_ ?_ hS
      · rw [c0]; linarith
      · rw [c1]; ring
      · rw [c2]; ring
      · unfold φ; rw [c0]; nlinarith
      · unfold φ; rw [c0, c3]
        have hrr : r ^ 2 * (a - 1) ^ 2 = (1 + b) ^ 2 := by
          have : r * (a - 1) = -(1 + b) := by rw [hr]; field_simp
          rw [← mul_pow, this]; ring
        have hp : 0 < (a - 1) ^ 2 := by positivity
        have : r ^ 2 ≤ (a - 1) ^ 2 := by
          by_contra hc
          push Not at hc
          have : (a - 1) ^ 2 * (a - 1) ^ 2 < r ^ 2 * (a - 1) ^ 2 :=
            mul_lt_mul_of_pos_right hc hp
          nlinarith
        nlinarith
    exact alg a b hcon (by linarith) hA hG
