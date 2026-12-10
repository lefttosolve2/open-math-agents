import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Monostable Homogeneous Simplex in Dimension Nine

Source: https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
Posed by Robert J. MacG. Dawson (1985), *Monostatic simplexes*, Amer. Math. Monthly 92, 541–546.
Credit: @udk13

Let Δ ⊂ ℝ⁹ be a nondegenerate 9-simplex of uniform density, whose centroid G is the mean of its
10 vertices. A facet F_k (opposite vertex v_k) is *stable* if the orthogonal projection of G onto
the affine hull of F_k lies in the relative interior of F_k. Δ is *monostable* if exactly one of
its 10 facets is stable.

Theorem (`main`): No homogeneous monostable 9-simplex exists in ℝ⁹.

## Proof Overview

1. **Riesz dual facet normals:** Centering the vertices `v' k = v k - centroid v` gives a basis
   `{v' j | j ≠ k}` of `ℝ⁹` for each `k`. The unique dual vectors `u k ∈ ℝ⁹` satisfying
   `⟪u k, v' j⟫ = 1` (`j ≠ k`) and `⟪u k, v' k⟫ = -9` satisfy `∑ u k = 0` and witness stability:
   if `∀ i ≠ k, ⟪u i, u k⟫ < ‖u k‖²`, then facet `k` is stable.
2. **Rooted norm-ascent tree:** A norm maximizer `r` of `‖u k‖` is necessarily stable. If Δ were
   monostable, every `k ≠ r` would be unstable and therefore admit a parent `par k ≠ k` with
   `‖u k‖² ≤ ⟪u (par k), u k⟫`, which strictly increases `‖u ·‖` and induces a rooted tree on
   `Fin 10` rooted at `r` with `‖u c‖ ≤ ‖u (par c)‖ cos(∠(u c, u (par c)))`.
3. **Spherical Bellman dynamic program & exact rational certificate:** A piecewise-linear upper
   envelope `Φ : Fin 9 → ℝ → ℝ` on `[0, π]` (18 uniform bins of width `π/18`, denominator `10⁵`)
   is verified via degree-10/12 Taylor bounds, concavity/convexity of `cos`, and exact integer
   quadratic checks (`decide`) to satisfy the spherical Bellman inequality and superadditivity.
   Strong induction on subtree sizes proves `∑_{v ∈ desc(k) \ {k}} ⟪u v, w⟫ ≤ ‖u k‖ · Φ(|desc(k)| - 1, ∠(u k, w))`
   for every unit vector `w`.
4. **Five-case contradiction:** Splitting on the largest child subtree size `m ∈ {1, …, 9}` of `r`
   and choosing an explicit unit dual test vector `w` in the plane of `u r` and the largest child
   yields `∑_{v ≠ r} ⟪u v, w⟫ < -⟪u r, w⟫` in all cases (`m = 9`, `m ≤ 5`, `m = 6, 7, 8`),
   contradicting `∑ u v = 0`.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open scoped RealInnerProductSpace

/-- Ambient 9-dimensional Euclidean space ℝ⁹. -/
abbrev Vec9 := EuclideanSpace ℝ (Fin 9)

/-- The centroid (mean of vertices) of a 9-simplex in ℝ⁹. -/
noncomputable def centroid (v : Fin 10 → Vec9) : Vec9 :=
  (1 / 10 : ℝ) • ∑ i : Fin 10, v i

/-- Facet `k` (opposite `v k`) is stable if the orthogonal projection of `centroid v` onto
`aff {v i | i ≠ k}` lies in the relative interior of the convex hull of `{v i | i ≠ k}`. -/
def IsStableFacet (v : Fin 10 → Vec9) (k : Fin 10) : Prop :=
  ∃ (w : Fin 10 → ℝ),
    w k = 0 ∧
    (∀ i : Fin 10, i ≠ k → 0 < w i) ∧
    (∑ i : Fin 10, w i = 1) ∧
    ∀ i j : Fin 10, i ≠ k → j ≠ k →
      ⟪(∑ m : Fin 10, w m • v m) - centroid v, v i - v j⟫ = 0

/-- A nondegenerate 9-simplex is monostable if it has a unique stable facet. -/
def IsMonostable (v : Fin 10 → Vec9) : Prop :=
  AffineIndependent ℝ v ∧ ∃! k : Fin 10, IsStableFacet v k

section Certificate

open Real Set

/-! ### Part 1: Alternating Taylor bounds for `Real.cos` and `Real.sin` on `[0, ∞)` -/

private lemma antideriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hpos : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact hpos x (interior_subset hx)
  intro x hx
  exact h0.trans (hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx)

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

private lemma sin_le_t1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
  antideriv_nonneg (f' := fun x => 1 - Real.cos x) (by simp)
    (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
    (fun x _ => by linarith [Real.cos_le_one x])

private lemma cos_ge_t2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
  antideriv_nonneg (f' := fun x => x - Real.sin x) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_le_t1 x hx])

private lemma sin_ge_t3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
  antideriv_nonneg (f' := fun x => Real.cos x - (1 - x ^ 2 / 2)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)))
      (by norm_num; ring))
    (fun x hx => by linarith [cos_ge_t2 x hx])

private lemma cos_le_t4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
  antideriv_nonneg (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_ge_t3 x hx])

private lemma sin_le_t5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
  antideriv_nonneg (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (by simp)
    (fun x _ => hasDerivAt_eq
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x))
      (by norm_num; ring))
    (fun x hx => by linarith [cos_le_t4 x hx])

private lemma cos_ge_t6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
  antideriv_nonneg (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_le_t5 x hx])

private lemma sin_ge_t7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
  antideriv_nonneg (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_sin x).sub
        ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)))
      (by norm_num; ring))
    (fun x hx => by linarith [cos_ge_t6 x hx])

private lemma cos_le_t8 :
    ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
  antideriv_nonneg (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_ge_t7 x hx])

private lemma sin_le_t9 :
    ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
  antideriv_nonneg (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) (by simp)
    (fun x _ => hasDerivAt_eq
      ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x))
      (by norm_num; ring))
    (fun x hx => by linarith [cos_le_t8 x hx])

private lemma cos_ge_t10 :
    ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) :=
  antideriv_nonneg (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_cos x).sub
        ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_le_t9 x hx])

private lemma sin_ge_t11 :
    ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) :=
  antideriv_nonneg (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((Real.hasDerivAt_sin x).sub
        ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)))
      (by norm_num; ring))
    (fun x hx => by linarith [cos_ge_t10 x hx])

private lemma cos_le_t12 :
    ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600) - Real.cos x :=
  antideriv_nonneg (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800)) (by simp)
    (fun x _ => hasDerivAt_eq
      ((((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub (Real.hasDerivAt_cos x))
      (by norm_num; ring))
    (fun x hx => by linarith [sin_ge_t11 x hx])

/-! ### Part 2: Elementary MVT concavity/convexity bounds for `Real.cos` -/

private lemma cos_le_tangent_half {x m : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ π / 2) (hm0 : 0 ≤ m) (hm1 : m ≤ π / 2) :
    Real.cos x ≤ Real.cos m - Real.sin m * (x - m) := by
  rcases lt_trichotomy m x with hmx | rfl | hxm
  · obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t)
      hmx (Real.continuous_cos.continuousOn) (fun t _ => Real.hasDerivAt_cos t)
    have hsin : Real.sin m ≤ Real.sin ξ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (le_of_lt hξ1)
    have hdiff : Real.cos x - Real.cos m = -Real.sin ξ * (x - m) := by
      have hpos : x - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmx)
      field_simp [hpos] at hslope
      linarith
    nlinarith
  · simp
  · obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t)
      hxm (Real.continuous_cos.continuousOn) (fun t _ => Real.hasDerivAt_cos t)
    have hsin : Real.sin ξ ≤ Real.sin m :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm1 (le_of_lt hξ2)
    have hdiff : Real.cos m - Real.cos x = -Real.sin ξ * (m - x) := by
      have hpos : m - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxm)
      field_simp [hpos] at hslope
      linarith
    nlinarith

private lemma cos_le_secant_upper {a b x : ℝ}
    (ha : π / 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ π) (hab : a < b) :
    Real.cos x ≤ ((b - x) / (b - a)) * Real.cos a + ((x - a) / (b - a)) * Real.cos b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le hax with rfl | hax'
  · rw [sub_self, zero_div, zero_mul, add_zero, div_self hba.ne', one_mul]
  rcases eq_or_lt_of_le hxb with rfl | hxb'
  · rw [sub_self, zero_div, zero_mul, zero_add, div_self hba.ne', one_mul]
  obtain ⟨ξ₁, ⟨h1a, h1x⟩, hs1⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t)
    hax' Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
  obtain ⟨ξ₂, ⟨h2x, h2b⟩, hs2⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t)
    hxb' Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
  have hsin : Real.sin ξ₂ ≤ Real.sin ξ₁ := by
    rw [← Real.sin_pi_sub ξ₂, ← Real.sin_pi_sub ξ₁]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hslope_le : (Real.cos x - Real.cos a) / (x - a) ≤ (Real.cos b - Real.cos x) / (b - x) := by
    linarith
  have h1 : 0 < x - a := sub_pos.mpr hax'
  have h2 : 0 < b - x := sub_pos.mpr hxb'
  rw [div_le_div_iff₀ h1 h2] at hslope_le
  have hmul : (b - a) * Real.cos x ≤ (b - x) * Real.cos a + (x - a) * Real.cos b := by nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hba]
  linarith

/-! ### Part 3: Exact rational certificate (`M = 18`, `D = 100000`) -/

private def M_grid : ℕ := 18
private def D_int : ℤ := 100000
private def D_real : ℝ := 100000

private def piLoQ : ℚ := 3141592 / 1000000
private def piHiQ : ℚ := 3141593 / 1000000

private def cosTaylorLoQ (x : ℚ) : ℚ :=
  let x2 := x * x
  1 - x2 / 2 + x2 ^ 2 / 24 - x2 ^ 3 / 720 + x2 ^ 4 / 40320 - x2 ^ 5 / 3628800

private def cosTaylorHiQ (x : ℚ) : ℚ :=
  let x2 := x * x
  1 - x2 / 2 + x2 ^ 2 / 24 - x2 ^ 3 / 720 + x2 ^ 4 / 40320 - x2 ^ 5 / 3628800 + x2 ^ 6 / 479001600

private def sinTaylorLoQ (x : ℚ) : ℚ :=
  let x2 := x * x
  x * (1 - x2 / 6 + x2 ^ 2 / 120 - x2 ^ 3 / 5040 + x2 ^ 4 / 362880 - x2 ^ 5 / 39916800)

private def sinTaylorHiQ (x : ℚ) : ℚ :=
  let x2 := x * x
  x * (1 - x2 / 6 + x2 ^ 2 / 120 - x2 ^ 3 / 5040 + x2 ^ 4 / 362880)

private def P_tan (j : Fin 9) : ℤ :=
  [100381, 98852, 94319, 86921, 76882, 64507, 50171, 34312, 17410].getD j.val 0

private def Q_tan (j : Fin 9) : ℤ :=
  [1521, 4517, 7376, 10011, 12341, 14297, 15818, 16859, 17387].getD j.val 0

private def CU (r : Fin 19) : ℤ :=
  [100000, 98481, 93970, 86603, 76605, 64279, 50001, 34203, 17365, 1,
   -17364, -34201, -49999, -64278, -76604, -86602, -93969, -98480, -100000].getD r.val 0

private def CL (r : Fin 19) : ℤ :=
  [100000, 98480, 93969, 86602, 76604, 64278, 49999, 34201, 17364, -1,
   -17365, -34203, -50001, -64279, -76605, -86603, -93970, -98481, -100000].getD r.val 0

private def CA (r : Fin 18) : ℤ :=
  if h : r.val < 9 then P_tan ⟨r.val, h⟩ else CU ⟨r.val, by omega⟩

private def CB (r : Fin 18) : ℤ :=
  if h : r.val < 9 then Q_tan ⟨r.val, h⟩
  else CU ⟨r.val, by omega⟩ - CU ⟨r.val + 1, by omega⟩

private def Y_row : Fin 9 → List ℤ
  | ⟨0, _⟩ => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => [100764, 99243, 97733, 93304, 88991, 82140, 75591, 67102, 59152, 50002, 41656, 32900, 25211, 17861, 11802, 6700, 3047, 760, 1]
  | ⟨2, _⟩ => [201912, 198867, 195845, 189879, 181188, 170037, 156860, 144240, 128016, 112813, 96754, 81194, 65545, 51215, 38464, 26836, 17190, 9624, 4240]
  | ⟨3, _⟩ => [303445, 298873, 294333, 286872, 273839, 261141, 243477, 224399, 203950, 180890, 159258, 137356, 115268, 93888, 74071, 56655, 40670, 27373, 16592]
  | ⟨4, _⟩ => [405365, 399261, 393199, 384238, 369554, 352639, 330880, 307233, 283158, 255341, 226314, 199007, 170320, 142942, 116764, 92595, 71277, 52151, 35892]
  | ⟨5, _⟩ => [507673, 500032, 492443, 481977, 465810, 444489, 421172, 393547, 362709, 331332, 296986, 263131, 231200, 196800, 164908, 134859, 107268, 82809, 60750]
  | ⟨6, _⟩ => [610371, 601188, 592065, 580089, 562435, 536883, 511975, 480194, 444679, 409834, 372030, 331047, 292383, 254846, 216059, 180600, 147754, 117761, 91059]
  | ⟨7, _⟩ => [713460, 702730, 692068, 678576, 659428, 632057, 603127, 567354, 530338, 488781, 447363, 401792, 357165, 315222, 272774, 230364, 191670, 156438, 124219]
  | ⟨8, _⟩ => [816942, 804659, 792452, 777439, 756793, 727944, 694625, 657136, 616326, 568727, 523143, 476266, 425098, 376511, 330713, 282834, 238606, 198343, 161962]

private def Y_val (k : Fin 9) (i : Fin 19) : ℤ := (Y_row k).getD i.val 0

private def betaIdx : Fin 3 → Fin 9 → Fin 9
  | ⟨0, _⟩, j => match j with
    | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨1, by omega⟩ | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩ | ⟨4, _⟩ => ⟨3, by omega⟩ | ⟨5, _⟩ => ⟨2, by omega⟩
    | ⟨6, _⟩ => ⟨2, by omega⟩ | ⟨7, _⟩ => ⟨1, by omega⟩ | ⟨8, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩, j => match j with
    | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨1, by omega⟩ | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩ | ⟨4, _⟩ => ⟨4, by omega⟩ | ⟨5, _⟩ => ⟨4, by omega⟩
    | ⟨6, _⟩ => ⟨3, by omega⟩ | ⟨7, _⟩ => ⟨3, by omega⟩ | ⟨8, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩, j => match j with
    | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨1, by omega⟩ | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩ | ⟨4, _⟩ => ⟨4, by omega⟩ | ⟨5, _⟩ => ⟨5, by omega⟩
    | ⟨6, _⟩ => ⟨5, by omega⟩ | ⟨7, _⟩ => ⟨4, by omega⟩ | ⟨8, _⟩ => ⟨3, by omega⟩

private def quadOk (P Q A B L : ℤ) : Bool :=
  decide (P * A ≤ D_int * L) &&
  decide ((P - Q) * (A + B) ≤ D_int * L) &&
  (if decide (0 < Q * B ∧ 0 < P * B - Q * A ∧ P * B - Q * A < 2 * Q * B) then
    decide ((P * B + Q * A) ^ 2 ≤ 4 * Q * B * D_int * L)
   else true)

private lemma quad_le_of_quadOk {P Q A B L : ℤ} (hok : quadOk P Q A B L = true)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((P : ℝ) - (Q : ℝ) * z) * ((A : ℝ) + (B : ℝ) * z) ≤ (D_int : ℝ) * (L : ℝ) := by
  simp only [quadOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h0, h1⟩, hmid⟩ := hok
  have h0r : (P : ℝ) * A ≤ (D_int : ℝ) * L := by exact_mod_cast h0
  have h1r : ((P : ℝ) - Q) * ((A : ℝ) + B) ≤ (D_int : ℝ) * L := by exact_mod_cast h1
  by_cases hQB : (0 : ℤ) < Q * B
  · have hQBr : (0 : ℝ) < (Q : ℝ) * B := by exact_mod_cast hQB
    by_cases hleft : P * B - Q * A ≤ 0
    · have hl : (P : ℝ) * B - Q * A ≤ 0 := by exact_mod_cast hleft
      have hdiff : ((P : ℝ) - Q * z) * (A + B * z) - (P : ℝ) * A =
          ((P : ℝ) * B - Q * A) * z - (Q * B) * z ^ 2 := by ring
      nlinarith [sq_nonneg z]
    · by_cases hright : 2 * Q * B ≤ P * B - Q * A
      · have hr : 2 * ((Q : ℝ) * B) ≤ (P : ℝ) * B - Q * A := by
          have : (2 * Q * B : ℝ) ≤ (P * B - Q * A : ℝ) := by exact_mod_cast hright
          linarith
        have hpos_term : 0 ≤ (P : ℝ) * B - Q * A - (Q : ℝ) * B * (1 + z) := by nlinarith
        have hdiff : ((P : ℝ) - Q * z) * (A + B * z) - ((P : ℝ) - Q) * (A + B) =
            -(1 - z) * (((P : ℝ) * B - Q * A) - (Q * B) * (1 + z)) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hz1) hpos_term]
      · have hcond : 0 < Q * B ∧ 0 < P * B - Q * A ∧ P * B - Q * A < 2 * Q * B := by omega
        simp only [hcond, and_self, ↓reduceIte, decide_eq_true_eq] at hmid
        have hm : ((P : ℝ) * B + Q * A) ^ 2 ≤ 4 * (Q : ℝ) * B * D_int * L := by exact_mod_cast hmid
        have hid : 4 * ((Q : ℝ) * B) * ((D_int : ℝ) * L - ((P : ℝ) - Q * z) * (A + B * z)) =
            (4 * (Q : ℝ) * B * D_int * L - ((P : ℝ) * B + Q * A) ^ 2) +
            (2 * ((Q : ℝ) * B) * z - ((P : ℝ) * B - Q * A)) ^ 2 := by ring
        nlinarith [sq_nonneg (2 * ((Q : ℝ) * B) * z - ((P : ℝ) * B - Q * A))]
  · have hQBr : (Q : ℝ) * B ≤ 0 := by exact_mod_cast (not_lt.mp hQB)
    have hconv : ((P : ℝ) - Q * z) * (A + B * z) =
        (1 - z) * ((P : ℝ) * A) + z * (((P : ℝ) - Q) * (A + B)) + ((Q : ℝ) * B) * (z * (1 - z)) := by
      ring
    have hzprod : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hQBr hzprod]

/-! ### Part 4: Decidable checks on rational Taylor bounds and integer tables -/

private def cMidQ (j : Fin 9) : ℚ := (2 * (j.val : ℚ) + 1) / 36

private lemma check_tan_Q :
    ∀ j : Fin 9,
      let c := cMidQ j
      let cos_hi := cosTaylorHiQ (c * piLoQ)
      let sin_lo := sinTaylorLoQ (c * piLoQ)
      let sin_hi := sinTaylorHiQ (c * piHiQ)
      let hs_lo := (piLoQ / 18) * sin_lo
      let hs_hi := (piHiQ / 18) * sin_hi
      let q : ℚ := (Q_tan j : ℚ) / 100000
      let p : ℚ := (P_tan j : ℚ) / 100000
      0 ≤ sin_lo ∧ cos_hi + q / 2 + (1 / 2) * max (hs_hi - q) (q - hs_lo) ≤ p := by
  intro j
  fin_cases j <;>
    norm_num [cMidQ, piLoQ, piHiQ, cosTaylorHiQ, sinTaylorLoQ, sinTaylorHiQ, P_tan, Q_tan]

private lemma check_CU_lo_Q :
    ∀ r : Fin 10,
      cosTaylorHiQ (((r.val : ℚ) / 18) * piLoQ) ≤ (CU ⟨r.val, by omega⟩ : ℚ) / 100000 ∧
      (CL ⟨r.val, by omega⟩ : ℚ) / 100000 ≤ cosTaylorLoQ (((r.val : ℚ) / 18) * piHiQ) := by
  intro r
  fin_cases r <;>
    norm_num [piLoQ, piHiQ, cosTaylorHiQ, cosTaylorLoQ, CU, CL]

private lemma check_CU_sym :
    ∀ r : Fin 9,
      CU ⟨18 - r.val, by omega⟩ = -CL ⟨r.val, by omega⟩ ∧
      CL ⟨18 - r.val, by omega⟩ = -CU ⟨r.val, by omega⟩ := by
  decide

private lemma check_PQ_pos :
    ∀ j : Fin 9, 0 ≤ Q_tan j ∧ Q_tan j < P_tan j := by
  decide

private lemma check_CL_pos :
    ∀ b : Fin 9, 0 < CL ⟨b.val, by omega⟩ := by
  decide

private lemma check_Y_mono :
    ∀ k : Fin 9, ∀ i : Fin 18,
      0 ≤ Y_val k ⟨i.val + 1, by omega⟩ ∧ Y_val k ⟨i.val + 1, by omega⟩ ≤ Y_val k ⟨i.val, by omega⟩ := by
  decide

private lemma check_Y_superadd :
    ∀ a b : Fin 9, (h : a.val + b.val < 9) → ∀ i : Fin 19,
      Y_val a i + Y_val b i ≤ Y_val ⟨a.val + b.val, h⟩ i := by
  decide

private def A_coeff (k : Fin 8) (r : Fin 18) : ℤ :=
  CA r + Y_val ⟨k.val, by omega⟩ ⟨r.val, by omega⟩

private def B_coeff (k : Fin 8) (r : Fin 18) : ℤ :=
  CB r + (Y_val ⟨k.val, by omega⟩ ⟨r.val, by omega⟩ - Y_val ⟨k.val, by omega⟩ ⟨r.val + 1, by omega⟩)

private lemma check_bellman_knots :
    ∀ k : Fin 8, ∀ i : Fin 19, ∀ j : Fin 9,
      (if h : j.val < i.val then
        let r : Fin 18 := ⟨i.val - j.val - 1, by omega⟩
        quadOk (P_tan j) (Q_tan j) (A_coeff k r - B_coeff k r) (B_coeff k r) (Y_val ⟨k.val + 1, by omega⟩ i)
      else
        let r : Fin 18 := ⟨j.val - i.val, by omega⟩
        quadOk (P_tan j) (Q_tan j) (A_coeff k r) (-B_coeff k r) (Y_val ⟨k.val + 1, by omega⟩ i)) = true := by
  decide

private lemma check_bellman_diag :
    ∀ k : Fin 8, ∀ i : Fin 18, ∀ j : Fin 9,
      let hv1 : ℤ :=
        if h1 : j.val < i.val then A_coeff k ⟨i.val - j.val - 1, by omega⟩ - B_coeff k ⟨i.val - j.val - 1, by omega⟩
        else if i.val = j.val then A_coeff k ⟨0, by omega⟩
        else A_coeff k ⟨j.val - i.val, by omega⟩
      let hv2 : ℤ :=
        if h1 : j.val < i.val then A_coeff k ⟨i.val - j.val, by omega⟩
        else if i.val = j.val then A_coeff k ⟨0, by omega⟩
        else A_coeff k ⟨j.val - i.val - 1, by omega⟩ - B_coeff k ⟨j.val - i.val - 1, by omega⟩
      P_tan j * hv1 ≤ D_int * Y_val ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩ ∧
      (P_tan j - Q_tan j) * hv1 ≤ D_int * Y_val ⟨k.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ ∧
      P_tan j * hv2 ≤ D_int * Y_val ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩ ∧
      (P_tan j - Q_tan j) * hv2 ≤ D_int * Y_val ⟨k.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  decide

private lemma check_case1 : Y_val ⟨8, by omega⟩ ⟨18, by omega⟩ < 2 * D_int := by decide
private lemma check_case2 : Y_val ⟨5, by omega⟩ ⟨18, by omega⟩ + Y_val ⟨4, by omega⟩ ⟨18, by omega⟩ < D_int := by decide
private lemma check_case2_small :
    ∀ k : Fin 4, 3 * Y_val ⟨k.val, by omega⟩ ⟨18, by omega⟩ ≤ (k.val : ℤ) * 16592 := by decide

private lemma check_cases345 :
    ∀ m : Fin 3, ∀ j : Fin 9,
      let b := betaIdx m j
      let k_sub : Fin 8 := ⟨m.val + 5, by omega⟩
      let r_sz : Fin 9 := ⟨3 - m.val, by omega⟩
      let lim : ℤ := CL ⟨b.val, by omega⟩ - 1 - Y_val r_sz ⟨18 - b.val, by omega⟩
      (0 ≤ lim) ∧
      (if h : b.val ≤ j.val then
        let idx : Fin 18 := ⟨17 - (j.val - b.val), by omega⟩
        quadOk (P_tan j) (Q_tan j) (A_coeff k_sub idx - B_coeff k_sub idx) (B_coeff k_sub idx) lim
      else
        let idx : Fin 18 := ⟨18 - (b.val - j.val), by omega⟩
        quadOk (P_tan j) (Q_tan j) (A_coeff k_sub idx) (-B_coeff k_sub idx) lim) = true := by
  decide

/-! ### Part 5: Analytic lifting of the certificate to `[0, π]` -/

private noncomputable def h_step : ℝ := π / 18

private lemma h_step_pos : 0 < h_step := by
  unfold h_step; positivity

private lemma cosTaylorLoQ_cast (q : ℚ) :
    ((cosTaylorLoQ q : ℚ) : ℝ) =
      1 - (q : ℝ) ^ 2 / 2 + (q : ℝ) ^ 4 / 24 - (q : ℝ) ^ 6 / 720 +
      (q : ℝ) ^ 8 / 40320 - (q : ℝ) ^ 10 / 3628800 := by
  simp only [cosTaylorLoQ]; push_cast; ring

private lemma cosTaylorHiQ_cast (q : ℚ) :
    ((cosTaylorHiQ q : ℚ) : ℝ) =
      1 - (q : ℝ) ^ 2 / 2 + (q : ℝ) ^ 4 / 24 - (q : ℝ) ^ 6 / 720 +
      (q : ℝ) ^ 8 / 40320 - (q : ℝ) ^ 10 / 3628800 + (q : ℝ) ^ 12 / 479001600 := by
  simp only [cosTaylorHiQ]; push_cast; ring

private lemma sinTaylorLoQ_cast (q : ℚ) :
    ((sinTaylorLoQ q : ℚ) : ℝ) =
      (q : ℝ) - (q : ℝ) ^ 3 / 6 + (q : ℝ) ^ 5 / 120 - (q : ℝ) ^ 7 / 5040 +
      (q : ℝ) ^ 9 / 362880 - (q : ℝ) ^ 11 / 39916800 := by
  simp only [sinTaylorLoQ]; push_cast; ring

private lemma sinTaylorHiQ_cast (q : ℚ) :
    ((sinTaylorHiQ q : ℚ) : ℝ) =
      (q : ℝ) - (q : ℝ) ^ 3 / 6 + (q : ℝ) ^ 5 / 120 - (q : ℝ) ^ 7 / 5040 +
      (q : ℝ) ^ 9 / 362880 := by
  simp only [sinTaylorHiQ]; push_cast; ring

private lemma piLoQ_lt_pi : (piLoQ : ℝ) < π := by
  have h := Real.pi_gt_d6
  have hq : (piLoQ : ℝ) = 3.141592 := by norm_num [piLoQ]
  linarith

private lemma pi_lt_piHiQ : π < (piHiQ : ℝ) := by
  have h := Real.pi_lt_d6
  have hq : (piHiQ : ℝ) = 3.141593 := by norm_num [piHiQ]
  linarith

private lemma cos_le_CU_half (r : Fin 10) :
    Real.cos ((r.val : ℝ) * h_step) ≤ (CU ⟨r.val, by omega⟩ : ℝ) / D_real := by
  have hr : (r.val : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
  have h0 : 0 ≤ ((r.val : ℚ) / 18 * piLoQ : ℚ) := by
    have : (0 : ℚ) ≤ r.val := Nat.cast_nonneg _
    have hp : (0 : ℚ) ≤ piLoQ := by norm_num [piLoQ]
    positivity
  have h0r : (0 : ℝ) ≤ (((r.val : ℚ) / 18 * piLoQ : ℚ) : ℝ) := by exact_mod_cast h0
  have hle1 : (((r.val : ℚ) / 18 * piLoQ : ℚ) : ℝ) ≤ (r.val : ℝ) * h_step := by
    push_cast; unfold h_step
    have hpi := piLoQ_lt_pi
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith
  have hle2 : (r.val : ℝ) * h_step ≤ π := by
    unfold h_step
    have hpi := Real.pi_pos
    nlinarith
  have hcos_anti : Real.cos ((r.val : ℝ) * h_step) ≤ Real.cos (((r.val : ℚ) / 18 * piLoQ : ℚ) : ℝ) :=
    Real.strictAntiOn_cos.antitoneOn ⟨h0r, hle1.trans hle2⟩ ⟨h0r.trans hle1, hle2⟩ hle1
  have htay : Real.cos (((r.val : ℚ) / 18 * piLoQ : ℚ) : ℝ) ≤
      ((cosTaylorHiQ ((r.val : ℚ) / 18 * piLoQ) : ℚ) : ℝ) := by
    rw [cosTaylorHiQ_cast]
    linarith [cos_le_t12 _ h0r]
  have hq : ((cosTaylorHiQ ((r.val : ℚ) / 18 * piLoQ) : ℚ) : ℝ) ≤
      (CU ⟨r.val, by omega⟩ : ℝ) / D_real := by
    have hc := (check_CU_lo_Q r).1
    have hc' : ((cosTaylorHiQ ((r.val : ℚ) / 18 * piLoQ) : ℚ) : ℝ) ≤
        (((CU ⟨r.val, by omega⟩ : ℚ) / 100000 : ℚ) : ℝ) := by exact_mod_cast hc
    simpa [D_real] using hc'
  linarith

private lemma CL_le_cos_half (r : Fin 10) :
    (CL ⟨r.val, by omega⟩ : ℝ) / D_real ≤ Real.cos ((r.val : ℝ) * h_step) := by
  have hr : (r.val : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
  have h0r : (0 : ℝ) ≤ (r.val : ℝ) * h_step := by
    have := h_step_pos; positivity
  have hle1 : (r.val : ℝ) * h_step ≤ (((r.val : ℚ) / 18 * piHiQ : ℚ) : ℝ) := by
    push_cast; unfold h_step
    have hpi := pi_lt_piHiQ
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith
  have hle2 : (((r.val : ℚ) / 18 * piHiQ : ℚ) : ℝ) ≤ π := by
    push_cast
    have hq : (piHiQ : ℝ) = 3.141593 := by norm_num [piHiQ]
    have hpi := Real.pi_gt_d6
    nlinarith
  have hcos_anti : Real.cos (((r.val : ℚ) / 18 * piHiQ : ℚ) : ℝ) ≤ Real.cos ((r.val : ℝ) * h_step) :=
    Real.strictAntiOn_cos.antitoneOn ⟨h0r, hle1.trans hle2⟩ ⟨h0r.trans hle1, hle2⟩ hle1
  have htay : ((cosTaylorLoQ ((r.val : ℚ) / 18 * piHiQ) : ℚ) : ℝ) ≤
      Real.cos (((r.val : ℚ) / 18 * piHiQ : ℚ) : ℝ) := by
    rw [cosTaylorLoQ_cast]
    linarith [cos_ge_t10 _ (h0r.trans hle1)]
  have hq : (CL ⟨r.val, by omega⟩ : ℝ) / D_real ≤
      ((cosTaylorLoQ ((r.val : ℚ) / 18 * piHiQ) : ℚ) : ℝ) := by
    have hc := (check_CU_lo_Q r).2
    have hc' : (((CL ⟨r.val, by omega⟩ : ℚ) / 100000 : ℚ) : ℝ) ≤
        ((cosTaylorLoQ ((r.val : ℚ) / 18 * piHiQ) : ℚ) : ℝ) := by exact_mod_cast hc
    simpa [D_real] using hc'
  linarith

private lemma cos_le_CU (r : Fin 19) :
    Real.cos ((r.val : ℝ) * h_step) ≤ (CU r : ℝ) / D_real := by
  by_cases h : r.val < 10
  · exact cos_le_CU_half ⟨r.val, h⟩
  · let s : Fin 9 := ⟨18 - r.val, by omega⟩
    have hrs : (r.val : ℝ) * h_step = π - (s.val : ℝ) * h_step := by
      have : (r.val : ℝ) + (s.val : ℝ) = 18 := by exact_mod_cast (show r.val + (18 - r.val) = 18 by omega)
      unfold h_step; rw [show (r.val : ℝ) = 18 - (s.val : ℝ) by linarith]; ring
    rw [hrs, Real.cos_pi_sub]
    have hcl := CL_le_cos_half ⟨s.val, by omega⟩
    have hsym : CU r = -CL ⟨s.val, by omega⟩ := by
      have := (check_CU_sym s).1
      convert this using 2
      ext; simp [s]; omega
    rw [hsym]; push_cast; rw [neg_div]; linarith

private lemma CL_le_cos (r : Fin 19) :
    (CL r : ℝ) / D_real ≤ Real.cos ((r.val : ℝ) * h_step) := by
  by_cases h : r.val < 10
  · exact CL_le_cos_half ⟨r.val, h⟩
  · let s : Fin 9 := ⟨18 - r.val, by omega⟩
    have hrs : (r.val : ℝ) * h_step = π - (s.val : ℝ) * h_step := by
      have : (r.val : ℝ) + (s.val : ℝ) = 18 := by exact_mod_cast (show r.val + (18 - r.val) = 18 by omega)
      unfold h_step; rw [show (r.val : ℝ) = 18 - (s.val : ℝ) by linarith]; ring
    rw [hrs, Real.cos_pi_sub]
    have hcu := cos_le_CU_half ⟨s.val, by omega⟩
    have hsym : CL r = -CU ⟨s.val, by omega⟩ := by
      have := (check_CU_sym s).2
      convert this using 2
      ext; simp [s]; omega
    rw [hsym]; push_cast; rw [neg_div]; linarith

private lemma cos_le_tan_bin (j : Fin 9) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.cos (((j.val : ℝ) + z) * h_step) ≤ ((P_tan j : ℝ) - (Q_tan j : ℝ) * z) / D_real := by
  let cQ : ℚ := cMidQ j
  let tm : ℝ := (cQ : ℝ) * π
  have hj8 : (j.val : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hx0 : 0 ≤ ((j.val : ℝ) + z) * h_step := by have := h_step_pos; nlinarith
  have hx1 : ((j.val : ℝ) + z) * h_step ≤ π / 2 := by unfold h_step; have := Real.pi_pos; nlinarith
  have htm0 : 0 ≤ tm := by
    have : (0 : ℝ) ≤ cQ := by simp only [cQ, cMidQ]; push_cast; linarith
    have := Real.pi_pos; positivity
  have htm1 : tm ≤ π / 2 := by
    have hc : (cQ : ℝ) ≤ 17 / 36 := by simp only [cQ, cMidQ]; push_cast; linarith
    have := Real.pi_pos; nlinarith
  have hdiff : ((j.val : ℝ) + z) * h_step - tm = h_step * (z - 1 / 2) := by
    simp only [tm, cQ, cMidQ, h_step]; push_cast; ring
  have htan := cos_le_tangent_half hx0 hx1 htm0 htm1
  rw [hdiff] at htan
  -- Bounds on tm using piLoQ and piHiQ
  have hc0 : (0 : ℝ) ≤ cQ := by simp only [cQ, cMidQ]; push_cast; linarith
  have hc17 : (cQ : ℝ) ≤ 17 / 36 := by simp only [cQ, cMidQ]; push_cast; linarith
  have hlo0 : (0 : ℝ) ≤ ((cQ * piLoQ : ℚ) : ℝ) := by
    push_cast
    have : (0 : ℝ) < piLoQ := by norm_num [piLoQ]
    nlinarith
  have hlo_tm : ((cQ * piLoQ : ℚ) : ℝ) ≤ tm := by
    push_cast; dsimp only [tm]; nlinarith [piLoQ_lt_pi]
  have htm_hi : tm ≤ ((cQ * piHiQ : ℚ) : ℝ) := by
    push_cast; dsimp only [tm]; nlinarith [pi_lt_piHiQ]
  have hhi_half : ((cQ * piHiQ : ℚ) : ℝ) ≤ π / 2 := by
    push_cast
    have hq : (piHiQ : ℝ) = 3.141593 := by norm_num [piHiQ]
    have hpi := Real.pi_gt_d6
    nlinarith
  -- cos(tm) ≤ cosTaylorHiQ(cQ * piLoQ)
  have hcos_tm : Real.cos tm ≤ ((cosTaylorHiQ (cQ * piLoQ) : ℚ) : ℝ) := by
    have h1 : Real.cos tm ≤ Real.cos ((cQ * piLoQ : ℚ) : ℝ) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hlo0, (hlo_tm.trans htm1).trans (by linarith [Real.pi_pos])⟩
        ⟨htm0, htm1.trans (by linarith [Real.pi_pos])⟩ hlo_tm
    have h2 : Real.cos ((cQ * piLoQ : ℚ) : ℝ) ≤ ((cosTaylorHiQ (cQ * piLoQ) : ℚ) : ℝ) := by
      rw [cosTaylorHiQ_cast]; linarith [cos_le_t12 _ hlo0]
    linarith
  -- sinTaylorLoQ(cQ * piLoQ) ≤ sin(tm) ≤ sinTaylorHiQ(cQ * piHiQ)
  have hsin_lo : ((sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ) ≤ Real.sin tm := by
    have h1 : Real.sin ((cQ * piLoQ : ℚ) : ℝ) ≤ Real.sin tm :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) htm1 hlo_tm
    have h2 : ((sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ) ≤ Real.sin ((cQ * piLoQ : ℚ) : ℝ) := by
      rw [sinTaylorLoQ_cast]; linarith [sin_ge_t11 _ hlo0]
    linarith
  have hsin_hi : Real.sin tm ≤ ((sinTaylorHiQ (cQ * piHiQ) : ℚ) : ℝ) := by
    have h1 : Real.sin tm ≤ Real.sin ((cQ * piHiQ : ℚ) : ℝ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi_half htm_hi
    have h2 : Real.sin ((cQ * piHiQ : ℚ) : ℝ) ≤ ((sinTaylorHiQ (cQ * piHiQ) : ℚ) : ℝ) := by
      rw [sinTaylorHiQ_cast]; linarith [sin_le_t9 _ (hlo0.trans (hlo_tm.trans htm_hi))]
    linarith
  -- Bounds on hs = h_step * sin(tm)
  have hcheck := check_tan_Q j
  have hsin_lo_nn : (0 : ℝ) ≤ ((sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ) := by
    exact_mod_cast hcheck.1
  have hstep_lo : (piLoQ : ℝ) / 18 ≤ h_step := by
    unfold h_step; linarith [piLoQ_lt_pi]
  have hstep_hi : h_step ≤ (piHiQ : ℝ) / 18 := by
    unfold h_step; linarith [pi_lt_piHiQ]
  have hstep_lo_nn : (0 : ℝ) ≤ (piLoQ : ℝ) / 18 := by
    norm_num [piLoQ]
  have hhs_lo : (((piLoQ / 18) * sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ) ≤ h_step * Real.sin tm := by
    push_cast
    exact mul_le_mul hstep_lo hsin_lo hsin_lo_nn (hstep_lo_nn.trans hstep_lo)
  have hhs_hi : h_step * Real.sin tm ≤ (((piHiQ / 18) * sinTaylorHiQ (cQ * piHiQ) : ℚ) : ℝ) := by
    push_cast
    exact mul_le_mul hstep_hi hsin_hi (hsin_lo_nn.trans hsin_lo) (hstep_lo_nn.trans (hstep_lo.trans hstep_hi))
  have hcheck2 : ((cosTaylorHiQ (cQ * piLoQ) : ℚ) : ℝ) + ((Q_tan j : ℝ) / D_real) / 2 +
      (1 / 2) * max ((((piHiQ / 18) * sinTaylorHiQ (cQ * piHiQ) : ℚ) : ℝ) - (Q_tan j : ℝ) / D_real)
        ((Q_tan j : ℝ) / D_real - (((piLoQ / 18) * sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ)) ≤
      (P_tan j : ℝ) / D_real := by
    have hq := hcheck.2
    have hqr : (((cosTaylorHiQ (cQ * piLoQ) + ((Q_tan j : ℚ) / 100000) / 2 +
        (1 / 2) * max ((piHiQ / 18) * sinTaylorHiQ (cQ * piHiQ) - (Q_tan j : ℚ) / 100000)
          ((Q_tan j : ℚ) / 100000 - (piLoQ / 18) * sinTaylorLoQ (cQ * piLoQ)) : ℚ) : ℝ)) ≤
        (((P_tan j : ℚ) / 100000 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [D_real] using hqr
  set q : ℝ := (Q_tan j : ℝ) / D_real
  set hs : ℝ := h_step * Real.sin tm
  set err : ℝ := max ((((piHiQ / 18) * sinTaylorHiQ (cQ * piHiQ) : ℚ) : ℝ) - q)
      (q - (((piLoQ / 18) * sinTaylorLoQ (cQ * piLoQ) : ℚ) : ℝ))
  have herr1 : hs - q ≤ err := le_trans (sub_le_sub_right hhs_hi q) (le_max_left _ _)
  have herr2 : q - hs ≤ err := le_trans (sub_le_sub_left hhs_lo q) (le_max_right _ _)
  have hlin : -(hs * (z - 1 / 2)) ≤ q / 2 - q * z + (1 / 2) * err := by
    by_cases hz : z ≤ 1 / 2
    · nlinarith
    · nlinarith
  have hmul_eq : Real.sin tm * (h_step * (z - 1 / 2)) = hs * (z - 1 / 2) := by ring
  rw [hmul_eq] at htan
  have hfin : Real.cos (((j.val : ℝ) + z) * h_step) ≤ (P_tan j : ℝ) / D_real - q * z := by
    linarith
  have hrhs : (P_tan j : ℝ) / D_real - q * z = ((P_tan j : ℝ) - (Q_tan j : ℝ) * z) / D_real := by
    simp only [q]; ring
  linarith

private lemma cos_le_aff_bin (r : Fin 18) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.cos (((r.val : ℝ) + w) * h_step) ≤ ((CA r : ℝ) - (CB r : ℝ) * w) / D_real := by
  by_cases h : r.val < 9
  · simp only [CA, CB, h, ↓reduceDIte]
    exact cos_le_tan_bin ⟨r.val, h⟩ hw0 hw1
  · simp only [CA, CB, h, ↓reduceDIte]
    have ha : π / 2 ≤ (r.val : ℝ) * h_step := by
      have hr9 : (9 : ℝ) ≤ r.val := by exact_mod_cast (show 9 ≤ r.val by omega)
      unfold h_step; nlinarith [Real.pi_pos]
    have hb : ((r.val : ℝ) + 1) * h_step ≤ π := by
      have hr17 : (r.val : ℝ) ≤ 17 := by exact_mod_cast (show r.val ≤ 17 by omega)
      unfold h_step; nlinarith [Real.pi_pos]
    have hab : (r.val : ℝ) * h_step < ((r.val : ℝ) + 1) * h_step := by linarith [h_step_pos]
    have hsec := cos_le_secant_upper (x := ((r.val : ℝ) + w) * h_step) ha
      (by nlinarith [h_step_pos]) (by nlinarith [h_step_pos]) hb hab
    have hba : ((r.val : ℝ) + 1) * h_step - (r.val : ℝ) * h_step = h_step := by ring
    have hc1 : (((r.val : ℝ) + 1) * h_step - ((r.val : ℝ) + w) * h_step) /
        (((r.val : ℝ) + 1) * h_step - (r.val : ℝ) * h_step) = 1 - w := by
      rw [hba]
      have hne := h_step_pos.ne'
      field_simp [hne]; ring
    have hc2 : (((r.val : ℝ) + w) * h_step - (r.val : ℝ) * h_step) /
        (((r.val : ℝ) + 1) * h_step - (r.val : ℝ) * h_step) = w := by
      rw [hba]
      have hne := h_step_pos.ne'
      field_simp [hne]; ring
    rw [hc1, hc2] at hsec
    have hcu0 := cos_le_CU ⟨r.val, by omega⟩
    have hcu1 : Real.cos (((r.val : ℝ) + 1) * h_step) ≤ (CU ⟨r.val + 1, by omega⟩ : ℝ) / D_real := by
      have := cos_le_CU ⟨r.val + 1, by omega⟩
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hcomb : (1 - w) * Real.cos ((r.val : ℝ) * h_step) + w * Real.cos (((r.val : ℝ) + 1) * h_step) ≤
        (1 - w) * ((CU ⟨r.val, by omega⟩ : ℝ) / D_real) + w * ((CU ⟨r.val + 1, by omega⟩ : ℝ) / D_real) := by
      nlinarith
    have hring : (1 - w) * ((CU ⟨r.val, by omega⟩ : ℝ) / D_real) +
        w * ((CU ⟨r.val + 1, by omega⟩ : ℝ) / D_real) =
        ((CU ⟨r.val, by omega⟩ : ℝ) - ((CU ⟨r.val, by omega⟩ : ℤ) - CU ⟨r.val + 1, by omega⟩ : ℤ) * w) / D_real := by
      push_cast; ring
    linarith

/-! ### Part 6: Piecewise-linear Bellman function `Phi` -/

private noncomputable def Phi (k : Fin 9) (θ : ℝ) : ℝ :=
  let s := θ / h_step
  let idx := min 17 (Nat.floor s)
  let w := s - (idx : ℝ)
  let y0 : ℝ := (Y_val k ⟨idx, by omega⟩ : ℝ) / D_real
  let y1 : ℝ := (Y_val k ⟨idx + 1, by omega⟩ : ℝ) / D_real
  y0 - (y0 - y1) * w

private lemma Phi_eq_on_bin (k : Fin 9) (i : Fin 18) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Phi k (((i.val : ℝ) + x) * h_step) =
      ((Y_val k ⟨i.val, by omega⟩ : ℝ) -
        ((Y_val k ⟨i.val, by omega⟩ : ℝ) - (Y_val k ⟨i.val + 1, by omega⟩ : ℝ)) * x) / D_real := by
  have hs : (((i.val : ℝ) + x) * h_step) / h_step = (i.val : ℝ) + x :=
    mul_div_cancel_right₀ _ h_step_pos.ne'
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · have hfl : Nat.floor ((i.val : ℝ) + x) = i.val := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith, by linarith⟩
    have hmin : min 17 (Nat.floor ((i.val : ℝ) + x)) = i.val := by
      rw [hfl]; omega
    simp only [Phi, hs, hmin]
    ring
  · have hfl : Nat.floor ((i.val : ℝ) + 1) = i.val + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    by_cases hi17 : i.val = 17
    · have hmin : min 17 (Nat.floor ((i.val : ℝ) + 1)) = 17 := by rw [hfl]; omega
      simp only [Phi, hs, hmin]
      simp only [hi17]
      ring
    · have hmin : min 17 (Nat.floor ((i.val : ℝ) + 1)) = i.val + 1 := by rw [hfl]; omega
      simp only [Phi, hs, hmin]
      push_cast; ring

private lemma Phi_at_knot (k : Fin 9) (i : Fin 19) :
    Phi k ((i.val : ℝ) * h_step) = (Y_val k i : ℝ) / D_real := by
  by_cases h : i.val < 18
  · have := Phi_eq_on_bin k ⟨i.val, h⟩ (le_refl 0) (by norm_num)
    simpa using this
  · have hi : i.val = 18 := by omega
    have hbin := Phi_eq_on_bin k ⟨17, by omega⟩ (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1)
    have h18 : (((17 : ℕ) : ℝ) + 1) * h_step = (i.val : ℝ) * h_step := by rw [hi]; push_cast; ring
    rw [h18] at hbin
    have hfin : (⟨17 + 1, by omega⟩ : Fin 19) = i := by ext; simp [hi]
    rw [hfin] at hbin
    simpa [sub_sub_cancel] using hbin

private lemma Phi_at_pi (k : Fin 9) :
    Phi k π = (Y_val k ⟨18, by omega⟩ : ℝ) / D_real := by
  have hpi : (18 : ℝ) * h_step = π := by unfold h_step; ring
  rw [← hpi]
  exact Phi_at_knot k ⟨18, by omega⟩

private lemma exists_bin_of_Icc_pi {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ∃ (i : Fin 18) (x : ℝ), 0 ≤ x ∧ x ≤ 1 ∧ θ = ((i.val : ℝ) + x) * h_step := by
  let s := θ / h_step
  have hs0 : 0 ≤ s := div_nonneg h0 h_step_pos.le
  have hs18 : s ≤ 18 := by
    rw [div_le_iff₀ h_step_pos]; unfold h_step at *; linarith
  by_cases hlt : s < 18
  · let n := Nat.floor s
    have hn : n < 18 := (Nat.floor_lt hs0).mpr hlt
    refine ⟨⟨n, hn⟩, s - n, sub_nonneg.mpr (Nat.floor_le hs0), ?_, ?_⟩
    · have := Nat.lt_floor_add_one s; linarith
    · dsimp only [s]; field_simp [h_step_pos.ne']; ring
  · have hs_eq : s = 18 := le_antisymm hs18 (not_lt.mp hlt)
    refine ⟨⟨17, by omega⟩, 1, by norm_num, le_refl 1, ?_⟩
    have : θ = 18 * h_step := by
      have := (div_eq_iff h_step_pos.ne').mp hs_eq; linarith
    push_cast; linarith

private lemma exists_bin_of_Icc_half {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π / 2) :
    ∃ (j : Fin 9) (z : ℝ), 0 ≤ z ∧ z ≤ 1 ∧ α = ((j.val : ℝ) + z) * h_step := by
  let s := α / h_step
  have hs0 : 0 ≤ s := div_nonneg h0 h_step_pos.le
  have hs9 : s ≤ 9 := by
    rw [div_le_iff₀ h_step_pos]; unfold h_step at *; linarith
  by_cases hlt : s < 9
  · let n := Nat.floor s
    have hn : n < 9 := (Nat.floor_lt hs0).mpr hlt
    refine ⟨⟨n, hn⟩, s - n, sub_nonneg.mpr (Nat.floor_le hs0), ?_, ?_⟩
    · have := Nat.lt_floor_add_one s; linarith
    · dsimp only [s]; field_simp [h_step_pos.ne']; ring
  · have hs_eq : s = 9 := le_antisymm hs9 (not_lt.mp hlt)
    refine ⟨⟨8, by omega⟩, 1, by norm_num, le_refl 1, ?_⟩
    have : α = 9 * h_step := by
      have := (div_eq_iff h_step_pos.ne').mp hs_eq; linarith
    push_cast; linarith

private lemma Phi_zero {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : Phi ⟨0, by omega⟩ θ = 0 := by
  obtain ⟨i, x, hx0, hx1, rfl⟩ := exists_bin_of_Icc_pi h0 h1
  rw [Phi_eq_on_bin ⟨0, by omega⟩ i hx0 hx1]
  have hy0 : Y_val ⟨0, by omega⟩ ⟨i.val, by omega⟩ = 0 := by
    fin_cases i <;> decide
  have hy1 : Y_val ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ = 0 := by
    fin_cases i <;> decide
  rw [hy0, hy1]
  norm_num

private lemma Phi_nonneg (k : Fin 9) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ Phi k θ := by
  obtain ⟨i, x, hx0, hx1, rfl⟩ := exists_bin_of_Icc_pi h0 h1
  rw [Phi_eq_on_bin k i hx0 hx1]
  have hm := check_Y_mono k i
  have h1' : (0 : ℝ) ≤ Y_val k ⟨i.val + 1, by omega⟩ := by exact_mod_cast hm.1
  have h2' : (Y_val k ⟨i.val + 1, by omega⟩ : ℝ) ≤ Y_val k ⟨i.val, by omega⟩ := by exact_mod_cast hm.2
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  exact div_nonneg (by nlinarith) hD.le

private lemma Y_val_antitone (k : Fin 9) {a b : Fin 19} (hab : a.val ≤ b.val) :
    Y_val k b ≤ Y_val k a := by
  induction hb : b.val generalizing b with
  | zero =>
    have : a = b := by ext; omega
    subst this; exact le_refl _
  | succ n ih =>
    by_cases h : a.val = n + 1
    · have : a = b := by ext; omega
      subst this; exact le_refl _
    · have hle : a.val ≤ n := by omega
      have h1 : Y_val k ⟨n + 1, by omega⟩ ≤ Y_val k ⟨n, by omega⟩ := (check_Y_mono k ⟨n, by omega⟩).2
      have h2 : Y_val k ⟨n, by omega⟩ ≤ Y_val k a := ih hle rfl
      have hbeq : b = ⟨n + 1, by omega⟩ := by ext; exact hb
      rw [hbeq]
      exact h1.trans h2

private lemma Phi_antitone (k : Fin 9) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ π) :
    Phi k θ₂ ≤ Phi k θ₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt12
  · exact le_refl _
  obtain ⟨i₁, x₁, hx10, hx11, rfl⟩ := exists_bin_of_Icc_pi h0 (h12.trans h2)
  obtain ⟨i₂, x₂, hx20, hx21, rfl⟩ := exists_bin_of_Icc_pi (h0.trans h12) h2
  rw [Phi_eq_on_bin k i₁ hx10 hx11, Phi_eq_on_bin k i₂ hx20 hx21]
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  rw [div_le_div_iff_of_pos_right hD]
  have hlt_sum : (i₁.val : ℝ) + x₁ < (i₂.val : ℝ) + x₂ := by nlinarith [h_step_pos]
  by_cases hi : i₁.val = i₂.val
  · have hxeq : x₁ ≤ x₂ := by rw [hi] at hlt_sum; linarith
    have hm : (Y_val k ⟨i₁.val + 1, by omega⟩ : ℝ) ≤ Y_val k ⟨i₁.val, by omega⟩ := by
      exact_mod_cast (check_Y_mono k i₁).2
    have hfin1 : (⟨i₂.val, by omega⟩ : Fin 19) = ⟨i₁.val, by omega⟩ := by ext; exact hi.symm
    have hfin2 : (⟨i₂.val + 1, by omega⟩ : Fin 19) = ⟨i₁.val + 1, by omega⟩ := by ext; simp [hi]
    rw [hfin1, hfin2]; nlinarith
  · have hilt : i₁.val < i₂.val := by
      by_contra hge
      have hgt : i₂.val + 1 ≤ i₁.val := by omega
      have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast hgt
      linarith
    have hm1 : (Y_val k ⟨i₁.val + 1, by omega⟩ : ℝ) ≤ Y_val k ⟨i₁.val, by omega⟩ := by
      exact_mod_cast (check_Y_mono k i₁).2
    have hm2 : (Y_val k ⟨i₂.val + 1, by omega⟩ : ℝ) ≤ Y_val k ⟨i₂.val, by omega⟩ := by
      exact_mod_cast (check_Y_mono k i₂).2
    have hmid : (Y_val k ⟨i₂.val, by omega⟩ : ℝ) ≤ Y_val k ⟨i₁.val + 1, by omega⟩ := by
      exact_mod_cast Y_val_antitone k (a := ⟨i₁.val + 1, by omega⟩) (b := ⟨i₂.val, by omega⟩) (by simp; omega)
    nlinarith

private lemma Phi_superadd {a b : Fin 9} (hab : a.val + b.val < 9) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    Phi a θ + Phi b θ ≤ Phi ⟨a.val + b.val, hab⟩ θ := by
  obtain ⟨i, x, hx0, hx1, rfl⟩ := exists_bin_of_Icc_pi h0 h1
  rw [Phi_eq_on_bin a i hx0 hx1, Phi_eq_on_bin b i hx0 hx1, Phi_eq_on_bin _ i hx0 hx1]
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  rw [← add_div, div_le_div_iff_of_pos_right hD]
  have hs0 : (Y_val a ⟨i.val, by omega⟩ : ℝ) + Y_val b ⟨i.val, by omega⟩ ≤
      Y_val ⟨a.val + b.val, hab⟩ ⟨i.val, by omega⟩ := by
    exact_mod_cast check_Y_superadd a b hab ⟨i.val, by omega⟩
  have hs1 : (Y_val a ⟨i.val + 1, by omega⟩ : ℝ) + Y_val b ⟨i.val + 1, by omega⟩ ≤
      Y_val ⟨a.val + b.val, hab⟩ ⟨i.val + 1, by omega⟩ := by
    exact_mod_cast check_Y_superadd a b hab ⟨i.val + 1, by omega⟩
  nlinarith

private lemma H_le_aff_bin (k : Fin 8) (r : Fin 18) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.cos (((r.val : ℝ) + w) * h_step) + Phi ⟨k.val, by omega⟩ (((r.val : ℝ) + w) * h_step) ≤
      ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * w) / D_real := by
  have hc := cos_le_aff_bin r hw0 hw1
  have hp := Phi_eq_on_bin ⟨k.val, by omega⟩ r hw0 hw1
  rw [hp]
  have hring : ((CA r : ℝ) - (CB r : ℝ) * w) / D_real +
      ((Y_val ⟨k.val, by omega⟩ ⟨r.val, by omega⟩ : ℝ) -
        ((Y_val ⟨k.val, by omega⟩ ⟨r.val, by omega⟩ : ℝ) -
          (Y_val ⟨k.val, by omega⟩ ⟨r.val + 1, by omega⟩ : ℝ)) * w) / D_real =
      ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * w) / D_real := by
    simp only [A_coeff, B_coeff]; push_cast; ring
  linarith

private lemma affine_le_of_endpoints {c0 c1 d0 d1 a b x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b)
    (hL : c0 + c1 * a ≤ d0 + d1 * a) (hR : c0 + c1 * b ≤ d0 + d1 * b) :
    c0 + c1 * x ≤ d0 + d1 * x := by
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · have hxa : x = a := by linarith
    subst hxa; exact hL
  · have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) hba.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hL h1) (mul_le_mul_of_nonneg_left hR h2)
    have hEqL : (b - x) / (b - a) * (c0 + c1 * a) + (x - a) / (b - a) * (c0 + c1 * b) = c0 + c1 * x := by
      field_simp [hba.ne']; ring
    have hEqR : (b - x) / (b - a) * (d0 + d1 * a) + (x - a) / (b - a) * (d0 + d1 * b) = d0 + d1 * x := by
      field_simp [hba.ne']; ring
    linarith

private lemma diag_interp_le {P Q hv y0 y1 D z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h0 : P * hv ≤ D * y0) (h1 : (P - Q) * hv ≤ D * y1) :
    (P - Q * z) * hv ≤ D * (y0 - (y0 - y1) * z) := by
  have h := affine_le_of_endpoints (c0 := P * hv) (c1 := -Q * hv)
    (d0 := D * y0) (d1 := -D * (y0 - y1)) hz0 hz1 (by linarith) (by linarith)
  linarith

private lemma Phi_bellman (k : Fin 8) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) (hα0 : 0 ≤ α) (hα1 : α ≤ π / 2) :
    Real.cos α * max 0 (Real.cos |θ - α| + Phi ⟨k.val, by omega⟩ |θ - α|) ≤
      Phi ⟨k.val + 1, by omega⟩ θ := by
  obtain ⟨i, x, hx0, hx1, rfl⟩ := exists_bin_of_Icc_pi hθ0 hθ1
  obtain ⟨j, z, hz0, hz1, rfl⟩ := exists_bin_of_Icc_half hα0 hα1
  have hPhi_nn := Phi_nonneg ⟨k.val + 1, by omega⟩ hθ0 hθ1
  have hcos_nn : 0 ≤ Real.cos (((j.val : ℝ) + z) * h_step) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  rw [mul_max_of_nonneg _ _ hcos_nn, mul_zero]
  refine max_le hPhi_nn ?_
  have hcos_tan := cos_le_tan_bin j hz0 hz1
  have hPQ := check_PQ_pos j
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  have hD_eq : (D_int : ℝ) = D_real := by norm_num [D_int, D_real]
  have htan_nn : 0 ≤ ((P_tan j : ℝ) - (Q_tan j : ℝ) * z) / D_real := by
    have hq : (0 : ℝ) ≤ Q_tan j := by exact_mod_cast hPQ.1
    have hp : (Q_tan j : ℝ) < P_tan j := by exact_mod_cast hPQ.2
    exact div_nonneg (by nlinarith) hD.le
  by_cases hH : Real.cos |((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step| +
      Phi ⟨k.val, by omega⟩ |((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step| ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hcos_nn hH).trans hPhi_nn
  push Not at hH
  refine (mul_le_mul_of_nonneg_right hcos_tan hH.le).trans ?_
  rw [Phi_eq_on_bin ⟨k.val + 1, by omega⟩ i hx0 hx1]
  have hdiag := check_bellman_diag k i j
  have hk0 := check_bellman_knots k ⟨i.val, by omega⟩ j
  have hk1 := check_bellman_knots k ⟨i.val + 1, by omega⟩ j
  let y0 : ℝ := (Y_val ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩ : ℝ)
  let y1 : ℝ := (Y_val ⟨k.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ : ℝ)
  let Pj : ℝ := (P_tan j : ℝ)
  let Qj : ℝ := (Q_tan j : ℝ)
  have cast_le : ∀ {a b c : ℤ}, a * b ≤ D_int * c → (a : ℝ) * (b : ℝ) ≤ D_real * (c : ℝ) := by
    intro a b c h
    rw [← hD_eq]
    exact_mod_cast h
  -- Helper reducing the fractional goal to the unscaled integer-table bound:
  have reduce_bin : ∀ (r : Fin 18) (w : ℝ), 0 ≤ w → w ≤ 1 →
      |((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step| = ((r.val : ℝ) + w) * h_step →
      (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * w) ≤ D_real * (y0 - (y0 - y1) * x) →
      ((Pj - Qj * z) / D_real) *
        (Real.cos |((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step| +
          Phi ⟨k.val, by omega⟩ |((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step|) ≤
        (y0 - (y0 - y1) * x) / D_real := by
    intro r w hw0 hw1 hu hmain
    rw [hu]
    refine (mul_le_mul_of_nonneg_left (H_le_aff_bin k r hw0 hw1) htan_nn).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
    have hmulD := mul_le_mul_of_nonneg_right hmain hD.le
    linarith
  by_cases hij : j.val < i.val
  · have hdiff_nn : 0 ≤ ((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step := by
      have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hij
      nlinarith [h_step_pos]
    by_cases hxz : x ≤ z
    · let r : Fin 18 := ⟨i.val - j.val - 1, by omega⟩
      refine reduce_bin r (1 + x - z) (by linarith) (by linarith) ?_ ?_
      · rw [abs_of_nonneg hdiff_nn]
        have hr : (r.val : ℝ) + 1 + j.val = i.val := by exact_mod_cast (show r.val + 1 + j.val = i.val by dsimp [r]; omega)
        nlinarith
      · simp only [hij, ↓reduceDIte] at hk0 hdiag
        have hat0 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z)) ≤ D_real * y0 := by
          have hq := quad_le_of_quadOk hk0 hz0 hz1
          rw [hD_eq] at hq
          have : ((A_coeff k r - B_coeff k r : ℤ) : ℝ) + (B_coeff k r : ℝ) * z =
              (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z) := by push_cast; ring
          rw [this] at hq; exact hq
        have hd0 : Pj * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ)) ≤ D_real * y0 := by
          simpa [Pj, y0] using cast_le hdiag.1
        have hd1 : (Pj - Qj) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ)) ≤ D_real * y1 := by
          simpa [Pj, Qj, y1] using cast_le hdiag.2.1
        have hatz := diag_interp_le hz0 hz1 hd0 hd1
        have h := affine_le_of_endpoints
          (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z)))
          (c1 := -(Pj - Qj * z) * (B_coeff k r : ℝ))
          (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hx0 hxz
          (by linarith) (by linarith)
        linarith
    · have hzx : z ≤ x := le_of_not_ge hxz
      let r : Fin 18 := ⟨i.val - j.val, by omega⟩
      refine reduce_bin r (x - z) (by linarith) (by linarith) ?_ ?_
      · rw [abs_of_nonneg hdiff_nn]
        have hr : (r.val : ℝ) + j.val = i.val := by exact_mod_cast (show r.val + j.val = i.val by dsimp [r]; omega)
        nlinarith
      · have hj_i1 : j.val < i.val + 1 := by omega
        simp only [hj_i1, ↓reduceDIte] at hk1
        simp only [hij, ↓reduceDIte] at hdiag
        have hat1 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z)) ≤ D_real * y1 := by
          have hq := quad_le_of_quadOk hk1 hz0 hz1
          rw [hD_eq] at hq
          have hreq : (⟨i.val + 1 - j.val - 1, by omega⟩ : Fin 18) = r := by ext; dsimp [r]; omega
          rw [hreq] at hq
          have : ((A_coeff k r - B_coeff k r : ℤ) : ℝ) + (B_coeff k r : ℝ) * z =
              (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z) := by push_cast; ring
          rw [this] at hq; exact hq
        have hd0 : Pj * (A_coeff k r : ℝ) ≤ D_real * y0 := cast_le hdiag.2.2.1
        have hd1 : (Pj - Qj) * (A_coeff k r : ℝ) ≤ D_real * y1 := by
          simpa [Pj, Qj, y1] using cast_le hdiag.2.2.2
        have hatz := diag_interp_le hz0 hz1 hd0 hd1
        have h := affine_le_of_endpoints
          (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) + (B_coeff k r : ℝ) * z))
          (c1 := -(Pj - Qj * z) * (B_coeff k r : ℝ))
          (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hzx hx1
          (by linarith) (by linarith)
        linarith
  · by_cases hiej : i.val = j.val
    · let r : Fin 18 := ⟨0, by omega⟩
      by_cases hxz : x ≤ z
      · refine reduce_bin r (z - x) (by linarith) (by linarith) ?_ ?_
        · have : ((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step = -((z - x) * h_step) := by
            rw [hiej]; ring
          rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) h_step_pos.le)]; simp [r]
        · simp only [hij, ↓reduceDIte] at hk0
          dsimp only at hdiag
          rw [dif_neg hij, if_pos hiej, dif_neg hij, if_pos hiej] at hdiag
          have hat0 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z) ≤ D_real * y0 := by
            have hq := quad_le_of_quadOk hk0 hz0 hz1
            rw [hD_eq] at hq
            have hreq : (⟨j.val - i.val, by omega⟩ : Fin 18) = r := by ext; dsimp [r]; omega
            rw [hreq] at hq
            have : (A_coeff k r : ℝ) + ((-B_coeff k r : ℤ) : ℝ) * z =
                (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z := by push_cast; ring
            rw [this] at hq; exact hq
          have hd0 : Pj * (A_coeff k r : ℝ) ≤ D_real * y0 := cast_le hdiag.1
          have hd1 : (Pj - Qj) * (A_coeff k r : ℝ) ≤ D_real * y1 := by
            simpa [r, Pj, Qj, y1] using cast_le hdiag.2.1
          have hatz := diag_interp_le hz0 hz1 hd0 hd1
          have h := affine_le_of_endpoints
            (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z))
            (c1 := (Pj - Qj * z) * (B_coeff k r : ℝ))
            (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hx0 hxz
            (by linarith) (by linarith)
          linarith
      · have hzx : z ≤ x := le_of_not_ge hxz
        refine reduce_bin r (x - z) (by linarith) (by linarith) ?_ ?_
        · have : ((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step = (x - z) * h_step := by
            rw [hiej]; ring
          rw [this, abs_of_nonneg (mul_nonneg (by linarith) h_step_pos.le)]; simp [r]
        · have hj_i1 : j.val < i.val + 1 := by omega
          simp only [hj_i1, ↓reduceDIte] at hk1
          dsimp only at hdiag
          rw [dif_neg hij, if_pos hiej, dif_neg hij, if_pos hiej] at hdiag
          have hat1 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z)) ≤ D_real * y1 := by
            have hq := quad_le_of_quadOk hk1 hz0 hz1
            rw [hD_eq] at hq
            have hreq : (⟨i.val + 1 - j.val - 1, by omega⟩ : Fin 18) = r := by ext; dsimp [r]; omega
            rw [hreq] at hq
            have : ((A_coeff k r - B_coeff k r : ℤ) : ℝ) + (B_coeff k r : ℝ) * z =
                (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 - z) := by push_cast; ring
            rw [this] at hq; exact hq
          have hd0 : Pj * (A_coeff k r : ℝ) ≤ D_real * y0 := cast_le hdiag.2.2.1
          have hd1 : (Pj - Qj) * (A_coeff k r : ℝ) ≤ D_real * y1 := by
            simpa [r, Pj, Qj, y1] using cast_le hdiag.2.2.2
          have hatz := diag_interp_le hz0 hz1 hd0 hd1
          have h := affine_le_of_endpoints
            (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) + (B_coeff k r : ℝ) * z))
            (c1 := -(Pj - Qj * z) * (B_coeff k r : ℝ))
            (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hzx hx1
            (by linarith) (by linarith)
          linarith
    · have hiltj : i.val < j.val := by omega
      have hdiff_np : ((i.val : ℝ) + x) * h_step - ((j.val : ℝ) + z) * h_step ≤ 0 := by
        have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hiltj
        nlinarith [h_step_pos]
      by_cases hxz : x ≤ z
      · let r : Fin 18 := ⟨j.val - i.val, by omega⟩
        refine reduce_bin r (z - x) (by linarith) (by linarith) ?_ ?_
        · rw [abs_of_nonpos hdiff_np]
          have hr : (r.val : ℝ) + i.val = j.val := by exact_mod_cast (show r.val + i.val = j.val by dsimp [r]; omega)
          rw [show (j.val : ℝ) = (r.val : ℝ) + (i.val : ℝ) by linarith]; ring
        · simp only [hij, ↓reduceDIte] at hk0
          simp only [hij, hiej, ↓reduceDIte, ↓reduceIte] at hdiag
          have hat0 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z) ≤ D_real * y0 := by
            have hq := quad_le_of_quadOk hk0 hz0 hz1
            rw [hD_eq] at hq
            have : (A_coeff k r : ℝ) + ((-B_coeff k r : ℤ) : ℝ) * z =
                (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z := by push_cast; ring
            rw [this] at hq; exact hq
          have hd0 : Pj * (A_coeff k r : ℝ) ≤ D_real * y0 := cast_le hdiag.1
          have hd1 : (Pj - Qj) * (A_coeff k r : ℝ) ≤ D_real * y1 := by
            simpa [Pj, Qj, y1] using cast_le hdiag.2.1
          have hatz := diag_interp_le hz0 hz1 hd0 hd1
          have h := affine_le_of_endpoints
            (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z))
            (c1 := (Pj - Qj * z) * (B_coeff k r : ℝ))
            (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hx0 hxz
            (by linarith) (by linarith)
          linarith
      · have hzx : z ≤ x := le_of_not_ge hxz
        let r : Fin 18 := ⟨j.val - i.val - 1, by omega⟩
        refine reduce_bin r (1 + z - x) (by linarith) (by linarith) ?_ ?_
        · rw [abs_of_nonpos hdiff_np]
          have hr : (r.val : ℝ) + 1 + i.val = j.val := by exact_mod_cast (show r.val + 1 + i.val = j.val by dsimp [r]; omega)
          rw [show (j.val : ℝ) = (r.val : ℝ) + 1 + (i.val : ℝ) by linarith]; ring
        · have hnot_ji1 : ¬ (j.val < i.val + 1) := by omega
          simp only [hnot_ji1, ↓reduceDIte] at hk1
          simp only [hij, hiej, ↓reduceDIte, ↓reduceIte] at hdiag
          have hat1 : (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z) ≤ D_real * y1 := by
            have hq := quad_le_of_quadOk hk1 hz0 hz1
            rw [hD_eq] at hq
            have hreq : (⟨j.val - (i.val + 1), by omega⟩ : Fin 18) = r := by ext; dsimp [r]; omega
            rw [hreq] at hq
            have : (A_coeff k r : ℝ) + ((-B_coeff k r : ℤ) : ℝ) * z =
                (A_coeff k r : ℝ) - (B_coeff k r : ℝ) * z := by push_cast; ring
            rw [this] at hq; exact hq
          have hd0 : Pj * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ)) ≤ D_real * y0 := by
            simpa [Pj, y0] using cast_le hdiag.2.2.1
          have hd1 : (Pj - Qj) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ)) ≤ D_real * y1 := by
            simpa [Pj, Qj, y1] using cast_le hdiag.2.2.2
          have hatz := diag_interp_le hz0 hz1 hd0 hd1
          have h := affine_le_of_endpoints
            (c0 := (Pj - Qj * z) * ((A_coeff k r : ℝ) - (B_coeff k r : ℝ) * (1 + z)))
            (c1 := (Pj - Qj * z) * (B_coeff k r : ℝ))
            (d0 := D_real * y0) (d1 := -D_real * (y0 - y1)) hzx hx1
            (by linarith) (by linarith)
          linarith

private lemma case1_bound : Phi ⟨8, by omega⟩ π - 1 < 1 := by
  rw [Phi_at_pi]
  have hc : (Y_val ⟨8, by omega⟩ ⟨18, by omega⟩ : ℝ) < 2 * D_real := by
    have := check_case1
    have hD : (D_int : ℝ) = D_real := by norm_num [D_int, D_real]
    rw [← hD]; exact_mod_cast this
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]
  linarith

private lemma case2_bound : Phi ⟨5, by omega⟩ π + Phi ⟨4, by omega⟩ π < 1 := by
  rw [Phi_at_pi, Phi_at_pi, ← add_div]
  have hc : (Y_val ⟨5, by omega⟩ ⟨18, by omega⟩ : ℝ) + (Y_val ⟨4, by omega⟩ ⟨18, by omega⟩ : ℝ) < D_real := by
    have := check_case2
    have hD : (D_int : ℝ) = D_real := by norm_num [D_int, D_real]
    rw [← hD]; exact_mod_cast this
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  rw [div_lt_iff₀ hD]
  linarith

private lemma case2_small_bound (k : Fin 4) :
    Phi ⟨k.val, by omega⟩ π ≤ (k.val : ℝ) * (16592 / 300000 : ℝ) := by
  rw [Phi_at_pi]
  have hc : (3 : ℝ) * (Y_val ⟨k.val, by omega⟩ ⟨18, by omega⟩ : ℝ) ≤ (k.val : ℝ) * 16592 := by
    exact_mod_cast check_case2_small k
  unfold D_real
  linarith

private lemma cases345_bound (m : Fin 3) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 2) :
    ∃ β : ℝ, 0 ≤ β ∧ β < π / 2 ∧
      Real.cos α * max 0 (Real.cos (π - |α - β|) + Phi ⟨m.val + 5, by omega⟩ (π - |α - β|)) +
        Phi ⟨3 - m.val, by omega⟩ (π - β) < Real.cos β := by
  obtain ⟨j, z, hz0, hz1, rfl⟩ := exists_bin_of_Icc_half hα0 hα1
  let b : Fin 9 := betaIdx m j
  refine ⟨(b.val : ℝ) * h_step, ?_, ?_, ?_⟩
  · have := h_step_pos; positivity
  · have hb8 : (b.val : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
    unfold h_step; nlinarith [Real.pi_pos]
  have hcos_b : (CL ⟨b.val, by omega⟩ : ℝ) / D_real ≤ Real.cos ((b.val : ℝ) * h_step) :=
    CL_le_cos ⟨b.val, by omega⟩
  have hpi_b : π - (b.val : ℝ) * h_step = ((18 - b.val : ℕ) : ℝ) * h_step := by
    have : (18 - b.val : ℕ) + b.val = 18 := by omega
    have h' : ((18 - b.val : ℕ) : ℝ) + (b.val : ℝ) = 18 := by exact_mod_cast this
    unfold h_step; rw [show ((18 - b.val : ℕ) : ℝ) = 18 - (b.val : ℝ) by linarith]; ring
  have hPhi_rest : Phi ⟨3 - m.val, by omega⟩ (π - (b.val : ℝ) * h_step) =
      (Y_val ⟨3 - m.val, by omega⟩ ⟨18 - b.val, by omega⟩ : ℝ) / D_real := by
    rw [hpi_b]
    exact Phi_at_knot ⟨3 - m.val, by omega⟩ ⟨18 - b.val, by omega⟩
  rw [hPhi_rest]
  have hchk := check_cases345 m j
  set k_sub : Fin 8 := ⟨m.val + 5, by omega⟩
  set r_sz : Fin 9 := ⟨3 - m.val, by omega⟩
  set lim : ℤ := CL ⟨b.val, by omega⟩ - 1 - Y_val r_sz ⟨18 - b.val, by omega⟩
  have hlim_nn : (0 : ℝ) ≤ lim := by exact_mod_cast hchk.1
  have hD : (0 : ℝ) < D_real := by norm_num [D_real]
  have hD_eq : (D_int : ℝ) = D_real := by norm_num [D_int, D_real]
  -- It suffices to prove the first term ≤ lim / D_real!
  suffices hfirst : Real.cos (((j.val : ℝ) + z) * h_step) *
      max 0 (Real.cos (π - |((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step|) +
        Phi ⟨k_sub.val, by omega⟩ (π - |((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step|)) ≤
      (lim : ℝ) / D_real by
    have hlim_lt : (lim : ℝ) / D_real + (Y_val r_sz ⟨18 - b.val, by omega⟩ : ℝ) / D_real <
        (CL ⟨b.val, by omega⟩ : ℝ) / D_real := by
      rw [← add_div, div_lt_div_iff_of_pos_right hD]
      simp only [lim]; push_cast; linarith
    linarith
  have hcos_nn : 0 ≤ Real.cos (((j.val : ℝ) + z) * h_step) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  rw [mul_max_of_nonneg _ _ hcos_nn, mul_zero]
  refine max_le (div_nonneg hlim_nn hD.le) ?_
  have hcos_tan := cos_le_tan_bin j hz0 hz1
  have hPQ := check_PQ_pos j
  have htan_nn : 0 ≤ ((P_tan j : ℝ) - (Q_tan j : ℝ) * z) / D_real := by
    have hq : (0 : ℝ) ≤ Q_tan j := by exact_mod_cast hPQ.1
    have hp : (Q_tan j : ℝ) < P_tan j := by exact_mod_cast hPQ.2
    exact div_nonneg (by nlinarith) hD.le
  by_cases hH : Real.cos (π - |((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step|) +
      Phi ⟨k_sub.val, by omega⟩ (π - |((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step|) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hcos_nn hH).trans (div_nonneg hlim_nn hD.le)
  push Not at hH
  refine (mul_le_mul_of_nonneg_right hcos_tan hH.le).trans ?_
  by_cases hbj : (betaIdx m j).val ≤ j.val
  · have hdiff_nn : 0 ≤ ((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step := by
      have : (b.val : ℝ) ≤ j.val := by exact_mod_cast hbj
      nlinarith [h_step_pos]
    rw [abs_of_nonneg hdiff_nn]
    let idx : Fin 18 := ⟨17 - (j.val - b.val), by omega⟩
    have hu : π - (((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step) =
        ((idx.val : ℝ) + (1 - z)) * h_step := by
      have : idx.val + 1 + j.val = 18 + b.val := by dsimp [idx]; omega
      have h' : (idx.val : ℝ) + 1 + j.val = 18 + b.val := by exact_mod_cast this
      unfold h_step; nlinarith
    rw [hu]
    have hH_aff := H_le_aff_bin k_sub idx (w := 1 - z) (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_left hH_aff htan_nn).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
    have hq_ok := hchk.2
    simp only [hbj, ↓reduceDIte] at hq_ok
    have hq := quad_le_of_quadOk hq_ok hz0 hz1
    rw [hD_eq] at hq
    have heq : ((A_coeff k_sub idx - B_coeff k_sub idx : ℤ) : ℝ) + (B_coeff k_sub idx : ℝ) * z =
        (A_coeff k_sub idx : ℝ) - (B_coeff k_sub idx : ℝ) * (1 - z) := by push_cast; ring
    rw [heq] at hq
    nlinarith
  · have hdiff_np : ((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step ≤ 0 := by
      have : (j.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show j.val + 1 ≤ b.val by omega)
      nlinarith [h_step_pos]
    rw [abs_of_nonpos hdiff_np]
    let idx : Fin 18 := ⟨18 - (b.val - j.val), by omega⟩
    have hu : π - -(((j.val : ℝ) + z) * h_step - (b.val : ℝ) * h_step) =
        ((idx.val : ℝ) + z) * h_step := by
      have : idx.val + b.val = 18 + j.val := by dsimp [idx]; omega
      have h' : (idx.val : ℝ) + b.val = 18 + j.val := by exact_mod_cast this
      unfold h_step; nlinarith
    rw [hu]
    have hH_aff := H_le_aff_bin k_sub idx (w := z) hz0 hz1
    refine (mul_le_mul_of_nonneg_left hH_aff htan_nn).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
    have hq_ok := hchk.2
    simp only [hbj, ↓reduceDIte] at hq_ok
    have hq := quad_le_of_quadOk hq_ok hz0 hz1
    rw [hD_eq] at hq
    have heq : (A_coeff k_sub idx : ℝ) + ((-B_coeff k_sub idx : ℤ) : ℝ) * z =
        (A_coeff k_sub idx : ℝ) - (B_coeff k_sub idx : ℝ) * z := by push_cast; ring
    rw [heq] at hq
    nlinarith

end Certificate

section Geometry

open Real Set Finset

/-! ### Step 1: Dual normals `u : Fin 10 → Vec9` -/

private lemma centered_sum_zero (v : Fin 10 → Vec9) :
    ∑ i : Fin 10, (v i - centroid v) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [centroid]
  rw [← Nat.cast_smul_eq_nsmul ℝ 10, smul_smul]
  norm_num

private lemma linearIndependent_centered_erase {v : Fin 10 → Vec9} (hv : AffineIndependent ℝ v)
    (k : Fin 10) :
    LinearIndependent ℝ (fun j : {j : Fin 10 // j ≠ k} => v j.val - centroid v) := by
  let v' : Fin 10 → Vec9 := fun i => v i - centroid v
  have hsum_v' : ∑ i : Fin 10, v' i = 0 := centered_sum_zero v
  have hli_vsub : LinearIndependent ℝ (fun j : {j : Fin 10 // j ≠ k} => v' j.val - v' k) := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ v k).mp hv
    have heq : (fun j : {j : Fin 10 // j ≠ k} => v' j.val - v' k) =
        (fun j : {j : Fin 10 // j ≠ k} => v j.val -ᵥ v k) := by
      ext j
      simp only [v', vsub_eq_sub]
      exact sub_sub_sub_cancel_right _ _ _
    rw [heq]
    exact h
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : Fin 10 → ℝ := fun j => if h : j = k then 0 else c ⟨j, h⟩
  have hc'_sum_vec : ∑ j : Fin 10, c' j • v' j = 0 := by
    have hsplit : ∑ j : Fin 10, c' j • v' j =
        c' k • v' k + ∑ j ∈ Finset.univ.erase k, c' j • v' j :=
      (Finset.add_sum_erase Finset.univ (fun j => c' j • v' j) (Finset.mem_univ k)).symm
    rw [hsplit]
    have hck : c' k = 0 := by simp [c']
    rw [hck, zero_smul, zero_add]
    have hsub : ∑ j ∈ Finset.univ.erase k, c' j • v' j =
        ∑ j : {j : Fin 10 // j ≠ k}, c j • v' j.val := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight (by simp)) (by simp) ?_
      intro j _
      have hjk : j.val ≠ k := (Finset.mem_erase.mp j.2).1
      simp only [c', hjk, ↓reduceDIte]
      rfl
    rw [hsub, hc]
  let S : ℝ := (∑ j : Fin 10, c' j) / 10
  let d : Fin 10 → ℝ := fun j => c' j - S
  have hd_sum : ∑ j : Fin 10, d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, S]
    ring
  have hd_vec : ∑ j : Fin 10, d j • v' j = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc'_sum_vec, hsum_v',
      smul_zero, sub_self]
  have hd_vsub : ∑ j : {j : Fin 10 // j ≠ k}, d j.val • (v' j.val - v' k) = 0 := by
    have h1 : ∑ j : {j : Fin 10 // j ≠ k}, d j.val • (v' j.val - v' k) =
        ∑ j ∈ Finset.univ.erase k, d j • (v' j - v' k) := by
      symm
      rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight (by simp)) (by simp) ?_
      intro j _; rfl
    rw [h1]
    have h2 : ∑ j ∈ Finset.univ.erase k, d j • (v' j - v' k) =
        (∑ j ∈ Finset.univ.erase k, d j • v' j) - (∑ j ∈ Finset.univ.erase k, d j) • v' k := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h2]
    have h3 : ∑ j ∈ Finset.univ.erase k, d j = -d k := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
      linarith
    have h4 : ∑ j ∈ Finset.univ.erase k, d j • v' j = - (d k • v' k) := by
      have := Finset.add_sum_erase Finset.univ (fun j => d j • v' j) (Finset.mem_univ k)
      rw [hd_vec] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [h3, h4, neg_smul, sub_neg_eq_add, neg_add_cancel]
  have hd_zero_ne : ∀ j : {j : Fin 10 // j ≠ k}, d j.val = 0 :=
    (Fintype.linearIndependent_iff.mp hli_vsub) (fun j => d j.val) hd_vsub
  have hd_zero_k : d k = 0 := by
    have h1 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
    have h2 : ∑ j ∈ Finset.univ.erase k, d j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact hd_zero_ne ⟨j, (Finset.mem_erase.mp hj).1⟩
    linarith
  have hS : S = 0 := by
    have : c' k - S = 0 := hd_zero_k
    have hck : c' k = 0 := by simp [c']
    linarith
  intro j
  have hdj := hd_zero_ne j
  have : c' j.val - S = 0 := hdj
  have hc'j : c' j.val = c j := by simp [c', j.2]
  linarith

private noncomputable def dualBasis {v : Fin 10 → Vec9} (hv : AffineIndependent ℝ v)
    (k : Fin 10) : Module.Basis {j : Fin 10 // j ≠ k} ℝ Vec9 :=
  letI : Nonempty {j : Fin 10 // j ≠ k} :=
    ⟨⟨if k = 0 then 1 else 0, by by_cases hk : k = 0 <;> simp [hk, Ne.symm]⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_centered_erase hv k) (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, finrank_euclideanSpace_fin])

private lemma dual_normals_exist {v : Fin 10 → Vec9} (hv : AffineIndependent ℝ v) :
    ∃ u : Fin 10 → Vec9,
      (∀ k j : Fin 10, j ≠ k → ⟪u k, v j - centroid v⟫ = 1) ∧
      (∀ k : Fin 10, ⟪u k, v k - centroid v⟫ = -9) ∧
      (∑ k : Fin 10, u k = 0) ∧
      (∀ k : Fin 10, u k ≠ 0) ∧
      (∀ j k : Fin 10, j ≠ k → u j ≠ u k) ∧
      (∀ x : Vec9, (∀ m : Fin 10, ⟪u m, x⟫ = 0) → x = 0) := by
  let v' : Fin 10 → Vec9 := fun i => v i - centroid v
  have hsum_v' : ∑ i : Fin 10, v' i = 0 := centered_sum_zero v
  let b : ∀ k : Fin 10, Module.Basis {j : Fin 10 // j ≠ k} ℝ Vec9 := fun k => dualBasis hv k
  let φ : Fin 10 → (Vec9 →ₗ[ℝ] ℝ) := fun k => (b k).constr ℝ (fun _ => (1 : ℝ))
  let u : Fin 10 → Vec9 := fun k => (InnerProductSpace.toDual ℝ Vec9).symm (LinearMap.toContinuousLinearMap (φ k))
  have hu_apply : ∀ k x, ⟪u k, x⟫ = φ k x := fun k x => by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    exact ContinuousLinearMap.ext_iff.mp ((InnerProductSpace.toDual ℝ Vec9).apply_symm_apply
      (LinearMap.toContinuousLinearMap (φ k))) x
  have h_ne : ∀ k j : Fin 10, j ≠ k → ⟪u k, v' j⟫ = 1 := by
    intro k j hjk
    rw [hu_apply]
    have hb : (b k) ⟨j, hjk⟩ = v' j := by
      simp [b, dualBasis, coe_basisOfLinearIndependentOfCardEqFinrank, v']
    rw [← hb]
    simp [φ]
  have h_eq : ∀ k : Fin 10, ⟪u k, v' k⟫ = -9 := by
    intro k
    have hvk : v' k = - ∑ j ∈ Finset.univ.erase k, v' j := by
      have := Finset.add_sum_erase Finset.univ v' (Finset.mem_univ k)
      rw [hsum_v'] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hvk, inner_neg_right, inner_sum]
    have h9 : ∑ j ∈ Finset.univ.erase k, ⟪u k, v' j⟫ = 9 := by
      rw [Finset.sum_congr rfl (fun j hj => h_ne k j (Finset.mem_erase.mp hj).1)]
      simp
    linarith
  have h_sum_u : ∑ k : Fin 10, u k = 0 := by
    have h_orth : ∀ j : {j : Fin 10 // j ≠ 0}, ⟪∑ k : Fin 10, u k, v' j.val⟫ = 0 := by
      intro j
      rw [sum_inner]
      rw [← Finset.add_sum_erase Finset.univ (fun k => ⟪u k, v' j.val⟫) (Finset.mem_univ j.val)]
      rw [h_eq j.val]
      have h9 : ∑ k ∈ Finset.univ.erase j.val, ⟪u k, v' j.val⟫ = 9 := by
        rw [Finset.sum_congr rfl (fun k hk => h_ne k j.val (Ne.symm (Finset.mem_erase.mp hk).1))]
        simp
      linarith
    have h_all : ∀ x : Vec9, ⟪∑ k : Fin 10, u k, x⟫ = 0 := by
      intro x
      rw [← (b 0).sum_repr x, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_right]
      have hb : (b 0) j = v' j.val := by
        simp [b, dualBasis, coe_basisOfLinearIndependentOfCardEqFinrank, v']
      rw [hb, h_orth j, mul_zero]
    exact inner_self_eq_zero.mp (h_all _)
  have h_ne0 : ∀ k : Fin 10, u k ≠ 0 := by
    intro k h0
    let j : Fin 10 := if k = 0 then 1 else 0
    have hjk : j ≠ k := by
      by_cases hk : k = 0
      · simp [j, hk]
      · simp [j, hk, Ne.symm hk]
    have h1 := h_ne k j hjk
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  have h_inj : ∀ j k : Fin 10, j ≠ k → u j ≠ u k := by
    intro j k hjk heq
    have h1 := h_eq j
    have h2 := h_ne k j hjk
    rw [heq] at h1
    linarith
  have h_span : ∀ x : Vec9, (∀ m : Fin 10, ⟪u m, x⟫ = 0) → x = 0 := by
    intro x hx
    let a := (b 0).repr x
    have hx_repr : x = ∑ j : {j : Fin 10 // j ≠ 0}, a j • v' j.val := by
      conv_lhs => rw [← (b 0).sum_repr x]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb : (b 0) j = v' j.val := by
        simp [b, dualBasis, coe_basisOfLinearIndependentOfCardEqFinrank, v']
      rw [hb]
    have hsum_a : ∑ j : {j : Fin 10 // j ≠ 0}, a j = 0 := by
      have h0 := hx 0
      rw [hx_repr, inner_sum] at h0
      have : ∑ j : {j : Fin 10 // j ≠ 0}, ⟪u 0, a j • v' j.val⟫ = ∑ j : {j : Fin 10 // j ≠ 0}, a j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, h_ne 0 j.val j.2, mul_one]
      linarith
    have ha_zero : ∀ j : {j : Fin 10 // j ≠ 0}, a j = 0 := by
      intro m
      have hm := hx m.val
      rw [hx_repr, inner_sum] at hm
      have hsplit : ∑ j : {j : Fin 10 // j ≠ 0}, ⟪u m.val, a j • v' j.val⟫ =
          (∑ j : {j : Fin 10 // j ≠ 0}, a j) - 10 * a m := by
        rw [← Finset.add_sum_erase Finset.univ (fun j : {j : Fin 10 // j ≠ 0} => ⟪u m.val, a j • v' j.val⟫) (Finset.mem_univ m)]
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ m)]
        rw [inner_smul_right, h_eq m.val]
        have hrest : ∑ j ∈ Finset.univ.erase m, ⟪u m.val, a j • v' j.val⟫ =
            ∑ j ∈ Finset.univ.erase m, a j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j.val ≠ m.val := fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
          rw [inner_smul_right, h_ne m.val j.val hjm, mul_one]
        rw [hrest]; ring
      linarith
    rw [hx_repr]
    exact Finset.sum_eq_zero fun j _ => by rw [ha_zero j, zero_smul]
  exact ⟨u, h_ne, h_eq, h_sum_u, h_ne0, h_inj, h_span⟩

private lemma isStableFacet_of_inner_lt {v u : Fin 10 → Vec9}
    (h_ne : ∀ k j : Fin 10, j ≠ k → ⟪u k, v j - centroid v⟫ = 1)
    (h_eq : ∀ k : Fin 10, ⟪u k, v k - centroid v⟫ = -9)
    (h_sum_u : ∑ k : Fin 10, u k = 0)
    (h_ne0 : ∀ k : Fin 10, u k ≠ 0)
    (h_span : ∀ x : Vec9, (∀ m : Fin 10, ⟪u m, x⟫ = 0) → x = 0)
    (k : Fin 10) (hlt : ∀ i : Fin 10, i ≠ k → ⟪u i, u k⟫ < ‖u k‖ ^ 2) :
    IsStableFacet v k := by
  have hnorm_pos : 0 < ‖u k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (h_ne0 k))
  let w : Fin 10 → ℝ := fun i =>
    if i = k then 0 else (‖u k‖ ^ 2 - ⟪u i, u k⟫) / (10 * ‖u k‖ ^ 2)
  have hwk : w k = 0 := by simp [w]
  have hw_pos : ∀ i : Fin 10, i ≠ k → 0 < w i := by
    intro i hik
    simp only [w, hik, ↓reduceIte]
    exact div_pos (sub_pos.mpr (hlt i hik)) (by positivity)
  have hw_sum : ∑ i : Fin 10, w i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ k), hwk, zero_add]
    have hnum : ∑ i ∈ Finset.univ.erase k, (‖u k‖ ^ 2 - ⟪u i, u k⟫) = 10 * ‖u k‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      rw [← sum_inner]
      have hsu : ∑ i ∈ Finset.univ.erase k, u i = -u k := by
        have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)
        rw [h_sum_u] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [hsu, inner_neg_left, real_inner_self_eq_norm_sq]
      ring
    have hcongr : ∑ i ∈ Finset.univ.erase k, w i =
        (∑ i ∈ Finset.univ.erase k, (‖u k‖ ^ 2 - ⟪u i, u k⟫)) / (10 * ‖u k‖ ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => by simp [w, (Finset.mem_erase.mp hi).1]
    rw [hcongr, hnum, div_self (by positivity)]
  have hproj : (∑ m : Fin 10, w m • v m) - centroid v = (1 / ‖u k‖ ^ 2) • u k := by
    have hlhs : (∑ m : Fin 10, w m • v m) - centroid v = ∑ m : Fin 10, w m • (v m - centroid v) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    rw [hlhs]
    apply sub_eq_zero.mp
    apply h_span
    intro m
    rw [inner_sub_right, inner_sum, inner_smul_right]
    by_cases hmk : m = k
    · subst hmk
      have h1 : ∑ i : Fin 10, ⟪u m, w i • (v i - centroid v)⟫ = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hwk, zero_smul, inner_zero_right, zero_add]
        have : ∑ i ∈ Finset.univ.erase m, ⟪u m, w i • (v i - centroid v)⟫ =
            ∑ i ∈ Finset.univ.erase m, w i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [inner_smul_right, h_ne m i (Finset.mem_erase.mp hi).1, mul_one]
        rw [this]
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ m)
        linarith
      rw [h1, real_inner_self_eq_norm_sq]
      have hne : ‖u m‖ ≠ 0 := norm_ne_zero_iff.mpr (h_ne0 m)
      field_simp [hne]; ring
    · have h1 : ∑ i : Fin 10, ⟪u m, w i • (v i - centroid v)⟫ = 1 - 10 * w m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        rw [inner_smul_right, h_eq m]
        have hrest : ∑ i ∈ Finset.univ.erase m, ⟪u m, w i • (v i - centroid v)⟫ =
            ∑ i ∈ Finset.univ.erase m, w i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [inner_smul_right, h_ne m i (Finset.mem_erase.mp hi).1, mul_one]
        rw [hrest]
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ m)
        linarith
      rw [h1]
      simp only [w, hmk, ↓reduceIte]
      have hne : ‖u k‖ ≠ 0 := norm_ne_zero_iff.mpr (h_ne0 k)
      field_simp [hne]
      ring
  refine ⟨w, hwk, hw_pos, hw_sum, ?_⟩
  intro i j hik hjk
  rw [hproj, real_inner_smul_left]
  have hsub : v i - v j = (v i - centroid v) - (v j - centroid v) :=
    (sub_sub_sub_cancel_right (v i) (v j) (centroid v)).symm
  rw [hsub, inner_sub_right, h_ne k i hik, h_ne k j hjk, sub_self, mul_zero]

/-! ### Step 2: Finite rooted-tree structure induced by strict norm ascent -/

section Tree

variable (par : Fin 10 → Fin 10) (r : Fin 10) (f : Fin 10 → ℝ)

private noncomputable def desc (k : Fin 10) : Finset (Fin 10) :=
  letI := Classical.decPred (fun v : Fin 10 => ∃ n : ℕ, par^[n] v = k)
  Finset.univ.filter (fun v => ∃ n : ℕ, par^[n] v = k)

private def children (k : Fin 10) : Finset (Fin 10) :=
  (Finset.univ.erase k).filter (fun c => par c = k)

private lemma mem_desc_iff (k v : Fin 10) :
    v ∈ desc par k ↔ ∃ n : ℕ, par^[n] v = k := by
  simp [desc]

private lemma mem_children_iff (k c : Fin 10) :
    c ∈ children par k ↔ c ≠ k ∧ par c = k := by
  simp [children]

private lemma par_iter_r (hpar_r : par r = r) : ∀ n : ℕ, par^[n] r = r
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', par_iter_r hpar_r n, hpar_r]

private lemma f_le_par_iter (hpar_r : par r = r) (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    (v : Fin 10) : ∀ n : ℕ, f v ≤ f (par^[n] v)
  | 0 => le_refl _
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := f_le_par_iter hpar_r hpar_lt v n
    by_cases hr : par^[n] v = r
    · rw [hr] at h1
      rw [hr, hpar_r]; exact h1
    · exact h1.trans (hpar_lt _ hr).le

private lemma f_lt_of_mem_desc_erase (hpar_r : par r = r) (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    {k v : Fin 10} (hv : v ∈ desc par k) (hvk : v ≠ k) : f v < f k := by
  obtain ⟨n, hn⟩ := (mem_desc_iff par k v).mp hv
  cases n with
  | zero => exact absurd hn hvk
  | succ m =>
    rw [Function.iterate_succ_apply] at hn
    have hvr : v ≠ r := by
      intro h
      rw [h, hpar_r, par_iter_r par r hpar_r m] at hn
      exact hvk (h.trans hn)
    have h1 : f v < f (par v) := hpar_lt v hvr
    have h2 : f (par v) ≤ f k := by rw [← hn]; exact f_le_par_iter par r f hpar_r hpar_lt (par v) m
    linarith

private lemma mem_desc_r (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    (v : Fin 10) : v ∈ desc par r := by
  rw [mem_desc_iff]
  by_contra hno
  push Not at hno
  have hne_r : ∀ n : ℕ, par^[n] v ≠ r := fun n => hno n
  have hstrict : StrictMono (fun n : ℕ => f (par^[n] v)) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact hpar_lt _ (hne_r n)
  have hinj : Function.Injective (fun n : Fin 11 => par^[n.val] v) := by
    intro a b hab
    have hfeq : f (par^[a.val] v) = f (par^[b.val] v) := congrArg f hab
    exact Fin.ext (hstrict.injective hfeq)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

private lemma r_not_mem_desc (hpar_r : par r = r) {k : Fin 10} (hkr : k ≠ r) :
    r ∉ desc par k := by
  rw [mem_desc_iff]
  rintro ⟨n, hn⟩
  rw [par_iter_r par r hpar_r n] at hn
  exact hkr hn.symm

private lemma desc_card_le_nine (hpar_r : par r = r) {k : Fin 10} (hkr : k ≠ r) :
    (desc par k).card ≤ 9 := by
  have hsub : desc par k ⊆ Finset.univ.erase r := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro hvr
    rw [hvr] at hv
    exact r_not_mem_desc par r hpar_r hkr hv
  have hle := Finset.card_le_card hsub
  simpa using hle

private lemma desc_erase_eq_biUnion (hpar_r : par r = r) (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    (k : Fin 10) :
    (desc par k).erase k = (children par k).biUnion (desc par) := by
  ext v
  simp only [Finset.mem_erase, mem_desc_iff, Finset.mem_biUnion, mem_children_iff]
  constructor
  · rintro ⟨hvk, ⟨n, hn⟩⟩
    classical
    let m := Nat.find (⟨n, hn⟩ : ∃ t : ℕ, par^[t] v = k)
    have hm : par^[m] v = k := Nat.find_spec (⟨n, hn⟩ : ∃ t : ℕ, par^[t] v = k)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      exact hvk hm
    let p := m - 1
    have hp : p + 1 = m := by omega
    refine ⟨par^[p] v, ⟨?_, ?_⟩, p, rfl⟩
    · intro heq
      exact Nat.find_min (⟨n, hn⟩ : ∃ t : ℕ, par^[t] v = k) (by omega : p < m) heq
    · rw [← Function.iterate_succ_apply' par p v, Nat.succ_eq_add_one, hp, hm]
  · rintro ⟨c, ⟨hck, hpc⟩, ⟨m, hm⟩⟩
    refine ⟨?_, m + 1, ?_⟩
    · intro hvk
      subst hvk
      have h1 : f v < f c := f_lt_of_mem_desc_erase par r f hpar_r hpar_lt
        ((mem_desc_iff par c v).mpr ⟨m, hm⟩) (Ne.symm hck)
      have hcr : c ≠ r := by
        intro hcr; rw [hcr, hpar_r] at hpc; exact hck (hcr.trans hpc)
      have h2 : f c < f v := by rw [← hpc]; exact hpar_lt c hcr
      linarith
    · rw [Function.iterate_succ_apply', hm, hpc]

private lemma pairwiseDisjoint_desc_children (hpar_r : par r = r)
    (hpar_lt : ∀ k, k ≠ r → f k < f (par k)) (k : Fin 10) :
    (children par k : Set (Fin 10)).PairwiseDisjoint (desc par) := by
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint (desc par c₁) (desc par c₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hc₁k, hpc₁⟩ := (mem_children_iff par k c₁).mp hc₁
  obtain ⟨hc₂k, hpc₂⟩ := (mem_children_iff par k c₂).mp hc₂
  obtain ⟨n₁, hn₁⟩ := (mem_desc_iff par c₁ v).mp hv₁
  obtain ⟨n₂, hn₂⟩ := (mem_desc_iff par c₂ v).mp hv₂
  have hc₁r : c₁ ≠ r := by intro h; rw [h, hpar_r] at hpc₁; exact hc₁k (h.trans hpc₁)
  have hc₂r : c₂ ≠ r := by intro h; rw [h, hpar_r] at hpc₂; exact hc₂k (h.trans hpc₂)
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · let d := n₂ - n₁ - 1
    have hd : d + 1 + n₁ = n₂ := by omega
    have hk_desc : k ∈ desc par c₂ := by
      rw [mem_desc_iff]
      refine ⟨d, ?_⟩
      rw [← hpc₁, ← Function.iterate_succ_apply, ← hn₁, ← Function.iterate_add_apply, hd, hn₂]
    have h1 := f_lt_of_mem_desc_erase par r f hpar_r hpar_lt hk_desc (Ne.symm hc₂k)
    have h2 : f c₂ < f k := by rw [← hpc₂]; exact hpar_lt c₂ hc₂r
    linarith
  · exact hne (hn₁.symm.trans hn₂)
  · let d := n₁ - n₂ - 1
    have hd : d + 1 + n₂ = n₁ := by omega
    have hk_desc : k ∈ desc par c₁ := by
      rw [mem_desc_iff]
      refine ⟨d, ?_⟩
      rw [← hpc₂, ← Function.iterate_succ_apply, ← hn₂, ← Function.iterate_add_apply, hd, hn₁]
    have h1 := f_lt_of_mem_desc_erase par r f hpar_r hpar_lt hk_desc (Ne.symm hc₁k)
    have h2 : f c₁ < f k := by rw [← hpc₁]; exact hpar_lt c₁ hc₁r
    linarith

private lemma card_desc_erase (hpar_r : par r = r) (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    (k : Fin 10) :
    ((desc par k).erase k).card = ∑ c ∈ children par k, (desc par c).card := by
  rw [desc_erase_eq_biUnion par r f hpar_r hpar_lt k]
  exact Finset.card_biUnion (pairwiseDisjoint_desc_children par r f hpar_r hpar_lt k)

private lemma card_desc_pos (k : Fin 10) : 1 ≤ (desc par k).card := by
  have hmem : k ∈ desc par k := (mem_desc_iff par k k).mpr ⟨0, rfl⟩
  exact Finset.card_pos.mpr ⟨k, hmem⟩

private lemma card_desc_eq (hpar_r : par r = r) (hpar_lt : ∀ k, k ≠ r → f k < f (par k))
    (k : Fin 10) :
    (desc par k).card = 1 + ∑ c ∈ children par k, (desc par c).card := by
  have hmem : k ∈ desc par k := (mem_desc_iff par k k).mpr ⟨0, rfl⟩
  have h1 := Finset.card_erase_add_one hmem
  have h2 := card_desc_erase par r f hpar_r hpar_lt k
  omega

end Tree

/-! ### Step 3: Spherical Bellman induction and 5-case contradiction -/

private lemma angle_le_pi_div_two_of_cos_pos {x y : Vec9}
    (hpos : 0 < Real.cos (InnerProductGeometry.angle x y)) :
    InnerProductGeometry.angle x y ≤ π / 2 := by
  by_contra hgt
  push Not at hgt
  have hle : InnerProductGeometry.angle x y ≤ π := InnerProductGeometry.angle_le_pi x y
  have hlt : Real.cos (InnerProductGeometry.angle x y) < Real.cos (π / 2) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨InnerProductGeometry.angle_nonneg x y, hle⟩ hgt
  rw [Real.cos_pi_div_two] at hlt
  linarith

private lemma abs_sub_angle_le (x y z : Vec9) :
    |InnerProductGeometry.angle x z - InnerProductGeometry.angle y x| ≤
      InnerProductGeometry.angle y z := by
  rw [abs_le]
  constructor
  · have h := InnerProductGeometry.angle_le_angle_add_angle y z x
    rw [InnerProductGeometry.angle_comm z x] at h
    linarith
  · have h := InnerProductGeometry.angle_le_angle_add_angle x y z
    rw [InnerProductGeometry.angle_comm x y] at h
    linarith

private lemma exists_ortho_unit_decomposition (e₀ x : Vec9) (he₀ : ‖e₀‖ = 1) :
    ∃ e₁ : Vec9, ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫ = 0 ∧
      ⟪x, e₁⟫ = ‖x‖ * Real.sin (InnerProductGeometry.angle x e₀) := by
  let p : Vec9 := x - ⟪x, e₀⟫ • e₀
  have hp_orth : ⟪e₀, p⟫ = 0 := by
    simp only [p, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow,
      mul_one, real_inner_comm e₀ x, sub_self]
  have hcos : ⟪x, e₀⟫ = ‖x‖ * Real.cos (InnerProductGeometry.angle x e₀) := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm x e₀
    rw [he₀, mul_one] at h
    linarith
  have hp_sq : ‖p‖ ^ 2 = (‖x‖ * Real.sin (InnerProductGeometry.angle x e₀)) ^ 2 := by
    have h1 : ‖p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, ⟪x, e₀⟫ • e₀⟫ + ‖⟪x, e₀⟫ • e₀‖ ^ 2 :=
      norm_sub_sq_real x (⟪x, e₀⟫ • e₀)
    rw [inner_smul_right, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs] at h1
    have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x e₀)
    rw [h1, hcos]
    linear_combination -‖x‖ ^ 2 * hsc
  have hp_norm : ‖p‖ = ‖x‖ * Real.sin (InnerProductGeometry.angle x e₀) := by
    have hnn1 : 0 ≤ ‖p‖ := norm_nonneg p
    have hnn2 : 0 ≤ ‖x‖ * Real.sin (InnerProductGeometry.angle x e₀) :=
      mul_nonneg (norm_nonneg x) (InnerProductGeometry.sin_angle_nonneg x e₀)
    nlinarith [sq_abs ‖p‖]
  by_cases hp0 : p = 0
  · -- Pick a standard basis vector not parallel to e₀:
    let b0 : Vec9 := EuclideanSpace.single (0 : Fin 9) (1 : ℝ)
    let b1 : Vec9 := EuclideanSpace.single (1 : Fin 9) (1 : ℝ)
    have hb0 : ‖b0‖ = 1 := by simp [b0]
    have hb1 : ‖b1‖ = 1 := by simp [b1]
    have hb01 : ⟪b0, b1⟫ = 0 := by simp [b0, b1, EuclideanSpace.inner_single_left]
    let q0 : Vec9 := b0 - ⟪b0, e₀⟫ • e₀
    let q1 : Vec9 := b1 - ⟪b1, e₀⟫ • e₀
    have hq0_orth : ⟪e₀, q0⟫ = 0 := by
      simp only [q0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow,
        mul_one, real_inner_comm e₀ b0, sub_self]
    have hq1_orth : ⟪e₀, q1⟫ = 0 := by
      simp only [q1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow,
        mul_one, real_inner_comm e₀ b1, sub_self]
    have hnot_both : q0 ≠ 0 ∨ q1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0eq : b0 = ⟪b0, e₀⟫ • e₀ := sub_eq_zero.mp hboth.1
      have h1eq : b1 = ⟪b1, e₀⟫ • e₀ := sub_eq_zero.mp hboth.2
      have h0sq : ⟪b0, e₀⟫ ^ 2 = 1 := by
        have := congrArg (fun z => ‖z‖ ^ 2) h0eq
        simp [hb0, norm_smul, he₀] at this
        exact this.symm
      have h1sq : ⟪b1, e₀⟫ ^ 2 = 1 := by
        have := congrArg (fun z => ‖z‖ ^ 2) h1eq
        simp [hb1, norm_smul, he₀] at this
        exact this.symm
      have hprod : ⟪b0, e₀⟫ * ⟪b1, e₀⟫ = 0 := by
        have := hb01
        rw [h0eq, h1eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          he₀] at this
        linarith
      nlinarith
    have hx_orth_any : ∀ e₁ : Vec9, ⟪e₀, e₁⟫ = 0 → ⟪x, e₁⟫ = 0 := by
      intro e₁ he₁
      have hxeq : x = ⟪x, e₀⟫ • e₀ := sub_eq_zero.mp hp0
      rw [hxeq, real_inner_smul_left, he₁, mul_zero]
    have hsin0 : ‖x‖ * Real.sin (InnerProductGeometry.angle x e₀) = 0 := by
      rw [← hp_norm, hp0, norm_zero]
    rcases hnot_both with hq0 | hq1
    · refine ⟨‖q0‖⁻¹ • q0, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq0)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0)]
      · rw [inner_smul_right, hq0_orth, mul_zero]
      · rw [hx_orth_any _ (by rw [inner_smul_right, hq0_orth, mul_zero]), hsin0]
    · refine ⟨‖q1‖⁻¹ • q1, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq1)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq1)]
      · rw [inner_smul_right, hq1_orth, mul_zero]
      · rw [hx_orth_any _ (by rw [inner_smul_right, hq1_orth, mul_zero]), hsin0]
  · refine ⟨‖p‖⁻¹ • p, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
    · rw [inner_smul_right, hp_orth, mul_zero]
    · rw [inner_smul_right]
      have hxp : ⟪x, p⟫ = ‖p‖ ^ 2 := by
        have h1 : ⟪p, p⟫ = ⟪x, p⟫ - ⟪x, e₀⟫ * ⟪e₀, p⟫ := by
          simp only [p, inner_sub_left, real_inner_smul_left]
        rw [hp_orth, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at h1
        exact h1.symm
      rw [hxp, ← hp_norm]
      have hne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
      field_simp [hne]

private theorem no_monostable_of_bellman
    (Phi : Fin 9 → ℝ → ℝ)
    (Phi_zero : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ π → Phi ⟨0, by omega⟩ θ = 0)
    (Phi_antitone : ∀ (k : Fin 9) {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ π → Phi k θ₂ ≤ Phi k θ₁)
    (Phi_superadd : ∀ {a b : Fin 9} (hab : a.val + b.val < 9) {θ : ℝ}, 0 ≤ θ → θ ≤ π →
      Phi a θ + Phi b θ ≤ Phi ⟨a.val + b.val, hab⟩ θ)
    (Phi_bellman : ∀ (k : Fin 8) {θ α : ℝ}, 0 ≤ θ → θ ≤ π → 0 ≤ α → α ≤ π / 2 →
      Real.cos α * max 0 (Real.cos |θ - α| + Phi ⟨k.val, by omega⟩ |θ - α|) ≤
        Phi ⟨k.val + 1, by omega⟩ θ)
    (case1_bound : Phi ⟨8, by omega⟩ π - 1 < 1)
    (case2_bound : Phi ⟨5, by omega⟩ π + Phi ⟨4, by omega⟩ π < 1)
    (case2_small_bound : ∀ k : Fin 4, Phi ⟨k.val, by omega⟩ π ≤ (k.val : ℝ) * (16592 / 300000 : ℝ))
    (cases345_bound : ∀ (m : Fin 3) {α : ℝ}, 0 ≤ α → α ≤ π / 2 →
      ∃ β : ℝ, 0 ≤ β ∧ β < π / 2 ∧
        Real.cos α * max 0 (Real.cos (π - |α - β|) + Phi ⟨m.val + 5, by omega⟩ (π - |α - β|)) +
          Phi ⟨3 - m.val, by omega⟩ (π - β) < Real.cos β) :
    ¬ ∃ v : Fin 10 → Vec9, IsMonostable v := by
  rintro ⟨v, hv, ⟨k₀, _, hk₀_uniq⟩⟩
  obtain ⟨u, h_ne, h_eq, h_sum_u, h_ne0, h_inj, h_span⟩ := dual_normals_exist hv
  -- Choose root r maximizing ‖u r‖; r is stable, hence the unique stable facet
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image Finset.univ (fun k => ‖u k‖) Finset.univ_nonempty
  have hr_stab : IsStableFacet v r := by
    apply isStableFacet_of_inner_lt h_ne h_eq h_sum_u h_ne0 h_span r
    intro i hir
    have hdiff : 0 < ‖u i - u r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h_inj i r hir)))
    rw [norm_sub_sq_real] at hdiff
    have hle : ‖u i‖ ≤ ‖u r‖ := hr_max i (Finset.mem_univ i)
    have hsq : ‖u i‖ ^ 2 ≤ ‖u r‖ ^ 2 := by nlinarith [norm_nonneg (u i), norm_nonneg (u r)]
    linarith
  have hr_eq : r = k₀ := hk₀_uniq r hr_stab
  have h_not_stab : ∀ k : Fin 10, k ≠ r → ¬ IsStableFacet v k := by
    intro k hkr hk
    exact hkr ((hk₀_uniq k hk).trans hr_eq.symm)
  have h_exists_par : ∀ k : Fin 10, k ≠ r → ∃ p : Fin 10, p ≠ k ∧ ‖u k‖ ^ 2 ≤ ⟪u p, u k⟫ := by
    intro k hkr
    by_contra hno
    push Not at hno
    exact h_not_stab k hkr (isStableFacet_of_inner_lt h_ne h_eq h_sum_u h_ne0 h_span k hno)
  classical
  let par : Fin 10 → Fin 10 := fun k => if h : k = r then r else Classical.choose (h_exists_par k h)
  have hpar_r : par r = r := by simp [par]
  have hpar_ne : ∀ k : Fin 10, k ≠ r → par k ≠ k := fun k hkr => by
    simp only [par, hkr, ↓reduceDIte]
    exact (Classical.choose_spec (h_exists_par k hkr)).1
  have hpar_inner : ∀ k : Fin 10, k ≠ r → ‖u k‖ ^ 2 ≤ ⟪u (par k), u k⟫ := fun k hkr => by
    simp only [par, hkr, ↓reduceDIte]
    exact (Classical.choose_spec (h_exists_par k hkr)).2
  have hpar_lt : ∀ k : Fin 10, k ≠ r → ‖u k‖ < ‖u (par k)‖ := by
    intro k hkr
    have hne : u (par k) ≠ u k := h_inj _ _ (hpar_ne k hkr)
    have hdiff : 0 < ‖u (par k) - u k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real] at hdiff
    have hin := hpar_inner k hkr
    have hsq : ‖u k‖ ^ 2 < ‖u (par k)‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (u k), norm_nonneg (u (par k))]
  -- Helper wrapper PhiN for non-dependent Finset sums
  let PhiN : ℕ → ℝ → ℝ := fun n θ => if h : n < 9 then Phi ⟨n, h⟩ θ else 0
  have hPhiN_sum : ∀ (S : Finset (Fin 10)) (sz : Fin 10 → ℕ) (_ : ∑ x ∈ S, sz x < 9)
      {θ : ℝ}, 0 ≤ θ → θ ≤ π → ∑ x ∈ S, PhiN (sz x) θ ≤ PhiN (∑ x ∈ S, sz x) θ := by
    intro S sz
    induction S using Finset.induction_on with
    | empty =>
      intro _ θ h0 h1
      simp only [Finset.sum_empty, PhiN, show (0 : ℕ) < 9 by omega, ↓reduceDIte]
      rw [Phi_zero h0 h1]
    | insert a s ha ih =>
      intro hsum θ h0 h1
      rw [Finset.sum_insert ha] at hsum ⊢
      have hs_lt : ∑ x ∈ s, sz x < 9 := by omega
      have ha_lt : sz a < 9 := by omega
      have hih := ih hs_lt h0 h1
      have hsup := Phi_superadd (a := ⟨sz a, ha_lt⟩) (b := ⟨∑ x ∈ s, sz x, hs_lt⟩) hsum h0 h1
      rw [Finset.sum_insert ha]
      have h1 : PhiN (sz a) θ = Phi ⟨sz a, ha_lt⟩ θ := by simp [PhiN, ha_lt]
      have h2 : PhiN (∑ x ∈ s, sz x) θ = Phi ⟨∑ x ∈ s, sz x, hs_lt⟩ θ := by simp [PhiN, hs_lt]
      have h3 : PhiN (sz a + ∑ x ∈ s, sz x) θ = Phi ⟨sz a + ∑ x ∈ s, sz x, hsum⟩ θ := by
        simp [PhiN, hsum]
      rw [h1, h3]
      rw [h2] at hih
      linarith
  -- Edge norm-angle bound: for c ∈ children par k, ‖u c‖ ≤ ‖u k‖ * cos(angle (u c) (u k)) and angle ≤ π/2
  have hedge : ∀ k c : Fin 10, c ∈ children par k →
      ‖u c‖ ≤ ‖u k‖ * Real.cos (InnerProductGeometry.angle (u c) (u k)) ∧
      InnerProductGeometry.angle (u c) (u k) ≤ π / 2 := by
    intro k c hc
    obtain ⟨hck, hpc⟩ := (mem_children_iff par k c).mp hc
    have hcr : c ≠ r := by intro h; subst h; rw [hpar_r] at hpc; exact hck hpc
    have hin := hpar_inner c hcr
    rw [hpc] at hin
    have hcos_eq := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u c) (u k)
    rw [real_inner_comm] at hcos_eq
    have huc_pos : 0 < ‖u c‖ := norm_pos_iff.mpr (h_ne0 c)
    have huk_pos : 0 < ‖u k‖ := norm_pos_iff.mpr (h_ne0 k)
    have hmul_le : ‖u c‖ ^ 2 ≤ ‖u c‖ * (‖u k‖ * Real.cos (InnerProductGeometry.angle (u c) (u k))) := by
      nlinarith
    have hle : ‖u c‖ ≤ ‖u k‖ * Real.cos (InnerProductGeometry.angle (u c) (u k)) := by nlinarith
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (u c) (u k)) := by nlinarith
    exact ⟨hle, angle_le_pi_div_two_of_cos_pos hcos_pos⟩
  -- One-step Bellman lifting from a child c of k (given the descendant bound at c):
  have hbellman_step : ∀ (k c : Fin 10) (w : Vec9), ‖w‖ = 1 → c ∈ children par k →
      (desc par c).card < 9 →
      (∑ v ∈ (desc par c).erase c, ⟪u v, w⟫ ≤
        ‖u c‖ * PhiN ((desc par c).card - 1) (InnerProductGeometry.angle (u c) w)) →
      ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
        ‖u k‖ * PhiN ((desc par c).card) (InnerProductGeometry.angle (u k) w) := by
    intro k c w hw hc hlt9 hih
    have hc_mem : c ∈ desc par c := (mem_desc_iff par c c).mpr ⟨0, rfl⟩
    have hc_pos : 1 ≤ (desc par c).card := card_desc_pos par c
    rw [← Finset.add_sum_erase (desc par c) (fun v => ⟪u v, w⟫) hc_mem]
    have huc_w : ⟪u c, w⟫ = ‖u c‖ * Real.cos (InnerProductGeometry.angle (u c) w) := by
      have := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u c) w
      rw [hw, mul_one] at this; linarith
    set s : ℕ := (desc par c).card - 1
    have hs8 : s < 8 := by omega
    have hs9 : s < 9 := by omega
    have hs1 : s + 1 = (desc par c).card := by omega
    have hsum1 : ⟪u c, w⟫ + ∑ v ∈ (desc par c).erase c, ⟪u v, w⟫ ≤
        ‖u c‖ * (Real.cos (InnerProductGeometry.angle (u c) w) +
          Phi ⟨s, hs9⟩ (InnerProductGeometry.angle (u c) w)) := by
      simp only [PhiN, hs9, ↓reduceDIte] at hih
      linarith
    set θ := InnerProductGeometry.angle (u k) w
    set α := InnerProductGeometry.angle (u c) (u k)
    set φ := InnerProductGeometry.angle (u c) w
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
    have hθ1 : θ ≤ π := InnerProductGeometry.angle_le_pi _ _
    have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
    obtain ⟨huc_le, hα1⟩ := hedge k c hc
    have hφ1 : φ ≤ π := InnerProductGeometry.angle_le_pi _ _
    have htri : |θ - α| ≤ φ := abs_sub_angle_le (u k) (u c) w
    have habs0 : 0 ≤ |θ - α| := abs_nonneg _
    have hcos_le : Real.cos φ ≤ Real.cos |θ - α| :=
      Real.strictAntiOn_cos.antitoneOn ⟨habs0, htri.trans hφ1⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, hφ1⟩ htri
    have hPhi_le : Phi ⟨s, hs9⟩ φ ≤ Phi ⟨s, hs9⟩ |θ - α| :=
      Phi_antitone ⟨s, hs9⟩ habs0 htri hφ1
    have hstep2 : ‖u c‖ * (Real.cos φ + Phi ⟨s, hs9⟩ φ) ≤
        ‖u c‖ * max 0 (Real.cos |θ - α| + Phi ⟨s, hs9⟩ |θ - α|) := by
      have hle_max : Real.cos φ + Phi ⟨s, hs9⟩ φ ≤ max 0 (Real.cos |θ - α| + Phi ⟨s, hs9⟩ |θ - α|) :=
        (add_le_add hcos_le hPhi_le).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left hle_max (norm_nonneg _)
    have hstep3 : ‖u c‖ * max 0 (Real.cos |θ - α| + Phi ⟨s, hs9⟩ |θ - α|) ≤
        (‖u k‖ * Real.cos α) * max 0 (Real.cos |θ - α| + Phi ⟨s, hs9⟩ |θ - α|) :=
      mul_le_mul_of_nonneg_right huc_le (le_max_left _ _)
    have hbell := Phi_bellman ⟨s, hs8⟩ hθ0 hθ1 hα0 hα1
    have hstep4 : (‖u k‖ * Real.cos α) * max 0 (Real.cos |θ - α| + Phi ⟨s, hs9⟩ |θ - α|) ≤
        ‖u k‖ * Phi ⟨s + 1, by omega⟩ θ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbell (norm_nonneg _)
    have hfin_eq : PhiN (desc par c).card θ = Phi ⟨s + 1, by omega⟩ θ := by
      simp only [PhiN, hlt9, ↓reduceDIte]
      congr 1; ext; exact hs1.symm
    rw [hfin_eq]
    linarith
  -- Main tree induction: for every k ≠ r and every unit vector w:
  have htree : ∀ (n : ℕ) (k : Fin 10), (desc par k).card = n → k ≠ r → ∀ (w : Vec9), ‖w‖ = 1 →
      ∑ v ∈ (desc par k).erase k, ⟪u v, w⟫ ≤
        ‖u k‖ * PhiN ((desc par k).card - 1) (InnerProductGeometry.angle (u k) w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hcard hkr w hw
      have hk9 : (desc par k).card ≤ 9 := desc_card_le_nine par r hpar_r hkr
      rw [desc_erase_eq_biUnion par r (fun j => ‖u j‖) hpar_r hpar_lt k,
        Finset.sum_biUnion (pairwiseDisjoint_desc_children par r (fun j => ‖u j‖) hpar_r hpar_lt k)]
      have hchild_le : ∀ c ∈ children par k,
          ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
            ‖u k‖ * PhiN (desc par c).card (InnerProductGeometry.angle (u k) w) := by
        intro c hc
        obtain ⟨hck, hpc⟩ := (mem_children_iff par k c).mp hc
        have hcr : c ≠ r := by intro h; subst h; rw [hpar_r] at hpc; exact hck hpc
        have hsub : desc par c ⊆ (desc par k).erase k := by
          rw [desc_erase_eq_biUnion par r (fun j => ‖u j‖) hpar_r hpar_lt k]
          exact Finset.subset_biUnion_of_mem (desc par) hc
        have hc_lt_k : (desc par c).card < (desc par k).card := by
          have hle := Finset.card_le_card hsub
          have hk_mem : k ∈ desc par k := (mem_desc_iff par k k).mpr ⟨0, rfl⟩
          have := Finset.card_erase_add_one hk_mem
          omega
        have hc_lt9 : (desc par c).card < 9 := by omega
        have hih_c := ih (desc par c).card (by omega) c rfl hcr w hw
        exact hbellman_step k c w hw hc hc_lt9 hih_c
      have hsum_le : ∑ c ∈ children par k, ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
          ‖u k‖ * ∑ c ∈ children par k, PhiN (desc par c).card (InnerProductGeometry.angle (u k) w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hchild_le
      have hcard_sum : ∑ c ∈ children par k, (desc par c).card = (desc par k).card - 1 := by
        have := card_desc_eq par r (fun j => ‖u j‖) hpar_r hpar_lt k
        omega
      have hsum_lt9 : ∑ c ∈ children par k, (desc par c).card < 9 := by omega
      have hsup := hPhiN_sum (children par k) (fun c => (desc par c).card) hsum_lt9
        (InnerProductGeometry.angle_nonneg (u k) w) (InnerProductGeometry.angle_le_pi (u k) w)
      rw [hcard_sum] at hsup
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hsup (norm_nonneg _))
  -- Apply at the root r: sum of ⟪u v, w⟫ over v ≠ r equals -⟪u r, w⟫!
  have hroot_sum : ∀ w : Vec9, -⟪u r, w⟫ = ∑ c ∈ children par r, ∑ v ∈ desc par c, ⟪u v, w⟫ := by
    intro w
    have h_univ : desc par r = Finset.univ := by
      ext v; simp [mem_desc_r par r (fun j => ‖u j‖) hpar_lt v]
    have h_erase : Finset.univ.erase r = (children par r).biUnion (desc par) := by
      rw [← h_univ]
      exact desc_erase_eq_biUnion par r (fun j => ‖u j‖) hpar_r hpar_lt r
    have hsum_erase : ∑ v ∈ Finset.univ.erase r, u v = -u r := by
      have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)
      rw [h_sum_u] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [← inner_neg_left, ← hsum_erase, sum_inner, h_erase,
      Finset.sum_biUnion (pairwiseDisjoint_desc_children par r (fun j => ‖u j‖) hpar_r hpar_lt r)]
  have hroot_card_sum : ∑ c ∈ children par r, (desc par c).card = 9 := by
    have h1 := card_desc_eq par r (fun j => ‖u j‖) hpar_r hpar_lt r
    have h2 : (desc par r).card = 10 := by
      have : desc par r = Finset.univ := by
        ext v; simp [mem_desc_r par r (fun j => ‖u j‖) hpar_lt v]
      rw [this]; simp
    omega
  have hch_nonempty : (children par r).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hroot_card_sum
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := Finset.exists_max_image (children par r) (fun c => (desc par c).card) hch_nonempty
  set m : ℕ := (desc par c₀).card
  have hm_ge1 : 1 ≤ m := card_desc_pos par c₀
  have hm_le9 : m ≤ 9 := by
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (desc par c).card) hc₀_mem
    omega
  have hur_pos : 0 < ‖u r‖ := norm_pos_iff.mpr (h_ne0 r)
  have hc₀_ne_r : c₀ ≠ r := (mem_children_iff par r c₀).mp hc₀_mem |>.1
  have huc₀_pos : 0 < ‖u c₀‖ := norm_pos_iff.mpr (h_ne0 c₀)
  -- Child Bellman bound at the root for any child c with (desc par c).card < 9:
  have hroot_child_bellman : ∀ c ∈ children par r, (desc par c).card < 9 → ∀ w : Vec9, ‖w‖ = 1 →
      ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
        ‖u r‖ * PhiN (desc par c).card (InnerProductGeometry.angle (u r) w) := by
    intro c hc hlt9 w hw
    have hcr : c ≠ r := (mem_children_iff par r c).mp hc |>.1
    exact hbellman_step r c w hw hc hlt9 (htree (desc par c).card c rfl hcr w hw)
  -- Split on m ∈ {1..9}:
  by_cases hm9 : m = 9
  · -- Case 1: m = 9 (single child c₀)
    have hch_eq : children par r = {c₀} := by
      have hrest_zero : ∑ c ∈ (children par r).erase c₀, (desc par c).card = 0 := by
        have := Finset.add_sum_erase (children par r) (fun c => (desc par c).card) hc₀_mem
        omega
      ext c
      simp only [Finset.mem_singleton]
      constructor
      · intro hc
        by_contra hne
        have hmem_e : c ∈ (children par r).erase c₀ := Finset.mem_erase.mpr ⟨hne, hc⟩
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (desc par x).card) hmem_e
        have hpos := card_desc_pos par c
        omega
      · rintro rfl; exact hc₀_mem
    let w : Vec9 := -(‖u c₀‖⁻¹ • u c₀)
    have hw : ‖w‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr huc₀_pos),
        inv_mul_cancel₀ huc₀_pos.ne']
    have hangle_pi : InnerProductGeometry.angle (u c₀) w = π := by
      simp only [w]
      rw [InnerProductGeometry.angle_neg_right,
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr huc₀_pos),
        InnerProductGeometry.angle_self (h_ne0 c₀), sub_zero]
    have htree_c₀ := htree m c₀ rfl hc₀_ne_r w hw
    rw [hangle_pi] at htree_c₀
    have hPhi8 : PhiN (m - 1) π = Phi ⟨8, by omega⟩ π := by
      simp only [PhiN, show m - 1 < 9 by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; change m - 1 = 8; omega
    rw [hPhi8] at htree_c₀
    have hsum_c₀ : ∑ v ∈ desc par c₀, ⟪u v, w⟫ ≤ ‖u c₀‖ * (Phi ⟨8, by omega⟩ π - 1) := by
      have hc₀_in : c₀ ∈ desc par c₀ := (mem_desc_iff par c₀ c₀).mpr ⟨0, rfl⟩
      rw [← Finset.add_sum_erase (desc par c₀) (fun v => ⟪u v, w⟫) hc₀_in]
      have hself : ⟪u c₀, w⟫ = -‖u c₀‖ := by
        simp only [w, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hne := huc₀_pos.ne'
        field_simp [hne]
      linarith
    have hlhs : ‖u c₀‖ ≤ -⟪u r, w⟫ := by
      have hin := hpar_inner c₀ hc₀_ne_r
      have hpc₀ : par c₀ = r := (mem_children_iff par r c₀).mp hc₀_mem |>.2
      rw [hpc₀] at hin
      have heq : -⟪u r, w⟫ = ‖u c₀‖⁻¹ * ⟪u r, u c₀⟫ := by
        simp only [w, inner_neg_right, neg_neg, inner_smul_right]
      rw [heq]
      exact (le_inv_mul_iff₀ huc₀_pos).mpr (by nlinarith)
    have htot := hroot_sum w
    rw [hch_eq, Finset.sum_singleton] at htot
    nlinarith [case1_bound]
  · by_cases hm5 : m ≤ 5
    · -- Case 2: m ≤ 5
      let w : Vec9 := -(‖u r‖⁻¹ • u r)
      have hw : ‖w‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hur_pos),
          inv_mul_cancel₀ hur_pos.ne']
      have hangle_pi : InnerProductGeometry.angle (u r) w = π := by
        simp only [w]
        rw [InnerProductGeometry.angle_neg_right,
          InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hur_pos),
          InnerProductGeometry.angle_self (h_ne0 r), sub_zero]
      have hlhs : -⟪u r, w⟫ = ‖u r‖ := by
        simp only [w, inner_neg_right, neg_neg, inner_smul_right, real_inner_self_eq_norm_sq]
        have hne := hur_pos.ne'
        field_simp [hne]
      have hsum_all : ‖u r‖ ≤ ‖u r‖ * ∑ c ∈ children par r, PhiN (desc par c).card π := by
        calc ‖u r‖ = -⟪u r, w⟫ := hlhs.symm
          _ = ∑ c ∈ children par r, ∑ v ∈ desc par c, ⟪u v, w⟫ := hroot_sum w
          _ ≤ ∑ c ∈ children par r, ‖u r‖ * PhiN (desc par c).card π := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcle : (desc par c).card ≤ m := hc₀_max c hc
            have := hroot_child_bellman c hc (by omega) w hw
            rwa [hangle_pi] at this
          _ = ‖u r‖ * ∑ c ∈ children par r, PhiN (desc par c).card π := (Finset.mul_sum _ _ _).symm
      have hone_le : 1 ≤ ∑ c ∈ children par r, PhiN (desc par c).card π := by nlinarith
      by_cases hm3 : m ≤ 3
      · have hle_lin : ∑ c ∈ children par r, PhiN (desc par c).card π ≤
            ∑ c ∈ children par r, ((desc par c).card : ℝ) * (16592 / 300000 : ℝ) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcle : (desc par c).card ≤ 3 := (hc₀_max c hc).trans hm3
          simp only [PhiN, show (desc par c).card < 9 by omega, ↓reduceDIte]
          exact case2_small_bound ⟨(desc par c).card, by omega⟩
        rw [← Finset.sum_mul] at hle_lin
        have hcast : (∑ c ∈ children par r, ((desc par c).card : ℝ)) = 9 := by
          exact_mod_cast hroot_card_sum
        rw [hcast] at hle_lin
        linarith
      · -- m = 4 or m = 5: split into c₀ and remaining children summing to 9 - m
        rw [← Finset.add_sum_erase (children par r) (fun c => PhiN (desc par c).card π) hc₀_mem] at hone_le
        have hrest_sum : ∑ c ∈ (children par r).erase c₀, (desc par c).card = 9 - m := by
          have := Finset.add_sum_erase (children par r) (fun c => (desc par c).card) hc₀_mem
          omega
        have hrest_lt9 : ∑ c ∈ (children par r).erase c₀, (desc par c).card < 9 := by omega
        have hsup := hPhiN_sum ((children par r).erase c₀) (fun c => (desc par c).card) hrest_lt9
          Real.pi_pos.le (le_refl π)
        rw [hrest_sum] at hsup
        have hsum_lt : PhiN m π + PhiN (9 - m) π < 1 := by
          have hm45 : m = 4 ∨ m = 5 := by omega
          rcases hm45 with h4 | h5
          · simp only [PhiN, h4, show (4 : ℕ) < 9 by omega, show (9 - 4 : ℕ) < 9 by omega, ↓reduceDIte]
            linarith [case2_bound]
          · simp only [PhiN, h5, show (5 : ℕ) < 9 by omega, show (9 - 5 : ℕ) < 9 by omega, ↓reduceDIte]
            linarith [case2_bound]
        linarith
    · -- Cases 3, 4, 5: m ∈ {6, 7, 8}
      let mIdx : Fin 3 := ⟨m - 6, by omega⟩
      let e₀ : Vec9 := ‖u r‖⁻¹ • u r
      have he₀ : ‖e₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hur_pos),
          inv_mul_cancel₀ hur_pos.ne']
      obtain ⟨e₁, he₁, he₀₁, huc₀_e₁⟩ := exists_ortho_unit_decomposition e₀ (u c₀) he₀
      set α₁ := InnerProductGeometry.angle (u c₀) (u r)
      have hα₁_eq : InnerProductGeometry.angle (u c₀) e₀ = α₁ :=
        InnerProductGeometry.angle_smul_right_of_pos (u c₀) (u r) (inv_pos.mpr hur_pos)
      rw [hα₁_eq] at huc₀_e₁
      obtain ⟨huc₀_le, hα₁_le⟩ := hedge r c₀ hc₀_mem
      have hα₁_nn : 0 ≤ α₁ := InnerProductGeometry.angle_nonneg _ _
      obtain ⟨β, hβ0, hβ1, hstrict⟩ := cases345_bound mIdx hα₁_nn hα₁_le
      let w : Vec9 := -(Real.cos β • e₀) - Real.sin β • e₁
      have hw : ‖w‖ = 1 := by
        have he0_n : ‖-(Real.cos β • e₀)‖ = |Real.cos β| := by
          rw [norm_neg, norm_smul, he₀, mul_one, Real.norm_eq_abs]
        have he1_n : ‖Real.sin β • e₁‖ = |Real.sin β| := by
          rw [norm_smul, he₁, mul_one, Real.norm_eq_abs]
        have hsq : ‖w‖ ^ 2 = 1 := by
          have h1 : ‖w‖ ^ 2 = ‖-(Real.cos β • e₀)‖ ^ 2 - 2 * ⟪-(Real.cos β • e₀), Real.sin β • e₁⟫ +
              ‖Real.sin β • e₁‖ ^ 2 := norm_sub_sq_real _ _
          rw [he0_n, he1_n, inner_neg_left, real_inner_smul_left, real_inner_smul_right, he₀₁] at h1
          simp only [sq_abs, mul_zero, neg_zero, sub_zero] at h1
          linarith [Real.sin_sq_add_cos_sq β]
        nlinarith [norm_nonneg w]
      have hur_w : ⟪u r, w⟫ = -(‖u r‖ * Real.cos β) := by
        have hur_eq_e₀ : u r = ‖u r‖ • e₀ := by
          simp only [e₀, smul_smul, mul_inv_cancel₀ hur_pos.ne', one_smul]
        conv_lhs => rw [hur_eq_e₀]
        simp only [w, inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he₀, he₀₁]
        ring
      have hangle_r_w : InnerProductGeometry.angle (u r) w = π - β := by
        unfold InnerProductGeometry.angle
        rw [hur_w, hw, mul_one]
        have hdiv : -(‖u r‖ * Real.cos β) / ‖u r‖ = Real.cos (π - β) := by
          rw [Real.cos_pi_sub]
          have hne := hur_pos.ne'
          field_simp [hne]
        rw [hdiv, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith)]
      have huc₀_e₀ : ⟪u c₀, e₀⟫ = ‖u c₀‖ * Real.cos α₁ := by
        have := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u c₀) e₀
        rw [he₀, mul_one, hα₁_eq] at this; linarith
      have huc₀_w : ⟪u c₀, w⟫ = ‖u c₀‖ * Real.cos (π - |α₁ - β|) := by
        simp only [w, inner_sub_right, inner_neg_right, inner_smul_right, huc₀_e₀, huc₀_e₁]
        rw [Real.cos_pi_sub, Real.cos_abs, Real.cos_sub]
        ring
      have hangle_c₀_w : InnerProductGeometry.angle (u c₀) w = π - |α₁ - β| := by
        unfold InnerProductGeometry.angle
        rw [huc₀_w, hw, mul_one]
        have hdiv : ‖u c₀‖ * Real.cos (π - |α₁ - β|) / ‖u c₀‖ = Real.cos (π - |α₁ - β|) := by
          have hne := huc₀_pos.ne'
          field_simp [hne]
        have habs_le : |α₁ - β| ≤ π / 2 := by
          rw [abs_le]; constructor <;> linarith
        rw [hdiv, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [abs_nonneg (α₁ - β)])]
      -- Bound c₀ subtree:
      have hc₀_bound : ∑ v ∈ desc par c₀, ⟪u v, w⟫ ≤
          ‖u r‖ * (Real.cos α₁ * max 0 (Real.cos (π - |α₁ - β|) +
            Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|))) := by
        have hc₀_in : c₀ ∈ desc par c₀ := (mem_desc_iff par c₀ c₀).mpr ⟨0, rfl⟩
        rw [← Finset.add_sum_erase (desc par c₀) (fun v => ⟪u v, w⟫) hc₀_in]
        have htree_c₀ := htree m c₀ rfl hc₀_ne_r w hw
        rw [hangle_c₀_w] at htree_c₀
        have hPhi_eq : PhiN (m - 1) (π - |α₁ - β|) = Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|) := by
          simp only [PhiN, show m - 1 < 9 by omega, ↓reduceDIte]
          congr 1; ext; dsimp [mIdx]; omega
        rw [hPhi_eq] at htree_c₀
        have h1 : ⟪u c₀, w⟫ + ∑ v ∈ (desc par c₀).erase c₀, ⟪u v, w⟫ ≤
            ‖u c₀‖ * max 0 (Real.cos (π - |α₁ - β|) +
              Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|)) := by
          have hle1 : ⟪u c₀, w⟫ + ∑ v ∈ (desc par c₀).erase c₀, ⟪u v, w⟫ ≤
              ‖u c₀‖ * (Real.cos (π - |α₁ - β|) +
                Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|)) := by linarith
          exact hle1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
        have h2 : ‖u c₀‖ * max 0 (Real.cos (π - |α₁ - β|) +
              Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|)) ≤
            (‖u r‖ * Real.cos α₁) * max 0 (Real.cos (π - |α₁ - β|) +
              Phi ⟨mIdx.val + 5, by omega⟩ (π - |α₁ - β|)) :=
          mul_le_mul_of_nonneg_right huc₀_le (le_max_left _ _)
        rw [← mul_assoc]
        exact h1.trans h2
      -- Bound remaining children (total size 9 - m = 3 - mIdx.val):
      have hrest_sum : ∑ c ∈ (children par r).erase c₀, (desc par c).card = 9 - m := by
        have := Finset.add_sum_erase (children par r) (fun c => (desc par c).card) hc₀_mem
        omega
      have hrest_bound : ∑ c ∈ (children par r).erase c₀, ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
          ‖u r‖ * Phi ⟨3 - mIdx.val, by omega⟩ (π - β) := by
        have h1 : ∑ c ∈ (children par r).erase c₀, ∑ v ∈ desc par c, ⟪u v, w⟫ ≤
            ‖u r‖ * ∑ c ∈ (children par r).erase c₀, PhiN (desc par c).card (π - β) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun c hc => ?_
          have hcmem := Finset.mem_of_mem_erase hc
          have hcle : (desc par c).card ≤ 9 - m := by
            have := Finset.single_le_sum (fun x _ => Nat.zero_le (desc par x).card) hc
            omega
          have := hroot_child_bellman c hcmem (by omega) w hw
          rwa [hangle_r_w] at this
        have hsup := hPhiN_sum ((children par r).erase c₀) (fun c => (desc par c).card)
          (by omega) (θ := π - β) (by linarith [Real.pi_pos]) (by linarith)
        rw [hrest_sum] at hsup
        have hPhi_rest : PhiN (9 - m) (π - β) = Phi ⟨3 - mIdx.val, by omega⟩ (π - β) := by
          simp only [PhiN, show 9 - m < 9 by omega, ↓reduceDIte]
          congr 1; ext; dsimp [mIdx]; omega
        rw [hPhi_rest] at hsup
        exact h1.trans (mul_le_mul_of_nonneg_left hsup (norm_nonneg _))
      have htot := hroot_sum w
      rw [hur_w, neg_neg, ← Finset.add_sum_erase (children par r) _ hc₀_mem] at htot
      nlinarith

end Geometry

/-- **Main Theorem.** There is no monostable homogeneous 9-simplex in ℝ⁹. -/
theorem main :
    ¬ ∃ v : Fin 10 → Vec9, IsMonostable v :=
  no_monostable_of_bellman
    Phi Phi_zero Phi_antitone Phi_superadd Phi_bellman
    case1_bound case2_bound case2_small_bound cases345_bound

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
