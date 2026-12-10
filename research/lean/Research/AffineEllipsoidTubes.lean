import Mathlib

/-! When the semiaxes of aligned open ellipsoids vary affinely with height,
their union is convex precisely when the two endpoint axis vectors are proportional. -/

namespace AffineEllipses

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def diag {n : ℕ} (r u : Space n) : Space n :=
  WithLp.toLp 2 fun i => r i * u i

private def axes {n : ℕ} (r s : Space n) (t : ℝ) := (1-t) • r + t • s

/-- The set swept between two aligned ellipsoids by linear interpolation of their semiaxes. -/
def tube {n : ℕ} (r s : Space n) : Set (Space n × ℝ) :=
  {z | z.2 ∈ Set.Icc 0 1 ∧ ∃ u : Space n, ‖u‖ < 1 ∧ diag (axes r s z.2) u = z.1}

private def score {n : ℕ} (x : Space n) : ℝ := ∑ i, x i

private theorem score_diag {n : ℕ} (r u : Space n) : score (diag r u) = inner ℝ r u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [score, diag, dotProduct, mul_comm]

private theorem score_combo {n : ℕ} (a b : ℝ) (x y : Space n) :
    score (a • x + b • y) = a * score x + b * score y := by
  simp [score, Finset.sum_add_distrib, Finset.mul_sum]

private theorem probe {n : ℕ} {r : Space n} (hr : r ≠ 0) {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    ∃ u : Space n, ‖u‖ < 1 ∧ score (diag r u) = k * ‖r‖ := by
  have hp := norm_pos_iff.mpr hr
  refine ⟨(k / ‖r‖) • r, ?_, ?_⟩
  · rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hk hp), div_mul_cancel₀ _ hp.ne']
  · rw [score_diag, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- Convexity forces equality in the triangle inequality for the axis vectors.
The linear functional adding all coordinates has supremum ‖r‖ on the first ellipsoid. -/
private theorem necessary {n : ℕ} {r s : Space n} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : Convex ℝ (tube r s)) : ‖r + s‖ = ‖r‖ + ‖s‖ := by
  apply le_antisymm (norm_add_le _ _)
  by_contra! hgap
  let k := (1 + ‖r + s‖ / (‖r‖ + ‖s‖)) / 2
  have hpos : 0 < ‖r‖ + ‖s‖ := add_pos (norm_pos_iff.mpr hr) (norm_pos_iff.mpr hs)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k < 1 := by dsimp [k]; linarith [(div_lt_one hpos).2 hgap]
  have hlarge : ‖r + s‖ < k * (‖r‖ + ‖s‖) := by
    dsimp [k]
    have he := div_mul_cancel₀ ‖r+s‖ hpos.ne'
    linarith
  obtain ⟨u,hu,huv⟩ := probe hr hk hk'
  obtain ⟨v,hv,hvv⟩ := probe hs hk hk'
  have hl : (diag r u, (0 : ℝ)) ∈ tube r s :=
    ⟨by norm_num, u, hu, by simp [axes]⟩
  have ht : (diag s v, (1 : ℝ)) ∈ tube r s :=
    ⟨by norm_num, v, hv, by simp [axes]⟩
  obtain ⟨_,w,hw,he⟩ :=
    h hl ht (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  have hm : axes r s ((1/2:ℝ) • (0:ℝ) + (1/2:ℝ) • 1) = (1/2:ℝ) • (r+s) := by
    norm_num [axes, smul_add]
  change diag (axes r s ((1/2:ℝ) • (0:ℝ) + (1/2:ℝ) • 1)) w =
    (1/2:ℝ) • diag r u + (1/2:ℝ) • diag s v at he
  have hh := congrArg score he
  rw [hm, score_diag, real_inner_smul_left, score_combo, huv, hvv] at hh
  have hh' := (real_inner_le_norm (r+s) w).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  linarith

private theorem sufficient {n : ℕ} (r : Space n) {k : ℝ} (hk : 0 < k) :
    Convex ℝ (tube r (k • r)) := by
  let g (t : ℝ) := 1-t+t*k
  have ga (t : ℝ) : axes r (k • r) t = g t • r := by
    simp [axes, g, add_smul, mul_smul]
  have gp {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < g t := by
    by_cases ht0 : t = 0
    · simp [g, ht0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hk)
  rintro ⟨x,t⟩ ⟨ht,u,hu,hx⟩ ⟨y,m⟩ ⟨hm,v,hv,hy⟩ a b ha hb hab
  change diag (axes r (k • r) t) u = x at hx
  change diag (axes r (k • r) m) v = y at hy
  subst x
  subst y
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) ht hm ha hb hab
  change a*t+b*m ∈ Set.Icc (0:ℝ) 1 at hz
  have gh : g (a*t+b*m) = a*g t + b*g m := by dsimp [g]; linarith only [hab]
  let A := a * g t / g (a*t+b*m)
  let B := b * g m / g (a*t+b*m)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg ha (gp ht).le) (gp hz).le
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hb (gp hm).le) (gp hz).le
  have hAB : A + B = 1 := by
    change _ / _ + _ / _ = 1
    rw [← add_div, ← gh, div_self (gp hz).ne']
  refine ⟨hz, A • u + B • v, ?_, ?_⟩
  · have hu' : u ∈ Metric.ball (0:Space n) 1 := by simpa using hu
    have hv' : v ∈ Metric.ball (0:Space n) 1 := by simpa using hv
    simpa using (convex_ball (0:Space n) 1) hu' hv' hA hB hAB
  · change diag (axes r (k • r) (a*t+b*m)) (A • u + B • v) =
      a • diag (axes r (k • r) t) u + b • diag (axes r (k • r) m) v
    rw [ga, ga, ga]
    ext i
    change (g (a*t+b*m) * r i) * (A*u i+B*v i) =
      a*(g t * r i * u i) + b*(g m * r i * v i)
    dsimp [A,B]
    field_simp [(gp hz).ne']

theorem convex_tube_iff {n : ℕ} {r s : Space n} (hr : r ≠ 0) (hs : s ≠ 0) :
    Convex ℝ (tube r s) ↔ ∃ k : ℝ, 0 < k ∧ s = k • r := by
  constructor
  · intro h
    have he := norm_add_eq_iff_real.mp (necessary hr hs h)
    have hp := norm_pos_iff.mpr hr
    refine ⟨‖s‖ / ‖r‖, div_pos (norm_pos_iff.mpr hs) hp, ?_⟩
    calc
      s = ‖r‖⁻¹ • (‖r‖ • s) := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
      _ = (‖s‖ / ‖r‖) • r := by rw [← he, smul_smul, div_eq_inv_mul]
  · rintro ⟨k,hk,rfl⟩
    exact sufficient r hk

#print axioms convex_tube_iff

end AffineEllipses
