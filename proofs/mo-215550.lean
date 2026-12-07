import OMAStatements.S_mo_215550
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Order

-- Credit: @zggf-zggf

namespace HyperbolicGraph

/-- A real matrix is the Gram matrix of vectors in dimension `m` exactly when it is
positive semidefinite and has rank at most `m`. -/
theorem posSemidef_rank_iff_exists_gram {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    K.PosSemidef ∧ K.rank ≤ m ↔
      ∃ x : Fin n → Fin m → ℝ, ∀ i j, K i j = ∑ r, x i r * x j r := by
  classical
  constructor
  · rintro ⟨hK, hr⟩
    let d := hK.1.eigenvalues
    let U : Matrix (Fin n) (Fin n) ℝ := hK.1.eigenvectorUnitary
    let E := {k : Fin n // d k ≠ 0}
    have hcard : Fintype.card E ≤ Fintype.card (Fin m) := by
      simpa only [E, d, ← hK.1.rank_eq_card_non_zero_eigs, Fintype.card_fin] using hr
    obtain ⟨e⟩ : Nonempty (E ↪ Fin m) := Function.Embedding.nonempty_of_card_le hcard
    let a (i : Fin n) (k : E) : ℝ := U i k.val * Real.sqrt (d k.val)
    let x (i : Fin n) : Fin m → ℝ := Function.extend e (a i) (fun _ => 0)
    refine ⟨x, fun i j => ?_⟩
    have hspec := hK.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change K = U * Matrix.diagonal d * U.conjTranspose at hspec
    calc
      K i j = ∑ k, U i k * d k * U j k := by
        calc
          K i j = (U * Matrix.diagonal d * U.conjTranspose) i j :=
            congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hspec
          _ = _ := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      _ = ∑ k : E, U i k.val * d k.val * U j k.val := by
        symm
        apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
        · intro k hk
          have hz : d k = 0 := by
            by_contra hn
            exact hk ⟨⟨k, hn⟩, rfl⟩
          simp [hz]
        · intro k
          rfl
      _ = ∑ k : E, a i k * a j k := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [a]
        calc
          _ = U i k.val * (Real.sqrt (d k.val) * Real.sqrt (d k.val)) * U j k.val := by
            rw [Real.mul_self_sqrt (hK.eigenvalues_nonneg k.val)]
          _ = _ := by ac_rfl
      _ = ∑ r, x i r * x j r := by
        apply Fintype.sum_of_injective e e.injective
        · intro r hr
          simp only [x, Function.extend_apply' _ _ _ hr, zero_mul]
        · intro k
          simp only [x, e.injective.extend_apply]
  · rintro ⟨x, hx⟩
    let X : Matrix (Fin n) (Fin m) ℝ := Matrix.of x
    have hK : K = X * X.conjTranspose := by
      ext i j
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, X, Matrix.of_apply]
        using hx i j
    rw [hK]
    exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
      (Matrix.rank_mul_le_left X X.conjTranspose).trans X.rank_le_width⟩

end HyperbolicGraph

/-! Analytic bounds for distance coordinates in the hyperboloid model. -/

namespace HyperbolicGraph

open scoped BigOperators

/-- Euclidean Cauchy–Schwarz on the augmented vectors `(1,x)` and `(1,y)`
places their hyperboloid inner product in the domain of inverse hyperbolic cosine. -/
theorem one_le_hyperboloid_inner {m : ℕ} (x y : Fin m → ℝ) :
    1 ≤ Real.sqrt (1 + ∑ i, x i ^ 2) * Real.sqrt (1 + ∑ i, y i ^ 2) -
      ∑ i, x i * y i := by
  have hsq :
      (1 + ∑ i, x i * y i) ^ 2 ≤ (1 + ∑ i, x i ^ 2) * (1 + ∑ i, y i ^ 2) := by
    simpa [Fin.sum_univ_succ] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Fin.cons (1 : ℝ) x) (Fin.cons (1 : ℝ) y))
  have hx : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have h := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hx] at h
  exact le_sub_iff_add_le.mpr h

/-- On the nonnegative axis, distance bounds are equivalent to bounds on cosh. -/
theorem arcosh_bounds_iff {h l u : ℝ} (hh : 1 ≤ h) (hl : 0 ≤ l) (hlu : l ≤ u) :
    (l ≤ Real.arcosh h ∧ Real.arcosh h ≤ u) ↔ (Real.cosh l ≤ h ∧ h ≤ Real.cosh u) := by
  calc
    _ ↔ (Real.cosh l ≤ Real.cosh (Real.arcosh h) ∧
        Real.cosh (Real.arcosh h) ≤ Real.cosh u) := by
      simp only [Real.cosh_le_cosh, abs_of_nonneg hl, abs_of_nonneg (hl.trans hlu),
        abs_of_nonneg (Real.arcosh_nonneg hh)]
    _ ↔ _ := by rw [Real.cosh_arcosh hh]

/-- A distance scale times a natural graph distance gives a Laurent monomial pair. -/
theorem cosh_mul_nat (z : ℝ) (k : ℕ) :
    Real.cosh (z * k) = (Real.exp z ^ k + (Real.exp z ^ k)⁻¹) / 2 := by
  rw [mul_comm z (k : ℝ), Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550
open scoped BigOperators

private theorem cosh_scaled (s : ℝ) (k d : ℕ) :
    Real.cosh (s * (k : ℝ) * (d : ℝ)) = powerMean (Real.exp s) (k*d) := by
  simpa only [powerMean, Nat.cast_mul, ← mul_assoc] using cosh_mul_nat s (k*d)

private theorem compare {s : ℝ} (hs : 0 < s) {p q : ℕ} (hqp : q ≤ p)
    (d : ℕ) {m : ℕ} (x y : Fin m → ℝ) :
    (s * (q : ℝ) * (d : ℝ) ≤ hypDist x y ∧
        hypDist x y ≤ s * (p : ℝ) * (d : ℝ)) ↔
    (powerMean (Real.exp s) (q*d) ≤ height x * height y - ∑ i, x i * y i ∧
        height x * height y - ∑ i, x i * y i ≤ powerMean (Real.exp s) (p*d)) := by
  have lu : s * (q : ℝ) * (d : ℝ) ≤ s * (p : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hqp) hs.le)
      (Nat.cast_nonneg d)
  simpa only [hypDist, cosh_scaled, height] using
    (arcosh_bounds_iff (one_le_hyperboloid_inner x y)
      (show 0 ≤ s * (q : ℝ) * (d : ℝ) by positivity) lu)

theorem graph_criterion {n m p q : ℕ} (G : SimpleGraph (Fin n)) (hqp : q ≤ p) :
    EmbedAt G m p q ↔ Certificate G m p q := by
  classical
  constructor
  · rintro ⟨s,hs,f,hf⟩
    let K : Matrix (Fin n) (Fin n) ℝ := fun u v => ∑ i, f u i * f v i
    have gram := (posSemidef_rank_iff_exists_gram (m := m) K).2 ⟨f, fun _ _ => rfl⟩
    refine ⟨Real.exp s, (Real.one_lt_exp_iff).2 hs, fun u => height (f u), K,
      gram.1, gram.2, ?_, ?_⟩
    · intro u
      have pos : 0 < 1 + ∑ i, (f u i)^2 :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine ⟨Real.sqrt_pos.2 pos, ?_⟩
      simpa only [height, K, ← sq] using Real.sq_sqrt pos.le
    · exact fun u v => (compare hs hqp (G.dist u v) (f u) (f v)).1 (hf u v)
  · rintro ⟨t,ht,h,K,hK,hr,hheight,hinterval⟩
    obtain ⟨f,hf⟩ := (posSemidef_rank_iff_exists_gram (m := m) K).1 ⟨hK,hr⟩
    have hpos := Real.log_pos ht
    have exp_log := Real.exp_log (lt_trans zero_lt_one ht)
    have hH (u) : h u = height (f u) := by
      have hh := (hheight u).2
      rw [hf u u] at hh
      simp only [← sq] at hh
      unfold height
      rw [← hh, Real.sqrt_sq (hheight u).1.le]
    refine ⟨Real.log t, hpos, f, fun u v => ?_⟩
    apply (compare hpos hqp (G.dist u v) (f u) (f v)).2
    simpa only [exp_log, ← hH, ← hf] using hinterval u v
end HyperbolicGraph

namespace HyperbolicGraph

open OMA.S_mo_215550
open scoped BigOperators

private theorem cosh_dist_inner {m : ℕ} (u v : Fin m → ℝ) :
    Real.cosh (hypDist u v) = height u * height v - ∑ i, u i * v i :=
  Real.cosh_arcosh (one_le_hyperboloid_inner u v)

private theorem height_square {m : ℕ} (u : Fin m → ℝ) :
    height u ^ 2 = 1 + ∑ i, u i ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (u i)))

/-- The sum of two lifted points has Lorentz norm twice the cosh of half their distance. -/
private theorem pair_height_square {m : ℕ} (u v : Fin m → ℝ) :
    (2 * Real.cosh (hypDist u v / 2)) ^ 2 + ∑ i, (u i + v i) ^ 2 =
      (height u + height v) ^ 2 := by
  have hdouble : height u * height v - ∑ i, u i * v i =
      2 * Real.cosh (hypDist u v / 2) ^ 2 - 1 := by
    calc
      _ = Real.cosh (hypDist u v) := (cosh_dist_inner u v).symm
      _ = Real.cosh (2 * (hypDist u v / 2)) := by
        congr 1
        ring
      _ = _ := by rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith only [height_square u, height_square v, hdouble]

/-- The four cross distances control the product of the hyperbolic half-diagonals. -/
theorem fourPointCosh {m : ℕ} (a b c d : Fin m → ℝ) :
    4 * (Real.cosh (hypDist a b / 2) * Real.cosh (hypDist c d / 2)) ≤
      Real.cosh (hypDist a c) + Real.cosh (hypDist a d) +
      Real.cosh (hypDist b c) + Real.cosh (hypDist b d) := by
  let A := 2 * Real.cosh (hypDist a b / 2)
  let B := 2 * Real.cosh (hypDist c d / 2)
  let S (i : Fin m) := a i + b i
  let T (i : Fin m) := c i + d i
  have hcs : (A * B + ∑ i, S i * T i) ^ 2 ≤
      (height a + height b) ^ 2 * (height c + height d) ^ 2 := by
    rw [← pair_height_square a b, ← pair_height_square c d]
    simpa [Fin.sum_univ_succ, A, B, S, T] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Fin.cons A S) (Fin.cons B T))
  have hpos (u v : Fin m → ℝ) : 0 ≤ height u + height v :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc := Real.le_sqrt_of_sq_le hcs
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (hpos a b) (hpos c d))] at hc
  simp only [A, B, S, T, mul_add, add_mul, Finset.sum_add_distrib] at hc
  simp only [cosh_dist_inner]
  linarith only [hc]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

/-- The diamond graph, with precisely the edge between 0 and 1 missing. -/
def diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun i _ => 2 ≤ i.val)

theorem diamond_dist (u v : Fin 4) :
    diamond.dist u v = if u = v then 0 else if u.val < 2 ∧ v.val < 2 then 2 else 1 := by
  split_ifs with he hlow
  · subst v
    exact SimpleGraph.dist_self
  · have hu : u ≠ (2 : Fin 4) := by
      intro h
      simpa [h] using hlow.1
    have hv : v ≠ (2 : Fin 4) := by
      intro h
      simpa [h] using hlow.2
    have h : diamond.edist u v = 2 := by
      apply SimpleGraph.edist_eq_two_iff.mpr
      refine ⟨he, ?_, 2, (diamond.mem_commonNeighbors).mpr ⟨?_, ?_⟩⟩
      · simp [diamond, SimpleGraph.fromRel_adj, not_le.mpr hlow.1, not_le.mpr hlow.2]
      · simp [diamond, SimpleGraph.fromRel_adj, hu]
      · simp [diamond, SimpleGraph.fromRel_adj, hv]
    simp [SimpleGraph.dist, h]
  · apply SimpleGraph.dist_eq_one_iff_adj.mpr
    rw [diamond, SimpleGraph.fromRel_adj]
    exact ⟨he, by omega⟩

private theorem hyp_self {m : ℕ} (x : Fin m → ℝ) : hypDist x x = 0 := by
  have pos : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [hypDist, height, Real.mul_self_sqrt pos, ← sq, add_sub_cancel_right,
    Real.arcosh, one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one]

private theorem hyp_symm {m : ℕ} (x y : Fin m → ℝ) : hypDist x y = hypDist y x := by
  simp only [hypDist, mul_comm]

/-- At fixed lower scale s and upper scale L, every graph distance is bounded on both sides. -/
def DiamondFits (m : ℕ) (s L : ℝ) : Prop :=
  ∃ f : Fin 4 → Fin m → ℝ, ∀ u v,
    s * (diamond.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ L * (diamond.dist u v : ℝ)

theorem diamond_witness_fits {m : ℕ} {s L : ℝ} (hsL : s ≤ L)
    {a b c d : Fin m → ℝ}
    (hab : hypDist a b = 2*s) (hcd : hypDist c d = s)
    (hac : hypDist a c = L) (had : hypDist a d = L)
    (hbc : hypDist b c = L) (hbd : hypDist b d = L) : DiamondFits m s L := by
  let f : Fin 4 → Fin m → ℝ := ![a,b,c,d]
  have hba := (hyp_symm b a).trans hab
  have hdc := (hyp_symm d c).trans hcd
  have hca := (hyp_symm c a).trans hac
  have hda := (hyp_symm d a).trans had
  have hcb := (hyp_symm c b).trans hbc
  have hdb := (hyp_symm d b).trans hbd
  refine ⟨f, fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;>
    norm_num [diamond_dist, f, hyp_self, hab, hcd, hac, had, hbc, hbd,
      hba, hdc, hca, hda, hcb, hdb] <;> first | exact hsL | constructor <;> linarith

end HyperbolicGraph

/-! Four symmetric points in the hyperboloid model of the hyperbolic plane. -/

namespace HyperbolicGraph

open OMA.S_mo_215550
open scoped BigOperators

/-- The point at signed distance `t` along the coordinate axis `j`. -/
noncomputable def axisPoint (j : Fin 2) (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = j then Real.sinh t else 0

private theorem height_axisPoint (j : Fin 2) (t : ℝ) :
    height (axisPoint j t) = Real.cosh t := by
  fin_cases j <;>
    simp [height, axisPoint, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos t).le]

private theorem axis_opposite (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    hypDist (axisPoint j t) (axisPoint j (-t)) = 2 * t := by
  have hdot : (∑ i, axisPoint j t i * axisPoint j (-t) i) = -(Real.sinh t ^ 2) := by
    fin_cases j <;> simp [axisPoint, pow_two]
  have hdbl : Real.cosh t * Real.cosh t - -(Real.sinh t ^ 2) = Real.cosh (2 * t) := by
    rw [Real.cosh_two_mul]
    ring
  rw [hypDist, height_axisPoint, height_axisPoint, Real.cosh_neg, hdot, hdbl,
    Real.arcosh_cosh (by positivity)]

private theorem axis_cross (t u : ℝ) :
    hypDist (axisPoint 0 t) (axisPoint 1 u) = Real.arcosh (Real.cosh t * Real.cosh u) := by
  rw [hypDist, height_axisPoint, height_axisPoint]
  simp [axisPoint]

/-- The common length of the four edges joining different coordinate axes. -/
noncomputable def diamondCross (s : ℝ) : ℝ :=
  Real.arcosh (Real.cosh s * Real.cosh (s / 2))

theorem le_diamondCross {s : ℝ} (hs : 0 ≤ s) : s ≤ diamondCross s := by
  unfold diamondCross
  calc
    s = Real.arcosh (Real.cosh s) := (Real.arcosh_cosh hs).symm
    _ ≤ _ := (Real.arcosh_le_arcosh (Real.cosh_pos s)
      (mul_pos (Real.cosh_pos s) (Real.cosh_pos (s / 2)))).2
        (le_mul_of_one_le_right (Real.cosh_pos s).le (Real.one_le_cosh (s / 2)))

/-- The long diagonal, short diagonal, and four cross distances of the symmetric
diamond, in the coordinates and distance of the platform statement. -/
theorem symmetric_diamond_witness {s : ℝ} (hs : 0 < s) :
    ∃ a b c d : Fin 2 → ℝ,
      hypDist a b = 2 * s ∧ hypDist c d = s ∧
      hypDist a c = diamondCross s ∧ hypDist a d = diamondCross s ∧
      hypDist b c = diamondCross s ∧ hypDist b d = diamondCross s ∧
      s ≤ diamondCross s := by
  have hhalf : 0 ≤ s / 2 := by positivity
  have hdouble : 2 * (s / 2) = s := by ring
  refine ⟨axisPoint 0 s, axisPoint 0 (-s), axisPoint 1 (s / 2), axisPoint 1 (-(s / 2)),
    axis_opposite 0 hs.le, ?_, ?_, ?_, ?_, ?_, le_diamondCross hs.le⟩
  · simpa only [hdouble] using (axis_opposite 1 hhalf)
  · exact axis_cross s (s / 2)
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross s (-(s / 2)))
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross (-s) (s / 2))
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross (-s) (-(s / 2)))

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

private theorem cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]

private theorem hyp_nonneg {m : ℕ} (u v : Fin m → ℝ) : 0 ≤ hypDist u v :=
  Real.arcosh_nonneg (one_le_hyperboloid_inner u v)

/-- All embeddings of the diamond, in every dimension, obey this fixed-scale obstruction. -/
theorem diamond_cross_lower {m : ℕ} {s L : ℝ} (hs : 0 < s) (hfit : DiamondFits m s L) :
    diamondCross s ≤ L := by
  obtain ⟨f, hf⟩ := hfit
  have ab := (hf 0 1).1
  have cd := hf 2 3
  have ac := (hf 0 2).2
  have ad := (hf 0 3).2
  have bc := (hf 1 2).2
  have bd := (hf 1 3).2
  norm_num [diamond_dist, Fin.ext_iff] at ab cd ac ad bc bd
  have hL : 0 ≤ L := hs.le.trans (cd.1.trans cd.2)
  have hab := cosh_mono_nonneg hs.le (show s ≤ hypDist (f 0) (f 1) / 2 by linarith)
  have hcd := cosh_mono_nonneg (half_pos hs).le (show s/2 ≤ hypDist (f 2) (f 3)/2 by linarith [cd.1])
  have lower := mul_le_mul hab hcd (Real.cosh_pos _).le (Real.cosh_pos _).le
  have upper {i j : Fin 4} (h : hypDist (f i) (f j) ≤ L) :=
    cosh_mono_nonneg (hyp_nonneg _ _) h
  have combined : Real.cosh s * Real.cosh (s/2) ≤ Real.cosh L := by
    linarith only [fourPointCosh (f 0) (f 1) (f 2) (f 3), lower,
      upper ac, upper ad, upper bc, upper bd]
  unfold diamondCross
  rw [← Real.arcosh_cosh hL]
  exact (Real.arcosh_le_arcosh (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (Real.cosh_pos _)).2 combined

/-- At each positive lower scale, the plane attains the best possible upper
scale, even among hyperbolic spaces of arbitrary finite dimension. -/
theorem diamond_plane_optimal {s : ℝ} (hs : 0 < s) :
    DiamondFits 2 s (diamondCross s) ∧
      ∀ (m : ℕ) (L : ℝ), DiamondFits m s L → diamondCross s ≤ L := by
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd,hsL⟩ := symmetric_diamond_witness hs
  exact ⟨diamond_witness_fits hsL hab hcd hac had hbc hbd, fun _ _ h => diamond_cross_lower hs h⟩

end HyperbolicGraph

/-! The small-scale limit of the optimal hyperbolic distortion of the diamond. -/

open Filter
open scoped Topology

namespace HyperbolicGraph

private theorem right_ratio_at_zero {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt f a 0) (hz : f 0 = 0) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 a) := by
  simpa only [zero_add, hz, sub_zero, smul_eq_mul, div_eq_inv_mul]
    using h.tendsto_slope_zero_right

/-- The two components arise by expanding the square of the Lorentz product. -/
private noncomputable def diamondFactor (s : ℝ) : ℝ :=
  Real.sqrt ((Real.sinh s / s * Real.cosh (s / 2)) ^ 2 + (Real.sinh (s / 2) / s) ^ 2)

private theorem diamondFactor_pos {s : ℝ} (hs : 0 < s) : 0 < diamondFactor s := by
  apply Real.sqrt_pos.2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr (div_pos hs (by norm_num))) hs))

private theorem tendsto_diamondFactor :
    Tendsto diamondFactor (𝓝[>] 0) (𝓝 (Real.sqrt 5 / 2)) := by
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) 0 :=
    (hasDerivAt_id' (0 : ℝ)).div_const 2
  have hs : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) :=
    right_ratio_at_zero (by simpa using Real.hasDerivAt_sinh 0) Real.sinh_zero
  have hsh : HasDerivAt (fun s : ℝ => Real.sinh (s / 2)) (1 / 2) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (0 / 2)).comp 0 hhalf
  have hq : Tendsto (fun s : ℝ => Real.sinh (s / 2) / s) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    right_ratio_at_zero hsh (by simp)
  have hc : Tendsto (fun s : ℝ => Real.cosh (s / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_cosh (0 / 2)).comp 0 hhalf).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hsq : Real.sqrt (((1 : ℝ) * 1) ^ 2 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    rw [show ((1 : ℝ) * 1) ^ 2 + (1 / 2 : ℝ) ^ 2 = 5 / 4 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold diamondFactor
  rw [← hsq]
  exact (((hs.mul hc).pow 2).add (hq.pow 2)).sqrt

private theorem diamond_arcosh_eq_arsinh {s : ℝ} (hs : 0 < s) :
    Real.arcosh (Real.cosh s * Real.cosh (s / 2)) = Real.arsinh (s * diamondFactor s) := by
  have hprod := one_le_mul_of_one_le_of_one_le (Real.one_le_cosh s) (Real.one_le_cosh (s / 2))
  have hsq : (s * diamondFactor s) ^ 2 = (Real.cosh s * Real.cosh (s / 2)) ^ 2 - 1 := by
    calc
      (s * diamondFactor s) ^ 2 =
          s ^ 2 * ((Real.sinh s / s * Real.cosh (s / 2)) ^ 2 +
            (Real.sinh (s / 2) / s) ^ 2) := by
        rw [mul_pow, diamondFactor, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      _ = (Real.sinh s * Real.cosh (s / 2)) ^ 2 + Real.sinh (s / 2) ^ 2 := by
        field_simp [hs.ne']
      _ = (Real.cosh s * Real.cosh (s / 2)) ^ 2 - 1 := by
        simp only [mul_pow, Real.sinh_sq]
        ring
  calc
    _ = Real.arsinh (Real.sinh (Real.arcosh (Real.cosh s * Real.cosh (s / 2)))) :=
      (Real.arsinh_sinh _).symm
    _ = _ := by
      rw [Real.sinh_arcosh hprod, ← hsq, Real.sqrt_sq (mul_pos hs (diamondFactor_pos hs)).le]

/-- As the lower distance scale tends to zero from above, the optimum upper
distortion factor for the four-vertex diamond tends to the sharp threshold. -/
theorem tendsto_diamond_distortion :
    Tendsto (fun s : ℝ => Real.arcosh (Real.cosh s * Real.cosh (s / 2)) / s)
      (𝓝[>] 0) (𝓝 (Real.sqrt 5 / 2)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun s => s * diamondFactor s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_mul] using ht.mul tendsto_diamondFactor
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      exact mul_pos hs (diamondFactor_pos hs)
  have ha : Tendsto (fun x : ℝ => Real.arsinh x / x) (𝓝[>] 0) (𝓝 1) :=
    right_ratio_at_zero (by simpa using Real.hasDerivAt_arsinh 0) Real.arsinh_zero
  have h := (ha.comp harg).mul tendsto_diamondFactor
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  change Real.arsinh (s * diamondFactor s) / (s * diamondFactor s) * diamondFactor s =
    Real.arcosh (Real.cosh s * Real.cosh (s / 2)) / s
  rw [diamond_arcosh_eq_arsinh hs]
  field_simp [hs.ne', (diamondFactor_pos hs).ne']

end HyperbolicGraph

namespace HyperbolicGraph

private theorem twice_five_pow_le (k : ℕ) : 2 * (5 : ℝ) ^ k ≤ 9 ^ k + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hn : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    linarith

private theorem diamond_cosh_strict {t : ℝ} (ht : 0 < t) :
    Real.cosh (Real.sqrt 5 * t) < Real.cosh (2 * t) * Real.cosh t := by
  let term (x : ℝ) (k : ℕ) := x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  have scaled (x : ℝ) (k : ℕ) :
      term (x * t) k = (x ^ 2) ^ k * term t k := by
    simp only [term, mul_pow, pow_mul, div_eq_mul_inv, mul_assoc]
  have hf (k : ℕ) : term (Real.sqrt 5 * t) k = (5 : ℝ) ^ k * term t k := by
    rw [scaled, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hg (k : ℕ) : term (3 * t) k = (9 : ℝ) ^ k * term t k := by
    rw [scaled]
    norm_num
  have pos (k : ℕ) : 0 < term t k := by
    dsimp [term]
    positivity
  have weak (k : ℕ) : term (Real.sqrt 5 * t) k + term (Real.sqrt 5 * t) k ≤
      term (3 * t) k + term t k := by
    rw [hf, hg]
    linarith only [mul_le_mul_of_nonneg_right (twice_five_pow_le k) (pos k).le]
  have strict : term (Real.sqrt 5 * t) 2 + term (Real.sqrt 5 * t) 2 <
      term (3 * t) 2 + term t 2 := by
    rw [hf, hg]
    linarith only [pos 2]
  have sums (x : ℝ) : HasSum (term x) (Real.cosh x) := Real.hasSum_cosh x
  have hsum : Real.cosh (Real.sqrt 5 * t) + Real.cosh (Real.sqrt 5 * t) <
      Real.cosh (3 * t) + Real.cosh t :=
    hasSum_lt (f := fun k => term (Real.sqrt 5 * t) k + term (Real.sqrt 5 * t) k)
      (g := fun k => term (3 * t) k + term t k) (i := 2) weak strict
      ((sums _).add (sums _)) ((sums _).add (sums _))
  have hplus := Real.cosh_add (2 * t) t
  have hminus := Real.cosh_sub (2 * t) t
  rw [show 2 * t + t = 3 * t by ring] at hplus
  rw [show 2 * t - t = t by ring] at hminus
  linarith only [hsum, hplus, hminus]

/-- Every positive distance scale gives strictly larger diamond distortion
than its limiting value at zero. -/
theorem diamond_strict {s : ℝ} (hs : 0 < s) :
    (Real.sqrt 5 / 2) * s < Real.arcosh (Real.cosh s * Real.cosh (s / 2)) := by
  have h := diamond_cosh_strict (t := s / 2) (by positivity)
  rw [show 2 * (s / 2) = s by ring,
      show Real.sqrt 5 * (s / 2) = (Real.sqrt 5 / 2) * s by ring] at h
  have ha := (Real.arcosh_lt_arcosh (Real.cosh_pos _)
    (mul_pos (Real.cosh_pos s) (Real.cosh_pos (s / 2)))).2 h
  rwa [Real.arcosh_cosh (by positivity : 0 ≤ (Real.sqrt 5 / 2) * s)] at ha

end HyperbolicGraph

namespace HyperbolicGraph
open Filter OMA.S_mo_215550
open scoped Topology

private theorem diamond_widen {m : ℕ} {s L M : ℝ} (h : DiamondFits m s L) (hLM : L ≤ M) :
    DiamondFits m s M := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun u v => ⟨(hf u v).1, (hf u v).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hLM (Nat.cast_nonneg _)

/-- The diamond admits distortion D in some real hyperbolic space exactly
when D is strictly greater than sqrt(5)/2. The plane attains every such D. -/
theorem diamond_distortion_iff (D : ℝ) :
    ((∃ (m : ℕ) (s : ℝ), 0 < s ∧ DiamondFits m s (D*s)) ↔ Real.sqrt 5 / 2 < D) ∧
    ((∃ s : ℝ, 0 < s ∧ DiamondFits 2 s (D*s)) ↔ Real.sqrt 5 / 2 < D) := by
  have lower {m : ℕ} {s : ℝ} (hs : 0 < s) (hf : DiamondFits m s (D*s)) :
      Real.sqrt 5 / 2 < D := by
    exact (mul_lt_mul_iff_left₀ hs).mp ((diamond_strict hs).trans_le (diamond_cross_lower hs hf))
  have upper (hD : Real.sqrt 5 / 2 < D) : ∃ s : ℝ, 0 < s ∧ DiamondFits 2 s (D*s) := by
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), diamondCross s / s < D :=
      tendsto_diamond_distortion.eventually_lt_const hD
    obtain ⟨s,hs,h⟩ := (hpos.and hlt).exists
    exact ⟨s, hs, diamond_widen (diamond_plane_optimal hs).1 ((div_lt_iff₀ hs).mp h).le⟩
  constructor
  · exact ⟨fun ⟨_,_,hs,hf⟩ => lower hs hf, fun h => ⟨2, upper h⟩⟩
  · exact ⟨fun ⟨_,hs,hf⟩ => lower hs hf, upper⟩


/-- On this graph the rational-threshold predicate of the platform statement
has an explicit answer in dimension two. -/
theorem diamond_embedAt_iff (p q : ℕ) (hq : 0 < q) :
    EmbedAt diamond 2 p q ↔ Real.sqrt 5 / 2 < (p : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← (diamond_distortion_iff ((p : ℝ) / q)).2]
  constructor
  · rintro ⟨s,hs,f,hf⟩
    refine ⟨s * q, mul_pos hs hqr, f, fun u v => ?_⟩
    have hu : (p : ℝ) / q * (s * q) = s * p := by
      field_simp
    rw [hu]
    exact hf u v
  · rintro ⟨s,hs,f,hf⟩
    refine ⟨s / q, div_pos hs hqr, f, fun u v => ?_⟩
    have hl : s / q * q = s := div_mul_cancel₀ _ hqr.ne'
    have hu : s / q * p = (p : ℝ) / q * s := by ring
    rw [hl, hu]
    exact hf u v

/-- Padding spatial coordinates by zero realizes the same distances in every larger dimension. -/
theorem diamond_fits_mono {m n : ℕ} (hmn : m ≤ n) {s L : ℝ} (h : DiamondFits m s L) :
    DiamondFits n s L := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hmn)
  let pad (x : Fin m → ℝ) : Fin n → ℝ := Function.extend e x (fun _ => 0)
  have dot (x y : Fin m → ℝ) : (∑ i, pad x i * pad y i) = ∑ i, x i * y i := by
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp only [pad, Function.extend_apply' _ _ _ hi, zero_mul]
    · intro i
      simp only [pad, e.injective.extend_apply]
  have H (x : Fin m → ℝ) : height (pad x) = height x := by simp only [height, pow_two, dot]
  obtain ⟨f, hf⟩ := h
  refine ⟨fun u => pad (f u), fun u v => ?_⟩
  simpa only [hypDist, H, dot] using hf u v

/-- In each prescribed dimension at least two, the endpoint is an unattained infimum. -/
theorem diamond_fixed_dimension (m : ℕ) (hm : 2 ≤ m) (D : ℝ) :
    (∃ s : ℝ, 0 < s ∧ DiamondFits m s (D*s)) ↔ Real.sqrt 5 / 2 < D := by
  constructor
  · intro h
    exact (diamond_distortion_iff D).1.mp ⟨m, h⟩
  · intro h
    obtain ⟨s,hs,hf⟩ := (diamond_distortion_iff D).2.mpr h
    exact ⟨s,hs,diamond_fits_mono hm hf⟩

end HyperbolicGraph

theorem OMA.solution : type_of% @OMA.S_mo_215550.main := by
  intro n m p q G _ _ _ h
  exact HyperbolicGraph.graph_criterion G h
