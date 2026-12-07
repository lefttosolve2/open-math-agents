import OMAStatements.S_mo_480040
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disproof of MathOverflow 480040

We refute the global (`T = +∞`) spacetime `L^{10}` smoothing claim for the 3D energy-critical
focusing semilinear heat equation `∂_t u = Δ u + |u|^4 u` using the positive stationary
Aubin–Talenti ground state
  `W(x) = (1 + |x|² / 3)^{-1/2}`   (`x ∈ ℝ³`).
We verify that `W ∈ Ḣ¹(ℝ³)` (with `W ∈ L^6(ℝ³)` and `∂_i W ∈ L²(ℝ³)` for each `i`), solves
`-Δ W = W^5 = |W|^4 W` classically on `ℝ³`, and yields a global (`T = +∞`) classical
Brezis–Cazenave Duhamel solution `u(t, x) = W(x)` satisfying `u ∈ C([0, ∞), L^6(ℝ³))`, the exact
3D Gaussian heat-kernel Duhamel identity on `[0, ∞) × ℝ³`, and
`lim_{t ↓ 0} t^{3 / (2 · 6)} ‖u(t)‖_{L^∞(ℝ³)} = 0`, while for every `t > 0`,
  `∫_t^{+∞} ∫_{ℝ³} |u(s, x)|^{10} dx ds = +∞`.
-/

namespace Mathoverflow480040

open MeasureTheory Filter Topology Set
open scoped ENNReal
open OMA.S_mo_480040

private lemma critExp_three : critExp 3 = 6 := by
  unfold critExp; norm_num

private lemma spacetimeExp_three : spacetimeExp 3 = 10 := by
  unfold spacetimeExp; norm_num

private lemma critNonlin_three_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    critNonlin 3 r = r ^ 5 := by
  unfold critNonlin
  have h4 : (4 : ℝ) / (((3 : ℕ) : ℝ) - 2) = ((4 : ℕ) : ℝ) := by norm_num
  rw [abs_of_nonneg hr, h4, Real.rpow_natCast]
  ring

/-- Squared-radius denominator `q₃(x) = 1 + |x|² / 3` on `ℝ³`. -/
private noncomputable def q3 (x : Fin 3 → ℝ) : ℝ :=
  1 + (∑ i : Fin 3, (x i) ^ 2) / 3

private lemma one_le_q3 (x : Fin 3 → ℝ) : 1 ≤ q3 x := by
  unfold q3
  have h : 0 ≤ ∑ i : Fin 3, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  linarith

private lemma q3_pos (x : Fin 3 → ℝ) : 0 < q3 x :=
  lt_of_lt_of_le zero_lt_one (one_le_q3 x)

private lemma contDiff_q3 {k : WithTop ℕ∞} : ContDiff ℝ k q3 := by
  unfold q3
  exact contDiff_const.add
    ((ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).div_const 3)

/-- The 3D Aubin–Talenti ground state `W(x) = (1 + |x|² / 3)^{-1/2}`. -/
private noncomputable def bubble (x : Fin 3 → ℝ) : ℝ :=
  (q3 x) ^ (-(1 / 2 : ℝ))

/-- Exact partial derivatives `∂_i W(x) = -(1/3) x_i (1 + |x|² / 3)^{-3/2}`. -/
private noncomputable def bubbleGrad (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -(1 / 3 : ℝ) * x i * (q3 x) ^ (-(3 / 2 : ℝ))

private lemma bubble_pos (x : Fin 3 → ℝ) : 0 < bubble x :=
  Real.rpow_pos_of_pos (q3_pos x) _

private lemma bubble_le_one (x : Fin 3 → ℝ) : bubble x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_q3 x) (by norm_num)

private lemma bubble_rpow (x : Fin 3 → ℝ) (p : ℝ) :
    (bubble x) ^ p = (q3 x) ^ (-(p / 2)) := by
  unfold bubble
  rw [← Real.rpow_mul (q3_pos x).le]
  congr 1; ring

private lemma bubble_pow_five (x : Fin 3 → ℝ) :
    (bubble x) ^ 5 = (q3 x) ^ (-(5 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, bubble_rpow]; norm_num

private lemma critNonlin_bubble (x : Fin 3 → ℝ) :
    critNonlin 3 (bubble x) = (q3 x) ^ (-(5 / 2 : ℝ)) := by
  rw [critNonlin_three_of_nonneg (bubble_pos x).le, bubble_pow_five]

private lemma critNonlin_bubble_le_one (x : Fin 3 → ℝ) :
    |critNonlin 3 (bubble x)| ≤ 1 := by
  rw [critNonlin_bubble, abs_of_pos (Real.rpow_pos_of_pos (q3_pos x) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_q3 x) (by norm_num)

private lemma contDiff_bubble {k : WithTop ℕ∞} : ContDiff ℝ k bubble :=
  contDiff_q3.rpow_const_of_ne fun x => (q3_pos x).ne'

private lemma hasDerivAt_q3_update (x : Fin 3 → ℝ) (i : Fin 3) (r : ℝ) :
    HasDerivAt (fun s : ℝ => q3 (Function.update x i s)) ((2 / 3 : ℝ) * r) r := by
  have heq : (fun s : ℝ => q3 (Function.update x i s)) = fun s : ℝ =>
      (1 + (∑ j ∈ Finset.univ.erase i, (x j) ^ 2) / 3) + s ^ 2 / 3 := by
    ext s
    unfold q3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hs : ∑ j ∈ Finset.univ.erase i, (Function.update x i s j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hs]; ring
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 3) ((2 * r) / 3) r := by
    exact ((hasDerivAt_pow 2 r).div_const 3).congr_deriv (by ring)
  simpa only [zero_add, show (2 * r) / 3 = (2 / 3 : ℝ) * r by ring] using
    hd.const_add (1 + (∑ j ∈ Finset.univ.erase i, (x j) ^ 2) / 3)

private lemma hasDerivAt_bubble_update (x : Fin 3 → ℝ) (i : Fin 3) (r : ℝ) :
    HasDerivAt (fun s : ℝ => bubble (Function.update x i s))
      (bubbleGrad i (Function.update x i r)) r := by
  have hq := hasDerivAt_q3_update x i r
  have hp := hq.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (q3_pos _).ne')
  refine hp.congr_deriv ?_
  unfold bubbleGrad
  rw [Function.update_self, show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma hasDerivAt_bubbleGrad_update (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => bubbleGrad i (Function.update x i s))
      (-(1 / 3 : ℝ) * (q3 x) ^ (-(3 / 2 : ℝ)) +
        (1 / 3 : ℝ) * (x i) ^ 2 * (q3 x) ^ (-(5 / 2 : ℝ))) (x i) := by
  have heq : (fun s : ℝ => bubbleGrad i (Function.update x i s)) = fun s : ℝ =>
      (-(1 / 3 : ℝ) * s) * (q3 (Function.update x i s)) ^ (-(3 / 2 : ℝ)) := by
    ext s; unfold bubbleGrad; rw [Function.update_self]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => -(1 / 3 : ℝ) * s) (-(1 / 3 : ℝ)) (x i) := by
    simpa only [mul_one] using (hasDerivAt_id' (x i)).const_mul (-(1 / 3 : ℝ))
  have h2 := (hasDerivAt_q3_update x i (x i)).rpow_const (p := -(3 / 2 : ℝ))
    (Or.inl (q3_pos _).ne')
  refine (h1.mul h2).congr_deriv ?_
  rw [Function.update_eq_self, show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num]
  ring

/-- Pointwise stationary PDE `Δ W(x) + |W(x)|^4 W(x) = 0` on all of `ℝ³`. -/
private lemma spatialLaplacian_bubble (x : Fin 3 → ℝ) :
    spatialLaplacian bubble x = -critNonlin 3 (bubble x) := by
  unfold spatialLaplacian
  have hsum : (∑ i : Fin 3,
      deriv (fun s : ℝ => deriv (fun r : ℝ => bubble (Function.update x i r)) s) (x i)) =
      ∑ i : Fin 3, (-(1 / 3 : ℝ) * (q3 x) ^ (-(3 / 2 : ℝ)) +
        (1 / 3 : ℝ) * (x i) ^ 2 * (q3 x) ^ (-(5 / 2 : ℝ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun s : ℝ => deriv (fun r : ℝ => bubble (Function.update x i r)) s) =
        fun s : ℝ => bubbleGrad i (Function.update x i s) := by
      ext s
      have hd := hasDerivAt_bubble_update x i s
      exact hd.deriv
    rw [h1, (hasDerivAt_bubbleGrad_update x i).deriv]
  rw [hsum, critNonlin_bubble]
  have hq : q3 x = 1 + (∑ i : Fin 3, (x i) ^ 2) / 3 := rfl
  have hsplit : (q3 x) ^ (-(3 / 2 : ℝ)) = q3 x * (q3 x) ^ (-(5 / 2 : ℝ)) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (q3 x)]
    rw [← Real.rpow_add (q3_pos x)]; norm_num
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hq
  rw [hsplit, hq]; ring

/-- One-dimensional decay integrability `∫_ℝ (1 + r² / 3)^{-α} dr < ∞` for `α > 1 / 2`. -/
private lemma integrable_one_add_sq_div3_rpow {α : ℝ} (hα : 1 / 2 < α) :
    Integrable (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-α)) volume := by
  have hc : Continuous (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-α)) :=
    (continuous_const.add ((continuous_pow 2).div_const 3)).rpow_const
      fun r => Or.inl (by change 1 + r ^ 2 / 3 ≠ 0; positivity)
  have hmid : IntegrableOn (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-α)) (Icc (-2 : ℝ) 2) volume :=
    hc.integrableOn_Icc
  have hpos : IntegrableOn (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-α)) (Ioi (2 : ℝ)) volume := by
    have hdom : IntegrableOn (fun r : ℝ => (3 : ℝ) ^ α * r ^ (-(2 * α))) (Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * α) < -1) (by norm_num : (0 : ℝ) < 2)
        ).const_mul ((3 : ℝ) ^ α)
    refine hdom.mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 2 < r)
    have hr0 : 0 < r := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (r ^ 2 / 3) ^ (-α) = (3 : ℝ) ^ α * r ^ (-(2 * α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg r) (by norm_num),
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      ring_nf
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hneg : IntegrableOn (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-α)) (Iio (-2 : ℝ)) volume := by
    have hcomp : IntegrableOn (fun r : ℝ => (1 + (-r) ^ 2 / 3) ^ (-α))
        (Neg.neg ⁻¹' Ioi (2 : ℝ)) volume := hpos.comp_neg
    have hpre : Neg.neg ⁻¹' Ioi (2 : ℝ) = Iio (-2 : ℝ) := by
      ext r; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    rw [hpre] at hcomp
    simpa only [neg_sq] using hcomp
  have huniv : (Iio (-2 : ℝ) ∪ Icc (-2 : ℝ) 2) ∪ Ioi (2 : ℝ) = univ := by
    ext r; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : r < -2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : r ≤ 2
      · exact Or.inl (Or.inr ⟨not_lt.1 h1, h2⟩)
      · exact Or.inr (show r ∈ Ioi (2 : ℝ) from not_le.1 h2)
  rw [← integrableOn_univ, ← huniv]
  exact (hneg.union hmid).union hpos

/-- Product domination `∫_{ℝ³} q₃(x)^{-β} dx < ∞` for every `β > 3 / 2`. -/
private lemma fin_prod_integrable_and_integral {g : ℝ → ℝ} (hg : Integrable g volume) :
    ∀ m : ℕ, Integrable (fun x : Fin m → ℝ => ∏ i : Fin m, g (x i)) volume ∧
      (∫ x : Fin m → ℝ, ∏ i : Fin m, g (x i)) = (∫ r : ℝ, g r) ^ m
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    refine ⟨integrable_const (1 : ℝ), ?_⟩
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      simp
    simp [Measure.real, hv]
  | m + 1 => by
    obtain ⟨hmi, hmv⟩ := fin_prod_integrable_and_integral hg m
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpair : Integrable (fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ i : Fin m, g (p.2 i))
        (volume.prod volume) := hg.mul_prod hmi
    have heq : (fun x : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), g (x i)) =
        (fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ i : Fin m, g (p.2 i)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) := by
      ext x; simp [Fin.prod_univ_succ, Fin.tail]
    refine ⟨?_, ?_⟩
    · rw [heq]; exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hpair
    · rw [heq]
      exact (hmp.integral_comp'
        (fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ i : Fin m, g (p.2 i))).trans
        (by rw [Measure.volume_eq_prod,
              integral_prod_mul g (fun y : Fin m → ℝ => ∏ i : Fin m, g (y i)),
              hmv, pow_succ'])

private lemma integrable_q3_rpow {β : ℝ} (hβ : 3 / 2 < β) :
    Integrable (fun x : Fin 3 → ℝ => (q3 x) ^ (-β)) volume := by
  have h1d : Integrable (fun r : ℝ => (1 + r ^ 2 / 3) ^ (-(β / 3))) volume :=
    integrable_one_add_sq_div3_rpow (by linarith)
  have hprod : Integrable (fun x : Fin 3 → ℝ =>
      ∏ i : Fin 3, (1 + (x i) ^ 2 / 3) ^ (-(β / 3))) volume :=
    (fin_prod_integrable_and_integral h1d 3).1
  have hc : Continuous (fun x : Fin 3 → ℝ => (q3 x) ^ (-β)) :=
    (contDiff_q3 (k := 2)).continuous.rpow_const fun x => Or.inl (q3_pos x).ne'
  refine hprod.mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (q3_pos x).le _)]
  have hfac : ∀ i : Fin 3, (q3 x) ^ (-(β / 3)) ≤ (1 + (x i) ^ 2 / 3) ^ (-(β / 3)) := fun i => by
    have hle : 1 + (x i) ^ 2 / 3 ≤ q3 x := by
      unfold q3
      have hsub : (x i) ^ 2 ≤ ∑ j : Fin 3, (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have hpm : ∏ _i : Fin 3, (q3 x) ^ (-(β / 3)) ≤
      ∏ i : Fin 3, (1 + (x i) ^ 2 / 3) ^ (-(β / 3)) :=
    Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (q3_pos x).le _) (fun i _ => hfac i)
  refine le_trans ?_ hpm
  rw [Fin.prod_univ_three, ← Real.rpow_add (q3_pos x), ← Real.rpow_add (q3_pos x)]
  exact le_of_eq (by congr 1; ring)

private lemma memLp_bubble_crit :
    MemLp bubble (ENNReal.ofReal (critExp 3)) volume := by
  rw [critExp_three]
  have hq0 : ENNReal.ofReal 6 ≠ 0 := by positivity
  have hqt : ENNReal.ofReal 6 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x : Fin 3 → ℝ => ‖bubble x‖ ^ (6 : ℝ)) volume := by
    refine (integrable_q3_rpow (β := 3) (by norm_num)).congr (.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (bubble_pos x).le, bubble_rpow]; norm_num
  refine ⟨(contDiff_bubble (k := 2)).continuous.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqt,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]
  have hlt := hint.hasFiniteIntegral
  unfold HasFiniteIntegral at hlt
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hlt
  dsimp only
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg (bubble x)) 6),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (bubble x)) (by norm_num),
    ← Real.enorm_eq_ofReal (norm_nonneg (bubble x)), enorm_norm]

private lemma memLp_bubbleGrad (i : Fin 3) : MemLp (bubbleGrad i) 2 volume := by
  have hc : Continuous (bubbleGrad i) :=
    (continuous_const.mul (continuous_apply i)).mul
      ((contDiff_q3 (k := 2)).continuous.rpow_const fun x => Or.inl (q3_pos x).ne')
  refine (MeasureTheory.memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have hdom : Integrable (fun x : Fin 3 → ℝ => (q3 x) ^ (-(2 : ℝ))) volume :=
    integrable_q3_rpow (by norm_num)
  refine hdom.mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold bubbleGrad
  have hsq : ((x i) ^ 2 / 9) ≤ q3 x := by
    unfold q3
    have hsub : (x i) ^ 2 ≤ ∑ j : Fin 3, (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    linarith [sq_nonneg (x i)]
  have hrp : ((q3 x) ^ (-(3 / 2 : ℝ))) ^ 2 = (q3 x) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (q3_pos x).le]; norm_num
  calc (-(1 / 3 : ℝ) * x i * (q3 x) ^ (-(3 / 2 : ℝ))) ^ 2
      = ((x i) ^ 2 / 9) * ((q3 x) ^ (-(3 / 2 : ℝ))) ^ 2 := by ring
    _ = ((x i) ^ 2 / 9) * (q3 x) ^ (-(3 : ℝ)) := by rw [hrp]
    _ ≤ q3 x * (q3 x) ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (q3_pos x).le _)
    _ = (q3 x) ^ (-(2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (q3 x)]
        rw [← Real.rpow_add (q3_pos x)]; norm_num

/-- One-dimensional integration by parts on `ℝ³` along coordinate `i` via Fubini and
`integral_deriv_eq_zero`. -/
private lemma real_cocompact_eq : (cocompact ℝ : Filter ℝ) = atBot ⊔ atTop := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro S hS
    rw [mem_sup, mem_atBot_sets, mem_atTop_sets] at hS
    rcases hS with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine mem_cocompact.2 ⟨Icc (a - 1) (b + 1), isCompact_Icc, fun x hx => ?_⟩
    by_cases hxa : x ≤ a
    · exact ha x hxa
    · exact hb x (by
        have hxb : b + 1 < x := not_le.1 fun h => hx ⟨by linarith, h⟩
        linarith)
  · intro S hS
    rcases mem_cocompact.1 hS with ⟨K, hKc, hKS⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.1 hKc.isBounded
    exact mem_atBot_sets.2 ⟨-R - 1, fun x hx => hKS fun hxK => by
      have : |x| ≤ R := by simpa [Real.dist_eq] using hR hxK
      linarith [neg_le_abs x]⟩
  · intro S hS
    rcases mem_cocompact.1 hS with ⟨K, hKc, hKS⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.1 hKc.isBounded
    exact mem_atTop_sets.2 ⟨R + 1, fun x hx => hKS fun hxK => by
      have : |x| ≤ R := by simpa [Real.dist_eq] using hR hxK
      linarith [le_abs_self x]⟩

private lemma ibp_coord (i : Fin 3) (f f' g g' : (Fin 3 → ℝ) → ℝ)
    (hfg' : Integrable (fun x => f x * g' x) volume)
    (hf'g : Integrable (fun x => f' x * g x) volume)
    (hdf : ∀ x r, HasDerivAt (fun s => f (Function.update x i s))
      (f' (Function.update x i r)) r)
    (hdg : ∀ x r, HasDerivAt (fun s => g (Function.update x i s))
      (g' (Function.update x i r)) r)
    (htend : ∀ y : Fin 2 → ℝ,
      Tendsto (fun s : ℝ => f (i.insertNth s y) * g (i.insertNth s y))
        (cocompact ℝ) (𝓝 0)) :
    (∫ x : Fin 3 → ℝ, f x * g' x) = -(∫ x : Fin 3 → ℝ, f' x * g x) := by
  have hsum : (∫ x : Fin 3 → ℝ, (f' x * g x + f x * g' x)) = 0 := by
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    let F : (Fin 3 → ℝ) → ℝ := fun x => f' x * g x + f x * g' x
    have hFi : Integrable (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm)
        (volume.prod volume) :=
      (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (hf'g.add hfg')
    change (∫ x : Fin 3 → ℝ, F x) = 0
    rw [← hmp.integral_comp' F, Measure.volume_eq_prod]
    refine (MeasureTheory.integral_prod_symm
      (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm) hFi).trans ?_
    refine integral_eq_zero_of_ae (hFi.prod_left_ae.mono fun y hfy => ?_)
    have hder : ∀ r : ℝ, HasDerivAt
        (fun s : ℝ => f (i.insertNth s y) * g (i.insertNth s y))
        (f' (i.insertNth r y) * g (i.insertNth r y) +
          f (i.insertNth r y) * g' (i.insertNth r y)) r := fun r => by
      let x0 : Fin 3 → ℝ := i.insertNth r y
      have hup : ∀ s : ℝ, Function.update x0 i s = i.insertNth s y := fun s => by
        exact i.update_insertNth (α := fun _ : Fin 3 => ℝ) r s y
      have h1 : HasDerivAt (fun s => f (i.insertNth s y)) (f' (i.insertNth r y)) r := by
        simpa only [hup] using hdf x0 r
      have h2 : HasDerivAt (fun s => g (i.insertNth s y)) (g' (i.insertNth r y)) r := by
        simpa only [hup] using hdg x0 r
      exact h1.mul h2
    have heq : (fun r : ℝ =>
        f' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (r, y)) *
          g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (r, y)) +
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (r, y)) *
          g' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (r, y))) =
        deriv (fun s : ℝ => f (i.insertNth s y) * g (i.insertNth s y)) := by
      ext r
      change f' (i.insertNth r y) * g (i.insertNth r y) +
        f (i.insertNth r y) * g' (i.insertNth r y) = _
      exact (hder r).deriv.symm
    have hbot : Tendsto (fun s => f (i.insertNth s y) * g (i.insertNth s y)) atBot (𝓝 0) :=
      (htend y).mono_left (by rw [real_cocompact_eq]; exact le_sup_left)
    have htop : Tendsto (fun s => f (i.insertNth s y) * g (i.insertNth s y)) atTop (𝓝 0) :=
      (htend y).mono_left (by rw [real_cocompact_eq]; exact le_sup_right)
    have _ := heq
    have hval := integral_of_hasDerivAt_of_tendsto hder hfy hbot htop
    rw [sub_self] at hval
    exact hval
  rw [integral_add hf'g hfg'] at hsum
  linarith

private lemma memHomogeneousH1_bubble : MemHomogeneousH1 bubble := by
  refine ⟨memLp_bubble_crit, bubbleGrad, memLp_bubbleGrad, fun i φ hφ hφc => ?_⟩
  let φ' : (Fin 3 → ℝ) → ℝ := fun x => deriv (fun r : ℝ => φ (Function.update x i r)) (x i)
  have hup_cd : ∀ (x : Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞)
      (fun r : ℝ => Function.update x i r) := fun x =>
    contDiff_pi.2 fun j => by
      by_cases h : j = i
      · subst h
        have heq : (fun s : ℝ => Function.update x j s j) = id :=
          funext fun s => Function.update_self j s x
        rw [heq]; exact contDiff_id
      · simpa only [Function.update_of_ne h] using contDiff_const
  have hdφ : ∀ x r, HasDerivAt (fun s => φ (Function.update x i s))
      (φ' (Function.update x i r)) r := fun x r => by
    have hdiff : DifferentiableAt ℝ (fun s => φ (Function.update x i s)) r :=
      ((hφ.comp (hup_cd x)).differentiable (by simp)).differentiableAt
    have hsame : (fun s => φ (Function.update (Function.update x i r) i s)) =
        (fun s => φ (Function.update x i s)) := by
      ext s; rw [Function.update_idem]
    simpa only [φ', hsame, Function.update_self] using hdiff.hasDerivAt
  have hφ'_eq : φ' = fun x => fderiv ℝ φ x (Pi.single i 1) := by
    ext x
    have h1 : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) (x i) :=
      hasDerivAt_pi.2 fun j => by
        by_cases h : j = i
        · subst h; simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
        · simpa only [Function.update_of_ne h, Pi.single_eq_of_ne h] using
            hasDerivAt_const (x i) (x j)
    have h2 : HasDerivAt (fun s => φ (Function.update x i s))
        (fderiv ℝ φ x (Pi.single i 1)) (x i) := by
      have hf : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
        rw [Function.update_eq_self]
        exact (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hf.comp_hasDerivAt (x i) h1
    exact h2.deriv
  have hφ'_cont : Continuous φ' := by
    rw [hφ'_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by simp)))
  have hφ'_supp : HasCompactSupport φ' :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun x hx => by
      rw [Function.mem_support, hφ'_eq] at hx
      by_contra hnot
      have h0 : φ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.2
        ⟨(tsupport φ)ᶜ, isClosed_tsupport φ |>.isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have hf0 : fderiv ℝ φ x = 0 := (h0.fderiv_eq.trans (by simp))
      exact hx (by simp [hf0])
  have hi1 : Integrable (fun x => bubble x * φ' x) volume :=
    ((contDiff_bubble (k := 2)).continuous.mul hφ'_cont).integrable_of_hasCompactSupport
      (hφ'_supp.mul_left)
  have hi2 : Integrable (fun x => bubbleGrad i x * φ x) volume := by
    have hgc : Continuous (bubbleGrad i) :=
      (continuous_const.mul (continuous_apply i)).mul
        ((contDiff_q3 (k := 2)).continuous.rpow_const fun x => Or.inl (q3_pos x).ne')
    exact (hgc.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left)
  have htend : ∀ y : Fin 2 → ℝ,
      Tendsto (fun s : ℝ => bubble (i.insertNth s y) * φ (i.insertNth s y))
        (cocompact ℝ) (𝓝 0) := fun y => by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.1
      hφc.isCompact.isBounded
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, real_cocompact_eq, Filter.eventually_sup,
      Filter.eventually_atBot, Filter.eventually_atTop]
    refine ⟨⟨-R - 1, fun s hs => ?_⟩, ⟨R + 1, fun s hs => ?_⟩⟩
    · have hnot : i.insertNth s y ∉ tsupport φ := fun hm => by
        have hn : ‖i.insertNth (α := fun _ : Fin 3 => ℝ) s y‖ ≤ R := by simpa using hR hm
        have hc : |s| ≤ ‖i.insertNth (α := fun _ : Fin 3 => ℝ) s y‖ := by
          simpa only [i.insertNth_apply_same, Real.norm_eq_abs] using
            norm_le_pi_norm (i.insertNth (α := fun _ : Fin 3 => ℝ) s y) i
        linarith [neg_le_abs s]
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · have hnot : i.insertNth s y ∉ tsupport φ := fun hm => by
        have hn : ‖i.insertNth (α := fun _ : Fin 3 => ℝ) s y‖ ≤ R := by simpa using hR hm
        have hc : |s| ≤ ‖i.insertNth (α := fun _ : Fin 3 => ℝ) s y‖ := by
          simpa only [i.insertNth_apply_same, Real.norm_eq_abs] using
            norm_le_pi_norm (i.insertNth (α := fun _ : Fin 3 => ℝ) s y) i
        linarith [le_abs_self s]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  exact ibp_coord i bubble (bubbleGrad i) φ φ' hi1 hi2
    (fun x r => hasDerivAt_bubble_update x i r) hdφ htend

/-! ### 3D Gaussian heat kernel and exact Duhamel identity for `W` -/

private noncomputable def g1 (τ r : ℝ) : ℝ :=
  (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(r ^ 2) / (4 * τ))

private lemma heatKernel_three_eq_prod {τ : ℝ} (hτ : 0 < τ) (z : Fin 3 → ℝ) :
    heatKernel 3 τ z = ∏ i : Fin 3, g1 τ (z i) := by
  have hp : 0 < 4 * Real.pi * τ := by positivity
  unfold heatKernel g1
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  have h1 : (4 * Real.pi * τ) ^ (-((3 : ℕ) : ℝ) / 2) =
      (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) *
        (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; norm_num
  have h2 : Real.exp (-((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) / (4 * τ)) =
      Real.exp (-((z 0) ^ 2) / (4 * τ)) * Real.exp (-((z 1) ^ 2) / (4 * τ)) *
        Real.exp (-((z 2) ^ 2) / (4 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [show -(((3 : ℕ) : ℝ) / 2) = -((3 : ℕ) : ℝ) / 2 by ring, h1, h2]; ring

private lemma g1_pos {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : 0 < g1 τ r := by
  unfold g1
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma heatKernel_three_pos {τ : ℝ} (hτ : 0 < τ) (z : Fin 3 → ℝ) :
    0 < heatKernel 3 τ z := by
  rw [heatKernel_three_eq_prod hτ]
  exact Finset.prod_pos fun i _ => g1_pos hτ (z i)

private lemma integrable_g1 {τ : ℝ} (hτ : 0 < τ) : Integrable (g1 τ) volume := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hg : Integrable (fun r : ℝ => Real.exp (-((4 * τ)⁻¹) * r ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  refine (hg.const_mul ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r => ?_)
  dsimp only [g1]; congr 2; ring

private lemma integral_g1 {τ : ℝ} (hτ : 0 < τ) : (∫ r : ℝ, g1 τ r) = 1 := by
  have heq : g1 τ = fun r : ℝ =>
      (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((4 * τ)⁻¹) * r ^ 2) := by
    ext r; unfold g1; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian ((4 * τ)⁻¹)]
  have hp : 0 < 4 * Real.pi * τ := by positivity
  rw [show Real.pi / (4 * τ)⁻¹ = 4 * Real.pi * τ by field_simp,
    Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  norm_num

private lemma integrable_heatKernel_three {τ : ℝ} (hτ : 0 < τ) :
    Integrable (heatKernel 3 τ) volume :=
  ((fin_prod_integrable_and_integral (integrable_g1 hτ) 3).1).congr
    (.of_forall fun z => (heatKernel_three_eq_prod hτ z).symm)

private lemma integral_heatKernel_three {τ : ℝ} (hτ : 0 < τ) :
    (∫ z : Fin 3 → ℝ, heatKernel 3 τ z) = 1 := by
  have heq : heatKernel 3 τ = fun z : Fin 3 → ℝ => ∏ i : Fin 3, g1 τ (z i) :=
    funext (heatKernel_three_eq_prod hτ)
  rw [heq, (fin_prod_integrable_and_integral (integrable_g1 hτ) 3).2, integral_g1 hτ, one_pow]

private lemma integrable_conv_of_bdd {τ : ℝ} (hτ : 0 < τ) (x : Fin 3 → ℝ)
    {f : (Fin 3 → ℝ) → ℝ} (hfc : Continuous f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B) :
    Integrable (fun y : Fin 3 → ℝ => heatKernel 3 τ (x - y) * f y) volume := by
  have hk : Integrable (fun y : Fin 3 → ℝ => heatKernel 3 τ (x - y)) volume := by
    simpa only [sub_eq_add_neg] using (integrable_heatKernel_three hτ).comp_sub_left x
  have hkc : Continuous (fun y : Fin 3 → ℝ => heatKernel 3 τ (x - y)) := by
    unfold heatKernel
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_finsetSum _ fun i _ =>
        ((continuous_const.sub (continuous_apply i)).pow 2)).neg.div_const (4 * τ)))
  refine (hk.mul_const B).mono' (hkc.mul hfc).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_three_pos hτ _)]
  exact mul_le_mul_of_nonneg_left (hfB y) (heatKernel_three_pos hτ _).le

private lemma heat_conv_rescale {τ : ℝ} (hτ : 0 < τ) (x : Fin 3 → ℝ)
    (f : (Fin 3 → ℝ) → ℝ) :
    (∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * f y) =
      ∫ z : Fin 3 → ℝ, heatKernel 3 1 z * f (x - Real.sqrt τ • z) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have h1 : (∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * f y) =
      ∫ w : Fin 3 → ℝ, heatKernel 3 τ w * f (x - w) := by
    simpa only [sub_sub_cancel] using
      MeasureTheory.integral_sub_left_eq_self
        (fun w : Fin 3 → ℝ => heatKernel 3 τ w * f (x - w)) volume x
  rw [h1]
  have hsmul := (volume : Measure (Fin 3 → ℝ)).integral_comp_smul
    (fun w : Fin 3 → ℝ => heatKernel 3 τ w * f (x - w)) (Real.sqrt τ)
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hs 3)), smul_eq_mul] at hsmul
  have hsmul' : (∫ w : Fin 3 → ℝ, heatKernel 3 τ w * f (x - w)) =
      Real.sqrt τ ^ 3 *
        ∫ z : Fin 3 → ℝ, heatKernel 3 τ (Real.sqrt τ • z) * f (x - Real.sqrt τ • z) := by
    rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs 3).ne', one_mul]
  rw [hsmul', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hk : Real.sqrt τ ^ 3 * heatKernel 3 τ (Real.sqrt τ • z) = heatKernel 3 1 z := by
    rw [heatKernel_three_eq_prod hτ, heatKernel_three_eq_prod one_pos, Fin.prod_univ_three,
      Fin.prod_univ_three]
    have h1d : ∀ r : ℝ, Real.sqrt τ * g1 τ (Real.sqrt τ * r) = g1 1 r := fun r => by
      unfold g1
      have hpow : Real.sqrt τ * (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) =
          (4 * Real.pi * 1) ^ (-(1 / 2 : ℝ)) := by
        rw [show 4 * Real.pi * τ = (4 * Real.pi * 1) * Real.sqrt τ ^ 2 by rw [hsq]; ring,
          Real.mul_rpow (by positivity) (sq_nonneg _),
          ← Real.rpow_natCast (Real.sqrt τ) 2, ← Real.rpow_mul hs.le]
        rw [show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hs.ne']
      have hexp : -((Real.sqrt τ * r) ^ 2) / (4 * τ) = -(r ^ 2) / (4 * 1) := by
        rw [mul_pow, hsq]; field_simp [hτ.ne']
      rw [hexp, ← mul_assoc, hpow]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc Real.sqrt τ ^ 3 *
            (g1 τ (Real.sqrt τ * z 0) * g1 τ (Real.sqrt τ * z 1) * g1 τ (Real.sqrt τ * z 2))
        = (Real.sqrt τ * g1 τ (Real.sqrt τ * z 0)) *
            (Real.sqrt τ * g1 τ (Real.sqrt τ * z 1)) *
            (Real.sqrt τ * g1 τ (Real.sqrt τ * z 2)) := by ring
      _ = g1 1 (z 0) * g1 1 (z 1) * g1 1 (z 2) := by rw [h1d, h1d, h1d]
  dsimp only
  rw [← mul_assoc, hk]

private lemma g1_time_deriv {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => g1 s r)
      (((r ^ 2) / (4 * τ ^ 2) - 1 / (2 * τ)) * g1 τ r) τ := by
  unfold g1
  have hp : 0 < 4 * Real.pi * τ := by positivity
  have h1 : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)))
      (-(1 / (2 * τ)) * (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ))) τ := by
    have ha : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (4 * Real.pi)
    refine (ha.rpow_const (Or.inl hp.ne')).congr_deriv ?_
    have hsplit : (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ) - 1) =
        (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * τ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg_one]
    rw [hsplit]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht0 : τ ≠ 0 := hτ.ne'
    field_simp
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(r ^ 2) / (4 * s)))
      (Real.exp (-(r ^ 2) / (4 * τ)) * ((r ^ 2) / (4 * τ ^ 2))) τ := by
    have hb : HasDerivAt (fun s : ℝ => (-(r ^ 2) / 4) * s⁻¹) ((r ^ 2) / (4 * τ ^ 2)) τ := by
      refine ((hasDerivAt_inv hτ.ne').const_mul (-(r ^ 2) / 4)).congr_deriv ?_
      field_simp [hτ.ne']
    exact (hb.exp.congr_of_eventuallyEq (.of_forall fun s => by
      change Real.exp (-(r ^ 2) / (4 * s)) = Real.exp (-(r ^ 2) / 4 * s⁻¹)
      congr 1; ring)).congr_deriv (by congr 2; ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma g1_space_deriv {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    HasDerivAt (g1 τ) (-(r / (2 * τ)) * g1 τ r) r := by
  unfold g1
  have ha : HasDerivAt (fun s : ℝ => -(s ^ 2) / (4 * τ)) (-(r / (2 * τ))) r := by
    refine (((hasDerivAt_pow 2 r).neg).div_const (4 * τ)).congr_deriv ?_
    field_simp [hτ.ne']; ring
  exact (ha.exp.const_mul ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)))).congr_deriv (by ring)

private lemma g1_space_deriv2 {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => -(s / (2 * τ)) * g1 τ s)
      (((r ^ 2) / (4 * τ ^ 2) - 1 / (2 * τ)) * g1 τ r) r := by
  have h1 : HasDerivAt (fun s : ℝ => -(s / (2 * τ))) (-(1 / (2 * τ))) r := by
    exact (((hasDerivAt_id' r).div_const (2 * τ)).neg).congr_deriv (by ring)
  exact (h1.mul (g1_space_deriv hτ r)).congr_deriv (by field_simp [hτ.ne']; ring)

private lemma heatKernel_time_deriv {τ : ℝ} (hτ : 0 < τ) (z : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => heatKernel 3 s z)
      ((∑ i : Fin 3, ((z i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) * heatKernel 3 τ z) τ := by
  have hev : (fun s : ℝ => heatKernel 3 s z) =ᶠ[𝓝 τ]
      fun s : ℝ => g1 s (z 0) * g1 s (z 1) * g1 s (z 2) := by
    filter_upwards [lt_mem_nhds hτ] with s hs
    rw [heatKernel_three_eq_prod hs, Fin.prod_univ_three]
  have d0 := g1_time_deriv hτ (z 0)
  have d1 := g1_time_deriv hτ (z 1)
  have d2 := g1_time_deriv hτ (z 2)
  refine (((d0.mul d1).mul d2).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [heatKernel_three_eq_prod hτ, Fin.prod_univ_three, Fin.sum_univ_three]; ring

private lemma sq_mul_exp_le (u : ℝ) :
    u * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
  have h1 : u ≤ 2 * Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  calc u * Real.exp (-u)
      ≤ 2 * Real.exp (u / 2) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(u / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma heatKernel_dom_bound {τ s : ℝ} (hτ : 0 < τ) (hs1 : τ / 2 < s) (hs2 : s < 2 * τ)
    (z : Fin 3 → ℝ) :
    |(∑ i : Fin 3, ((z i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s))) * heatKernel 3 s z| ≤
      ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
        Real.exp (-(∑ i : Fin 3, (z i) ^ 2) / (16 * τ)) := by
  have hs0 : 0 < s := by linarith
  have hr2 : 0 ≤ ∑ i : Fin 3, (z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hsum_eq : ∑ i : Fin 3, ((z i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) =
      (∑ i : Fin 3, (z i) ^ 2) / (4 * s ^ 2) - 3 / (2 * s) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have habs : |∑ i : Fin 3, ((z i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s))| ≤
      (1 / s) * ((∑ i : Fin 3, (z i) ^ 2) / (4 * s)) + 3 / (2 * s) := by
    rw [hsum_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]; exact le_of_eq (by field_simp [hs0.ne'])
    · rw [abs_of_nonneg (by positivity)]
  have hpow : (4 * Real.pi * s) ^ (-((3 : ℝ) / 2)) ≤
      (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [Real.pi_pos]) (by norm_num)
  let u : ℝ := (∑ i : Fin 3, (z i) ^ 2) / (4 * s)
  have hu : 0 ≤ u := by positivity
  have hexp_le : Real.exp (-(u / 2)) ≤ Real.exp (-(∑ i : Fin 3, (z i) ^ 2) / (16 * τ)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : u / 2 = (∑ i : Fin 3, (z i) ^ 2) / (8 * s) := by dsimp [u]; ring
    rw [h1, neg_div]
    have hd : (∑ i : Fin 3, (z i) ^ 2) / (16 * τ) ≤ (∑ i : Fin 3, (z i) ^ 2) / (8 * s) :=
      div_le_div_of_nonneg_left hr2 (by positivity) (by linarith)
    linarith
  have hexp1 : Real.exp (-u) ≤ Real.exp (-(u / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have hinv : 1 / s ≤ 2 / τ := by
    rw [one_div, le_div_iff₀ hτ]
    have := mul_lt_mul_of_pos_left hs1 (by norm_num : (0 : ℝ) < 2)
    have hts : τ < 2 * s := by linarith
    calc s⁻¹ * τ ≤ s⁻¹ * (2 * s) := mul_le_mul_of_nonneg_left hts.le (inv_nonneg.2 hs0.le)
      _ = 2 := by field_simp [hs0.ne']
  rw [abs_mul, abs_of_pos (heatKernel_three_pos hs0 z)]
  unfold heatKernel
  have heq_u : -(∑ i : Fin 3, (z i) ^ 2) / (4 * s) = -u := by dsimp [u]; ring
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, heq_u]
  calc |∑ i : Fin 3, ((z i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s))| *
          ((4 * Real.pi * s) ^ (-((3 : ℝ) / 2)) * Real.exp (-u))
      ≤ ((1 / s) * u + 3 / (2 * s)) *
          ((2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * Real.exp (-u)) :=
        mul_le_mul habs (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) *
          ((1 / s) * (u * Real.exp (-u)) + (3 / 2) * (1 / s) * Real.exp (-u)) := by ring
    _ ≤ (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) *
          ((2 / τ) * (2 * Real.exp (-(u / 2))) +
            (3 / 2) * (2 / τ) * Real.exp (-(u / 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul hinv (sq_mul_exp_le u) (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hexp1
            (Real.exp_pos _).le (by positivity)
    _ ≤ (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) *
          ((12 / τ) * Real.exp (-(u / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h7 : (7 / τ) ≤ (12 / τ) := div_le_div_of_nonneg_right (by norm_num) hτ.le
        have hlhs : (2 / τ) * (2 * Real.exp (-(u / 2))) +
            (3 / 2) * (2 / τ) * Real.exp (-(u / 2)) =
            (7 / τ) * Real.exp (-(u / 2)) := by ring
        rw [hlhs]
        exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ ≤ ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
          Real.exp (-(∑ i : Fin 3, (z i) ^ 2) / (16 * τ)) := by
        have := mul_le_mul_of_nonneg_left hexp_le
          (show 0 ≤ (12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) by positivity)
        linarith

private lemma heatKernel_ibp_bubble {τ : ℝ} (hτ : 0 < τ) (x : Fin 3 → ℝ) :
    (∫ y : Fin 3 → ℝ,
      ((∑ i : Fin 3, ((x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) *
        heatKernel 3 τ (x - y)) * bubble y) =
      -(∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * critNonlin 3 (bubble y)) := by
  let d1k (i : Fin 3) (y : Fin 3 → ℝ) : ℝ := ((x i - y i) / (2 * τ)) * heatKernel 3 τ (x - y)
  let d2k (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
    (((x i - y i) ^ 2) / (4 * τ ^ 2) - 1 / (2 * τ)) * heatKernel 3 τ (x - y)
  have hgk_int : ∀ (c : ℝ) (i : Fin 3),
      Integrable (fun y : Fin 3 → ℝ => |x i - y i| * heatKernel 3 τ (x - y) * c) volume :=
    fun c i => by
      have hdom : Integrable (fun y : Fin 3 → ℝ =>
          (1 + ((x i - y i) ^ 2)) * heatKernel 3 τ (x - y)) volume := by
        have hbase : Integrable (fun y : Fin 3 → ℝ =>
            Real.exp (-(∑ j : Fin 3, (x j - y j) ^ 2) / (8 * τ))) volume := by
          have hk2 := (integrable_heatKernel_three (mul_pos zero_lt_two hτ)).comp_sub_left x
          have hpos : (4 * Real.pi * (2 * τ)) ^ (-((3 : ℝ) / 2)) ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) _).ne'
          refine (hk2.const_mul ((4 * Real.pi * (2 * τ)) ^ (-((3 : ℝ) / 2)))⁻¹).congr
            (.of_forall fun y => ?_)
          dsimp only [heatKernel]
          rw [show ((3 : ℕ) : ℝ) = 3 by norm_num,
            show 4 * (2 * τ) = 8 * τ by ring, inv_mul_cancel_left₀ hpos]
          congr 2
        have hc0 : Continuous (fun y : Fin 3 → ℝ =>
            (1 + (x i - y i) ^ 2) * heatKernel 3 τ (x - y)) := by
          unfold heatKernel
          exact (continuous_const.add ((continuous_const.sub (continuous_apply i)).pow 2)).mul
            (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_finsetSum _ fun j _ =>
                (continuous_const.sub (continuous_apply j)).pow 2).neg.div_const (4 * τ))))
        let C : ℝ := (1 + 8 * τ) * (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2))
        refine (hbase.const_mul C).mono' hc0.aestronglyMeasurable (.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_three_pos hτ _).le)]
        unfold heatKernel
        rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
        let u : ℝ := (∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ)
        have hu : 0 ≤ u :=
          div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
        have hxi : (x i - y i) ^ 2 ≤ 4 * τ * u := by
          have hs : (x i - y i) ^ 2 ≤ ∑ j : Fin 3, (x j - y j) ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin 3 => (x j - y j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have : 4 * τ * u = ∑ j : Fin 3, (x j - y j) ^ 2 := by dsimp [u]; field_simp [hτ.ne']
          linarith
        have he1 : -(∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ) = -u := by dsimp [u]; ring
        have he2 : -(∑ j : Fin 3, (x j - y j) ^ 2) / (8 * τ) = -(u / 2) := by dsimp [u]; ring
        simp only [Pi.sub_apply]; rw [he1, he2]
        have h1 : (1 + (x i - y i) ^ 2) * Real.exp (-u) ≤
            (1 + 8 * τ) * Real.exp (-(u / 2)) := by
          calc (1 + (x i - y i) ^ 2) * Real.exp (-u)
              ≤ (1 + 4 * τ * u) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = Real.exp (-u) + 4 * τ * (u * Real.exp (-u)) := by ring
            _ ≤ Real.exp (-(u / 2)) + 4 * τ * (2 * Real.exp (-(u / 2))) :=
                add_le_add (Real.exp_le_exp.2 (by linarith))
                  (mul_le_mul_of_nonneg_left (sq_mul_exp_le u) (by positivity))
            _ = (1 + 8 * τ) * Real.exp (-(u / 2)) := by ring
        calc (1 + (x i - y i) ^ 2) * ((4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * Real.exp (-u))
            = (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * ((1 + (x i - y i) ^ 2) * Real.exp (-u)) := by
                ring
          _ ≤ (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * ((1 + 8 * τ) * Real.exp (-(u / 2))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C * Real.exp (-(u / 2)) := by dsimp [C]; ring
      have hc1 : Continuous (fun y : Fin 3 → ℝ =>
          |x i - y i| * heatKernel 3 τ (x - y) * c) := by
        unfold heatKernel
        exact ((continuous_const.sub (continuous_apply i)).abs.mul
          (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_finsetSum _ fun j _ =>
              (continuous_const.sub (continuous_apply j)).pow 2).neg.div_const (4 * τ))))).mul
          continuous_const
      refine (hdom.mul_const |c|).mono' hc1.aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
        abs_of_pos (heatKernel_three_pos hτ _)]
      have ha : |x i - y i| ≤ 1 + (x i - y i) ^ 2 := by
        nlinarith [sq_nonneg (|x i - y i| - 1), sq_abs (x i - y i)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha (heatKernel_three_pos hτ _).le) (abs_nonneg c)
  have hd2_int : ∀ i : Fin 3, Integrable (fun y => d2k i y * bubble y) volume := fun i => by
    have hbase : Integrable (fun y : Fin 3 → ℝ =>
        ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
          Real.exp (-(∑ j : Fin 3, (x j - y j) ^ 2) / (16 * τ))) volume := by
      have hk4 := (integrable_heatKernel_three (by positivity : 0 < 4 * τ)).comp_sub_left x
      have hpos : (4 * Real.pi * (4 * τ)) ^ (-((3 : ℝ) / 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      refine (hk4.const_mul (((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
        ((4 * Real.pi * (4 * τ)) ^ (-((3 : ℝ) / 2)))⁻¹)).congr (.of_forall fun y => ?_)
      dsimp only [heatKernel, Pi.sub_apply]
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show 4 * (4 * τ) = 16 * τ by ring]
      field_simp [hpos]
    have hc : Continuous (fun y => d2k i y * bubble y) := by
      unfold d2k heatKernel
      exact ((((continuous_const.sub (continuous_apply i)).pow 2).div_const (4 * τ ^ 2)).sub
        continuous_const).mul (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_finsetSum _ fun j _ =>
            (continuous_const.sub (continuous_apply j)).pow 2).neg.div_const (4 * τ)))) |>.mul
        (contDiff_bubble (k := 2)).continuous
    refine hbase.mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bubble_pos y),
      abs_of_pos (heatKernel_three_pos hτ _)]
    have h1 : |d2k i y| ≤ ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
        Real.exp (-(∑ j : Fin 3, (x j - y j) ^ 2) / (16 * τ)) := by
      -- bound |(x_i-y_i)^2/(4 tau^2) - 1/(2 tau)| <= (x_i-y_i)^2/(4 tau^2) + 1/(2 tau)
      have hr2 : 0 ≤ ∑ j : Fin 3, (x j - y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      let u : ℝ := (∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ)
      have hu : 0 ≤ u := div_nonneg hr2 (by positivity)
      have hxi : (x i - y i) ^ 2 / (4 * τ ^ 2) ≤ (1 / τ) * u := by
        have hs : (x i - y i) ^ 2 ≤ ∑ j : Fin 3, (x j - y j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 3 => (x j - y j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        dsimp [u]
        rw [show (1 / τ) * ((∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ)) =
            (∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ ^ 2) by field_simp [hτ.ne']]
        exact div_le_div_of_nonneg_right hs (by positivity)
      have hab : |(x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ (1 / τ) * u + 1 / (2 * τ) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by positivity)]; exact hxi
        · rw [abs_of_nonneg (by positivity)]
      have hp : (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) ≤ (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
      have hexp : Real.exp (-(u / 2)) ≤
          Real.exp (-(∑ j : Fin 3, (x j - y j) ^ 2) / (16 * τ)) := by
        refine Real.exp_le_exp.2 ?_
        have hd : (∑ j : Fin 3, (x j - y j) ^ 2) / (16 * τ) ≤ u / 2 := by
          dsimp [u]
          rw [div_div]
          exact div_le_div_of_nonneg_left hr2 (by positivity) (by linarith)
        rw [neg_div]; linarith
      dsimp only [d2k]
      rw [abs_mul, abs_of_pos (heatKernel_three_pos hτ _)]
      unfold heatKernel
      simp only [Pi.sub_apply]
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num,
        show -(∑ j : Fin 3, (x j - y j) ^ 2) / (4 * τ) = -u by dsimp [u]; ring]
      calc |(x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| *
              ((4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * Real.exp (-u))
          ≤ ((1 / τ) * u + 1 / (2 * τ)) *
              ((2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * Real.exp (-u)) :=
            mul_le_mul hab (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) *
              ((1 / τ) * (u * Real.exp (-u)) + (1 / (2 * τ)) * Real.exp (-u)) := by ring
        _ ≤ (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) *
              ((1 / τ) * (2 * Real.exp (-(u / 2))) + (1 / (2 * τ)) * Real.exp (-(u / 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (sq_mul_exp_le u) (by positivity))
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)))
              (by positivity)
        _ ≤ (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * ((12 / τ) * Real.exp (-(u / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (5 / (2 * τ)) ≤ 12 / τ := by
              rw [div_le_div_iff₀ (by positivity) hτ]; linarith
            calc (1 / τ) * (2 * Real.exp (-(u / 2))) + (1 / (2 * τ)) * Real.exp (-(u / 2))
                = (5 / (2 * τ)) * Real.exp (-(u / 2)) := by ring
              _ ≤ (12 / τ) * Real.exp (-(u / 2)) :=
                  mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
              Real.exp (-(∑ j : Fin 3, (x j - y j) ^ 2) / (16 * τ)) := by
            have := mul_le_mul_of_nonneg_left hexp
              (show 0 ≤ (12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) by positivity)
            linarith
    have hmul : |d2k i y| * bubble y ≤ |d2k i y| :=
      (mul_le_mul_of_nonneg_left (bubble_le_one y) (abs_nonneg _)).trans_eq (mul_one _)
    have hmul' : |(x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| *
        heatKernel 3 τ (x - y) * bubble y ≤ |d2k i y| := by
      simpa only [d2k, abs_mul, abs_of_pos (heatKernel_three_pos hτ _)] using hmul
    exact hmul'.trans h1
  have hbg_le : ∀ (i : Fin 3) (y : Fin 3 → ℝ), |bubbleGrad i y| ≤ 1 := fun i y => by
    unfold bubbleGrad
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (q3_pos y) _)]
    have h1 : |y i| ≤ Real.sqrt (3 * q3 y) := by
      refine Real.le_sqrt_of_sq_le ?_
      unfold q3
      have hs : (y i) ^ 2 ≤ ∑ j : Fin 3, (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [sq_abs]; linarith
    have h2 : Real.sqrt (3 * q3 y) = Real.sqrt 3 * (q3 y) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow (q3 y), one_div]
    have h3 : |-(1 / 3 : ℝ)| * (Real.sqrt 3 * (q3 y) ^ (1 / 2 : ℝ)) *
        (q3 y) ^ (-(3 / 2 : ℝ)) = (Real.sqrt 3 / 3) * (q3 y) ^ (-(1 : ℝ)) := by
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), mul_assoc, mul_assoc,
        ← Real.rpow_add (q3_pos y)]
      ring_nf
    calc |-(1 / 3 : ℝ)| * |y i| * (q3 y) ^ (-(3 / 2 : ℝ))
        ≤ |-(1 / 3 : ℝ)| * (Real.sqrt 3 * (q3 y) ^ (1 / 2 : ℝ)) * (q3 y) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (abs_nonneg _))
            (Real.rpow_pos_of_pos (q3_pos y) _).le
      _ = (Real.sqrt 3 / 3) * (q3 y) ^ (-(1 : ℝ)) := h3
      _ ≤ 1 * 1 := mul_le_mul
          (by have : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩; linarith)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_q3 y) (by norm_num))
          (Real.rpow_pos_of_pos (q3_pos y) _).le zero_le_one
      _ = 1 := one_mul 1
  have hbg2_le : ∀ (i : Fin 3) (y : Fin 3 → ℝ),
      |-(1 / 3 : ℝ) * (q3 y) ^ (-(3 / 2 : ℝ)) +
        (1 / 3 : ℝ) * (y i) ^ 2 * (q3 y) ^ (-(5 / 2 : ℝ))| ≤ 2 := fun i y => by
    refine (abs_add_le _ _).trans ?_
    have h1 : |-(1 / 3 : ℝ) * (q3 y) ^ (-(3 / 2 : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num),
        abs_of_pos (Real.rpow_pos_of_pos (q3_pos y) _)]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (one_le_q3 y) (by norm_num : -(3 / 2 : ℝ) ≤ 0)]
    have h2 : |(1 / 3 : ℝ) * (y i) ^ 2 * (q3 y) ^ (-(5 / 2 : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q3_pos y) _).le)]
      have hs : (1 / 3 : ℝ) * (y i) ^ 2 ≤ q3 y := by
        unfold q3
        have := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        linarith
      calc (1 / 3 : ℝ) * (y i) ^ 2 * (q3 y) ^ (-(5 / 2 : ℝ))
          ≤ q3 y * (q3 y) ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hs
              (Real.rpow_pos_of_pos (q3_pos y) _).le
        _ = (q3 y) ^ (-(3 / 2 : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (q3 y)]
            rw [← Real.rpow_add (q3_pos y)]; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_q3 y) (by norm_num)
    linarith
  have hd1_int : ∀ i : Fin 3, Integrable (fun y => d1k i y * bubbleGrad i y) volume := fun i => by
    have hgc : Continuous (bubbleGrad i) :=
      (continuous_const.mul (continuous_apply i)).mul
        ((contDiff_q3 (k := 2)).continuous.rpow_const fun y => Or.inl (q3_pos y).ne')
    have hc : Continuous (fun y => d1k i y * bubbleGrad i y) := by
      unfold d1k heatKernel
      exact (((continuous_const.sub (continuous_apply i)).div_const (2 * τ)).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_finsetSum _ fun j _ =>
            (continuous_const.sub (continuous_apply j)).pow 2).neg.div_const (4 * τ))))).mul hgc
    refine (hgk_int (1 / (2 * τ)) i).mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
    dsimp only [d1k]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * τ),
      abs_of_pos (heatKernel_three_pos hτ _)]
    calc |x i - y i| / (2 * τ) * heatKernel 3 τ (x - y) * |bubbleGrad i y|
        ≤ |x i - y i| / (2 * τ) * heatKernel 3 τ (x - y) * 1 :=
          mul_le_mul_of_nonneg_left (hbg_le i y)
            (mul_nonneg (by positivity) (heatKernel_three_pos hτ _).le)
      _ = |x i - y i| * heatKernel 3 τ (x - y) * (1 / (2 * τ)) := by ring
  let dd2b (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
    -(1 / 3 : ℝ) * (q3 y) ^ (-(3 / 2 : ℝ)) +
      (1 / 3 : ℝ) * (y i) ^ 2 * (q3 y) ^ (-(5 / 2 : ℝ))
  have hdd2_int : ∀ i : Fin 3,
      Integrable (fun y => heatKernel 3 τ (x - y) * dd2b i y) volume := fun i =>
    integrable_conv_of_bdd hτ x
      ((continuous_const.mul ((contDiff_q3 (k := 2)).continuous.rpow_const
        fun y => Or.inl (q3_pos y).ne')
        ).add ((continuous_const.mul ((continuous_apply i).pow 2)).mul
          ((contDiff_q3 (k := 2)).continuous.rpow_const fun y => Or.inl (q3_pos y).ne')))
      (hbg2_le i)
  have hdk1 : ∀ (i : Fin 3) (y : Fin 3 → ℝ) (r : ℝ),
      HasDerivAt (fun s => heatKernel 3 τ (x - Function.update y i s))
        (d1k i (Function.update y i r)) r := fun i y r => by
    have heq : (fun s => heatKernel 3 τ (x - Function.update y i s)) = fun s =>
        (∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j)) * g1 τ (x i - s) := by
      ext s
      rw [heatKernel_three_eq_prod hτ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Pi.sub_apply, Function.update_self]
      have hp : ∏ j ∈ Finset.univ.erase i, g1 τ (x j - Function.update y i s j) =
          ∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j) :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hp, mul_comm]
    rw [heq]
    have hsub : HasDerivAt (fun s : ℝ => x i - s) (-1) r := by
      simpa only [zero_sub] using (hasDerivAt_id' r).const_sub (x i)
    have hd := ((g1_space_deriv hτ (x i - r)).comp r hsub).const_mul
      (∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j))
    refine hd.congr_deriv ?_
    dsimp only [d1k]
    rw [heatKernel_three_eq_prod hτ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Pi.sub_apply, Function.update_self]
    have hp : ∏ j ∈ Finset.univ.erase i, g1 τ (x j - Function.update y i r j) =
        ∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hp]; ring
  have hdk2 : ∀ (i : Fin 3) (y : Fin 3 → ℝ) (r : ℝ),
      HasDerivAt (fun s => d1k i (Function.update y i s))
        (d2k i (Function.update y i r)) r := fun i y r => by
    have heq : (fun s => d1k i (Function.update y i s)) = fun s =>
        -(∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j)) *
          (-((x i - s) / (2 * τ)) * g1 τ (x i - s)) := by
      ext s
      dsimp only [d1k]
      rw [heatKernel_three_eq_prod hτ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Pi.sub_apply, Function.update_self]
      have hp : ∏ j ∈ Finset.univ.erase i, g1 τ (x j - Function.update y i s j) =
          ∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j) :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hp]; ring
    rw [heq]
    have hsub : HasDerivAt (fun s : ℝ => x i - s) (-1) r := by
      simpa only [zero_sub] using (hasDerivAt_id' r).const_sub (x i)
    have hd := ((g1_space_deriv2 hτ (x i - r)).comp r hsub).const_mul
      (-(∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j)))
    refine hd.congr_deriv ?_
    dsimp only [d2k]
    rw [heatKernel_three_eq_prod hτ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Pi.sub_apply, Function.update_self]
    have hp : ∏ j ∈ Finset.univ.erase i, g1 τ (x j - Function.update y i r j) =
        ∏ j ∈ Finset.univ.erase i, g1 τ (x j - y j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hp]; ring
  have hgauss_decay : ∀ (i : Fin 3) (w : Fin 2 → ℝ),
      Tendsto (fun s : ℝ => (1 + |x i - s|) *
        heatKernel 3 τ (x - i.insertNth s w)) (cocompact ℝ) (𝓝 0) := fun i w => by
    let C : ℝ := (2 + 8 * τ) * (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2))
    have hbd : ∀ s : ℝ, |(1 + |x i - s|) * heatKernel 3 τ (x - i.insertNth s w)| ≤
        C * Real.exp (-((x i - s) ^ 2) / (8 * τ)) := fun s => by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (heatKernel_three_pos hτ _).le)]
      have h1 : 1 + |x i - s| ≤ 2 + (x i - s) ^ 2 := by
        nlinarith [sq_nonneg (|x i - s| - 1), sq_abs (x i - s)]
      unfold heatKernel
      simp only [Pi.sub_apply]
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
      let z0 : Fin 3 → ℝ := i.insertNth (α := fun _ : Fin 3 => ℝ) s w
      let u : ℝ := (∑ j : Fin 3, (x j - z0 j) ^ 2) / (4 * τ)
      have hu : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
      have hxi : (x i - s) ^ 2 ≤ 4 * τ * u := by
        have hs : (x i - z0 i) ^ 2 ≤ ∑ j : Fin 3, (x j - z0 j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 3 => (x j - z0 j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hzi : z0 i = s := i.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) s w
        rw [hzi] at hs
        have : 4 * τ * u = ∑ j : Fin 3, (x j - z0 j) ^ 2 := by
          dsimp [u]; field_simp [hτ.ne']
        linarith
      have hexp : Real.exp (-(u / 2)) ≤ Real.exp (-((x i - s) ^ 2) / (8 * τ)) :=
        Real.exp_le_exp.2 (by
          have : (x i - s) ^ 2 / (8 * τ) ≤ u / 2 := by
            rw [show u / 2 = (4 * τ * u) / (8 * τ) by field_simp [hτ.ne']; ring]
            exact div_le_div_of_nonneg_right hxi (by positivity)
          rw [neg_div]; linarith)
      have hexp_eq : -(∑ j : Fin 3, (x j - i.insertNth (α := fun _ : Fin 3 => ℝ) s w j) ^ 2) /
          (4 * τ) = -u := by dsimp [u, z0]; ring
      rw [hexp_eq]
      have h2 : (1 + |x i - s|) * Real.exp (-u) ≤ (2 + 8 * τ) * Real.exp (-(u / 2)) := by
        calc (1 + |x i - s|) * Real.exp (-u)
            ≤ (2 + 4 * τ * u) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 2 * Real.exp (-u) + 4 * τ * (u * Real.exp (-u)) := by ring
          _ ≤ 2 * Real.exp (-(u / 2)) + 4 * τ * (2 * Real.exp (-(u / 2))) :=
              add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two)
                (mul_le_mul_of_nonneg_left (sq_mul_exp_le u) (by positivity))
          _ = (2 + 8 * τ) * Real.exp (-(u / 2)) := by ring
      calc (1 + |x i - s|) * ((4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * Real.exp (-u))
          = (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * ((1 + |x i - s|) * Real.exp (-u)) := by ring
        _ ≤ (4 * Real.pi * τ) ^ (-((3 : ℝ) / 2)) * ((2 + 8 * τ) * Real.exp (-(u / 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ C * Real.exp (-((x i - s) ^ 2) / (8 * τ)) := by
            have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ C by dsimp [C]; positivity)
            dsimp [C] at this ⊢; linarith
    have hgt : ∀ l : Filter ℝ, Tendsto (fun s : ℝ => (x i - s) ^ 2) l atTop →
        Tendsto (fun s : ℝ => C * Real.exp (-((x i - s) ^ 2) / (8 * τ))) l (𝓝 0) :=
      fun l hl => by
        have h1 : Tendsto (fun s : ℝ => ((x i - s) ^ 2) / (8 * τ)) l atTop :=
          hl.atTop_div_const (by positivity)
        have h2 : Tendsto (fun s : ℝ => Real.exp (-(((x i - s) ^ 2) / (8 * τ)))) l (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa only [mul_zero, neg_div] using h2.const_mul C
    rw [real_cocompact_eq, tendsto_sup]
    constructor
    · refine squeeze_zero_norm hbd (hgt atBot ?_)
      have : Tendsto (fun s : ℝ => x i - s) atBot atTop := by
        simpa only [sub_eq_add_neg] using
          tendsto_atTop_add_const_left atBot (x i) tendsto_neg_atBot_atTop
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp this
    · refine squeeze_zero_norm hbd (hgt atTop ?_)
      have : Tendsto (fun s : ℝ => s - x i) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-x i) tendsto_id
      exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp this).congr
        fun s => by dsimp only [Function.comp_apply]; ring
  have hibp_each : ∀ i : Fin 3,
      (∫ y : Fin 3 → ℝ, d2k i y * bubble y) =
        ∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * dd2b i y := fun i => by
    have hstep1 : (∫ y : Fin 3 → ℝ, bubble y * d2k i y) =
        -(∫ y : Fin 3 → ℝ, bubbleGrad i y * d1k i y) :=
      ibp_coord i bubble (bubbleGrad i) (d1k i) (d2k i)
        ((hd2_int i).congr (.of_forall fun y => mul_comm _ _))
        ((hd1_int i).congr (.of_forall fun y => mul_comm _ _))
        (fun y r => hasDerivAt_bubble_update y i r) (hdk2 i)
        (fun w => by
          have hg := Filter.Tendsto.const_mul (1 / (2 * τ)) (hgauss_decay i w)
          rw [mul_zero] at hg
          refine squeeze_zero_norm (fun s => ?_) hg
          dsimp only [d1k, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bubble_pos _), abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < 2 * τ), abs_of_pos (heatKernel_three_pos hτ _)]
          have hb : bubble (i.insertNth s w) ≤ 1 := bubble_le_one (i.insertNth s w)
          have hzi : i.insertNth (α := fun _ : Fin 3 => ℝ) s w i = s :=
            i.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) s w
          rw [hzi]
          have h1s : bubble (i.insertNth s w) *
              (|x i - s| / (2 * τ) * heatKernel 3 τ (x - i.insertNth s w)) ≤
              1 * (|x i - s| / (2 * τ) * heatKernel 3 τ (x - i.insertNth s w)) :=
            mul_le_mul_of_nonneg_right hb
              (mul_nonneg (by positivity) (heatKernel_three_pos hτ _).le)
          have h2s : |x i - s| ≤ 1 + |x i - s| := by linarith
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2s (by positivity : 0 ≤ 1 / (2 * τ)))
            (heatKernel_three_pos hτ (x - i.insertNth s w)).le
          exact h1s.trans ((by ring : 1 * (|x i - s| / (2 * τ) *
              heatKernel 3 τ (x - i.insertNth s w)) =
            (1 / (2 * τ) * |x i - s|) * heatKernel 3 τ (x - i.insertNth s w)).trans_le
              (hm.trans_eq (by ring))))
    have hstep2 : (∫ y : Fin 3 → ℝ, bubbleGrad i y * d1k i y) =
        -(∫ y : Fin 3 → ℝ, dd2b i y * heatKernel 3 τ (x - y)) :=
      ibp_coord i (bubbleGrad i) (dd2b i) (fun y => heatKernel 3 τ (x - y)) (d1k i)
        ((hd1_int i).congr (.of_forall fun y => mul_comm _ _))
        ((hdd2_int i).congr (.of_forall fun y => mul_comm _ _))
        (fun y r => by
          have hd := hasDerivAt_bubbleGrad_update (Function.update y i r) i
          rw [Function.update_self] at hd
          refine (hd.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
          · simp only [Function.update_idem]
          · dsimp only [dd2b]; rw [Function.update_self])
        (hdk1 i)
        (fun w => by
          refine squeeze_zero_norm (fun s => ?_) (hgauss_decay i w)
          let hk0 : ℝ := heatKernel 3 τ (x - i.insertNth s w)
          have hkp : 0 < hk0 := heatKernel_three_pos hτ _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hkp]
          have h1 := mul_le_mul_of_nonneg_right (hbg_le i (i.insertNth s w)) hkp.le
          have h2 : (1 : ℝ) * hk0 ≤ (1 + |x i - s|) * hk0 :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (x i - s)]) hkp.le
          exact h1.trans h2)
    calc (∫ y : Fin 3 → ℝ, d2k i y * bubble y)
        = ∫ y : Fin 3 → ℝ, bubble y * d2k i y :=
            integral_congr_ae (.of_forall fun y => mul_comm _ _)
      _ = ∫ y : Fin 3 → ℝ, dd2b i y * heatKernel 3 τ (x - y) := by rw [hstep1, hstep2, neg_neg]
      _ = ∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * dd2b i y :=
            integral_congr_ae (.of_forall fun y => mul_comm _ _)
  have hlhs : (fun y : Fin 3 → ℝ =>
      ((∑ i : Fin 3, ((x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) *
        heatKernel 3 τ (x - y)) * bubble y) =
      fun y : Fin 3 → ℝ => ∑ i : Fin 3, d2k i y * bubble y := by
    ext y; simp only [d2k, Finset.sum_mul]
  rw [hlhs, integral_finsetSum _ (fun i _ => hd2_int i)]
  simp_rw [hibp_each]
  rw [← integral_finsetSum _ (fun i _ => hdd2_int i), ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [← Finset.mul_sum]
  have hlap : ∑ i : Fin 3, dd2b i y = -critNonlin 3 (bubble y) := by
    rw [← spatialLaplacian_bubble y]
    unfold spatialLaplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun s : ℝ => deriv (fun r : ℝ => bubble (Function.update y i r)) s) =
        fun s : ℝ => bubbleGrad i (Function.update y i s) :=
      funext fun s => (hasDerivAt_bubble_update y i s).deriv
    rw [h1, (hasDerivAt_bubbleGrad_update y i).deriv]
  rw [hlap, mul_neg]

/-- Exact 3D Gaussian heat-kernel Duhamel identity for the stationary Aubin–Talenti solution `W`. -/
private lemma bubble_duhamel (t : ℝ) (ht : 0 < t) (x : Fin 3 → ℝ) :
    Integrable (fun y : Fin 3 → ℝ => heatKernel 3 t (x - y) * bubble y) ∧
    (∀ s ∈ Ioo 0 t, Integrable
      (fun y : Fin 3 → ℝ => heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y))) ∧
    IntervalIntegrable
      (fun s : ℝ => ∫ y : Fin 3 → ℝ, heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y))
      volume 0 t ∧
    bubble x = (∫ y : Fin 3 → ℝ, heatKernel 3 t (x - y) * bubble y) +
      ∫ s in (0 : ℝ)..t,
        ∫ y : Fin 3 → ℝ, heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y) := by
  have hint_b : ∀ τ : ℝ, 0 < τ →
      Integrable (fun y : Fin 3 → ℝ => heatKernel 3 τ (x - y) * bubble y) := fun τ hτ =>
    integrable_conv_of_bdd hτ x (contDiff_bubble (k := 2)).continuous
      (fun y => by rw [abs_of_pos (bubble_pos y)]; exact bubble_le_one y)
  have hnc : Continuous (fun y : Fin 3 → ℝ => critNonlin 3 (bubble y)) := by
    have heq : (fun y : Fin 3 → ℝ => critNonlin 3 (bubble y)) =
        fun y => (q3 y) ^ (-(5 / 2 : ℝ)) := funext critNonlin_bubble
    rw [heq]
    exact (contDiff_q3 (k := 2)).continuous.rpow_const fun y => Or.inl (q3_pos y).ne'
  have hint_n : ∀ τ : ℝ, 0 < τ →
      Integrable (fun y : Fin 3 → ℝ => heatKernel 3 τ (x - y) * critNonlin 3 (bubble y)) :=
    fun τ hτ => integrable_conv_of_bdd hτ x hnc critNonlin_bubble_le_one
  let H : ℝ → ℝ := fun τ =>
    ∫ z : Fin 3 → ℝ, heatKernel 3 1 z * bubble (x - Real.sqrt τ • z)
  let N : ℝ → ℝ := fun τ =>
    ∫ z : Fin 3 → ℝ, heatKernel 3 1 z * critNonlin 3 (bubble (x - Real.sqrt τ • z))
  have hH0 : H 0 = bubble x := by
    simp only [H, Real.sqrt_zero, zero_smul, sub_zero, integral_mul_const,
      integral_heatKernel_three one_pos, one_mul]
  have hH_eq : ∀ τ : ℝ, 0 < τ →
      H τ = ∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * bubble y := fun τ hτ =>
    (heat_conv_rescale hτ x bubble).symm
  have hN_eq : ∀ τ : ℝ, 0 < τ →
      N τ = ∫ y : Fin 3 → ℝ, heatKernel 3 τ (x - y) * critNonlin 3 (bubble y) := fun τ hτ =>
    (heat_conv_rescale hτ x (fun y => critNonlin 3 (bubble y))).symm
  have hcont_conv : ∀ (f : (Fin 3 → ℝ) → ℝ), Continuous f → (∀ y, |f y| ≤ 1) →
      Continuous (fun τ : ℝ =>
        ∫ z : Fin 3 → ℝ, heatKernel 3 1 z * f (x - Real.sqrt τ • z)) :=
    fun f hfc hf1 =>
      MeasureTheory.continuous_of_dominated
        (fun τ => by
          have hk : Continuous (heatKernel 3 1) := by
            unfold heatKernel
            exact continuous_const.mul (Real.continuous_exp.comp
              ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg.div_const
                (4 * 1)))
          have hsh : Continuous (fun z : Fin 3 → ℝ => x - Real.sqrt τ • z) :=
            continuous_const.sub (continuous_id'.const_smul (Real.sqrt τ))
          exact (hk.mul (hfc.comp hsh)).aestronglyMeasurable)
        (fun _ => .of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_three_pos one_pos z)]
          exact (mul_le_mul_of_nonneg_left (hf1 _) (heatKernel_three_pos one_pos z).le).trans_eq
            (mul_one _))
        (integrable_heatKernel_three one_pos)
        (.of_forall fun z =>
          continuous_const.mul
            (hfc.comp (continuous_const.sub (Real.continuous_sqrt.smul continuous_const))))
  have hHc : Continuous H := hcont_conv bubble (contDiff_bubble (k := 2)).continuous
    (fun y => by rw [abs_of_pos (bubble_pos y)]; exact bubble_le_one y)
  have hNc : Continuous N := hcont_conv (fun y => critNonlin 3 (bubble y)) hnc
    critNonlin_bubble_le_one
  have hH_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt H (-N τ) τ := fun τ hτ => by
    have hτ0 : 0 < τ := hτ.1
    let bound : (Fin 3 → ℝ) → ℝ := fun y =>
      ((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
        Real.exp (-(∑ i : Fin 3, (x i - y i) ^ 2) / (16 * τ))
    have hbound_int : Integrable bound volume := by
      have hk4 := (integrable_heatKernel_three (by positivity : 0 < 4 * τ)).comp_sub_left x
      have hpos : (4 * Real.pi * (4 * τ)) ^ (-((3 : ℝ) / 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      refine (hk4.const_mul (((12 / τ) * (2 * Real.pi * τ) ^ (-((3 : ℝ) / 2))) *
        ((4 * Real.pi * (4 * τ)) ^ (-((3 : ℝ) / 2)))⁻¹)).congr (.of_forall fun y => ?_)
      dsimp only [bound, heatKernel, Pi.sub_apply]
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show 4 * (4 * τ) = 16 * τ by ring]
      field_simp [hpos]
    have hnhds : Ioo (τ / 2) (2 * τ) ∈ 𝓝 τ :=
      Ioo_mem_nhds (half_lt_self hτ0) (by linarith)
    have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y => heatKernel 3 s (x - y) * bubble y)
      (F' := fun s y => ((∑ i : Fin 3, ((x i - y i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s))) *
        heatKernel 3 s (x - y)) * bubble y)
      hnhds
      (Eventually.mono hnhds fun s hs => (hint_b s (by linarith)).aestronglyMeasurable)
      (hint_b τ hτ0)
      (by
        have hc : Continuous (fun y : Fin 3 → ℝ =>
            ((∑ i : Fin 3, ((x i - y i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) *
              heatKernel 3 τ (x - y)) * bubble y) := by
          unfold heatKernel
          exact ((continuous_finsetSum _ fun i _ =>
            (((continuous_const.sub (continuous_apply i)).pow 2).div_const (4 * τ ^ 2)).sub
              continuous_const).mul (continuous_const.mul (Real.continuous_exp.comp
                ((continuous_finsetSum _ fun i _ =>
                  (continuous_const.sub (continuous_apply i)).pow 2).neg.div_const (4 * τ))))).mul
            (contDiff_bubble (k := 2)).continuous
        exact hc.aestronglyMeasurable)
      (.of_forall fun y s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bubble_pos y)]
        exact (mul_le_mul_of_nonneg_left (bubble_le_one y) (abs_nonneg _)).trans
          ((mul_one _).trans_le (heatKernel_dom_bound hτ0 hs.1 hs.2 (x - y))))
      hbound_int
      (.of_forall fun y s hs =>
        (heatKernel_time_deriv (by linarith [hs.1] : 0 < s) (x - y)).mul_const (bubble y))).2
    have hev : (fun s : ℝ => ∫ y : Fin 3 → ℝ, heatKernel 3 s (x - y) * bubble y) =ᶠ[𝓝 τ] H := by
      filter_upwards [lt_mem_nhds hτ0] with s hs
      exact (hH_eq s hs).symm
    refine (hparam.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [heatKernel_ibp_bubble hτ0 x, hN_eq τ hτ0]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hHc.continuousOn
    hH_deriv (hNc.neg.intervalIntegrable 0 t)
  have hts_int : IntervalIntegrable
      (fun s : ℝ => ∫ y : Fin 3 → ℝ, heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y))
      volume 0 t := by
    have h1 : IntervalIntegrable (fun s : ℝ => N (t - s)) volume 0 t :=
      (hNc.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t
    refine (intervalIntegrable_congr_ae ?_).1 h1
    rw [Filter.EventuallyEq, uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t :=
      compl_mem_ae_iff.2 (by change volume ({t} : Set ℝ) = 0; simp)
    filter_upwards [hne] with s hst hs
    exact (hN_eq (t - s) (sub_pos.2 (lt_of_le_of_ne hs.2 hst)))
  have hts_eq : (∫ s in (0 : ℝ)..t,
      ∫ y : Fin 3 → ℝ, heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y)) =
      ∫ τ in (0 : ℝ)..t, N τ := by
    have hc : (∫ s in (0 : ℝ)..t,
        ∫ y : Fin 3 → ℝ, heatKernel 3 (t - s) (x - y) * critNonlin 3 (bubble y)) =
        ∫ s in (0 : ℝ)..t, N (t - s) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.le]
      have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t :=
        compl_mem_ae_iff.2 (by change volume ({t} : Set ℝ) = 0; simp)
      filter_upwards [hne] with s hst hs
      exact (hN_eq (t - s) (sub_pos.2 (lt_of_le_of_ne hs.2 hst))).symm
    rw [hc, intervalIntegral.integral_comp_sub_left N t, sub_self, sub_zero]
  refine ⟨hint_b t ht, fun s hs => hint_n (t - s) (sub_pos.2 hs.2), hts_int, ?_⟩
  rw [← hH_eq t ht, ← hH0, hts_eq]
  rw [intervalIntegral.integral_neg] at hftc
  linarith

private lemma global_solution_bubble :
    IsGlobalEnergyCriticalHeatSolution bubble (fun _t x => bubble x) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => contDiff_bubble, ?_,
    fun _ _ => memLp_bubble_crit, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_bubble (k := 2)).continuous.comp continuous_snd).continuousOn
  · intro t _ x
    rw [spatialLaplacian_bubble x, neg_add_cancel]
    exact hasDerivAt_const t (bubble x)
  · intro _ _
    have hz : (fun x : Fin 3 → ℝ => bubble x - bubble x) = 0 := funext fun _ => sub_self _
    simp only [hz, eLpNorm_zero]
    exact tendsto_const_nhds
  · intro t ht x
    exact bubble_duhamel t ht x
  · intro _ _
    exact memLp_top_of_bound (contDiff_bubble (k := 2)).continuous.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (bubble_pos x).le]; exact bubble_le_one x)
  · have hle : (eLpNorm bubble ⊤ volume).toReal ≤ 1 := by
      have hb : eLpNorm bubble ⊤ volume ≤ ENNReal.ofReal 1 := by
        rw [eLpNorm_exponent_top]
        exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x => by
          rw [Real.norm_of_nonneg (bubble_pos x).le]; exact bubble_le_one x)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
        (ENNReal.toReal_ofReal zero_le_one)
    have hexp : 0 < ((3 : ℕ) : ℝ) / (2 * critExp 3) := by
      rw [critExp_three]; norm_num
    have ht0 : Tendsto (fun t : ℝ => t ^ (((3 : ℕ) : ℝ) / (2 * critExp 3)) *
        (eLpNorm bubble ⊤ volume).toReal) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ (((3 : ℕ) : ℝ) / (2 * critExp 3))) :=
        Real.continuous_rpow_const hexp.le
      have h1 : Tendsto (fun t : ℝ => t ^ (((3 : ℕ) : ℝ) / (2 * critExp 3))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.zero_rpow hexp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using h1.mul_const (eLpNorm bubble ⊤ volume).toReal
    exact ht0

private lemma bubble_spacetime_lintegral_eq_top (t : ℝ) :
    (∫⁻ _s : ℝ in Ioi t, ∫⁻ x : Fin 3 → ℝ, ‖bubble x‖ₑ ^ spacetimeExp 3) = ⊤ := by
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Icc (0 : ℝ) 1
  have hQvol : volume Q = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  let c0 : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (-(5 : ℝ)))
  have hc0_pos : c0 ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos zero_lt_two _)).ne'
  have hinner : c0 ≤ ∫⁻ x : Fin 3 → ℝ, ‖bubble x‖ₑ ^ spacetimeExp 3 := by
    have hQle : (∫⁻ _x : Fin 3 → ℝ in Q, c0) ≤
        ∫⁻ x : Fin 3 → ℝ in Q, ‖bubble x‖ₑ ^ spacetimeExp 3 := by
      refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x hx => ?_
      rw [spacetimeExp_three]
      have hq_le : q3 x ≤ 2 := by
        unfold q3
        rw [Fin.sum_univ_three]
        have h0 := hx 0 trivial; have h1 := hx 1 trivial; have h2 := hx 2 trivial
        have s0 : (x 0) ^ 2 ≤ 1 := by nlinarith [h0.1, h0.2]
        have s1 : (x 1) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
        have s2 : (x 2) ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
        linarith
      have hble : (2 : ℝ) ^ (-(5 : ℝ)) ≤ (bubble x) ^ (10 : ℝ) := by
        rw [bubble_rpow, show -((10 : ℝ) / 2) = -(5 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (q3_pos x) hq_le (by norm_num)
      rw [Real.enorm_eq_ofReal (bubble_pos x).le,
        ENNReal.ofReal_rpow_of_pos (bubble_pos x)]
      exact ENNReal.ofReal_le_ofReal hble
    rw [lintegral_const, Measure.restrict_apply_univ, hQvol, mul_one] at hQle
    exact hQle.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hc_ne : (∫⁻ x : Fin 3 → ℝ, ‖bubble x‖ₑ ^ spacetimeExp 3) ≠ 0 :=
    fun h0 => hc0_pos (nonpos_iff_eq_zero.1 (hinner.trans_eq h0))
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, ENNReal.mul_top hc_ne]

end Mathoverflow480040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480040.main) := by
  intro hmain
  have hlt := hmain Mathoverflow480040.bubble (fun _ x => Mathoverflow480040.bubble x)
    Mathoverflow480040.memHomogeneousH1_bubble
    Mathoverflow480040.global_solution_bubble 1 zero_lt_one
  rw [Mathoverflow480040.bubble_spacetime_lintegral_eq_top 1] at hlt
  exact lt_irrefl ⊤ hlt
