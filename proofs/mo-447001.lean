import OMAStatements.S_mo_447001
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Disproof of MO 447001 via the 3-dimensional catenoid in ℝ⁴

We construct the complete, closed, connected, `C^∞` smoothly embedded 3-dimensional
catenoid `catM ⊂ ℝ⁴` (codimension `k = 1`, `n = 3`) via its exact minimal hypersurface
of revolution profile `t(u) = ∫₀ᵘ (2 √(cosh s))⁻¹ ds`, `r(u) = √(cosh u)`, and at the
waist point `p₀ = (1, 0, 0, 0) ∈ catM` exhibit three tangent two-dimensional affine
planes `P₁, P₂, P₃ ⊂ T_{p₀} catM` (none locally contained in `catM`):
1. `P₁ = {(1, x₁, x₂, 0)}`: `catM ∩ P₁ = {p₀}` is an isolated point, refuting
   `NonIsolatedProperty`.
2. `P₂ = {(1, x₁, 0, x₃)}`: `catM ∩ P₂` admits an explicit `C^∞` decomposition into 4
   arcs realizing the unit tangent cone `(0, ±√(2/3), 0, ±√(1/3))` whose inner product
   is `-1/3 ∉ {-1, 0, 1}`, so the 4 arcs meet at unequal angles, refuting
   `EqualAnglesProperty`.
3. `P₃ = {(1, √2 x₃, x₂, x₃)}`: `catM ∩ P₃` is a non-isolated tacnode with two
   branches `x₂ = ±√(cosh(u(x₃)) - 1 - 2 x₃²)` sharing the same tangent line at `p₀`
   (unit tangent cone `{±(0, √(2/3), 0, √(1/3))}`), which by compactness and the
   Intermediate Value Theorem admits no local decomposition into arcs with pairwise
   distinct unit initial velocities, refuting `DistinctTangentsProperty`.
-/

open Filter Topology

namespace OMA_Helpers

open OMA.S_mo_447001

/-! ### Part A: The 3D Catenoid Profile Function -/

noncomputable def catTIntegrand (s : ℝ) : ℝ :=
  (2 * Real.sqrt (Real.cosh s))⁻¹

lemma one_le_cosh' (s : ℝ) : 1 ≤ Real.cosh s := by
  rw [Real.cosh_eq]
  have h1 : 0 < Real.exp s := Real.exp_pos s
  rw [Real.exp_neg]
  have h3 : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
  have h5 : 2 ≤ Real.exp s + (Real.exp s)⁻¹ := by
    have : 0 ≤ (Real.exp s + (Real.exp s)⁻¹ - 2) * Real.exp s := by
      have heq : (Real.exp s + (Real.exp s)⁻¹ - 2) * Real.exp s = (Real.exp s - 1) ^ 2 := by
        field_simp [ne_of_gt h1]
        ring
      rw [heq]
      exact h3
    nlinarith
  linarith

lemma cosh_pos (s : ℝ) : 0 < Real.cosh s :=
  lt_of_lt_of_le zero_lt_one (one_le_cosh' s)

lemma one_lt_cosh_of_ne_zero {s : ℝ} (hs : s ≠ 0) : 1 < Real.cosh s := by
  have hsq : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := Real.cosh_sq' s
  have hsh : Real.sinh s ≠ 0 := by
    intro h
    rw [Real.sinh_eq] at h
    have h1 : Real.exp s = Real.exp (-s) := by linarith
    have h2 : s = -s := Real.exp_injective h1
    exact hs (by linarith)
  have hsh2 : 0 < Real.sinh s ^ 2 := sq_pos_of_ne_zero hsh
  have hc : 0 < Real.cosh s := cosh_pos s
  nlinarith

lemma cosh_sub_one_eq_two_sinh_sq (u : ℝ) :
    Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

lemma one_add_half_sq_lt_cosh {s : ℝ} (hs : s ≠ 0) :
    1 + s ^ 2 / 2 < Real.cosh s := by
  have hpos : ∀ t : ℝ, 0 < t → 1 + t ^ 2 / 2 < Real.cosh t := by
    intro t ht
    have hsinh_gt : ∀ x : ℝ, 0 < x → x < Real.sinh x := by
      intro x hx
      let f : ℝ → ℝ := fun r => Real.sinh r - r
      have hmono : StrictMonoOn f (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact (Real.continuous_sinh.sub continuous_id).continuousOn
        · intro r hr
          rw [interior_Ici] at hr
          have hd : HasDerivAt f (Real.cosh r - 1) r :=
            (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)
          rw [hd.deriv]
          linarith [one_lt_cosh_of_ne_zero (ne_of_gt hr)]
      have h0 : f 0 < f x := hmono Set.self_mem_Ici (le_of_lt hx) hx
      dsimp only [f] at h0
      rw [Real.sinh_zero] at h0
      linarith
    let g : ℝ → ℝ := fun r => Real.cosh r - 1 - r ^ 2 / 2
    have hmono : StrictMonoOn g (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact ((Real.continuous_cosh.sub continuous_const).sub
          ((continuous_pow 2).div_const 2)).continuousOn
      · intro r hr
        rw [interior_Ici] at hr
        have hd : HasDerivAt g (Real.sinh r - r) r := by
          have h1 : HasDerivAt (fun x => Real.cosh x - 1) (Real.sinh r) r :=
            (Real.hasDerivAt_cosh r).sub_const 1
          have h2 : HasDerivAt (fun x => x ^ 2 / 2) r r := by
            have := (hasDerivAt_pow 2 r).div_const 2
            simpa [show ((2 : ℕ) : ℝ) * r ^ (2 - 1) / 2 = r by ring] using this
          exact h1.sub h2
        rw [hd.deriv]
        linarith [hsinh_gt r hr]
    have h0 : g 0 < g t := hmono Set.self_mem_Ici (le_of_lt ht) ht
    dsimp only [g] at h0
    rw [Real.cosh_zero] at h0
    linarith
  rcases lt_or_gt_of_ne hs with hneg | hgt
  · have := hpos (-s) (neg_pos.mpr hneg)
    rw [Real.cosh_neg] at this
    nlinarith
  · exact hpos s hgt

lemma catTIntegrand_pos (s : ℝ) : 0 < catTIntegrand s := by
  unfold catTIntegrand
  have hc : 0 < Real.cosh s := cosh_pos s
  positivity

lemma catTIntegrand_lt_half {s : ℝ} (hs : s ≠ 0) : catTIntegrand s < 1 / 2 := by
  unfold catTIntegrand
  have h1 : 1 < Real.cosh s := one_lt_cosh_of_ne_zero hs
  have hsq : 1 < Real.sqrt (Real.cosh s) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1
  have h2 : (2 : ℝ) < 2 * Real.sqrt (Real.cosh s) := by linarith
  rw [one_div]
  exact inv_strictAnti₀ (by norm_num) h2

lemma catTIntegrand_contDiff : ContDiff ℝ (⊤ : ℕ∞) catTIntegrand := by
  unfold catTIntegrand
  have hcosh : ContDiff ℝ (⊤ : ℕ∞) Real.cosh := Real.contDiff_cosh
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun s => Real.sqrt (Real.cosh s)) :=
    hcosh.sqrt (fun s => ne_of_gt (cosh_pos s))
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun s => 2 * Real.sqrt (Real.cosh s)) :=
    contDiff_const.mul hsqrt
  exact hmul.inv (fun s => by
    have hc : 0 < Real.cosh s := cosh_pos s
    positivity)

noncomputable def catT (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, catTIntegrand s

lemma catT_zero : catT 0 = 0 := by
  simp [catT]

lemma hasDerivAt_catT (u : ℝ) : HasDerivAt catT (catTIntegrand u) u := by
  have hcont : Continuous catTIntegrand := catTIntegrand_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma nat_coe_le_top_withTop (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma catT_contDiff : ContDiff ℝ (⊤ : ℕ∞) catT := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    push_cast
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_catT u).continuousAt)
  | succ k _ =>
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_catT u).differentiableAt, fun hk => False.elim (by simp at hk), ?_⟩
    have hEq : deriv catT = catTIntegrand := funext (fun u => (hasDerivAt_catT u).deriv)
    rw [hEq]
    exact catTIntegrand_contDiff.of_le (nat_coe_le_top_withTop k)

lemma catT_strictMono : StrictMono catT := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_catT u).deriv]
  exact catTIntegrand_pos u

lemma catT_odd (u : ℝ) : catT (-u) = -catT u := by
  let f : ℝ → ℝ := fun r => catT (-r) + catT r
  have hf : ∀ r, HasDerivAt f 0 r := by
    intro r
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
    have h1 : HasDerivAt (fun x => catT (-x)) (catTIntegrand (-r) * (-1)) r :=
      (hasDerivAt_catT (-r)).comp r hneg
    have h2 : HasDerivAt catT (catTIntegrand r) r := hasDerivAt_catT r
    have h3 : catTIntegrand (-r) = catTIntegrand r := by
      simp [catTIntegrand, Real.cosh_neg]
    have hsum : HasDerivAt f (catTIntegrand (-r) * (-1) + catTIntegrand r) r := h1.add h2
    have hval : catTIntegrand (-r) * (-1) + catTIntegrand r = 0 := by rw [h3]; ring
    rwa [hval] at hsum
  have hconst : f u = f 0 := by
    apply is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
    intro r
    exact (hf r).deriv
  have h0 : f 0 = 0 := by simp [f, catT_zero]
  linarith [hconst, h0]

lemma catT_abs_lt_half {u : ℝ} (hu : u ≠ 0) : |catT u| < |u| / 2 := by
  have hpos : ∀ x : ℝ, 0 < x → catT x < x / 2 := by
    intro x hx
    let f : ℝ → ℝ := fun r => r / 2 - catT r
    have hmono : StrictMonoOn f (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact ((continuous_id.div_const 2).sub catT_contDiff.continuous).continuousOn
      · intro r hr
        rw [interior_Ici] at hr
        have hd : HasDerivAt f (1 / 2 - catTIntegrand r) r := by
          have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := by
            simpa using (hasDerivAt_id r).div_const 2
          exact h1.sub (hasDerivAt_catT r)
        rw [hd.deriv]
        linarith [catTIntegrand_lt_half (ne_of_gt hr)]
    have h0 : f 0 < f x := hmono Set.self_mem_Ici (le_of_lt hx) hx
    dsimp only [f] at h0
    rw [catT_zero] at h0
    linarith
  rcases lt_or_gt_of_ne hu with hneg | hgt
  · have hpos' := hpos (-u) (neg_pos.mpr hneg)
    have hct : catT u < 0 := by
      rw [← catT_zero]
      exact catT_strictMono hneg
    rw [abs_of_neg hct, abs_of_neg hneg]
    rw [← catT_odd u]
    exact hpos'
  · have hct : 0 < catT u := by
      rw [← catT_zero]
      exact catT_strictMono hgt
    rw [abs_of_pos hct, abs_of_pos hgt]
    exact hpos u hgt

lemma cosh_sub_one_sub_two_catT_sq_pos {u : ℝ} (hu : u ≠ 0) :
    0 < Real.cosh u - 1 - 2 * catT u ^ 2 := by
  have h1 : 1 + u ^ 2 / 2 < Real.cosh u := one_add_half_sq_lt_cosh hu
  have h2 : |catT u| < |u| / 2 := catT_abs_lt_half hu
  have h3 : catT u ^ 2 < u ^ 2 / 4 := by
    have hsq : |catT u| ^ 2 < (|u| / 2) ^ 2 := by
      nlinarith [abs_nonneg (catT u), abs_nonneg u]
    rw [sq_abs, div_pow, sq_abs] at hsq
    linarith
  linarith

def catTRange : Set ℝ := Set.range catT

lemma zero_mem_catTRange : (0 : ℝ) ∈ catTRange := ⟨0, catT_zero⟩

lemma isOpen_catTRange : IsOpen catTRange := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨u, rfl⟩
  have hlt1 : catT (u - 1) < catT u := catT_strictMono (by linarith)
  have hlt2 : catT u < catT (u + 1) := catT_strictMono (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2) ?_
  intro z hz
  have hmem : z ∈ Set.Icc (catT (u - 1)) (catT (u + 1)) := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hsub := intermediate_value_Icc (by linarith : u - 1 ≤ u + 1)
    catT_contDiff.continuous.continuousOn hmem
  rcases hsub with ⟨v, _, hv⟩
  exact ⟨v, hv⟩

noncomputable def catU (y : ℝ) : ℝ := Function.invFun catT y

lemma catU_catT (u : ℝ) : catU (catT u) = u :=
  Function.leftInverse_invFun catT_strictMono.injective u

lemma catT_catU {y : ℝ} (hy : y ∈ catTRange) : catT (catU y) = y :=
  Function.invFun_eq hy

lemma catU_zero : catU 0 = 0 := by
  have h := catU_catT 0
  rwa [catT_zero] at h

lemma continuousOn_catU : ContinuousOn catU catTRange := by
  intro y hy
  rcases hy with ⟨u, rfl⟩
  rw [ContinuousWithinAt, catU_catT]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlt1 : catT (u - ε / 2) < catT u := catT_strictMono (by linarith)
  have hlt2 : catT u < catT (u + ε / 2) := catT_strictMono (by linarith)
  let δ := min (catT u - catT (u - ε / 2)) (catT (u + ε / 2) - catT u)
  refine ⟨δ, lt_min (by linarith) (by linarith), ?_⟩
  intro z hz hdist
  have hlo : catT (u - ε / 2) < z := by
    have := (abs_lt.mp hdist).1
    have hδ : δ ≤ catT u - catT (u - ε / 2) := min_le_left _ _
    linarith
  have hhi : z < catT (u + ε / 2) := by
    have := (abs_lt.mp hdist).2
    have hδ : δ ≤ catT (u + ε / 2) - catT u := min_le_right _ _
    linarith
  have hz' : catT (catU z) = z := catT_catU hz
  have h1 : u - ε / 2 < catU z := catT_strictMono.lt_iff_lt.mp (by rwa [hz'])
  have h2 : catU z < u + ε / 2 := catT_strictMono.lt_iff_lt.mp (by rwa [hz'])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma hasDerivAt_catU {y : ℝ} (hy : y ∈ catTRange) :
    HasDerivAt catU (2 * Real.sqrt (Real.cosh (catU y))) y := by
  have hcont : ContinuousAt catU y :=
    continuousOn_catU.continuousAt (isOpen_catTRange.mem_nhds hy)
  have hdT : HasDerivAt catT (catTIntegrand (catU y)) (catU y) := hasDerivAt_catT (catU y)
  have hne : catTIntegrand (catU y) ≠ 0 := ne_of_gt (catTIntegrand_pos (catU y))
  have hinv : HasDerivAt catU (catTIntegrand (catU y))⁻¹ y := by
    apply HasDerivAt.of_local_left_inverse hcont hdT hne
    filter_upwards [isOpen_catTRange.mem_nhds hy] with z hz
    exact catT_catU hz
  simpa [catTIntegrand, inv_inv] using hinv

lemma contDiffOn_catU : ContDiffOn ℝ (⊤ : ℕ∞) catU catTRange := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    push_cast
    rw [contDiffOn_zero]
    exact continuousOn_catU
  | succ k ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_catTRange]
    refine ⟨fun y hy => (hasDerivAt_catU hy).differentiableAt.differentiableWithinAt,
      fun hk => False.elim (by simp at hk), ?_⟩
    have hEq : Set.EqOn (deriv catU) (fun y => 2 * Real.sqrt (Real.cosh (catU y))) catTRange :=
      fun y hy => (hasDerivAt_catU hy).deriv
    apply ContDiffOn.congr _ hEq
    have h1 : ContDiffOn ℝ (k : ℕ∞) (fun y => Real.cosh (catU y)) catTRange :=
      ((Real.contDiff_cosh (n := (⊤ : ℕ∞))).of_le (nat_coe_le_top_withTop k)).comp_contDiffOn ih
    have h2 : ContDiffOn ℝ (k : ℕ∞) (fun y => Real.sqrt (Real.cosh (catU y))) catTRange :=
      h1.sqrt (fun y _ => ne_of_gt (cosh_pos (catU y)))
    exact contDiffOn_const.mul h2

noncomputable def catG (y : ℝ) : ℝ := Real.cosh (catU y)

noncomputable def catG' (y : ℝ) : ℝ :=
  2 * Real.sinh (catU y) * Real.sqrt (Real.cosh (catU y))

lemma catG_zero : catG 0 = 1 := by
  simp [catG, catU_zero]

lemma catG'_zero : catG' 0 = 0 := by
  simp [catG', catU_zero]

lemma one_le_catG (y : ℝ) : 1 ≤ catG y := one_le_cosh' (catU y)

lemma contDiffOn_catG : ContDiffOn ℝ (⊤ : ℕ∞) catG catTRange :=
  Real.contDiff_cosh.comp_contDiffOn contDiffOn_catU

lemma hasDerivAt_catG {y : ℝ} (hy : y ∈ catTRange) :
    HasDerivAt catG (catG' y) y := by
  have h1 := (Real.hasDerivAt_cosh (catU y)).comp y (hasDerivAt_catU hy)
  have hval : Real.sinh (catU y) * (2 * Real.sqrt (Real.cosh (catU y))) = catG' y := by
    unfold catG'; ring
  rwa [hval] at h1

lemma hasDerivAt_catG' {y : ℝ} (hy : y ∈ catTRange) :
    HasDerivAt catG' (6 * Real.cosh (catU y) ^ 2 - 2) y := by
  have hu : HasDerivAt catU (2 * Real.sqrt (Real.cosh (catU y))) y := hasDerivAt_catU hy
  have hs : HasDerivAt (fun z => Real.sinh (catU z))
      (Real.cosh (catU y) * (2 * Real.sqrt (Real.cosh (catU y)))) y :=
    (Real.hasDerivAt_sinh (catU y)).comp y hu
  have hc : HasDerivAt (fun z => Real.cosh (catU z))
      (Real.sinh (catU y) * (2 * Real.sqrt (Real.cosh (catU y)))) y :=
    (Real.hasDerivAt_cosh (catU y)).comp y hu
  have hsq : HasDerivAt (fun z => Real.sqrt (Real.cosh (catU z)))
      ((Real.sinh (catU y) * (2 * Real.sqrt (Real.cosh (catU y)))) /
        (2 * Real.sqrt (Real.cosh (catU y)))) y :=
    hc.sqrt (ne_of_gt (cosh_pos (catU y)))
  have hmul : HasDerivAt catG'
      ((2 * (Real.cosh (catU y) * (2 * Real.sqrt (Real.cosh (catU y))))) *
          Real.sqrt (Real.cosh (catU y)) +
        (2 * Real.sinh (catU y)) *
          ((Real.sinh (catU y) * (2 * Real.sqrt (Real.cosh (catU y)))) /
            (2 * Real.sqrt (Real.cosh (catU y))))) y :=
    (hs.const_mul 2).mul hsq
  have hcp : 0 < Real.cosh (catU y) := cosh_pos (catU y)
  have hsq_ne : (2 * Real.sqrt (Real.cosh (catU y))) ≠ 0 := by positivity
  have hsq2 : Real.sqrt (Real.cosh (catU y)) * Real.sqrt (Real.cosh (catU y)) =
      Real.cosh (catU y) := Real.mul_self_sqrt (le_of_lt hcp)
  have hcsq : Real.cosh (catU y) ^ 2 = 1 + Real.sinh (catU y) ^ 2 := Real.cosh_sq' (catU y)
  have hval :
      (2 * (Real.cosh (catU y) * (2 * Real.sqrt (Real.cosh (catU y))))) *
          Real.sqrt (Real.cosh (catU y)) +
        (2 * Real.sinh (catU y)) *
          ((Real.sinh (catU y) * (2 * Real.sqrt (Real.cosh (catU y)))) /
            (2 * Real.sqrt (Real.cosh (catU y)))) =
        6 * Real.cosh (catU y) ^ 2 - 2 := by
    rw [mul_div_cancel_right₀ _ hsq_ne]
    nlinarith [hsq2, hcsq]
  rwa [hval] at hmul

/-! ### Part B: The 3D Catenoid in ℝ⁴ and Zero Mean Curvature -/

noncomputable abbrev e4 (i : Fin 4) : E 3 := EuclideanSpace.single i 1

noncomputable def mk4 (a b c d : ℝ) : E 3 :=
  a • e4 0 + b • e4 1 + c • e4 2 + d • e4 3

@[simp] lemma mk4_0 (a b c d : ℝ) : (mk4 a b c d) 0 = a := by
  simp [mk4, e4]

@[simp] lemma mk4_1 (a b c d : ℝ) : (mk4 a b c d) 1 = b := by
  simp [mk4, e4]

@[simp] lemma mk4_2 (a b c d : ℝ) : (mk4 a b c d) 2 = c := by
  simp [mk4, e4]

@[simp] lemma mk4_3 (a b c d : ℝ) : (mk4 a b c d) 3 = d := by
  simp [mk4, e4]

@[simp] lemma e4_0_0 : (e4 0) 0 = 1 := by simp [e4]
@[simp] lemma e4_0_1 : (e4 0) 1 = 0 := by simp [e4]
@[simp] lemma e4_0_2 : (e4 0) 2 = 0 := by simp [e4]
@[simp] lemma e4_0_3 : (e4 0) 3 = 0 := by simp [e4]
@[simp] lemma e4_1_0 : (e4 1) 0 = 0 := by simp [e4]
@[simp] lemma e4_1_1 : (e4 1) 1 = 1 := by simp [e4]
@[simp] lemma e4_1_2 : (e4 1) 2 = 0 := by simp [e4]
@[simp] lemma e4_1_3 : (e4 1) 3 = 0 := by simp [e4]
@[simp] lemma e4_2_0 : (e4 2) 0 = 0 := by simp [e4]
@[simp] lemma e4_2_1 : (e4 2) 1 = 0 := by simp [e4]
@[simp] lemma e4_2_2 : (e4 2) 2 = 1 := by simp [e4]
@[simp] lemma e4_2_3 : (e4 2) 3 = 0 := by simp [e4]
@[simp] lemma e4_3_0 : (e4 3) 0 = 0 := by simp [e4]
@[simp] lemma e4_3_1 : (e4 3) 1 = 0 := by simp [e4]
@[simp] lemma e4_3_2 : (e4 3) 2 = 0 := by simp [e4]
@[simp] lemma e4_3_3 : (e4 3) 3 = 1 := by simp [e4]

noncomputable def proj4 (i : Fin 4) : E 3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

@[simp] lemma proj4_apply (i : Fin 4) (x : E 3) : proj4 i x = x i := rfl

lemma inner_E3 (x y : E 3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_E3 (x : E 3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  have h := real_inner_self_eq_norm_sq x
  rw [inner_E3] at h
  linarith

lemma proj_hasFDerivAt (i : Fin 4) (x : E 3) :
    HasFDerivAt (fun y : E 3 => y i) (proj4 i) x :=
  (proj4 i).hasFDerivAt

lemma proj_contDiff (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun y : E 3 => y i) :=
  (proj4 i).contDiff

lemma norm_e4 (i : Fin 4) : ‖e4 i‖ = 1 := by
  simp [e4]

lemma inner_e4 (i j : Fin 4) : inner ℝ (e4 i) (e4 j) = if i = j then 1 else 0 := by
  rw [inner_E3]
  fin_cases i <;> fin_cases j <;> simp

lemma E3_eq_mk4 (x : E 3) : x = mk4 (x 0) (x 1) (x 2) (x 3) := by
  ext i
  fin_cases i <;> simp

lemma inner_grad_eq_fderiv {f : E 3 → ℝ} {x : E 3} (v : E 3) :
    inner ℝ (grad f x) v = fderiv ℝ f x v := by
  conv_rhs => rw [E3_eq_mk4 v]
  simp only [mk4, map_add, map_smul, smul_eq_mul]
  rw [inner_E3]
  simp only [grad, WithLp.ofLp_toLp]
  ring

def catUOpen : Set (E 3) :=
  {x : E 3 | (1 : ℝ) / 4 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧ x 3 ∈ catTRange}

noncomputable def catF (x : E 3) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - catG (x 3)

def catM : Set (E 3) :=
  {x : E 3 | x 3 ∈ catTRange ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = catG (x 3)}

lemma isOpen_catUOpen : IsOpen catUOpen := by
  have h1 : IsOpen {x : E 3 | (1 : ℝ) / 4 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2} := by
    apply isOpen_lt continuous_const
    exact (((proj_contDiff 0).continuous.pow 2).add
      ((proj_contDiff 1).continuous.pow 2)).add
      ((proj_contDiff 2).continuous.pow 2)
  have h2 : IsOpen {x : E 3 | x 3 ∈ catTRange} :=
    isOpen_catTRange.preimage (proj_contDiff 3).continuous
  exact h1.inter h2

lemma catM_subset_catUOpen : catM ⊆ catUOpen := by
  intro x hx
  refine ⟨?_, hx.1⟩
  rw [hx.2]
  linarith [one_le_catG (x 3)]

lemma catM_inter_catUOpen : catM ∩ catUOpen = {x ∈ catUOpen | catF x = 0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, catM, catUOpen, catF]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, by linarith⟩, ⟨h1, h2⟩⟩

lemma contDiffOn_catF : ContDiffOn ℝ (⊤ : ℕ∞) catF catUOpen := by
  unfold catF
  have h012 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) catUOpen :=
    ((((proj_contDiff 0).pow 2).add ((proj_contDiff 1).pow 2)).add
      ((proj_contDiff 2).pow 2)).contDiffOn
  have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E 3 => catG (x 3)) catUOpen :=
    contDiffOn_catG.comp (proj_contDiff 3).contDiffOn (fun x hx => hx.2)
  exact h012.sub h3

noncomputable def catGrad (x : E 3) : E 3 :=
  mk4 (2 * x 0) (2 * x 1) (2 * x 2) (-catG' (x 3))

lemma hasFDerivAt_proj_sq (i : Fin 4) (x : E 3) :
    HasFDerivAt (fun y : E 3 => y i ^ 2) ((2 * x i) • proj4 i) x := by
  have hm : HasFDerivAt (fun y : E 3 => y i * y i) (x i • proj4 i + x i • proj4 i) x :=
    (proj_hasFDerivAt i x).mul (proj_hasFDerivAt i x)
  have hEq : (fun y : E 3 => y i * y i) = (fun y : E 3 => y i ^ 2) := by
    ext y; ring
  rw [hEq] at hm
  refine HasFDerivAt.congr_fderiv hm ?_
  ext v
  simp [proj4_apply]
  ring

lemma hasFDerivAt_catF {x : E 3} (hx : x ∈ catUOpen) :
    HasFDerivAt catF
      ((2 * x 0) • proj4 0 + (2 * x 1) • proj4 1 +
        (2 * x 2) • proj4 2 - (catG' (x 3)) • proj4 3) x := by
  have h0 := hasFDerivAt_proj_sq 0 x
  have h1 := hasFDerivAt_proj_sq 1 x
  have h2 := hasFDerivAt_proj_sq 2 x
  have h3 : HasFDerivAt (catG ∘ fun y : E 3 => y 3) ((catG' (x 3)) • proj4 3) x :=
    (hasDerivAt_catG hx.2).comp_hasFDerivAt x (proj_hasFDerivAt 3 x)
  exact ((h0.add h1).add h2).sub h3

lemma grad_catF_eq {x : E 3} (hx : x ∈ catUOpen) : grad catF x = catGrad x := by
  have hfd := (hasFDerivAt_catF hx).fderiv
  ext i
  simp only [grad, WithLp.ofLp_toLp, hfd]
  fin_cases i <;> simp [catGrad]

lemma catGrad_ne_zero {x : E 3} (hx : x ∈ catUOpen) : catGrad x ≠ 0 := by
  intro h
  have hnsq : ‖catGrad x‖ ^ 2 = 0 := by simp [h]
  rw [norm_sq_E3] at hnsq
  simp only [catGrad, mk4_0, mk4_1, mk4_2, mk4_3] at hnsq
  have h1 : (1 : ℝ) / 4 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := hx.1
  nlinarith [sq_nonneg (catG' (x 3))]

lemma hasFDerivAt_catGrad {x : E 3} (hx : x ∈ catUOpen) :
    HasFDerivAt catGrad
      (((2 : ℝ) • proj4 0).smulRight (e4 0) +
        ((2 : ℝ) • proj4 1).smulRight (e4 1) +
        ((2 : ℝ) • proj4 2).smulRight (e4 2) +
        ((-(6 * Real.cosh (catU (x 3)) ^ 2 - 2)) • proj4 3).smulRight (e4 3)) x := by
  have h0 : HasFDerivAt (fun y : E 3 => (2 * y 0) • e4 0)
      (((2 : ℝ) • proj4 0).smulRight (e4 0)) x :=
    ((proj_hasFDerivAt 0 x).const_mul 2).smul_const (e4 0)
  have h1 : HasFDerivAt (fun y : E 3 => (2 * y 1) • e4 1)
      (((2 : ℝ) • proj4 1).smulRight (e4 1)) x :=
    ((proj_hasFDerivAt 1 x).const_mul 2).smul_const (e4 1)
  have h2 : HasFDerivAt (fun y : E 3 => (2 * y 2) • e4 2)
      (((2 : ℝ) • proj4 2).smulRight (e4 2)) x :=
    ((proj_hasFDerivAt 2 x).const_mul 2).smul_const (e4 2)
  have h3 : HasFDerivAt (fun y : E 3 => (-catG' (y 3)) • e4 3)
      (((-(6 * Real.cosh (catU (x 3)) ^ 2 - 2)) • proj4 3).smulRight (e4 3)) x := by
    have hd : HasDerivAt (fun z => -catG' z) (-(6 * Real.cosh (catU (x 3)) ^ 2 - 2)) (x 3) :=
      (hasDerivAt_catG' hx.2).neg
    exact (HasDerivAt.comp_hasFDerivAt x hd (proj_hasFDerivAt 3 x)).smul_const (e4 3)
  exact ((h0.add h1).add h2).add h3

lemma hasFDerivAt_unit_vec {g : E 3 → E 3} {L : E 3 →L[ℝ] E 3} {x : E 3}
    (hg : HasFDerivAt g L x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => ‖g y‖⁻¹ • g y)
      (‖g x‖⁻¹ • L + (-(‖g x‖ ^ 3)⁻¹ • ((innerSL ℝ (g x)).comp L)).smulRight (g x)) x := by
  have hnx : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
  have hsq : HasFDerivAt (fun y => ‖g y‖ ^ 2) ((2 : ℝ) • ((innerSL ℝ (g x)).comp L)) x := by
    have hi := hg.inner ℝ hg
    have hEq : (fun y => inner ℝ (g y) (g y)) = (fun y => ‖g y‖ ^ 2) := by
      ext y; exact real_inner_self_eq_norm_sq (g y)
    rw [hEq] at hi
    refine HasFDerivAt.congr_fderiv hi ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hnorm : HasFDerivAt (fun y => ‖g y‖) (‖g x‖⁻¹ • ((innerSL ℝ (g x)).comp L)) x := by
    have hsr := HasDerivAt.comp_hasFDerivAt x
      (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hnx))) hsq
    have hEq : ((fun t => Real.sqrt t) ∘ fun y => ‖g y‖ ^ 2) = (fun y => ‖g y‖) := by
      ext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [hEq] at hsr
    refine HasFDerivAt.congr_fderiv hsr ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Real.sqrt_sq (le_of_lt hnx), smul_eq_mul]
    field_simp [ne_of_gt hnx]
  have hinv : HasFDerivAt (fun y => ‖g y‖⁻¹)
      (-(‖g x‖ ^ 3)⁻¹ • ((innerSL ℝ (g x)).comp L)) x := by
    have hi := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv (ne_of_gt hnx)) hnorm
    have hEq : (Inv.inv ∘ fun y => ‖g y‖) = (fun y => ‖g y‖⁻¹) := rfl
    rw [hEq] at hi
    refine HasFDerivAt.congr_fderiv hi ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    field_simp [ne_of_gt hnx]
  exact hinv.smul hg

lemma divergence_unitNormal_catF {x : E 3} (hx : x ∈ catM) :
    divergence (unitNormal catF) x = 0 := by
  have hxU : x ∈ catUOpen := catM_subset_catUOpen hx
  have hev : unitNormal catF =ᶠ[𝓝 x] (fun y => ‖catGrad y‖⁻¹ • catGrad y) := by
    filter_upwards [isOpen_catUOpen.mem_nhds hxU] with y hy
    simp [unitNormal, grad_catF_eq hy]
  rw [divergence]
  have hfdeq : fderiv ℝ (unitNormal catF) x =
      fderiv ℝ (fun y => ‖catGrad y‖⁻¹ • catGrad y) x := hev.fderiv_eq
  simp_rw [hfdeq]
  set c3 : ℝ := -(6 * Real.cosh (catU (x 3)) ^ 2 - 2)
  set L : E 3 →L[ℝ] E 3 :=
    (((2 : ℝ) • proj4 0).smulRight (e4 0) +
      ((2 : ℝ) • proj4 1).smulRight (e4 1) +
      ((2 : ℝ) • proj4 2).smulRight (e4 2) +
      (c3 • proj4 3).smulRight (e4 3))
  have hfd := (hasFDerivAt_unit_vec (hasFDerivAt_catGrad hxU) (catGrad_ne_zero hxU)).fderiv
  rw [hfd]
  have hL0 : L (e4 0) = (2 : ℝ) • e4 0 := by ext j; fin_cases j <;> simp [L]
  have hL1 : L (e4 1) = (2 : ℝ) • e4 1 := by ext j; fin_cases j <;> simp [L]
  have hL2 : L (e4 2) = (2 : ℝ) • e4 2 := by ext j; fin_cases j <;> simp [L]
  have hL3 : L (e4 3) = c3 • e4 3 := by ext j; fin_cases j <;> simp [L]
  have hnx_pos : 0 < ‖catGrad x‖ := norm_pos_iff.mpr (catGrad_ne_zero hxU)
  have hM : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = Real.cosh (catU (x 3)) := hx.2
  have hcp : 0 < Real.cosh (catU (x 3)) := cosh_pos (catU (x 3))
  have hsq2 : Real.sqrt (Real.cosh (catU (x 3))) ^ 2 = Real.cosh (catU (x 3)) :=
    Real.sq_sqrt (le_of_lt hcp)
  have hcsq : Real.cosh (catU (x 3)) ^ 2 = 1 + Real.sinh (catU (x 3)) ^ 2 :=
    Real.cosh_sq' (catU (x 3))
  have hnsq : ‖catGrad x‖ ^ 2 = 4 * Real.cosh (catU (x 3)) ^ 3 := by
    rw [norm_sq_E3]
    simp only [catGrad, mk4_0, mk4_1, mk4_2, mk4_3]
    unfold catG'
    nlinarith [hM, hsq2, hcsq]
  have hterm : ∀ i : Fin 4, ∀ a : ℝ, L (e4 i) = a • e4 i →
      ((‖catGrad x‖⁻¹ • L +
        (-(‖catGrad x‖ ^ 3)⁻¹ • ((innerSL ℝ (catGrad x)).comp L)).smulRight (catGrad x))
        (e4 i)) i =
      ‖catGrad x‖⁻¹ * a - (‖catGrad x‖ ^ 3)⁻¹ * (a * (catGrad x i) ^ 2) := by
    intro i a hLi
    have hi1 : (e4 i) i = 1 := by fin_cases i <;> simp
    have hinner : inner ℝ (catGrad x) (e4 i) = catGrad x i := by
      rw [inner_E3]; fin_cases i <;> simp
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hLi, inner_smul_right, hinner, hi1]
    ring
  rw [Fin.sum_univ_four, hterm 0 2 hL0, hterm 1 2 hL1, hterm 2 2 hL2, hterm 3 c3 hL3]
  have h0 : catGrad x 0 = 2 * x 0 := mk4_0 _ _ _ _
  have h1 : catGrad x 1 = 2 * x 1 := mk4_1 _ _ _ _
  have h2 : catGrad x 2 = 2 * x 2 := mk4_2 _ _ _ _
  have h3 : catGrad x 3 = -catG' (x 3) := mk4_3 _ _ _ _
  rw [h0, h1, h2, h3]
  have hne : ‖catGrad x‖ ≠ 0 := ne_of_gt hnx_pos
  have hcomb :
      ‖catGrad x‖⁻¹ * 2 - (‖catGrad x‖ ^ 3)⁻¹ * (2 * (2 * x 0) ^ 2) +
        (‖catGrad x‖⁻¹ * 2 - (‖catGrad x‖ ^ 3)⁻¹ * (2 * (2 * x 1) ^ 2)) +
        (‖catGrad x‖⁻¹ * 2 - (‖catGrad x‖ ^ 3)⁻¹ * (2 * (2 * x 2) ^ 2)) +
        (‖catGrad x‖⁻¹ * c3 - (‖catGrad x‖ ^ 3)⁻¹ * (c3 * (-catG' (x 3)) ^ 2)) =
      (‖catGrad x‖ ^ 2 * (6 + c3) -
        (8 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + c3 * catG' (x 3) ^ 2)) / ‖catGrad x‖ ^ 3 := by
    field_simp [hne]
    ring
  rw [hcomb, hnsq, hM, div_eq_zero_iff]
  left
  dsimp only [c3]
  unfold catG'
  have hsh2 : Real.sinh (catU (x 3)) ^ 2 = Real.cosh (catU (x 3)) ^ 2 - 1 := by linarith [hcsq]
  have hGsq : (2 * Real.sinh (catU (x 3)) * Real.sqrt (Real.cosh (catU (x 3)))) ^ 2 =
      4 * (Real.cosh (catU (x 3)) ^ 2 - 1) * Real.cosh (catU (x 3)) := by
    rw [mul_pow, mul_pow, hsq2, hsh2]
    ring
  rw [hGsq]
  ring

lemma isClosed_catM : IsClosed catM := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hseq hlim
  have hlim0 : Tendsto (fun k => seq k 0) atTop (𝓝 (x 0)) :=
    (proj_contDiff 0).continuous.continuousAt.tendsto.comp hlim
  have hlim1 : Tendsto (fun k => seq k 1) atTop (𝓝 (x 1)) :=
    (proj_contDiff 1).continuous.continuousAt.tendsto.comp hlim
  have hlim2 : Tendsto (fun k => seq k 2) atTop (𝓝 (x 2)) :=
    (proj_contDiff 2).continuous.continuousAt.tendsto.comp hlim
  have hlim3 : Tendsto (fun k => seq k 3) atTop (𝓝 (x 3)) :=
    (proj_contDiff 3).continuous.continuousAt.tendsto.comp hlim
  have hrad : Tendsto (fun k => seq k 0 ^ 2 + seq k 1 ^ 2 + seq k 2 ^ 2) atTop
      (𝓝 (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) :=
    ((hlim0.pow 2).add (hlim1.pow 2)).add (hlim2.pow 2)
  let uSeq : ℕ → ℝ := fun k => catU (seq k 3)
  have hcosh_eq : ∀ k, Real.cosh (uSeq k) = seq k 0 ^ 2 + seq k 1 ^ 2 + seq k 2 ^ 2 :=
    fun k => (hseq k).2.symm
  have hcosh_lim : Tendsto (fun k => Real.cosh (uSeq k)) atTop
      (𝓝 (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    simpa only [hcosh_eq] using hrad
  have hbdd : ∃ B : ℝ, ∀ k, uSeq k ∈ Set.Icc (-B) B := by
    have hev : ∀ᶠ k in atTop, Real.cosh (uSeq k) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 :=
      hcosh_lim.eventually (gt_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨K, hK⟩
    let C := max (2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1))
      ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
        (fun k => |uSeq k|))
    refine ⟨C + 1, fun k => ?_⟩
    rw [Set.mem_Icc]
    by_cases hk : k ≤ K
    · have hle : |uSeq k| ≤ C := le_trans
        (Finset.le_sup' (f := fun j => |uSeq j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        (le_max_right _ _)
      have := abs_le.mp hle
      constructor <;> linarith
    · have hlt : Real.cosh (uSeq k) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 := hK k (by omega)
      have habs : |uSeq k| ≤ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1) := by
        by_cases hu : uSeq k = 0
        · rw [hu, abs_zero]; positivity
        · have hsq := one_add_half_sq_lt_cosh hu
          have h2 : uSeq k ^ 2 / 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 := by linarith
          nlinarith [sq_abs (uSeq k), abs_nonneg (uSeq k)]
      have hle : |uSeq k| ≤ C := le_trans habs (le_max_left _ _)
      have := abs_le.mp hle
      constructor <;> linarith
  rcases hbdd with ⟨B, hB⟩
  rcases isCompact_Icc.tendsto_subseq hB with ⟨u₀, _, φ, hφ, hφ_lim⟩
  have hx3 : x 3 = catT u₀ := by
    have h1 : Tendsto (fun k => catT (uSeq (φ k))) atTop (𝓝 (catT u₀)) :=
      catT_contDiff.continuous.continuousAt.tendsto.comp hφ_lim
    have h2 : (fun k => catT (uSeq (φ k))) = (fun k => seq (φ k) 3) := by
      ext k; exact catT_catU (hseq (φ k)).1
    rw [h2] at h1
    exact tendsto_nhds_unique (hlim3.comp hφ.tendsto_atTop) h1
  have hxrad : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = Real.cosh u₀ := by
    have h1 : Tendsto (fun k => Real.cosh (uSeq (φ k))) atTop (𝓝 (Real.cosh u₀)) :=
      Real.continuous_cosh.continuousAt.tendsto.comp hφ_lim
    exact tendsto_nhds_unique (hcosh_lim.comp hφ.tendsto_atTop) h1
  refine ⟨⟨u₀, hx3.symm⟩, ?_⟩
  rw [hxrad, catG, hx3, catU_catT]

lemma isConnected_catM : IsConnected catM := by
  let ψ : ℝ × ℝ × ℝ → E 3 := fun ⟨u, θ, φ⟩ =>
    mk4 (Real.sqrt (Real.cosh u) * Real.sin θ * Real.cos φ)
      (Real.sqrt (Real.cosh u) * Real.sin θ * Real.sin φ)
      (Real.sqrt (Real.cosh u) * Real.cos θ)
      (catT u)
  have hcont : Continuous ψ := by
    have hcu : Continuous (fun p : ℝ × ℝ × ℝ => Real.sqrt (Real.cosh p.1)) :=
      Real.continuous_sqrt.comp (Real.continuous_cosh.comp continuous_fst)
    have hsinθ : Continuous (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1) :=
      Real.continuous_sin.comp (continuous_fst.comp continuous_snd)
    have hcosθ : Continuous (fun p : ℝ × ℝ × ℝ => Real.cos p.2.1) :=
      Real.continuous_cos.comp (continuous_fst.comp continuous_snd)
    have hsinφ : Continuous (fun p : ℝ × ℝ × ℝ => Real.sin p.2.2) :=
      Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
    have hcosφ : Continuous (fun p : ℝ × ℝ × ℝ => Real.cos p.2.2) :=
      Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
    have ht : Continuous (fun p : ℝ × ℝ × ℝ => catT p.1) :=
      catT_contDiff.continuous.comp continuous_fst
    exact (((((hcu.mul hsinθ).mul hcosφ).smul continuous_const).add
      (((hcu.mul hsinθ).mul hsinφ).smul continuous_const)).add
      ((hcu.mul hcosθ).smul continuous_const)).add
      (ht.smul continuous_const)
  have hrange : Set.range ψ = catM := by
    ext x
    constructor
    · rintro ⟨⟨u, θ, φ⟩, rfl⟩
      refine ⟨⟨u, by simp [ψ]⟩, ?_⟩
      simp only [ψ, mk4_0, mk4_1, mk4_2, mk4_3, catG, catU_catT]
      have hsq : Real.sqrt (Real.cosh u) ^ 2 = Real.cosh u :=
        Real.sq_sqrt (le_of_lt (cosh_pos u))
      have h1 := Real.sin_sq_add_cos_sq φ
      have h2 := Real.sin_sq_add_cos_sq θ
      have hstep1 :
          (Real.sqrt (Real.cosh u) * Real.sin θ * Real.cos φ) ^ 2 +
            (Real.sqrt (Real.cosh u) * Real.sin θ * Real.sin φ) ^ 2 =
          (Real.sqrt (Real.cosh u) * Real.sin θ) ^ 2 := by
        calc _ = (Real.sqrt (Real.cosh u) * Real.sin θ) ^ 2 *
                (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = (Real.sqrt (Real.cosh u) * Real.sin θ) ^ 2 := by rw [h1, mul_one]
      rw [hstep1]
      calc (Real.sqrt (Real.cosh u) * Real.sin θ) ^ 2 +
              (Real.sqrt (Real.cosh u) * Real.cos θ) ^ 2
          = Real.sqrt (Real.cosh u) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = Real.cosh u := by rw [h2, mul_one, hsq]
    · intro hx
      let u := catU (x 3)
      have hu : catT u = x 3 := catT_catU hx.1
      let r := Real.sqrt (Real.cosh u)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (cosh_pos u)
      have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt (cosh_pos u))]
        exact hx.2.symm
      have hcos_le : -1 ≤ x 2 / r ∧ x 2 / r ≤ 1 := by
        have h2 : x 2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have h3 : |x 2| ≤ r := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
        have h4 := abs_le.mp h3
        constructor
        · rw [le_div_iff₀ hr_pos]; linarith
        · rw [div_le_iff₀ hr_pos]; linarith
      let θ := Real.arccos (x 2 / r)
      have hcosθ : Real.cos θ = x 2 / r := Real.cos_arccos hcos_le.1 hcos_le.2
      have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hrc : r * Real.cos θ = x 2 := by rw [hcosθ]; field_simp [ne_of_gt hr_pos]
      have hsinθ_sq : (r * Real.sin θ) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        have hsum : (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := by
          calc _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
            _ = r ^ 2 := by rw [hsc, mul_one]
        rw [hrc] at hsum
        linarith [hr2, hsum]
      by_cases hρ : r * Real.sin θ = 0
      · have hx0 : x 0 = 0 := by nlinarith [hsinθ_sq, sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [hsinθ_sq, sq_nonneg (x 0), sq_nonneg (x 1)]
        refine ⟨⟨u, θ, 0⟩, ?_⟩
        ext i
        fin_cases i
        · change (ψ ⟨u, θ, 0⟩) 0 = x 0
          simp only [ψ, mk4_0, hx0, Real.cos_zero, mul_one]; exact hρ
        · change (ψ ⟨u, θ, 0⟩) 1 = x 1
          simp only [ψ, mk4_1, hx1, Real.sin_zero, mul_zero]
        · change (ψ ⟨u, θ, 0⟩) 2 = x 2
          simp only [ψ, mk4_2]; exact hrc
        · change (ψ ⟨u, θ, 0⟩) 3 = x 3
          simp only [ψ, mk4_3]; exact hu
      · have hρ_pos : 0 < r * Real.sin θ :=
          lt_of_le_of_ne (mul_nonneg (le_of_lt hr_pos) hsinθ_nn) (Ne.symm hρ)
        let ρ := r * Real.sin θ
        have hφ_le : -1 ≤ x 0 / ρ ∧ x 0 / ρ ≤ 1 := by
          have h1 : x 0 ^ 2 ≤ ρ ^ 2 := by nlinarith [hsinθ_sq, sq_nonneg (x 1)]
          have h2 : |x 0| ≤ ρ := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
          have h3 := abs_le.mp h2
          constructor
          · rw [le_div_iff₀ hρ_pos]; linarith
          · rw [div_le_iff₀ hρ_pos]; linarith
        let φ₀ := Real.arccos (x 0 / ρ)
        let φ := if 0 ≤ x 1 then φ₀ else -φ₀
        have hcosφ : Real.cos φ = x 0 / ρ := by
          dsimp only [φ]
          split_ifs
          · exact Real.cos_arccos hφ_le.1 hφ_le.2
          · rw [Real.cos_neg]; exact Real.cos_arccos hφ_le.1 hφ_le.2
        have hρc : ρ * Real.cos φ = x 0 := by
          rw [hcosφ]; exact mul_div_cancel₀ _ (ne_of_gt hρ_pos)
        have hsinφ_sq : (ρ * Real.sin φ) ^ 2 = x 1 ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq φ
          have hsum : (ρ * Real.sin φ) ^ 2 + (ρ * Real.cos φ) ^ 2 = ρ ^ 2 := by
            calc _ = ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
              _ = ρ ^ 2 := by rw [hsc, mul_one]
          rw [hρc] at hsum
          linarith [hsinθ_sq, hsum]
        have hsinφ₀_nn : 0 ≤ Real.sin φ₀ := Real.sin_nonneg_of_mem_Icc
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hsinφ : ρ * Real.sin φ = x 1 := by
          dsimp only [φ]
          split_ifs with h1
          · have hnn : 0 ≤ ρ * Real.sin φ₀ := mul_nonneg (le_of_lt hρ_pos) hsinφ₀_nn
            have hsq : (ρ * Real.sin φ₀) ^ 2 = x 1 ^ 2 := by simpa [φ, h1] using hsinφ_sq
            nlinarith
          · push Not at h1
            rw [Real.sin_neg]
            have hnp : ρ * (-Real.sin φ₀) ≤ 0 := by nlinarith [hρ_pos, hsinφ₀_nn]
            have hsq : (ρ * (-Real.sin φ₀)) ^ 2 = x 1 ^ 2 := by
              have hnot : ¬ (0 ≤ x 1) := not_le.mpr h1
              simpa [φ, hnot, Real.sin_neg] using hsinφ_sq
            nlinarith
        refine ⟨⟨u, θ, φ⟩, ?_⟩
        ext i
        fin_cases i
        · change (ψ ⟨u, θ, φ⟩) 0 = x 0
          simp only [ψ, mk4_0]; exact hρc
        · change (ψ ⟨u, θ, φ⟩) 1 = x 1
          simp only [ψ, mk4_1]; exact hsinφ
        · change (ψ ⟨u, θ, φ⟩) 2 = x 2
          simp only [ψ, mk4_2]; exact hrc
        · change (ψ ⟨u, θ, φ⟩) 3 = x 3
          simp only [ψ, mk4_3]; exact hu
  rw [← hrange, ← Set.image_univ]
  exact isConnected_univ.image ψ hcont.continuousOn

lemma isSmoothMinimalHypersurface_catM : IsSmoothMinimalHypersurface catM := by
  refine ⟨isClosed_catM, isConnected_catM, ?_⟩
  intro p hp
  refine ⟨catUOpen, catF, catM_subset_catUOpen hp, ?_, ?_⟩
  · refine ⟨isOpen_catUOpen, contDiffOn_catF, ?_, catM_inter_catUOpen⟩
    intro x hx
    rw [grad_catF_eq hx]
    exact catGrad_ne_zero hx
  · intro x hx
    exact divergence_unitNormal_catF hx.1

/-! ### Part C: Basepoint `p₀ = (1, 0, 0, 0)` and Tangent Plane Criterion -/

noncomputable abbrev p₀ : E 3 := e4 0

lemma p₀_mem_catM : p₀ ∈ catM := by
  refine ⟨zero_mem_catTRange, ?_⟩
  simp [p₀, catG_zero]

lemma finrank_span_pair_of_orthog {u v : E 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (horth : inner ℝ u v = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (E 3))) = 2 := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    fin_cases i
    · change a 0 = 0
      have h0 : inner ℝ u (a 0 • u + a 1 • v) = 0 := by rw [ha, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth,
        real_inner_self_eq_norm_sq] at h0
      have hnu : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      nlinarith
    · change a 1 = 0
      have h0 : inner ℝ v (a 0 • u + a 1 • v) = 0 := by rw [ha, inner_zero_right]
      have horth' : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth',
        real_inner_self_eq_norm_sq] at h0
      have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      nlinarith
  have hrange : Set.range ![u, v] = ({u, v} : Set (E 3)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

lemma inner_grad_p₀_eq_zero {U : Set (E 3)} {f : E 3 → ℝ}
    (hpU : p₀ ∈ U) (hreg : IsRegularDefiningFn catM U f)
    {v : E 3} (hv0 : v 0 = 0) :
    inner ℝ (grad f p₀) v = 0 := by
  let g0 : ℝ → ℝ := fun s => Real.sqrt (catG (s * v 3) - s ^ 2 * (v 1 ^ 2 + v 2 ^ 2))
  let γ : ℝ → E 3 := fun s => mk4 (g0 s) (s * v 1) (s * v 2) (s * v 3)
  have hγ0 : γ 0 = p₀ := by
    ext i; fin_cases i <;> simp [γ, g0, p₀, catG_zero]
  have hg0_deriv : HasDerivAt g0 0 0 := by
    have h1 : HasDerivAt (fun s => catG (s * v 3)) 0 0 := by
      have hm : HasDerivAt (fun s : ℝ => s * v 3) (v 3) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v 3)
      have hc : HasDerivAt (fun s => catG (s * v 3)) (catG' ((0 : ℝ) * v 3) * v 3) 0 :=
        (hasDerivAt_catG (by simpa using zero_mem_catTRange)).comp (0 : ℝ) hm
      have hval : catG' ((0 : ℝ) * v 3) * v 3 = 0 := by simp [catG'_zero]
      rwa [hval] at hc
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) 0 0 := by
      have hd := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (v 1 ^ 2 + v 2 ^ 2)
      have hval : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * (v 1 ^ 2 + v 2 ^ 2) = 0 := by norm_num
      rwa [hval] at hd
    have hsub : HasDerivAt (fun s => catG (s * v 3) - s ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) 0 0 := by
      have hd := h1.sub h2
      have hval : (0 : ℝ) - 0 = 0 := sub_self 0
      rwa [hval] at hd
    have hval : catG ((0 : ℝ) * v 3) - (0 : ℝ) ^ 2 * (v 1 ^ 2 + v 2 ^ 2) = 1 := by
      simp [catG_zero]
    have hsq := hsub.sqrt (by rw [hval]; norm_num)
    have h0' :
        (0 : ℝ) / (2 * Real.sqrt (catG ((0 : ℝ) * v 3) - (0 : ℝ) ^ 2 * (v 1 ^ 2 + v 2 ^ 2))) =
          0 := by
      simp
    rwa [h0'] at hsq
  have hγ_deriv : HasDerivAt γ v 0 := by
    have h0 := hg0_deriv.smul_const (e4 0)
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).smul_const (e4 1)
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).smul_const (e4 2)
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)).smul_const (e4 3)
    have hsum := ((h0.add h1).add h2).add h3
    have hveq : (0 : ℝ) • e4 0 + (1 * v 1) • e4 1 + (1 * v 2) • e4 2 + (1 * v 3) • e4 3 = v := by
      conv_rhs => rw [E3_eq_mk4 v, hv0]
      simp [mk4]
    rwa [hveq] at hsum
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ catM ∩ U := by
    have hcontγ : ContinuousAt γ 0 := hγ_deriv.continuousAt
    have hU : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ U :=
      hcontγ.eventually (by rw [hγ0]; exact hreg.1.mem_nhds hpU)
    have hT : ∀ᶠ s in 𝓝 (0 : ℝ), s * v 3 ∈ catTRange :=
      (continuous_id.mul continuous_const).continuousAt.eventually
        (by simpa using isOpen_catTRange.mem_nhds zero_mem_catTRange)
    have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ catG (s * v 3) - s ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by
      have htend : Tendsto (fun s : ℝ => s ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => s ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) :=
          (continuous_pow 2).mul continuous_const
        simpa using hc.continuousAt (x := (0 : ℝ)).tendsto
      filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with s hs
      linarith [one_le_catG (s * v 3)]
    filter_upwards [hU, hT, hpos] with s hsU hsT hspos
    refine ⟨⟨?_, ?_⟩, hsU⟩
    · simpa [γ] using hsT
    · simp only [γ, mk4_0, mk4_1, mk4_2, mk4_3, g0, Real.sq_sqrt hspos]
      ring
  have hfγ_zero : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hmem] with s hs
    have hEq := hreg.2.2.2
    have : γ s ∈ {x ∈ U | f x = 0} := hEq ▸ hs
    exact this.2
  have hf_diff : DifferentiableAt ℝ f p₀ :=
    (hreg.2.1.differentiableOn (WithTop.coe_ne_zero.mpr (by simp))).differentiableAt
      (hreg.1.mem_nhds hpU)
  have hfd : HasFDerivAt f (fderiv ℝ f p₀) (γ 0) := by
    rw [hγ0]; exact hf_diff.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f p₀ v) 0 := hfd.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hzero : HasDerivAt (f ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfγ_zero
  rw [inner_grad_eq_fderiv]
  exact hcomp.unique hzero

lemma isTangentTwoPlane_of_orthog {u v : E 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (horth : inner ℝ u v = 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    IsTangentTwoPlane catM p₀ (AffineSubspace.mk' p₀ (Submodule.span ℝ {u, v})) := by
  refine ⟨p₀_mem_catM, AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_pair_of_orthog hu hv horth
  · intro U f hpU hreg w hw
    rw [AffineSubspace.direction_mk'] at hw
    have hw0 : w 0 = 0 := by
      have hsub : Submodule.span ℝ ({u, v} : Set (E 3)) ≤
          LinearMap.ker (proj4 0).toLinearMap := by
        rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact hu0
        · exact hv0
      exact hsub hw
    exact inner_grad_p₀_eq_zero hpU hreg hw0

/-! ### Part D: Refuting `NonIsolatedProperty` via `P₁` -/

noncomputable def P₁ : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' p₀ (Submodule.span ℝ {e4 1, e4 2})

lemma mem_P₁_iff (x : E 3) : x ∈ (P₁ : Set (E 3)) ↔ x 0 = 1 ∧ x 3 = 0 := by
  change x ∈ P₁ ↔ _
  rw [P₁, AffineSubspace.mem_mk']
  constructor
  · intro hx
    have hsub : Submodule.span ℝ ({e4 1, e4 2} : Set (E 3)) ≤
        LinearMap.ker (proj4 0).toLinearMap ⊓
        LinearMap.ker (proj4 3).toLinearMap := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> simp
    have hmem := hsub hx
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      proj4_apply, vsub_eq_sub, PiLp.sub_apply, p₀, e4_0_0, e4_0_3] at hmem
    constructor <;> linarith [hmem.1, hmem.2]
  · rintro ⟨h0, h3⟩
    have hEq : x -ᵥ p₀ = x 1 • e4 1 + x 2 • e4 2 := by
      rw [vsub_eq_sub]
      ext i
      fin_cases i <;> simp [p₀, h0, h3]
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma not_nonIsolatedProperty : ¬ NonIsolatedProperty := by
  intro hP1
  have htan : IsTangentTwoPlane catM p₀ P₁ :=
    isTangentTwoPlane_of_orthog
      (by intro h; have := norm_e4 1; rw [h, norm_zero] at this; norm_num at this)
      (by intro h; have := norm_e4 2; rw [h, norm_zero] at this; norm_num at this)
      (by simp [inner_e4]) (by simp) (by simp)
  have hnotloc : ¬ LocallyContains catM p₀ P₁ := by
    rintro ⟨r, hr, hsub⟩
    let q : E 3 := p₀ + (r / 2) • e4 1
    have hq_ball : q ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - p₀ = (r / 2) • e4 1 := by simp [q]
      rw [this, norm_smul, norm_e4, Real.norm_of_nonneg (by linarith)]
      linarith
    have hq_P1 : q ∈ (P₁ : Set (E 3)) := by
      rw [mem_P₁_iff]; simp [q, p₀]
    have hq_M : q ∈ catM := hsub ⟨hq_ball, hq_P1⟩
    have hEq := hq_M.2
    simp [q, p₀, catG_zero] at hEq
    nlinarith
  have hni := hP1 3 (by norm_num) catM isSmoothMinimalHypersurface_catM p₀ P₁ htan hnotloc
  rcases hni 1 zero_lt_one with ⟨q, ⟨hqM, hqP⟩, hqne, _⟩
  rw [mem_P₁_iff] at hqP
  have hEq := hqM.2
  rw [hqP.1, hqP.2, catG_zero] at hEq
  have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  apply hqne
  ext i
  fin_cases i <;> simp [p₀, hqP.1, hq1, hq2, hqP.2]

/-! ### Part E: Refuting `EqualAnglesProperty` via `P₂` -/

noncomputable def P₂ : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' p₀ (Submodule.span ℝ {e4 1, e4 3})

lemma mem_P₂_iff (x : E 3) : x ∈ (P₂ : Set (E 3)) ↔ x 0 = 1 ∧ x 2 = 0 := by
  change x ∈ P₂ ↔ _
  rw [P₂, AffineSubspace.mem_mk']
  constructor
  · intro hx
    have hsub : Submodule.span ℝ ({e4 1, e4 3} : Set (E 3)) ≤
        LinearMap.ker (proj4 0).toLinearMap ⊓
        LinearMap.ker (proj4 2).toLinearMap := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> simp
    have hmem := hsub hx
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      proj4_apply, vsub_eq_sub, PiLp.sub_apply, p₀, e4_0_0, e4_0_2] at hmem
    constructor <;> linarith [hmem.1, hmem.2]
  · rintro ⟨h0, h2⟩
    have hEq : x -ᵥ p₀ = x 1 • e4 1 + x 3 • e4 3 := by
      rw [vsub_eq_sub]
      ext i
      fin_cases i <;> simp [p₀, h0, h2]
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

def sgn1 : Fin 4 → ℝ := ![1, -1, -1, 1]
def sgn3 : Fin 4 → ℝ := ![1, 1, -1, -1]

lemma sgn1_sq (i : Fin 4) : sgn1 i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sgn1]

lemma sgn3_sq (i : Fin 4) : sgn3 i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sgn3]

lemma sgn3_ne_zero (i : Fin 4) : sgn3 i ≠ 0 := by
  fin_cases i <;> norm_num [sgn3]

noncomputable def γ₂ (i : Fin 4) (s : ℝ) : E 3 :=
  mk4 1 (sgn1 i * Real.sqrt 2 * Real.sinh (s / Real.sqrt 3)) 0
    (catT (sgn3 i * (2 / Real.sqrt 3) * s))

noncomputable def w₂ (i : Fin 4) : E 3 :=
  mk4 0 (sgn1 i * Real.sqrt (2 / 3)) 0 (sgn3 i * Real.sqrt (1 / 3))

lemma hasDerivAt_γ₂ (i : Fin 4) : HasDerivAt (γ₂ i) (w₂ i) 0 := by
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ) • e4 0) 0 0 := hasDerivAt_const 0 _
  have h1 : HasDerivAt (fun s : ℝ => (sgn1 i * Real.sqrt 2 * Real.sinh (s / Real.sqrt 3)) • e4 1)
      ((sgn1 i * Real.sqrt (2 / 3)) • e4 1) 0 := by
    have hd1 : HasDerivAt (fun s : ℝ => s / Real.sqrt 3) (1 / Real.sqrt 3) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt 3)
    have hd2 : HasDerivAt (fun s : ℝ => Real.sinh (s / Real.sqrt 3))
        (Real.cosh (0 / Real.sqrt 3) * (1 / Real.sqrt 3)) 0 :=
      (Real.hasDerivAt_sinh _).comp (0 : ℝ) hd1
    have hd3 := hd2.const_mul (sgn1 i * Real.sqrt 2)
    have hval : sgn1 i * Real.sqrt 2 * (Real.cosh (0 / Real.sqrt 3) * (1 / Real.sqrt 3)) =
        sgn1 i * Real.sqrt (2 / 3) := by
      simp only [zero_div, Real.cosh_zero, one_mul]
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hval] at hd3
    exact hd3.smul_const (e4 1)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ) • e4 2) 0 0 := hasDerivAt_const 0 _
  have h3 : HasDerivAt (fun s : ℝ => (catT (sgn3 i * (2 / Real.sqrt 3) * s)) • e4 3)
      ((sgn3 i * Real.sqrt (1 / 3)) • e4 3) 0 := by
    have hd1 : HasDerivAt (fun s : ℝ => sgn3 i * (2 / Real.sqrt 3) * s)
        (sgn3 i * (2 / Real.sqrt 3)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (sgn3 i * (2 / Real.sqrt 3))
    have hd2 : HasDerivAt (fun s => catT (sgn3 i * (2 / Real.sqrt 3) * s))
        (catTIntegrand (sgn3 i * (2 / Real.sqrt 3) * 0) * (sgn3 i * (2 / Real.sqrt 3))) 0 :=
      (hasDerivAt_catT _).comp (0 : ℝ) hd1
    have hval : catTIntegrand (sgn3 i * (2 / Real.sqrt 3) * 0) * (sgn3 i * (2 / Real.sqrt 3)) =
        sgn3 i * Real.sqrt (1 / 3) := by
      simp only [mul_zero, catTIntegrand, Real.cosh_zero, Real.sqrt_one, mul_one]
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      ring
    rw [hval] at hd2
    exact hd2.smul_const (e4 3)
  have hsum := ((h0.add h1).add h2).add h3
  have hveq : (0 : E 3) + (sgn1 i * Real.sqrt (2 / 3)) • e4 1 + 0 +
      (sgn3 i * Real.sqrt (1 / 3)) • e4 3 = w₂ i := by simp [w₂, mk4]
  rwa [hveq] at hsum

lemma norm_w₂ (i : Fin 4) : ‖w₂ i‖ = 1 := by
  have hsq : ‖w₂ i‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    simp only [w₂, mk4_0, mk4_1, mk4_2, mk4_3, zero_pow two_ne_zero, zero_add, add_zero]
    rw [mul_pow, mul_pow, sgn1_sq, sgn3_sq, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (w₂ i)]

lemma contDiff_γ₂ (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (γ₂ i) := by
  unfold γ₂ mk4
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ =>
      sgn1 i * Real.sqrt 2 * Real.sinh (s / Real.sqrt 3)) :=
    contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_id.div_const _))
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => catT (sgn3 i * (2 / Real.sqrt 3) * s)) :=
    catT_contDiff.comp (contDiff_const.mul contDiff_id)
  exact (((contDiff_const.add (h1.smul contDiff_const)).add contDiff_const).add
    (h3.smul contDiff_const))

lemma hasDerivWithinAt_Ici_tendsto_slope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → F} {w : F} (hd : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (γ t - γ 0)) (𝓝[>] 0) (𝓝 w) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hset] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope_def_module]

lemma unitTangentCone_of_hasDerivWithinAt {S : Set (E 3)} {p w : E 3} {γ : ℝ → E 3} {δ : ℝ}
    (hδ : 0 < δ) (hγ0 : γ 0 = p)
    (hγmem : ∀ t ∈ Set.Ioc 0 δ, γ t ∈ S ∧ γ t ≠ p)
    (hd : HasDerivWithinAt γ w (Set.Ici 0) 0) (hw : ‖w‖ = 1) :
    w ∈ unitTangentCone S p := by
  have ht0 : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun k => div_pos hδ (by positivity))⟩
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨hw, fun k => γ (δ / ((k : ℝ) + 1)), ?_, ?_, ?_⟩
  · intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : δ / ((k : ℝ) + 1) ≤ δ :=
      div_le_self (le_of_lt hδ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hγmem _ ⟨div_pos hδ hk, hle⟩
  · have hcont : Tendsto γ (𝓝[≥] 0) (𝓝 p) := by
      have h := hd.continuousWithinAt
      rw [ContinuousWithinAt, hγ0] at h
      exact h
    have hcont' : Tendsto γ (𝓝[>] 0) (𝓝 p) :=
      hcont.mono_left (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    exact hcont'.comp ht0
  · have hsl : Tendsto (fun t : ℝ => t⁻¹ • (γ t - p)) (𝓝[>] 0) (𝓝 w) := by
      have h1 := hasDerivWithinAt_Ici_tendsto_slope hd
      rwa [hγ0] at h1
    have hseq : Tendsto (fun k : ℕ => (δ / ((k : ℝ) + 1))⁻¹ • (γ (δ / ((k : ℝ) + 1)) - p))
        atTop (𝓝 w) := hsl.comp ht0
    have hnorm : Tendsto (fun k : ℕ => ‖(δ / ((k : ℝ) + 1))⁻¹ • (γ (δ / ((k : ℝ) + 1)) - p)‖)
        atTop (𝓝 1) := by
      have hn := hseq.norm
      rwa [hw] at hn
    have hinv : Tendsto (fun k : ℕ => ‖(δ / ((k : ℝ) + 1))⁻¹ • (γ (δ / ((k : ℝ) + 1)) - p)‖⁻¹)
        atTop (𝓝 (1 : ℝ)⁻¹) := hnorm.inv₀ one_ne_zero
    have hprod := hinv.smul hseq
    simp only [inv_one, one_smul] at hprod
    refine hprod.congr (fun k => ?_)
    have htk : 0 < δ / ((k : ℝ) + 1) := div_pos hδ (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt htk)), smul_smul,
      mul_inv, inv_inv]
    congr 1
    field_simp [ne_of_gt htk]

lemma tendsto_catT_div : Tendsto (fun u : ℝ => catT u / u) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h := (hasDerivAt_catT 0).tendsto_slope_zero
  simp only [zero_add, catT_zero, sub_zero, smul_eq_mul, catTIntegrand, Real.cosh_zero,
    Real.sqrt_one, mul_one, ← div_eq_inv_mul] at h
  simpa [one_div] using h

lemma tendsto_sinh_div : Tendsto (fun u : ℝ => Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul,
    ← div_eq_inv_mul] at h
  exact h

lemma cos_fin4_ne_neg_one_third (a b : Fin 4) :
    Real.cos (2 * Real.pi * ((a : ℝ) - (b : ℝ)) / 4) ≠ -(1 : ℝ) / 3 := by
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  all_goals
    first
    | (have : 2 * Real.pi * ((0 : ℝ) - 0) / 4 = 0 := by ring
       rw [this, Real.cos_zero]; norm_num)
    | (have : 2 * Real.pi * ((0 : ℝ) - 1) / 4 = -(Real.pi / 2) := by ring
       rw [this, Real.cos_neg, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((0 : ℝ) - 2) / 4 = -Real.pi := by ring
       rw [this, Real.cos_neg, Real.cos_pi]; norm_num)
    | (have : 2 * Real.pi * ((0 : ℝ) - 3) / 4 = -(Real.pi + Real.pi / 2) := by ring
       rw [this, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_pi]; norm_num)
    | (have : 2 * Real.pi * ((1 : ℝ) - 0) / 4 = Real.pi / 2 := by ring
       rw [this, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((1 : ℝ) - 1) / 4 = 0 := by ring
       rw [this, Real.cos_zero]; norm_num)
    | (have : 2 * Real.pi * ((1 : ℝ) - 2) / 4 = -(Real.pi / 2) := by ring
       rw [this, Real.cos_neg, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((1 : ℝ) - 3) / 4 = -Real.pi := by ring
       rw [this, Real.cos_neg, Real.cos_pi]; norm_num)
    | (have : 2 * Real.pi * ((2 : ℝ) - 0) / 4 = Real.pi := by ring
       rw [this, Real.cos_pi]; norm_num)
    | (have : 2 * Real.pi * ((2 : ℝ) - 1) / 4 = Real.pi / 2 := by ring
       rw [this, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((2 : ℝ) - 2) / 4 = 0 := by ring
       rw [this, Real.cos_zero]; norm_num)
    | (have : 2 * Real.pi * ((2 : ℝ) - 3) / 4 = -(Real.pi / 2) := by ring
       rw [this, Real.cos_neg, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((3 : ℝ) - 0) / 4 = Real.pi + Real.pi / 2 := by ring
       rw [this, Real.cos_add_pi_div_two, Real.sin_pi]; norm_num)
    | (have : 2 * Real.pi * ((3 : ℝ) - 1) / 4 = Real.pi := by ring
       rw [this, Real.cos_pi]; norm_num)
    | (have : 2 * Real.pi * ((3 : ℝ) - 2) / 4 = Real.pi / 2 := by ring
       rw [this, Real.cos_pi_div_two]; norm_num)
    | (have : 2 * Real.pi * ((3 : ℝ) - 3) / 4 = 0 := by ring
       rw [this, Real.cos_zero]; norm_num)

lemma not_equalAnglesProperty : ¬ EqualAnglesProperty := by
  intro hP2
  have htan : IsTangentTwoPlane catM p₀ P₂ :=
    isTangentTwoPlane_of_orthog
      (by intro h; have := norm_e4 1; rw [h, norm_zero] at this; norm_num at this)
      (by intro h; have := norm_e4 3; rw [h, norm_zero] at this; norm_num at this)
      (by simp [inner_e4]) (by simp) (by simp)
  have hnotloc : ¬ LocallyContains catM p₀ P₂ := by
    rintro ⟨r, hr, hsub⟩
    let q : E 3 := p₀ + (r / 2) • e4 1
    have hq_ball : q ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - p₀ = (r / 2) • e4 1 := by simp [q]
      rw [this, norm_smul, norm_e4, Real.norm_of_nonneg (by linarith)]
      linarith
    have hq_P2 : q ∈ (P₂ : Set (E 3)) := by rw [mem_P₂_iff]; simp [q, p₀]
    have hq_M : q ∈ catM := hsub ⟨hq_ball, hq_P2⟩
    have hEq := hq_M.2
    simp [q, p₀, catG_zero] at hEq
    nlinarith
  have hlocal : IsLocalArcDecomp catM p₀ P₂ 4 1 γ₂ w₂ := by
    refine ⟨by norm_num, zero_lt_one, ?_, ?_, 1 / 4, by norm_num, ?_⟩
    · intro i
      refine ⟨(contDiff_γ₂ i).continuous.continuousOn, ?_, ?_,
        (hasDerivAt_γ₂ i).hasDerivWithinAt, norm_w₂ i⟩
      · ext j; fin_cases j <;> simp [γ₂, p₀, catT_zero]
      · intro s hs
        have hM : γ₂ i s ∈ catM := by
          refine ⟨⟨sgn3 i * (2 / Real.sqrt 3) * s, by simp [γ₂]⟩, ?_⟩
          simp only [γ₂, mk4_0, mk4_1, mk4_2, mk4_3, catG, catU_catT]
          have harg : sgn3 i * (2 / Real.sqrt 3) * s = sgn3 i * (2 * (s / Real.sqrt 3)) := by ring
          rw [harg]
          have hcosh_sgn : Real.cosh (sgn3 i * (2 * (s / Real.sqrt 3))) =
              Real.cosh (2 * (s / Real.sqrt 3)) := by
            fin_cases i <;> simp [sgn3, Real.cosh_neg]
          rw [hcosh_sgn]
          have hcs := cosh_sub_one_eq_two_sinh_sq (2 * (s / Real.sqrt 3))
          have hhalf : 2 * (s / Real.sqrt 3) / 2 = s / Real.sqrt 3 := by ring
          rw [hhalf] at hcs
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h1s := sgn1_sq i
          rw [mul_pow, mul_pow, h1s, hsq2]
          linarith [hcs]
        have hP : γ₂ i s ∈ (P₂ : Set (E 3)) := by rw [mem_P₂_iff]; simp [γ₂]
        have hne : γ₂ i s ≠ p₀ := by
          intro heq
          have h3 := congr_arg (fun z : E 3 => z 3) heq
          simp only [γ₂, mk4_3, p₀, e4_0_3] at h3
          have hu_ne : sgn3 i * (2 / Real.sqrt 3) * s ≠ 0 := by
            have hs0 : s ≠ 0 := ne_of_gt hs.1
            have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
            exact mul_ne_zero (mul_ne_zero (sgn3_ne_zero i) (by positivity)) hs0
          have hct0 : catT (sgn3 i * (2 / Real.sqrt 3) * s) = catT 0 := by
            rw [catT_zero]; exact h3
          exact hu_ne (catT_strictMono.injective hct0)
        exact ⟨⟨hM, hP⟩, hne⟩
    · intro i j hij
      have h1 := congr_arg (fun z : E 3 => z 1) hij
      have h3 := congr_arg (fun z : E 3 => z 3) hij
      simp only [w₂, mk4_1, mk4_3] at h1 h3
      have h23 : (0 : ℝ) < Real.sqrt 2 / Real.sqrt 3 :=
        div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
      have h13 : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      fin_cases i <;> fin_cases j <;> simp [sgn1, sgn3] at h1 h3 ⊢ <;> linarith
    · rintro q ⟨⟨hqM, hqP⟩, hqball⟩
      rw [mem_P₂_iff] at hqP
      rw [Metric.mem_ball, dist_eq_norm] at hqball
      have hq1_lt : |q 1| < 1 / 4 := by
        have hle : (q 1) ^ 2 ≤ ‖q - p₀‖ ^ 2 := by
          rw [norm_sq_E3]
          simp only [PiLp.sub_apply, p₀, e4_0_0, e4_0_1, e4_0_2, e4_0_3, hqP.1, hqP.2, sub_self,
            sub_zero, zero_pow two_ne_zero, zero_add]
          nlinarith [sq_nonneg (q 3)]
        have hlt : ‖q - p₀‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg (q - p₀)]
        nlinarith [sq_abs (q 1), abs_nonneg (q 1)]
      let u := catU (q 3)
      have hu : catT u = q 3 := catT_catU hqM.1
      have hcosh : Real.cosh u = 1 + q 1 ^ 2 := by
        have := hqM.2
        rw [hqP.1, hqP.2] at this
        simpa [catG] using this.symm
      have hu_abs : |u| ≤ 1 := by
        by_cases hu0 : u = 0
        · rw [hu0, abs_zero]; norm_num
        · have h1 := one_add_half_sq_lt_cosh hu0
          have h2 : u ^ 2 / 2 < q 1 ^ 2 := by linarith
          have h3 : q 1 ^ 2 < 1 / 16 := by nlinarith [sq_abs (q 1), abs_nonneg (q 1)]
          nlinarith [sq_abs u, abs_nonneg u]
      let s := (Real.sqrt 3 / 2) * |u|
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        have hsq3 : Real.sqrt 3 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h1 : (Real.sqrt 3 / 2) * |u| ≤ 1 := by nlinarith [abs_nonneg u, hu_abs]
        exact h1
      have hsinh_sq : (Real.sqrt 2 * Real.sinh (s / Real.sqrt 3)) ^ 2 = q 1 ^ 2 := by
        have harg : s / Real.sqrt 3 = |u| / 2 := by
          dsimp only [s]
          have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [h3ne]
        rw [harg, mul_pow, Real.sq_sqrt (by norm_num)]
        have hcs := cosh_sub_one_eq_two_sinh_sq |u|
        have hcabs : Real.cosh |u| = Real.cosh u := by
          rcases le_or_gt 0 u with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, Real.cosh_neg]
        linarith
      have hsinh_nn : 0 ≤ Real.sqrt 2 * Real.sinh (s / Real.sqrt 3) := by
        apply mul_nonneg (Real.sqrt_nonneg _)
        rw [Real.sinh_nonneg_iff]
        exact div_nonneg hs_mem.1 (Real.sqrt_nonneg _)
      have hpick : ∃ i : Fin 4,
          sgn1 i * (Real.sqrt 2 * Real.sinh (s / Real.sqrt 3)) = q 1 ∧
          sgn3 i * (2 / Real.sqrt 3) * s = u := by
        have hs_eq : (2 / Real.sqrt 3) * s = |u| := by
          dsimp only [s]
          have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [h3ne]
        rcases le_or_gt 0 (q 1) with hq1 | hq1 <;> rcases le_or_gt 0 u with hu0 | hu0
        · refine ⟨0, ?_, ?_⟩
          · simp [sgn1]; nlinarith [hsinh_sq, hsinh_nn]
          · simp [sgn3, hs_eq, abs_of_nonneg hu0]
        · refine ⟨3, ?_, ?_⟩
          · simp [sgn1]; nlinarith [hsinh_sq, hsinh_nn]
          · simp [sgn3, hs_eq, abs_of_neg hu0]
        · refine ⟨1, ?_, ?_⟩
          · simp [sgn1]; nlinarith [hsinh_sq, hsinh_nn]
          · simp [sgn3, hs_eq, abs_of_nonneg hu0]
        · refine ⟨2, ?_, ?_⟩
          · simp [sgn1]; nlinarith [hsinh_sq, hsinh_nn]
          · simp [sgn3, hs_eq, abs_of_neg hu0]
      rcases hpick with ⟨i, hi1, hi3⟩
      rw [Set.mem_iUnion]
      refine ⟨i, s, hs_mem, ?_⟩
      ext j
      fin_cases j
      · simp [γ₂, hqP.1]
      · simp [γ₂]; linarith [hi1]
      · simp [γ₂, hqP.2]
      · simp [γ₂, hi3, hu]
  have hcone : Set.range w₂ = unitTangentCone (catM ∩ (P₂ : Set (E 3))) p₀ := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      have hspec := hlocal.2.2.1 i
      exact unitTangentCone_of_hasDerivWithinAt zero_lt_one hspec.2.1 hspec.2.2.1
        hspec.2.2.2.1 hspec.2.2.2.2
    · rintro ⟨hw_norm, q, hq_mem, hq_lim, hsec_lim⟩
      let u : ℕ → ℝ := fun k => catU (q k 3)
      have hu_ne : ∀ k, u k ≠ 0 := by
        intro k huk
        have hqP := (mem_P₂_iff (q k)).mp (hq_mem k).1.2
        have hq3 : q k 3 = 0 := by
          have h := catT_catU (hq_mem k).1.1.1
          change catT (u k) = q k 3 at h
          rw [huk, catT_zero] at h
          exact h.symm
        have hqM := (hq_mem k).1.1.2
        rw [hqP.1, hqP.2, hq3, catG_zero] at hqM
        have hq1 : q k 1 = 0 := by nlinarith
        apply (hq_mem k).2
        ext j; fin_cases j <;> simp [p₀, hqP.1, hq1, hqP.2, hq3]
      have hu_lim : Tendsto u atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hu_ne⟩
        have hq3_lim : Tendsto (fun k => q k 3) atTop (𝓝 0) := by
          have h := (proj_contDiff 3).continuous.continuousAt.tendsto.comp hq_lim
          change Tendsto (fun k => q k 3) atTop (𝓝 (p₀ 3)) at h
          simpa [p₀] using h
        have hcontU : Tendsto catU (𝓝 0) (𝓝 0) := by
          have h := continuousOn_catU.continuousAt (isOpen_catTRange.mem_nhds zero_mem_catTRange)
          rw [ContinuousAt, catU_zero] at h
          exact h
        exact hcontU.comp hq3_lim
      have h3_div : Tendsto (fun k => (q k 3) / u k) atTop (𝓝 (1 / 2)) := by
        refine (tendsto_catT_div.comp hu_lim).congr (fun k => ?_)
        dsimp only [Function.comp_apply]
        rw [catT_catU (hq_mem k).1.1.1]
      have h1_sq_div : Tendsto (fun k => (q k 1) ^ 2 / (u k) ^ 2) atTop (𝓝 (1 / 2)) := by
        have hu2 : Tendsto (fun k => u k / 2) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall (fun k => div_ne_zero (hu_ne k) two_ne_zero)⟩
          simpa using (tendsto_nhdsWithin_iff.mp hu_lim).1.div_const 2
        have hbase : Tendsto (fun k => (1 / 2 : ℝ) * (Real.sinh (u k / 2) / (u k / 2)) ^ 2)
            atTop (𝓝 (1 / 2)) := by
          simpa using tendsto_const_nhds.mul ((tendsto_sinh_div.comp hu2).pow 2)
        refine hbase.congr (fun k => ?_)
        have hqP := (mem_P₂_iff (q k)).mp (hq_mem k).1.2
        have hqM := (hq_mem k).1.1.2
        rw [hqP.1, hqP.2] at hqM
        have h1 : q k 1 ^ 2 = Real.cosh (u k) - 1 := by
          have : 1 ^ 2 + q k 1 ^ 2 + 0 ^ 2 = Real.cosh (u k) := hqM
          linarith
        rw [h1, cosh_sub_one_eq_two_sinh_sq (u k)]
        have huk := hu_ne k
        field_simp [huk]
      have hnorm_sq_div : Tendsto (fun k => ‖q k - p₀‖ ^ 2 / (u k) ^ 2) atTop (𝓝 (3 / 4)) := by
        have hsum : Tendsto (fun k => (q k 1) ^ 2 / (u k) ^ 2 + ((q k 3) / u k) ^ 2)
            atTop (𝓝 (3 / 4)) := by
          have := h1_sq_div.add (h3_div.pow 2)
          norm_num at this ⊢
          exact this
        refine hsum.congr (fun k => ?_)
        have hqP := (mem_P₂_iff (q k)).mp (hq_mem k).1.2
        rw [norm_sq_E3]
        simp only [PiLp.sub_apply, p₀, e4_0_0, e4_0_1, e4_0_2, e4_0_3, hqP.1, hqP.2, sub_self,
          sub_zero, zero_pow two_ne_zero, zero_add, add_zero]
        rw [div_pow, add_div]
      have hsec_sq1 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 1 ^ 2) atTop (𝓝 (2 / 3)) := by
        have hdiv : Tendsto (fun k => ((q k 1) ^ 2 / (u k) ^ 2) / (‖q k - p₀‖ ^ 2 / (u k) ^ 2))
            atTop (𝓝 (2 / 3)) := by
          have := h1_sq_div.div hnorm_sq_div (by norm_num)
          norm_num at this ⊢
          exact this
        refine hdiv.congr (fun k => ?_)
        simp only [PiLp.smul_apply, PiLp.sub_apply, p₀, e4_0_1, sub_zero, smul_eq_mul]
        have huk := hu_ne k
        have hnk : ‖q k - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_mem k).2)
        field_simp [huk, hnk]
      have hsec_sq3 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 3 ^ 2) atTop (𝓝 (1 / 3)) := by
        have hdiv : Tendsto (fun k => (((q k 3) / u k) ^ 2) / (‖q k - p₀‖ ^ 2 / (u k) ^ 2))
            atTop (𝓝 (1 / 3)) := by
          have := (h3_div.pow 2).div hnorm_sq_div (by norm_num)
          norm_num at this ⊢
          exact this
        refine hdiv.congr (fun k => ?_)
        simp only [PiLp.smul_apply, PiLp.sub_apply, p₀, e4_0_3, sub_zero, smul_eq_mul]
        have huk := hu_ne k
        have hnk : ‖q k - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_mem k).2)
        field_simp [huk, hnk]
      have hw0 : w 0 = 0 := by
        have h1 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 0) atTop (𝓝 (w 0)) :=
          (proj_contDiff 0).continuous.continuousAt.tendsto.comp hsec_lim
        have h2 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 0) atTop (𝓝 0) :=
          tendsto_const_nhds.congr (fun k => by
            have hqP := (mem_P₂_iff (q k)).mp (hq_mem k).1.2
            simp [p₀, hqP.1])
        exact tendsto_nhds_unique h1 h2
      have hw2 : w 2 = 0 := by
        have h1 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 2) atTop (𝓝 (w 2)) :=
          (proj_contDiff 2).continuous.continuousAt.tendsto.comp hsec_lim
        have h2 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 2) atTop (𝓝 0) :=
          tendsto_const_nhds.congr (fun k => by
            have hqP := (mem_P₂_iff (q k)).mp (hq_mem k).1.2
            simp [p₀, hqP.2])
        exact tendsto_nhds_unique h1 h2
      have hw1_sq : w 1 ^ 2 = 2 / 3 := tendsto_nhds_unique
        (((proj_contDiff 1).continuous.continuousAt.tendsto.comp hsec_lim).pow 2) hsec_sq1
      have hw3_sq : w 3 ^ 2 = 1 / 3 := tendsto_nhds_unique
        (((proj_contDiff 3).continuous.continuousAt.tendsto.comp hsec_lim).pow 2) hsec_sq3
      have hw1_cases : w 1 = Real.sqrt (2 / 3) ∨ w 1 = -Real.sqrt (2 / 3) := by
        have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
        exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith)
      have hw3_cases : w 3 = Real.sqrt (1 / 3) ∨ w 3 = -Real.sqrt (1 / 3) := by
        have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
        exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith)
      rcases hw1_cases with h1 | h1 <;> rcases hw3_cases with h3 | h3
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [w₂, sgn1, sgn3, hw0, h1, hw2, h3]
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [w₂, sgn1, sgn3, hw0, h1, hw2, h3]
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [w₂, sgn1, sgn3, hw0, h1, hw2, h3]
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [w₂, sgn1, sgn3, hw0, h1, hw2, h3]
  have hsmooth : IsSmoothArcDecomp catM p₀ P₂ 4 1 γ₂ w₂ :=
    ⟨hlocal, fun i => (contDiff_γ₂ i).contDiffOn, hcone⟩
  have heq_sp := (hP2 3 (by norm_num) catM isSmoothMinimalHypersurface_catM p₀ P₂
    htan hnotloc 4 1 γ₂ w₂ hsmooth).2
  rcases heq_sp with ⟨u₁, u₂, θ₀, e, _, _, hu₁, hu₂, hu₁₂, hw_eq⟩
  have h01 : inner ℝ (w₂ 0) (w₂ 1) = -(1 : ℝ) / 3 := by
    rw [inner_E3]
    simp only [w₂, mk4_0, mk4_1, mk4_2, mk4_3, sgn1, sgn3, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, add_zero]
    have hsq1 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
      Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 :=
      Real.mul_self_sqrt (by norm_num)
    nlinarith [hsq1, hsq3]
  let j₀ := e.symm 0
  let j₁ := e.symm 1
  have hw0_eq : w₂ 0 = Real.cos (θ₀ + 2 * Real.pi * (j₀ : ℝ) / 4) • u₁ +
      Real.sin (θ₀ + 2 * Real.pi * (j₀ : ℝ) / 4) • u₂ := by
    simpa [j₀] using hw_eq j₀
  have hw1_eq : w₂ 1 = Real.cos (θ₀ + 2 * Real.pi * (j₁ : ℝ) / 4) • u₁ +
      Real.sin (θ₀ + 2 * Real.pi * (j₁ : ℝ) / 4) • u₂ := by
    simpa [j₁] using hw_eq j₁
  have hcos_eq : inner ℝ (w₂ 0) (w₂ 1) =
      Real.cos (2 * Real.pi * ((j₀ : ℝ) - (j₁ : ℝ)) / 4) := by
    rw [hw0_eq, hw1_eq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu₁₂
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₁, hu₂, one_pow,
      hu₁₂, h21, mul_zero, mul_one, add_zero, zero_add]
    have hsub := Real.cos_sub (θ₀ + 2 * Real.pi * (j₀ : ℝ) / 4)
      (θ₀ + 2 * Real.pi * (j₁ : ℝ) / 4)
    have harg : (θ₀ + 2 * Real.pi * (j₀ : ℝ) / 4) - (θ₀ + 2 * Real.pi * (j₁ : ℝ) / 4) =
        2 * Real.pi * ((j₀ : ℝ) - (j₁ : ℝ)) / 4 := by ring
    rw [harg] at hsub
    linarith [hsub]
  rw [h01] at hcos_eq
  exact cos_fin4_ne_neg_one_third j₀ j₁ hcos_eq.symm

/-! ### Part F: Refuting `DistinctTangentsProperty` via `P₃` (Tacnode) -/

noncomputable def vDiag : E 3 := mk4 0 (Real.sqrt 2) 0 1

noncomputable def P₃ : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' p₀ (Submodule.span ℝ {vDiag, e4 2})

lemma mem_P₃_iff (x : E 3) : x ∈ (P₃ : Set (E 3)) ↔ x 0 = 1 ∧ x 1 = Real.sqrt 2 * x 3 := by
  change x ∈ P₃ ↔ _
  rw [P₃, AffineSubspace.mem_mk']
  constructor
  · intro hx
    let φ : E 3 →ₗ[ℝ] ℝ := (proj4 1).toLinearMap - Real.sqrt 2 • (proj4 3).toLinearMap
    have hsub : Submodule.span ℝ ({vDiag, e4 2} : Set (E 3)) ≤
        LinearMap.ker (proj4 0).toLinearMap ⊓ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> simp [φ, vDiag]
    have hmem := hsub hx
    simp only [Submodule.mem_inf, LinearMap.mem_ker, φ, LinearMap.sub_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, proj4_apply,
      vsub_eq_sub, PiLp.sub_apply, p₀, e4_0_0, e4_0_1, e4_0_3, smul_eq_mul] at hmem
    constructor <;> linarith [hmem.1, hmem.2]
  · rintro ⟨h0, h1⟩
    have hEq : x -ᵥ p₀ = x 3 • vDiag + x 2 • e4 2 := by
      rw [vsub_eq_sub]
      ext i
      fin_cases i <;> simp [vDiag, p₀, h0, h1, mul_comm]
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

noncomputable def h₃ (u : ℝ) : ℝ :=
  Real.sqrt (Real.cosh u - 1 - 2 * catT u ^ 2)

lemma h₃_pos {u : ℝ} (hu : u ≠ 0) : 0 < h₃ u :=
  Real.sqrt_pos.mpr (cosh_sub_one_sub_two_catT_sq_pos hu)

noncomputable def qPlus (u : ℝ) : E 3 :=
  mk4 1 (Real.sqrt 2 * catT u) (h₃ u) (catT u)

noncomputable def qMinus (u : ℝ) : E 3 :=
  mk4 1 (Real.sqrt 2 * catT u) (-h₃ u) (catT u)

lemma qPlus_mem {u : ℝ} (hu : u ≠ 0) :
    qPlus u ∈ catM ∩ (P₃ : Set (E 3)) ∧ qPlus u ≠ p₀ := by
  have hpos := cosh_sub_one_sub_two_catT_sq_pos hu
  have hM : qPlus u ∈ catM := by
    refine ⟨⟨u, by simp [qPlus]⟩, ?_⟩
    simp only [qPlus, mk4_0, mk4_1, mk4_2, mk4_3, catG, catU_catT]
    rw [mul_pow, Real.sq_sqrt (by norm_num), h₃, Real.sq_sqrt (le_of_lt hpos)]
    ring
  have hP : qPlus u ∈ (P₃ : Set (E 3)) := by rw [mem_P₃_iff]; simp [qPlus]
  have hne : qPlus u ≠ p₀ := by
    intro heq
    have h2 := congr_arg (fun z : E 3 => z 2) heq
    simp [qPlus, p₀] at h2
    linarith [h₃_pos hu]
  exact ⟨⟨hM, hP⟩, hne⟩

lemma qMinus_mem {u : ℝ} (hu : u ≠ 0) :
    qMinus u ∈ catM ∩ (P₃ : Set (E 3)) ∧ qMinus u ≠ p₀ := by
  have hpos := cosh_sub_one_sub_two_catT_sq_pos hu
  have hM : qMinus u ∈ catM := by
    refine ⟨⟨u, by simp [qMinus]⟩, ?_⟩
    simp only [qMinus, mk4_0, mk4_1, mk4_2, mk4_3, catG, catU_catT]
    rw [mul_pow, Real.sq_sqrt (by norm_num), neg_sq, h₃, Real.sq_sqrt (le_of_lt hpos)]
    ring
  have hP : qMinus u ∈ (P₃ : Set (E 3)) := by rw [mem_P₃_iff]; simp [qMinus]
  have hne : qMinus u ≠ p₀ := by
    intro heq
    have h2 := congr_arg (fun z : E 3 => z 2) heq
    simp [qMinus, p₀] at h2
    linarith [h₃_pos hu]
  exact ⟨⟨hM, hP⟩, hne⟩

lemma tendsto_qPlus : Tendsto qPlus (𝓝 0) (𝓝 p₀) := by
  have hcont_h : Continuous h₃ :=
    Real.continuous_sqrt.comp ((Real.continuous_cosh.sub continuous_const).sub
      (continuous_const.mul (catT_contDiff.continuous.pow 2)))
  have hcont : Continuous qPlus :=
    ((continuous_const.add
      ((continuous_const.mul catT_contDiff.continuous).smul continuous_const)).add
      (hcont_h.smul continuous_const)).add (catT_contDiff.continuous.smul continuous_const)
  have h0 : qPlus 0 = p₀ := by
    ext j; fin_cases j <;> simp [qPlus, p₀, h₃, catT_zero]
  rw [← h0]
  exact hcont.continuousAt.tendsto

lemma tendsto_qMinus : Tendsto qMinus (𝓝 0) (𝓝 p₀) := by
  have hcont_h : Continuous h₃ :=
    Real.continuous_sqrt.comp ((Real.continuous_cosh.sub continuous_const).sub
      (continuous_const.mul (catT_contDiff.continuous.pow 2)))
  have hcont : Continuous qMinus :=
    ((continuous_const.add
      ((continuous_const.mul catT_contDiff.continuous).smul continuous_const)).add
      (hcont_h.neg.smul continuous_const)).add (catT_contDiff.continuous.smul continuous_const)
  have h0 : qMinus 0 = p₀ := by
    ext j; fin_cases j <;> simp [qMinus, p₀, h₃, catT_zero]
  rw [← h0]
  exact hcont.continuousAt.tendsto

noncomputable def vPlus : E 3 :=
  mk4 0 (Real.sqrt (2 / 3)) 0 (Real.sqrt (1 / 3))

lemma unitTangentCone_P₃_subset {w : E 3}
    (hw : w ∈ unitTangentCone (catM ∩ (P₃ : Set (E 3))) p₀) :
    w = vPlus ∨ w = -vPlus := by
  rcases hw with ⟨hw_norm, q, hq_mem, hq_lim, hsec_lim⟩
  let u : ℕ → ℝ := fun k => catU (q k 3)
  have hu_ne : ∀ k, u k ≠ 0 := by
    intro k huk
    have hqP := (mem_P₃_iff (q k)).mp (hq_mem k).1.2
    have hq3 : q k 3 = 0 := by
      have h := catT_catU (hq_mem k).1.1.1
      change catT (u k) = q k 3 at h
      rw [huk, catT_zero] at h
      exact h.symm
    have hq1 : q k 1 = 0 := by rw [hqP.2, hq3, mul_zero]
    have hqM := (hq_mem k).1.1.2
    rw [hqP.1, hq1, hq3, catG_zero] at hqM
    have hq2 : q k 2 = 0 := by nlinarith
    apply (hq_mem k).2
    ext j; fin_cases j <;> simp [p₀, hqP.1, hq1, hq2, hq3]
  have hu_lim : Tendsto u atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hu_ne⟩
    have hq3_lim : Tendsto (fun k => q k 3) atTop (𝓝 0) := by
      have h := (proj_contDiff 3).continuous.continuousAt.tendsto.comp hq_lim
      change Tendsto (fun k => q k 3) atTop (𝓝 (p₀ 3)) at h
      simpa [p₀] using h
    have hcontU : Tendsto catU (𝓝 0) (𝓝 0) := by
      have h := continuousOn_catU.continuousAt (isOpen_catTRange.mem_nhds zero_mem_catTRange)
      rw [ContinuousAt, catU_zero] at h
      exact h
    exact hcontU.comp hq3_lim
  have h3_div : Tendsto (fun k => (q k 3) / u k) atTop (𝓝 (1 / 2)) := by
    refine (tendsto_catT_div.comp hu_lim).congr (fun k => ?_)
    dsimp only [Function.comp_apply]
    rw [catT_catU (hq_mem k).1.1.1]
  have hcosh_div : Tendsto (fun k => (Real.cosh (u k) - 1) / (u k) ^ 2) atTop (𝓝 (1 / 2)) := by
    have hu2 : Tendsto (fun k => u k / 2) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall (fun k => div_ne_zero (hu_ne k) two_ne_zero)⟩
      simpa using (tendsto_nhdsWithin_iff.mp hu_lim).1.div_const 2
    have hbase : Tendsto (fun k => (1 / 2 : ℝ) * (Real.sinh (u k / 2) / (u k / 2)) ^ 2)
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.mul ((tendsto_sinh_div.comp hu2).pow 2)
    refine hbase.congr (fun k => ?_)
    rw [cosh_sub_one_eq_two_sinh_sq (u k)]
    have huk := hu_ne k
    field_simp [huk]
  have h2_sq_div : Tendsto (fun k => (q k 2) ^ 2 / (u k) ^ 2) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k => (Real.cosh (u k) - 1) / (u k) ^ 2 - 2 * ((q k 3) / u k) ^ 2)
        atTop (𝓝 0) := by
      have := hcosh_div.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (h3_div.pow 2))
      norm_num at this ⊢
      exact this
    refine hdiff.congr (fun k => ?_)
    have hqP := (mem_P₃_iff (q k)).mp (hq_mem k).1.2
    have hqM := (hq_mem k).1.1.2
    rw [hqP.1, hqP.2] at hqM
    have hsq2 : (Real.sqrt 2 * q k 3) ^ 2 = 2 * q k 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hq2 : q k 2 ^ 2 = Real.cosh (u k) - 1 - 2 * q k 3 ^ 2 := by
      have : 1 ^ 2 + (Real.sqrt 2 * q k 3) ^ 2 + q k 2 ^ 2 = Real.cosh (u k) := hqM
      linarith [hsq2]
    rw [hq2, div_pow]
    have huk := hu_ne k
    field_simp [huk]
  have hnorm_sq_div : Tendsto (fun k => ‖q k - p₀‖ ^ 2 / (u k) ^ 2) atTop (𝓝 (3 / 4)) := by
    have hsum : Tendsto (fun k => 3 * ((q k 3) / u k) ^ 2 + (q k 2) ^ 2 / (u k) ^ 2)
        atTop (𝓝 (3 / 4)) := by
      have := ((tendsto_const_nhds (x := (3 : ℝ))).mul (h3_div.pow 2)).add h2_sq_div
      norm_num at this ⊢
      exact this
    refine hsum.congr (fun k => ?_)
    have hqP := (mem_P₃_iff (q k)).mp (hq_mem k).1.2
    rw [norm_sq_E3]
    simp only [PiLp.sub_apply, p₀, e4_0_0, e4_0_1, e4_0_2, e4_0_3, hqP.1, hqP.2, sub_self,
      sub_zero, zero_pow two_ne_zero, zero_add]
    have hsq2 : (Real.sqrt 2 * q k 3) ^ 2 = 2 * q k 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq2, div_pow]
    have huk := hu_ne k
    field_simp [huk]
    ring
  have hw0 : w 0 = 0 := by
    have h1 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 0) atTop (𝓝 (w 0)) :=
      (proj_contDiff 0).continuous.continuousAt.tendsto.comp hsec_lim
    have h2 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun k => by
        have hqP := (mem_P₃_iff (q k)).mp (hq_mem k).1.2
        simp [p₀, hqP.1])
    exact tendsto_nhds_unique h1 h2
  have hw2_sq : w 2 ^ 2 = 0 := by
    have hdiv : Tendsto (fun k => ((q k 2) ^ 2 / (u k) ^ 2) / (‖q k - p₀‖ ^ 2 / (u k) ^ 2))
        atTop (𝓝 0) := by
      have h1 := h2_sq_div.div hnorm_sq_div (by norm_num)
      rw [zero_div] at h1
      exact h1
    have hsec2 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 2 ^ 2) atTop (𝓝 0) := by
      refine hdiv.congr (fun k => ?_)
      simp only [PiLp.smul_apply, PiLp.sub_apply, p₀, e4_0_2, sub_zero, smul_eq_mul]
      have huk := hu_ne k
      have hnk : ‖q k - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_mem k).2)
      field_simp [huk, hnk]
    exact tendsto_nhds_unique
      (((proj_contDiff 2).continuous.continuousAt.tendsto.comp hsec_lim).pow 2) hsec2
  have hw2 : w 2 = 0 := sq_eq_zero_iff.mp hw2_sq
  have hw1_eq : w 1 = Real.sqrt 2 * w 3 := by
    have h1 : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 1) atTop (𝓝 (w 1)) :=
      (proj_contDiff 1).continuous.continuousAt.tendsto.comp hsec_lim
    have h3 : Tendsto (fun k => Real.sqrt 2 * (‖q k - p₀‖⁻¹ • (q k - p₀)) 3)
        atTop (𝓝 (Real.sqrt 2 * w 3)) :=
      (tendsto_const_nhds (x := Real.sqrt 2)).mul
        ((proj_contDiff 3).continuous.continuousAt.tendsto.comp hsec_lim)
    have h1' : Tendsto (fun k => (‖q k - p₀‖⁻¹ • (q k - p₀)) 1)
        atTop (𝓝 (Real.sqrt 2 * w 3)) := by
      refine h3.congr (fun k => ?_)
      have hqP := (mem_P₃_iff (q k)).mp (hq_mem k).1.2
      simp only [PiLp.smul_apply, PiLp.sub_apply, p₀, e4_0_1, e4_0_3, sub_zero, smul_eq_mul, hqP.2]
      ring
    exact tendsto_nhds_unique h1 h1'
  have hw3_sq : w 3 ^ 2 = 1 / 3 := by
    have hnsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm]; norm_num
    rw [norm_sq_E3, hw0, hw2, hw1_eq] at hnsq
    have hsq2 : (Real.sqrt 2 * w 3) ^ 2 = 2 * w 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hw3_cases : w 3 = Real.sqrt (1 / 3) ∨ w 3 = -Real.sqrt (1 / 3) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith)
  have hmul : Real.sqrt 2 * Real.sqrt (1 / 3) = Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rcases hw3_cases with h3 | h3
  · left
    ext j
    fin_cases j
    · simp [vPlus, hw0]
    · simp only [Fin.mk_one, vPlus, mk4_1, hw1_eq, h3, hmul]
    · simp [vPlus, hw2]
    · simp [vPlus, h3]
  · right
    ext j
    fin_cases j
    · simp [vPlus, hw0]
    · simp only [Fin.mk_one, PiLp.neg_apply, vPlus, mk4_1, hw1_eq, h3, mul_neg, hmul]
    · simp [vPlus, hw2]
    · simp [vPlus, h3]

lemma neg_coord_eventually_of_deriv_neg {g : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hg0 : g 0 = 0) (hc : c < 0)
    (hd : HasDerivWithinAt g c (Set.Ici 0) 0) :
    ∃ s₀ ∈ Set.Ioc 0 δ, ∀ s ∈ Set.Ioc 0 s₀, g s < 0 := by
  have hsl := hasDerivWithinAt_Ici_tendsto_slope hd
  simp only [hg0, sub_zero, smul_eq_mul] at hsl
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * g s < 0 := hsl.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hε'⟩
  refine ⟨min (ε / 2) δ, ⟨lt_min (by linarith) hδ, min_le_right _ _⟩, ?_⟩
  intro s hs
  have hdist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hlt := hε' hdist hs.1
  have hsinv : 0 < s⁻¹ := inv_pos.mpr hs.1
  nlinarith

lemma pos_coord_eventually_of_deriv_pos {g : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hg0 : g 0 = 0) (hc : 0 < c)
    (hd : HasDerivWithinAt g c (Set.Ici 0) 0) :
    ∃ s₀ ∈ Set.Ioc 0 δ, ∀ s ∈ Set.Ioc 0 s₀, 0 < g s := by
  have := neg_coord_eventually_of_deriv_neg hδ (by simp [hg0] : (-g) 0 = 0)
    (neg_lt_zero.mpr hc) hd.neg
  rcases this with ⟨s₀, hs₀, h⟩
  exact ⟨s₀, hs₀, fun s hs => neg_lt_zero.mp (h s hs)⟩

lemma dist_lower_bound_on_compact {γ : ℝ → E 3} {p : E 3} {s₀ δ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioc 0 δ) (hcont : ContinuousOn γ (Set.Icc 0 δ))
    (hne : ∀ t ∈ Set.Ioc 0 δ, γ t ≠ p) :
    ∃ r > 0, ∀ t ∈ Set.Icc s₀ δ, r ≤ dist (γ t) p := by
  have hsub : Set.Icc s₀ δ ⊆ Set.Icc 0 δ := Set.Icc_subset_Icc_left (le_of_lt hs₀.1)
  have hcd : ContinuousOn (fun t => dist (γ t) p) (Set.Icc s₀ δ) :=
    fun t ht => ((hcont.mono hsub) t ht).dist continuousWithinAt_const
  have hne_set : (Set.Icc s₀ δ).Nonempty := ⟨s₀, le_rfl, hs₀.2⟩
  rcases isCompact_Icc.exists_isMinOn hne_set hcd with ⟨t₀, ht₀, hmin⟩
  refine ⟨dist (γ t₀) p, ?_, fun t ht => hmin ht⟩
  exact dist_pos.mpr (hne t₀ ⟨lt_of_lt_of_le hs₀.1 ht₀.1, ht₀.2⟩)

lemma not_distinctTangentsProperty : ¬ DistinctTangentsProperty := by
  intro hP3
  have hvDiag_ne : vDiag ≠ 0 := by
    intro h
    have h3 := congr_arg (fun z : E 3 => z 3) h
    simp [vDiag] at h3
  have htan : IsTangentTwoPlane catM p₀ P₃ :=
    isTangentTwoPlane_of_orthog hvDiag_ne
      (by intro h; have := norm_e4 2; rw [h, norm_zero] at this; norm_num at this)
      (by rw [inner_E3]; simp [vDiag])
      (by simp [vDiag]) (by simp)
  have hnotloc : ¬ LocallyContains catM p₀ P₃ := by
    rintro ⟨r, hr, hsub⟩
    let q : E 3 := p₀ + (r / 2) • e4 2
    have hq_ball : q ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - p₀ = (r / 2) • e4 2 := by simp [q]
      rw [this, norm_smul, norm_e4, Real.norm_of_nonneg (by linarith)]
      linarith
    have hq_P3 : q ∈ (P₃ : Set (E 3)) := by rw [mem_P₃_iff]; simp [q, p₀]
    have hq_M : q ∈ catM := hsub ⟨hq_ball, hq_P3⟩
    have hEq := hq_M.2
    simp [q, p₀, catG_zero] at hEq
    nlinarith
  have hni : NonIsolatedAt catM p₀ P₃ := by
    intro r hr
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), dist (qPlus u) p₀ < r :=
      tendsto_qPlus.eventually (Metric.ball_mem_nhds p₀ hr)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hε'⟩
    have hu : ε / 2 ≠ 0 := by linarith
    have hdist : dist (qPlus (ε / 2)) p₀ < r :=
      hε' (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    exact ⟨qPlus (ε / 2), (qPlus_mem hu).1, (qPlus_mem hu).2, hdist⟩
  rcases hP3 3 (by norm_num) catM isSmoothMinimalHypersurface_catM p₀ P₃
    htan hnotloc hni with ⟨m, δ, γ, w, _hm, hδ, hγ, hwinj, r, hr, hcov⟩
  have hw_dich : ∀ i : Fin m, w i = vPlus ∨ w i = -vPlus := by
    intro i
    have hspec := hγ i
    exact unitTangentCone_P₃_subset
      (unitTangentCone_of_hasDerivWithinAt hδ hspec.2.1 hspec.2.2.1
        hspec.2.2.2.1 hspec.2.2.2.2)
  have hneg_bound : ∀ i : Fin m, w i = -vPlus →
      ∃ ri > 0, ∀ s ∈ Set.Icc 0 δ, dist (γ i s) p₀ < ri → γ i s 3 ≤ 0 := by
    intro i hwi
    have hspec := hγ i
    have hd3 : HasDerivWithinAt (fun s => γ i s 3) (-Real.sqrt (1 / 3)) (Set.Ici 0) 0 := by
      have h := (proj4 3).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hspec.2.2.2.1
      have hval : proj4 3 (w i) = -Real.sqrt (1 / 3) := by simp [hwi, vPlus]
      rwa [hval] at h
    have hg0 : γ i 0 3 = 0 := by rw [hspec.2.1]; simp [p₀]
    have hlt : -Real.sqrt (1 / 3) < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))
    rcases neg_coord_eventually_of_deriv_neg hδ hg0 hlt hd3 with ⟨s₀, hs₀, hneg⟩
    rcases dist_lower_bound_on_compact hs₀ hspec.1 (fun t ht => (hspec.2.2.1 t ht).2)
      with ⟨ri, hri, hri'⟩
    refine ⟨ri, hri, fun s hs hdist => ?_⟩
    by_cases hs0 : s = 0
    · rw [hs0, hg0]
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      by_cases hle : s ≤ s₀
      · exact le_of_lt (hneg s ⟨hpos, hle⟩)
      · exact False.elim (not_lt_of_ge (hri' s ⟨le_of_not_ge hle, hs.2⟩) hdist)
  have hall_neg_rad : ∃ R > 0, R ≤ r ∧
      ∀ i : Fin m, w i = -vPlus → ∀ s ∈ Set.Icc 0 δ, dist (γ i s) p₀ < R → γ i s 3 ≤ 0 := by
    choose ri hri_pos hri_prop using fun (i : {i : Fin m // w i = -vPlus}) => hneg_bound i.1 i.2
    let S : Finset ℝ := insert r (Finset.univ.image ri)
    have hS_ne : S.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
    let R := S.min' hS_ne
    have hR_pos : 0 < R := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hr
      · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
        exact hri_pos j
    refine ⟨R, hR_pos, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
    intro i hwi s hs hdist
    have hle : R ≤ ri ⟨i, hwi⟩ :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact hri_prop ⟨i, hwi⟩ s hs (lt_of_lt_of_le hdist hle)
  rcases hall_neg_rad with ⟨R, hR_pos, hR_le, hR_neg⟩
  by_cases hex : ∃ i₀ : Fin m, w i₀ = vPlus
  · rcases hex with ⟨i₀, hi₀⟩
    have huniq : ∀ i : Fin m, i ≠ i₀ → w i = -vPlus := by
      intro i hne
      rcases hw_dich i with h | h
      · exact False.elim (hne (hwinj (h.trans hi₀.symm)))
      · exact h
    have hspec := hγ i₀
    have hd3 : HasDerivWithinAt (fun s => γ i₀ s 3) (Real.sqrt (1 / 3)) (Set.Ici 0) 0 := by
      have h := (proj4 3).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hspec.2.2.2.1
      have hval : proj4 3 (w i₀) = Real.sqrt (1 / 3) := by simp [hi₀, vPlus]
      rwa [hval] at h
    have hg0 : γ i₀ 0 3 = 0 := by rw [hspec.2.1]; simp [p₀]
    rcases pos_coord_eventually_of_deriv_pos hδ hg0 (Real.sqrt_pos.mpr (by norm_num)) hd3
      with ⟨s₁, hs₁, hpos3⟩
    rcases dist_lower_bound_on_compact hs₁ hspec.1 (fun t ht => (hspec.2.2.1 t ht).2)
      with ⟨r₁, hr₁, hr₁'⟩
    let R' := min R r₁
    have hR'_pos : 0 < R' := lt_min hR_pos hr₁
    have hevP : ∀ᶠ u in 𝓝 (0 : ℝ), dist (qPlus u) p₀ < R' :=
      tendsto_qPlus.eventually (Metric.ball_mem_nhds p₀ hR'_pos)
    have hevM : ∀ᶠ u in 𝓝 (0 : ℝ), dist (qMinus u) p₀ < R' :=
      tendsto_qMinus.eventually (Metric.ball_mem_nhds p₀ hR'_pos)
    have hevBoth := hevP.and hevM
    rw [Metric.eventually_nhds_iff] at hevBoth
    rcases hevBoth with ⟨ε, hε, hε'⟩
    have hu_pos : 0 < ε / 2 := half_pos hε
    have hu_ne : ε / 2 ≠ 0 := ne_of_gt hu_pos
    have hdist_both := hε' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact half_lt_self hε)
    have hct_pos : 0 < catT (ε / 2) := by rw [← catT_zero]; exact catT_strictMono hu_pos
    have hget_mem : ∀ q : E 3, q ∈ catM ∩ (P₃ : Set (E 3)) → dist q p₀ < R' → 0 < q 3 →
        ∃ a ∈ Set.Ioo 0 s₁, γ i₀ a = q := by
      intro q hqM hqd hq3
      have hq_ball : q ∈ Metric.ball p₀ r :=
        lt_of_lt_of_le hqd (le_trans (min_le_left _ _) hR_le)
      have hmemU := hcov ⟨hqM, hq_ball⟩
      rw [Set.mem_iUnion] at hmemU
      rcases hmemU with ⟨i, a, ha, hγa⟩
      by_cases hi : i = i₀
      · subst hi
        have ha_ne0 : a ≠ 0 := by
          intro h0; rw [h0, hspec.2.1] at hγa
          have := congr_arg (fun z : E 3 => z 3) hγa
          simp [p₀] at this
          linarith
        have ha_lt : a < s₁ := by
          by_contra hge
          push Not at hge
          have := hr₁' a ⟨hge, ha.2⟩
          rw [hγa] at this
          linarith [min_le_right R r₁]
        exact ⟨a, ⟨lt_of_le_of_ne ha.1 (Ne.symm ha_ne0), ha_lt⟩, hγa⟩
      · have hle0 := hR_neg i (huniq i hi) a ha
          (by rw [hγa]; exact lt_of_lt_of_le hqd (min_le_left _ _))
        rw [hγa] at hle0
        linarith
    rcases hget_mem (qPlus (ε / 2)) (qPlus_mem hu_ne).1 hdist_both.1
      (by simpa [qPlus] using hct_pos) with ⟨a, ha, hγa⟩
    rcases hget_mem (qMinus (ε / 2)) (qMinus_mem hu_ne).1 hdist_both.2
      (by simpa [qMinus] using hct_pos) with ⟨b, hb, hγb⟩
    have ha2 : 0 < γ i₀ a 2 := by
      rw [hγa]; simpa [qPlus] using h₃_pos hu_ne
    have hb2 : γ i₀ b 2 < 0 := by
      rw [hγb]; simpa [qMinus] using neg_lt_zero.mpr (h₃_pos hu_ne)
    have hcont2 : ContinuousOn (fun s => γ i₀ s 2) (Set.Icc 0 δ) :=
      (proj_contDiff 2).continuous.comp_continuousOn hspec.1
    have hex_zero : ∃ c ∈ Set.Ioo 0 s₁, γ i₀ c 2 = 0 := by
      rcases le_or_gt a b with hab | hba
      · have hsub : Set.Icc a b ⊆ Set.Icc 0 δ :=
          Set.Icc_subset_Icc (le_of_lt ha.1) (le_trans (le_of_lt hb.2) hs₁.2)
        have h0 : (0 : ℝ) ∈ Set.Icc (γ i₀ b 2) (γ i₀ a 2) := ⟨le_of_lt hb2, le_of_lt ha2⟩
        rcases intermediate_value_Icc' hab (hcont2.mono hsub) h0 with ⟨c, hc, hc0⟩
        exact ⟨c, ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩, hc0⟩
      · have hsub : Set.Icc b a ⊆ Set.Icc 0 δ :=
          Set.Icc_subset_Icc (le_of_lt hb.1) (le_trans (le_of_lt ha.2) hs₁.2)
        have h0 : (0 : ℝ) ∈ Set.Icc (γ i₀ b 2) (γ i₀ a 2) := ⟨le_of_lt hb2, le_of_lt ha2⟩
        rcases intermediate_value_Icc (le_of_lt hba) (hcont2.mono hsub) h0 with ⟨c, hc, hc0⟩
        exact ⟨c, ⟨lt_of_lt_of_le hb.1 hc.1, lt_of_le_of_lt hc.2 ha.2⟩, hc0⟩
    rcases hex_zero with ⟨c, hc, hc2⟩
    have hc_mem := (hspec.2.2.1 c ⟨hc.1, le_trans (le_of_lt hc.2) hs₁.2⟩).1
    have hc3_pos : 0 < γ i₀ c 3 := hpos3 c ⟨hc.1, le_of_lt hc.2⟩
    have hcP := (mem_P₃_iff (γ i₀ c)).mp hc_mem.2
    let u' := catU (γ i₀ c 3)
    have hu'_eq : catT u' = γ i₀ c 3 := catT_catU hc_mem.1.1
    have hu'_ne : u' ≠ 0 := by
      intro h0; rw [h0, catT_zero] at hu'_eq; linarith
    have hcM := hc_mem.1.2
    rw [hcP.1, hcP.2, hc2] at hcM
    have hsq2 : (Real.sqrt 2 * γ i₀ c 3) ^ 2 = 2 * catT u' ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hu'_eq]
    have hbad : Real.cosh u' - 1 - 2 * catT u' ^ 2 = 0 := by
      have : 1 ^ 2 + (Real.sqrt 2 * γ i₀ c 3) ^ 2 + 0 ^ 2 = Real.cosh u' := hcM
      linarith [hsq2]
    linarith [cosh_sub_one_sub_two_catT_sq_pos hu'_ne]
  · have hall : ∀ i : Fin m, w i = -vPlus := by
      intro i
      rcases hw_dich i with h | h
      · exact False.elim (hex ⟨i, h⟩)
      · exact h
    have hevP : ∀ᶠ u in 𝓝 (0 : ℝ), dist (qPlus u) p₀ < R :=
      tendsto_qPlus.eventually (Metric.ball_mem_nhds p₀ hR_pos)
    rw [Metric.eventually_nhds_iff] at hevP
    rcases hevP with ⟨ε, hε, hε'⟩
    have hu_pos : 0 < ε / 2 := half_pos hε
    have hu_ne : ε / 2 ≠ 0 := ne_of_gt hu_pos
    have hdist : dist (qPlus (ε / 2)) p₀ < R :=
      hε' (by rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact half_lt_self hε)
    have hmemU := hcov ⟨(qPlus_mem hu_ne).1, lt_of_lt_of_le hdist hR_le⟩
    rw [Set.mem_iUnion] at hmemU
    rcases hmemU with ⟨i, a, ha, hγa⟩
    have hle0 := hR_neg i (hall i) a ha (by rwa [hγa])
    rw [hγa] at hle0
    have hct_pos : 0 < catT (ε / 2) := by rw [← catT_zero]; exact catT_strictMono hu_pos
    simp [qPlus] at hle0
    linarith

theorem disproof_all :
    ¬ (NonIsolatedProperty ∨ EqualAnglesProperty ∨ DistinctTangentsProperty) := by
  rintro (h1 | h2 | h3)
  · exact not_nonIsolatedProperty h1
  · exact not_equalAnglesProperty h2
  · exact not_distinctTangentsProperty h3

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447001.main) :=
  OMA_Helpers.disproof_all
