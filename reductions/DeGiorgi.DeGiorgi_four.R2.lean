import FormalConjectures.Paper.DeGiorgi

-- Reduction DeGiorgi.DeGiorgi_four.R2 of De Giorgi's conjecture — DeGiorgi four
-- Credit: @FroggyHarry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the open core, weakened from R1: instead of the limits being 1 and -1, it only asks that the
-- supremum of u along lines in the first coordinate is bounded below by a positive constant (depending
-- on u). The value 1 is then proved here by a Dini and almost-minimum argument (one_le_sup), the upper
-- bound by the maximum principle (le_one), the limit at minus infinity by reflection.
-- H2 is Savin's theorem (Annals of Math. 169, 2009) in dimension 4.
-- Adapted lemmas: strictMono_line, bddAbove_line, bddBelow_line, tendsto_line_atTop, tendsto_line_atBot,
-- the reflection lemmas and limit_atBot come from the merged reduction DeGiorgi_eight.R2 (PR 50513 by
-- mucoucah, which credits Robert Beathard and Lettucrisp), with 8 replaced by 4. second_le_of_localMax,
-- line_hasDeriv and line_hasDeriv2 come from the merged proof of DeGiorgi_eight.R2.H1 (PR 55380 by
-- daniel-henslowe); laplacian_le_of_localMax is a local version of second_le_of_max from that proof.

namespace OMA.R_DeGiorgi_DeGiorgi_four_R2

open Filter Topology InnerProductSpace
open scoped Laplacian

/-- Open core: for a bounded solution in dimension 4 with positive first partial derivative, the
supremum along lines in the first coordinate direction is bounded below by a positive constant. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 4) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin 4),
      δ ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))

/-- Savin's theorem in dimension 4. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 4) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 4),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atBot (𝓝 (-1))) →
    DeGiorgi.HasHyperplaneLevelSets u

/- Strict monotonicity of `u` along every line in the first coordinate direction. -/
lemma strictMono_line
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu_pos : DeGiorgi.HasPositiveDeriv u)
    (x : EuclideanSpace ℝ (Fin 4)) :
    StrictMono (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  refine strictMono_of_deriv_pos fun t => ?_
  have hpos : 0 < lineDeriv ℝ u (x + t • e₀) e₀ := hu_pos (x + t • e₀)
  have hshift :
      deriv (fun s : ℝ => u (x + s • e₀)) (t + 0) =
      deriv (fun s : ℝ => u (x + (t + s) • e₀)) 0 :=
    (deriv_comp_const_add (f := fun s : ℝ => u (x + s • e₀)) t 0).symm
  rw [add_zero] at hshift
  have hfun :
      (fun s : ℝ => u (x + (t + s) • e₀)) =
      (fun s : ℝ => u ((x + t • e₀) + s • e₀)) := by
    funext s
    rw [add_smul, add_assoc]
  rw [hshift, hfun]
  exact hpos

/- The values of a bounded solution along a line are bounded above. -/
lemma bddAbove_line
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : EuclideanSpace ℝ (Fin 4)) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (le_abs_self _).trans (hC _)

/- The values of a bounded solution along a line are bounded below. -/
lemma bddBelow_line
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : EuclideanSpace ℝ (Fin 4)) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨-C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC _)).1

/- The limit at plus infinity along the first coordinate exists and is the supremum over the line. -/
lemma tendsto_line_atTop
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atTop
      (𝓝 (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))) :=
  tendsto_atTop_ciSup (strictMono_line hu_pos x).monotone (bddAbove_line hu x)

/- The limit at minus infinity along the first coordinate exists and is the infimum over the line. -/
lemma tendsto_line_atBot
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atBot
      (𝓝 (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))) :=
  tendsto_atBot_ciInf (strictMono_line hu_pos x).monotone (bddBelow_line hu x)

section Reflect

open InnerProductSpace
open scoped Laplacian

lemma negCLM_apply (y : EuclideanSpace ℝ (Fin 4)) :
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y = -y := by
  simp

/- The Laplacian commutes with the point reflection (technique of laplacian_comp_proj in
proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean by Lettucrisp). -/
lemma laplacian_comp_neg {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (Δ (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))
    (EuclideanSpace.basisFun (Fin 4) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 4) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 4),
      iteratedFDeriv ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) x w =
        iteratedFDeriv ℝ 2 u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x) ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) ∘ w) := by
    intro w
    have h := (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) ∘ ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ i]) =
      fun k => (-1 : ℝ) • (![EuclideanSpace.basisFun (Fin 4) ℝ i,
        EuclideanSpace.basisFun (Fin 4) ℝ i] : Fin 2 → EuclideanSpace ℝ (Fin 4)) k := by
    funext k
    simp [negCLM_apply]
  rw [negCLM_apply, hw]
  have h3 := (iteratedFDeriv ℝ 2 u (-x)).map_smul_univ (fun _ : Fin 2 => (-1 : ℝ))
    ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ i]
  simp only [Fin.prod_univ_two, mul_neg, mul_one, neg_neg, one_smul] at h3
  exact h3

/- The reflected function `y ↦ -u (-y)` is again a bounded solution. -/
lemma reflect_solution {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))) := by
  have hreg : ContDiff ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) := hu.regular.comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).contDiff
  refine ⟨hreg.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    refine ⟨C, fun y => ?_⟩
    have h := hC (-y)
    simpa [negCLM_apply] using h
  · intro y
    have h1 : (Δ (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) y) = Δ u (-y) := laplacian_comp_neg hu.regular y
    have h2 := hu.solution (-y)
    rw [laplacian_neg]
    simp only [Pi.neg_apply, Function.comp_apply, h1, negCLM_apply]
    linear_combination (-1 : ℝ) * h2

/- The reflected function `y ↦ -u (-y)` again has positive first partial derivative. -/
lemma reflect_pos {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) : DeGiorgi.HasPositiveDeriv (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))) := by
  intro x
  have hud : DifferentiableAt ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x) :=
    (hu.regular.differentiable (by norm_num)) ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x)
  have h1 : HasFDerivAt (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) ((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) x :=
    HasFDerivAt.comp x hud.hasFDerivAt (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt
  have h2 : HasFDerivAt (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))) (-((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))) x := h1.neg
  rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
  have h3 := hp ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x)
  rw [hud.lineDeriv_eq_fderiv] at h3
  simpa [negCLM_apply] using h3

end Reflect

/-- One-dimensional second derivative test with a quadratic penalty. -/
lemma second_le_of_localMax {h h' : ℝ → ℝ} {c eps a b : ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : HasDerivAt h' c 0)
    (hmax : IsLocalMax (fun t : ℝ => h t - eps * (a + b * t + t ^ 2)) 0) : c ≤ 2 * eps := by
  by_contra hc
  push Not at hc
  set k : ℝ → ℝ := fun t : ℝ => h t - eps * (a + b * t + t ^ 2) with hk
  have hk1 : ∀ t, HasDerivAt k (h' t - eps * (b + 2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a + b * t + t ^ 2) (b + 2 * t) t := by
      have h2 := ((hasDerivAt_id t).const_mul b).const_add a
      have h3 := (hasDerivAt_pow 2 t)
      have h4 := h2.add h3
      convert h4 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact (hh t).sub (h1.const_mul eps)
  have hdk : deriv k = fun t => h' t - eps * (b + 2 * t) := funext fun t => (hk1 t).deriv
  have hk2 : HasDerivAt (fun t : ℝ => h' t - eps * (b + 2 * t)) (c - eps * 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => b + 2 * t) 2 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add b
      convert h2 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact hh'.sub (h1.const_mul eps)
  have hdd : deriv (deriv k) 0 = c - eps * 2 := by
    rw [hdk]
    exact hk2.deriv
  have hd0 : deriv k 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin k 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; linarith) hd0 (hk1 0).continuousAt
  have hconst : k =ᶠ[𝓝 0] fun _ => k 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv (deriv k) 0 = 0 := by
    have h1 := hconst.deriv.deriv_eq
    rw [h1]
    simp
  rw [hdd] at h0
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma line_hasDeriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))

lemma line_hasDeriv2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))
  have h3 := h2.clm_apply (hasDerivAt_const t v)
  simpa using h3

/- Local second-order test: at a local maximum of `f - c * |x - z0|^2` the Laplacian is at most `8 * c`. -/
lemma laplacian_le_of_localMax {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ}
    {z0 z1 : EuclideanSpace ℝ (Fin 4)}
    (hmax : IsLocalMax (fun z => f z - c * ‖z - z0‖ ^ 2) z1) : Δ f z1 ≤ 8 * c := by
  have hsec : ∀ i : Fin 4, iteratedFDeriv ℝ 2 f z1
      ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ i] ≤ 2 * c := by
    intro i
    set v := EuclideanSpace.basisFun (Fin 4) ℝ i with hvdef
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hh := line_hasDeriv hf z1 v
    have hh' := line_hasDeriv2 hf z1 v 0
    simp only [zero_smul, add_zero] at hh'
    refine second_le_of_localMax (a := ‖z1 - z0‖ ^ 2) (b := 2 * inner ℝ (z1 - z0) v) hh hh' ?_
    have hcont : ContinuousAt (fun t : ℝ => z1 + t • v) 0 := by fun_prop
    have hmax' : IsLocalMax (fun z => f z - c * ‖z - z0‖ ^ 2) (z1 + (0 : ℝ) • v) := by
      simpa using hmax
    have hcomp : IsLocalMax (fun t : ℝ => f (z1 + t • v) - c * ‖z1 + t • v - z0‖ ^ 2) 0 :=
      hcont.tendsto.eventually hmax'
    have hn : ∀ t : ℝ, ‖z1 + t • v - z0‖ ^ 2 =
        ‖z1 - z0‖ ^ 2 + 2 * inner ℝ (z1 - z0) v * t + t ^ 2 := by
      intro t
      have h : z1 + t • v - z0 = (z1 - z0) + t • v := by abel
      rw [h, norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    simpa only [hn] using hcomp
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 4) ℝ)) z1]
  calc _ ≤ ∑ _i : Fin 4, 2 * c := Finset.sum_le_sum fun i _ => hsec i
    _ = 8 * c := by simp; ring

/- If `f ≤ M` on the unit ball about `z0` and `f z0 > M - 2 * ε`, some nearby point has value at least
`f z0` and Laplacian at most `32 * ε`. -/
lemma exists_almost_max {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ 2 f) {M ε : ℝ}
    (hε : 0 < ε) (z0 : EuclideanSpace ℝ (Fin 4))
    (hM : ∀ z ∈ Metric.closedBall z0 1, f z ≤ M) (h0 : M - 2 * ε < f z0) :
    ∃ z1 ∈ Metric.closedBall z0 1, f z0 ≤ f z1 ∧ Δ f z1 ≤ 32 * ε := by
  have hcont : Continuous fun z => f z - 4 * ε * ‖z - z0‖ ^ 2 := by
    have := hf.continuous
    fun_prop
  obtain ⟨z1, hz1, hmax⟩ := (isCompact_closedBall z0 (1 : ℝ)).exists_isMaxOn
    ⟨z0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  have hle := hmax (Metric.mem_closedBall_self (x := z0) zero_le_one)
  simp only [Set.mem_ofPred_eq, sub_self, norm_zero] at hle
  have hsq : 0 ≤ ‖z1 - z0‖ ^ 2 := sq_nonneg _
  have hpen : 0 ≤ 4 * ε * ‖z1 - z0‖ ^ 2 := by positivity
  have hle' : f z0 ≤ f z1 - 4 * ε * ‖z1 - z0‖ ^ 2 := by
    have : f z0 - 4 * ε * 0 ^ 2 = f z0 := by ring
    linarith
  have hin : z1 ∈ Metric.ball z0 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra hcon
    push Not at hcon
    have h1 : (1 : ℝ) ≤ ‖z1 - z0‖ ^ 2 := by nlinarith
    have h2 := hM z1 hz1
    have h3 : 4 * ε * 1 ≤ 4 * ε * ‖z1 - z0‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  refine ⟨z1, hz1, by linarith, ?_⟩
  have hloc : IsLocalMax (fun z => f z - 4 * ε * ‖z - z0‖ ^ 2) z1 :=
    hmax.isLocalMax (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hin)
      Metric.ball_subset_closedBall)
  have := laplacian_le_of_localMax hf hloc
  linarith

/- Maximum principle in dimension 4. -/
lemma le_one {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : EuclideanSpace ℝ (Fin 4)) : u x ≤ 1 := by
  obtain ⟨C, hC⟩ := hu.bounded
  have hb : BddAbove (Set.range u) := ⟨C, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hC y)⟩
  by_contra hcon
  push Not at hcon
  set M := ⨆ y, u y with hMdef
  have hM : 1 < M := hcon.trans_le (le_ciSup hb x)
  set ε := (M - 1) / 100 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨z0, hz0⟩ := exists_lt_of_lt_ciSup (show M - ε < ⨆ y, u y by linarith)
  obtain ⟨z1, -, h1, h2⟩ := exists_almost_max hu.regular hεpos z0
    (fun z _ => le_ciSup hb z) (by linarith : M - 2 * ε < u z0)
  have hs := hu.solution z1
  have hp : 1 + 99 * ε < u z1 := by linarith
  have hfac : 99 * ε * 2 ≤ (u z1 - 1) * (u z1 * (u z1 + 1)) :=
    mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
  nlinarith

/- Key step: uniform positivity of the upper limit forces it to be at least `1`. Along the first
coordinate the solution increases to its supremum, uniformly from below on compact sets (Dini), so a
shifted copy of `u` almost attains its minimum in a unit ball; the equation there gives `m ≤ m ^ 3`. -/
lemma one_le_sup {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, δ ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
    (x : EuclideanSpace ℝ (Fin 4)) :
    1 ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℝ) with he
  have hbs : BddBelow (Set.range fun y => ⨆ t : ℝ, u (y + t • e)) :=
    ⟨δ, by rintro _ ⟨y, rfl⟩; exact h y⟩
  set m := ⨅ y, ⨆ t : ℝ, u (y + t • e) with hm
  have hδm : δ ≤ m := le_ciInf h
  have hms : ∀ y, m ≤ ⨆ t : ℝ, u (y + t • e) := fun y => ciInf_le hbs y
  suffices hm1 : 1 ≤ m from hm1.trans (hms x)
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < m := hδ.trans_le hδm
  have hη : 0 < m - m ^ 3 := by
    have h0 : 0 < m * (1 - m) * (1 + m) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : m * (1 - m) * (1 + m) = m - m ^ 3 := by ring
    linarith
  obtain ⟨ε, hεpos, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧ ε * 100 ≤ m - m ^ 3 :=
    ⟨min (1 / 100) ((m - m ^ 3) / 100), lt_min (by norm_num) (by linarith), min_le_left _ _, by
      have := min_le_right (1 / 100 : ℝ) ((m - m ^ 3) / 100); linarith⟩
  obtain ⟨x0, hx0⟩ := exists_lt_of_ciInf_lt
    (show (⨅ y, ⨆ t : ℝ, u (y + t • e)) < m + ε by linarith)
  have hcu := hu.regular.continuous
  obtain ⟨T, hT⟩ := (isCompact_closedBall x0 (1 : ℝ)).elim_directed_cover
    (fun t : ℝ => {y | m - ε < u (y + t • e)})
    (fun t => isOpen_lt continuous_const (by fun_prop))
    (by
      intro y _
      obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup ((by linarith : m - ε < m).trans_le (hms y))
      exact Set.mem_iUnion.2 ⟨t, ht⟩)
    (Monotone.directed_le (by
      intro a b hab y hy
      exact lt_of_lt_of_le hy ((strictMono_line hp y).monotone hab)))
  have hball : ∀ z ∈ Metric.closedBall (x0 + T • e) 1, (-u) z ≤ -(m - ε) := by
    intro z hz
    have hz' : z - T • e ∈ Metric.closedBall x0 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have : z - T • e - x0 = z - (x0 + T • e) := by abel
      rwa [this]
    have h1 : m - ε < u (z - T • e + T • e) := hT hz'
    rw [sub_add_cancel] at h1
    change -u z ≤ -(m - ε)
    linarith
  have hx0T : u (x0 + T • e) < m + ε := (le_ciSup (bddAbove_line hu x0) T).trans_lt hx0
  -- M = -(m - ε), and -u (x0 + T e) > -(m + ε) = M - 2 ε
  obtain ⟨z1, hz1, h1, h2⟩ := exists_almost_max hu.regular.neg hεpos (x0 + T • e) hball
    (by change -(m - ε) - 2 * ε < -u (x0 + T • e); linarith)
  have h3 := hball z1 hz1
  have hsol := hu.solution z1
  have hlap : (Δ (-u)) z1 = -(Δ u z1) := by rw [laplacian_neg]; rfl
  change Δ (-u) z1 ≤ 32 * ε at h2
  rw [hlap] at h2
  change -u (x0 + T • e) ≤ -u z1 at h1
  change -u z1 ≤ -(m - ε) at h3
  set p := u z1 with hpdef
  have hlo : m - ε ≤ p := by linarith
  have hhi : p ≤ m + ε := by linarith
  have hpp : p - p ^ 3 ≤ 32 * ε := by linarith
  have hp0 : -1 ≤ p := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hq : |1 - (p ^ 2 + p * m + m ^ 2)| ≤ 13 := by
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (p + m), sq_nonneg p, sq_nonneg m]
  have hd : |p - m| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
  have hmul : |(p - m) * (1 - (p ^ 2 + p * m + m ^ 2))| ≤ ε * 13 := by
    rw [abs_mul]
    exact mul_le_mul hd hq (abs_nonneg _) hεpos.le
  have hexp : (p - m) * (1 - (p ^ 2 + p * m + m ^ 2)) = (p - p ^ 3) - (m - m ^ 3) := by ring
  rw [hexp] at hmul
  have := (abs_le.1 hmul).1
  linarith

lemma limit_atTop (h1 : H1) {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, h⟩ := h1 u hu hp
  have heq : (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) = 1 :=
    le_antisymm (ciSup_le fun t => le_one hu _) (one_le_sup hu hp hδ h x)
  have ht := tendsto_line_atTop hu hp x
  rwa [heq] at ht

lemma limit_atBot (h1 : H1) {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) atBot
      (𝓝 (-1)) := by
  have h := limit_atTop h1 (reflect_solution hu) (reflect_pos hu hp) (-x)
  have h2 := h.neg.comp tendsto_neg_atBot_atTop
  refine h2.congr (fun t => ?_)
  simp only [Function.comp_apply, Pi.neg_apply, negCLM_apply, neg_neg]
  congr 1
  module

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_four := by
  intro h1 h2
  unfold DeGiorgi.DeGiorgi_conclusion
  intro u hu
  exact h2 u hu.1 hu.2 (fun x => ⟨limit_atTop h1 hu.1 hu.2 x, limit_atBot h1 hu.1 hu.2 x⟩)

end OMA.R_DeGiorgi_DeGiorgi_four_R2
