import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1

/-!
## A finite-ball version of the layer problem

Separate the slope estimate on the unscaled graph from the construction
of approximations on finite balls. For each fixed small scale the residual
only needs to tend to zero. The normal derivative error need only be
controlled on a tube of width eight. Neither monotonicity nor a tail
condition is required of the approximations.

The model for the estimates is del Pino, Kowalczyk and Wei,
arXiv 0806.3141, (4.31)-(4.32) and section 10. The uniform formulation
below for the graph data in this particular step is an open input.
The compactness step is exactly the independent one of reduction R2.
-/

-- Reduction DeGiorgi.DeGiorgi_ge_nine.R2.H1.R1.H2.R1 of step DeGiorgi.DeGiorgi_ge_nine.R2.H1.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1_H2_R1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Gradient Topology

/-- Quadratic slope growth of the unscaled minimal graph. -/
def H1 : Prop :=
  ∀ (F : ℝ^8 → ℝ) (g : ℝ → ℝ) (σ C R₀ : ℝ),
    (let u : ℝ^8 → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (i.castAdd 4))^2)
    let v : ℝ^8 → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (Fin.natAdd 4 i))^2)
    let F0 : ℝ^8 → ℝ := fun x =>
      ‖x‖^3 * g (Real.arctan (v x / u x))
    ContDiff ℝ ⊤ F ∧ (∃ x, F x ≠ 0) ∧
    (∀ x y, u x = u y → v x = v y → F x = F y) ∧
    (∀ x y, u x = v y → v x = u y → F x = -F y) ∧
    (∀ x, 0 < u x → u x < v x → 0 < F x) ∧
    (∀ x, (∑ i : Fin 8, fderiv ℝ
      (fun y => (Real.sqrt (1 + ‖gradient F y‖^2))⁻¹ • gradient F y) x
        (EuclideanSpace.single i 1) i) = 0) ∧
    ContDiffOn ℝ 2 g (Set.Icc (Real.pi/4) (Real.pi/2)) ∧
    g (Real.pi/4) = 0 ∧ deriv g (Real.pi/2) = 0 ∧ deriv g (Real.pi/4) = 1 ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2), 0 < g θ ∧ 0 < deriv g θ) ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2),
      21*g θ*(Real.sin (2*θ))^3 / Real.sqrt (9*(g θ)^2 + (deriv g θ)^2) +
        deriv (fun t => deriv g t*(Real.sin (2*t))^3 /
          Real.sqrt (9*(g t)^2 + (deriv g t)^2)) θ = 0) ∧
    0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧ 0 < R₀ ∧
    (∀ x, 0 < u x → u x < v x → R₀ < ‖x‖ →
      F0 x ≤ F x ∧ F x ≤ F0 x + C / ‖x‖^σ * min (F0 x) 1)) →
    ∃ K : ℝ, 0 < K ∧ ∀ y, ‖gradient F y‖ ≤ K * (1 + ‖y‖^2)

/-- Finite-ball approximation at fixed scale, using a closest graph point. -/
def H2 : Prop :=
  ∀ (F : ℝ^8 → ℝ) (g : ℝ → ℝ) (σ C R₀ : ℝ),
    (let u : ℝ^8 → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (i.castAdd 4))^2)
    let v : ℝ^8 → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (Fin.natAdd 4 i))^2)
    let F0 : ℝ^8 → ℝ := fun x =>
      ‖x‖^3 * g (Real.arctan (v x / u x))
    ContDiff ℝ ⊤ F ∧ (∃ x, F x ≠ 0) ∧
    (∀ x y, u x = u y → v x = v y → F x = F y) ∧
    (∀ x y, u x = v y → v x = u y → F x = -F y) ∧
    (∀ x, 0 < u x → u x < v x → 0 < F x) ∧
    (∀ x, (∑ i : Fin 8, fderiv ℝ
      (fun y => (Real.sqrt (1 + ‖gradient F y‖^2))⁻¹ • gradient F y) x
        (EuclideanSpace.single i 1) i) = 0) ∧
    ContDiffOn ℝ 2 g (Set.Icc (Real.pi/4) (Real.pi/2)) ∧
    g (Real.pi/4) = 0 ∧ deriv g (Real.pi/2) = 0 ∧ deriv g (Real.pi/4) = 1 ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2), 0 < g θ ∧ 0 < deriv g θ) ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2),
      21*g θ*(Real.sin (2*θ))^3 / Real.sqrt (9*(g θ)^2 + (deriv g θ)^2) +
        deriv (fun t => deriv g t*(Real.sin (2*t))^3 /
          Real.sqrt (9*(g t)^2 + (deriv g t)^2)) θ = 0) ∧
    0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧ 0 < R₀ ∧
    (∀ x, 0 < u x → u x < v x → R₀ < ‖x‖ →
      F0 x ≤ F x ∧ F x ≤ F0 x + C / ‖x‖^σ * min (F0 x) 1)) →
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ α : ℝ, 0 < α → α < a →
      ∀ k : ℕ, ∃ V : ℝ^9 → ℝ,
      ContDiffOn ℝ 2 V (Metric.ball 0 ((k:ℝ)+1)) ∧ V 0 = 0 ∧
      ∀ x : ℝ^9, ‖x‖ < (k:ℝ)+1 →
        |(Δ V) x + V x - (V x)^3| ≤ 1 / ((k:ℝ)+1) ∧
        (x 0 = 0 → V (-x) = V x) ∧
        ∃ z : ℝ^9,
          let y : ℝ^8 := WithLp.toLp 2 (fun j : Fin 8 => α * z j.succ)
          let t := Real.tanh (dist x z / Real.sqrt 2)
          α * z 0 = F y ∧
          (∀ b : ℝ^9, α * b 0 = F (WithLp.toLp 2 (fun j : Fin 8 => α * b j.succ)) →
            dist x z ≤ dist x b) ∧
          |(|V x|) - t| ≤ 1/40 ∧
          (dist x z ≤ 8 →
            |(1 + ‖y‖^2) * (fderiv ℝ V x (EuclideanSpace.single 0 1) -
              (1 - t^2) / (Real.sqrt 2 * Real.sqrt (1 + ‖gradient F y‖^2)))| ≤ M * α)

/-- Interior compactness, with no derivative sign or graph assumptions. -/
def H3 : Prop := ∀ (C : ℝ) (v : ℕ → ℝ^9 → ℝ),
    (∀ k, ContDiffOn ℝ 2 (v k) (Metric.ball 0 ((k:ℝ)+1))) →
    (∀ (k : ℕ) (x : ℝ^9), ‖x‖ < (k:ℝ)+1 → |v k x| ≤ C ∧ |(Δ (v k)) x + v k x - (v k x)^3| ≤ 1/((k:ℝ)+1)) →
    ∃ (u : ℝ^9 → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ DeGiorgi.IsBoundedSolution u ∧
      ∀ x, Tendsto (fun k => v (φ k) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun k => fderiv ℝ (v (φ k)) x (EuclideanSpace.single 0 1)) atTop
          (𝓝 (fderiv ℝ u x (EuclideanSpace.single 0 1)))


/-- A fixed tube of radius eight works for all the scales used below. -/
lemma tail_tanh {s : ℝ} (hs : 8 ≤ s) : 9/10 ≤ Real.tanh (s / Real.sqrt 2) := by
  let z := s / Real.sqrt 2
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hz : 4 ≤ z := (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by linarith)
  have he : 5 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hi : Real.exp (-z) ≤ 1/5 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  change 9/10 ≤ Real.tanh z
  rw [Real.tanh_eq, le_div_iff₀ (by positivity : 0 < Real.exp z + Real.exp (-z))]
  linarith

lemma tail_value {s v : ℝ} (hs : 8 ≤ s)
    (h : |(|v|) - Real.tanh (s / Real.sqrt 2)| ≤ 1/40) :
    7/8 ≤ |v| := by
  linarith [tail_tanh hs,(abs_le.mp h).1]

lemma control_value {s v : ℝ}
    (h : |(|v|) - Real.tanh (s / Real.sqrt 2)| ≤ 1/40) :
    |v| ≤ 2 := by
  linarith [(abs_le.mp h).2,Real.tanh_lt_one (s / Real.sqrt 2)]

/-- The factor 1+|y|² cancels between the normal component and the
error. The bound is pointwise positive, uniformly quantitative at zero. -/
lemma vertical_lower {K M α w g s d v : ℝ}
    (hK : 0 < K) (hw : 1 ≤ w) (hg : g ≤ K * w) (hg0 : 0 ≤ g)
    (hα : (2 * (K+1)) * (M * α) ≤ 1/20)
    (hv : |v| < 5/6) (hclose : |(|v|) - Real.tanh (s / Real.sqrt 2)| ≤ 1/40)
    (herr : |w * (d - (1 - (Real.tanh (s / Real.sqrt 2))^2) /
      (Real.sqrt 2 * Real.sqrt (1 + g^2)))| ≤ M * α) :
    1/10 ≤ (2 * (K+1)) * w * d := by
  let t := Real.tanh (s / Real.sqrt 2)
  let L := 2 * (K+1)
  let D := Real.sqrt 2 * Real.sqrt (1 + g^2)
  have ht : t^2 ≤ (9/10 : ℝ)^2 := by
    have hu : t ≤ 9/10 := by dsimp [t]; linarith [(abs_le.mp hclose).1]
    have hl : -(9/10) ≤ t := by dsimp [t]; linarith [(abs_le.mp hclose).2,abs_nonneg v]
    nlinarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hroot : Real.sqrt (1 + g^2) ≤ 1 + g := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + g^2)]
  have hden : D ≤ L * w := by
    have h2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := mul_le_mul h2 hroot (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    dsimp [D,L]; nlinarith
  have hf : 0 ≤ (1-t^2)/D := div_nonneg (by linarith) hD.le
  have hmain := mul_le_mul_of_nonneg_right hden hf
  rw [mul_div_cancel₀ _ hD.ne'] at hmain
  have hneg : -(M*α) ≤ w * (d - (1-t^2)/D) := (abs_le.mp herr).1
  change L * (M * α) ≤ 1/20 at hα
  change 1/10 ≤ L*w*d
  linarith [mul_le_mul_of_nonneg_left hneg hL.le]

theorem main : H1 → H2 → H3 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1.H2 := by
  intro slope build compact F g σ C R₀ data
  obtain ⟨K,hK,hgrad⟩ := slope F g σ C R₀ data
  obtain ⟨a,M,ha,hM,approx⟩ := build F g σ C R₀ data
  have hF0 : F 0 = 0 := by
    have h := data.2.2.2.1 0 0 (by simp) (by simp)
    linarith
  let L := 2 * (K+1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min a ((1/20) / (L*M)),8,lt_min ha (by positivity),by norm_num,?_⟩
  intro α hα hsmall
  have err : L * (M * α) ≤ 1/20 := by
    have := (lt_div_iff₀ (by positivity : 0 < L*M)).mp (lt_min_iff.mp hsmall).2
    linarith
  choose v smooth zero info using approx α hα (lt_min_iff.mp hsmall).1
  have bounds (k : ℕ) (x : ℝ^9) (hx : ‖x‖ < (k:ℝ)+1) :
      |v k x| ≤ 2 ∧ |(Δ (v k)) x + v k x - (v k x)^3| ≤ 1 / ((k:ℝ)+1) := by
    obtain ⟨res,_,z,_,_,close,_⟩ := info k x hx
    exact ⟨control_value close,res⟩
  obtain ⟨U,φ,hφ,hU,conv⟩ := compact 2 v smooth bounds
  have inside (x : ℝ^9) : ∀ᶠ k in atTop, ‖x‖ < (φ k:ℝ)+1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop ‖x‖]
      with k hk
    have hl : ‖x‖ ≤ (φ k:ℝ) := hk
    linarith
  have core (k : ℕ) (x : ℝ^9) (hx : ‖x‖ < (k:ℝ)+1) (hv : |v k x| < 5/6) :
      0 ≤ fderiv ℝ (v k) x (EuclideanSpace.single 0 1) ∧
      (x = 0 → 1/10 ≤ L * fderiv ℝ (v k) x (EuclideanSpace.single 0 1)) := by
    obtain ⟨_,_,z,_,near,close,jet⟩ := info k x hx
    let y : ℝ^8 := WithLp.toLp 2 (fun j : Fin 8 => α * z j.succ)
    have hd : dist x z ≤ 8 := by
      by_contra! h
      linarith [tail_value h.le close]
    have hw : 1 ≤ 1 + ‖y‖^2 := by nlinarith [sq_nonneg ‖y‖]
    have lower := vertical_lower hK hw (hgrad y) (norm_nonneg _) err hv close (jet hd)
    change 1/10 ≤ L * (1 + ‖y‖^2) * fderiv ℝ (v k) x (EuclideanSpace.single 0 1) at lower
    constructor
    · exact nonneg_of_mul_nonneg_right (le_trans (by norm_num) lower) (by positivity)
    · intro he
      subst x
      have hzero : α * (0 : ℝ^9) 0 =
          F (WithLp.toLp 2 (fun j : Fin 8 => α * (0 : ℝ^9) j.succ)) := by
        simp only [PiLp.zero_apply, mul_zero]
        exact hF0.symm
      have hz := near 0 hzero
      rw [dist_self] at hz
      have heq : z = 0 := (dist_eq_zero.mp (le_antisymm hz dist_nonneg)).symm
      have hy : y = 0 := by ext j; simp [y,heq]
      simpa [hy] using lower
  obtain ⟨B,hB⟩ := hU.bounded
  refine ⟨U,B,hU.regular,hB,hU.solution,?_,?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique (conv 0).1 (by simpa only [zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  · intro x hx
    exact tendsto_nhds_unique (conv (-x)).1
      ((conv x).1.congr' ((inside x).mono fun k hk => ((info _ x hk).2.1 hx).symm))
  · intro x far
    apply ge_of_tendsto (conv x).1.abs
    filter_upwards [inside x] with k hk
    obtain ⟨_,_,z,hz,_,close,_⟩ := info _ x hk
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 7/8) (tail_value (far z hz) close)
  · have hlim : 1/10 ≤ L * fderiv ℝ U 0 (EuclideanSpace.single 0 1) := by
      apply ge_of_tendsto ((conv 0).2.const_mul L)
      filter_upwards [inside 0] with k hk
      exact (core _ 0 hk (by rw [zero]; norm_num)).2 rfl
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hlim) hL.le
  · intro x hx
    apply ge_of_tendsto (conv x).2
    filter_upwards [inside x, (conv x).1.abs.eventually (gt_mem_nhds
      (show |U x| < 5/6 by linarith))] with k hk hv
    exact (core _ x hk hv).1

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1_H2_R1
