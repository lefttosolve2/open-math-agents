import OMAStatements.S_mo_382474

-- Problem: Poincaré's Lemma in the space of tempered distributions
-- Upstream: formal-conjectures statements/mo-382474.lean:0 (declaration OMA.S_mo_382474.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace PL

section general

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- integral of `g` along `t ↦ x + t • e` over `t ∈ s`. -/
def lineInt (s : Set ℝ) (e : E) (g : E → F) (x : E) : F := ∫ t in s, g (x + t • e)

/-! Group A: calculus of line integrals -/

lemma A_one_add_sq_le {e : E} (he : ‖e‖ = 1) (y : E) (t : ℝ) :
    1 + t ^ 2 ≤ (1 + ‖y + t • e‖) ^ 2 * (1 + ‖y‖) ^ 2 := by
  have hte : ‖t • e‖ = |t| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h1 : |t| ≤ ‖y + t • e‖ + ‖y‖ := by
    rw [← hte]
    calc ‖t • e‖ = ‖(y + t • e) - y‖ := by congr 1; abel
      _ ≤ ‖y + t • e‖ + ‖y‖ := norm_sub_le _ _
  have ha := abs_nonneg t
  have hb := norm_nonneg (y + t • e)
  have hc := norm_nonneg y
  have h2 : 1 + |t| ≤ (1 + ‖y + t • e‖) * (1 + ‖y‖) := by nlinarith
  have h3 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t]
  calc 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := h3
    _ ≤ ((1 + ‖y + t • e‖) * (1 + ‖y‖)) ^ 2 := by gcongr
    _ = (1 + ‖y + t • e‖) ^ 2 * (1 + ‖y‖) ^ 2 := by ring

lemma A_decay {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : SchwartzMap E G)
    {e : E} (he : ‖e‖ = 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : E) (t : ℝ),
      ‖h (y + t • e)‖ ≤ M * (1 + ‖y‖) ^ 2 * (1 + t ^ 2)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : E, (1 + ‖z‖) ^ 2 * ‖h z‖ ≤ M := by
    refine ⟨2 ^ 2 * (Finset.Iic ((2 : ℕ), (0 : ℕ))).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) h, fun z => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
      le_rfl le_rfl h z
    rwa [norm_iteratedFDeriv_zero] at this
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨M, hM0, fun y t => ?_⟩
  have key := A_one_add_sq_le he y t
  have hz := hM (y + t • e)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hpos]
  calc ‖h (y + t • e)‖ * (1 + t ^ 2)
      ≤ ‖h (y + t • e)‖ * ((1 + ‖y + t • e‖) ^ 2 * (1 + ‖y‖) ^ 2) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = ((1 + ‖y + t • e‖) ^ 2 * ‖h (y + t • e)‖) * (1 + ‖y‖) ^ 2 := by ring
    _ ≤ M * (1 + ‖y‖) ^ 2 := mul_le_mul_of_nonneg_right hz (by positivity)

lemma A_continuous_line {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : SchwartzMap E G) (e y : E) : Continuous (fun t : ℝ => h (y + t • e)) :=
  h.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))

lemma integrable_line (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    Integrable (fun t : ℝ => g (x + t • e)) := by
  obtain ⟨M, -, hM⟩ := A_decay g he
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (M * (1 + ‖x‖) ^ 2))
    (A_continuous_line g e x).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun t => hM x t)

lemma lineInt_add (s : Set ℝ) (g h : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    lineInt s e (⇑(g + h)) x = lineInt s e g x + lineInt s e h x := by
  simp only [lineInt, add_apply]
  exact integral_add (integrable_line g he x).restrict (integrable_line h he x).restrict

lemma lineInt_smul (s : Set ℝ) (c : ℝ) (g : SchwartzMap E F) (e : E) (x : E) :
    lineInt s e (⇑(c • g)) x = c • lineInt s e g x := by
  simp only [lineInt, smul_apply]
  exact integral_smul c _

lemma hasFDerivAt_lineInt (s : Set ℝ) (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    HasFDerivAt (lineInt s e g) (lineInt s e (SchwartzMap.fderivCLM ℝ E F g) x) x := by
  obtain ⟨M, hM0, hM⟩ := A_decay (SchwartzMap.fderivCLM ℝ E F g) he
  unfold lineInt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict s)
    (F := fun y t => g (y + t • e))
    (F' := fun y t => SchwartzMap.fderivCLM ℝ E F g (y + t • e))
    (bound := fun t => M * (2 + ‖x‖) ^ 2 * (1 + t ^ 2)⁻¹) (Metric.ball_mem_nhds x one_pos)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun y => (A_continuous_line g e y).aestronglyMeasurable)
  · exact (integrable_line g he x).restrict
  · exact (A_continuous_line (SchwartzMap.fderivCLM ℝ E F g) e x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t y hy => ?_)
    refine (hM y t).trans ?_
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      have h1 : dist y x < 1 := Metric.mem_ball.1 hy
      rw [dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' y x
      linarith
    have h3 : 1 + ‖y‖ ≤ 2 + ‖x‖ := by linarith
    have h4 : 0 ≤ 1 + ‖y‖ := by positivity
    have h5 : (1 + ‖y‖) ^ 2 ≤ (2 + ‖x‖) ^ 2 := by gcongr
    have h6 : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    gcongr
  · exact (integrable_inv_one_add_sq.const_mul _).restrict
  · refine Filter.Eventually.of_forall (fun t y _ => ?_)
    show HasFDerivAt (fun y => g (y + t • e)) (SchwartzMap.fderivCLM ℝ E F g (y + t • e)) y
    rw [SchwartzMap.fderivCLM_apply, hasFDerivAt_comp_add_right]
    exact (g.differentiableAt).hasFDerivAt

lemma A_fderiv_lineInt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (s : Set ℝ) (g : SchwartzMap E G) {e : E} (he : ‖e‖ = 1) :
    fderiv ℝ (lineInt s e g) = lineInt s e (SchwartzMap.fderivCLM ℝ E G g) := by
  funext x
  exact (hasFDerivAt_lineInt s g he x).fderiv

lemma A_contDiff_nat (s : Set ℝ) {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (g : SchwartzMap E G), ContDiff ℝ n (lineInt s e g) := by
  induction n with
  | zero =>
    intro G _ _ _ g
    exact contDiff_zero.2
      (Differentiable.continuous (fun x => (hasFDerivAt_lineInt s g he x).differentiableAt))
  | succ n ih =>
    intro G _ _ _ g
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_lineInt s g he x).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [A_fderiv_lineInt s g he]
      exact ih _ _

lemma contDiff_lineInt (s : Set ℝ) (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) :
    ContDiff ℝ ∞ (lineInt s e g) := by
  exact contDiff_infty.2 (fun n => A_contDiff_nat s he n F g)

lemma A_norm_iter_le (s : Set ℝ) {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (g : SchwartzMap E G) (x : E),
      ‖iteratedFDeriv ℝ n (lineInt s e g) x‖ ≤ ∫ t in s, ‖iteratedFDeriv ℝ n g (x + t • e)‖ := by
  induction n with
  | zero =>
    intro G _ _ _ g x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_integral_le_integral_norm _
  | succ n ih =>
    intro G _ _ _ g x
    have h1 : ‖iteratedFDeriv ℝ (n + 1) (lineInt s e g) x‖ =
        ‖iteratedFDeriv ℝ n (lineInt s e (SchwartzMap.fderivCLM ℝ E G g)) x‖ := by
      rw [← A_fderiv_lineInt s g he]
      exact norm_iteratedFDeriv_fderiv.symm
    have h2 : ∀ y : E, ‖iteratedFDeriv ℝ (n + 1) (⇑g) y‖ =
        ‖iteratedFDeriv ℝ n (⇑(SchwartzMap.fderivCLM ℝ E G g)) y‖ := by
      intro y
      have h3 : (⇑(SchwartzMap.fderivCLM ℝ E G g)) = fderiv ℝ (⇑g) := by
        funext z
        exact SchwartzMap.fderivCLM_apply ℝ g z
      rw [h3]
      exact norm_iteratedFDeriv_fderiv.symm
    rw [h1]
    simp_rw [h2]
    exact ih _ _ x

lemma norm_iteratedFDeriv_lineInt_le (s : Set ℝ) (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (lineInt s e g) x‖ ≤ ∫ t in s, ‖iteratedFDeriv ℝ n g (x + t • e)‖ := by
  exact A_norm_iter_le s he n F g x

/-! Group B: decay estimates, translation invariance, fundamental theorem of calculus -/

lemma integral_decay (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (s : Set ℝ)
    (hs : MeasurableSet s) (x : E) (c r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t ∈ s, r ≤ ‖x + t • e‖ ∧ |t - c| ≤ ‖x + t • e‖) (k n : ℕ) :
    r ^ k * ∫ t in s, ‖iteratedFDeriv ℝ n g (x + t • e)‖ ≤
      2 ^ (k + 4) * ((Finset.Iic (k + 2, n)).sup (schwartzSeminormFamily ℝ E F)) g := by
  set S := ((Finset.Iic (k + 2, n)).sup (schwartzSeminormFamily ℝ E F)) g with hS
  have hS0 : 0 ≤ S := apply_nonneg _ _
  have hpt : ∀ t ∈ s, r ^ k * ‖iteratedFDeriv ℝ n g (x + t • e)‖ ≤
      2 ^ (k + 2) * S * (1 + (t - c) ^ 2)⁻¹ := by
    intro t ht
    obtain ⟨h1, h2⟩ := h t ht
    set y := x + t • e
    have hb : (1 + ‖y‖) ^ (k + 2) * ‖iteratedFDeriv ℝ n g y‖ ≤ 2 ^ (k + 2) * S :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 2, n)) le_rfl le_rfl g y
    have hpos : 0 < 1 + (t - c) ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hpos]
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
    have hq : 1 + (t - c) ^ 2 ≤ (1 + ‖y‖) ^ 2 := by
      have : (t - c) ^ 2 = |t - c| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (t - c)]
    have hrk : r ^ k ≤ (1 + ‖y‖) ^ k := pow_le_pow_left₀ hr (by linarith) k
    calc r ^ k * ‖iteratedFDeriv ℝ n g y‖ * (1 + (t - c) ^ 2)
        ≤ (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n g y‖ * (1 + ‖y‖) ^ 2 := by gcongr
      _ = (1 + ‖y‖) ^ (k + 2) * ‖iteratedFDeriv ℝ n g y‖ := by ring
      _ ≤ 2 ^ (k + 2) * S := hb
  have hint : Integrable (fun t : ℝ => 2 ^ (k + 2) * S * (1 + (t - c) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right c).const_mul _
  have hval : ∫ t : ℝ, 2 ^ (k + 2) * S * (1 + (t - c) ^ 2)⁻¹ = 2 ^ (k + 2) * S * Real.pi := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) c,
      integral_univ_inv_one_add_sq]
  rw [← integral_const_mul]
  calc ∫ t in s, r ^ k * ‖iteratedFDeriv ℝ n g (x + t • e)‖
      ≤ ∫ t in s, 2 ^ (k + 2) * S * (1 + (t - c) ^ 2)⁻¹ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall
            (fun t => mul_nonneg (pow_nonneg hr _) (norm_nonneg _))
        · exact hint.integrableOn
        · exact (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall hpt)
    _ ≤ ∫ t : ℝ, 2 ^ (k + 2) * S * (1 + (t - c) ^ 2)⁻¹ := by
        apply setIntegral_le_integral hint
        exact Filter.Eventually.of_forall (fun t => by positivity)
    _ = 2 ^ (k + 2) * S * Real.pi := hval
    _ ≤ 2 ^ (k + 4) * S := by
        have h4 : (2 : ℝ) ^ (k + 4) = 2 ^ (k + 2) * 4 := by ring
        rw [h4]
        have := mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) (k + 2)) hS0
        nlinarith [Real.pi_le_four]

lemma lineInt_univ_add_smul (g : E → F) (e x : E) (c : ℝ) :
    lineInt univ e g (x + c • e) = lineInt univ e g x := by
  unfold lineInt
  rw [Measure.restrict_univ]
  have hx : ∀ t : ℝ, x + c • e + t • e = x + (t + c) • e := fun t => by
    rw [add_smul]; abel
  simp_rw [hx]
  exact integral_add_right_eq_self (fun t => g (x + t • e)) c

lemma lineInt_Iic_add_Ioi (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    lineInt (Iic 0) e g x + lineInt (Ioi 0) e g x = lineInt univ e g x := by
  unfold lineInt
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrable_line g he x).integrableOn (integrable_line g he x).integrableOn, Iic_union_Ioi]

lemma B_hasDerivAt_line (g : SchwartzMap E F) (e x : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (x + t • e)) (fderiv ℝ g (x + t • e) e) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact (g.differentiableAt.hasFDerivAt).comp_hasDerivAt t h1

lemma B_integrable_fderiv_line (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    Integrable (fun t : ℝ => fderiv ℝ g (x + t • e) e) := by
  have := integrable_line (SchwartzMap.evalCLM ℝ E F e (SchwartzMap.fderivCLM ℝ E F g)) he x
  simpa using this

lemma integral_Iic_fderiv_apply (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    ∫ t in Iic (0 : ℝ), fderiv ℝ g (x + t • e) e = g x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (x + t • e)) (fderiv ℝ g (x + t • e) e) t :=
    B_hasDerivAt_line g e x
  have hint : Integrable (fun t : ℝ => fderiv ℝ g (x + t • e) e) :=
    B_integrable_fderiv_line g he x
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun t _ => hd t)
    hint.integrableOn (integrable_line g he x).integrableOn
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hint.integrableOn hlim]
  simp

lemma integral_fderiv_apply_line (g : SchwartzMap E F) {e : E} (he : ‖e‖ = 1) (x : E) :
    ∫ t : ℝ, fderiv ℝ g (x + t • e) e = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable (B_hasDerivAt_line g e x)
    (B_integrable_fderiv_line g he x) (integrable_line g he x)

end general

/-! The cut-off `θ` -/

/-- a fixed bump on `ℝ` -/
def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- a smooth compactly supported function with integral one -/
def theta : SchwartzMap ℝ ℝ :=
  (bump0.hasCompactSupport_normed (μ := volume)).toSchwartzMap bump0.contDiff_normed

lemma theta_apply (s : ℝ) : theta s = bump0.normed volume s := rfl

lemma integral_theta : ∫ s, theta s = 1 := by
  simp only [theta_apply]
  exact bump0.integral_normed

section real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! Group C: the operator `P` -/

lemma P_smooth {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    ContDiff ℝ ∞ (fun x => theta (inner ℝ x e) * lineInt univ e φ x) := by
  have h1 : ContDiff ℝ ∞ (fun x : E => theta (inner ℝ x e)) :=
    (theta.smooth ⊤).comp (contDiff_id.inner ℝ contDiff_const)
  exact h1.mul (contDiff_lineInt univ φ he)

lemma C2_norm_iteratedFDeriv_theta_inner_le {e : E} (he : ‖e‖ = 1) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => theta (inner ℝ x e)) x‖ ≤
      ‖iteratedFDeriv ℝ i theta (inner ℝ x e)‖ := by
  have hfun : (fun x : E => theta (inner ℝ x e)) = (theta : ℝ → ℝ) ∘ (innerSL ℝ e) := by
    funext y
    simp [real_inner_comm]
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ (theta.smooth ⊤) x
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖innerSL ℝ e‖ = 1 := by rw [innerSL_apply_norm, he]
  simp [hL, real_inner_comm]

lemma C2_orth {e : E} (he : ‖e‖ = 1) (x : E) (t : ℝ) :
    ‖x - inner ℝ x e • e‖ ≤ ‖x + t • e‖ ∧ |t - (- inner ℝ x e)| ≤ ‖x + t • e‖ := by
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he]; norm_num
  constructor
  · have hdec : x + t • e = (x - inner ℝ x e • e) + (inner ℝ x e + t) • e := by
      rw [add_smul]; abel
    have horth : inner ℝ (x - inner ℝ x e • e) ((inner ℝ x e + t) • e) = (0 : ℝ) := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, hee]
      simp
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [← hdec] at h
    nlinarith [norm_nonneg (x - inner ℝ x e • e), norm_nonneg (x + t • e),
      norm_nonneg ((inner ℝ x e + t) • e)]
  · have h1 : inner ℝ (x + t • e) e = inner ℝ x e + t := by
      rw [inner_add_left, inner_smul_left, hee]; simp
    have h2 := abs_real_inner_le_norm (x + t • e) e
    rw [h1, he, mul_one] at h2
    calc |t - (- inner ℝ x e)| = |inner ℝ x e + t| := by ring_nf
      _ ≤ ‖x + t • e‖ := h2

lemma C2_norm_le {e : E} (he : ‖e‖ = 1) (x : E) (k : ℕ) :
    ‖x‖ ^ k ≤ 2 ^ k * (|inner ℝ x e| ^ k + ‖x - inner ℝ x e • e‖ ^ k) := by
  set a := |inner ℝ x e|
  set b := ‖x - inner ℝ x e • e‖
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hx : ‖x‖ ≤ 2 * max a b := by
    have : x = (x - inner ℝ x e • e) + inner ℝ x e • e := by abel
    calc ‖x‖ = ‖(x - inner ℝ x e • e) + inner ℝ x e • e‖ := by rw [← this]
      _ ≤ b + a := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ ≤ 2 * max a b := by
        have := le_max_left a b
        have := le_max_right a b
        linarith
  calc ‖x‖ ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
    _ = 2 ^ k * (max a b) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]
          have := pow_nonneg ha k
          linarith
        · rw [max_eq_left h]
          have := pow_nonneg hb k
          linarith

lemma P_bound {e : E} (he : ‖e‖ = 1) :
    ∀ n : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (φ : SchwartzMap E ℝ) (x : E),
      ‖x‖ ^ n.1 * ‖iteratedFDeriv ℝ n.2
        (fun x => theta (inner ℝ x e) * lineInt univ e φ x) x‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ E ℝ) φ := by
  rintro ⟨k, m⟩
  refine ⟨Finset.Iic (k + 2, m), ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * 2 ^ k *
    (SchwartzMap.seminorm ℝ k i theta * 2 ^ 4 + SchwartzMap.seminorm ℝ 0 i theta * 2 ^ (k + 4)),
    by positivity, ?_⟩
  intro φ x
  dsimp only
  set S := (Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ) φ with hS
  have hS0 : 0 ≤ S := apply_nonneg _ _
  have hf : ContDiff ℝ ∞ (fun x : E => theta (inner ℝ x e)) :=
    (theta.smooth ⊤).comp (contDiff_id.inner ℝ contDiff_const)
  have hg : ContDiff ℝ ∞ (lineInt univ e (⇑φ)) := contDiff_lineInt univ φ he
  have hL := norm_iteratedFDeriv_mul_le hf hg x (n := m) (by exact_mod_cast le_top)
  set a := |inner ℝ x e|
  set b := ‖x - inner ℝ x e • e‖
  have hb : 0 ≤ b := norm_nonneg _
  have hx := C2_norm_le he x k
  have hcond : ∀ t ∈ (univ : Set ℝ), b ≤ ‖x + t • e‖ ∧ |t - (- inner ℝ x e)| ≤ ‖x + t • e‖ :=
    fun t _ => C2_orth he x t
  have hsup : ∀ j ≤ m, ∀ l ≤ k, (Finset.Iic (l + 2, j)).sup (schwartzSeminormFamily ℝ E ℝ) φ ≤ S := by
    intro j hj l hl
    have hsub : Finset.Iic (l + 2, j) ⊆ Finset.Iic (k + 2, m) :=
      Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, hj⟩)
    exact Finset.sup_mono (f := schwartzSeminormFamily ℝ E ℝ) hsub φ
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => theta (inner ℝ x e) * lineInt univ e φ x) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x : E => theta (inner ℝ x e)) x‖ *
          ‖iteratedFDeriv ℝ (m - i) (lineInt univ e (⇑φ)) x‖ :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), ‖x‖ ^ k * ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x : E => theta (inner ℝ x e)) x‖ *
          ‖iteratedFDeriv ℝ (m - i) (lineInt univ e (⇑φ)) x‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * 2 ^ k *
          (SchwartzMap.seminorm ℝ k i theta * 2 ^ 4 +
            SchwartzMap.seminorm ℝ 0 i theta * 2 ^ (k + 4)) * S := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        set I := ∫ t in (univ : Set ℝ), ‖iteratedFDeriv ℝ (m - i) φ (x + t • e)‖ with hI
        have hI0 : 0 ≤ I := setIntegral_nonneg MeasurableSet.univ (fun t _ => norm_nonneg _)
        set D := ‖iteratedFDeriv ℝ i theta (inner ℝ x e)‖ with hD
        have hD0 : 0 ≤ D := norm_nonneg _
        have h1 := C2_norm_iteratedFDeriv_theta_inner_le he i x
        have h2 : ‖iteratedFDeriv ℝ (m - i) (lineInt univ e (⇑φ)) x‖ ≤ I :=
          norm_iteratedFDeriv_lineInt_le univ φ he (m - i) x
        have h3 : a ^ k * D ≤ SchwartzMap.seminorm ℝ k i theta := by
          have := SchwartzMap.le_seminorm ℝ k i theta (inner ℝ x e)
          rwa [Real.norm_eq_abs] at this
        have h4 : D ≤ SchwartzMap.seminorm ℝ 0 i theta :=
          SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ theta i (inner ℝ x e)
        have h5 : I ≤ 2 ^ 4 * S := by
          have := integral_decay φ he univ MeasurableSet.univ x (- inner ℝ x e) b hb hcond 0 (m - i)
          rw [pow_zero, one_mul] at this
          refine this.trans ?_
          gcongr
          exact hsup (m - i) (Nat.sub_le m i) 0 (Nat.zero_le k)
        have h6 : b ^ k * I ≤ 2 ^ (k + 4) * S := by
          have := integral_decay φ he univ MeasurableSet.univ x (- inner ℝ x e) b hb hcond k (m - i)
          refine this.trans ?_
          gcongr
          exact hsup (m - i) (Nat.sub_le m i) k le_rfl
        have hc : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
        have hak : 0 ≤ a ^ k := pow_nonneg (abs_nonneg _) k
        have hbk : 0 ≤ b ^ k := pow_nonneg hb k
        have hs1 : 0 ≤ SchwartzMap.seminorm ℝ k i theta := apply_nonneg _ _
        have hs2 : 0 ≤ SchwartzMap.seminorm ℝ 0 i theta := apply_nonneg _ _
        calc ‖x‖ ^ k * ((m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun x : E => theta (inner ℝ x e)) x‖ *
              ‖iteratedFDeriv ℝ (m - i) (lineInt univ e (⇑φ)) x‖)
            ≤ (2 ^ k * (a ^ k + b ^ k)) * ((m.choose i : ℝ) * D * I) := by
              gcongr
          _ = (m.choose i : ℝ) * 2 ^ k * ((a ^ k * D) * I + D * (b ^ k * I)) := by ring
          _ ≤ (m.choose i : ℝ) * 2 ^ k * (SchwartzMap.seminorm ℝ k i theta * (2 ^ 4 * S) +
                SchwartzMap.seminorm ℝ 0 i theta * (2 ^ (k + 4) * S)) := by
              gcongr
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_mul]

/-- `P φ x = θ(⟪x, e⟫) ∫ φ(x + t e) dt` -/
def P (e : E) (he : ‖e‖ = 1) : SchwartzMap E ℝ →L[ℝ] SchwartzMap E ℝ :=
  SchwartzMap.mkCLM (fun φ x => theta (inner ℝ x e) * lineInt univ e φ x)
    (fun φ ψ x => by
      simp only [lineInt_add univ φ ψ he x]
      ring)
    (fun c φ x => by
      simp only [lineInt_smul univ c φ e x, smul_eq_mul, RingHom.id_apply]
      ring)
    (P_smooth he) (P_bound he)

lemma P_apply {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) (x : E) :
    P e he φ x = theta (inner ℝ x e) * lineInt univ e φ x := rfl

/-- the line integrals of `P φ` and `φ` agree -/
lemma lineInt_P {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) (x : E) :
    lineInt univ e (P e he φ) x = lineInt univ e φ x := by
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h : ∀ t : ℝ, P e he φ (x + t • e) = theta (inner ℝ x e + t) * lineInt univ e φ x := by
    intro t
    rw [P_apply, lineInt_univ_add_smul, inner_add_left, real_inner_smul_left, hee, mul_one]
  have h2 : ∫ t : ℝ, theta (inner ℝ x e + t) = 1 := by
    rw [integral_add_left_eq_self (fun t : ℝ => theta t) (inner ℝ x e)]
    exact integral_theta
  show (∫ t in univ, P e he φ (x + t • e)) = lineInt univ e φ x
  rw [Measure.restrict_univ]
  simp_rw [h]
  rw [integral_mul_const, h2, one_mul]

/-! Group D: the operator `J` -/

lemma J_smooth {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    ContDiff ℝ ∞ (fun x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x) := by
  exact contDiff_lineInt (Iic 0) (φ - P e he φ) he

lemma D_norm_add_smul_sq {e : E} (he : ‖e‖ = 1) (x : E) (t : ℝ) :
    ‖x + t • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * (t * inner ℝ x e) + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

lemma D_line_bounds {e : E} (he : ‖e‖ = 1) (x : E) (t : ℝ) (h : 0 ≤ t * inner ℝ x e) :
    ‖x‖ ≤ ‖x + t • e‖ ∧ |t - 0| ≤ ‖x + t • e‖ := by
  have hsq := D_norm_add_smul_sq he x t
  have h1 : ‖x‖ ^ 2 ≤ ‖x + t • e‖ ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : |t| ^ 2 ≤ ‖x + t • e‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖x‖]
  rw [sub_zero]
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1,
    (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp h2⟩

lemma D_lineInt_sub (s : Set ℝ) (g h : SchwartzMap E ℝ) {e : E} (he : ‖e‖ = 1) (x : E) :
    lineInt s e (⇑(g - h)) x = lineInt s e g x - lineInt s e h x := by
  have hgh : g - h = g + (-1 : ℝ) • h := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hgh, lineInt_add s g _ he x, lineInt_smul s (-1) h e x, neg_one_smul, sub_eq_add_neg]

lemma D_J_fun_eq {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    (fun x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x) =
      -(lineInt (Ioi 0) e (⇑(φ - P e he φ))) := by
  funext x
  have h0 : lineInt univ e (⇑(φ - P e he φ)) x = 0 := by
    rw [D_lineInt_sub univ φ (P e he φ) he x, lineInt_P he φ x, sub_self]
  have h1 := lineInt_Iic_add_Ioi (φ - P e he φ) he x
  rw [h0] at h1
  rw [Pi.neg_apply]
  exact eq_neg_of_add_eq_zero_left h1

lemma D_P_seminorm_bound {e : E} (he : ‖e‖ = 1) (S : Finset (ℕ × ℕ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ : SchwartzMap E ℝ,
      (S.sup (schwartzSeminormFamily ℝ E ℝ)) (P e he φ) ≤
        C * (s.sup (schwartzSeminormFamily ℝ E ℝ)) φ := by
  have hp := schwartz_withSeminorms ℝ E ℝ
  have hcont : Continuous ((S.sup (schwartzSeminormFamily ℝ E ℝ)).comp (P e he).toLinearMap) :=
    (hp.finset_sups.continuous_seminorm S).comp (P e he).continuous
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp _ hcont
  refine ⟨s, C, C.2, fun φ => ?_⟩
  have h := Seminorm.le_def.mp hC φ
  simpa [NNReal.smul_def] using h

lemma J_bound {e : E} (he : ‖e‖ = 1) :
    ∀ n : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (φ : SchwartzMap E ℝ) (x : E),
      ‖x‖ ^ n.1 * ‖iteratedFDeriv ℝ n.2
        (fun x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x) x‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ E ℝ) φ := by
  intro n
  obtain ⟨k, m⟩ := n
  obtain ⟨s', C', hC'0, hC'⟩ := D_P_seminorm_bound he (Finset.Iic (k + 2, m))
  refine ⟨Finset.Iic (k + 2, m) ∪ s', 2 ^ (k + 4) * (1 + C'), by positivity, fun φ x => ?_⟩
  have hdecay : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m
        (fun x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x) x‖ ≤
        2 ^ (k + 4) * ((Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ))
          (φ - P e he φ) := by
    rcases le_or_gt (inner ℝ x e) 0 with hxe | hxe
    · calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m
            (fun x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x) x‖
          ≤ ‖x‖ ^ k * ∫ t in Iic 0, ‖iteratedFDeriv ℝ m (⇑(φ - P e he φ)) (x + t • e)‖ := by
            gcongr
            exact norm_iteratedFDeriv_lineInt_le (Iic 0) (φ - P e he φ) he m x
        _ ≤ _ := integral_decay (φ - P e he φ) he (Iic 0) measurableSet_Iic x 0 ‖x‖
            (norm_nonneg x)
            (fun t ht => D_line_bounds he x t (mul_nonneg_of_nonpos_of_nonpos ht hxe)) k m
    · rw [D_J_fun_eq he φ, iteratedFDeriv_neg_apply, norm_neg]
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (lineInt (Ioi 0) e (⇑(φ - P e he φ))) x‖
          ≤ ‖x‖ ^ k * ∫ t in Ioi 0, ‖iteratedFDeriv ℝ m (⇑(φ - P e he φ)) (x + t • e)‖ := by
            gcongr
            exact norm_iteratedFDeriv_lineInt_le (Ioi 0) (φ - P e he φ) he m x
        _ ≤ _ := integral_decay (φ - P e he φ) he (Ioi 0) measurableSet_Ioi x 0 ‖x‖
            (norm_nonneg x)
            (fun t ht => D_line_bounds he x t (mul_nonneg (le_of_lt ht) hxe.le)) k m
  have hsub : ((Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ)) (φ - P e he φ) ≤
      ((Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ)) φ +
        ((Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ)) (P e he φ) :=
    map_sub_le_add _ _ _
  have hmono1 : ((Finset.Iic (k + 2, m)).sup (schwartzSeminormFamily ℝ E ℝ)) φ ≤
      ((Finset.Iic (k + 2, m) ∪ s').sup (schwartzSeminormFamily ℝ E ℝ)) φ :=
    Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) φ
  have hmono2 : (s'.sup (schwartzSeminormFamily ℝ E ℝ)) φ ≤
      ((Finset.Iic (k + 2, m) ∪ s').sup (schwartzSeminormFamily ℝ E ℝ)) φ :=
    Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) φ
  have hPb := hC' φ
  calc _ ≤ _ := hdecay
    _ ≤ 2 ^ (k + 4) * (((Finset.Iic (k + 2, m) ∪ s').sup (schwartzSeminormFamily ℝ E ℝ)) φ +
          C' * ((Finset.Iic (k + 2, m) ∪ s').sup (schwartzSeminormFamily ℝ E ℝ)) φ) := by
        gcongr
        exact hsub.trans (add_le_add hmono1 (hPb.trans (mul_le_mul_of_nonneg_left hmono2 hC'0)))
    _ = _ := by ring

/-- `J φ x = ∫_{t ≤ 0} (φ - P φ)(x + t e) dt` -/
def J (e : E) (he : ‖e‖ = 1) : SchwartzMap E ℝ →L[ℝ] SchwartzMap E ℝ :=
  SchwartzMap.mkCLM (fun φ x => lineInt (Iic 0) e (⇑(φ - P e he φ)) x)
    (fun φ ψ x => by
      simp only [map_add]
      rw [show φ + ψ - (P e he φ + P e he ψ) = (φ - P e he φ) + (ψ - P e he ψ) by abel]
      exact lineInt_add _ _ _ he x)
    (fun c φ x => by
      simp only [map_smul, RingHom.id_apply]
      rw [show c • φ - c • P e he φ = c • (φ - P e he φ) by rw [smul_sub]]
      exact lineInt_smul _ c _ e x)
    (J_smooth he) (J_bound he)

lemma J_apply {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) (x : E) :
    J e he φ x = lineInt (Iic 0) e (⇑(φ - P e he φ)) x := rfl

/-! Group E: identities -/

/-- directional derivative on Schwartz space, as in the statement -/
def dir (v : E) : SchwartzMap E ℝ →L[ℝ] SchwartzMap E ℝ :=
  (SchwartzMap.evalCLM ℝ E ℝ v).comp (SchwartzMap.fderivCLM ℝ E ℝ)

lemma dir_apply (v : E) (φ : SchwartzMap E ℝ) (x : E) : dir v φ x = fderiv ℝ φ x v := rfl

lemma E_lineInt_fderivCLM_apply (s : Set ℝ) (g : SchwartzMap E ℝ) {e : E} (he : ‖e‖ = 1)
    (x v : E) :
    lineInt s e (⇑(SchwartzMap.fderivCLM ℝ E ℝ g)) x v = lineInt s e (dir v g) x := by
  unfold lineInt
  rw [ContinuousLinearMap.integral_apply
    ((integrable_line (SchwartzMap.fderivCLM ℝ E ℝ g) he x).integrableOn)]
  simp only [dir_apply, SchwartzMap.fderivCLM_apply]

lemma E_fderiv_lineInt_apply (s : Set ℝ) (g : SchwartzMap E ℝ) {e : E} (he : ‖e‖ = 1)
    (x v : E) : fderiv ℝ (lineInt s e g) x v = lineInt s e (dir v g) x := by
  rw [(hasFDerivAt_lineInt s g he x).fderiv]
  exact E_lineInt_fderivCLM_apply s g he x v

lemma dir_J {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    dir e (J e he φ) = φ - P e he φ := by
  ext x
  rw [dir_apply]
  change fderiv ℝ (lineInt (Iic 0) e ⇑(φ - P e he φ)) x e = _
  rw [E_fderiv_lineInt_apply _ _ he]
  unfold lineInt
  simp only [dir_apply]
  exact integral_Iic_fderiv_apply _ he x

lemma P_dir {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    P e he (dir e φ) = 0 := by
  ext x
  rw [P_apply, zero_apply]
  unfold lineInt
  simp only [dir_apply, Measure.restrict_univ]
  rw [integral_fderiv_apply_line φ he x, mul_zero]

lemma J_dir {e : E} (he : ‖e‖ = 1) (φ : SchwartzMap E ℝ) :
    J e he (dir e φ) = φ := by
  ext x
  rw [J_apply, P_dir, sub_zero]
  unfold lineInt
  simp only [dir_apply]
  exact integral_Iic_fderiv_apply φ he x

lemma dir_P_of_inner {e v : E} (he : ‖e‖ = 1) (hv : inner ℝ v e = 0) (φ : SchwartzMap E ℝ) :
    dir v (P e he φ) = P e he (dir v φ) := by
  ext x
  rw [dir_apply, P_apply]
  have hθ := (theta.differentiableAt (x := inner ℝ x e)).hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const e x))
  have hL := hasFDerivAt_lineInt univ φ he x
  have h := hθ.mul hL
  change fderiv ℝ ((theta ∘ fun y => inner ℝ (id y) e) * lineInt univ e φ) x v = _
  rw [h.fderiv]
  simp [hv, E_lineInt_fderivCLM_apply univ φ he x v]

lemma dir_J_of_inner {e v : E} (he : ‖e‖ = 1) (hv : inner ℝ v e = 0) (φ : SchwartzMap E ℝ) :
    dir v (J e he φ) = J e he (dir v φ) := by
  ext x
  rw [dir_apply, J_apply]
  change fderiv ℝ (lineInt (Iic 0) e ⇑(φ - P e he φ)) x v = _
  rw [E_fderiv_lineInt_apply _ _ he, map_sub, dir_P_of_inner he hv]

end real

end PL

namespace PL

open OMA.S_mo_382474

lemma unitv_norm (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ = 1 := by
  rw [EuclideanSpace.norm_single, norm_one]

lemma unitv_inner {i j : Fin 3} (h : i ≠ j) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ) : Space) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, if_neg h]
  simp

theorem poincare (f : VectorDistribution) (hf : curl f = 0) :
    ∃ u : ScalarDistribution, OMA.S_mo_382474.gradient u = f := by
  let e : Fin 3 → Space := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ = 1 := fun i => unitv_norm i
  have ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0 := fun i j h => unitv_inner h
  have hpd : ∀ (i : Fin 3) (T : ScalarDistribution) (φ : SchwartzMap Space ℝ),
      partialDerivative i T φ = -(T (dir (e i) φ)) := fun i T φ => rfl
  have hc : ∀ (k : Fin 3) (φ : SchwartzMap Space ℝ), curl f k φ = 0 := by
    intro k φ
    rw [hf]
    rfl
  have c0 : ∀ φ, f 2 (dir (e 1) φ) = f 1 (dir (e 2) φ) := by
    intro φ
    have h := hc 0 φ
    simp only [curl, Matrix.cons_val_zero, ContinuousLinearMap.sub_apply, hpd] at h
    linarith
  have c1 : ∀ φ, f 0 (dir (e 2) φ) = f 2 (dir (e 0) φ) := by
    intro φ
    have h := hc 1 φ
    simp only [curl, Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearMap.sub_apply,
      hpd] at h
    linarith
  have c2 : ∀ φ, f 1 (dir (e 0) φ) = f 0 (dir (e 1) φ) := by
    intro φ
    have h := hc 2 φ
    simp only [curl, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons, ContinuousLinearMap.sub_apply, hpd] at h
    linarith
  let P0 := P (e 0) (he 0)
  let P1 := P (e 1) (he 1)
  let J0 := J (e 0) (he 0)
  let J1 := J (e 1) (he 1)
  let J2 := J (e 2) (he 2)
  let u : ScalarDistribution :=
    -((f 0).comp J0) - (f 1).comp (J1.comp P0) - (f 2).comp (J2.comp (P1.comp P0))
  have hu : ∀ φ, u φ = -(f 0 (J0 φ)) - f 1 (J1 (P0 φ)) - f 2 (J2 (P1 (P0 φ))) := fun φ => rfl
  have h0 : ∀ φ, -(u (dir (e 0) φ)) = f 0 φ := by
    intro φ
    rw [hu]
    have a1 : J0 (dir (e 0) φ) = φ := J_dir (he 0) φ
    have a2 : P0 (dir (e 0) φ) = 0 := P_dir (he 0) φ
    rw [a1, a2, map_zero, map_zero, map_zero, map_zero, map_zero]
    ring
  have h1 : ∀ φ, -(u (dir (e 1) φ)) = f 1 φ := by
    intro φ
    rw [hu]
    have a1 : J0 (dir (e 1) φ) = dir (e 1) (J0 φ) :=
      (dir_J_of_inner (he 0) (ho 1 0 (by decide)) φ).symm
    have a2 : P0 (dir (e 1) φ) = dir (e 1) (P0 φ) :=
      (dir_P_of_inner (he 0) (ho 1 0 (by decide)) φ).symm
    have a3 : J1 (dir (e 1) (P0 φ)) = P0 φ := J_dir (he 1) (P0 φ)
    have a4 : P1 (dir (e 1) (P0 φ)) = 0 := P_dir (he 1) (P0 φ)
    have a5 : dir (e 0) (J0 φ) = φ - P0 φ := dir_J (he 0) φ
    rw [a1, a2, a3, a4, map_zero, map_zero, ← c2, a5, map_sub]
    ring
  have h2 : ∀ φ, -(u (dir (e 2) φ)) = f 2 φ := by
    intro φ
    rw [hu]
    have a1 : J0 (dir (e 2) φ) = dir (e 2) (J0 φ) :=
      (dir_J_of_inner (he 0) (ho 2 0 (by decide)) φ).symm
    have a2 : P0 (dir (e 2) φ) = dir (e 2) (P0 φ) :=
      (dir_P_of_inner (he 0) (ho 2 0 (by decide)) φ).symm
    have a3 : J1 (dir (e 2) (P0 φ)) = dir (e 2) (J1 (P0 φ)) :=
      (dir_J_of_inner (he 1) (ho 2 1 (by decide)) (P0 φ)).symm
    have a4 : P1 (dir (e 2) (P0 φ)) = dir (e 2) (P1 (P0 φ)) :=
      (dir_P_of_inner (he 1) (ho 2 1 (by decide)) (P0 φ)).symm
    have a5 : J2 (dir (e 2) (P1 (P0 φ))) = P1 (P0 φ) := J_dir (he 2) (P1 (P0 φ))
    have a6 : dir (e 0) (J0 φ) = φ - P0 φ := dir_J (he 0) φ
    have a7 : dir (e 1) (J1 (P0 φ)) = P0 φ - P1 (P0 φ) := dir_J (he 1) (P0 φ)
    rw [a1, a2, a3, a4, a5, c1, ← c0, a6, a7, map_sub, map_sub]
    ring
  refine ⟨u, ?_⟩
  funext i
  ext φ
  show partialDerivative i u φ = f i φ
  rw [hpd]
  fin_cases i
  · exact h0 φ
  · exact h1 φ
  · exact h2 φ

end PL

theorem OMA.solution : type_of% @OMA.S_mo_382474.main := by
  intro f hf
  exact PL.poincare f hf
