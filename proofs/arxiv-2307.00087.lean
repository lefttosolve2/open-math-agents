import OMAStatements.S_arxiv_2307_00087

/-
Copyright (c) 2026 glaroton.
Released under Apache 2.0 license.
Generic maximal-flow ingredient adapted from glaroton/lc-analysis,
LocallyConvexAnalysis/ODE/MaximalFlow.lean, downloaded 2 December 2026.
Source reference: Gloeckner and Neeb, arXiv:2602.12362, Section 2.5.
Only the topological and uniqueness portion is used here.
-/

open Set Filter Function Metric
open scoped Topology NNReal
noncomputable section

namespace U4MaxFlow

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type*}
  (f : ℝ × E × W → E) (U : Set (ℝ × E × W))

/-- `γ` solves `y' = f(t, y, p)` on `I`. -/
def IsSol (p : W) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ I, (t, γ t, p) ∈ U ∧ HasDerivAt γ (f (t, γ t, p)) t

/-- A local Lipschitz condition in the second variable ([GN26, Definition 2.5.19]). -/
def LocallyLipschitzY : Prop :=
  ∀ q ∈ U, ∃ K : ℝ≥0, ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ∈ ball q.1 δ,
    LipschitzOnWith K (fun y ↦ f (t, y, q.2.2)) {y | y ∈ ball q.2.1 r ∧ (t, y, q.2.2) ∈ U}

/-- The domain of the maximal flow ([GN26, Definition 2.4.28]): the `(t, t₀, y₀, p)` such
that some solution on an open interval containing `t₀` and `t` starts at `y₀` at time `t₀`. -/
def dom : Set (ℝ × ℝ × E × W) :=
  {x | ∃ I : Set ℝ, ∃ γ : ℝ → E, IsOpen I ∧ IsPreconnected I ∧ x.2.1 ∈ I ∧ x.1 ∈ I ∧
    γ x.2.1 = x.2.2.1 ∧ IsSol f U x.2.2.2 I γ}

open Classical in
/-- The maximal flow `Fl(t, t₀, y₀, p)` ([GN26, Definition 2.4.28]); `0` outside
`dom f U`. -/
def flow (x : ℝ × ℝ × E × W) : E :=
  if h : x ∈ dom f U then h.choose_spec.choose x.1 else 0

variable {f U}

theorem IsSol.mono {p : W} {I J : Set ℝ} {γ : ℝ → E} (h : IsSol f U p I γ) (hJ : J ⊆ I) :
    IsSol f U p J γ := fun t ht ↦ h t (hJ ht)

/-- Local uniqueness of solutions. -/
theorem IsSol.eventuallyEq (hL : LocallyLipschitzY f U) {p : W} {I : Set ℝ} {γ₁ γ₂ : ℝ → E}
    (hI : IsOpen I) (h₁ : IsSol f U p I γ₁) (h₂ : IsSol f U p I γ₂) {t : ℝ} (ht : t ∈ I)
    (heq : γ₁ t = γ₂ t) : γ₁ =ᶠ[𝓝 t] γ₂ := by
  obtain ⟨K, δ, hδ, r, hr, hK⟩ := hL (t, γ₁ t, p) (h₁ t ht).1
  have hb₁ : ∀ᶠ s in 𝓝 t, γ₁ s ∈ ball (γ₁ t) r :=
    (h₁ t ht).2.continuousAt (ball_mem_nhds _ hr)
  have hb₂ : ∀ᶠ s in 𝓝 t, γ₂ s ∈ ball (γ₁ t) r := by
    rw [heq]
    exact (h₂ t ht).2.continuousAt (ball_mem_nhds _ hr)
  refine ODE_solution_unique_of_eventually (v := fun s y ↦ f (s, y, p))
    (s := fun s ↦ {y | y ∈ ball (γ₁ t) r ∧ (s, y, p) ∈ U}) (K := K) ?_ ?_ ?_ heq
  · filter_upwards [ball_mem_nhds t hδ] with s hs using hK s hs
  · filter_upwards [hI.mem_nhds ht, hb₁] with s hs hb using ⟨(h₁ s hs).2, hb, (h₁ s hs).1⟩
  · filter_upwards [hI.mem_nhds ht, hb₂] with s hs hb using ⟨(h₂ s hs).2, hb, (h₂ s hs).1⟩

/-- **Uniqueness of solutions** on an open interval. -/
theorem IsSol.eqOn (hL : LocallyLipschitzY f U) {p : W} {I : Set ℝ} {γ₁ γ₂ : ℝ → E}
    (hI : IsOpen I) (hIc : IsPreconnected I) (h₁ : IsSol f U p I γ₁) (h₂ : IsSol f U p I γ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (heq : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ I := by
  set u : Set ℝ := {s | γ₁ =ᶠ[𝓝 s] γ₂}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hcl : closure u ∩ I ⊆ u := by
    rintro s ⟨hs, hsI⟩
    refine h₁.eventuallyEq hL hI h₂ hsI ?_
    have : (𝓝[u] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs
    have hlim : Tendsto (fun x ↦ γ₁ x - γ₂ x) (𝓝[u] s) (𝓝 (γ₁ s - γ₂ s)) :=
      (((h₁ s hsI).2.continuousAt.sub (h₂ s hsI).2.continuousAt).tendsto).mono_left
        nhdsWithin_le_nhds
    have h0 : ∀ᶠ x in 𝓝[u] s, (0 : E) = γ₁ x - γ₂ x :=
      eventually_nhdsWithin_of_forall fun x hx ↦ by rw [eq_comm, sub_eq_zero]; exact hx.self_of_nhds
    exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' h0) hlim).symm
  exact fun s hs ↦
    (hIc.subset_of_closure_inter_subset hu ⟨t₀, ht₀, h₁.eventuallyEq hL hI h₂ ht₀ heq⟩ hcl
      hs).self_of_nhds

theorem isPreconnected_inter {I J : Set ℝ} (hI : IsPreconnected I) (hJ : IsPreconnected J) :
    IsPreconnected (I ∩ J) :=
  isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hI).inter (isPreconnected_iff_ordConnected.1 hJ))

theorem mem_dom {p : W} {I : Set ℝ} {γ : ℝ → E} (hI : IsOpen I) (hIc : IsPreconnected I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hsol : IsSol f U p I γ) :
    (t, t₀, γ t₀, p) ∈ dom f U :=
  ⟨I, γ, hI, hIc, ht₀, ht, rfl, hsol⟩

/-- **The flow is the solution**: on an open interval through `t₀`, every solution with
`γ(t₀) = y₀` is `t ↦ Fl(t, t₀, y₀, p)`. -/
theorem flow_eq (hL : LocallyLipschitzY f U) {p : W} {I : Set ℝ} {γ : ℝ → E} (hI : IsOpen I)
    (hIc : IsPreconnected I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hsol : IsSol f U p I γ) :
    flow f U (t, t₀, γ t₀, p) = γ t := by
  have h := mem_dom hI hIc ht₀ ht hsol
  simp only [flow, h, ↓reduceDIte]
  obtain ⟨hI', hIc', ht₀', ht', hγ', hsol'⟩ := h.choose_spec.choose_spec
  exact IsSol.eqOn hL (hI'.inter hI) (isPreconnected_inter hIc' hIc)
    (hsol'.mono inter_subset_left) (hsol.mono inter_subset_right) ⟨ht₀', ht₀⟩ hγ' ⟨ht', ht⟩

/-- The flow solves the equation on its interval: `t ↦ Fl(t, t₀, y₀, p)` is the maximal
solution. -/
theorem isSol_flow (hL : LocallyLipschitzY f U) {t₀ : ℝ} {y₀ : E} {p : W} :
    IsSol f U p {t | (t, t₀, y₀, p) ∈ dom f U} fun t ↦ flow f U (t, t₀, y₀, p) := by
  rintro t ⟨I, γ, hI, hIc, ht₀, ht, hy, hsol⟩
  simp only at ht₀ ht hy hsol
  subst hy
  have heq : EqOn (fun s ↦ flow f U (s, t₀, γ t₀, p)) γ I := fun s hs ↦
    flow_eq hL hI hIc ht₀ hs hsol
  rw [heq ht]
  exact ⟨(hsol t ht).1, (hsol t ht).2.congr_of_eventuallyEq (eventuallyEq_of_mem (hI.mem_nhds ht)
    heq)⟩


end General
end U4MaxFlow

namespace U4BoundedC1Flow

open U4MaxFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma finiteFamily {f : E → E} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖f x‖ ≤ L)
    (x₀ : E) {T : ℝ} (hT : 0 < T) :
    ∃ α : E × ℝ → E,
      (∀ x ∈ closedBall x₀ 1, α (x, 0) = x ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s ↦ α (x, s)) (f (α (x, t))) t) ∧
      ContinuousOn α (closedBall x₀ 1 ×ˢ Icc (-T) T) := by
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  let a : ℝ≥0 := 1 + L * ⟨T, hT.le⟩
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (convex_closedBall x₀ (a : ℝ))
    (isCompact_closedBall x₀ (a : ℝ))
  have hp : IsPicardLindelof (fun _ ↦ f) t₀ x₀ a 1 L K := by
    apply IsPicardLindelof.of_time_independent
      (fun x _ ↦ hL x) hK
    change (L : ℝ) * max (T - 0) (0 - -T) ≤ (1 + (L : ℝ) * T) - 1
    simp
  obtain ⟨α, hα, hc⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨α, fun x hx ↦ ⟨(hα x hx).1, fun t ht ↦ ?_⟩, hc⟩
  exact ((hα x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

lemma locallyLip {f : E → E} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitzY (fun p : ℝ × E × Unit ↦ f p.2.1) univ := by
  intro p hp
  obtain ⟨K,s,hs,hl⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := p.2.1)
  obtain ⟨r,hr,hsr⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨K, 1, by norm_num, r, hr, fun _ _ ↦ hl.mono ?_⟩
  intro y hy
  exact hsr hy.1

lemma memDomain {f : E → E} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖f x‖ ≤ L)
    (t t₀ : ℝ) (x : E) :
    (t, t₀, x, ()) ∈ dom (fun p : ℝ × E × Unit ↦ f p.2.1) univ := by
  let T := |t-t₀| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨α, hα, hc⟩ := finiteFamily hf hL x hT
  have hx : x ∈ closedBall x 1 := mem_closedBall_self (by norm_num)
  let γ : ℝ → E := fun s ↦ α (x, s-t₀)
  refine ⟨Ioo (t₀-T) (t₀+T), γ, isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · have h1 := le_abs_self (t-t₀)
    have h2 := neg_abs_le (t-t₀)
    dsimp [T]
    constructor <;> linarith
  · simpa [γ] using (hα x hx).1
  · intro s hs
    refine ⟨mem_univ _, ?_⟩
    have ht : s-t₀ ∈ Ioo (-T) T := by constructor <;> linarith [hs.1, hs.2]
    simpa only [γ] using HasDerivAt.comp_sub_const s t₀ ((hα x hx).2 (s-t₀) ht)

noncomputable def global (f : E → E) (p : E × ℝ) : E :=
  flow (fun p : ℝ × E × Unit ↦ f p.2.1) univ (p.2, 0, p.1, ())

lemma global_deriv {f : E → E} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖f x‖ ≤ L) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ global f (x,s)) (f (global f (x,t))) t :=
  (isSol_flow (locallyLip hf) t (memDomain hf hL t 0 x)).2

lemma global_zero {f : E → E} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖f x‖ ≤ L) (x : E) :
    global f (x,0) = x := by
  obtain ⟨I, γ, hI, hIc, h0, ht, hx, hs⟩ := memDomain hf hL 0 0 x
  have he := flow_eq (locallyLip hf) hI hIc h0 ht hs
  simpa [global, hx] using he

lemma global_continuous {f : E → E} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖f x‖ ≤ L) :
    Continuous (global f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  let T := |t| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨α, hα, hc⟩ := finiteFamily hf hL x hT
  have hN : IsOpen (ball x 1 ×ˢ Ioo (-T) T) := isOpen_ball.prod isOpen_Ioo
  have hmem : (x,t) ∈ ball x 1 ×ˢ Ioo (-T) T := by
    refine ⟨mem_ball_self (by norm_num), ?_⟩
    have h1 := le_abs_self t
    have h2 := neg_abs_le t
    dsimp [T]
    constructor <;> linarith
  have he : EqOn (global f) α (ball x 1 ×ˢ Ioo (-T) T) := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    have hy' : y ∈ closedBall x 1 := ball_subset_closedBall hy
    have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
    have hsol : IsSol (fun p : ℝ × E × Unit ↦ f p.2.1) univ () (Ioo (-T) T)
        (fun u ↦ α (y,u)) := fun u hu ↦ ⟨mem_univ _, (hα y hy').2 u hu⟩
    have h := flow_eq (locallyLip hf) isOpen_Ioo isPreconnected_Ioo h0 hs hsol
    simpa [global, (hα y hy').1] using h
  have hsub : ball x 1 ×ˢ Ioo (-T) T ⊆ closedBall x 1 ×ˢ Icc (-T) T :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  exact ((hc.mono hsub).congr he).continuousAt (hN.mem_nhds hmem)

end U4BoundedC1Flow


namespace U4Time

lemma scalar_growth {f d : ℝ → ℝ} {a m : ℝ}
    (hd : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hm : ∀ t ≥ a, m ≤ d t) {t : ℝ} (ht : a ≤ t) :
    m*(t-a) ≤ f t-f a := by
  apply (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hm s (interior_subset hs))
    a (by simp) t ht ht

lemma positive_clock {σ : ℝ → ℝ} (hc : Continuous σ) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ t, m ≤ σ t) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ (∀ t, HasDerivAt e (σ t) t) ∧
      ∀ t, HasDerivAt e.symm ((σ (e.symm t))⁻¹) t := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, σ s
  have hd (t : ℝ) : HasDerivAt F (σ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hF0 : F 0 = 0 := by simp [F]
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hd (fun t ↦ hm.trans_le (hlo t))
  have hsurj : Surjective F := by
    intro z
    let R := (|z|+1)/m
    have hR : 0 < R := by dsimp [R]; positivity
    have hmul : m*R = |z|+1 := by dsimp [R]; field_simp <;> ring
    have hleft := scalar_growth (a := -R) (fun t ht ↦ hd t) (fun t ht ↦ hlo t)
      (show -R ≤ (0 : ℝ) by linarith)
    have hright := scalar_growth (a := 0) (fun t ht ↦ hd t) (fun t ht ↦ hlo t) hR.le
    rw [hF0] at hleft hright
    have hleft' : F (-R) ≤ z := by
      simp only [zero_sub,mul_neg,neg_neg] at hleft
      nlinarith [neg_abs_le z]
    have hright' : z ≤ F R := by
      simp only [sub_zero] at hright
      nlinarith [le_abs_self z]
    obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hF.continuousOn
      ⟨hleft',hright'⟩
    exact ⟨t,heq⟩
  let e := hmono.orderIsoOfSurjective F hsurj
  have he : (e : ℝ → ℝ) = F := rfl
  refine ⟨e,by simpa only [he] using hF0,?_,?_⟩
  · intro t
    simpa only [he] using hd t
  · intro t
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (by simpa only [he] using hd (e.symm t))
      (ne_of_gt (hm.trans_le (hlo (e.symm t))))
      (Eventually.of_forall fun y ↦ e.apply_symm_apply y)

end U4Time

namespace U4Chazy

abbrev State := ℝ × ℝ × ℝ

def core (q : ℕ) (p : State) : State :=
  (p.2.1, 4*p.2.2-p.1^q*p.2.1, -p.1^(q-1)*p.2.1^2/4)

def inv (p : State) : ℝ := p.2.1^2-8*(p.1*p.2.2)

def physical (q : ℕ) (p : State) : State :=
  (p.1, p.2.1, 4*p.2.2-p.1^q*p.2.1)

lemma core_contDiff (q n : ℕ) : ContDiff ℝ n (core q) := by
  unfold core
  fun_prop

def denominator (q : ℕ) (p : State) : ℝ :=
  1+(core q p).1^2+(core q p).2.1^2+(core q p).2.2^2

def speed (q : ℕ) (p : State) : ℝ := (denominator q p)⁻¹

def slowed (q : ℕ) (p : State) : State := speed q p • core q p

lemma denominator_pos (q : ℕ) (p : State) : 0 < denominator q p := by
  unfold denominator
  positivity

lemma speed_pos (q : ℕ) (p : State) : 0 < speed q p := inv_pos.mpr (denominator_pos q p)

lemma slowed_contDiff (q n : ℕ) : ContDiff ℝ n (slowed q) := by
  have hd : ContDiff ℝ n (denominator q) := by
    unfold denominator
    fun_prop
  have hi : ContDiff ℝ n (speed q) := hd.inv (fun p ↦ (denominator_pos q p).ne')
  exact hi.smul (core_contDiff q n)

lemma norm_slowed_le (q : ℕ) (p : State) : ‖slowed q p‖ ≤ (1 : ℝ) := by
  have bound (a b c : ℝ) : |a| ≤ 1+a^2+b^2+c^2 := by
    nlinarith [sq_abs a, sq_nonneg (|a|-1), sq_nonneg b, sq_nonneg c]
  have h1 : |(core q p).1| ≤ denominator q p := bound _ _ _
  have h2 : |(core q p).2.1| ≤ denominator q p := by
    unfold denominator
    nlinarith [bound (core q p).2.1 (core q p).1 (core q p).2.2]
  have h3 : |(core q p).2.2| ≤ denominator q p := by
    unfold denominator
    nlinarith [bound (core q p).2.2 (core q p).1 (core q p).2.1]
  have hb {a : ℝ} (ha : |a| ≤ denominator q p) : |speed q p * a| ≤ 1 := by
    rw [abs_mul, abs_of_pos (speed_pos q p)]
    dsimp [speed]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (denominator_pos q p)).mpr ha
  simp only [slowed, Prod.smul_mk, smul_eq_mul, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff]
  exact ⟨hb h1, hb h2, hb h3⟩

lemma speed_lower {q : ℕ} {s : Set State} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ s, m ≤ speed q p := by
  have hc : Continuous (speed q) := by
    have hd : Continuous (denominator q) := by
      unfold denominator
      fun_prop
    exact hd.inv₀ (fun p ↦ (denominator_pos q p).ne')
  obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn hne hc.continuousOn
  exact ⟨speed q p, speed_pos q p, fun z hz ↦ hmin hz⟩


lemma coordinate_slow_deriv {q : ℕ} {u : ℝ → State} {t : ℝ}
    (h : HasDerivAt u (slowed q (u t)) t) :
    HasDerivAt (fun s ↦ (u s).1) (speed q (u t)*(u t).2.1) t ∧
    HasDerivAt (fun s ↦ (u s).2.1)
      (speed q (u t)*(4*(u t).2.2-(u t).1^q*(u t).2.1)) t ∧
    HasDerivAt (fun s ↦ (u s).2.2)
      (speed q (u t)*(-(u t).1^(q-1)*(u t).2.1^2/4)) t := by
  have hx : HasDerivAt (fun s ↦ (u s).1) (slowed q (u t)).1 t := h.fst
  have hy : HasDerivAt (fun s ↦ (u s).2.1) (slowed q (u t)).2.1 t := h.snd.fst
  have he : HasDerivAt (fun s ↦ (u s).2.2) (slowed q (u t)).2.2 t := h.snd.snd
  exact ⟨by simpa [slowed,core] using hx,
    by simpa [slowed,core] using hy,
    by simpa [slowed,core] using he⟩

lemma slow_invariant_deriv {q : ℕ} (hq : 0 < q) {u : ℝ → State} {t : ℝ}
    (h : HasDerivAt u (slowed q (u t)) t) :
    HasDerivAt (fun s ↦ inv (u s)) 0 t := by
  obtain ⟨hx,hy,he⟩ := coordinate_slow_deriv h
  have hp : (u t).1^q = (u t).1 * (u t).1^(q-1) := by
    nth_rw 1 [← Nat.sub_add_cancel hq]
    rw [pow_succ']
  have hd := (hy.pow 2).sub ((hx.mul he).const_mul 8)
  have hz : (2 : ℝ)*(u t).2.1^(2-1)*
        (speed q (u t)*(4*(u t).2.2-(u t).1^q*(u t).2.1))
      -8*(speed q (u t)*(u t).2.1*(u t).2.2+
        (u t).1*(speed q (u t)*(-(u t).1^(q-1)*(u t).2.1^2/4))) = 0 := by
    rw [hp]
    norm_num
    ring
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd hz
  rw [hz] at hd
  exact hd

lemma slow_invariant_eq {q : ℕ} (hq : 0 < q) {u : ℝ → State} {a b s t : ℝ}
    (h : ∀ v ∈ Icc a b, HasDerivAt u (slowed q (u v)) v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : inv (u s) = inv (u t) := by
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv ↦ (slow_invariant_deriv hq (h v hv)).hasDerivWithinAt)
    (fun v hv ↦ (by simp : ‖(0 : ℝ)‖ ≤ (0 : ℝ))) (convex_Icc a b) hs ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  exact hn.symm

lemma slow_energy_antitone {q : ℕ} {u : ℝ → State} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt u (slowed q (u t)) t)
    (hx : ∀ t ∈ Icc a b, 0 ≤ (u t).1) :
    AntitoneOn (fun t ↦ (u t).2.2) (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (coordinate_slow_deriv (h t ht)).2.2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (coordinate_slow_deriv (h t (interior_subset ht))).2.2.hasDerivWithinAt)
  intro t ht
  have hp := pow_nonneg (hx t (interior_subset ht)) (q-1)
  have hy := sq_nonneg (u t).2.1
  exact mul_nonpos_of_nonneg_of_nonpos (speed_pos q (u t)).le
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hy) (by norm_num))

lemma slow_outgoing_barrier_deriv {q : ℕ} (hq : 0 < q) {u : ℝ → State} {t B : ℝ}
    (h : HasDerivAt u (slowed q (u t)) t) :
    HasDerivAt (fun s ↦ (u s).2.2+B*(u s).1^q/(4*q))
      (speed q (u t)*((u t).1^(q-1)*(u t).2.1*(B-(u t).2.1)/4)) t := by
  obtain ⟨hx,hy,he⟩ := coordinate_slow_deriv h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hq)
  convert! he.add (((hx.pow q).const_mul B).div_const (4*q)) using 1
  field_simp
  <;> ring

lemma slow_falling_barrier_deriv {q : ℕ} (hq : 0 < q) {u : ℝ → State} {t : ℝ}
    (h : HasDerivAt u (slowed q (u t)) t) :
    HasDerivAt (fun s ↦ (u s).2.2-(u s).1^q/(4*q))
      (speed q (u t)*(-(u t).1^(q-1)*(u t).2.1*((u t).2.1+1)/4)) t := by
  obtain ⟨hx,hy,he⟩ := coordinate_slow_deriv h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hq)
  convert! he.sub ((hx.pow q).div_const (4*q)) using 1
  field_simp
  <;> ring

lemma slow_outgoing_barrier_monotone {q : ℕ} (hq : 0 < q) {u : ℝ → State} {a b B : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt u (slowed q (u t)) t)
    (hx : ∀ t ∈ Icc a b, 0 ≤ (u t).1)
    (hy : ∀ t ∈ Icc a b, (u t).2.1 ∈ Icc 0 B) :
    MonotoneOn (fun t ↦ (u t).2.2+B*(u t).1^q/(4*q)) (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (slow_outgoing_barrier_deriv hq (h t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (slow_outgoing_barrier_deriv hq (h t (interior_subset ht))).hasDerivWithinAt)
  intro t ht
  have hp := pow_nonneg (hx t (interior_subset ht)) (q-1)
  have hy' := hy t (interior_subset ht)
  exact mul_nonneg (speed_pos q (u t)).le
    (div_nonneg (mul_nonneg (mul_nonneg hp hy'.1) (sub_nonneg.mpr hy'.2)) (by norm_num))

lemma slow_falling_barrier_monotone {q : ℕ} (hq : 0 < q) {u : ℝ → State} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt u (slowed q (u t)) t)
    (hx : ∀ t ∈ Icc a b, 0 ≤ (u t).1)
    (hy : ∀ t ∈ Icc a b, (u t).2.1 ∈ Icc (-1 : ℝ) 0) :
    MonotoneOn (fun t ↦ (u t).2.2-(u t).1^q/(4*q)) (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (slow_falling_barrier_deriv hq (h t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (slow_falling_barrier_deriv hq (h t (interior_subset ht))).hasDerivWithinAt)
  intro t ht
  have hp := pow_nonneg (hx t (interior_subset ht)) (q-1)
  have hy' := hy t (interior_subset ht)
  have hnon : 0 ≤ -(u t).1^(q-1)*(u t).2.1 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hy'.2]
  exact mul_nonneg (speed_pos q (u t)).le
    (div_nonneg (mul_nonneg hnon (by linarith [hy'.1])) (by norm_num))

end U4Chazy

namespace U4Chazy

def shoot (q : ℕ) (C t : ℝ) : State :=
  U4BoundedC1Flow.global (slowed q) ((0,1,C),t)

lemma shoot_deriv (q : ℕ) (C t : ℝ) :
    HasDerivAt (shoot q C) (slowed q (shoot q C t)) t :=
  U4BoundedC1Flow.global_deriv (L := 1) (slowed_contDiff q 1) (norm_slowed_le q) _ _

lemma shoot_zero (q : ℕ) (C : ℝ) : shoot q C 0 = (0,1,C) :=
  U4BoundedC1Flow.global_zero (L := 1) (slowed_contDiff q 1) (norm_slowed_le q) _

lemma shoot_continuous (q : ℕ) : Continuous (fun p : ℝ × ℝ ↦ shoot q p.1 p.2) := by
  exact (U4BoundedC1Flow.global_continuous (L := 1) (slowed_contDiff q 1) (norm_slowed_le q)).comp
    (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (((0,1,p.1) : State),p.2)))

lemma shoot_invariant {q : ℕ} (hq : 0 < q) (C t : ℝ) : inv (shoot q C t) = 1 := by
  have hd (s : ℝ) := slow_invariant_deriv hq (shoot_deriv q C s)
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa only [shoot_zero,inv,zero_mul,mul_zero,sub_zero,one_pow] using he

lemma scalar_growth {f d : ℝ → ℝ} {a m : ℝ}
    (hd : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hm : ∀ t ≥ a, m ≤ d t) {t : ℝ} (ht : a ≤ t) :
    m*(t-a) ≤ f t-f a := by
  apply (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hm s (interior_subset hs))
    a (by simp) t ht ht

lemma no_bounded_growth {f d : ℝ → ℝ} {a m B : ℝ} (hm : 0 < m)
    (hd : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hlo : ∀ t ≥ a, m ≤ d t) (hhi : ∀ t ≥ a, f t ≤ B) : False := by
  let t := a+(B-f a+1)/m
  have hBa : f a ≤ B := hhi a le_rfl
  have ht : a ≤ t := by
    dsimp [t]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) hm.le)
  have h := scalar_growth hd hlo ht
  have hmul : m*(t-a) = B-f a+1 := by dsimp [t]; field_simp; ring
  rw [hmul] at h
  linarith [hhi t ht]

lemma positive_of_no_zero {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f) (ha : 0 < f a)
    (hz : ∀ t ≥ a, f t ≠ 0) : ∀ t ≥ a, 0 < f t := by
  intro t ht
  by_contra! hn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨hn,ha.le⟩
  exact hz s hs.1 he

lemma first_zero {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f) (ha : f a ≠ 0)
    (hex : ∃ t ≥ a, f t = 0) :
    ∃ b : ℝ, a < b ∧ f b = 0 ∧ ∀ t ∈ Ico a b, f t ≠ 0 := by
  let s := {t : ℝ | a ≤ t ∧ f t = 0}
  have hs : IsClosed s := isClosed_Ici.inter (isClosed_eq hc continuous_const)
  have hne : s.Nonempty := hex
  have hb : BddBelow s := ⟨a,fun t ht ↦ ht.1⟩
  have hmin := hs.isLeast_csInf hne hb
  refine ⟨sInf s, lt_of_le_of_ne hmin.1.1 ?_, hmin.1.2, ?_⟩
  · intro he
    exact ha (by simpa [he] using hmin.1.2)
  · intro t ht hz
    exact (not_le.mpr ht.2) (hmin.2 ⟨ht.1,hz⟩)



lemma y_positive_x_properties {q : ℕ} {C : ℝ}
    (hy : ∀ t ≥ 0, 0 < (shoot q C t).2.1) :
    StrictMonoOn (fun t ↦ (shoot q C t).1) (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ (shoot q C t).1) ∧
    (∀ t > 0, 0 < (shoot q C t).1) ∧
    (∀ t ≥ 0, (shoot q C t).2.2 ≤ C) := by
  have hm : StrictMonoOn (fun t ↦ (shoot q C t).1) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
    intro t ht
    rw [(coordinate_slow_deriv (shoot_deriv q C t)).1.deriv]
    exact mul_pos (speed_pos q (shoot q C t)) (hy t (interior_subset ht))
  have hx0 : (shoot q C 0).1 = 0 := by rw [shoot_zero]
  have hx : ∀ t ≥ 0, 0 ≤ (shoot q C t).1 := fun t ht ↦ by
    rw [← hx0]
    exact hm.monotoneOn (by simp) ht ht
  have he : ∀ t ≥ 0, (shoot q C t).2.2 ≤ C := by
    intro t ht
    have ha := slow_energy_antitone (a := 0) (b := t) (fun s hs ↦ shoot_deriv q C s)
      (fun s hs ↦ hx s hs.1)
    have hh := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simpa only [shoot_zero] using hh
  refine ⟨hm,hx,?_,he⟩
  intro t ht
  rw [← hx0]
  exact hm (by simp) ht.le ht

lemma y_positive_energy_negative {q : ℕ} (hq : 0 < q) {C : ℝ}
    (hC : C ∈ Icc (0 : ℝ) 1)
    (hy : ∀ t ≥ 0, 0 < (shoot q C t).2.1) :
    ∃ t ≥ 0, (shoot q C t).2.2 < 0 := by
  by_contra! he
  obtain ⟨hm,hx,hxp,heC⟩ := y_positive_x_properties hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hy1 : ∀ t ≥ 0, 1 ≤ (shoot q C t).2.1 := by
    intro t ht
    have hi := shoot_invariant hq C t
    dsimp [inv] at hi
    have hmul := mul_nonneg (hx t ht) (he t ht)
    nlinarith [hy t ht]
  have hK : AntitoneOn (fun t ↦ (shoot q C t).2.2+
      (1/2 : ℝ)*(shoot q C t).1^q/(4*q)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (slow_outgoing_barrier_deriv hq (B := (1/2 : ℝ))
        (shoot_deriv q C t)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (slow_outgoing_barrier_deriv hq (B := (1/2 : ℝ))
        (shoot_deriv q C t)).hasDerivWithinAt)
    intro t ht
    have hp := pow_nonneg (hx t (interior_subset ht)) (q-1)
    have hyy := hy1 t (interior_subset ht)
    exact mul_nonpos_of_nonneg_of_nonpos (speed_pos q (shoot q C t)).le
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (by linarith)) (by linarith))
        (by norm_num))
  have hpow : ∀ t ≥ 0, (shoot q C t).1^q ≤ 8*(q : ℝ) := by
    intro t ht
    have hh := hK (by simp) ht ht
    simp only [shoot_zero,zero_pow (Nat.ne_zero_of_lt hq),mul_zero,zero_div,add_zero] at hh
    have hrew : (1/2 : ℝ)*(shoot q C t).1^q/(4*q) = (shoot q C t).1^q/(8*q) := by ring
    rw [hrew] at hh
    have hd : (shoot q C t).1^q/(8*q) ≤ C := by linarith [he t ht]
    have hh' := (div_le_iff₀ (by positivity : (0 : ℝ) < 8*q)).mp hd
    nlinarith [hC.2]
  let A : ℝ := 8*q+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hxx : ∀ t ≥ 0, (shoot q C t).1 ≤ A := by
    intro t ht
    by_cases hh : (shoot q C t).1 ≤ 1
    · exact hh.trans (by dsimp [A]; linarith)
    · exact (le_self_pow₀ (le_of_lt (lt_of_not_ge hh)) (Nat.ne_zero_of_lt hq)).trans
        ((hpow t ht).trans (by dsimp [A]; linarith))
  have hyy : ∀ t ≥ 0, (shoot q C t).2.1 ≤ 2+8*A := by
    intro t ht
    have hi := shoot_invariant hq C t
    dsimp [inv] at hi
    have hc := (heC t ht).trans hC.2
    have hm' := mul_le_mul_of_nonneg_left hc (hx t ht)
    nlinarith [sq_nonneg ((shoot q C t).2.1-1), hxx t ht]
  let box : Set State := Icc (0 : ℝ) A ×ˢ (Icc (0 : ℝ) (2+8*A) ×ˢ Icc (0 : ℝ) 1)
  have hbox : ∀ t ≥ 0, shoot q C t ∈ box := by
    intro t ht
    exact ⟨⟨hx t ht,hxx t ht⟩,⟨(hy t ht).le,hyy t ht⟩,
      ⟨he t ht,(heC t ht).trans hC.2⟩⟩
  obtain ⟨m,hmpos,hmb⟩ := speed_lower (q := q) (s := box)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ⟨shoot q C 0,hbox 0 le_rfl⟩
  apply no_bounded_growth (a := 0) (B := A) hmpos
    (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1) ?_ hxx
  intro t ht
  have hb := hmb _ (hbox t ht)
  exact hb.trans (le_mul_of_one_le_right (speed_pos q (shoot q C t)).le (hy1 t ht))



lemma exists_turn {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : C ∈ Icc (0 : ℝ) 1) :
    ∃ τ : ℝ, 0 < τ ∧ (shoot q C τ).2.1 = 0 ∧
      (∀ t ∈ Ico (0 : ℝ) τ, 0 < (shoot q C t).2.1) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, 0 < (shoot q C t).1) ∧
      (shoot q C τ).2.2 < 0 := by
  have hc : Continuous (fun t ↦ (shoot q C t).2.1) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (coordinate_slow_deriv (shoot_deriv q C t)).2.1.continuousAt
  have hy0 : (shoot q C 0).2.1 = 1 := by rw [shoot_zero]
  have hex : ∃ t ≥ 0, (shoot q C t).2.1 = 0 := by
    by_contra! hnone
    have hy := positive_of_no_zero hc (by rw [hy0]; norm_num) hnone
    obtain ⟨hm,hx,hxp,heC⟩ := y_positive_x_properties hy
    obtain ⟨τ,hτ,heneg⟩ := y_positive_energy_negative hq hC hy
    have hτpos : 0 < τ := by
      by_contra! hh
      have hz : τ = 0 := le_antisymm hh hτ
      subst τ
      have hh : C < 0 := by simpa only [shoot_zero] using heneg
      linarith [hC.1]
    have hxτ : 0 < (shoot q C τ).1 := hxp τ hτpos
    have hedec : ∀ t ≥ τ, (shoot q C t).2.2 ≤ (shoot q C τ).2.2 := by
      intro t ht
      have ha := slow_energy_antitone (a := τ) (b := t) (fun s hs ↦ shoot_deriv q C s)
        (fun s hs ↦ hx s (hτ.trans hs.1))
      exact ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hxinc : ∀ t ≥ τ, (shoot q C τ).1 ≤ (shoot q C t).1 :=
      fun t ht ↦ hm.monotoneOn hτ (hτ.trans ht) ht
    let A : ℝ := 1/(-8*(shoot q C τ).2.2)
    let B : ℝ := (-1)/(8*(shoot q C τ).1)
    have hA : 0 < A := by
      dsimp [A]
      exact one_div_pos.mpr (by nlinarith)
    have hxx : ∀ t ≥ τ, (shoot q C t).1 ≤ A := by
      intro t ht
      have hi := shoot_invariant hq C t
      dsimp [inv] at hi
      have hxt := hx t (hτ.trans ht)
      have hm' := mul_le_mul_of_nonneg_left (hedec t ht)
        (show 0 ≤ 8*(shoot q C t).1 by positivity)
      dsimp [A]
      apply (le_div_iff₀ (show (0 : ℝ) < -8*(shoot q C τ).2.2 by nlinarith)).mpr
      nlinarith [sq_nonneg (shoot q C t).2.1]
    have heB : ∀ t ≥ τ, B ≤ (shoot q C t).2.2 := by
      intro t ht
      have hi := shoot_invariant hq C t
      dsimp [inv] at hi
      have hEnonpos : (shoot q C t).2.2 ≤ 0 := (hedec t ht).trans heneg.le
      have hm' := mul_le_mul_of_nonpos_right (hxinc t ht) hEnonpos
      dsimp [B]
      apply (div_le_iff₀ (show (0 : ℝ) < 8*(shoot q C τ).1 by positivity)).mpr
      nlinarith [sq_nonneg (shoot q C t).2.1]
    have hyy : ∀ t ≥ τ, (shoot q C t).2.1 ≤ 2+8*A := by
      intro t ht
      have hi := shoot_invariant hq C t
      dsimp [inv] at hi
      have hc' := (heC t (hτ.trans ht)).trans hC.2
      have hm' := mul_le_mul_of_nonneg_left hc' (hx t (hτ.trans ht))
      nlinarith [sq_nonneg ((shoot q C t).2.1-1),hxx t ht]
    let box : Set State := Icc (shoot q C τ).1 A ×ˢ
      (Icc (0 : ℝ) (2+8*A) ×ˢ Icc B 1)
    have hbox : ∀ t ≥ τ, shoot q C t ∈ box := by
      intro t ht
      exact ⟨⟨hxinc t ht,hxx t ht⟩,⟨(hy t (hτ.trans ht)).le,hyy t ht⟩,
        ⟨heB t ht,(heC t (hτ.trans ht)).trans hC.2⟩⟩
    obtain ⟨m,hmpos,hmb⟩ := speed_lower (q := q) (s := box)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ⟨shoot q C τ,hbox τ le_rfl⟩
    have hLam : 0 < m*(-4*(shoot q C τ).2.2) := mul_pos hmpos (by nlinarith)
    apply no_bounded_growth (a := τ) (B := 0) hLam
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).2.1.neg) ?_
      (fun t ht ↦ (neg_nonpos.mpr (hy t (hτ.trans ht)).le))
    intro t ht
    have hb := hmb _ (hbox t ht)
    have hpow := pow_nonneg (hx t (hτ.trans ht)) q
    have hfall : 4*(shoot q C t).2.2-(shoot q C t).1^q*(shoot q C t).2.1 ≤
        4*(shoot q C τ).2.2 := by
      nlinarith [mul_nonneg hpow (hy t (hτ.trans ht)).le,hedec t ht]
    calc m*(-4*(shoot q C τ).2.2)
        ≤ speed q (shoot q C t)*(-4*(shoot q C τ).2.2) :=
          mul_le_mul_of_nonneg_right hb (by nlinarith)
      _ ≤ -(speed q (shoot q C t)*(4*(shoot q C t).2.2-
          (shoot q C t).1^q*(shoot q C t).2.1)) := by
        nlinarith [mul_le_mul_of_nonneg_left (neg_le_neg hfall) (speed_pos q (shoot q C t)).le]
  obtain ⟨τ,hτ,hyτ,hbefore⟩ := first_zero hc (by rw [hy0]; norm_num) hex
  have hypos : ∀ t ∈ Ico (0 : ℝ) τ, 0 < (shoot q C t).2.1 := by
    intro t ht
    by_contra! hn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hc.continuousOn
      ⟨hn,by rw [hy0]; norm_num⟩
    exact hbefore s ⟨hs.1,hs.2.trans_lt ht.2⟩ he
  have hmono : StrictMonoOn (fun t ↦ (shoot q C t).1) (Icc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(coordinate_slow_deriv (shoot_deriv q C t)).1.deriv]
    exact mul_pos (speed_pos q (shoot q C t)) (hypos t ⟨ht.1.le,ht.2⟩)
  have hxpos : ∀ t ∈ Ioc (0 : ℝ) τ, 0 < (shoot q C t).1 := by
    intro t ht
    have hh := hmono (left_mem_Icc.mpr hτ.le) ⟨ht.1.le,ht.2⟩ ht.1
    simpa only [shoot_zero] using hh
  have hneg : (shoot q C τ).2.2 < 0 := by
    have hi := shoot_invariant hq C τ
    dsimp [inv] at hi
    rw [hyτ] at hi
    have hp := hxpos τ (right_mem_Ioc.mpr hτ)
    by_contra! hh
    nlinarith [mul_nonneg hp.le hh]
  exact ⟨τ,hτ,hyτ,hypos,hxpos,hneg⟩



lemma derivative_nonneg_at_right_max {f : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivAt f d b) (hm : ∀ t ∈ Icc a b, f t ≤ f b) : 0 ≤ d := by
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hab)] with t ht hat
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm t ⟨hat.le,ht.le⟩))
    (sub_nonpos.mpr ht.le)

lemma falling_properties {q : ℕ} (hq : 0 < q) {C a b : ℝ} (hab : a ≤ b)
    (hya : (shoot q C a).2.1 = 0) (hea : (shoot q C a).2.2 < 0)
    (hx : ∀ t ∈ Icc a b, 0 ≤ (shoot q C t).1) :
    AntitoneOn (fun t ↦ (shoot q C t).1) (Icc a b) ∧
    (∀ t ∈ Icc a b, (shoot q C t).2.2 ≤ (shoot q C a).2.2) ∧
    (∀ t ∈ Icc a b, (shoot q C t).2.1 ∈ Icc (-1 : ℝ) 0) ∧
    (∀ t ∈ Ioc a b, (shoot q C t).2.1 < 0) := by
  have hea' : ∀ t ∈ Icc a b, (shoot q C t).2.2 ≤ (shoot q C a).2.2 := by
    intro t ht
    exact (slow_energy_antitone (fun s hs ↦ shoot_deriv q C s) hx)
      (left_mem_Icc.mpr hab) ht ht.1
  have hynon : ∀ t ∈ Icc a b, (shoot q C t).2.1 ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).2.1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).2.1.hasDerivWithinAt)
      (by simpa only [hya] using (le_rfl : (0 : ℝ) ≤ 0))
      (fun t ↦ hasDerivAt_const t (0 : ℝ))
    intro t ht hz
    have he := (hea' t (Ico_subset_Icc_self ht)).trans_lt hea
    rw [hz]
    simp only [mul_zero,sub_zero]
    exact mul_neg_of_pos_of_neg (speed_pos q (shoot q C t)) (by linarith)
  have hxanti : AntitoneOn (fun t ↦ (shoot q C t).1) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.hasDerivWithinAt)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (speed_pos q (shoot q C t)).le (hynon t (interior_subset ht))
  have hybound : ∀ t ∈ Icc a b, (shoot q C t).2.1 ∈ Icc (-1 : ℝ) 0 := by
    intro t ht
    refine ⟨?_,hynon t ht⟩
    have hi := shoot_invariant hq C t
    dsimp [inv] at hi
    have he := (hea' t ht).trans hea.le
    have hm := mul_nonpos_of_nonneg_of_nonpos (hx t ht) he
    nlinarith
  refine ⟨hxanti,hea',hybound,?_⟩
  intro t ht
  have hn := hynon t (Ioc_subset_Icc_self ht)
  by_contra! hh
  have heq : (shoot q C t).2.1 = 0 := le_antisymm hn hh
  have hd := (coordinate_slow_deriv (shoot_deriv q C t)).2.1
  have hnon := derivative_nonneg_at_right_max ht.1 hd
    (fun s hs ↦ by rw [heq]; exact hynon s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [heq] at hnon
  have he := (hea' t (Ioc_subset_Icc_self ht)).trans_lt hea
  have hm := mul_neg_of_pos_of_neg (speed_pos q (shoot q C t))
    (show 4*(shoot q C t).2.2 < 0 by linarith)
  simp only [mul_zero,sub_zero] at hnon
  linarith



lemma exists_return_from_turn {q : ℕ} (hq : 0 < q) {C τ : ℝ}
    (hya : (shoot q C τ).2.1 = 0) (hea : (shoot q C τ).2.2 < 0)
    (hxa : 0 < (shoot q C τ).1) :
    ∃ ρ : ℝ, τ < ρ ∧ (shoot q C ρ).1 = 0 ∧ (shoot q C ρ).2.1 = -1 ∧
      (∀ t ∈ Ico τ ρ, 0 < (shoot q C t).1) ∧
      (∀ t ∈ Ioc τ ρ, (shoot q C t).2.1 < 0) := by
  have hc : Continuous (fun t ↦ (shoot q C t).1) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ t ≥ τ, (shoot q C t).1 = 0 := by
    by_contra! hnone
    have hx := positive_of_no_zero hc hxa hnone
    have hxx : ∀ t ≥ τ, (shoot q C t).1 ≤ (shoot q C τ).1 := by
      intro t ht
      have hp := falling_properties hq ht hya hea (fun s hs ↦ (hx s hs.1).le)
      exact hp.1 (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hedec : ∀ t ≥ τ, (shoot q C t).2.2 ≤ (shoot q C τ).2.2 := by
      intro t ht
      exact (falling_properties hq ht hya hea (fun s hs ↦ (hx s hs.1).le)).2.1 t
        (right_mem_Icc.mpr ht)
    have hyy : ∀ t ≥ τ, (shoot q C t).2.1 ∈ Icc (-1 : ℝ) 0 := by
      intro t ht
      exact (falling_properties hq ht hya hea (fun s hs ↦ (hx s hs.1).le)).2.2.1 t
        (right_mem_Icc.mpr ht)
    let A := (shoot q C τ).1
    let B := (shoot q C τ).2.2-A^q/(4*q)
    have hAq : 0 ≤ A^q := pow_nonneg hxa.le q
    have heB : ∀ t ≥ τ, B ≤ (shoot q C t).2.2 := by
      intro t ht
      have hm := slow_falling_barrier_monotone hq (a := τ) (b := t)
        (fun s hs ↦ shoot_deriv q C s) (fun s hs ↦ (hx s hs.1).le)
        (fun s hs ↦ hyy s hs.1)
      have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      have hpos : 0 ≤ (shoot q C t).1^q/(4*q) := div_nonneg
        (pow_nonneg (hx t ht).le q) (by positivity)
      dsimp [B,A]
      linarith
    let box : Set State := Icc (0 : ℝ) A ×ˢ
      (Icc (-1 : ℝ) 0 ×ˢ Icc B (shoot q C τ).2.2)
    have hbox : ∀ t ≥ τ, shoot q C t ∈ box := by
      intro t ht
      exact ⟨⟨(hx t ht).le,hxx t ht⟩,hyy t ht,⟨heB t ht,hedec t ht⟩⟩
    obtain ⟨m,hm,hmb⟩ := speed_lower (q := q) (s := box)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ⟨shoot q C τ,hbox τ le_rfl⟩
    let c := (-(shoot q C τ).2.2)/(A^q+1)
    have hcpos : 0 < c := div_pos (neg_pos.mpr hea) (by positivity)
    have hceq : (A^q+1)*c = -(shoot q C τ).2.2 := by
      dsimp [c]
      field_simp
    have hcprod : A^q*c ≤ -(shoot q C τ).2.2 := by nlinarith
    have hdBound : ∀ t ≥ τ, -c ≤ (shoot q C t).2.1 →
        speed q (shoot q C t)*(4*(shoot q C t).2.2-
          (shoot q C t).1^q*(shoot q C t).2.1) ≤ 2*m*(shoot q C τ).2.2 := by
      intro t ht hyt
      have hpow : (shoot q C t).1^q ≤ A^q := pow_le_pow_left₀ (hx t ht).le (hxx t ht) q
      have hprod : (shoot q C t).1^q*(-(shoot q C t).2.1) ≤ A^q*c :=
        mul_le_mul hpow (by linarith) (by linarith [(hyy t ht).2]) hAq
      have hv : 4*(shoot q C t).2.2-(shoot q C t).1^q*(shoot q C t).2.1 ≤
          2*(shoot q C τ).2.2 := by nlinarith [hedec t ht]
      have h1 := mul_le_mul_of_nonneg_left hv (speed_pos q (shoot q C t)).le
      have h2 := mul_le_mul_of_nonpos_right (hmb _ (hbox t ht))
        (show 2*(shoot q C τ).2.2 ≤ 0 by linarith)
      nlinarith
    have hSlopeNeg : 2*m*(shoot q C τ).2.2 < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hea
    have hexY : ∃ t ≥ τ, (shoot q C t).2.1 ≤ -c := by
      by_contra! hh
      apply no_bounded_growth (a := τ) (B := 1)
        (m := -(2*m*(shoot q C τ).2.2)) (neg_pos.mpr hSlopeNeg)
        (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).2.1.neg)
      · intro t ht
        have hd := hdBound t ht (hh t ht).le
        linarith
      · intro t ht
        change -(shoot q C t).2.1 ≤ 1
        linarith [(hyy t ht).1]
    obtain ⟨t₀,ht₀,hy₀⟩ := hexY
    have hyStay : ∀ t ≥ t₀, (shoot q C t).2.1 ≤ -c := by
      intro t ht
      apply image_le_of_deriv_right_lt_deriv_boundary
        (fun s hs ↦ (coordinate_slow_deriv (shoot_deriv q C s)).2.1.continuousAt.continuousWithinAt)
        (fun s hs ↦ (coordinate_slow_deriv (shoot_deriv q C s)).2.1.hasDerivWithinAt)
        hy₀ (fun s ↦ hasDerivAt_const s (-c)) ?_ (right_mem_Icc.mpr ht)
      intro s hs heq
      have hd := hdBound s (ht₀.trans hs.1) (le_of_eq heq.symm)
      have hneg : 2*m*(shoot q C τ).2.2 < 0 := hSlopeNeg
      exact hd.trans_lt hneg
    apply no_bounded_growth (a := t₀) (B := 0) (m := m*c) (mul_pos hm hcpos)
      (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.neg) ?_
      (fun t ht ↦ (neg_nonpos.mpr (hx t (ht₀.trans ht)).le))
    intro t ht
    have hb := hmb _ (hbox t (ht₀.trans ht))
    have h1 := mul_le_mul_of_nonneg_left (hyStay t ht) (speed_pos q (shoot q C t)).le
    have h2 := mul_le_mul_of_nonneg_right hb hcpos.le
    nlinarith
  obtain ⟨ρ,hρ,hxρ,hbefore⟩ := first_zero hc hxa.ne' hex
  have hxpos : ∀ t ∈ Ico τ ρ, 0 < (shoot q C t).1 := by
    intro t ht
    by_contra! hn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨hn,hxa.le⟩
    exact hbefore s ⟨hs.1,hs.2.trans_lt ht.2⟩ he
  have hxnon : ∀ t ∈ Icc τ ρ, 0 ≤ (shoot q C t).1 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hh | hh
    · exact (hxpos t ⟨ht.1,hh⟩).le
    · simpa only [hh,hxρ] using (le_rfl : (0 : ℝ) ≤ 0)
  have hp := falling_properties hq hρ.le hya hea hxnon
  have hyρ : (shoot q C ρ).2.1 = -1 := by
    have hn := (hp.2.2.1 ρ (right_mem_Icc.mpr hρ.le)).2
    have hi := shoot_invariant hq C ρ
    dsimp [inv] at hi
    rw [hxρ] at hi
    nlinarith
  exact ⟨ρ,hρ,hxρ,hyρ,hxpos,hp.2.2.2⟩



structure HalfOrbit (q : ℕ) (C : ℝ) where
  turn : ℝ
  ret : ℝ
  turn_pos : 0 < turn
  turn_lt_ret : turn < ret
  turn_y : (shoot q C turn).2.1 = 0
  turn_energy : (shoot q C turn).2.2 < 0
  ret_x : (shoot q C ret).1 = 0
  ret_y : (shoot q C ret).2.1 = -1
  x_pos : ∀ t ∈ Ioo (0 : ℝ) ret, 0 < (shoot q C t).1
  y_pos : ∀ t ∈ Ico (0 : ℝ) turn, 0 < (shoot q C t).2.1
  y_neg : ∀ t ∈ Ioc turn ret, (shoot q C t).2.1 < 0

lemma halfOrbit_nonempty {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : C ∈ Icc (0 : ℝ) 1) :
    Nonempty (HalfOrbit q C) := by
  obtain ⟨τ,hτ,hyτ,hypos,hxpos,hEτ⟩ := exists_turn hq hC
  obtain ⟨ρ,hρ,hxρ,hyρ,hxb,hyb⟩ := exists_return_from_turn hq hyτ hEτ
    (hxpos τ (right_mem_Ioc.mpr hτ))
  refine ⟨⟨τ,ρ,hτ,hρ,hyτ,hEτ,hxρ,hyρ,?_,hypos,hyb⟩⟩
  intro t ht
  by_cases hh : t ≤ τ
  · exact hxpos t ⟨ht.1,hh⟩
  · exact hxb t ⟨(lt_of_not_ge hh).le,ht.2⟩

lemma HalfOrbit.x_nonneg {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    ∀ t ∈ Icc (0 : ℝ) o.ret, 0 ≤ (shoot q C t).1 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hz
  · rw [← hz,shoot_zero]
  · rcases lt_or_eq_of_le ht.2 with hr | hr
    · exact (o.x_pos t ⟨hz,hr⟩).le
    · rw [hr,o.ret_x]

lemma HalfOrbit.energy_antitone {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    AntitoneOn (fun t ↦ (shoot q C t).2.2) (Icc (0 : ℝ) o.ret) :=
  slow_energy_antitone (fun t ht ↦ shoot_deriv q C t) o.x_nonneg

lemma HalfOrbit.energy_le_initial {q : ℕ} {C : ℝ} (o : HalfOrbit q C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) o.ret) : (shoot q C t).2.2 ≤ C := by
  have hh := o.energy_antitone (left_mem_Icc.mpr (o.turn_pos.trans o.turn_lt_ret).le) ht ht.1
  simpa only [shoot_zero] using hh

lemma HalfOrbit.ret_energy_neg {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    (shoot q C o.ret).2.2 < 0 := by
  exact (o.energy_antitone ⟨o.turn_pos.le,o.turn_lt_ret.le⟩
    (right_mem_Icc.mpr (o.turn_pos.trans o.turn_lt_ret).le) o.turn_lt_ret.le).trans_lt o.turn_energy

lemma HalfOrbit.out_y_nonneg {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    ∀ t ∈ Icc (0 : ℝ) o.turn, 0 ≤ (shoot q C t).2.1 := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hh | hh
  · exact (o.y_pos t ⟨ht.1,hh⟩).le
  · rw [hh,o.turn_y]

lemma HalfOrbit.out_x_mono {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    MonotoneOn (fun t ↦ (shoot q C t).1) (Icc (0 : ℝ) o.turn) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 o.turn)
    (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.hasDerivWithinAt)
  intro t ht
  exact mul_nonneg (speed_pos q (shoot q C t)).le (o.out_y_nonneg t (interior_subset ht))

lemma HalfOrbit.one_lt_amplitude {q : ℕ} (hq : 0 < q) (o : HalfOrbit q 1) :
    1 < (shoot q 1 o.turn).1 := by
  by_contra! ha
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hout : Icc (0 : ℝ) o.turn ⊆ Icc (0 : ℝ) o.ret :=
    Icc_subset_Icc le_rfl o.turn_lt_ret.le
  have hxx : ∀ t ∈ Icc (0 : ℝ) o.turn, (shoot q 1 t).1 ≤ 1 := by
    intro t ht
    exact (o.out_x_mono ht (right_mem_Icc.mpr o.turn_pos.le) ht.2).trans ha
  have hyy : ∀ t ∈ Icc (0 : ℝ) o.turn, (shoot q 1 t).2.1 ∈ Icc (0 : ℝ) 3 := by
    intro t ht
    refine ⟨o.out_y_nonneg t ht,?_⟩
    have hi := shoot_invariant hq 1 t
    dsimp [inv] at hi
    have hm := mul_le_mul_of_nonneg_left (o.energy_le_initial (hout ht)) (o.x_nonneg t (hout ht))
    nlinarith [hxx t ht]
  have hmono := slow_outgoing_barrier_monotone hq (a := 0) (b := o.turn) (B := 3)
    (fun t ht ↦ shoot_deriv q 1 t) (fun t ht ↦ o.x_nonneg t (hout ht)) hyy
  have hh := hmono (left_mem_Icc.mpr o.turn_pos.le)
    (right_mem_Icc.mpr o.turn_pos.le) o.turn_pos.le
  simp only [shoot_zero,zero_pow (Nat.ne_zero_of_lt hq),mul_zero,zero_div,add_zero] at hh
  have hpow : (shoot q 1 o.turn).1^q ≤ 1 :=
    pow_le_one₀ (o.x_pos o.turn ⟨o.turn_pos,o.turn_lt_ret⟩).le ha
  have hdiv : 3*(shoot q 1 o.turn).1^q/(4*q) ≤ (3/4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*q)).mpr
    nlinarith
  linarith [o.turn_energy]

lemma HalfOrbit.one_ret_energy_lower {q : ℕ} (hq : 0 < q) (o : HalfOrbit q 1) :
    -(3/8 : ℝ) ≤ (shoot q 1 o.ret).2.2 := by
  have ha := o.one_lt_amplitude hq
  have hc : Continuous (fun t ↦ (shoot q 1 t).1) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (coordinate_slow_deriv (shoot_deriv q 1 t)).1.continuousAt
  obtain ⟨s,hs,hxs⟩ := intermediate_value_Icc' o.turn_lt_ret.le hc.continuousOn
    ⟨by rw [o.ret_x]; norm_num,ha.le⟩
  change (shoot q 1 s).1 = 1 at hxs
  have hout : Icc o.turn o.ret ⊆ Icc (0 : ℝ) o.ret :=
    Icc_subset_Icc o.turn_pos.le le_rfl
  have hp := falling_properties hq o.turn_lt_ret.le o.turn_y o.turn_energy
    (fun t ht ↦ o.x_nonneg t (hout ht))
  have hmono := slow_falling_barrier_monotone hq (a := o.turn) (b := o.ret)
    (fun t ht ↦ shoot_deriv q 1 t) (fun t ht ↦ o.x_nonneg t (hout ht)) hp.2.2.1
  have hh := hmono hs (right_mem_Icc.mpr o.turn_lt_ret.le) hs.2
  simp only [o.ret_x,hxs,zero_pow (Nat.ne_zero_of_lt hq),one_pow,zero_div,sub_zero] at hh
  have hi := shoot_invariant hq 1 s
  dsimp [inv] at hi
  rw [hxs] at hi
  have he : -(1/8 : ℝ) ≤ (shoot q 1 s).2.2 := by nlinarith [sq_nonneg (shoot q 1 s).2.1]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hdiv : (1 : ℝ)/(4*q) ≤ (1/4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*q)).mpr
    linarith
  linarith



lemma eventually_uniform_pos {F : ℝ × ℝ → ℝ} (hc : Continuous F)
    {C : ℝ} {K : Set ℝ} (hK : IsCompact K) (hp : ∀ t ∈ K, 0 < F (C,t)) :
    ∀ᶠ D in 𝓝 C, ∀ t ∈ K, 0 < F (D,t) := by
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  exact (hc.tendsto (C,t)).eventually (Ioi_mem_nhds (hp t ht))

lemma exists_right_negative {f : ℝ → ℝ} {d a b : ℝ} (hd : HasDerivAt f d a)
    (hneg : d < 0) (hz : f a = 0) (hab : a < b) :
    ∃ t ∈ Ioo a b, f t < 0 := by
  have hs : ∀ᶠ t in 𝓝[>] a, slope f a t < 0 :=
    (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).eventually (Iio_mem_nhds hneg)
  obtain ⟨t,hst,ht⟩ := (hs.and (Ioo_mem_nhdsGT hab)).exists
  refine ⟨t,ht,?_⟩
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr ht.1)] at hst
  rw [hz] at hst
  linarith

abbrev EnergyParameter := Icc (0 : ℝ) 1

noncomputable def chosenHalf (q : ℕ) (hq : 0 < q) (C : EnergyParameter) : HalfOrbit q C :=
  Classical.choice (halfOrbit_nonempty hq C.property)

noncomputable def returnTime (q : ℕ) (hq : 0 < q) (C : EnergyParameter) : ℝ :=
  (chosenHalf q hq C).ret

lemma returnTime_continuous {q : ℕ} (hq : 0 < q) : Continuous (returnTime q hq) := by
  apply continuous_iff_continuousAt.mpr
  intro C₀
  let o := chosenHalf q hq C₀
  have hcX : Continuous (fun p : ℝ × ℝ ↦ (shoot q p.1 p.2).1) := (shoot_continuous q).fst
  have hcY : Continuous (fun p : ℝ × ℝ ↦ (shoot q p.1 p.2).2.1) := (shoot_continuous q).snd.fst
  apply tendsto_order.2
  constructor
  · intro a ha
    let u := o.turn/2
    let v := max u a
    have hu : 0 < u := by dsimp [u]; linarith [o.turn_pos]
    have hut : u < o.turn := by dsimp [u]; linarith [o.turn_pos]
    have hur : u < o.ret := hut.trans o.turn_lt_ret
    have hav : a ≤ v := le_max_right _ _
    have hvr : v < o.ret := max_lt hur ha
    have hYreal := eventually_uniform_pos hcY isCompact_Icc
      (fun t (ht : t ∈ Icc (0 : ℝ) u) ↦ o.y_pos t ⟨ht.1,ht.2.trans_lt hut⟩)
    have hXreal := eventually_uniform_pos hcX isCompact_Icc
      (fun t (ht : t ∈ Icc u v) ↦ o.x_pos t ⟨hu.trans_le ht.1,ht.2.trans_lt hvr⟩)
    have hY := (continuous_subtype_val.tendsto C₀).eventually hYreal
    have hX := (continuous_subtype_val.tendsto C₀).eventually hXreal
    filter_upwards [hY,hX] with C hY hX
    have hturn : u < (chosenHalf q hq C).turn := by
      by_contra! hh
      have hp := hY (chosenHalf q hq C).turn ⟨(chosenHalf q hq C).turn_pos.le,hh⟩
      rw [(chosenHalf q hq C).turn_y] at hp
      exact lt_irrefl _ hp
    have hret : v < returnTime q hq C := by
      by_contra! hh
      have hp := hX (chosenHalf q hq C).ret
        ⟨(hturn.trans (chosenHalf q hq C).turn_lt_ret).le,hh⟩
      rw [(chosenHalf q hq C).ret_x] at hp
      exact lt_irrefl _ hp
    exact hav.trans_lt hret
  · intro b hb
    have hd := (coordinate_slow_deriv (shoot_deriv q C₀ o.ret)).1
    rw [o.ret_y] at hd
    obtain ⟨t,ht,hxt⟩ := exists_right_negative hd
      (mul_neg_of_pos_of_neg (speed_pos q (shoot q C₀ o.ret)) (by norm_num)) o.ret_x hb
    have hreal : ∀ᶠ D : ℝ in 𝓝 (C₀ : ℝ), (shoot q D t).1 < 0 :=
      ((hcX.comp (continuous_id.prodMk continuous_const)).tendsto (C₀ : ℝ)).eventually
        (Iio_mem_nhds hxt)
    have hh := (continuous_subtype_val.tendsto C₀).eventually hreal
    filter_upwards [hh] with C hC
    have hret : returnTime q hq C < t := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hh | hh
      · have hp := (chosenHalf q hq C).x_pos t
          ⟨(o.turn_pos.trans o.turn_lt_ret).trans ht.1,hh⟩
        linarith
      · rw [hh,returnTime,(chosenHalf q hq C).ret_x] at hC
        exact lt_irrefl _ hC
    exact hret.trans ht.2

noncomputable def returnEnergy (q : ℕ) (hq : 0 < q) (C : EnergyParameter) : ℝ :=
  (shoot q C (returnTime q hq C)).2.2

lemma returnEnergy_continuous {q : ℕ} (hq : 0 < q) : Continuous (returnEnergy q hq) := by
  exact ((shoot_continuous q).comp
    (continuous_subtype_val.prodMk (returnTime_continuous hq))).snd.snd

lemma symmetric_half_exists {q : ℕ} (hq : 0 < q) :
    ∃ C : ℝ, ∃ o : HalfOrbit q C, 0 < C ∧ (shoot q C o.ret).2.2 = -C := by
  letI : PreconnectedSpace EnergyParameter :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let C₀ : EnergyParameter := ⟨0,by constructor <;> norm_num⟩
  let C₁ : EnergyParameter := ⟨1,by constructor <;> norm_num⟩
  let F : EnergyParameter → ℝ := fun C ↦ (C : ℝ)+returnEnergy q hq C
  have hc : Continuous F := continuous_subtype_val.add (returnEnergy_continuous hq)
  have h0 : F C₀ < 0 := by
    simpa only [F,C₀,zero_add,returnEnergy,returnTime] using (chosenHalf q hq C₀).ret_energy_neg
  have h1 : 0 < F C₁ := by
    have hb := (chosenHalf q hq C₁).one_ret_energy_lower hq
    change -(3/8 : ℝ) ≤ returnEnergy q hq C₁ at hb
    change 0 < 1+returnEnergy q hq C₁
    linarith
  obtain ⟨C,hC,hzero⟩ := isPreconnected_univ.intermediate_value
    (mem_univ C₀) (mem_univ C₁) hc.continuousOn ⟨h0.le,h1.le⟩
  have hz : (C : ℝ)+(shoot q C (chosenHalf q hq C).ret).2.2 = 0 := hzero
  refine ⟨C,chosenHalf q hq C,?_,by linarith⟩
  linarith [(chosenHalf q hq C).ret_energy_neg]



lemma HalfOrbit.out_x_strict {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    StrictMonoOn (fun t ↦ (shoot q C t).1) (Icc (0 : ℝ) o.turn) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 o.turn)
    (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(coordinate_slow_deriv (shoot_deriv q C t)).1.deriv]
  exact mul_pos (speed_pos q (shoot q C t)) (o.y_pos t ⟨ht.1.le,ht.2⟩)

lemma HalfOrbit.fall_x_strict {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    StrictAntiOn (fun t ↦ (shoot q C t).1) (Icc o.turn o.ret) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc o.turn o.ret)
    (fun t ht ↦ (coordinate_slow_deriv (shoot_deriv q C t)).1.continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(coordinate_slow_deriv (shoot_deriv q C t)).1.deriv]
  exact mul_neg_of_pos_of_neg (speed_pos q (shoot q C t)) (o.y_neg t ⟨ht.1,ht.2.le⟩)

lemma HalfOrbit.shoot_injOn {q : ℕ} {C : ℝ} (o : HalfOrbit q C) :
    InjOn (shoot q C) (Icc (0 : ℝ) o.ret) := by
  have hne : ∀ s ∈ Icc (0 : ℝ) o.ret, ∀ t ∈ Icc (0 : ℝ) o.ret,
      s < t → shoot q C s ≠ shoot q C t := by
    intro s hs t ht hst heq
    by_cases htu : t ≤ o.turn
    · have hh := o.out_x_strict ⟨hs.1,hst.le.trans htu⟩ ⟨ht.1,htu⟩ hst
      dsimp only at hh
      rw [heq] at hh
      exact lt_irrefl _ hh
    · by_cases hus : o.turn ≤ s
      · have hh := o.fall_x_strict ⟨hus,hs.2⟩ ⟨hus.trans hst.le,ht.2⟩ hst
        dsimp only at hh
        rw [heq] at hh
        exact lt_irrefl _ hh
      · have hp := o.y_pos s ⟨hs.1,lt_of_not_ge hus⟩
        have hn := o.y_neg t ⟨lt_of_not_ge htu,ht.2⟩
        rw [heq] at hp
        linarith
  intro s hs t ht heq
  rcases lt_trichotomy s t with hh | hh | hh
  · exact False.elim (hne s hs t ht hh heq)
  · exact hh
  · exact False.elim (hne t ht s hs hh heq.symm)

lemma physical_injective (q : ℕ) : Injective (physical q) := by
  rintro ⟨x,y,E⟩ ⟨x',y',E'⟩ heq
  simp only [physical,Prod.mk.injEq] at heq
  rcases heq with ⟨rfl,rfl,heq⟩
  congr 2
  linarith

def polyField (q : ℕ) (p : State) : State :=
  (p.2.1,p.2.2,-p.1^q*p.2.2-(q+1 : ℝ)*p.1^(q-1)*p.2.1^2)

def fieldState (q : ℕ) (p : State) : State :=
  (p.2.1,p.2.2,-|p.1|^q*p.2.2-(q+1 : ℝ)*(|p.1|^q/p.1)*p.2.1^2)

def energy (q : ℕ) (p : State) : ℝ :=
  p.1*p.2.2-p.2.1^2/2+p.1*|p.1|^q*p.2.1

lemma physical_continuous (q : ℕ) : Continuous (physical q) := by unfold physical; fun_prop

lemma energy_continuous (q : ℕ) : Continuous (energy q) := by unfold energy; fun_prop

lemma energy_physical {q : ℕ} {p : State} (hx : 0 ≤ p.1) :
    energy q (physical q p) = -inv p/2 := by
  simp only [energy,physical,inv,abs_of_nonneg hx]
  ring

lemma energy_neg (q : ℕ) (p : State) : energy q (-p) = energy q p := by
  rcases p with ⟨x,y,z⟩
  simp only [energy,Prod.fst_neg,Prod.snd_neg,abs_neg,neg_sq]
  ring

lemma fieldState_neg (q : ℕ) (p : State) : fieldState q (-p) = -fieldState q p := by
  rcases p with ⟨x,y,z⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · simp only [fieldState,Prod.fst_neg,Prod.snd_neg,abs_neg,neg_sq,div_neg]
      ring

lemma fieldState_eq_poly {q : ℕ} (hq : 0 < q) {p : State} (hx : 0 < p.1) :
    fieldState q p = polyField q p := by
  have hp : p.1^q/p.1 = p.1^(q-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq,pow_succ]
    exact mul_div_cancel_right₀ _ hx.ne'
  simp only [fieldState,polyField,abs_of_pos hx,hp]

lemma physical_slow_deriv {q : ℕ} {u : ℝ → State} {t : ℝ}
    (h : HasDerivAt u (slowed q (u t)) t) :
    HasDerivAt (fun s ↦ physical q (u s))
      (speed q (u t) • polyField q (physical q (u t))) t := by
  obtain ⟨hx,hy,he⟩ := coordinate_slow_deriv h
  have hz := (he.const_mul 4).sub ((hx.pow q).mul hy)
  have hz' : HasDerivAt (fun s ↦ 4*(u s).2.2-(u s).1^q*(u s).2.1)
      (speed q (u t)*(-(u t).1^q*(4*(u t).2.2-(u t).1^q*(u t).2.1)
        -(q+1 : ℝ)*(u t).1^(q-1)*(u t).2.1^2)) t := by
    convert! hz using 1 <;> simp only [Pi.pow_apply] <;> ring
  exact hx.prodMk (hy.prodMk hz')



structure PhysicalHalf (q : ℕ) where
  duration : ℝ
  curve : ℝ → State
  positive : 0 < duration
  continuous : Continuous curve
  start_x : (curve 0).1 = 0
  start_y : (curve 0).2.1 = 1
  opposite : curve duration = -curve 0
  x_pos : ∀ t ∈ Ioo (0 : ℝ) duration, 0 < (curve t).1
  injective : InjOn curve (Icc (0 : ℝ) duration)
  energy_const : ∀ t ∈ Icc (0 : ℝ) duration, energy q (curve t) = -(1/2 : ℝ)
  derivative : ∀ t ∈ Ioo (0 : ℝ) duration, HasDerivAt curve (polyField q (curve t)) t

lemma physicalHalf_nonempty {q : ℕ} (hq : 0 < q) : Nonempty (PhysicalHalf q) := by
  obtain ⟨C,o,hC,hsym⟩ := symmetric_half_exists hq
  have hret : 0 < o.ret := o.turn_pos.trans o.turn_lt_ret
  let clamp : ℝ → ℝ := fun t ↦ min o.ret (max 0 t)
  have hclamp : ∀ t, clamp t ∈ Icc (0 : ℝ) o.ret := by
    intro t
    exact ⟨le_min hret.le (le_max_left _ _),min_le_left _ _⟩
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) o.ret, clamp t = t := by
    intro t ht
    simp only [clamp,max_eq_right ht.1,min_eq_right ht.2]
  have hcSpeed : Continuous (speed q) := by
    have hd : Continuous (denominator q) := by unfold denominator; fun_prop
    exact hd.inv₀ (fun p ↦ (denominator_pos q p).ne')
  have hcShoot : Continuous (shoot q C) :=
    continuous_iff_continuousAt.mpr fun t ↦ (shoot_deriv q C t).continuousAt
  let σ : ℝ → ℝ := fun t ↦ speed q (shoot q C (clamp t))
  have hcσ : Continuous σ := hcSpeed.comp (hcShoot.comp (by unfold clamp; fun_prop))
  obtain ⟨m,hm,hmb⟩ := speed_lower (q := q)
    (isCompact_Icc.image hcShoot)
    ⟨shoot q C 0,⟨0,left_mem_Icc.mpr hret.le,rfl⟩⟩
  have hσlower : ∀ t, m ≤ σ t := fun t ↦ hmb _ ⟨clamp t,hclamp t,rfl⟩
  obtain ⟨e,he0,he',hβ'⟩ := U4Time.positive_clock hcσ hm hσlower
  let P := e o.ret
  let γ : ℝ → State := fun t ↦ physical q (shoot q C (e.symm t))
  have hP : 0 < P := by
    have hh := e.strictMono hret
    simpa only [he0] using hh
  have hβ0 : e.symm 0 = 0 :=
    (congrArg e.symm he0).symm.trans (e.symm_apply_apply 0)
  have hβP : e.symm P = o.ret := e.symm_apply_apply o.ret
  have hβIcc : ∀ t ∈ Icc (0 : ℝ) P, e.symm t ∈ Icc (0 : ℝ) o.ret := by
    intro t ht
    constructor
    · simpa only [hβ0] using e.symm.monotone ht.1
    · simpa only [hβP] using e.symm.monotone ht.2
  have hβIoo : ∀ t ∈ Ioo (0 : ℝ) P, e.symm t ∈ Ioo (0 : ℝ) o.ret := by
    intro t ht
    constructor
    · simpa only [hβ0] using e.symm.strictMono ht.1
    · simpa only [hβP] using e.symm.strictMono ht.2
  have hγc : Continuous γ := (physical_continuous q).comp (hcShoot.comp e.symm.continuous)
  have huP : shoot q C o.ret = (0,-1,-C) := by
    apply Prod.ext o.ret_x
    exact Prod.ext o.ret_y hsym
  have hγ0 : γ 0 = (0,1,4*C) := by
    simp only [γ,hβ0,shoot_zero,physical,zero_pow (Nat.ne_zero_of_lt hq),zero_mul,sub_zero]
  have hγP : γ P = -γ 0 := by
    rw [hγ0]
    simp only [γ,hβP,huP,physical,zero_pow (Nat.ne_zero_of_lt hq),zero_mul,sub_zero]
    ext <;> simp <;> ring
  refine ⟨⟨P,γ,hP,hγc,?_,?_,hγP,?_,?_,?_,?_⟩⟩
  · rw [hγ0]
  · rw [hγ0]
  · intro t ht
    exact o.x_pos _ (hβIoo t ht)
  · intro s hs t ht heq
    change physical q (shoot q C (e.symm s)) = physical q (shoot q C (e.symm t)) at heq
    exact e.symm.injective (o.shoot_injOn (hβIcc s hs) (hβIcc t ht) (physical_injective q heq))
  · intro t ht
    change energy q (physical q (shoot q C (e.symm t))) = -(1/2 : ℝ)
    rw [energy_physical (o.x_nonneg _ (hβIcc t ht)),shoot_invariant hq]
    norm_num
  · intro t ht
    have hd := (physical_slow_deriv (shoot_deriv q C (e.symm t))).scomp t (hβ' t)
    have hσeq : σ (e.symm t) = speed q (shoot q C (e.symm t)) := by
      dsimp [σ]
      rw [hclamp_eq _ (Ioo_subset_Icc_self (hβIoo t ht))]
    simpa only [γ,Function.comp_def,hσeq,smul_smul,
      inv_mul_cancel₀ (speed_pos q (shoot q C (e.symm t))).ne',one_smul] using hd



lemma polyField_continuous (q : ℕ) : Continuous (polyField q) := by unfold polyField; fun_prop

lemma PhysicalHalf.field_integrable {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) o.duration) (hb : b ∈ Icc (0 : ℝ) o.duration) :
    IntervalIntegrable (fun t ↦ fieldState q (o.curve t)) MeasureTheory.volume a b := by
  apply (((polyField_continuous q).comp o.continuous).intervalIntegrable a b).congr_uIoo
  intro t ht
  have hi : t ∈ Ioo (0 : ℝ) o.duration :=
    ⟨(le_min ha.1 hb.1).trans_lt ht.1,ht.2.trans_le (max_le ha.2 hb.2)⟩
  exact (fieldState_eq_poly hq (o.x_pos t hi)).symm

lemma PhysicalHalf.integral_eq {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) o.duration) (hb : b ∈ Icc (0 : ℝ) o.duration) :
    (∫ t in a..b, fieldState q (o.curve t)) = o.curve b-o.curve a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right o.continuous.continuousOn ?_
    (o.field_integrable hq ha hb)
  intro t ht
  have hi : t ∈ Ioo (0 : ℝ) o.duration :=
    ⟨(le_min ha.1 hb.1).trans_lt ht.1,ht.2.trans_le (max_le ha.2 hb.2)⟩
  rw [fieldState_eq_poly hq (o.x_pos t hi)]
  exact (o.derivative t hi).hasDerivWithinAt

lemma PhysicalHalf.x_nonneg {q : ℕ} (o : PhysicalHalf q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) o.duration) : 0 ≤ (o.curve t).1 := by
  rcases eq_or_lt_of_le ht.1 with hh | hh
  · rw [← hh,o.start_x]
  · rcases lt_or_eq_of_le ht.2 with he | he
    · exact (o.x_pos t ⟨hh,he⟩).le
    · rw [he,o.opposite]
      simpa only [Prod.fst_neg,o.start_x,neg_zero] using (le_rfl : (0 : ℝ) ≤ 0)

def PhysicalHalf.join {q : ℕ} (o : PhysicalHalf q) (t : ℝ) : State :=
  if t ≤ o.duration then o.curve t else -o.curve (t-o.duration)

lemma PhysicalHalf.join_left {q : ℕ} (o : PhysicalHalf q) {t : ℝ} (ht : t ≤ o.duration) :
    o.join t = o.curve t := if_pos ht

lemma PhysicalHalf.join_right {q : ℕ} (o : PhysicalHalf q) {t : ℝ} (ht : o.duration ≤ t) :
    o.join t = -o.curve (t-o.duration) := by
  by_cases hh : t ≤ o.duration
  · have he : t = o.duration := le_antisymm hh ht
    rw [he,o.join_left le_rfl,sub_self,o.opposite]
  · exact if_neg hh

lemma PhysicalHalf.join_continuous {q : ℕ} (o : PhysicalHalf q) : Continuous o.join := by
  apply Continuous.if_le o.continuous
    ((o.continuous.comp (continuous_id.sub continuous_const)).neg) continuous_id continuous_const
  intro t ht
  change t = o.duration at ht
  change o.curve t = -o.curve (t-o.duration)
  rw [ht,sub_self,o.opposite]

lemma PhysicalHalf.join_integrable_left {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) o.duration) :
    IntervalIntegrable (fun s ↦ fieldState q (o.join s)) MeasureTheory.volume 0 t := by
  apply (o.field_integrable hq (left_mem_Icc.mpr o.positive.le) ht).congr_uIoo
  intro s hs
  rw [uIoo_of_le ht.1] at hs
  change fieldState q (o.curve s) = fieldState q (o.join s)
  rw [o.join_left (hs.2.le.trans ht.2)]

lemma PhysicalHalf.join_integral_left {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) o.duration) :
    (∫ s in (0 : ℝ)..t, fieldState q (o.join s)) = o.curve t-o.curve 0 := by
  calc (∫ s in (0 : ℝ)..t, fieldState q (o.join s))
      = ∫ s in (0 : ℝ)..t, fieldState q (o.curve s) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht.1
        intro s hs
        change fieldState q (o.join s) = fieldState q (o.curve s)
        rw [o.join_left (hs.2.le.trans ht.2)]
    _ = o.curve t-o.curve 0 := o.integral_eq hq (left_mem_Icc.mpr o.positive.le) ht

lemma PhysicalHalf.join_integrable_right {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc o.duration (2*o.duration)) :
    IntervalIntegrable (fun s ↦ fieldState q (o.join s)) MeasureTheory.volume o.duration t := by
  have hi : t-o.duration ∈ Icc (0 : ℝ) o.duration := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := ((o.field_integrable hq (left_mem_Icc.mpr o.positive.le) hi).neg).comp_sub_right o.duration
  simp only [zero_add,sub_add_cancel] at h
  apply h.congr_uIoo
  intro s hs
  rw [uIoo_of_le ht.1] at hs
  change -(fieldState q (o.curve (s-o.duration))) = fieldState q (o.join s)
  rw [o.join_right hs.1.le,fieldState_neg]

lemma PhysicalHalf.join_integral_right {q : ℕ} (o : PhysicalHalf q) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc o.duration (2*o.duration)) :
    (∫ s in o.duration..t, fieldState q (o.join s)) = -(o.curve (t-o.duration)-o.curve 0) := by
  have hi : t-o.duration ∈ Icc (0 : ℝ) o.duration := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  calc (∫ s in o.duration..t, fieldState q (o.join s))
      = ∫ s in o.duration..t, -(fieldState q (o.curve (s-o.duration))) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht.1
        intro s hs
        change fieldState q (o.join s) = -(fieldState q (o.curve (s-o.duration)))
        rw [o.join_right hs.1.le,fieldState_neg]
    _ = -(∫ s in (0 : ℝ)..(t-o.duration), fieldState q (o.curve s)) := by
      rw [intervalIntegral.integral_neg]
      congr 1
      simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
        (fun s ↦ fieldState q (o.curve s)) o.duration (a := o.duration) (b := t)
    _ = -(o.curve (t-o.duration)-o.curve 0) := by
      rw [o.integral_eq hq (left_mem_Icc.mpr o.positive.le) hi]

structure FiniteLoop (q : ℕ) where
  period : ℝ
  curve : ℝ → State
  positive : 0 < period
  continuous : Continuous curve
  closed : curve period = curve 0
  injective : InjOn curve (Ico (0 : ℝ) period)
  integrable : IntervalIntegrable (fun t ↦ fieldState q (curve t)) MeasureTheory.volume 0 period
  primitive : ∀ t ∈ Icc (0 : ℝ) period,
    (∫ s in (0 : ℝ)..t, fieldState q (curve s)) = curve t-curve 0
  energy_const : ∀ t ∈ Icc (0 : ℝ) period, energy q (curve t) = -(1/2 : ℝ)

lemma finiteLoop_nonempty {q : ℕ} (hq : 0 < q) : Nonempty (FiniteLoop q) := by
  obtain ⟨o⟩ := physicalHalf_nonempty hq
  have hclosed : o.join (2*o.duration) = o.join 0 := by
    rw [o.join_right (by linarith [o.positive]),o.join_left o.positive.le,
      (by ring : 2*o.duration-o.duration=o.duration),o.opposite,neg_neg]
  have hinj : InjOn o.join (Ico (0 : ℝ) (2*o.duration)) := by
    intro s hs t ht heq
    have mixed : ∀ a ∈ Icc (0 : ℝ) o.duration, ∀ b ∈ Ioo o.duration (2*o.duration),
        o.curve a ≠ -o.curve (b-o.duration) := by
      intro a ha b hb hh
      have hnon := o.x_nonneg ha
      have hpos := o.x_pos (b-o.duration) ⟨by linarith [hb.1],by linarith [hb.2]⟩
      have hc := congrArg Prod.fst hh
      change (o.curve a).1 = -(o.curve (b-o.duration)).1 at hc
      linarith
    by_cases hsP : s ≤ o.duration
    · by_cases htP : t ≤ o.duration
      · rw [o.join_left hsP,o.join_left htP] at heq
        exact o.injective ⟨hs.1,hsP⟩ ⟨ht.1,htP⟩ heq
      · rw [o.join_left hsP,o.join_right (lt_of_not_ge htP).le] at heq
        exact False.elim (mixed s ⟨hs.1,hsP⟩ t ⟨lt_of_not_ge htP,ht.2⟩ heq)
    · by_cases htP : t ≤ o.duration
      · rw [o.join_right (lt_of_not_ge hsP).le,o.join_left htP] at heq
        exact False.elim (mixed t ⟨ht.1,htP⟩ s ⟨lt_of_not_ge hsP,hs.2⟩ heq.symm)
      · rw [o.join_right (lt_of_not_ge hsP).le,o.join_right (lt_of_not_ge htP).le] at heq
        have hh := o.injective (x₁ := s-o.duration) (x₂ := t-o.duration)
          ⟨by linarith [lt_of_not_ge hsP],by linarith [hs.2]⟩
          ⟨by linarith [lt_of_not_ge htP],by linarith [ht.2]⟩ (neg_injective heq)
        linarith
  have hL := o.join_integrable_left hq (right_mem_Icc.mpr o.positive.le)
  have hR := o.join_integrable_right hq
    (right_mem_Icc.mpr (show o.duration ≤ 2*o.duration by linarith [o.positive]))
  refine ⟨⟨2*o.duration,o.join,by linarith [o.positive],o.join_continuous,hclosed,hinj,
    hL.trans hR,?_,?_⟩⟩
  · intro t ht
    by_cases htP : t ≤ o.duration
    · rw [o.join_integral_left hq ⟨ht.1,htP⟩,o.join_left htP,o.join_left o.positive.le]
    · have hRt := o.join_integrable_right hq ⟨(lt_of_not_ge htP).le,ht.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hL hRt,
        o.join_integral_left hq (right_mem_Icc.mpr o.positive.le),
        o.join_integral_right hq ⟨(lt_of_not_ge htP).le,ht.2⟩,
        o.join_right (lt_of_not_ge htP).le,o.join_left o.positive.le,o.opposite]
      abel
  · intro t ht
    by_cases htP : t ≤ o.duration
    · rw [o.join_left htP]
      exact o.energy_const t ⟨ht.1,htP⟩
    · rw [o.join_right (lt_of_not_ge htP).le,energy_neg]
      exact o.energy_const (t-o.duration) ⟨by linarith [lt_of_not_ge htP],by linarith [ht.2]⟩



def StateTrajectory (q : ℕ) (u : ℝ → State) : Prop :=
  Continuous u ∧
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ fieldState q (u s)) MeasureTheory.volume a b) ∧
    ∀ a b : ℝ, u b = u a+∫ s in a..b, fieldState q (u s)

structure PeriodicOrbit (q : ℕ) where
  period : ℝ
  positive : 0 < period
  circle : AddCircle period → State
  embedding : Topology.IsEmbedding circle
  trajectory : StateTrajectory q (fun t ↦ circle (t : AddCircle period))
  energy_const : ∀ θ, energy q (circle θ) = -(1/2 : ℝ)

lemma periodicOrbit_nonempty {q : ℕ} (hq : 0 < q) : Nonempty (PeriodicOrbit q) := by
  obtain ⟨o⟩ := finiteLoop_nonempty hq
  letI : Fact (0 < o.period) := ⟨o.positive⟩
  let c : AddCircle o.period → State := AddCircle.liftIco o.period 0 o.curve
  have hc : Continuous c := AddCircle.liftIco_zero_continuous o.closed.symm o.continuous.continuousOn
  have hinj : Injective c := by
    intro θ ψ heq
    have hh := o.injective
      (show ((AddCircle.equivIco o.period 0 θ : ℝ)) ∈ Ico 0 o.period by
        simpa only [zero_add] using (AddCircle.equivIco o.period 0 θ).property)
      (show ((AddCircle.equivIco o.period 0 ψ : ℝ)) ∈ Ico 0 o.period by
        simpa only [zero_add] using (AddCircle.equivIco o.period 0 ψ).property) heq
    exact (AddCircle.equivIco o.period 0).injective (Subtype.ext hh)
  let v : ℝ → State := fun t ↦ c (t : AddCircle o.period)
  have hvc : Continuous v := hc.comp (AddCircle.continuous_mk' o.period)
  have hvper : Periodic v o.period := by intro t; exact congrArg c (AddCircle.coe_add_period o.period t)
  have hvon : ∀ t ∈ Ico (0 : ℝ) o.period, v t = o.curve t := by
    intro t ht
    exact AddCircle.liftIco_zero_coe_apply ht
  have hv0 : v 0 = o.curve 0 := hvon 0 (left_mem_Ico.mpr o.positive)
  let F : ℝ → State := fun t ↦ fieldState q (v t)
  have hFper : Periodic F o.period := by intro t; dsimp [F]; rw [hvper t]
  have hFint : IntervalIntegrable F MeasureTheory.volume 0 o.period := by
    apply o.integrable.congr_uIoo
    intro t ht
    rw [uIoo_of_le o.positive.le] at ht
    dsimp [F]
    rw [hvon t ⟨ht.1.le,ht.2⟩]
  have hInt := hFper.intervalIntegrable₀ o.positive.ne' hFint
  have hWhole : (∫ t in (0 : ℝ)..o.period, F t) = 0 := by
    calc (∫ t in (0 : ℝ)..o.period, F t)
        = ∫ t in (0 : ℝ)..o.period, fieldState q (o.curve t) := by
          apply intervalIntegral.integral_congr_Ioo_of_le o.positive.le
          intro t ht
          dsimp [F]
          rw [hvon t ⟨ht.1.le,ht.2⟩]
      _ = 0 := by rw [o.primitive o.period (right_mem_Icc.mpr o.positive.le),o.closed,sub_self]
  let A : ℝ → State := fun t ↦ ∫ s in (0 : ℝ)..t, F s
  have hAper : Periodic A o.period := by
    intro t
    simpa only [zero_add,hWhole,add_zero] using hFper.intervalIntegral_add_eq_add 0 t hInt
  have hAon : ∀ t ∈ Ico (0 : ℝ) o.period, A t = o.curve t-o.curve 0 := by
    intro t ht
    calc A t = ∫ s in (0 : ℝ)..t, fieldState q (o.curve s) := by
          apply intervalIntegral.integral_congr_Ioo_of_le ht.1
          intro s hs
          dsimp [F]
          rw [hvon s ⟨hs.1.le,hs.2.trans ht.2⟩]
      _ = o.curve t-o.curve 0 := o.primitive t ⟨ht.1,ht.2.le⟩
  have hGlobal : ∀ t, v t = v 0+A t := by
    intro t
    let s : ℝ := AddCircle.equivIco o.period 0 (t : AddCircle o.period)
    have hs : s ∈ Ico (0 : ℝ) o.period := by
      simpa only [zero_add] using (AddCircle.equivIco o.period 0 (t : AddCircle o.period)).property
    have hco : (s : AddCircle o.period) = (t : AddCircle o.period) := AddCircle.coe_equivIco
    have hvs : v s = v t := congrArg c hco
    have hAs : A s = A t := by
      simpa only [Periodic.lift_coe] using congrArg hAper.lift hco
    calc v t = v s := hvs.symm
      _ = o.curve s := hvon s hs
      _ = v 0+A t := by rw [← hAs,hAon s hs,hv0]; abel
  have hTraj : StateTrajectory q v := by
    refine ⟨hvc,hInt,?_⟩
    intro a b
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt 0 a) (hInt a b)
    change A a+(∫ s in a..b, F s) = A b at hadd
    calc v b = v 0+A b := hGlobal b
      _ = v 0+(A a+∫ s in a..b, F s) := by rw [hadd]
      _ = v a+∫ s in a..b, F s := by rw [hGlobal a]; abel
  refine ⟨⟨o.period,o.positive,c,(hc.isClosedEmbedding hinj).isEmbedding,hTraj,?_⟩⟩
  intro θ
  have hs := (AddCircle.equivIco o.period 0 θ).property
  change energy q (o.curve (AddCircle.equivIco o.period 0 θ)) = -(1/2 : ℝ)
  apply o.energy_const
  exact ⟨hs.1,by simpa only [zero_add] using hs.2.le⟩



abbrev Radius := Ioi (0 : ℝ)

def scale (q : ℕ) (r : ℝ) (p : State) : State :=
  (r*p.1,r^(q+1)*p.2.1,r^(2*q+1)*p.2.2)

def scaleCLM (q : ℕ) (r : ℝ) : State →L[ℝ] State where
  toFun := scale q r
  map_add' p p' := by ext <;> simp only [scale,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a p := by
    ext <;> simp only [scale,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring
  cont := by unfold scale; fun_prop

lemma scale_inv (q : ℕ) {r : ℝ} (hr : r ≠ 0) (p : State) :
    scale q r⁻¹ (scale q r p) = p := by
  ext <;> simp [scale,inv_pow,mul_assoc,hr]

lemma scale_continuous (q : ℕ) : Continuous (fun p : ℝ × State ↦ scale q p.1 p.2) := by
  unfold scale
  fun_prop

def scaleBundle (q : ℕ) : State × Radius ≃ₜ State × Radius where
  toFun p := (scale q p.2 p.1,p.2)
  invFun p := (scale q (p.2 : ℝ)⁻¹ p.1,p.2)
  left_inv p := by
    apply Prod.ext
    · exact scale_inv q p.2.property.ne' p.1
    · rfl
  right_inv p := by
    apply Prod.ext
    · simpa only [inv_inv] using scale_inv q (inv_ne_zero p.2.property.ne') p.1
    · rfl
  continuous_toFun := by unfold scale; fun_prop
  continuous_invFun := by
    have hi : Continuous (fun p : State × Radius ↦ (p.2 : ℝ)⁻¹) :=
      (continuous_subtype_val.comp continuous_snd).inv₀ (fun p ↦ p.2.property.ne')
    unfold scale
    fun_prop

lemma energy_scale (q : ℕ) {r : ℝ} (hr : 0 < r) (p : State) :
    energy q (scale q r p) = r^(2*q+2)*energy q p := by
  rcases p with ⟨x,y,z⟩
  simp only [energy,scale,abs_mul,abs_of_pos hr,mul_pow,Nat.mul_comm 2 q,
    pow_add,pow_mul,pow_one,pow_two]
  ring

lemma field_scale {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (p : State) :
    fieldState q (scale q r p) = r^q • scale q r (fieldState q p) := by
  rcases p with ⟨x,y,z⟩
  by_cases hx : x = 0
  · subst x
    ext <;> simp only [scale,fieldState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      abs_zero,zero_pow (Nat.ne_zero_of_lt hq),mul_zero,zero_mul,zero_div,mul_neg,neg_zero,sub_zero,
      Nat.mul_comm 2 q,pow_add,pow_mul,pow_one,pow_two] <;> ring
  · ext <;> simp only [scale,fieldState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      abs_mul,abs_of_pos hr,mul_pow,Nat.mul_comm 2 q,pow_add,pow_mul,pow_one,pow_two]
    <;> field_simp [hr.ne',hx]
    <;> ring

lemma radius_power_embedding (n : ℕ) (hn : n ≠ 0) :
    Topology.IsEmbedding (fun r : Radius ↦ (r : ℝ)^n) := by
  letI : PreconnectedSpace Radius := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hc : Continuous (fun r : Radius ↦ (r : ℝ)^n) := by fun_prop
  have hm : StrictMono (fun r : Radius ↦ (r : ℝ)^n) := by
    intro r s hrs
    exact pow_lt_pow_left₀ (show (r : ℝ) < (s : ℝ) from hrs)
      (show (0 : ℝ) ≤ (r : ℝ) from r.property.le) hn
  apply hm.isEmbedding_of_ordConnected
  apply isPreconnected_iff_ordConnected.mp
  simpa only [image_univ] using isPreconnected_univ.image (fun r : Radius ↦ (r : ℝ)^n) hc.continuousOn

lemma cylinder_embedding {q : ℕ} (o : PeriodicOrbit q) :
    Topology.IsEmbedding (fun p : AddCircle o.period × Radius ↦ scale q p.2 (o.circle p.1)) := by
  let c : AddCircle o.period × Radius → State := fun p ↦ scale q p.2 (o.circle p.1)
  have hc : Continuous c := (scale_continuous q).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (o.embedding.continuous.comp continuous_fst))
  have hJ : Topology.IsEmbedding (fun p : AddCircle o.period × Radius ↦ (c p,p.2)) :=
    (scaleBundle q).isEmbedding.comp (o.embedding.prodMap Topology.IsEmbedding.id)
  have hAug : Topology.IsEmbedding (fun p : AddCircle o.period × Radius ↦ (c p,(p.2 : ℝ)^(2*q+2))) :=
    (Topology.IsEmbedding.id.prodMap (radius_power_embedding (2*q+2) (by omega))).comp hJ
  have hg : Continuous (fun p : State ↦ (p,-2*energy q p)) :=
    continuous_id.prodMk ((energy_continuous q).const_mul (-2))
  apply Topology.IsEmbedding.of_comp hc hg
  convert! hAug using 1
  funext p
  change (c p,-2*energy q (c p)) = (c p,(p.2 : ℝ)^(2*q+2))
  congr 1
  change -2*energy q (scale q p.2 (o.circle p.1)) = (p.2 : ℝ)^(2*q+2)
  rw [energy_scale q p.2.property,o.energy_const]
  ring



lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) MeasureTheory.volume a b :=
  ⟨L.integrable_comp hf.1,L.integrable_comp hf.2⟩

lemma StateTrajectory.scaled {q : ℕ} (hq : 0 < q) {u : ℝ → State} (hu : StateTrajectory q u)
    {r : ℝ} (hr : 0 < r) : StateTrajectory q (fun t ↦ scale q r (u (r^q*t))) := by
  let k := r^q
  have hk : k ≠ 0 := (pow_pos hr q).ne'
  let v : ℝ → State := fun t ↦ scale q r (u (k*t))
  have hc : Continuous v := (scaleCLM q r).continuous.comp
    (hu.1.comp (continuous_const.mul continuous_id))
  have hfield : (fun t ↦ fieldState q (v t)) =
      (fun t ↦ k • (scaleCLM q r) (fieldState q (u (k*t)))) := by
    funext t
    exact field_scale hq hr (u (k*t))
  have hb (a b : ℝ) : IntervalIntegrable (fun t ↦ fieldState q (u (k*t))) MeasureTheory.volume a b := by
    have hh := (hu.2.1 (k*a) (k*b)).comp_mul_left (c := k)
    simpa only [mul_div_cancel_left₀ _ hk] using hh
  have hi (a b : ℝ) : IntervalIntegrable (fun t ↦ fieldState q (v t)) MeasureTheory.volume a b := by
    rw [hfield]
    exact (clm_intervalIntegrable (scaleCLM q r) (hb a b)).smul k
  have hIntegral (a b : ℝ) : (∫ t in a..b, fieldState q (v t)) =
      (scaleCLM q r) (∫ s in (k*a)..(k*b), fieldState q (u s)) := by
    calc (∫ t in a..b, fieldState q (v t))
        = k • (scaleCLM q r) (∫ t in a..b, fieldState q (u (k*t))) := by
          rw [hfield,intervalIntegral.integral_smul,(scaleCLM q r).intervalIntegral_comp_comm (hb a b)]
      _ = (scaleCLM q r) (k • ∫ t in a..b, fieldState q (u (k*t))) :=
        (map_smul (scaleCLM q r) k _).symm
      _ = (scaleCLM q r) (∫ s in (k*a)..(k*b), fieldState q (u s)) := by
        rw [intervalIntegral.smul_integral_comp_mul_left (fun s ↦ fieldState q (u s)) k]
  refine ⟨hc,hi,?_⟩
  intro a b
  calc v b = (scaleCLM q r) (u (k*b)) := rfl
    _ = (scaleCLM q r) (u (k*a)+(∫ s in (k*a)..(k*b), fieldState q (u s))) :=
      congrArg (scaleCLM q r) (hu.2.2 (k*a) (k*b))
    _ = (scaleCLM q r) (u (k*a))+(scaleCLM q r) (∫ s in (k*a)..(k*b), fieldState q (u s)) :=
      (scaleCLM q r).map_add _ _
    _ = v a+∫ t in a..b, fieldState q (v t) := by rw [hIntegral]; rfl

abbrev Phase := Fin 3 → ℝ

def statePhase : State ≃L[ℝ] Phase where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun p := (p 0,p 1,p 2)
  left_inv p := rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' p p' := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def fieldPhase (q : ℕ) (p : Phase) : Phase :=
  ![p 1,p 2,-|p 0|^q*p 2-(q+1 : ℝ)*(|p 0|^q/p 0)*(p 1)^2]

def PhaseTrajectory (q : ℕ) (u : ℝ → Phase) : Prop :=
  Continuous u ∧
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ fieldPhase q (u s)) MeasureTheory.volume a b) ∧
    ∀ a b : ℝ, u b = u a+∫ s in a..b, fieldPhase q (u s)

lemma field_statePhase (q : ℕ) (p : State) : statePhase (fieldState q p) = fieldPhase q (statePhase p) := rfl

lemma StateTrajectory.toPhase {q : ℕ} {u : ℝ → State} (hu : StateTrajectory q u) :
    PhaseTrajectory q (fun t ↦ statePhase (u t)) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun s ↦ fieldPhase q (statePhase (u s)))
      MeasureTheory.volume a b := by
    change IntervalIntegrable (fun s ↦ statePhase.toContinuousLinearMap (fieldState q (u s))) _ a b
    exact clm_intervalIntegrable statePhase.toContinuousLinearMap (hu.2.1 a b)
  refine ⟨statePhase.continuous.comp hu.1,hi,?_⟩
  intro a b
  calc statePhase (u b) = statePhase (u a+∫ s in a..b, fieldState q (u s)) :=
        congrArg statePhase (hu.2.2 a b)
    _ = statePhase (u a)+∫ s in a..b, fieldPhase q (statePhase (u s)) := by
      rw [map_add]
      congr 1
      exact (statePhase.toContinuousLinearMap.intervalIntegral_comp_comm (hu.2.1 a b)).symm

lemma cylinder_exists {q : ℕ} (hq : 0 < q) :
    ∃ (c : AddCircle (1 : ℝ) × Radius → Phase) (T : Radius → ℝ),
      Topology.IsEmbedding c ∧
        ∀ r : Radius, 0 < T r ∧ PhaseTrajectory q
          (fun t ↦ c (((t/T r : ℝ) : AddCircle (1 : ℝ)),r)) := by
  obtain ⟨o⟩ := periodicOrbit_nonempty hq
  let e := AddCircle.homeomorphAddCircle (1 : ℝ) o.period (by norm_num) o.positive.ne'
  let cS : AddCircle (1 : ℝ) × Radius → State := fun p ↦ scale q p.2 (o.circle (e p.1))
  let c : AddCircle (1 : ℝ) × Radius → Phase := fun p ↦ statePhase (cS p)
  let T : Radius → ℝ := fun r ↦ o.period/(r : ℝ)^q
  have hcS : Topology.IsEmbedding cS := (cylinder_embedding o).comp
    (e.isEmbedding.prodMap Topology.IsEmbedding.id)
  have hc : Topology.IsEmbedding c := statePhase.toHomeomorph.isEmbedding.comp hcS
  refine ⟨c,T,hc,?_⟩
  intro r
  have hr : (0 : ℝ) < (r : ℝ) := r.property
  refine ⟨div_pos o.positive (pow_pos hr q),?_⟩
  have ht := (o.trajectory.scaled hq hr).toPhase
  have heq : (fun t ↦ c (((t/T r : ℝ) : AddCircle (1 : ℝ)),r)) =
      (fun t ↦ statePhase (scale q r (o.circle (((r : ℝ)^q*t : ℝ) : AddCircle o.period)))) := by
    funext t
    have hreal : (t/(o.period/(r : ℝ)^q))*o.period = (r : ℝ)^q*t := by
      field_simp [o.positive.ne',(pow_pos hr q).ne']
      <;> ring
    simp only [c,cS,e,T,AddCircle.homeomorphAddCircle_apply_mk,inv_one,one_mul,hreal]
  rw [heq]
  exact ht

end U4Chazy

-- Llibre, Novaes and Valls, arXiv:2307.00087, Conjecture 1.
-- The all-q energy shooting argument, positive clock, reflected integral
-- orbit and homogeneous scaling cylinder are proved above.
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00087.main := by
  intro q hq
  exact U4Chazy.cylinder_exists hq
