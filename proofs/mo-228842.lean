import OMAStatements.S_mo_228842
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_228842 Set Real Filter
open scoped Topology
namespace Proof_S_mo_228842

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : ℝ → E} {a b s : ℝ} {R : ℝ → E →L[ℝ] E}

private lemma regular (h : ContDiff ℝ 2 J) (hs : J s ≠ 0) :
    DifferentiableAt ℝ (radius J) s ∧ DifferentiableAt ℝ (deriv (radius J)) s := by
  have hh : ContDiffAt ℝ 2 (radius J) s := h.contDiffAt.norm ℝ hs
  exact ⟨hh.differentiableAt (by norm_num),
    (hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩

private lemma first (h : ContDiff ℝ 2 J) (hs : J s ≠ 0) :
    radius J s * deriv (radius J) s = inner ℝ (J s) (deriv J s) := by
  have hJ := (h.differentiable (by norm_num) s).hasDerivAt.norm_sq
  have hf := (regular h hs).1.hasDerivAt.pow 2
  have he := hf.unique hJ
  norm_num at he
  linarith

private lemma intrinsic (h : ContDiff ℝ 2 J) (hs : J s ≠ 0) :
    gauss J s = -deriv (deriv (radius J)) s / radius J s := by
  obtain ⟨hf, hg⟩ := regular h hs
  have hn : radius J s ≠ 0 := norm_ne_zero_iff.mpr hs
  have he : deriv (gamma (radius J)) s =
      -(deriv (radius J) s * deriv (radius J) s +
        radius J s * deriv (deriv (radius J)) s) :=
    (hf.hasDerivAt.mul hg.hasDerivAt).neg.deriv
  unfold gauss
  dsimp only
  rw [he, gamma]
  field_simp
  ring

private lemma second (h : ContDiff ℝ 2 J) (hs : J s ≠ 0)
    (hr : deriv (deriv J) s = -(R s (J s))) :
    (deriv (radius J) s)^2 + radius J s * deriv (deriv (radius J)) s =
      ‖deriv J s‖^2 - inner ℝ (R s (J s)) (J s) := by
  obtain ⟨hf,hg⟩ := regular h hs
  have he : (fun t => radius J t * deriv (radius J) t) =ᶠ[𝓝 s]
      (fun t => inner ℝ (J t) (deriv J t)) := by
    filter_upwards [h.continuous.continuousAt.eventually_ne hs] with t ht
    exact first h ht
  have hd := (h.differentiable (by norm_num) s).hasDerivAt.inner ℝ
    (h.differentiable_deriv_two s).hasDerivAt
  have e := (hf.hasDerivAt.mul hg.hasDerivAt).unique (hd.congr_of_eventuallyEq he)
  rw [hr, inner_neg_right, real_inner_comm (R s (J s)), real_inner_self_eq_norm_sq] at e
  linarith

private lemma speed (h : ContDiff ℝ 2 J) (hs : J s ≠ 0) :
    ‖deriv J s‖^2 = (deriv (radius J) s)^2 +
      (radius J s)^2 * ‖deriv (direction J) s‖^2 := by
  have hf := (regular h hs).1
  have hn : radius J s ≠ 0 := norm_ne_zero_iff.mpr hs
  have ht : DifferentiableAt ℝ (direction J) s :=
    (hf.inv hn).smul (h.differentiable (by norm_num) s)
  have ht1 {t : ℝ} (he : J t ≠ 0) : ‖direction J t‖ = 1 := by
    simp [direction, norm_smul, norm_ne_zero_iff.mpr he]
  have he : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 s] (fun t => ‖direction J t‖^2) := by
    filter_upwards [h.continuous.continuousAt.eventually_ne hs] with t h0
    simp [ht1 h0]
  have orth : inner ℝ (direction J s) (deriv (direction J) s) = 0 := by
    have z := (ht.hasDerivAt.norm_sq.congr_of_eventuallyEq he).unique (hasDerivAt_const s 1)
    linarith
  have prod : J = fun t => radius J t • direction J t := by
    funext t
    by_cases hx : J t = 0
    · simp [radius, direction, hx]
    · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) (J t)).symm
  have hd : deriv J s = deriv (radius J) s • direction J s +
      radius J s • deriv (direction J) s := by
    conv_lhs => rw [prod]
    exact (hf.hasDerivAt.smul ht.hasDerivAt).deriv.trans (add_comm _ _)
  rw [hd, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orth,
    norm_smul, norm_smul, ht1 hs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

private lemma correction (h : ContDiff ℝ 2 J) (hs : J s ≠ 0)
    (hr : deriv (deriv J) s = -(R s (J s))) :
    gauss J s = ambient J R s - ‖deriv (direction J) s‖^2 := by
  have hn : radius J s ≠ 0 := norm_ne_zero_iff.mpr hs
  have q := second h hs hr
  rw [speed h hs] at q
  rw [intrinsic h hs]
  change -deriv (deriv (radius J)) s / radius J s =
    inner ℝ (R s (J s)) (J s) / (radius J s)^2 - ‖deriv (direction J) s‖^2
  field_simp
  linarith

private lemma bound (h : ContDiff ℝ 2 J) (hs : J s ≠ 0) :
    ‖deriv (radius J) s‖ ≤ ‖deriv J s‖ := by
  have he := speed h hs
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private noncomputable def wr (f : ℝ → ℝ) (a k t : ℝ) :=
  deriv f t * sin (k*(t-a)) - f t * (k*cos (k*(t-a)))

private lemma endpoint {k : ℝ} {l : Filter ℝ} (h : ContDiff ℝ 2 J)
    (hl : l ≤ 𝓝 s) (hz : J s = 0) (hs : sin (k*(s-a)) = 0)
    (hne : ∀ᶠ t in l, J t ≠ 0) : Tendsto (wr (radius J) a k) l (𝓝 0) := by
  have hc : Continuous (fun t => sin (k*(t-a))) := by fun_prop
  have hd : Continuous (fun t => k*cos (k*(t-a))) := by fun_prop
  have h1 : Tendsto (fun t => deriv (radius J) t * sin (k*(t-a))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Tendsto (fun t => ‖deriv J t‖ * ‖sin (k*(t-a))‖) l (𝓝 0) := by
      have he := ((h.continuous_deriv (by norm_num)).norm.mul hc.norm).tendsto s
      simpa [hs] using! he.mono_left hl
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [hne] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bound h ht) (norm_nonneg _)
  have h2 : Tendsto (fun t => radius J t * (k*cos (k*(t-a)))) l (𝓝 0) := by
    have he := (h.continuous.norm.mul hd).tendsto s
    simpa [radius, hz] using! he.mono_left hl
  simpa [wr] using! h1.sub h2

private lemma attain (hab : a < b) (h : ContDiff ℝ 2 J) (ha : J a = 0) (hb : J b = 0)
    (hne : ∀ t ∈ Ioo a b, J t ≠ 0) : ∃ t ∈ Ioo a b, gauss J t = (π/(b-a))^2 := by
  let k := π/(b-a)
  have hlen := sub_pos.mpr hab
  have hk : 0 < k := div_pos pi_pos hlen
  have hpi : k*(b-a) = π := div_mul_cancel₀ _ hlen.ne'
  have hl : Tendsto (wr (radius J) a k) (𝓝[>] a) (𝓝 0) :=
    endpoint h nhdsWithin_le_nhds ha (by simp) (by filter_upwards [Ioo_mem_nhdsGT hab] using hne)
  have hr : Tendsto (wr (radius J) a k) (𝓝[<] b) (𝓝 0) :=
    endpoint h nhdsWithin_le_nhds hb (by rw [hpi, sin_pi])
      (by filter_upwards [Ioo_mem_nhdsLT hab] using hne)
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero' hab hl hr
  have ht0 := hne t ht
  obtain ⟨hf,hg⟩ := regular h ht0
  have hd : HasDerivAt (fun x => k*(x-a)) k t := by
    simpa using! ((hasDerivAt_id' t).sub_const a).const_mul k
  have hwr : deriv (wr (radius J) a k) t =
      (deriv (deriv (radius J)) t + k^2 * radius J t) * sin (k*(t-a)) := by
    have hp := ((hg.hasDerivAt.mul hd.sin).sub
      (hf.hasDerivAt.mul (hd.cos.const_mul k))).deriv
    exact hp.trans (by ring)
  have hs : 0 < sin (k*(t-a)) := by
    apply sin_pos_of_pos_of_lt_pi (mul_pos hk (sub_pos.mpr ht.1))
    rw [← hpi]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 a) hk
  have hzero := (mul_eq_zero.mp (hwr.symm.trans he)).resolve_right hs.ne'
  refine ⟨t, ht, ?_⟩
  rw [intrinsic h ht0, div_eq_iff (show radius J t ≠ 0 from norm_ne_zero_iff.mpr ht0)]
  change -deriv (deriv (radius J)) t = k ^ 2 * radius J t
  linarith

private lemma component (h : ContDiff ℝ 2 J) (ha : J a = 0) (hb : J b = 0)
    (hx : ∃ t ∈ Ioo a b, J t ≠ 0) :
    ∃ l u : ℝ, a ≤ l ∧ l < u ∧ u ≤ b ∧ J l = 0 ∧ J u = 0 ∧
      ∀ t ∈ Ioo l u, J t ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := hx
  have hc : IsClosed {t | J t = 0} := isClosed_eq h.continuous continuous_const
  obtain ⟨l, ⟨⟨hal,hlx⟩,hl⟩, hmax⟩ :=
    ((isCompact_Icc (a := a) (b := x)).inter_right hc).exists_isMaxOn
      ⟨a, ⟨le_rfl,hx.1.le⟩,ha⟩ continuousOn_id
  obtain ⟨u, ⟨⟨hxu,hub⟩,hu⟩, hmin⟩ :=
    ((isCompact_Icc (a := x) (b := b)).inter_right hc).exists_isMinOn
      ⟨b, ⟨hx.2.le,le_rfl⟩,hb⟩ continuousOn_id
  have hlx' : l < x := lt_of_le_of_ne hlx (fun he => hx0 (he ▸ (show J l = 0 from hl)))
  refine ⟨l, u, hal, hlx'.trans_le hxu, hub, hl, hu, ?_⟩
  intro t ht he
  rcases le_total t x with htx | hxt
  · exact ht.1.not_ge (hmax (show t ∈ Icc a x ∩ {z | J z = 0}
      from ⟨⟨hal.trans ht.1.le, htx⟩,he⟩))
  · exact ht.2.not_ge (hmin (show t ∈ Icc x b ∩ {z | J z = 0}
      from ⟨⟨hxt, ht.2.le.trans hub⟩,he⟩))

private lemma normal (h : ContDiff ℝ 2 J) (ha : J a = 0) {v : E}
    (hK : ∀ t ∈ Icc a b, inner ℝ (deriv J t) v = 0)
    (hs : s ∈ Icc a b) : inner ℝ (J s) v = 0 := by
  rcases hs.1.eq_or_lt with he | hlt
  · simp [← he, ha]
  have hd (t : ℝ) (ht : t ∈ Ioo a s) :
      HasDerivAt (fun r => inner ℝ (J r) v) (0:ℝ) t := by
    have h0 := hK t ⟨ht.1.le,ht.2.le.trans hs.2⟩
    simpa [h0] using (h.differentiable (by norm_num) t).hasDerivAt.inner ℝ (hasDerivAt_const t v)
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hlt
    (h.continuous.inner continuous_const).continuousOn hd
  rw [eq_div_iff (sub_pos.mpr hlt).ne', ha, inner_zero_left, sub_zero, zero_mul] at he
  exact he.symm

end Proof_S_mo_228842
open Proof_S_mo_228842

theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro F _ _ a b v J R hab hv h ha hb hK hJ
  refine ⟨?_, ?_, attain hab h ha hb, ?_⟩
  · intro s hs u w
    have hn : inner ℝ v (J s) = 0 := (real_inner_comm _ _).trans (normal h ha hK hs)
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hn, norm_smul,
      norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    unfold radius
    ring
  · intro s hs hne
    have he := correction h hne (hJ s hs)
    refine ⟨intrinsic h hne, he, he.le.trans (sub_le_self _ (sq_nonneg _)), ?_⟩
    rw [he]
    simp
  · intro hx
    obtain ⟨l,u,hal,hlu,hub,hl,hu,hne⟩ := component h ha hb hx
    obtain ⟨s,hs,he⟩ := attain hlu h hl hu hne
    have hs' : s ∈ Ioo a b := ⟨hal.trans_lt hs.1, hs.2.trans_le hub⟩
    refine ⟨s,hs',hne s hs,?_,?_⟩
    · rw [he]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left pi_pos.le (sub_pos.mpr hlu) (by linarith)) 2
    · rw [correction h (hne s hs) (hJ s (Ioo_subset_Icc_self hs'))]
      exact sub_le_self _ (sq_nonneg _)

