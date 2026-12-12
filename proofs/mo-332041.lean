import OMAStatements.S_mo_332041
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_332041 Filter Topology
namespace FluxContinuity

lemma radial {q r C : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    {s e : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, (s n - r) * (s n ^ q - r ^ q) ≤
      e n * (|s n - r| + |s n ^ q - r ^ q| + C)) : Tendsto s atTop (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := Real.continuousAt_rpow_const (r ^ q) q⁻¹ (Or.inr (inv_nonneg.mpr hq.le))
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp ht ε hε
  have heC : Tendsto (fun n => e n * C) atTop (𝓝 0) := by
    simpa using he.mul_const C
  filter_upwards [h, he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
    he.eventually (gt_mem_nhds (show 0 < δ/3 by positivity)),
    heC.eventually (gt_mem_nhds (show 0 < ε*δ/3 by positivity))] with n hn h₁ h₂ h₃
  rw [Real.dist_eq]
  by_contra! hx
  have hy : δ ≤ |s n ^ q - r ^ q| := by
    by_contra! hh
    have h' := hb (x := s n ^ q) (by rwa [Real.dist_eq])
    simp only [Real.rpow_rpow_inv (hs n) hq.ne', Real.rpow_rpow_inv hr hq.ne', Real.dist_eq] at h'
    exact hx.not_gt h'
  have hp : 0 ≤ (s n - r) * (s n ^ q - r ^ q) := by
    rcases le_total r (s n) with hl | hl
    · exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (Real.rpow_le_rpow hr hl hq.le))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (sub_nonpos.mpr (Real.rpow_le_rpow (hs n) hl hq.le))
  rw [← abs_of_nonneg hp, abs_mul] at hn
  change e n * C < ε * δ / 3 at h₃
  have ha := mul_le_mul_of_nonneg_right (show 3 * e n ≤ |s n - r| by linarith)
    (abs_nonneg (s n ^ q - r ^ q))
  have hb' := mul_le_mul_of_nonneg_left (show 3 * e n ≤ |s n ^ q - r ^ q| by linarith)
    (abs_nonneg (s n - r))
  have hprod := mul_le_mul hx hy hδ.le (abs_nonneg _)
  linarith

variable {X G F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]

lemma strong [UniformConvexSpace G] {x : G} {z : ℕ → G} {q : ℝ}
    (L : G →ₗ[ℝ] ℝ) (heq : L x = ‖x‖ ^ q * ‖x‖)
    (hle : ∀ v, |L v| ≤ ‖x‖ ^ q * ‖v‖)
    (hn : Tendsto (fun n => ‖z n‖) atTop (𝓝 ‖x‖))
    (ht : Tendsto (fun n => L (z n)) atTop (𝓝 (L x))) :
    Tendsto z atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst x
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hn)
  have hr := norm_pos_iff.mpr hx
  have hq := Real.rpow_pos_of_pos hr q
  let y := fun n => (‖x‖ / ‖z n‖) • z n
  have hp : ∀ᶠ n in atTop, 0 < ‖z n‖ := hn.eventually (lt_mem_nhds hr)
  have hL : Tendsto (fun n => L (y n)) atTop (𝓝 (L x)) := by
    simp only [y, map_smul, smul_eq_mul]
    simpa only [Pi.div_apply, div_self hr.ne', one_mul] using
      ((tendsto_const_nhds (x := ‖x‖)).div hn hr.ne').mul ht
  have hy : Tendsto y atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hd, h⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub G hε ‖x‖
    have hb : L x - ‖x‖ ^ q * δ < L x := sub_lt_self _ (mul_pos hq hd)
    filter_upwards [hp, hL.eventually (lt_mem_nhds hb)] with n hpos hclose
    rw [dist_eq_norm]
    by_contra! hfar
    have hv : ‖y n‖ ≤ ‖x‖ := by
      unfold y
      rw [norm_smul_of_nonneg (div_nonneg hr.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hw := (le_abs_self _).trans (hle (y n + x))
    rw [map_add] at hw
    have hh := mul_le_mul_of_nonneg_left (h hv le_rfl hfar) hq.le
    nlinarith
  have hs : Tendsto (fun n => ‖z n‖ / ‖x‖) atTop (𝓝 1) := by
    simpa [hr.ne'] using hn.div_const ‖x‖
  have hzy := hs.smul hy
  rw [one_smul] at hzy
  apply hzy.congr'
  filter_upwards [hp] with n hpos
  dsimp only [y]
  rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hpos.ne', one_smul]

variable {P : Problem X G F}

noncomputable def error (P : Problem X G F) (f F' : F) (g g' : X) :=
  ‖P.D (g' - g)‖ + P.K * ‖F' - f‖

lemma defect {f f' : F} {g g' u u' : X} (hu : Solves P f g u) (hu' : Solves P f' g' u')
    (L L' : G →ₗ[ℝ] ℝ)
    (hL : ∀ v, |L v| ≤ ‖P.D u‖ ^ (P.p - 1) * ‖v‖)
    (hL' : ∀ v, |L' v| ≤ ‖P.D u'‖ ^ (P.p - 1) * ‖v‖)
    (hw : ∀ w ∈ P.V, L (P.D w) = P.rhs f w)
    (hw' : ∀ w ∈ P.V, L' (P.D w) = P.rhs f' w)
    (ha : ‖P.D (g' - g)‖ ≤ 1) :
    L' (P.D u') - L' (P.D u) - (L (P.D u') - L (P.D u)) ≤
    error P f f' g g' *
      (‖P.D u'‖ + ‖P.D u‖ + 1 + ‖P.D u'‖ ^ (P.p - 1) + ‖P.D u‖ ^ (P.p - 1)) := by
  let w := (u' - u) - (g' - g)
  have hmem : w ∈ P.V := by
    rw [show w = (u'-g') - (u-g) by unfold w; abel]
    exact P.V.sub_mem hu'.1 hu.1
  have hnorm : ‖P.D w‖ ≤ ‖P.D u'‖ + ‖P.D u‖ + 1 := by
    dsimp [w]
    rw [map_sub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ha)
  have hload := (le_abs_self _).trans (P.forcing f' f w hmem)
  rw [← hw' _ hmem, ← hw _ hmem] at hload
  have hbound := hload.trans (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg P.hK (norm_nonneg _)))
  dsimp only [w] at hbound
  simp only [map_sub] at hbound
  have hA := (le_abs_self _).trans (hL' (P.D (g' - g)))
  have hB := (neg_le_abs _).trans (hL (P.D (g' - g)))
  have h₁ : 0 ≤ ‖P.D (g' - g)‖ * (‖P.D u'‖ + ‖P.D u‖ + 1) := by positivity
  have h₂ := mul_nonneg (mul_nonneg P.hK (norm_nonneg (f' - f)))
    (add_nonneg (Real.rpow_nonneg (norm_nonneg (P.D u')) (P.p - 1))
      (Real.rpow_nonneg (norm_nonneg (P.D u)) (P.p - 1)))
  unfold error
  simp only [map_sub] at hA hB h₁ ⊢
  linarith

lemma gradient [UniformConvexSpace G]
    {f : F} {g u : X} {fn : ℕ → F} {gn un : ℕ → X}
    (h : Solves P f g u) (hn : ∀ n, Solves P (fn n) (gn n) (un n))
    (hf : Tendsto fn atTop (𝓝 f)) (hg : Tendsto gn atTop (𝓝 g)) :
    Tendsto (fun n => P.D (un n)) atTop (𝓝 (P.D u)) := by
  let q := P.p - 1
  let r := ‖P.D u‖
  let s := fun n => ‖P.D (un n)‖
  let e := fun n => error P f (fn n) g (gn n)
  let W := fun n => s n + r + 1 + s n ^ q + r ^ q
  have hq : 0 < q := sub_pos.mpr P.hp
  have hr : 0 ≤ r := norm_nonneg _
  have hs : ∀ n, 0 ≤ s n := fun n => norm_nonneg _
  have hd : Tendsto (fun n => ‖P.D (gn n - g)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using
      ((P.D.continuous.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hg)).norm
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, error, mul_zero, add_zero] using
      hd.add ((tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul P.K)
  obtain ⟨L, hLeq, hL, hw⟩ := h.2
  have hmain : ∀ᶠ n in atTop,
      (s n - r) * (s n ^ q - r ^ q) ≤ e n * W n ∧
      r ^ q * s n - L (P.D (un n)) ≤ e n * W n := by
    filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with n hsmall
    obtain ⟨J, hJeq, hJ, hv⟩ := (hn n).2
    have bound := defect h (hn n) L J hL hJ hw hv hsmall.le
    rw [hJeq, hLeq] at bound
    change s n ^ q * s n - J (P.D u) - (L (P.D (un n)) - r ^ q * r) ≤ e n * W n at bound
    have ha : L (P.D (un n)) ≤ r ^ q * s n := (le_abs_self _).trans (hL _)
    have hb : J (P.D u) ≤ s n ^ q * r := (le_abs_self _).trans (hJ _)
    have hp : 0 ≤ (s n - r) * (s n ^ q - r ^ q) := by
      rcases le_total r (s n) with ht | ht
      · exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (Real.rpow_le_rpow hr ht hq.le))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
          (sub_nonpos.mpr (Real.rpow_le_rpow (hs n) ht hq.le))
    constructor <;> linarith
  have hnorm : Tendsto s atTop (𝓝 r) := by
    apply radial (C := 2*r + 1 + 2*r^q) hq hr hs he
    filter_upwards [hmain] with n hgap
    refine hgap.1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · dsimp only [W]
      linarith [le_abs_self (s n - r), le_abs_self (s n ^ q - r ^ q)]
    · exact add_nonneg (norm_nonneg _) (mul_nonneg P.hK (norm_nonneg _))
  have hpow : Tendsto (fun n => s n ^ q) atTop (𝓝 (r ^ q)) :=
    ((Real.continuous_rpow_const hq.le).tendsto r).comp hnorm
  have herr : Tendsto (fun n => e n * W n) atTop (𝓝 0) := by
    simpa only [W, zero_mul] using
      he.mul ((((hnorm.add_const r).add_const 1).add hpow).add_const (r ^ q))
  apply strong L hLeq hL hnorm
  rw [hLeq]
  have htop := hnorm.const_mul (r ^ q)
  have hlow : Tendsto (fun n => r ^ q * s n - e n * W n) atTop (𝓝 (r ^ q * r)) := by
    simpa only [sub_zero] using htop.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow htop ?_ ?_
  · filter_upwards [hmain] with n hg'
    linarith [hg'.2]
  · exact Eventually.of_forall fun n => (le_abs_self _).trans (hL _)

end FluxContinuity

lemma FluxContinuity.general : General := by
  intro X G F _ _ _ _ _ _ P f g u fn gn un h hn hf hg
  have hd := FluxContinuity.gradient h hn hf hg
  let w := fun n => (un n - gn n) - (u - g)
  have hw : Tendsto (fun n => P.D (w n)) atTop (𝓝 0) := by
    have ht := hd.sub ((P.D.continuous.tendsto g).comp hg)
    simpa only [Function.comp_def, w, map_sub] using (tendsto_sub_nhds_zero_iff.mpr ht)
  have hw' : Tendsto w atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hm : Tendsto (fun n => P.K * ‖P.D (w n)‖) atTop (𝓝 0) := by
      simpa using hw.norm.const_mul P.K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => norm_nonneg _) (fun n => P.poincare _ (P.V.sub_mem (hn n).1 h.1))
  have hh := (hw'.add_const (u - g)).add hg
  simpa [w] using hh

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro A _ H f g u fn gn un h hn hf hg
  let P : Problem A.State A.Grad A.Load :=
    { p := A.p.toReal
      hp := A.hp
      V := A.zeroTrace
      D := ContinuousLinearMap.snd ℝ _ _
      rhs := A.loadPair
      K := H.K
      hK := H.hK
      poincare := H.poincare
      forcing := H.forcing }
  have bridge : ∀ (a : A.Load) (b v : A.State), A.Weak a b v → Solves P a b v := by
    intro a b v hv
    let L : A.Grad →ₗ[ℝ] ℝ :=
      { toFun := A.flux v.2
        map_add' := H.add v.2
        map_smul' := H.smul v.2 }
    exact ⟨hv.1, L, H.energy _, H.holder _, hv.2⟩
  exact FluxContinuity.general _ _ _ P f g u fn gn un
    (bridge _ _ _ h) (fun n => bridge _ _ _ (hn n)) hf hg
