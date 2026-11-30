import OMAStatements.S_mo_247117
import Mathlib

namespace OMA.P247117

open Set Filter Metric
open scoped Topology

def ell (i : ℚ × ℚ) (x : ℝ × ℝ) : ℝ := (i.1 : ℝ) * x.2 - (i.2 : ℝ) * x.1

lemma ell_add (i : ℚ × ℚ) (x y : ℝ × ℝ) : ell i (x + y) = ell i x + ell i y := by
  unfold ell
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma ell_sub (i : ℚ × ℚ) (x y : ℝ × ℝ) : ell i (x - y) = ell i x - ell i y := by
  unfold ell
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

lemma ell_smul (i : ℚ × ℚ) (c : ℝ) (x : ℝ × ℝ) : ell i (c • x) = c * ell i x := by
  unfold ell
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

noncomputable def T (g : ℚ × ℚ → ℝ) (x : ℝ × ℝ) : ℝ := ∑' i, g i * |ell i x|

structure Good (g : ℚ × ℚ → ℝ) : Prop where
  pos : ∀ i, 0 < g i
  summ : ∀ x, Summable (fun i => g i * |ell i x|)

lemma exists_good : ∃ g, Good g := by
  obtain ⟨w, hw, c, hc, -⟩ := posSumOfEncodable (ι := ℚ × ℚ) (one_pos : (0 : ℝ) < 1)
  refine ⟨fun i => w i / (1 + |(i.1 : ℝ)| + |(i.2 : ℝ)|), fun i => ?_, fun x => ?_⟩
  · have := hw i
    positivity
  apply Summable.of_nonneg_of_le (f := fun i => w i * (|x.1| + |x.2|))
  · intro i
    have := hw i
    positivity
  · intro i
    have hd : 0 < 1 + |(i.1 : ℝ)| + |(i.2 : ℝ)| := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have h1 : |ell i x| ≤ (1 + |(i.1 : ℝ)| + |(i.2 : ℝ)|) * (|x.1| + |x.2|) := by
      unfold ell
      calc |(i.1 : ℝ) * x.2 - (i.2 : ℝ) * x.1| ≤ |(i.1 : ℝ) * x.2| + |(i.2 : ℝ) * x.1| :=
            abs_sub _ _
        _ = |(i.1 : ℝ)| * |x.2| + |(i.2 : ℝ)| * |x.1| := by rw [abs_mul, abs_mul]
        _ ≤ _ := by
          nlinarith [abs_nonneg (i.1 : ℝ), abs_nonneg (i.2 : ℝ), abs_nonneg x.1, abs_nonneg x.2,
            mul_nonneg (abs_nonneg (i.1 : ℝ)) (abs_nonneg x.1),
            mul_nonneg (abs_nonneg (i.2 : ℝ)) (abs_nonneg x.2)]
    calc w i * |ell i x| ≤ w i * ((1 + |(i.1 : ℝ)| + |(i.2 : ℝ)|) * (|x.1| + |x.2|)) :=
          mul_le_mul_of_nonneg_left h1 (hw i).le
      _ = w i * (|x.1| + |x.2|) * (1 + |(i.1 : ℝ)| + |(i.2 : ℝ)|) := by ring
  · exact hc.summable.mul_right _

lemma T_add_le {g : ℚ × ℚ → ℝ} (hg : Good g) (x y : ℝ × ℝ) :
    T g (x + y) ≤ T g x + T g y := by
  unfold T
  rw [← (hg.summ x).tsum_add (hg.summ y)]
  apply Summable.tsum_le_tsum _ (hg.summ _) ((hg.summ x).add (hg.summ y))
  intro i
  rw [ell_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hg.pos i).le

lemma T_smul {g : ℚ × ℚ → ℝ} (c : ℝ) (x : ℝ × ℝ) : T g (c • x) = |c| * T g x := by
  unfold T
  rw [← tsum_mul_left]
  congr 1
  ext i
  rw [ell_smul, abs_mul]
  ring

lemma T_kink {g : ℚ × ℚ → ℝ} (hg : Good g) (i : ℚ × ℚ) (z u : ℝ × ℝ) (hz : ell i z = 0) :
    2 * T g z + 2 * g i * |ell i u| ≤ T g (z + u) + T g (z - u) := by
  have hsum : Summable (fun j => g j * |ell j (z + u)| + g j * |ell j (z - u)| -
      2 * (g j * |ell j z|)) :=
    ((hg.summ _).add (hg.summ _)).sub ((hg.summ z).mul_left 2)
  have hnn : ∀ j, 0 ≤ g j * |ell j (z + u)| + g j * |ell j (z - u)| -
      2 * (g j * |ell j z|) := by
    intro j
    have h1 := abs_add_le (ell j (z + u)) (ell j (z - u))
    rw [ell_add, ell_sub, show ell j z + ell j u + (ell j z - ell j u) = 2 * ell j z by ring,
      abs_mul, abs_two] at h1
    rw [ell_add, ell_sub]
    have h2 := mul_nonneg (hg.pos j).le (sub_nonneg.2 h1)
    linarith
  have key : 2 * g i * |ell i u| ≤ ∑' j, (g j * |ell j (z + u)| + g j * |ell j (z - u)| -
      2 * (g j * |ell j z|)) := by
    have k := hsum.le_tsum i (fun j _ => hnn j)
    have e : g i * |ell i (z + u)| + g i * |ell i (z - u)| - 2 * (g i * |ell i z|) =
        2 * g i * |ell i u| := by
      rw [ell_add, ell_sub, hz, zero_add, zero_sub, abs_neg, abs_zero]
      ring
    rw [← e]
    exact k
  rw [((hg.summ _).add (hg.summ _)).tsum_sub ((hg.summ z).mul_left 2),
    (hg.summ _).tsum_add (hg.summ _), tsum_mul_left] at key
  unfold T
  linarith

structure Kinky (g : ℚ × ℚ → ℝ) (N : ℝ × ℝ → ℝ) : Prop where
  gpos : ∀ i, 0 < g i
  add : ∀ x y, N (x + y) ≤ N x + N y
  smul : ∀ (c : ℝ) x, N (c • x) = |c| * N x
  ge : ∀ x, ‖x‖ ≤ N x
  kink : ∀ i z u, ell i z = 0 → 2 * N z + 2 * g i * |ell i u| ≤ N (z + u) + N (z - u)

lemma kinky_of_good {g : ℚ × ℚ → ℝ} (hg : Good g) : Kinky g (fun x => ‖x‖ + T g x) where
  gpos := hg.pos
  add := fun x y => by
    have h1 := norm_add_le x y
    have h2 := T_add_le hg x y
    show ‖x + y‖ + T g (x + y) ≤ (‖x‖ + T g x) + (‖y‖ + T g y)
    linarith
  smul := fun c x => by
    show ‖c • x‖ + T g (c • x) = |c| * (‖x‖ + T g x)
    rw [norm_smul, T_smul, Real.norm_eq_abs]
    ring
  ge := fun x => by
    show ‖x‖ ≤ ‖x‖ + T g x
    have h1 : 0 ≤ T g x := tsum_nonneg (fun i => mul_nonneg (hg.pos i).le (abs_nonneg _))
    linarith
  kink := fun i z u hz => by
    show 2 * (‖z‖ + T g z) + 2 * g i * |ell i u| ≤
      (‖z + u‖ + T g (z + u)) + (‖z - u‖ + T g (z - u))
    have h1 := T_kink hg i z u hz
    have h2 := norm_add_le (z + u) (z - u)
    have e : z + u + (z - u) = (2 : ℝ) • z := by module
    rw [e, norm_smul, Real.norm_eq_abs, abs_two] at h2
    linarith

lemma Kinky.cont {g : ℚ × ℚ → ℝ} {N : ℝ × ℝ → ℝ} (h : Kinky g N) : Continuous N := by
  have hC : ∀ x, N x ≤ (N (1, 0) + N (0, 1)) * ‖x‖ := by
    intro x
    have hx : x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) = x := by
      ext <;> simp
    have h1 := h.add (x.1 • ((1 : ℝ), (0 : ℝ))) (x.2 • ((0 : ℝ), (1 : ℝ)))
    rw [hx, h.smul, h.smul] at h1
    have a1 : |x.1| ≤ ‖x‖ := norm_fst_le x
    have a2 : |x.2| ≤ ‖x‖ := norm_snd_le x
    have n1 : 0 ≤ N (1, 0) := (norm_nonneg _).trans (h.ge _)
    have n2 : 0 ≤ N (0, 1) := (norm_nonneg _).trans (h.ge _)
    nlinarith [mul_le_mul_of_nonneg_right a1 n1, mul_le_mul_of_nonneg_right a2 n2]
  apply (LipschitzWith.of_le_add_mul' (N (1, 0) + N (0, 1)) ?_).continuous
  intro x y
  have h1 := h.add y (x - y)
  rw [add_sub_cancel] at h1
  rw [dist_eq_norm]
  linarith [hC (x - y)]

lemma Kinky.props {g : ℚ × ℚ → ℝ} {N : ℝ × ℝ → ℝ} (h : Kinky g N) :
    ({x | N x < 1} : Set (ℝ × ℝ)).Nonempty ∧ IsOpen {x | N x < 1} ∧
      Bornology.IsBounded {x | N x < 1} ∧ Convex ℝ {x | N x < 1} := by
  have hN00 : N 0 = 0 := by
    have := h.smul 0 0
    simpa using this
  refine ⟨⟨0, ?_⟩, isOpen_lt h.cont continuous_const, ?_, ?_⟩
  · show N 0 < 1
    rw [hN00]
    exact one_pos
  · apply (Metric.isBounded_ball (x := (0 : ℝ × ℝ)) (r := 1)).subset
    intro x hx
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (h.ge x) hx
  · rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    show N (a • x + b • y) < 1
    have h1 := h.add (a • x) (b • y)
    rw [h.smul, h.smul, abs_of_pos ha, abs_of_pos hb] at h1
    have hx' : N x < 1 := hx
    have hy' : N y < 1 := hy
    nlinarith [mul_lt_mul_of_pos_left hx' ha, mul_lt_mul_of_pos_left hy' hb]

lemma tangent {U : Set (ℝ × ℝ)} (hU : IsOpen U) {r : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hr : DifferentiableAt ℝ r q) (hq : q ∈ U) (hr0 : r q = 0) (w : ℝ × ℝ)
    (hw : fderiv ℝ r q w < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • w ∈ U ∧ r (q + t • w) < 0 := by
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hr' : HasFDerivAt r (fderiv ℝ r q) (q + (0 : ℝ) • w) := by
    simpa using hr.hasFDerivAt
  have hcomp : HasDerivAt (r ∘ fun t : ℝ => q + t • w) (fderiv ℝ r q w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hr' hline
  have hslope := hcomp.tendsto_slope_zero_right
  have h1 := hslope.eventually (gt_mem_nhds hw)
  have hcont : Continuous (fun t : ℝ => q + t • w) := by fun_prop
  have h2 : (fun t : ℝ => q + t • w) ⁻¹' U ∈ 𝓝[>] (0 : ℝ) := by
    have h3 : (fun t : ℝ => q + t • w) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hq))
    exact nhdsWithin_le_nhds h3
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 ht
  refine ⟨ht2, ?_⟩
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hr0, sub_zero,
    smul_eq_mul] at ht1
  have ht0 : 0 < t := ht
  by_contra hcon
  push_neg at hcon
  have h4 : 0 ≤ t⁻¹ * r (q + t • w) := mul_nonneg (inv_nonneg.2 ht0.le) hcon
  linarith

lemma no_smooth {g : ℚ × ℚ → ℝ} {N : ℝ × ℝ → ℝ} (h : Kinky g N)
    (p : ℝ × ℝ) (hp : p ∈ frontier {x | N x < 1}) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hpU : p ∈ U) (r : ℝ × ℝ → ℝ) (hr : ∀ k : ℕ, ContDiffOn ℝ k r U)
    (hD : ∀ x ∈ U, x ∈ {x | N x < 1} ↔ r x < 0)
    (hfr : ∀ x ∈ U, x ∈ frontier {x | N x < 1} ↔ r x = 0)
    (hfd : ∀ x ∈ U ∩ frontier {x | N x < 1}, fderiv ℝ r x ≠ 0) : False := by
  have hcont := h.cont
  have hN0 : ∀ x, 0 ≤ N x := fun x => (norm_nonneg _).trans (h.ge x)
  have hN00 : N 0 = 0 := by
    have := h.smul 0 0
    simpa using this
  have hNp : N p = 1 := frontier_lt_subset_eq hcont continuous_const hp
  have hF : ContinuousAt (fun x : ℝ × ℝ => (N x)⁻¹ • x) p :=
    (hcont.continuousAt.inv₀ (by rw [hNp]; exact one_ne_zero)).smul continuousAt_id
  have hnh : {x : ℝ × ℝ | (N x)⁻¹ • x ∈ U ∧ 0 < N x} ∈ 𝓝 p := by
    have h1 : (fun x : ℝ × ℝ => (N x)⁻¹ • x) ⁻¹' U ∈ 𝓝 p :=
      hF.preimage_mem_nhds (hU.mem_nhds (by simpa [hNp] using hpU))
    have h2 : {x : ℝ × ℝ | 0 < N x} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hcont).mem_nhds (by simp [hNp])
    exact Filter.inter_mem h1 h2
  have hdense : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨x, ⟨hxU, hxpos⟩, ⟨i, hix⟩⟩ := mem_closure_iff_nhds.1 (hdense p) _ hnh
  have hx1 : x.1 = (i.1 : ℝ) := by rw [← hix]; rfl
  have hx2 : x.2 = (i.2 : ℝ) := by rw [← hix]; rfl
  have hxpos' : 0 < N x := hxpos
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ × ℝ, q = (N x)⁻¹ • x := ⟨_, rfl⟩
  have hNq : N q = 1 := by
    rw [hqdef, h.smul, abs_of_pos (inv_pos.2 hxpos'), inv_mul_cancel₀ hxpos'.ne']
  have hellx : ell i x = 0 := by
    unfold ell
    rw [hx1, hx2]
    ring
  have hellq : ell i q = 0 := by rw [hqdef, ell_smul, hellx, mul_zero]
  have hi : 0 < ell i (-(i.2 : ℝ), (i.1 : ℝ)) := by
    have hne : x ≠ 0 := by
      rintro h0
      rw [h0, hN00] at hxpos'
      exact lt_irrefl _ hxpos'
    have h3 : (i.1 : ℝ) ≠ 0 ∨ (i.2 : ℝ) ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hne
      ext
      · rw [hx1, hc.1]; rfl
      · rw [hx2, hc.2]; rfl
    simp only [ell]
    rcases h3 with h1 | h1
    · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (i.2 : ℝ)]
    · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (i.1 : ℝ)]
  have hqU : q ∈ U := by rw [hqdef]; exact hxU
  have hqD : q ∉ {x | N x < 1} := by
    intro hin
    have h1 : N q < 1 := hin
    rw [hNq] at h1
    exact lt_irrefl _ h1
  have hqfr : q ∈ frontier {x | N x < 1} := by
    refine ⟨?_, fun hin => hqD (interior_subset hin)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m < ε ∧ m < 1 :=
      ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    refine ⟨(1 - m) • q, ?_, ?_⟩
    · show N ((1 - m) • q) < 1
      rw [h.smul, hNq, mul_one, abs_of_pos (by linarith)]
      linarith
    · rw [dist_eq_norm]
      have e : q - (1 - m) • q = m • q := by module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
      have h1 := h.ge q
      rw [hNq] at h1
      nlinarith [norm_nonneg q]
  have hrq : r q = 0 := (hfr q hqU).1 hqfr
  have hLne := hfd q ⟨hqU, hqfr⟩
  have hdiff : DifferentiableAt ℝ r q :=
    ((hr 1).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hqU)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, L = fderiv ℝ r q := ⟨_, rfl⟩
  have tang : ∀ w, L w < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), N (q + t • w) < 1 := by
    intro w hw
    rw [hLdef] at hw
    filter_upwards [tangent hU hdiff hqU hrq w hw] with t ht
    exact (hD _ ht.1).2 ht.2
  obtain ⟨hh, hLh⟩ : ∃ hh, L hh < 0 := by
    rw [← hLdef] at hLne
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hLne
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact ⟨v, h1⟩
    · exact ⟨-v, by rw [map_neg]; linarith⟩
  have hLq : 0 < L q := by
    by_contra hcon
    push_neg at hcon
    have hNh := hN0 hh
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (N hh + 1) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    have hδN : δ * N hh < 1 := by
      rw [hδdef, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
      linarith
    have hw : L (q + δ • hh) < 0 := by
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith
    obtain ⟨t, ht, ht0⟩ := ((tang _ hw).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have e : (1 + t) • q = (q + t • (q + δ • hh)) + (-(t * δ)) • hh := by module
    have h1 := h.add (q + t • (q + δ • hh)) ((-(t * δ)) • hh)
    have a1 : N ((1 + t) • q) = 1 + t := by
      rw [h.smul, hNq, abs_of_pos (by linarith), mul_one]
    have a2 : N ((-(t * δ)) • hh) = t * δ * N hh := by
      rw [h.smul, abs_neg, abs_of_pos (by positivity)]
    rw [← e, a1, a2] at h1
    have h5 := mul_pos ht0' (sub_pos.2 hδN)
    nlinarith
  have hker : ∀ u, L u = 0 → ell i u = 0 := by
    intro u hu
    by_contra hne
    have habs : 0 < |ell i u| := abs_pos.2 hne
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = g i * |ell i u| := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; exact mul_pos (h.gpos i) habs
    have hw1 : L (u - δ • q) < 0 := by
      rw [map_sub, map_smul, smul_eq_mul, hu]
      nlinarith
    have hw2 : L (-u - δ • q) < 0 := by
      rw [map_sub, map_neg, map_smul, smul_eq_mul, hu]
      nlinarith
    obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ :=
      (((tang _ hw1).and (tang _ hw2)).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hk := h.kink i ((1 - t * δ) • q) (t • u) (by rw [ell_smul, hellq, mul_zero])
    have e1 : (1 - t * δ) • q + t • u = q + t • (u - δ • q) := by module
    have e2 : (1 - t * δ) • q - t • u = q + t • (-u - δ • q) := by module
    have a1 : 1 - t * δ ≤ N ((1 - t * δ) • q) := by
      rw [h.smul, hNq, mul_one]
      exact le_abs_self _
    have a2 : |ell i (t • u)| = t * |ell i u| := by
      rw [ell_smul, abs_mul, abs_of_pos ht0']
    rw [e1, e2, a2] at hk
    have e3 : 2 * g i * (t * |ell i u|) = 2 * (t * δ) := by rw [hδdef]; ring
    rw [e3] at hk
    linarith
  have hu := hker ((-(i.2 : ℝ), (i.1 : ℝ)) - (L (-(i.2 : ℝ), (i.1 : ℝ)) / L q) • q) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLq.ne', sub_self])
  rw [ell_sub, ell_smul, hellq, mul_zero, sub_zero] at hu
  linarith

end OMA.P247117

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247117.main) := by
  intro hmain
  obtain ⟨g, hg⟩ := OMA.P247117.exists_good
  have hk := OMA.P247117.kinky_of_good hg
  obtain ⟨h1, h2, h3, h4⟩ := hk.props
  obtain ⟨p, hp, U, hU, hpU, r, hr, hD, hfr, hfd⟩ := hmain (ℝ × ℝ) _ h1 h2 h3 h4
  exact OMA.P247117.no_smooth hk p hp U hU hpU r hr hD hfr hfd
