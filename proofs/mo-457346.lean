import OMAStatements.S_mo_457346

/-!
Lozio. Source https://mathoverflow.net/questions/457346 by mnmn1993.

The graph is rounded on a length scale t². Its second derivative
develops a unit dip of shrinking width, while its time derivative goes
to zero. A countable family of smooth drifts turns on away from t = 0.
-/

open OMA.S_mo_457346 Set Filter Topology
open scoped ContDiff
namespace Bellman457346
noncomputable section

def S (x t : ℝ) := Real.sqrt (x^2 + (t^2)^2)
def U (x t : ℝ) := x - t^2 * S x t
def V (x t : ℝ) := 1 - t^2 * (x / S x t)
def W (x t : ℝ) := -(t^2 / S x t)^3
def T (x t : ℝ) := -(2*t) * (S x t + t^2 * (t^2 / S x t))
def F (_ t : ℝ) := 6 * |t|
def B (x t : ℝ) := (F x t - T x t - W x t) / V x t
def ctrl (i : ℕ) (z : ℝ × ℝ) :=
  Real.smoothTransition (i * z.2^2 - 1) * B z.1 z.2

lemma dx (x t : ℝ) : HasDerivAt (fun y => U y t) (V x t) x ∧
    HasDerivAt (fun y => V y t) (W x t) x := by
  by_cases ht : t = 0
  · subst t
    simp [U, V, W, hasDerivAt_id', hasDerivAt_const]
  have h : 0 < x^2 + (t^2)^2 := by positivity
  have hp : S x t ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hs : HasDerivAt (fun y => S y t) (x / S x t) x := by
    convert (((hasDerivAt_id' x).pow 2).add_const ((t^2)^2)).sqrt h.ne' using 1 <;> try rfl
    norm_num [S]
    ring
  refine ⟨(hasDerivAt_id' x).sub (hs.const_mul (t^2)), ?_⟩
  convert (((hasDerivAt_id' x).div hs hp).const_mul (t^2)).const_sub 1 using 1 <;> try rfl
  have he : S x t ^ 2 = x^2 + (t^2)^2 := Real.sq_sqrt h.le
  unfold W
  field_simp
  ring_nf at he ⊢
  rw [he]
  ring

lemma dt (x t : ℝ) : HasDerivAt (U x) (T x t) t := by
  by_cases h : x^2 + (t^2)^2 = 0
  · have h1 : t^2 = 0 := by nlinarith [sq_nonneg x]
    have h2 : t = 0 := by nlinarith
    have h3 : x = 0 := by nlinarith
    subst t x
    have he : U 0 = fun y => 0 - (y^2)^2 := by
      ext y
      simp [U, S, Real.sqrt_sq (sq_nonneg y)]
      ring
    rw [he]
    simpa [T] using ((((hasDerivAt_id' (0:ℝ)).pow 2).pow 2).const_sub 0)
  have hc := (((hasDerivAt_id' t).pow 2).pow 2).const_add (x^2)
  convert (((hasDerivAt_id' t).pow 2).mul (hc.sqrt h)).const_sub x using 1 <;> try rfl
  norm_num [T, S]
  ring

lemma bounds (x t : ℝ) (hz : (x,t) ∈ Q) :
    1/2 ≤ V x t ∧ |V x t| ≤ 2 ∧ |T x t| ≤ 6 * |t| ∧ -1 ≤ W x t ∧ W x t ≤ 0 := by
  obtain ⟨⟨hx, hx'⟩, ⟨ht, ht'⟩⟩ := hz
  change -1 ≤ x at hx
  change x ≤ 1 at hx'
  change -1/2 ≤ t at ht
  change t ≤ 1/2 at ht'
  have ht2 : t^2 ≤ 1/4 := by nlinarith
  have hs : 0 ≤ S x t := Real.sqrt_nonneg _
  have hs2 : S x t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg t]⟩
  have hr : 0 ≤ t^2 / S x t := by positivity
  have hr' : t^2 / S x t ≤ 1 := by
    rcases hs.eq_or_lt with h|h
    · simp [← h]
    rw [div_le_iff₀ h, one_mul]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have he : |x / S x t| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hs]
    rcases hs.eq_or_lt with h|h
    · simp [← h]
    rw [div_le_iff₀ h, one_mul]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
  have hv := abs_le.mp he
  have hv₁ : 1/2 ≤ V x t := by unfold V; nlinarith [hv.2]
  have hv₂ : V x t ≤ 2 := by unfold V; nlinarith [hv.1]
  refine ⟨hv₁, abs_le.mpr ⟨by linarith, hv₂⟩, ?_, ?_, by unfold W; exact neg_nonpos.mpr (by positivity)⟩
  · rw [T, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (show 0 ≤ S x t + t^2 * (t^2 / S x t) by positivity)]
    have hi : S x t + t^2 * (t^2 / S x t) ≤ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hi (abs_nonneg t)]
  · unfold W
    exact neg_le_neg (pow_le_one₀ hr hr')

lemma lipF : JointLip F := by
  refine ⟨6, by norm_num, fun x t y s _ _ => ?_⟩
  rw [F, F, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  gcongr
  exact (abs_abs_sub_abs_le_abs_sub t s).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma lipU : JointLip U := by
  refine ⟨3, by norm_num, fun x t y s h g => ?_⟩
  have hx : |U x t - U y t| ≤ 2 * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => U z t) (f' := fun z => V z t) (C := 2)
        (fun z _ => (dx z t).1.hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs]; exact (bounds z t ⟨hz,h.2⟩).2.1)
        g.1 h.1
  have ht : |U y t - U y s| ≤ 3 * |t - s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-1/2:ℝ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := U y) (f' := T y) (C := 3)
        (fun z _ => (dt y z).hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          have he : |z| ≤ 1/2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
          linarith [(bounds y z ⟨g.1,hz⟩).2.2.1])
        g.2 h.2
  exact (abs_sub_le (U x t) (U y t) (U y s)).trans (by linarith [abs_nonneg (x-y)])

lemma boundB (x t : ℝ) (hz : (x,t) ∈ Q) : 0 ≤ B x t ∧ B x t ≤ 14 := by
  obtain ⟨hv, _, ht, hw, hw'⟩ := bounds x t hz
  have he : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith [show -1/2 ≤ t from hz.2.1], hz.2.2⟩
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hp : 0 < V x t := by linarith
  unfold B F
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

lemma boundCtrl (i : ℕ) (z : ℝ × ℝ) (hz : z ∈ Q) :
    0 ≤ ctrl i z ∧ ctrl i z ≤ B z.1 z.2 := by
  have h := (boundB z.1 z.2 hz).1
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) h,
    mul_le_of_le_one_left h (Real.smoothTransition.le_one _)⟩

lemma smoothCtrl (i : ℕ) (z : ℝ × ℝ) (hz : z ∈ Q) :
    ContDiffAt ℝ ∞ (ctrl i) z := by
  by_cases ht : z.2 = 0
  · have hc : Continuous (fun y : ℝ × ℝ => i * y.2^2 - 1) := by fun_prop
    have hh : (i:ℝ) * z.2^2 - 1 < 0 := by simp [ht]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
    rw [ctrl, Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_mul]
  have h : 0 < z.1^2 + (z.2^2)^2 := by positivity
  have hp : S z.1 z.2 ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hv : V z.1 z.2 ≠ 0 := by linarith [(bounds z.1 z.2 hz).1]
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => S y.1 y.2) z :=
    ContDiffAt.sqrt (f := fun y : ℝ × ℝ => y.1^2 + (y.2^2)^2) (by fun_prop) h.ne'
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => F y.1 y.2) z := by
    exact contDiffAt_const.mul (contDiffAt_snd.abs ht)
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.smoothTransition (i * y.2^2 - 1)) z :=
    Real.smoothTransition.contDiffAt.comp z
      (f := fun y : ℝ × ℝ => i * y.2^2 - 1) (by fun_prop)
  have hV : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => V y.1 y.2) z :=
    contDiffAt_const.sub ((contDiffAt_snd.pow 2).mul (contDiffAt_fst.div hs hp))
  have hW : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => W y.1 y.2) z :=
    (((contDiffAt_snd.pow 2).div hs hp).pow 3).neg
  have hT : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => T y.1 y.2) z := by
    exact (contDiffAt_const.mul contDiffAt_snd).neg.mul
      (hs.add ((contDiffAt_snd.pow 2).mul ((contDiffAt_snd.pow 2).div hs hp)))
  exact hc.mul (((hf.sub hT).sub hW).div hV hv)

lemma attains (x t : ℝ) : ∃ i, ctrl i (x,t) = B x t := by
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht, ctrl, B, F, W, T]⟩
  have hp : 0 < t^2 := sq_pos_of_ne_zero ht
  obtain ⟨i, hi⟩ := exists_nat_gt (2 / t^2)
  have h : 1 ≤ (i:ℝ) * t^2 - 1 := by linarith [(div_lt_iff₀ hp).mp hi]
  exact ⟨i, by rw [ctrl, Real.smoothTransition.one_of_one_le h, one_mul]⟩

lemma eqn (x t : ℝ) (hz : (x,t) ∈ Q) :
    IsLUB (range (fun i => W x t + ctrl i (x,t) * V x t)) (F x t - T x t) := by
  have hv : 0 < V x t := by linarith [(bounds x t hz).1]
  have he : W x t + B x t * V x t = F x t - T x t := by
    rw [B, div_mul_cancel₀ _ hv.ne']
    ring
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (boundCtrl i (x,t) hz).2 hv.le) _) he.le
  · intro a ha
    obtain ⟨i, hi⟩ := attains x t
    exact ha ⟨i, by simpa only [hi] using he⟩

lemma jump : ¬ ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2)
    (Ioo (-1) 1 ×ˢ Ioo (-1/2) (1/2)) := by
  intro h
  have hz : ((0:ℝ),(0:ℝ)) ∈ Ioo (-1) 1 ×ˢ Ioo (-1/2) (1/2) := by norm_num
  have hc := (h _ hz).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
  have hc' : ContinuousAt (fun t => W 0 t) 0 :=
    hc.comp (f := fun t => ((0:ℝ), t)) (by fun_prop)
  have hi : -1 < W 0 0 := by simp [W]
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, -1 < W 0 t :=
    (hc'.eventually (lt_mem_nhds hi)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h₁⟩ := (hp.and hh).exists
  have ht' : 0 < t := ht
  have he : S 0 t = t^2 := by simp [S, Real.sqrt_sq (sq_nonneg t)]
  simp [W, he, div_self (sq_pos_of_pos ht').ne'] at h₁

end
end Bellman457346

open Bellman457346

theorem OMA.solution : type_of% @OMA.S_mo_457346.main := by
  refine ⟨U, V, W, T, F, ctrl, lipF, lipU, smoothCtrl, ⟨14, ?_⟩, ?_, jump⟩
  · intro i z hz
    rw [abs_of_nonneg (boundCtrl i z hz).1]
    exact (boundCtrl i z hz).2.trans (boundB z.1 z.2 hz).2
  · intro x t hz
    exact ⟨(dx x t).1, (dx x t).2, dt x t, eqn x t hz⟩

