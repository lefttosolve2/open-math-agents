import OMAStatements.S_mo_462241
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

open Set MeasureTheory Filter Topology OMA.S_mo_462241

namespace SyncDistance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    {K C : ℝ} {b : E → E} {σ : E → Fin d → E} {ρ : ℝ → ℝ}
    {X Y : ℝ → E} {M : ℝ → ℝ}

lemma radial (h : Condition K ρ b σ) (hc : K / 2 ≤ C) (x y : E) (hne : x ≠ y) :
    radialDrift b σ x y ≤ C * ρ ‖x-y‖ := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hQ : 0 ≤ Q σ x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sub_le_self _ (by positivity : 0 ≤ Q σ x y / (2 * ‖x-y‖ ^ 3))).trans
  apply (div_le_iff₀ (by positivity : 0 < 2 * ‖x-y‖)).mpr
  apply (h.2 x y).trans
  have ht := mul_le_mul_of_nonneg_right (show K ≤ 2*C by linarith)
    (mul_nonneg hr.le (h.1 _ hr.le))
  linarith

lemma localBound (hK : 0 ≤ K) (hc : K / 2 ≤ C)
    (h : Condition K ρ b σ) (H : Coupled ρ b σ X Y M) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ t in 𝓝[>] s, ‖X t-Y t‖ - ‖X s-Y s‖ ≤
      C * (∫ u in s..t, ρ ‖X u-Y u‖) + (M t-M s) := by
  by_cases he : X s = Y s
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hst : s ≤ t := (mem_Ioi.mp ht).le
    obtain ⟨hz, hm⟩ := H.meet s t hs hst he
    have hi := intervalIntegral.integral_nonneg (μ := volume)
      (f := fun u => ρ ‖X u-Y u‖) hst (fun u _ => h.1 _ (norm_nonneg _))
    simpa only [hz, he, sub_self, hm, norm_zero, add_zero] using
      (mul_nonneg (by linarith : 0 ≤ C) hi)
  have ho : {u | X u ≠ Y u} ∈ 𝓝[>] s :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun H.cX H.cY).mem_nhds he)
  obtain ⟨v, hv, hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ho
  filter_upwards [Ioc_mem_nhdsGT hv] with t ht
  have hst : s ≤ t := ht.1.le
  have hpos : ∀ u ∈ Icc s t, X u ≠ Y u := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hlt
    · exact he
    · exact hs' ⟨hlt, hu.2.trans ht.2⟩
  obtain ⟨hi, hi'⟩ := H.offZero s t hs hst hpos
  rw [hi', ← intervalIntegral.integral_const_mul]
  exact add_le_add_left (intervalIntegral.integral_mono_on hst hi
    ((H.integrable s t).const_mul C) (fun u hu => radial h hc _ _ (hpos u hu))) _

lemma globalBound (hK : 0 ≤ K) (hc : K / 2 ≤ C)
    (h : Condition K ρ b σ) (H : Coupled ρ b σ X Y M) :
    Estimate C ρ X Y M := by
  intro s t hs hst
  let J := fun u => ∫ x in s..u, ρ ‖X x-Y x‖
  let S := {u : ℝ | ‖X u-Y u‖ - ‖X s-Y s‖ ≤ C * J u + (M u-M s)}
  have hJ : Continuous J := intervalIntegral.continuous_primitive H.integrable s
  have hclosed : IsClosed S :=
    isClosed_le ((H.cX.sub H.cY).norm.sub continuous_const)
      ((continuous_const.mul hJ).add (H.cM.sub continuous_const))
  have hmem : s ∈ S := by simp [S, J]
  have hsub : Icc s t ⊆ S := by
    refine (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hmem ?_
    rintro u ⟨hu, hus, _⟩
    filter_upwards [localBound hK hc h H (hs.trans hus)] with v hv
    change ‖X u-Y u‖ - ‖X s-Y s‖ ≤ C * J u + (M u-M s) at hu
    change ‖X v-Y v‖ - ‖X s-Y s‖ ≤ C * J v + (M v-M s)
    have hsum : J u + (∫ x in u..v, ρ ‖X x-Y x‖) = J v :=
      intervalIntegral.integral_add_adjacent_intervals (H.integrable _ _) (H.integrable _ _)
    rw [← hsum, mul_add]
    linarith
  exact hsub (right_mem_Icc.mpr hst)

noncomputable section

/-- The explicit solution is W plus this differentiable part. -/
def smooth (a : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (a*t) * (x + ∫ u in (0 : ℝ)..t, a * Real.exp (-(a*u)) * w u)

def affine (a : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ := smooth a w x t + w t

lemma expRate (a t : ℝ) : HasDerivAt (fun u => Real.exp (a*u))
    (a * Real.exp (a*t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul a).exp

lemma primitive {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma cancelExp (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma smoothDeriv (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (x t : ℝ) :
    HasDerivAt (smooth a w x) (a * affine a w x t) t := by
  let f := fun u => a * Real.exp (-(a*u)) * w u
  have hf : Continuous f := by unfold f; fun_prop
  have h := (expRate a t).mul ((primitive hf t).const_add x)
  unfold affine smooth
  convert h using 1 <;> try rfl
  unfold f
  linear_combination -(a * w t) * cancelExp (a*t)

lemma solvesAffine (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    Solves (fun u => a*u) w x (affine a w x) := by
  have hs : Continuous (smooth a w x) :=
    continuous_iff_continuousAt.mpr (fun t => (smoothDeriv a hw x t).continuousAt)
  have hc : Continuous (affine a w x) := hs.add hw
  refine ⟨hc, fun t _ => ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (f' := fun u => a * affine a w x u)
    (fun u _ => smoothDeriv a hw x u) ((continuous_const.mul hc).intervalIntegrable _ _)
  have h0 : smooth a w x 0 = x := by simp [smooth]
  rw [h, h0]
  unfold affine
  ring

lemma uniqueAffine (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (x : ℝ) {Y : ℝ → ℝ} (hY : Solves (fun u => a*u) w x Y) :
    EqOn Y (affine a w x) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  let Z := fun r => x + ∫ u in (0 : ℝ)..r, a * Y u
  let f := fun r => a * Real.exp (-(a*r)) * w r
  have hf : Continuous f := by unfold f; fun_prop
  have hc : Continuous (fun r => a * Y r) := continuous_const.mul hY.1
  have he : ∀ u : ℝ, 0 ≤ u → Y u = Z u + w u := hY.2
  have hd : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r => Real.exp (-(a*r)) * Z r) (f u) u := by
    intro u hu
    rw [uIcc_of_le ht0] at hu
    have hneg : HasDerivAt (fun r => Real.exp (-(a*r)))
        (-a * Real.exp (-(a*u))) u := by simpa [neg_mul] using expRate (-a) u
    have hz : HasDerivAt Z (a * Y u) u := (primitive hc u).const_add x
    convert hneg.mul hz using 1 <;> try rfl
    rw [he u hu.1]
    unfold f
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable _ _)
  have h0 : Z 0 = x := by simp [Z]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, h0] at h
  change Y t = Real.exp (a*t) * (x + ∫ u in (0 : ℝ)..t, f u) + w t
  rw [he t ht0, h]
  linear_combination -(Z t) * cancelExp (a*t)

lemma causalAffine {a : ℝ} (ha : 0 ≤ a) : Causal (fun x => a*x) := by
  intro t ht
  refine ⟨Real.exp (a*t) * (a*t) + 1, by positivity, ?_⟩
  intro x δ w z X Y hδ hw hz hX hY hclose
  rw [uniqueAffine a hw x hX ht, uniqueAffine a hz x hY ht]
  let f := fun (q : ℝ → ℝ) (s : ℝ) => a * Real.exp (-(a*s)) * q s
  have hfw : Continuous (f w) := by unfold f; fun_prop
  have hfz : Continuous (f z) := by unfold f; fun_prop
  have hD : |∫ u in (0 : ℝ)..t, f w u - f z u| ≤ a * δ * t := by
    have h : ∀ u ∈ uIoc (0:ℝ) t, ‖f w u - f z u‖ ≤ a * δ := by
      intro u hu
      rw [uIoc_of_le ht] at hu
      have he : Real.exp (-(a*u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hu.1.le))
      unfold f
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * Real.exp (-(a*u)))]
      exact mul_le_mul (mul_le_of_le_one_right ha he) (hclose u ⟨hu.1.le,hu.2⟩)
        (abs_nonneg _) ha
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using
      intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [intervalIntegral.integral_sub (hfw.intervalIntegrable _ _) (hfz.intervalIntegrable _ _)] at hD
  have he : affine a w x t - affine a z x t =
      Real.exp (a*t) * ((∫ u in (0:ℝ)..t, f w u) - (∫ u in (0:ℝ)..t, f z u)) +
        (w t-z t) := by
    unfold affine smooth f
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (a*t) * (a * δ * t) + δ :=
      add_le_add (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)
        (hclose t ⟨ht, le_rfl⟩)
    _ = _ := by ring

lemma sharp (hK : 0 ≤ K) (hC : C < K/2) : Fails K C := by
  let a := K / 2
  refine ⟨fun x => a*x, fun x => |x|, continuous_const.mul continuous_id,
    continuous_id.abs, ⟨fun _ _ => abs_nonneg _, ?_⟩, ?_, causalAffine (by unfold a; positivity), ?_⟩
  · intro x y
    simp only [A, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero, Real.norm_eq_abs, abs_abs, Real.inner_apply]
    rw [mul_assoc K, ← sq, sq_abs]
    unfold a
    exact le_of_eq (by ring)
  · intro w hw _ x
    exact ⟨affine a w x, solvesAffine a hw x, fun _ => uniqueAffine a hw x⟩
  · intro w hw _
    refine ⟨affine a w 1, affine a w 0, solvesAffine a hw 1, solvesAffine a hw 0, ?_⟩
    have hd (t : ℝ) : ‖affine a w 1 t - affine a w 0 t‖ = Real.exp (a*t) := by
      have he : affine a w 1 t - affine a w 0 t = Real.exp (a*t) := by
        unfold affine smooth
        ring
      rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    intro he
    have ht := he 0 1 le_rfl zero_le_one
    simp only [hd, abs_of_pos (Real.exp_pos _), sub_self, add_zero] at ht
    have hc : Continuous (fun u => Real.exp (a*u)) := by fun_prop
    have hi := hc.intervalIntegrable (0:ℝ) 1 (μ := volume)
    have hp := intervalIntegral.intervalIntegral_pos_of_pos hi
      (fun u => Real.exp_pos (a*u)) zero_lt_one
    have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := 1) (f' := fun u => a * Real.exp (a*u))
      (fun u _ => expRate a u) (hi.const_mul a)
    rw [intervalIntegral.integral_const_mul] at hx
    rw [← hx] at ht
    exact (not_le_of_gt hC) (le_of_mul_le_mul_right ht hp)

end

end SyncDistance

theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro K C hK
  refine ⟨?_, fun h => SyncDistance.sharp hK h⟩
  intro hc E _ _ d b σ ρ X Y M h H
  exact SyncDistance.globalBound hK hc h H


