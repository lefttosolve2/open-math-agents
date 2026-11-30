import OMAStatements.S_arxiv_2501_05437
import Mathlib

-- Lemma lem:mu_ode3 of arXiv:2501.05437. With p = 1 - ν < 0 and |t^ν f' - a| ≤ 1 for t ≥ T₀, the
-- function f - ((a+1)/p) t^p is antitone and f - ((a-1)/p) t^p is monotone on [T₀, ∞); the first is
-- bounded below by the second, so it converges, and t^p → 0 gives f → L. Then L'Hôpital for
-- (f - L) / t^p, with derivative ratio f' / (p t^(-ν)) = t^ν f' / p → a / p.

namespace OMA.Proof_arxiv_2501_05437

open Filter Topology Set

theorem main_proof : ∀ (f f' : ℝ → ℝ) (ν a : ℝ), 1 < ν →
    (∀ᶠ t in atTop, HasDerivAt f (f' t) t) →
    Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a) →
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧
      Tendsto (fun t => t ^ (ν - 1) * (f t - L)) atTop (𝓝 (a / (1 - ν))) := by
  intro f f' ν a hν hd hlim
  set p := 1 - ν with hpdef
  have hp : p < 0 := by linarith
  have hpow : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hpm : p - 1 = -ν := by rw [hpdef]; ring
  -- a threshold
  have hev : ∀ᶠ t in atTop, HasDerivAt f (f' t) t ∧ |t ^ ν * f' t - a| ≤ 1 :=
    hd.and (hlim.eventually (Metric.closedBall_mem_nhds a one_pos) |>.mono fun t ht => by
      simpa [Real.dist_eq] using ht)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  set T₀ := max T 1
  have hT₀ : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgood : ∀ t, T₀ ≤ t → HasDerivAt f (f' t) t ∧ |t ^ ν * f' t - a| ≤ 1 :=
    fun t ht => hT t (le_trans (le_max_left _ _) ht)
  -- derivative bounds: (a-1) t^(-ν) ≤ f' t ≤ (a+1) t^(-ν)
  have hbd : ∀ t, T₀ ≤ t → (a - 1) * t ^ (-ν) ≤ f' t ∧ f' t ≤ (a + 1) * t ^ (-ν) := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le hT₀ ht
    have h1 := (abs_le.1 (hgood t ht).2)
    have hn : 0 < t ^ ν := Real.rpow_pos_of_pos htp ν
    have e : t ^ (-ν) = (t ^ ν)⁻¹ := Real.rpow_neg htp.le ν
    have e2 : f' t = (t ^ ν * f' t) * (t ^ ν)⁻¹ := by field_simp
    rw [e, e2]
    constructor
    · exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hn.le)
    · exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hn.le)
  -- the corrected functions
  have hderiv : ∀ c t, T₀ ≤ t →
      HasDerivAt (fun s => f s - c / p * s ^ p) (f' t - c * t ^ (-ν)) t := by
    intro c t ht
    have htp : 0 < t := lt_of_lt_of_le hT₀ ht
    have := ((hgood t ht).1).sub ((hpow t htp).const_mul (c / p))
    refine this.congr_deriv ?_
    have hp0 : p ≠ 0 := hp.ne
    rw [hpm]; congr 1; field_simp
  have hcont : ∀ c, ContinuousOn (fun s => f s - c / p * s ^ p) (Ici T₀) :=
    fun c t ht => (hderiv c t ht).continuousAt.continuousWithinAt
  have hint : interior (Ici T₀) = Ioi T₀ := interior_Ici
  have hanti : AntitoneOn (fun s => f s - (a + 1) / p * s ^ p) (Ici T₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => f' t - (a + 1) * t ^ (-ν))
      (convex_Ici T₀) (hcont _) (fun t ht => ?_)
      (fun t ht => ?_)
    · rw [hint] at ht ⊢; exact (hderiv _ t (le_of_lt ht)).hasDerivWithinAt
    · rw [hint] at ht; have := (hbd t (le_of_lt ht)).2; linarith
  have hmono : MonotoneOn (fun s => f s - (a - 1) / p * s ^ p) (Ici T₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => f' t - (a - 1) * t ^ (-ν))
      (convex_Ici T₀) (hcont _) (fun t ht => ?_)
      (fun t ht => ?_)
    · rw [hint] at ht ⊢; exact (hderiv _ t (le_of_lt ht)).hasDerivWithinAt
    · rw [hint] at ht; have := (hbd t (le_of_lt ht)).1; linarith
  -- convergence of h(max s T₀)
  set h : ℝ → ℝ := fun s => f s - (a + 1) / p * s ^ p
  set H : ℝ → ℝ := fun s => h (max s T₀)
  have hHanti : Antitone H := fun x y hxy =>
    hanti (le_max_right _ _ : T₀ ≤ max x T₀) (le_max_right _ _ : T₀ ≤ max y T₀)
      (max_le_max hxy le_rfl)
  have hHbdd : BddBelow (range H) := by
    refine ⟨f T₀ - (a - 1) / p * T₀ ^ p, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs : T₀ ≤ max s T₀ := le_max_right _ _
    have h1 := hmono (le_refl T₀ : T₀ ∈ Ici T₀) hs hs
    have hsp : 0 ≤ (max s T₀) ^ p := Real.rpow_nonneg (le_trans hT₀.le hs) p
    have h2 : -(2 / p) * (max s T₀) ^ p ≥ 0 :=
      mul_nonneg (by have := div_neg_of_pos_of_neg (two_pos) hp; linarith) hsp
    simp only [H, h]
    have e : f (max s T₀) - (a + 1) / p * (max s T₀) ^ p =
        (f (max s T₀) - (a - 1) / p * (max s T₀) ^ p) + (-(2 / p) * (max s T₀) ^ p) := by
      field_simp; ring
    simp only at h1
    linarith
  set L := ⨅ s, H s
  have hHlim : Tendsto H atTop (𝓝 L) := tendsto_atTop_ciInf hHanti hHbdd
  have hplim : Tendsto (fun s : ℝ => s ^ p) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := ν - 1) (by linarith)
    simpa [hpdef, neg_sub] using this
  have hflim : Tendsto f atTop (𝓝 L) := by
    have h1 : Tendsto (fun s => H s + (a + 1) / p * s ^ p) atTop (𝓝 (L + (a + 1) / p * 0)) :=
      hHlim.add (hplim.const_mul _)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with s hs
    simp only [H, h, max_eq_left hs]; ring
  refine ⟨L, hflim, ?_⟩
  -- L'Hôpital
  have hl := HasDerivAt.lhopital_zero_atTop (f := fun t => f t - L) (g := fun t => t ^ p)
    (f' := f') (g' := fun t => p * t ^ (p - 1))
    (by filter_upwards [eventually_ge_atTop T₀] with t ht; exact (hgood t ht).1.sub_const L)
    (by filter_upwards [eventually_gt_atTop 0] with t ht; exact hpow t ht)
    (by filter_upwards [eventually_gt_atTop 0] with t ht
        exact mul_ne_zero hp.ne (Real.rpow_pos_of_pos ht _).ne')
    (by simpa using hflim.sub_const L) hplim
    (by
      have := hlim.div_const p
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hpm, Real.rpow_neg ht.le]
      have : t ^ ν ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp)
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show ν - 1 = -p by rw [hpdef]; ring, Real.rpow_neg ht.le]
  ring

end OMA.Proof_arxiv_2501_05437

open OMA.Proof_arxiv_2501_05437 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := main_proof
