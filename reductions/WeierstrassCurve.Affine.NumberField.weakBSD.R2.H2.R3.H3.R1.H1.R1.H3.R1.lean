import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H1.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H1.R1.H3
-- Credit: @bravehon8690

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1_H3_R1

/- A criterion using only exponential smoothing of the integer coefficients.
The two inputs concern local variation and a subsequence at zero.
No functional equation or absolute convergence assertion is required:
a finite order forces at least one point of summability, and exponential
decay gives the Mellin identity on a right half-plane. We work with
punctured germs throughout, as in HasMeromorphicContinuation.unique. -/

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace CentralMellin

lemma nontrivial_series {a : ℕ → ℂ} {L : ℂ → ℂ}
    (hL : Meromorphic L) (he : ∀ s : ℂ, 3/2 < s.re → L s = LSeries a s)
    (hn : meromorphicOrderAt L 1 ≠ ⊤) :
    ∃ d : ℕ, 2 ≤ d ∧ LSeriesSummable a (d:ℂ) := by
  by_contra! h
  apply (hL.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1,hn⟩ 2)
  apply meromorphicOrderAt_eq_top_iff.mpr
  filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt (3/2)).mem_nhds
    (by norm_num : (2:ℂ) ∈ {z : ℂ | 3/2 < z.re}))] with s hs
  rw [he s hs]
  apply LSeries.eq_zero_of_not_LSeriesSummable
  intro ha
  obtain ⟨d,hd⟩ := exists_nat_gt (max 2 s.re)
  apply h d
  · exact_mod_cast (le_max_left (2:ℝ) s.re).trans hd.le
  apply LSeriesSummable.of_re_le_re (s:=s) _ ha
  simpa using (le_max_right (2:ℝ) s.re).trans hd.le

lemma norm_sum {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    Summable (fun n : ℕ => ‖a (n+1)‖ / ((n:ℝ)+1)^s.re) := by
  have h := (summable_nat_add_iff 1).mpr (show Summable (LSeries.term a s) from ha).norm
  simpa only [LSeries.norm_term_eq, Nat.succ_ne_zero, if_false,
    Nat.cast_add, Nat.cast_one] using h

lemma exponential {a : ℕ → ℂ} {d : ℕ} (hd : LSeriesSummable a (d:ℂ)) :
    let F := fun t : ℝ => ∑' n : ℕ, a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)
    (∀ t ∈ Ioi (0:ℝ), HasSum
      (fun n : ℕ => a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)) (F t)) ∧
    LocallyIntegrableOn F (Ioi 0) ∧
    F =O[atTop] (fun t : ℝ => t^(-((d+1:ℕ):ℝ))) := by
  let F := fun t : ℝ => ∑' n : ℕ, a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)
  let g := fun (n : ℕ) (t : ℝ) => a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)
  let u := fun n : ℕ => ‖a (n+1)‖ / ((n:ℝ)+1)^d * ((d+1).factorial:ℝ)
  have hu : Summable u := by
    simpa [u,Real.rpow_natCast] using (norm_sum hd).mul_right ((d+1).factorial:ℝ)
  have hb (n : ℕ) (t : ℝ) (ht : 0 < t) : ‖g n t‖ ≤ u n * (t^(d+1))⁻¹ := by
    let m := (n:ℝ)+1
    have hm : 1 ≤ m := by dsimp [m]; simp
    have h0 : 0 < m := by linarith
    have hf : 0 < ((d+1).factorial:ℝ) := by positivity
    have hl : m^d * t^(d+1) / ((d+1).factorial:ℝ) ≤ Real.exp (m*t) := by
      apply le_trans _ (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ m*t) (d+1))
      rw [mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (Nat.le_succ d)) (by positivity))
        hf.le
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
      neg_mul,Real.exp_neg]
    change ‖a (n+1)‖ * (Real.exp (m*t))⁻¹ ≤
      ‖a (n+1)‖ / m^d * ((d+1).factorial:ℝ) * (t^(d+1))⁻¹
    calc
      _ ≤ ‖a (n+1)‖ * (m^d * t^(d+1) / ((d+1).factorial:ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hl) (norm_nonneg _)
      _ = _ := by field_simp
  have hs (t : ℝ) (ht : 0 < t) : Summable (fun n => g n t) :=
    Summable.of_norm_bounded (hu.mul_right ((t^(d+1))⁻¹)) (fun n => hb n t ht)
  refine ⟨fun t ht => (hs t ht).hasSum, ?_, ?_⟩
  · have hc : ContinuousOn F (Ioi 0) := by
      intro t ht
      have hpos : 0 < t := ht
      have hm : 0 < t/2 := by positivity
      have hlocal : ContinuousOn F (Ioi (t/2)) := by
        apply continuousOn_tsum (f:=g) (fun n => by unfold g; fun_prop)
          (hu.mul_right (((t/2)^(d+1))⁻¹))
        intro n x hx
        have hx' : t/2 < x := hx
        apply (hb n x (hm.trans hx')).trans
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hx'.le _))
          (by dsimp [u]; positivity)
      exact (hlocal.continuousAt (Ioi_mem_nhds (by linarith : t/2 < t))).continuousWithinAt
    exact hc.locallyIntegrableOn measurableSet_Ioi
  · rw [isBigO_iff]
    refine ⟨∑' n, u n, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.rpow_neg ht.le,Real.rpow_natCast,Real.norm_of_nonneg (by positivity)]
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (hs t ht).norm).trans
      ((hs t ht).norm.tsum_le_tsum (fun n => hb n t ht) (hu.mul_right _))

lemma analytic_bridge {L : ℂ → ℂ} {F : ℝ → ℂ} {b : ℝ} {d : ℕ}
    (hL : Meromorphic L) (hb : b < 1) (hd : 2 ≤ d)
    (hF : LocallyIntegrableOn F (Ioi 0))
    (hi : F =O[atTop] (fun t : ℝ => t^(-((d+1:ℕ):ℝ))))
    (hl : F =O[𝓝[>] 0] (fun t : ℝ => t^(-b)))
    (hM : ∀ s : ℂ, (d:ℝ) < s.re → mellin F s = Complex.Gamma s * L s) :
    0 ≤ meromorphicOrderAt L 1 := by
  let U := {z : ℂ | b < z.re} ∩ {z : ℂ | z.re < ((d+1:ℕ):ℝ)}
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ∈ U := by
    simp only [U,mem_inter_iff,mem_ofPred_eq,Complex.one_re,Nat.cast_add,Nat.cast_one]
    exact ⟨hb,by linarith⟩
  have ho : IsOpen U := (Complex.isOpen_re_gt _).inter (Complex.isOpen_re_lt _)
  have hc : IsConnected U := by
    have cv : Convex ℝ U := (convex_halfSpace_gt Complex.reLm.isLinear b).inter
      (convex_halfSpace_lt Complex.reLm.isLinear _)
    exact ⟨⟨1,h1⟩,cv.isPreconnected⟩
  let G := fun s : ℂ => (Complex.Gamma s)⁻¹ * mellin F s
  have hg : DifferentiableOn ℂ G U := by
    intro z hz
    exact ((Complex.differentiable_one_div_Gamma z).mul
      (mellin_differentiableAt_of_isBigO_rpow hF hi hz.2 hl hz.1)).differentiableWithinAt
  have hm : MeromorphicOn (L-G) U := (show MeromorphicOn L U from fun z _ => hL z).sub
    (fun _ hz => (hg.analyticAt (ho.mem_nhds hz)).meromorphicAt)
  let z : ℂ := (d:ℂ)+1/2
  have hz : z.re = (d:ℝ)+1/2 := by simp [z]
  have hzU : z ∈ U := by
    simp only [U,mem_inter_iff,mem_ofPred_eq,Nat.cast_add,Nat.cast_one,hz]
    constructor <;> linarith
  have hz0 : meromorphicOrderAt (L-G) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hz' : z ∈ {w : ℂ | (d:ℝ) < w.re} := by simp [hz]
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt _).mem_nhds hz')] with w hw
    change (d:ℝ) < w.re at hw
    change L w - (Complex.Gamma w)⁻¹ * mellin F w = 0
    rw [hM w hw,inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos (by linarith)),sub_self]
  have h10 : meromorphicOrderAt (L-G) 1 = ⊤ :=
    not_not.mp fun h => (hm.exists_meromorphicOrderAt_ne_top_iff_forall_mem hc).mp
      ⟨1,h1,h⟩ z hzU hz0
  have heq : L =ᶠ[𝓝[≠] 1] G :=
    (meromorphicOrderAt_eq_top_iff.mp h10).mono fun _ h => sub_eq_zero.mp h
  rw [meromorphicOrderAt_congr heq]
  exact (hg.analyticAt (ho.mem_nhds h1)).meromorphicOrderAt_nonneg

lemma oscillation {F : ℝ → ℂ} {b C : ℝ} (hb : b < 1) (hc : 0 ≤ C)
    (ho : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, t/2 ≤ u → u ≤ t →
      t * ‖F t‖ ≤ u * ‖F u‖ + C*t^(1-b))
    (hz : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ u : ℝ, 0 < u ∧ u ≤ δ ∧ u * ‖F u‖ < ε) :
    F =O[𝓝[>] 0] (fun t : ℝ => t^(-b)) := by
  let r := 1-b
  have hr : 0 < r := by dsimp [r]; linarith
  let x := (1/2:ℝ)^r
  have hx : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hx0 : 0 ≤ x := by unfold x; positivity
  let D := C/(1-x)
  have hd : 0 ≤ D := div_nonneg hc (by linarith)
  have he : C + D*x = D := by unfold D; field_simp [sub_ne_zero.mpr hx.ne']; ring
  have hcd : C ≤ D := by nlinarith
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ho
  have chain (j : ℕ) (u t : ℝ) (hu : 0 < u) (hut : u ≤ t) (ht : t < δ)
      (hj : t ≤ 2^j*u) : t * ‖F t‖ ≤ u * ‖F u‖ + D*t^r := by
    induction j generalizing t with
    | zero =>
      rw [pow_zero,one_mul] at hj
      rw [le_antisymm hj hut]
      exact le_add_of_nonneg_right (by positivity)
    | succ j ih =>
      have ht0 := hu.trans_le hut
      have hf := hgood (show t ∈ Ioo (0:ℝ) δ from ⟨ht0,ht⟩)
      by_cases hu' : t/2 ≤ u
      · exact (hf u hu' hut).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right hcd (by positivity : 0 ≤ t^r)) _)
      have hstep := hf (t/2) le_rfl (by linarith)
      rw [pow_succ] at hj
      have hi := ih (t/2) (by linarith) (by linarith) (by linarith)
      have hpow : (t/2)^r = t^r*x := by
        rw [show t/2 = t*(1/2) by ring,Real.mul_rpow ht0.le (by norm_num)]
      rw [hpow] at hi
      change t * ‖F t‖ ≤ t/2 * ‖F (t/2)‖ + C*t^r at hstep
      linarith [congrArg (fun z : ℝ => z*t^r) he]
  rw [isBigO_iff]
  refine ⟨D,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht0 := ht.1
  have hle : t * ‖F t‖ ≤ D*t^r := by
    by_contra! hn
    obtain ⟨u,hu,hut,hsmall⟩ := hz _ _ (sub_pos.mpr hn) ht0
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/u) (by norm_num : (1:ℝ) < 2)
    have := chain j u t hu hut ht.2 ((div_lt_iff₀ hu).mp hj).le
    linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t^(-b))]
  have hpow : t^r = t*t^(-b) := by
    rw [show r = 1+(-b) by unfold r; ring,Real.rpow_add ht0,Real.rpow_one]
  rw [hpow] at hle
  apply le_of_mul_le_mul_left _ ht0
  linarith

lemma no_pole {a : ℕ → ℂ} {L : ℂ → ℂ}
    (hL : Meromorphic L) (he : ∀ s : ℂ, 3/2 < s.re → L s = LSeries a s)
    {b : ℝ} (hb : b < 1)
    (hl : (fun t : ℝ => ∑' n : ℕ, a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))) :
    0 ≤ meromorphicOrderAt L 1 := by
  by_cases ht : meromorphicOrderAt L 1 = ⊤
  · rw [ht]; exact le_top
  obtain ⟨d,hd,ha⟩ := nontrivial_series hL he ht
  obtain ⟨hs,hf,hi⟩ := exponential ha
  apply analytic_bridge hL hb hd hf hi hl
  intro s h
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha' : LSeriesSummable a s := LSeriesSummable.of_re_le_re (by simpa using h.le) ha
  have hM := hasSum_mellin (a:=fun n : ℕ => a (n+1)) (p:=fun n => (n:ℝ)+1)
    (fun n => Or.inr (by positivity)) (by linarith : 0 < s.re) hs (norm_sum ha')
  rw [he s (by linarith)]
  apply hM.unique
  have hs' := (hasSum_nat_add_iff' 1).mpr
    (show HasSum (LSeries.term a s) (LSeries a s) from
      (show Summable (LSeries.term a s) from ha').hasSum)
  simpa only [Finset.sum_range_one,LSeries.term_zero,sub_zero,
    LSeries.term_of_ne_zero (Nat.succ_ne_zero _),Nat.cast_succ,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,mul_div_assoc] using
      hs'.mul_left (Complex.Gamma s)

end CentralMellin

/-- Local increments on each multiplicative interval [t/2,t].
This condition cannot detect a constant normalized signal. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let F := fun t : ℝ => ∑' n : ℕ, a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)
    ∃ b C : ℝ, b < 1 ∧ 0 ≤ C ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, t/2 ≤ u → u ≤ t →
        t * ‖F t‖ ≤ u * ‖F u‖ + C*t^(1-b)

/-- Arbitrarily small normalized values, without any power saving
or uniform bound on the spacing of such points. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let F := fun t : ℝ => ∑' n : ℕ, a (n+1) * (Real.exp (-((n:ℝ)+1)*t) : ℂ)
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ u : ℝ, 0 < u ∧ u ≤ δ ∧ u * ‖F u‖ < ε

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1.H3 := by
  intro hinc hsmall K _ _ _ hdeg E _ L hL z hz
  obtain ⟨b,C,hb,hC,hf⟩ := hinc K hdeg E
  have bound := CentralMellin.oscillation hb hC hf (hsmall K hdeg E)
  have nonneg := CentralMellin.no_pole
    (a:=fun n => (E.LFunction n : ℂ)) hL.1 hL.2 hb bound
  rw [hz] at nonneg
  exact_mod_cast nonneg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1_H3_R1
