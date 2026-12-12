import OMAStatements.S_mo_434497
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_434497

open Set Metric Filter MeasureTheory
open scoped Topology InnerProductSpace

section Separation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem gap (K : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) (c : ℝ) (hc : 0 < c)
    (hv : 0 < ‖v‖) (hu : 2 * ‖v‖ ≤ ‖u‖) (he : K u v = K v v)
    (hl : c * ‖v‖ * ‖v‖ ≤ K v v) :
    c / 2 ≤ dist (K (‖v‖⁻¹ • v)) (K (‖u‖⁻¹ • u)) := by
  have hu' : 0 < ‖u‖ := by linarith
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_right _ hv
  refine le_trans ?_ ((K (‖v‖⁻¹ • v) - K (‖u‖⁻¹ • u)).le_opNorm v)
  rw [Real.norm_eq_abs, sub_apply, map_smul, map_smul,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, he]
  refine le_trans ?_ (le_abs_self _)
  have hp : 0 ≤ K v v := by exact le_trans (by positivity) hl
  have h₁ : ‖u‖⁻¹ * K v v ≤ (2 * ‖v‖)⁻¹ * K v v :=
    mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hu)
      hp
  have h₂ : c * ‖v‖ ≤ ‖v‖⁻¹ * K v v := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hv).mpr hl
  rw [mul_inv] at h₁
  linarith

private theorem separated_impossible (K : H →L[ℝ] H →L[ℝ] ℝ)
    (hk : IsCompactOperator K) (w : ℝ → H) (c : ℝ) (hc : 0 < c)
    (hp : 0 < ‖w 0‖) (hw : ContinuousOn (fun k => ‖w k‖) (Ici 0))
    (ht : Tendsto (fun k => ‖w k‖) atTop (𝓝 0))
    (hdiag : ∀ k ≥ 0, c * ‖w k‖ * ‖w k‖ ≤ K (w k) (w k))
    (hcross : ∀ k ≥ 0, ∀ l ≥ k, K (w k) (w l) = K (w l) (w l)) : False := by
  let S := {k : ℝ // 0 ≤ k ∧ 0 < ‖w k‖}
  have step : ∀ k : S, ∃ l : S, k.val ≤ l.val ∧ 2 * ‖w l.val‖ ≤ ‖w k.val‖ := by
    intro k
    have h := k.property.2
    obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop k.val).and
      (ht.eventually (gt_mem_nhds (half_pos h)))).exists
    obtain ⟨l,hl,hl'⟩ := intermediate_value_Icc' hb (hw.mono
      (show Icc k.val b ⊆ Ici 0 from fun _ hx => k.property.1.trans hx.1))
      (show ‖w k.val‖ / 2 ∈ Icc ‖w b‖ ‖w k.val‖ from ⟨le_of_lt hb',by linarith⟩)
    exact ⟨⟨l,k.property.1.trans hl.1,lt_of_lt_of_eq (half_pos h) hl'.symm⟩,hl.1,by dsimp; linarith⟩
  choose f hf using step
  let a : ℕ → S := fun n => f^[n] ⟨0,le_rfl,hp⟩
  have hs : ∀ n : ℕ, (a n).val ≤ (a (n+1)).val ∧ 2 * ‖w (a (n+1)).val‖ ≤ ‖w (a n).val‖ := by
    intro n
    simp only [a, Function.iterate_succ_apply']
    exact hf _
  have hm : Monotone (fun n => (a n).val) := monotone_nat_of_le_succ (fun n => (hs n).1)
  let u := fun n => w (a n).val
  have hd : Antitone (fun n => ‖u n‖) := antitone_nat_of_succ_le fun n => by
    have h : 2 * ‖u (n+1)‖ ≤ ‖u n‖ := (hs n).2
    linarith [norm_nonneg (u (n+1))]
  let q := fun n => ‖u n‖⁻¹ • u n
  obtain ⟨P,hP,hi⟩ := hk.image_closedBall_subset_compact 1
  have hq : ∀ n, K (q n) ∈ P := by
    intro n
    refine hi ⟨q n, ?_, rfl⟩
    have h : 0 < ‖u n‖ := (a n).property.2
    simp [mem_closedBall, q, norm_smul, h.ne']
  obtain ⟨p,_,φ,hφ,ht'⟩ := hP.tendsto_subseq hq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ht'.cauchySeq (c/2) (half_pos hc)
  have hlt := hφ (Nat.lt_succ_self N)
  refine (hN (N+1) (Nat.le_succ _)).not_ge ?_
  exact gap K (u (φ N)) (u (φ (N+1))) c hc (a _).property.2
    ((mul_le_mul_of_nonneg_left (hd hlt) (by norm_num : (0:ℝ) ≤ 2)).trans (hs (φ N)).2)
    (hcross _ (a _).property.1 _ (hm hlt.le)) (hdiag _ (a _).property.1)

end Separation

section Weak
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure (Chart n)} {P : Tube n} {V : DirichletSpace μ H}

private theorem cut_norm (V : DirichletSpace μ H) (u : H) :
    ContinuousOn (fun k => ‖V.cut u k‖) (Ici 0) ∧
    Tendsto (fun k => ‖V.cut u k‖) atTop (𝓝 0) := by
  let B := fun x => ‖V.grad u x‖ ^ 2
  let F := fun (k : ℝ) x => if k < V.val u x then B x else 0
  have hB : Integrable B μ := V.square u
  have he : ∀ k ≥ 0, F k =ᵐ[μ] fun x => ‖V.grad (V.cut u k) x‖ ^ 2 := by
    intro k hk
    filter_upwards [V.cut_grad u k hk] with x hx
    rw [hx]
    unfold F B
    split <;> simp
  have hm : ∀ k ≥ 0, AEStronglyMeasurable (F k) μ :=
    fun k hk => (V.square _).aestronglyMeasurable.congr (he k hk).symm
  have hb : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ B x := by
    intro k
    apply Eventually.of_forall
    intro x
    have h : 0 ≤ B x := sq_nonneg _
    unfold F
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg h, h]
  have hs : ∀ k ≥ 0, √(∫ x, F k x ∂μ) = ‖V.cut u k‖ := by
    intro k hk
    rw [integral_congr_ae (he k hk), V.energy, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · intro k hk
    have hh : ∀ᵐ x ∂μ, Tendsto (fun l => F l x) (𝓝[Ici 0] k) (𝓝 (F k x)) := by
      filter_upwards [V.locality u k] with x hx
      refine tendsto_const_nhds.congr' ?_
      rcases lt_trichotomy k (V.val u x) with h|h|h
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h)] with l hl
        simp [F, h, show l < V.val u x from hl]
      · simp [F, B, hx h.symm]
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h)] with l hl
        simp [F, not_lt.mpr h.le, not_lt.mpr (le_of_lt (show V.val u x < l from hl))]
    have ht := tendsto_integral_filter_of_dominated_convergence B
      (Eventually.mono self_mem_nhdsWithin (fun l hl => hm l hl))
      (Eventually.of_forall hb) hB hh
    have hr := ht.sqrt
    rw [hs k hk] at hr
    exact hr.congr' (Eventually.mono self_mem_nhdsWithin hs)
  · have hh : ∀ᵐ x ∂μ, Tendsto (fun l => F l x) atTop (𝓝 (0:ℝ)) := by
      apply Eventually.of_forall
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (V.val u x)] with l hl
      simp [F, not_lt.mpr hl]
    have ht := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ)) B
      (Eventually.mono (eventually_ge_atTop 0) hm) (Eventually.of_forall hb) hB hh
    have hr := ht.sqrt
    rw [integral_zero, Real.sqrt_zero] at hr
    exact hr.congr' (Eventually.mono (eventually_ge_atTop 0) hs)

private theorem coercive (W : WeakForm P V) (hR : 0 < P.R) {a : ℝ} (ha : 0 < a)
    (hell : ∀ᵐ x ∂μ, ∀ z ∈ Icc (-P.R) P.R, ∀ ξ : Chart n,
      a * ‖ξ‖ ^ 2 ≤ ⟪P.G z x ξ, ξ⟫_ℝ) : IsCoercive W.A := by
  refine ⟨2 * P.R * a, by positivity, ?_⟩
  intro u
  rw [W.A_apply]
  have h : (fun x => (2 * P.R * a) * ‖V.grad u x‖ ^ 2) ≤ᵐ[μ]
      fun x => principal P x (V.grad u x) (V.grad u x) := by
    filter_upwards [hell, W.integrable_z] with x hx hi
    have hh := intervalIntegral.integral_mono_on (by linarith : -P.R ≤ P.R)
      (intervalIntegrable_const (c := a * ‖V.grad u x‖ ^ 2)) (hi (V.grad u x))
      (fun z hz => hx z hz (V.grad u x))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    unfold principal
    convert hh using 1
    ring
  have hb := integral_mono_ae ((V.square u).const_mul _) (W.integrable_x u) h
  rw [integral_const_mul, V.energy] at hb
  rw [mul_assoc (2 * P.R * a), ← sq]
  exact hb

private theorem nested (W : WeakForm P V) (u : H) {k l : ℝ} (hk : 0 ≤ k) (hl : k ≤ l) :
    W.A (V.cut u k) (V.cut u l) = W.A u (V.cut u l) ∧
    W.J (W.D (V.cut u k)) (V.cut u l) = W.J (W.D u) (V.cut u l) := by
  constructor
  · rw [W.A_apply, W.A_apply]
    apply integral_congr_ae
    filter_upwards [V.cut_grad u k hk, V.cut_grad u l (hk.trans hl)] with x hx hy
    by_cases h : k < V.val u x
    · rw [hx, if_pos h]
    · rw [hy, if_neg (not_lt.mpr ((not_lt.mp h).trans hl))]
      simp [principal]
  · rw [W.J_apply, W.J_apply]
    apply integral_congr_ae
    filter_upwards [V.cut_grad u k hk, V.cut_val u l (hk.trans hl), W.D_apply u,
      W.D_apply (V.cut u k)] with x hx hy hu hw
    by_cases h : k < V.val u x
    · rw [hw,hu,hx,if_pos h]
    · rw [hy, max_eq_right (sub_nonpos.mpr ((not_lt.mp h).trans hl)), mul_zero, mul_zero]

private theorem positive_kernel (W : WeakForm P V) (ha : IsCoercive W.A) (u : H)
    (hu : ∀ v, W.A u v = W.J (W.D u) v) : V.cut u 0 = 0 := by
  by_contra h
  obtain ⟨c,hc,hbound⟩ := ha
  obtain ⟨hw,ht⟩ := cut_norm V u
  have hk : IsCompactOperator (W.J.comp W.D) := W.compact.comp_clm W.D
  refine separated_impossible (W.J.comp W.D) hk (V.cut u) c hc (norm_pos_iff.mpr h) hw ht ?_ ?_
  · intro k h₁
    have hn := nested W u h₁ le_rfl
    exact (hbound _).trans_eq (hn.1.trans ((hu _).trans hn.2.symm))
  · intro k h₁ l h₂
    exact (nested W u h₁ h₂).2.trans (nested W u (h₁.trans h₂) le_rfl).2.symm

private theorem kernel_zero (W : WeakForm P V) (ha : IsCoercive W.A) (u : H)
    (hu : ∀ v, W.A u v = W.J (W.D u) v) : u = 0 := by
  have hp := positive_kernel W ha u hu
  have hn := positive_kernel W ha (-u) (by intro v; simp only [map_neg, neg_apply, hu])
  apply V.faithful
  filter_upwards [V.cut_val u 0 le_rfl, V.cut_val (-u) 0 le_rfl,
    V.val_neg u, V.val_zero] with x hx hy he hz
  rw [hp, hz, sub_zero] at hx
  rw [hn, hz, sub_zero, he] at hy
  exact le_antisymm ((le_max_left _ _).trans_eq hx.symm)
    (neg_nonpos.mp ((le_max_left _ _).trans_eq hy.symm))

end Weak

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem shifted_solve (A K : H →L[ℝ] H →L[ℝ] ℝ) (ha : IsCoercive A) (hk : IsCompactOperator K)
    (hinj : ∀ u : H, (∀ v, A u v = K u v) → u = 0) (F : H →L[ℝ] ℝ) :
    ∃! u : H, ∀ v, A u v - K u v = F v := by
  let E : H ≃L[ℝ] (H →L[ℝ] ℝ) :=
    ha.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  have hE (u : H) : E u = A u := by
    apply ContinuousLinearMap.ext
    intro v
    exact ha.continuousLinearEquivOfBilin_apply u v
  let T : H →L[ℝ] H := E.symm.toContinuousLinearMap.comp K
  have hT : IsCompactOperator T := hk.clm_comp E.symm.toContinuousLinearMap
  have hET (u : H) : E (T u) = K u :=
    E.apply_symm_apply (K u)
  have hres : (1 : ℝ) ∈ resolventSet ℝ T := by
    rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with hEig | hres
    · obtain ⟨u, hu⟩ := hEig.exists_hasEigenvector
      have hfix : T u = u := by simpa using hu.apply_eq_smul
      have hAK : A u = K u := by rw [← hE, ← hET, hfix]
      exact (hu.2 (hinj u (fun v => DFunLike.congr_fun hAK v))).elim
    · exact hres
  have hbij : Function.Bijective ((1 - T : H →L[ℝ] H) : H → H) := by
    rw [spectrum.mem_resolventSet_iff, map_one] at hres
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hres
  have hiff (u : H) : (∀ v, A u v - K u v = F v) ↔ (1 - T) u = E.symm F := by
    change (∀ v, A u v - K u v = F v) ↔ u - T u = E.symm F
    constructor
    · intro h
      apply E.injective
      rw [map_sub, hE, hET, E.apply_symm_apply]
      exact ContinuousLinearMap.ext h
    · intro h v
      have he := congrArg E h
      rw [map_sub, hE, hET, E.apply_symm_apply] at he
      exact DFunLike.congr_fun he v
  obtain ⟨u, hu⟩ := hbij.2 (E.symm F)
  exact ⟨u, (hiff u).mpr hu, fun w hw => hbij.1 (((hiff w).mp hw).trans hu.symm)⟩

end OMA.S_mo_434497

open OMA.S_mo_434497 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro n H _ _ _ Ω P V W hR hell F
  obtain ⟨a,ha,he⟩ := hell
  have hA := coercive W hR ha he
  have hk : IsCompactOperator (W.J.comp W.D) := W.compact.comp_clm W.D
  have hl (u v : H) :
      (W.J.comp W.D) u v = ∫ x in Ω, drift P x (V.grad u x) * V.val v x := by
    rw [ContinuousLinearMap.comp_apply, W.J_apply]
    apply integral_congr_ae
    filter_upwards [W.D_apply u] with x hx
    rw [hx]
  simpa only [W.A_apply, hl] using
    shifted_solve W.A (W.J.comp W.D) hA hk (kernel_zero W hA) F
