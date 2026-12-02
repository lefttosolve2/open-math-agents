import OMAStatements.S_mo_485056

/-!
# The concrete simplex system in MathOverflow 485056

Adding the fourth coordinate (one minus the sum of the first three) converts the
affine part into heat flow on a four-vertex path. Its three decaying modes give
the explicit curve below. Along this curve the derivative of exp(s) times the
speed is exp(s) times the sum of the first two coordinates. Its nonnegativity
keeps the clock running. Integrating the reciprocal speed and inverting this
clock gives a global solution in physical time. Local Lipschitz uniqueness
then transfers convergence to every forward solution.
-/

namespace OMA.Aux485056
open OMA.S_mo_485056 Filter Topology Set

private noncomputable def mode (a t : ℝ) := Real.exp (a * t)
private noncomputable def K (t : ℝ) :=
  (mode (-2 + Real.sqrt 2) t + mode (-2 - Real.sqrt 2) t) / 2
private noncomputable def J (t : ℝ) :=
  (Real.sqrt 2 / 4) * (mode (-2 + Real.sqrt 2) t - mode (-2 - Real.sqrt 2) t)

private theorem mode_deriv (a t : ℝ) : HasDerivAt (mode a) (a * mode a t) t := by
  unfold mode
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

private theorem K_deriv (t : ℝ) : HasDerivAt K (-2 * K t + 2 * J t) t := by
  convert ((mode_deriv (-2 + Real.sqrt 2) t).add
    (mode_deriv (-2 - Real.sqrt 2) t)).div_const 2 using 1 <;> first | rfl | dsimp [K,J]; ring

private theorem J_deriv (t : ℝ) : HasDerivAt J (K t - 2 * J t) t := by
  convert ((mode_deriv (-2 + Real.sqrt 2) t).sub
    (mode_deriv (-2 - Real.sqrt 2) t)).const_mul (Real.sqrt 2 / 4) using 1 <;> first | rfl |
    dsimp [K,J]
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    first | linear_combination ((mode (-2 - Real.sqrt 2) t + mode (-2 + Real.sqrt 2) t) / 4) * h
          | symm; linear_combination ((mode (-2 - Real.sqrt 2) t + mode (-2 + Real.sqrt 2) t) / 4) * h

private def z₃ (x : State) := 1 - x 0 - x 1 - x 2
private noncomputable def E (x : State) (t : ℝ) := mode (-2) t * (x 0 + z₃ x - 1 / 2)
private noncomputable def B (x : State) (t : ℝ) :=
  (K t + J t) * (x 0 - z₃ x) + J t * (x 1 - x 2)
private noncomputable def C (x : State) (t : ℝ) :=
  J t * (x 0 - z₃ x) + (K t - J t) * (x 1 - x 2)
private noncomputable def heatPath (x : State) (t : ℝ) : State :=
  ![1 / 4 + (E x t + B x t) / 2, 1 / 4 + (C x t - E x t) / 2,
    1 / 4 - (C x t + E x t) / 2]

private theorem E_deriv (x : State) (t : ℝ) : HasDerivAt (E x) (-2 * E x t) t := by
  convert (mode_deriv (-2) t).mul_const (x 0 + z₃ x - 1 / 2) using 1 <;> first | rfl | dsimp [E]; ring

private theorem B_deriv (x : State) (t : ℝ) : HasDerivAt (B x) (-B x t + C x t) t := by
  convert (((K_deriv t).add (J_deriv t)).mul_const (x 0 - z₃ x)).add
    ((J_deriv t).mul_const (x 1 - x 2)) using 1 <;> first | rfl | dsimp [B,C]; ring

private theorem C_deriv (x : State) (t : ℝ) : HasDerivAt (C x) (B x t - 3 * C x t) t := by
  convert ((J_deriv t).mul_const (x 0 - z₃ x)).add
    (((K_deriv t).sub (J_deriv t)).mul_const (x 1 - x 2)) using 1 <;> first | rfl | dsimp [B,C]; ring

private theorem heat_zero (x : State) : heatPath x 0 = x := by
  ext i
  fin_cases i <;> norm_num [heatPath,E,B,C,z₃,K,J,mode] <;> ring_nf <;> rfl

private theorem heat_deriv (x : State) (t : ℝ) :
    HasDerivAt (heatPath x) (affineField (heatPath x t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((((E_deriv x t).add (B_deriv x t)).div_const 2).const_add (1/4)) using 1 <;>
      first | rfl | dsimp [heatPath,affineField]; ring
  · convert ((((C_deriv x t).sub (E_deriv x t)).div_const 2).const_add (1/4)) using 1 <;>
      first | rfl | dsimp [heatPath,affineField]; ring
  · convert ((((C_deriv x t).add (E_deriv x t)).div_const 2).const_sub (1/4)) using 1 <;>
      first | rfl | dsimp [heatPath,affineField]; ring

private theorem heat_limit (x : State) :
    Tendsto (heatPath x) atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4)) := by
  have hm (a : ℝ) (ha : a < 0) : Tendsto (mode a) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hpos := Real.sqrt_nonneg (2 : ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu := hm (-2 + Real.sqrt 2) (by nlinarith)
  have hv := hm (-2 - Real.sqrt 2) (by linarith)
  have hk : Tendsto K atTop (𝓝 0) := by unfold K; simpa using (hu.add hv).div_const 2
  have hj : Tendsto J atTop (𝓝 0) := by unfold J; simpa using (hu.sub hv).const_mul (Real.sqrt 2/4)
  have he : Tendsto (E x) atTop (𝓝 0) := by
    unfold E
    simpa using (hm (-2) (by norm_num)).mul_const (x 0 + z₃ x - 1/2)
  have hb : Tendsto (B x) atTop (𝓝 0) := by
    unfold B
    simpa using (((hk.add hj).mul_const (x 0 - z₃ x)).add (hj.mul_const (x 1 - x 2)))
  have hc : Tendsto (C x) atTop (𝓝 0) := by
    unfold C
    simpa using ((hj.mul_const (x 0 - z₃ x)).add ((hk.sub hj).mul_const (x 1 - x 2)))
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa [heatPath] using ((tendsto_const_nhds (x := (1/4:ℝ))).add ((he.add hb).div_const 2))
  · simpa [heatPath] using ((tendsto_const_nhds (x := (1/4:ℝ))).add ((hc.sub he).div_const 2))
  · simpa [heatPath] using (tendsto_const_nhds (x := (1/4:ℝ))).sub ((hc.add he).div_const 2)

private theorem J_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ J s := by
  have he : mode (-2 - Real.sqrt 2) s ≤ mode (-2 + Real.sqrt 2) s := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (2:ℝ)]) hs
  exact mul_nonneg (by positivity) (sub_nonneg.mpr he)

private theorem coefficient_le_one {s : ℝ} (hs : 0 ≤ s) : K s + 2 * J s ≤ 1 := by
  have hd (t : ℝ) : HasDerivAt (fun u => K u + 2 * J u) (-2 * J t) t := by
    convert (K_deriv t).add ((J_deriv t).const_mul 2) using 1 <;> first | rfl | ring
  have hm : AntitoneOn (fun t => K t + 2 * J t) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; linarith [J_nonneg (interior_subset ht)])
  have hz : K 0 + 2 * J 0 = 1 := by norm_num [K,J,mode]
  simpa only [hz] using hm (show (0:ℝ) ∈ Ici 0 by simp) hs hs

private theorem heat_left_nonneg (x : State) (hx : x ∈ simplex) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ heatPath x s 0 + heatPath x s 1 := by
  have hj := J_nonneg hs
  have hbound := coefficient_le_one hs
  have hk : 0 ≤ K s := by unfold K mode; positivity
  have hz : 0 ≤ z₃ x := by
    have h := hx.2
    rw [Fin.sum_univ_three] at h
    unfold z₃
    linarith
  have h₀ := mul_nonneg (show 0 ≤ 1 + (K s + 2 * J s) by linarith) (hx.1 0)
  have h₁ := mul_nonneg (show 0 ≤ 1 + K s by linarith) (hx.1 1)
  have h₂ := mul_nonneg (show 0 ≤ 1 - K s by linarith) (hx.1 2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hbound) hz
  dsimp [heatPath,B,C]
  have hz' : x 0 + x 1 + x 2 + z₃ x = 1 := by unfold z₃; ring
  linarith

private theorem heat_speed_pos (x : State) (hx : x ∈ simplex) (hx' : 0 < speed x)
    (s : ℝ) (hs : 0 ≤ s) : 0 < speed (heatPath x s) := by
  have hd (t : ℝ) : HasDerivAt (fun u => Real.exp u * speed (heatPath x u))
      (Real.exp t * (heatPath x t 0 + heatPath x t 1)) t := by
    have hh := hasDerivAt_pi.mp (heat_deriv x t)
    have hspeed := (((hh 0).const_mul 3).add ((hh 1).const_mul 2)).add (hh 2)
    convert (Real.hasDerivAt_exp t).mul (hspeed.sub_const 1) using 1 <;> first | rfl |
      dsimp [speed,affineField]
      ring
  have hm : MonotoneOn (fun u => Real.exp u * speed (heatPath x u)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact mul_nonneg (Real.exp_pos _).le (heat_left_nonneg x hx t (interior_subset ht)))
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) hs hs
  simp only [Real.exp_zero,one_mul,heat_zero] at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le hx' h) (Real.exp_pos _).le

theorem linear_path (x : State) (hx : x ∈ simplex) (hv : 0 < speed x) :
    ∃ P : ℝ → State, P 0 = x ∧
      (∀ s ∈ Ici (0:ℝ), HasDerivWithinAt P (affineField (P s)) (Ici 0) s) ∧
      (∀ s ∈ Ici (0:ℝ), 0 < speed (P s)) ∧
      Tendsto P atTop (𝓝 (fun _ : Fin 3 => (1:ℝ)/4)) :=
  ⟨heatPath x, heat_zero x, fun s _ => (heat_deriv x s).hasDerivWithinAt,
    heat_speed_pos x hx hv, heat_limit x⟩

end OMA.Aux485056

open Filter Set MeasureTheory Topology

namespace OMA.S_mo_485056

lemma omaTime {x₀ : State} (P : ℝ → State) (hP0 : P 0 = x₀)
    (hP : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt P (affineField (P s)) (Ici 0) s)
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < speed (P s))
    (hB : ∃ B : ℝ, ∀ s ∈ Ici (0 : ℝ), speed (P s) ≤ B)
    (hlim : Tendsto P atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4))) :
    ∃ x : ℝ → State, IsForwardSolution x₀ x ∧
      Tendsto x atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4)) := by
  obtain ⟨B, hB⟩ := hB
  have hz : (0 : ℝ) ∈ Ici 0 := by simp
  have Bpos : 0 < B := (hpos 0 hz).trans_le (hB 0 hz)
  let v (s : ℝ) := speed (P (max s 0))
  have clip_mem (s : ℝ) : max s 0 ∈ Ici (0 : ℝ) := le_max_right s 0
  have vp (s : ℝ) : 0 < v s := hpos _ (clip_mem s)
  have Pc : ContinuousOn P (Ici 0) := fun s hs => (hP s hs).continuousWithinAt
  have Pc' : Continuous (fun s : ℝ => P (max s 0)) := by
    let clip : ℝ → Ici (0 : ℝ) := fun s => ⟨max s 0, clip_mem s⟩
    have hc : Continuous clip := (continuous_id.max continuous_const).subtype_mk _
    exact (continuousOn_iff_continuous_restrict.mp Pc).comp hc
  have sc : Continuous speed := by unfold speed; fun_prop
  have vc : Continuous v := sc.comp Pc'
  have ic : Continuous (fun s => (v s)⁻¹) := vc.inv₀ fun s => (vp s).ne'
  let T (s : ℝ) := ∫ r in 0..s, (v r)⁻¹
  have Td (s : ℝ) : HasDerivAt T (v s)⁻¹ s :=
    (intervalIntegral.integral_hasStrictDerivAt_right (ic.intervalIntegrable 0 s)
      (ic.stronglyMeasurableAtFilter _ _) ic.continuousAt).hasDerivAt
  have T0 : T 0 = 0 := by simp [T]
  have Tm : StrictMono T := strictMono_of_hasDerivAt_pos Td fun s => inv_pos.mpr (vp s)
  have Tdiff : Differentiable ℝ T := fun s => (Td s).differentiableAt
  have slope (s : ℝ) : B⁻¹ ≤ deriv T s := by
    rw [(Td s).deriv]
    exact inv_anti₀ (vp s) (hB _ (clip_mem s))
  have Tsur : Function.Surjective T := by
    intro t
    have magnitude : B⁻¹ * (|t| * B) = |t| := by field_simp [Bpos.ne']
    have u0 : 0 ≤ |t| * B := mul_nonneg (abs_nonneg t) Bpos.le
    apply intermediate_value_univ (-(|t| * B)) (|t| * B) Tdiff.continuous
    constructor
    · have h := mul_sub_le_image_sub_of_le_deriv Tdiff slope (neg_nonpos.mpr u0)
      rw [zero_sub, neg_neg, magnitude, T0, zero_sub] at h
      linarith [neg_abs_le t]
    · have h := mul_sub_le_image_sub_of_le_deriv Tdiff slope u0
      rw [sub_zero, magnitude, T0, sub_zero] at h
      exact (le_abs_self t).trans h
  let e := StrictMono.orderIsoOfSurjective T Tm Tsur
  have he : ⇑e = T := StrictMono.coe_orderIsoOfSurjective _ _ _
  have e0 : e 0 = 0 := by rw [he, T0]
  have inv0 : e.symm 0 = 0 :=
    (congrArg (fun r : ℝ => e.symm r) e0.symm).trans (e.symm_apply_apply 0)
  have invmaps : MapsTo e.symm (Ici 0) (Ici 0) := by
    intro s hs
    have h : e.symm 0 ≤ e.symm s := e.symm.monotone hs
    change 0 ≤ e.symm s
    simpa only [inv0] using h
  have invd (t : ℝ) : HasDerivAt (⇑e.symm) (v (e.symm t)) t := by
    have hd := HasDerivAt.of_local_left_inverse (g := (⇑e.symm))
      e.symm.continuous.continuousAt (Td (e.symm t)) (inv_ne_zero (vp _).ne')
      (Eventually.of_forall (fun y => by rw [← he, e.apply_symm_apply y]))
    simpa only [inv_inv] using hd
  refine ⟨P ∘ e.symm, ⟨by simpa only [Function.comp_apply, inv0] using hP0, ?_⟩,
    hlim.comp e.symm.tendsto_atTop⟩
  intro t ht
  have ht' : 0 ≤ e.symm t := invmaps ht
  simpa only [v, max_eq_left ht', vectorField, Function.comp_apply] using
    (hP _ ht').scomp t (invd t).hasDerivWithinAt invmaps

end OMA.S_mo_485056

open OMA.S_mo_485056 Set

theorem OMA.forwardSolution_eqOn {x₀ : State} {x y : ℝ → State}
    (hx : IsForwardSolution x₀ x) (hy : IsForwardSolution x₀ y) :
    EqOn x y (Ici 0) := by
  have hv : ContDiff ℝ 1 vectorField := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [vectorField, speed, affineField] <;> fun_prop
  intro T hT
  have cx : ContinuousOn x (Icc 0 T) := fun t ht =>
    ((hx.2 t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  have cy : ContinuousOn y (Icc 0 T) := fun t ht =>
    ((hy.2 t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  let S := x '' Icc 0 T ∪ y '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hv.locallyLipschitz.locallyLipschitzOn
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => vectorField) (s := fun _ => S)
    (fun _ _ => hK) cx (fun t ht => (hx.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) cy
    (fun t ht => (hy.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (hx.1.trans hy.1.symm)
  exact ⟨hT, le_rfl⟩

open OMA.S_mo_485056 Filter Set Topology

private theorem upper485056 (P : ℝ → State)
    (hc : ContinuousOn P (Ici 0)) (hlim : Tendsto P atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4))) :
    ∃ B : ℝ, ∀ s ∈ Ici (0 : ℝ), speed (P s) ≤ B := by
  have sc : Continuous speed := by unfold speed; fun_prop
  have h := sc.continuousAt.tendsto.comp hlim
  have bound : speed (fun _ : Fin 3 => (1 : ℝ) / 4) < 1 := by norm_num [speed]
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually_lt_const bound)
  have cc : ContinuousOn (fun s => speed (P s)) (Icc 0 (max 0 a)) :=
    sc.comp_continuousOn (hc.mono Icc_subset_Ici_self)
  obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left 0 a)) cc
  refine ⟨max 1 (speed (P b)), fun s hs => ?_⟩
  by_cases hs' : a ≤ s
  · exact (ha s hs').le.trans (le_max_left _ _)
  · exact (isMaxOn_iff.mp hb s (show s ∈ Icc 0 (max 0 a) from ⟨hs, (le_of_not_ge hs').trans (le_max_right _ _)⟩)).trans
      (le_max_right _ _)

theorem OMA.solution : type_of% @OMA.S_mo_485056.main := by
  intro x₀ hx₀ hv
  obtain ⟨P, hP0, hd, hp, hl⟩ := OMA.Aux485056.linear_path x₀ hx₀ hv
  have hc : ContinuousOn P (Ici 0) := fun s hs => (hd s hs).continuousWithinAt
  obtain ⟨x, hx, xlim⟩ := omaTime P hP0 hd hp (upper485056 P hc hl) hl
  refine ⟨⟨x, hx⟩, fun y hy => ?_⟩
  exact xlim.congr' (eventually_atTop.2 ⟨0, fun t ht => OMA.forwardSolution_eqOn hx hy ht⟩)
