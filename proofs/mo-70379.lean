import OMAStatements.S_mo_70379

namespace OMA.S_mo_70379

lemma c2_of_hasDeriv {f f1 f2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) :
    ContDiff ℝ 2 f ∧ deriv f = f1 ∧ deriv (deriv f) = f2 := by
  have e1 : deriv f = f1 := funext fun x => (h1 x).deriv
  have e2 : deriv f1 = f2 := funext fun x => (h2 x).deriv
  refine ⟨?_, e1, by rw [e1, e2]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun x => (h2 x).differentiableAt, hc⟩

lemma c2_facts {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have hd : Differentiable ℝ f := h.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := h.differentiable_deriv_two
  have h1 : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from h).deriv'
  exact ⟨fun x => (hd x).hasDerivAt, fun x => (hd2 x).hasDerivAt, h.continuous,
    h.continuous_deriv (by norm_num), h1.continuous_deriv_one⟩

lemma le_of_hasDeriv_nonneg {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x, HasDerivAt F (F' x) x) (h : ∀ x ∈ Set.Ioo a b, 0 ≤ F' x) : F a ≤ F b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (by intro x hx; rw [interior_Icc] at hx; rw [(hd x).deriv]; exact h x hx)
  exact hm ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab

lemma lt_of_hasDeriv_pos {F F' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x, HasDerivAt F (F' x) x) (h : ∀ x ∈ Set.Ioo a b, 0 < F' x) : F a < F b := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (by intro x hx; rw [interior_Icc] at hx; rw [(hd x).deriv]; exact h x hx)
  exact hm ⟨le_refl a, hab.le⟩ ⟨hab.le, le_refl b⟩ hab

lemma min_deriv {f f1 f2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) (x0 : ℝ)
    (hmin : ∀ y, f x0 ≤ f y) : f1 x0 = 0 ∧ 0 ≤ f2 x0 := by
  have hz : f1 x0 = 0 := by
    have : IsLocalMin f x0 := Filter.Eventually.of_forall hmin
    exact this.hasDerivAt_eq_zero (h1 x0)
  refine ⟨hz, ?_⟩
  by_contra hneg
  push_neg at hneg
  have hev : ∀ᶠ y in nhds x0, f2 y < 0 := hc.continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hδ2 : x0 < x0 + δ / 2 := by linarith
  have key : ∀ y ∈ Set.Ioo x0 (x0 + δ / 2), f1 y < 0 := by
    intro y hy
    have := lt_of_hasDeriv_pos (F := fun t => - f1 t) (F' := fun t => - f2 t) hy.1
      (fun t => (h2 t).neg) (by
        intro t ht
        have : f2 t < 0 := hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hy.2])
        linarith)
    linarith
  have := lt_of_hasDeriv_pos (F := fun t => - f t) (F' := fun t => - f1 t) hδ2
    (fun t => (h1 t).neg) (fun t ht => by linarith [key t ht])
  linarith [hmin (x0 + δ / 2)]

lemma max_deriv {f f1 f2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) (x0 : ℝ)
    (hmax : ∀ y, f y ≤ f x0) : f1 x0 = 0 ∧ f2 x0 ≤ 0 := by
  have := min_deriv (f := fun t => - f t) (f1 := fun t => - f1 t) (f2 := fun t => - f2 t)
    (fun x => (h1 x).neg) (fun x => (h2 x).neg) hc.neg x0 (fun y => by simp; linarith [hmax y])
  constructor <;> linarith [this.1, this.2]

lemma hasDerivAt_expmul (k x : ℝ) :
    HasDerivAt (fun t => Real.exp (k * t)) (k * Real.exp (k * x)) x := by
  have := ((hasDerivAt_id x).const_mul k).exp
  simp only [id, mul_one] at this
  convert this using 1; ring

lemma eq_right_lim {F : ℝ → ℝ} (hF : Continuous F) (a c : ℝ) (h : ∀ y, a < y → F y = c) :
    F a = c := by
  have hcl : IsClosed {y | F y = c} := isClosed_eq hF continuous_const
  have hsub : Set.Ioo a (a + 1) ⊆ {y | F y = c} := fun y hy => h y hy.1
  have h2 := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioo (by linarith : a ≠ a + 1)] at h2
  exact h2 ⟨le_refl a, by linarith⟩

lemma eq_left_lim {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (b a : ℝ) (hba : b < a)
    (h : ∀ y ∈ Set.Ioo b a, F y = G y) : F a = G a := by
  have hcl : IsClosed {y | F y = G y} := isClosed_eq hF hG
  have h2 := hcl.closure_subset_iff.mpr (fun y hy => h y hy)
  rw [closure_Ioo (ne_of_lt hba)] at h2
  exact h2 ⟨hba.le, le_refl a⟩

lemma example_core (v vp vpp : ℝ → ℝ) (hv : ∀ x, HasDerivAt v (vp x) x)
    (hvp : ∀ x, HasDerivAt vp (vpp x) x) (hc : Continuous vpp)
    (hb : ∀ x, 1 ≤ v x ∧ v x ≤ 2)
    (hlo : ∀ x, v x < 2 → 4 - 3 * Real.exp (-x) ≤ v x - 3 * vp x - vpp x)
    (hhi : ∀ x, 1 < v x → v x - 3 * vp x - vpp x ≤ 4 - 3 * Real.exp (-x)) : False := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < Real.sqrt 13 := by
    rw [show (3:ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set r1 := (-3 + Real.sqrt 13) / 2 with hr1def
  set r2 := (-3 - Real.sqrt 13) / 2 with hr2def
  have hr1 : 0 < r1 := by rw [hr1def]; linarith
  have hr2 : r2 < 0 := by rw [hr2def]; linarith
  have hsum : r1 + r2 = -3 := by rw [hr1def, hr2def]; ring
  have hprod : r1 * r2 = -1 := by rw [hr1def, hr2def]; nlinarith
  set t0 := Real.log (3 / 2) with ht0def
  have ht0 : Real.exp (-t0) = 2 / 3 := by
    rw [Real.exp_neg, ht0def, Real.exp_log (by norm_num)]; norm_num
  have ht0pos : 0 < t0 := Real.log_pos (by norm_num)
  have elt : ∀ x, x < t0 → 2 / 3 < Real.exp (-x) := fun x hx => by
    rw [← ht0]; exact Real.exp_lt_exp.mpr (by linarith)
  have ege : ∀ x, t0 ≤ x → Real.exp (-x) ≤ 2 / 3 := fun x hx => by
    rw [← ht0]; exact Real.exp_le_exp.mpr (by linarith)
  have epos1 : ∀ x, 0 < x → Real.exp (-x) < 1 := fun x hx => by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have vcont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have vpcont : Continuous vp := continuous_iff_continuousAt.mpr fun x => (hvp x).continuousAt
  -- (a)
  have ha : ∀ x, 0 < x → 1 < v x := by
    intro x hx
    by_contra hle; push_neg at hle
    have hv1 : v x = 1 := le_antisymm hle (hb x).1
    obtain ⟨h1, h2⟩ := min_deriv hv hvp hc x (fun y => by rw [hv1]; exact (hb y).1)
    have := hlo x (by linarith)
    have := epos1 x hx
    rw [h1, hv1] at *; linarith
  -- (b)
  have hb2 : ∀ x, x < t0 → v x < 2 := by
    intro x hx
    by_contra hle; push_neg at hle
    have hv2 : v x = 2 := le_antisymm (hb x).2 hle
    obtain ⟨h1, h2⟩ := max_deriv hv hvp hc x (fun y => by rw [hv2]; exact (hb y).2)
    have := hhi x (by linarith)
    have := elt x hx
    rw [h1, hv2] at *; linarith
  have hmid : ∀ x, 0 < x → v x < 2 → v x - 3 * vp x - vpp x = 4 - 3 * Real.exp (-x) :=
    fun x hx h => le_antisymm (hhi x (ha x hx)) (hlo x h)
  -- (d)
  have hQ : ∀ x, t0 ≤ x → 2 ≤ v x - 3 * vp x - vpp x := by
    intro x hx
    rcases lt_or_eq_of_le (hb x).2 with h | h
    · rw [hmid x (by linarith) h]; linarith [ege x hx]
    · obtain ⟨h1, h2⟩ := max_deriv hv hvp hc x (fun y => by rw [h]; exact (hb y).2)
      rw [h1, h]; linarith
  -- Z
  set Z : ℝ → ℝ := fun x => (-vp x - r2 * (2 - v x)) * Real.exp (-r1 * x) with hZdef
  have hZ : ∀ x, HasDerivAt Z ((v x - 3 * vp x - vpp x - 2) * Real.exp (-r1 * x)) x := by
    intro x
    have := (((hvp x).neg.sub (((hasDerivAt_const x (2:ℝ)).sub (hv x)).const_mul r2))).mul
      (hasDerivAt_expmul (-r1) x)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    linear_combination (Real.exp (-r1 * x) * vp x) * hsum + (Real.exp (-r1 * x) * (2 - v x)) * hprod
  set Y : ℝ → ℝ := fun x => (2 - v x) * Real.exp (-r2 * x) with hYdef
  have hY : ∀ x, HasDerivAt Y ((-vp x - r2 * (2 - v x)) * Real.exp (-r2 * x)) x := by
    intro x
    have := ((hasDerivAt_const x (2:ℝ)).sub (hv x)).mul (hasDerivAt_expmul (-r2) x)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have hZmono : ∀ a b, t0 ≤ a → a ≤ b → Z a ≤ Z b := fun a b ha hab =>
    le_of_hasDeriv_nonneg hab hZ (fun x hx =>
      mul_nonneg (by linarith [hQ x (by linarith [hx.1])]) (Real.exp_pos _).le)
  have hzZ : ∀ t, (-vp t - r2 * (2 - v t)) = Z t * Real.exp (r1 * t) := by
    intro t
    simp only [hZdef]
    rw [mul_assoc, ← Real.exp_add]; ring_nf; simp; ring
  -- (e)
  have hZle : ∀ t, t0 ≤ t → Z t ≤ 0 := by
    intro t1 ht1
    by_contra hpos; push_neg at hpos
    set ε := Z t1
    set c0 := 1 - r2
    have hc0 : 0 < c0 := by linarith
    set T := max t1 (c0 / (ε * r1))
    have hT1 : t1 ≤ T := le_max_left _ _
    have hT2 : c0 / (ε * r1) ≤ T := le_max_right _ _
    have hεr : 0 < ε * r1 := mul_pos hpos hr1
    have hT3 : c0 ≤ ε * r1 * T := by
      rw [div_le_iff₀ hεr] at hT2; linarith
    have hzbig : ∀ t, T ≤ t → c0 ≤ -vp t - r2 * (2 - v t) := by
      intro t ht
      rw [hzZ t]
      have h1 : ε ≤ Z t := hZmono t1 t ht1 (by linarith)
      have h2 : 1 + r1 * t ≤ Real.exp (r1 * t) := by linarith [Real.add_one_le_exp (r1 * t)]
      have h3 : 0 < Real.exp (r1 * t) := Real.exp_pos _
      have h4 : c0 ≤ ε * (1 + r1 * t) := by nlinarith
      nlinarith
    have := le_of_hasDeriv_nonneg (F := fun t => (2 - v t) - t) (F' := fun t => -vp t - 1)
      (a := T) (b := T + 3) (by linarith)
      (fun x => ((hasDerivAt_const x (2:ℝ)).sub (hv x)).sub (hasDerivAt_id x) |>.congr_deriv
        (by ring))
      (by
        intro x hx
        have := hzbig x hx.1.le
        have hb' := hb x
        nlinarith)
    linarith [hb T, hb (T + 3)]
  have Mcont : Continuous fun y => v y - 3 * vp y - vpp y :=
    (vcont.sub (continuous_const.mul vpcont)).sub hc
  by_cases hex : ∃ x, t0 ≤ x ∧ v x = 2
  · set S := {x | t0 ≤ x ∧ v x = 2} with hSdef
    have hSne : S.Nonempty := hex
    have hSbdd : BddBelow S := ⟨t0, fun x hx => hx.1⟩
    have hScl : IsClosed S :=
      (isClosed_le continuous_const continuous_id).inter (isClosed_eq vcont continuous_const)
    set x' := sInf S with hx'def
    have hx'S : x' ∈ S := hScl.csInf_mem hSne hSbdd
    have hlt : ∀ y, t0 ≤ y → y < x' → v y < 2 := by
      intro y hy hyx
      rcases lt_or_eq_of_le (hb y).2 with h | h
      · exact h
      · exfalso; have := csInf_le hSbdd (show y ∈ S from ⟨hy, h⟩); linarith
    obtain ⟨hvp0, -⟩ := max_deriv hv hvp hc x' (fun y => by rw [hx'S.2]; exact (hb y).2)
    have hZx' : Z x' = 0 := by simp only [hZdef]; rw [hvp0, hx'S.2]; ring
    have hZzero : ∀ y, x' < y → Z y = 0 := fun y hy =>
      le_antisymm (hZle y (by linarith [hx'S.1]))
        (by rw [← hZx']; exact hZmono x' y hx'S.1 hy.le)
    have hQzero : ∀ y, x' < y → v y - 3 * vp y - vpp y = 2 := by
      intro y hy
      have hev : Z =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hy] with u hu using hZzero u hu
      have h0 : HasDerivAt Z 0 y := (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
      have := (hZ y).unique h0
      have hne := Real.exp_pos (-r1 * y)
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hMx' : v x' - 3 * vp x' - vpp x' = 2 := eq_right_lim Mcont x' 2 hQzero
    have hx't0 : x' = t0 := by
      by_contra hne
      have hgt : t0 < x' := lt_of_le_of_ne hx'S.1 (Ne.symm hne)
      have := eq_left_lim (G := fun y => 4 - 3 * Real.exp (-y)) Mcont (by fun_prop)
        t0 x' hgt (fun y hy => hmid y (by linarith [hy.1]) (hlt y hy.1.le hy.2))
      have h2 : Real.exp (-x') < 2 / 3 := by
        rw [← ht0]; exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hvt0 : v t0 = 2 := hx't0 ▸ hx'S.2
    have hZt0 : Z t0 = 0 := hx't0 ▸ hZx'
    have hzpos : ∀ x ∈ Set.Ioo (t0 / 2) t0, 0 < -vp x - r2 * (2 - v x) := by
      intro x hx
      have hlt2 : Z t0 < Z x := by
        have := lt_of_hasDeriv_pos (F := fun y => - Z y)
          (F' := fun y => -((v y - 3 * vp y - vpp y - 2) * Real.exp (-r1 * y))) hx.2
          (fun y => (hZ y).neg) (by
            intro y hy
            have h1 := hmid y (by linarith [hx.1, hy.1]) (hb2 y hy.2)
            have h2 := elt y hy.2
            have h3 := Real.exp_pos (-r1 * y)
            rw [h1]; nlinarith)
        linarith
      rw [hzZ x]; rw [hZt0] at hlt2; exact mul_pos hlt2 (Real.exp_pos _)
    have := lt_of_hasDeriv_pos (F := Y) (half_lt_self ht0pos) hY
      (fun x hx => mul_pos (hzpos x hx) (Real.exp_pos _))
    simp only [hYdef, hvt0] at this
    have := (hb (t0 / 2)).2
    have := Real.exp_pos (-r2 * (t0 / 2))
    nlinarith
  · push_neg at hex
    have t0le2 : t0 < 2 := by
      have := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 3 / 2 by norm_num) (by norm_num)
      linarith
    have hQ2 : ∀ x, 2 ≤ x → 1 ≤ v x - 3 * vp x - vpp x - 2 := by
      intro x hx
      have hv2 : v x < 2 := lt_of_le_of_ne (hb x).2 (hex x (by linarith))
      rw [hmid x (by linarith) hv2]
      have : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-x)]
    have hcpos : 0 < 1 / (2 * r1) := by positivity
    set c := 1 / (2 * r1) with hcdef
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-1)]
    have hzneg : ∀ t, 2 ≤ t → -vp t - r2 * (2 - v t) ≤ -c := by
      intro t ht
      set S := t + 1 / r1 with hSdef
      have hS : t ≤ S := by have : 0 < 1 / r1 := by positivity
                            linarith
      have hmon := le_of_hasDeriv_nonneg (F := fun y => Z y + Real.exp (-r1 * y) / r1)
        (F' := fun y => (v y - 3 * vp y - vpp y - 2 - 1) * Real.exp (-r1 * y)) hS
        (fun y => ((hZ y).add ((hasDerivAt_expmul (-r1) y).div_const r1)).congr_deriv
          (by field_simp; ring))
        (fun y hy => mul_nonneg (by linarith [hQ2 y (by linarith [hy.1])]) (Real.exp_pos _).le)
      have hZS := hZle S (by linarith)
      rw [hzZ t]
      set E := Real.exp (r1 * t)
      have hEpos : 0 < E := Real.exp_pos _
      have hE1 : Real.exp (-r1 * S) * E = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; rw [hSdef]; field_simp; ring
      have hE2 : Real.exp (-r1 * t) * E = 1 := by rw [← Real.exp_add]; simp
      have key : (Z t + Real.exp (-r1 * t) / r1) * E ≤ (Real.exp (-r1 * S) / r1) * E :=
        mul_le_mul_of_nonneg_right (by linarith) hEpos.le
      have k1 : (Z t + Real.exp (-r1 * t) / r1) * E = Z t * E + 1 / r1 := by
        rw [add_mul, div_mul_eq_mul_div, hE2]
      have k2 : (Real.exp (-r1 * S) / r1) * E = Real.exp (-1) / r1 := by
        rw [div_mul_eq_mul_div, hE1]
      rw [k1, k2] at key
      have k3 : Real.exp (-1) / r1 ≤ (1 / 2) / r1 := div_le_div_of_nonneg_right he1 hr1.le
      have k4 : (1 / 2) / r1 - 1 / r1 = -c := by rw [hcdef]; field_simp; ring
      linarith
    set T := 2 + 2 / c with hTdef
    have hT : 2 ≤ T := by have : 0 < 2 / c := by positivity
                          linarith
    have := le_of_hasDeriv_nonneg (F := fun t => -((2 - v t) + c * t)) (F' := fun t => vp t - c)
      hT
      (fun x => (((hasDerivAt_const x (2:ℝ)).sub (hv x)).add
        ((hasDerivAt_id x).const_mul c)).neg.congr_deriv (by simp; ring))
      (by
        intro x hx
        have h1 := hzneg x hx.1.le
        have h2 := hb x
        nlinarith)
    have hcT : c * T = 2 * c + 2 := by rw [hTdef]; field_simp
    linarith [hb T, hb 2]

lemma min_eq_zero_facts {a b : ℝ} (h : min a b = 0) : 0 ≤ a ∧ 0 ≤ b ∧ (0 < b → a = 0) ∧ (0 < a → b = 0) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h
    exact ⟨h.ge, by linarith, fun _ => h, fun h' => by linarith⟩
  · rw [min_eq_right hab] at h
    exact ⟨by linarith, h.ge, fun h' => by linarith, fun _ => h⟩

lemma example_noSol : ¬ ∃ f₁ f₂, Solution exampleParameters (fun _ => 3 / 2) (fun x => 2 * Real.exp x) f₁ f₂ := by
  rintro ⟨f1, f2, hf1, hf2, hsol⟩
  have hdiff : diffusion exampleParameters = 1 := by
    simp [diffusion, exampleParameters]
  have hdrift : drift exampleParameters = 1 := by
    rw [drift, hdiff]; simp [exampleParameters]; norm_num
  have hdisc : discount exampleParameters = 3 := by
    simp [discount, exampleParameters]; norm_num
  obtain ⟨d1, dd1, -, -, c1⟩ := c2_facts hf1
  obtain ⟨d2, dd2, -, -, c2⟩ := c2_facts hf2
  set w : ℝ → ℝ := fun x => f2 x - f1 x
  set w' : ℝ → ℝ := fun x => deriv f2 x - deriv f1 x
  set w'' : ℝ → ℝ := fun x => deriv (deriv f2) x - deriv (deriv f1) x
  have hw : ∀ x, HasDerivAt w (w' x) x := fun x => (d2 x).sub (d1 x)
  have hw' : ∀ x, HasDerivAt w' (w'' x) x := fun x => (dd2 x).sub (dd1 x)
  have hEE : ∀ x, Real.exp (-1 * x) * Real.exp x = 1 := fun x => by
    rw [← Real.exp_add]; simp
  have hEm : ∀ x, Real.exp (-1 * x) = Real.exp (-x) := fun x => by ring_nf
  -- conditions
  have hcond : ∀ x, 0 ≤ 2 * Real.exp x - w x ∧ 0 ≤ w x - Real.exp x ∧
      (0 < 2 * Real.exp x - w x → 4 * Real.exp x - 3 ≤ 3 * w x - w' x - w'' x) ∧
      (0 < w x - Real.exp x → 3 * w x - w' x - w'' x ≤ 4 * Real.exp x - 3) := by
    intro x
    obtain ⟨h1, h2⟩ := hsol x
    simp only [residual, linOp, hdiff, hdrift, hdisc] at h1 h2
    simp only [exampleParameters] at h1 h2
    obtain ⟨a1, b1, c1', -⟩ := min_eq_zero_facts h1
    obtain ⟨a2, b2, c2', -⟩ := min_eq_zero_facts h2
    refine ⟨by simp only [w]; linarith, by simp only [w]; linarith, ?_, ?_⟩
    · intro hp
      have := c1' (by simp only [w] at hp; linarith)
      simp only [w, w', w'']; linarith
    · intro hp
      have := c2' (by simp only [w] at hp; linarith)
      simp only [w, w', w'']; linarith
  apply example_core (fun x => Real.exp (-1 * x) * w x)
    (fun x => Real.exp (-1 * x) * (w' x - w x))
    (fun x => Real.exp (-1 * x) * (w'' x - 2 * w' x + w x))
  · intro x
    exact ((hasDerivAt_expmul (-1) x).mul (hw x)).congr_deriv (by ring)
  · intro x
    exact ((hasDerivAt_expmul (-1) x).mul ((hw' x).sub (hw x))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  · have : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
    have : Continuous w' := continuous_iff_continuousAt.mpr fun x => (hw' x).continuousAt
    have : Continuous w'' := c2.sub c1
    fun_prop
  · intro x
    obtain ⟨h1, h2, -, -⟩ := hcond x
    have := hEE x
    have := Real.exp_pos (-1 * x)
    constructor <;> nlinarith
  · intro x hx
    obtain ⟨h1, h2, h3, -⟩ := hcond x
    have := hEE x
    have hp := Real.exp_pos (-1 * x)
    rw [← hEm]
    have hlt : 0 < 2 * Real.exp x - w x := by
      by_contra hc; push_neg at hc; nlinarith
    have := h3 hlt
    nlinarith
  · intro x hx
    obtain ⟨h1, h2, -, h4⟩ := hcond x
    have := hEE x
    have hp := Real.exp_pos (-1 * x)
    rw [← hEm]
    have hlt : 0 < w x - Real.exp x := by
      by_contra hc; push_neg at hc; nlinarith
    have := h4 hlt
    nlinarith

noncomputable def Jf (k : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (k * x) * ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t

lemma hasDerivAt_Jf (k : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (x : ℝ) :
    HasDerivAt (Jf k q) (k * Jf k q x + q x) x := by
  have hI := ((by fun_prop : Continuous fun t => Real.exp (-k * t) * q t).integral_hasStrictDerivAt
    0 x).hasDerivAt
  have := (hasDerivAt_expmul k x).mul hI
  refine this.congr_deriv ?_
  have h : Real.exp (k * x) * Real.exp (-k * x) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  simp only [Jf]
  linear_combination (q x) * h

lemma continuous_Jf (k : ℝ) {q : ℝ → ℝ} (hq : Continuous q) : Continuous (Jf k q) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Jf k hq x).continuousAt

lemma partSol (a b c r s Bp Bm : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (ha : a ≠ 0) (hrs : r ≠ s)
    (hr : a * r ^ 2 + b * r - c = 0) (hs : a * s ^ 2 + b * s - c = 0) :
    let F := fun x => Bp * Real.exp (r * x) + Bm * Real.exp (s * x) -
      (Jf r q x - Jf s q x) / (a * (r - s))
    ContDiff ℝ 2 F ∧ linOp a b c F = q := by
  intro F
  set F' := fun x => Bp * (r * Real.exp (r * x)) + Bm * (s * Real.exp (s * x)) -
      (r * Jf r q x - s * Jf s q x) / (a * (r - s)) with hF'
  set F'' := fun x => Bp * (r * (r * Real.exp (r * x))) + Bm * (s * (s * Real.exp (s * x))) -
      (r * (r * Jf r q x) - s * (s * Jf s q x) + (r - s) * q x) / (a * (r - s)) with hF''
  have h1 : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have := ((((hasDerivAt_expmul r x).const_mul Bp).add ((hasDerivAt_expmul s x).const_mul Bm)).sub
      (((hasDerivAt_Jf r hq x).sub (hasDerivAt_Jf s hq x)).div_const (a * (r - s))))
    refine this.congr_deriv ?_
    simp only [hF']; ring
  have h2 : ∀ x, HasDerivAt F' (F'' x) x := by
    intro x
    have := ((((hasDerivAt_expmul r x).const_mul r).const_mul Bp).add
      (((hasDerivAt_expmul s x).const_mul s).const_mul Bm)).sub
      ((((hasDerivAt_Jf r hq x).const_mul r).sub ((hasDerivAt_Jf s hq x).const_mul s)).div_const
        (a * (r - s)))
    refine this.congr_deriv ?_
    simp only [hF'']; ring
  have hc : Continuous F'' := by
    have := continuous_Jf r hq
    have := continuous_Jf s hq
    simp only [hF'']; fun_prop
  obtain ⟨hC, e1, e2⟩ := c2_of_hasDeriv h1 h2 hc
  refine ⟨hC, ?_⟩
  funext x
  show c * F x - b * deriv F x - a * deriv (deriv F) x = q x
  rw [e2, e1]
  simp only [hF', hF'', F]
  have hK : a * (r - s) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hrs)
  generalize Real.exp (r * x) = Er
  generalize Real.exp (s * x) = Es
  field_simp
  linear_combination (-(Bp * Er) * (a * (r - s)) + Jf r q x) * hr +
    (-(Bm * Es) * (a * (r - s)) - Jf s q x) * hs

lemma ode_unique (a b c r s : ℝ) (ha : a ≠ 0) (hrs : r ≠ s) (hsum : r + s = -b / a)
    (hprod : r * s = -c / a) (g g1 g2 : ℝ → ℝ) (h1 : ∀ x, HasDerivAt g (g1 x) x)
    (h2 : ∀ x, HasDerivAt g1 (g2 x) x) (h0 : ∀ x, c * g x - b * g1 x - a * g2 x = 0) :
    ∃ Bp Bm, ∀ x, g x = Bp * Real.exp (r * x) + Bm * Real.exp (s * x) := by
  have hg2 : ∀ x, g2 x - (r + s) * g1 x + r * s * g x = 0 := by
    intro x; rw [hsum, hprod]; field_simp; linear_combination -(h0 x)
  set Ψ := fun x => (g1 x - s * g x) * Real.exp (-r * x) with hΨ
  have hΨd : ∀ x, HasDerivAt Ψ 0 x := by
    intro x
    have := ((h2 x).sub ((h1 x).const_mul s)).mul (hasDerivAt_expmul (-r) x)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination (Real.exp (-r * x)) * hg2 x
  have hΨc : ∀ x, Ψ x = Ψ 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hΨd y).differentiableAt) (fun y => (hΨd y).deriv) x 0
  set u0 := Ψ 0
  have hu : ∀ x, g1 x - s * g x = u0 * Real.exp (r * x) := by
    intro x
    have h := hΨc x
    simp only [hΨ] at h
    have he : Real.exp (-r * x) * Real.exp (r * x) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    calc g1 x - s * g x = (g1 x - s * g x) * Real.exp (-r * x) * Real.exp (r * x) := by
          rw [mul_assoc, he, mul_one]
      _ = u0 * Real.exp (r * x) := by rw [h]
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  set Φ := fun x => g x * Real.exp (-s * x) - u0 / (r - s) * Real.exp ((r - s) * x) with hΦ
  have hΦd : ∀ x, HasDerivAt Φ 0 x := by
    intro x
    have := ((h1 x).mul (hasDerivAt_expmul (-s) x)).sub
      ((hasDerivAt_expmul (r - s) x).const_mul (u0 / (r - s)))
    refine this.congr_deriv ?_
    have he : Real.exp (r * x) * Real.exp (-s * x) = Real.exp ((r - s) * x) := by
      rw [← Real.exp_add]; ring_nf
    try simp only [Pi.sub_apply, Pi.mul_apply]
    have hd : u0 / (r - s) * (r - s) = u0 := div_mul_cancel₀ _ hrs'
    linear_combination (Real.exp (-s * x)) * (hu x) + u0 * he - Real.exp ((r - s) * x) * hd
  refine ⟨u0 / (r - s), Φ 0, fun x => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun y => (hΦd y).differentiableAt) (fun y => (hΦd y).deriv) x 0
  simp only [hΦ] at h
  have he1 : Real.exp (-s * x) * Real.exp (s * x) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have he2 : Real.exp ((r - s) * x) * Real.exp (s * x) = Real.exp (r * x) := by
    rw [← Real.exp_add]; ring_nf
  have : g x = (g x * Real.exp (-s * x)) * Real.exp (s * x) := by rw [mul_assoc, he1, mul_one]
  rw [this]
  simp only [hΦ]
  linear_combination (Real.exp (s * x)) * h + (u0 / (r - s)) * he2


lemma roots_facts (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    rootMinus a b c < rootPlus a b c ∧
    a * rootPlus a b c ^ 2 + b * rootPlus a b c - c = 0 ∧
    a * rootMinus a b c ^ 2 + b * rootMinus a b c - c = 0 ∧
    rootPlus a b c + rootMinus a b c = -b / a ∧ rootPlus a b c * rootMinus a b c = -c / a := by
  have hD : 0 < b ^ 2 + 4 * a * c := by positivity
  have hS := Real.sqrt_pos.mpr hD
  have hS2 := Real.sq_sqrt hD.le
  unfold rootPlus rootMinus
  generalize Real.sqrt (b ^ 2 + 4 * a * c) = S at hS hS2 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply div_lt_div_of_pos_right _ (by linarith); linarith
  · field_simp; linear_combination hS2
  · field_simp; linear_combination hS2
  · field_simp; ring
  · field_simp; linear_combination -hS2

lemma Jf_conv (k : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (x : ℝ) :
    Jf k q x = ∫ t in (0 : ℝ)..x, q (x - t) * Real.exp (k * t) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u => q u * Real.exp (k * (x - u))) (a := 0) (b := x) x
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  rw [h, Jf, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  try simp only
  rw [show k * (x - t) = k * x + -k * t by ring, Real.exp_add]; ring

lemma cont_eq_Jf (a b c : ℝ) (q : ℝ → ℝ) (Bp Bm x : ℝ) :
    continuation a b c q Bp Bm x = Bp * Real.exp (rootPlus a b c * x) +
      Bm * Real.exp (rootMinus a b c * x) -
      (Jf (rootPlus a b c) q x - Jf (rootMinus a b c) q x) /
        (a * (rootPlus a b c - rootMinus a b c)) := rfl

lemma ode_iff (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (q : ℝ → ℝ) (hq : Continuous q)
    (f : ℝ → ℝ) : (ContDiff ℝ 2 f ∧ linOp a b c f = q) ↔
      ∃ Bp Bm, f = continuation a b c q Bp Bm := by
  obtain ⟨hlt, hr, hs, hsum, hprod⟩ := roots_facts a b c ha hc
  have hrs : rootPlus a b c ≠ rootMinus a b c := hlt.ne'
  constructor
  · rintro ⟨hf, hL⟩
    obtain ⟨hC0, hL0⟩ := partSol a b c _ _ 0 0 q hq ha.ne' hrs hr hs
    set F0 := fun x => 0 * Real.exp (rootPlus a b c * x) + 0 * Real.exp (rootMinus a b c * x) -
      (Jf (rootPlus a b c) q x - Jf (rootMinus a b c) q x) /
        (a * (rootPlus a b c - rootMinus a b c)) with hF0
    obtain ⟨d1, dd1, -, -, -⟩ := c2_facts hf
    obtain ⟨e1, ee1, -, -, -⟩ := c2_facts hC0
    obtain ⟨Bp, Bm, hB⟩ := ode_unique a b c _ _ ha.ne' hrs hsum hprod (fun x => f x - F0 x)
      (fun x => deriv f x - deriv F0 x) (fun x => deriv (deriv f) x - deriv (deriv F0) x)
      (fun x => (d1 x).sub (e1 x)) (fun x => (dd1 x).sub (ee1 x)) (by
        intro x
        have h1 := congrFun hL x
        have h2 := congrFun hL0 x
        simp only [linOp] at h1 h2
        linear_combination h1 - h2)
    refine ⟨Bp, Bm, funext fun x => ?_⟩
    have := hB x
    rw [cont_eq_Jf]
    simp only [hF0] at this
    linarith
  · rintro ⟨Bp, Bm, rfl⟩
    exact partSol a b c _ _ Bp Bm q hq ha.ne' hrs hr hs

lemma restricted_cont {S : Set ℝ} {e : ℝ → ℝ} (he : Continuous e) (hS : AllowedRegion S e) :
    Continuous (restricted S e) := by
  classical
  obtain ⟨hpos, hopen, hcl⟩ := hS
  unfold restricted
  refine Continuous.if ?_ he continuous_const
  intro x hx
  simp only [Set.setOf_mem_eq] at hx
  have hxS : x ∉ S := by rw [hopen.frontier_eq] at hx; exact hx.2
  have hcl' : x ∈ closure S := frontier_subset_closure hx
  have h1 : 0 ≤ e x := by
    have : closure S ⊆ {y | 0 ≤ e y} :=
      closure_minimal (fun y hy => (hpos y hy).le) (isClosed_le continuous_const he)
    exact this hcl'
  have h2 : x ∈ S ∪ {y | e y ≤ 0} := hcl.closure_subset (closure_mono Set.subset_union_left hcl')
  rcases h2 with h | h
  · exact absurd h hxS
  · exact le_antisymm h h1

lemma linOp_add {a b c : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    linOp a b c (fun y => f y + g y) x = linOp a b c f x + linOp a b c g x := by
  obtain ⟨d1, dd1, -, -, -⟩ := c2_facts hf
  obtain ⟨e1, ee1, -, -, -⟩ := c2_facts hg
  have h1 : deriv (fun y => f y + g y) = fun y => deriv f y + deriv g y :=
    funext fun y => ((d1 y).add (e1 y)).deriv
  have h2 : deriv (fun y => deriv f y + deriv g y) = fun y => deriv (deriv f) y + deriv (deriv g) y :=
    funext fun y => ((dd1 y).add (ee1 y)).deriv
  simp only [linOp, h1, h2]; ring

lemma linOp_sub {a b c : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    linOp a b c (fun y => f y - g y) x = linOp a b c f x - linOp a b c g x := by
  obtain ⟨d1, dd1, -, -, -⟩ := c2_facts hf
  obtain ⟨e1, ee1, -, -, -⟩ := c2_facts hg
  have h1 : deriv (fun y => f y - g y) = fun y => deriv f y - deriv g y :=
    funext fun y => ((d1 y).sub (e1 y)).deriv
  have h2 : deriv (fun y => deriv f y - deriv g y) = fun y => deriv (deriv f) y - deriv (deriv g) y :=
    funext fun y => ((dd1 y).sub (ee1 y)).deriv
  simp only [linOp, h1, h2]; ring

lemma deriv_zero_on_open {h h' : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hz : ∀ x ∈ S, h x = 0) : ∀ x ∈ S, h' x = 0 := by
  intro x hx
  have hev : h =ᶠ[nhds x] fun _ => 0 := Filter.eventually_of_mem (hS.mem_nhds hx) hz
  exact (hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev)


lemma adm_pos {p : Parameters} (hp : Admissible p) : 0 < diffusion p ∧ 0 < discount p := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hp
  refine ⟨by unfold diffusion; positivity, by unfold discount; linarith⟩

lemma uE_cont (p : Parameters) {g1 g2 : ℝ → ℝ} (hg1 : Continuous g1) (hg2 : Continuous g2) :
    Continuous (upperExcess p g1 g2) := by unfold upperExcess upper; fun_prop

lemma lE_cont (p : Parameters) {g1 g2 : ℝ → ℝ} (hg1 : Continuous g1) (hg2 : Continuous g2) :
    Continuous (lowerExcess p g1 g2) := by unfold lowerExcess lower; fun_prop

lemma cert_to_sol (p : Parameters) (g1 g2 : ℝ → ℝ) (hp : Admissible p) (hg1 : Continuous g1)
    (hg2 : Continuous g2) (U L : Set ℝ) (A B C E : ℝ) (hcert : Certificate p g1 g2 U L A B) :
    Solution p g1 g2 (firstCandidate p g1 g2 U C E)
      (fun x => firstCandidate p g1 g2 U C E x + gapCandidate p g1 g2 U L A B x) := by
  obtain ⟨hU, hL, hpt⟩ := hcert
  obtain ⟨ha, hc0⟩ := adm_pos hp
  have hD12 := hp.2.2.2.2.2
  have huc := uE_cont p hg1 hg2
  have hlc := lE_cont p hg1 hg2
  have hr1 := restricted_cont huc hU
  have hr2 := restricted_cont hlc hL
  have hq1 : Continuous (forcing p g1 U (upperExcess p g1 g2)) := by unfold forcing; fun_prop
  have hq2 : Continuous (forcing p g2 L (lowerExcess p g1 g2)) := by unfold forcing; fun_prop
  have hqw : Continuous (fun x => forcing p g2 L (lowerExcess p g1 g2) x -
      forcing p g1 U (upperExcess p g1 g2) x) := by fun_prop
  obtain ⟨hf1, hL1⟩ := (ode_iff _ _ _ ha hc0 _ hq1 (firstCandidate p g1 g2 U C E)).mpr ⟨C, E, rfl⟩
  obtain ⟨hw, hLw⟩ := (ode_iff _ _ _ ha hc0 _ hqw (gapCandidate p g1 g2 U L A B)).mpr ⟨A, B, rfl⟩
  refine ⟨hf1, by exact hf1.add hw, fun x => ?_⟩
  have r1 : residual p g1 (firstCandidate p g1 g2 U C E) x = restricted U (upperExcess p g1 g2) x := by
    unfold residual; rw [hL1]; unfold forcing; ring
  have r2 : residual p g2 (fun x => firstCandidate p g1 g2 U C E x + gapCandidate p g1 g2 U L A B x) x
      = restricted L (lowerExcess p g1 g2) x := by
    unfold residual; rw [linOp_add hf1 hw, hL1, hLw]; unfold forcing; ring
  obtain ⟨b1, b2, iU, iL⟩ := hpt x
  rw [r1, r2]
  have hE := mul_pos (Real.exp_pos x) (sub_pos.mpr hD12)
  unfold lower at b1 iL
  unfold upper at b2 iU
  constructor
  · by_cases hx : x ∈ U
    · rw [restricted, if_pos hx]
      have := hU.1 x hx
      have e : firstCandidate p g1 g2 U C E x - (firstCandidate p g1 g2 U C E x +
        gapCandidate p g1 g2 U L A B x) + Real.exp x * p.D1 = 0 := by linarith [iU hx]
      rw [e]; exact min_eq_right this.le
    · rw [restricted, if_neg hx]; exact min_eq_left (by linarith)
  · by_cases hx : x ∈ L
    · rw [restricted, if_pos hx]
      have := hL.1 x hx
      have e : firstCandidate p g1 g2 U C E x + gapCandidate p g1 g2 U L A B x -
        firstCandidate p g1 g2 U C E x - Real.exp x * p.D2 = 0 := by linarith [iL hx]
      rw [e]; exact min_eq_right this.le
    · rw [restricted, if_neg hx]; exact min_eq_left (by linarith)

lemma sol_to_cert (p : Parameters) (g1 g2 : ℝ → ℝ) (hp : Admissible p) (hg1 : Continuous g1)
    (hg2 : Continuous g2) (f1 f2 : ℝ → ℝ) (hs : Solution p g1 g2 f1 f2) :
    ∃ U L A B C E, Certificate p g1 g2 U L A B ∧ f1 = firstCandidate p g1 g2 U C E ∧
      f2 = fun x => f1 x + gapCandidate p g1 g2 U L A B x := by
  obtain ⟨hf1, hf2, hm⟩ := hs
  obtain ⟨ha, hc0⟩ := adm_pos hp
  have hD12 := hp.2.2.2.2.2
  have huc := uE_cont p hg1 hg2
  have hlc := lE_cont p hg1 hg2
  obtain ⟨d1, dd1, c1, c1', c1''⟩ := c2_facts hf1
  obtain ⟨d2, dd2, c2, c2', c2''⟩ := c2_facts hf2
  have hR1c : Continuous (residual p g1 f1) := by unfold residual linOp; fun_prop
  have hR2c : Continuous (residual p g2 f2) := by unfold residual linOp; fun_prop
  have hR1nn : ∀ x, 0 ≤ residual p g1 f1 x := fun x => (min_eq_zero_facts (hm x).1).1
  have hR2nn : ∀ x, 0 ≤ residual p g2 f2 x := fun x => (min_eq_zero_facts (hm x).2).1
  have hv1 : ∀ x, 0 ≤ f1 x - f2 x + Real.exp x * p.D1 := fun x => (min_eq_zero_facts (hm x).1).2.1
  have hv2 : ∀ x, 0 ≤ f2 x - f1 x - Real.exp x * p.D2 := fun x => (min_eq_zero_facts (hm x).2).2.1
  have hU1 : ∀ x, 0 < residual p g1 f1 x → f1 x - f2 x + Real.exp x * p.D1 = 0 :=
    fun x => (min_eq_zero_facts (hm x).1).2.2.2
  have hL1 : ∀ x, 0 < residual p g2 f2 x → f2 x - f1 x - Real.exp x * p.D2 = 0 :=
    fun x => (min_eq_zero_facts (hm x).2).2.2.2
  set U := {x | 0 < residual p g1 f1 x} with hUdef
  set L := {x | 0 < residual p g2 f2 x} with hLdef
  have hUo : IsOpen U := isOpen_lt continuous_const hR1c
  have hLo : IsOpen L := isOpen_lt continuous_const hR2c
  have hU' := deriv_zero_on_open hUo (h := fun x => f1 x - f2 x + Real.exp x * p.D1)
    (h' := fun x => deriv f1 x - deriv f2 x + Real.exp x * p.D1)
    (fun x => ((d1 x).sub (d2 x)).add ((Real.hasDerivAt_exp x).mul_const _)) (fun x hx => hU1 x hx)
  have hU'' := deriv_zero_on_open hUo (h := fun x => deriv f1 x - deriv f2 x + Real.exp x * p.D1)
    (h' := fun x => deriv (deriv f1) x - deriv (deriv f2) x + Real.exp x * p.D1)
    (fun x => ((dd1 x).sub (dd2 x)).add ((Real.hasDerivAt_exp x).mul_const _)) hU'
  have hL' := deriv_zero_on_open hLo (h := fun x => f2 x - f1 x - Real.exp x * p.D2)
    (h' := fun x => deriv f2 x - deriv f1 x - Real.exp x * p.D2)
    (fun x => ((d2 x).sub (d1 x)).sub ((Real.hasDerivAt_exp x).mul_const _)) (fun x hx => hL1 x hx)
  have hL'' := deriv_zero_on_open hLo (h := fun x => deriv f2 x - deriv f1 x - Real.exp x * p.D2)
    (h' := fun x => deriv (deriv f2) x - deriv (deriv f1) x - Real.exp x * p.D2)
    (fun x => ((dd2 x).sub (dd1 x)).sub ((Real.hasDerivAt_exp x).mul_const _)) hL'
  have keyU : ∀ x ∈ U, residual p g1 f1 x = upperExcess p g1 g2 x := by
    intro x hx
    have e0 := hU1 x hx
    have e1 := hU' x hx
    have e2 := hU'' x hx
    have hE := mul_pos (Real.exp_pos x) (sub_pos.mpr hD12)
    have r2 : residual p g2 f2 x = 0 := (min_eq_zero_facts (hm x).2).2.2.1 (by linarith)
    simp only [residual, linOp, upperExcess, upper, discount, drift] at r2 ⊢
    try simp only at e1 e2
    linear_combination r2 + (p.rho + p.lambda) * e0 - (p.mu - diffusion p) * e1 -
      diffusion p * e2
  have keyL : ∀ x ∈ L, residual p g2 f2 x = lowerExcess p g1 g2 x := by
    intro x hx
    have e0 := hL1 x hx
    have e1 := hL' x hx
    have e2 := hL'' x hx
    have hE := mul_pos (Real.exp_pos x) (sub_pos.mpr hD12)
    have r1 : residual p g1 f1 x = 0 := (min_eq_zero_facts (hm x).1).2.2.1 (by linarith)
    simp only [residual, linOp, lowerExcess, lower, discount, drift] at r1 ⊢
    try simp only at e1 e2
    linear_combination r1 + (p.rho + p.lambda) * e0 - (p.mu - diffusion p) * e1 -
      diffusion p * e2
  have hAU : AllowedRegion U (upperExcess p g1 g2) := by
    refine ⟨fun x hx => by rw [← keyU x hx]; exact hx, hUo, ?_⟩
    have : U ∪ {x | upperExcess p g1 g2 x ≤ 0} =
        {x | upperExcess p g1 g2 x ≤ 0} ∪ {x | upperExcess p g1 g2 x = residual p g1 f1 x} := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, hUdef]
      constructor
      · rintro (h | h)
        · right; exact (keyU x h).symm
        · left; exact h
      · rintro (h | h)
        · right; exact h
        · by_cases h' : 0 < residual p g1 f1 x
          · left; exact h'
          · right; have := hR1nn x; rw [h]; linarith
    rw [this]; exact (isClosed_le huc continuous_const).union (isClosed_eq huc hR1c)
  have hAL : AllowedRegion L (lowerExcess p g1 g2) := by
    refine ⟨fun x hx => by rw [← keyL x hx]; exact hx, hLo, ?_⟩
    have : L ∪ {x | lowerExcess p g1 g2 x ≤ 0} =
        {x | lowerExcess p g1 g2 x ≤ 0} ∪ {x | lowerExcess p g1 g2 x = residual p g2 f2 x} := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, hLdef]
      constructor
      · rintro (h | h)
        · right; exact (keyL x h).symm
        · left; exact h
      · rintro (h | h)
        · right; exact h
        · by_cases h' : 0 < residual p g2 f2 x
          · left; exact h'
          · right; have := hR2nn x; rw [h]; linarith
    rw [this]; exact (isClosed_le hlc continuous_const).union (isClosed_eq hlc hR2c)
  have hrU : ∀ x, restricted U (upperExcess p g1 g2) x = residual p g1 f1 x := by
    intro x
    by_cases hx : x ∈ U
    · rw [restricted, if_pos hx, keyU x hx]
    · rw [restricted, if_neg hx]
      have := hR1nn x
      simp only [hUdef, Set.mem_setOf_eq, not_lt] at hx
      linarith
  have hrL : ∀ x, restricted L (lowerExcess p g1 g2) x = residual p g2 f2 x := by
    intro x
    by_cases hx : x ∈ L
    · rw [restricted, if_pos hx, keyL x hx]
    · rw [restricted, if_neg hx]
      have := hR2nn x
      simp only [hLdef, Set.mem_setOf_eq, not_lt] at hx
      linarith
  have hr1 := restricted_cont huc hAU
  have hr2 := restricted_cont hlc hAL
  have hq1 : Continuous (forcing p g1 U (upperExcess p g1 g2)) := by unfold forcing; fun_prop
  have hq2 : Continuous (forcing p g2 L (lowerExcess p g1 g2)) := by unfold forcing; fun_prop
  have hqw : Continuous (fun x => forcing p g2 L (lowerExcess p g1 g2) x -
      forcing p g1 U (upperExcess p g1 g2) x) := by fun_prop
  obtain ⟨A, B, hAB⟩ := (ode_iff _ _ _ ha hc0 _ hqw (fun x => f2 x - f1 x)).mp
    ⟨hf2.sub hf1, funext fun x => by
      rw [linOp_sub hf2 hf1]; unfold forcing; rw [hrU, hrL]; unfold residual; ring⟩
  obtain ⟨C, E, hCE⟩ := (ode_iff _ _ _ ha hc0 _ hq1 f1).mp
    ⟨hf1, funext fun x => by unfold forcing; rw [hrU]; unfold residual; ring⟩
  refine ⟨U, L, A, B, C, E, ⟨hAU, hAL, fun x => ?_⟩, hCE, ?_⟩
  · have hw : gapCandidate p g1 g2 U L A B x = f2 x - f1 x := (congrFun hAB x).symm
    dsimp only
    rw [hw]
    unfold upper lower
    refine ⟨by linarith [hv2 x], by linarith [hv1 x], fun hx => by linarith [hU1 x hx],
      fun hx => by linarith [hL1 x hx]⟩
  · funext x
    have hw : gapCandidate p g1 g2 U L A B x = f2 x - f1 x := (congrFun hAB x).symm
    rw [hw]; ring

end OMA.S_mo_70379

theorem OMA.solution : type_of% @OMA.S_mo_70379.main := by
  open OMA.S_mo_70379 in
  refine ⟨?_, ?_, ?_⟩
  · intro a b c ha hc r s
    obtain ⟨hlt, hr, hs, -, -⟩ := roots_facts a b c ha hc
    refine ⟨hlt, hr, hs, fun q hq => ⟨fun Bp Bm x => ?_, fun f => ode_iff a b c ha hc q hq f⟩⟩
    rw [cont_eq_Jf, Jf_conv _ hq, Jf_conv _ hq, ← intervalIntegral.integral_sub]
    · congr 2
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    · exact (by fun_prop : Continuous fun t => q (x - t) * Real.exp (rootPlus a b c * t)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t => q (x - t) * Real.exp (rootMinus a b c * t)).intervalIntegrable _ _
  · intro p g1 g2 hp hg
    have hg1 : Continuous g1 := hg.1.continuous
    have hg2 : Continuous g2 := hg.2.1.continuous
    have hiff : ∀ f₁ f₂, Solution p g1 g2 f₁ f₂ ↔
        ∃ U L A B C E, Certificate p g1 g2 U L A B ∧
          f₁ = firstCandidate p g1 g2 U C E ∧
          f₂ = fun x => f₁ x + gapCandidate p g1 g2 U L A B x := by
      intro f₁ f₂
      constructor
      · exact sol_to_cert p g1 g2 hp hg1 hg2 f₁ f₂
      · rintro ⟨U, L, A, B, C, E, hc, rfl, rfl⟩
        exact cert_to_sol p g1 g2 hp hg1 hg2 U L A B C E hc
    refine ⟨⟨?_, ?_⟩, hiff⟩
    · rintro ⟨f₁, f₂, hs⟩
      obtain ⟨U, L, A, B, -, -, hc, -⟩ := (hiff f₁ f₂).mp hs
      exact ⟨U, L, A, B, hc⟩
    · rintro ⟨U, L, A, B, hc⟩
      exact ⟨_, _, cert_to_sol p g1 g2 hp hg1 hg2 U L A B 0 0 hc⟩
  · refine ⟨?_, ?_, example_noSol⟩
    · refine ⟨by simp [exampleParameters], by simp [exampleParameters],
        by simp [exampleParameters], by simp [exampleParameters],
        by simp [exampleParameters], by simp [exampleParameters]⟩
    · refine ⟨contDiff_const, contDiff_const.mul Real.contDiff_exp, 3 / 2, 2, by norm_num,
        by norm_num, fun x => ⟨⟨by norm_num, le_refl _⟩, ⟨by positivity, by rw [mul_comm]⟩⟩⟩
