import OMAStatements.S_mo_390230

open OMA.S_mo_390230
open MeasureTheory Set Filter Metric
open scoped Topology

namespace OMA.P_mo_390230

variable {n : ℕ} {f h F H : Point n → ℝ} {g : ℝ → ℝ}

theorem layer (hr : Rearrangement f F) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ x, ENNReal.ofReal (F x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall hr.2.2.1) hr.1.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall hr.2.2.2.1) hr.2.1.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hr.2.2.2.2.2 t ht

theorem int_transfer (hr : Rearrangement f F) (hi : Integrable f) : Integrable F := by
  rw [← lintegral_ofReal_ne_top_iff_integrable hr.2.1.aestronglyMeasurable
    (Filter.Eventually.of_forall hr.2.2.2.1), ← layer hr]
  exact (lintegral_ofReal_ne_top_iff_integrable hr.1.aestronglyMeasurable
    (Filter.Eventually.of_forall hr.2.2.1)).2 hi

theorem int_eq (hr : Rearrangement f F) :
    (∫ x, f x) = ∫ x, F x := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hr.2.2.1) hr.1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hr.2.2.2.1) hr.2.1.aestronglyMeasurable, layer hr]

theorem slice_mass [Nontrivial (Point n)] (fm : Measurable f) (fn : ∀ x, 0 ≤ f x)
    (hn : ∀ x, 0 ≤ h x) (hz : ¬ h =ᵐ[volume] 0)
    (ga : StrictAntiOn g (Ioi 0)) (R : ℝ) (Rp : 0 < R) (Rn : g R < 0)
    (hs : ∀ᵐ y ∂volume, Integrable (fun x => f x * h y * g ‖x-y‖)) :
    Integrable f := by
  have pick (x : Point n) (r : ℝ) :
      ∃ y, 0 < h y ∧ Integrable (fun x => f x * h y * g ‖x-y‖) ∧ ‖x-y‖ ≠ r ∧ 0 < ‖x-y‖ := by
    have ha : ∀ᵐ y ∂volume, ‖x-y‖ ≠ r := by
      rw [ae_iff]
      rw [show {y : Point n | ¬ ‖x-y‖ ≠ r} = sphere x r from by
        ext y; simp [Metric.mem_sphere, dist_eq_norm, norm_sub_rev]]
      exact Measure.addHaar_sphere (volume : Measure (Point n)) x r
    by_contra! he
    apply hz
    filter_upwards [hs, ha, volume.ae_ne x] with y hy hne hxy
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    exact le_antisymm (le_of_not_gt fun ht => (not_le.mpr hp) (he y ht hy hne)) (hn y)
  have dom (y : Point n) (hy : 0 < h y)
      (hi : Integrable (fun x => f x * h y * g ‖x-y‖))
      (s : Set (Point n)) (sm : MeasurableSet s) (c : ℝ) (cp : 0 < c)
      (hb : ∀ x ∈ s, c ≤ |g ‖x-y‖|) : IntegrableOn f s := by
    apply (hi.norm.div_const (h y * c)).restrict.mono' fm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem sm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (fn x)]
    apply (le_div_iff₀ (mul_pos hy cp)).2
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fn x), abs_of_pos hy]
    nlinarith [mul_le_mul_of_nonneg_left (hb x hx) (mul_nonneg (fn x) hy.le)]
  have loc : LocallyIntegrable f := by
    intro x
    obtain ⟨y, hy, iy, dy, py⟩ := pick x 0
    obtain ⟨z, hz', iz, dz, pz⟩ := pick x ‖x-y‖
    have helper (u v : Point n) (hu : 0 < h u) (hv : 0 < h v)
        (iu : Integrable (fun x => f x * h u * g ‖x-u‖))
        (iv : Integrable (fun x => f x * h v * g ‖x-v‖))
        (hd : ‖x-u‖ < ‖x-v‖) (hp : 0 < ‖x-u‖) :
        IntegrableAtFilter f (𝓝 x) volume := by
      let a := (2 * ‖x-u‖ + ‖x-v‖) / 3
      let b := (‖x-u‖ + 2 * ‖x-v‖) / 3
      have hab : a < b := by dsimp [a,b]; linarith
      have ap : 0 < a := by dsimp [a]; linarith
      have bp : 0 < b := ap.trans hab
      have ha : ‖x-u‖ < a := by dsimp [a]; linarith
      have hb : b < ‖x-v‖ := by dsimp [b]; linarith
      by_cases ga' : 0 < g a
      · let s := {w : Point n | 0 < ‖w-u‖ ∧ ‖w-u‖ < a}
        have cu : Continuous (fun w : Point n => ‖w-u‖) := by fun_prop
        have so : IsOpen s := by
          change IsOpen ({w : Point n | 0 < ‖w-u‖} ∩ {w : Point n | ‖w-u‖ < a})
          exact (isOpen_lt continuous_const cu).inter (isOpen_lt cu continuous_const)
        refine ⟨s, so.mem_nhds ⟨hp,ha⟩, dom u hu iu s so.measurableSet (g a) ga' ?_⟩
        intro w hw
        exact (ga hw.1 ap hw.2).le.trans (le_abs_self _)
      · have gn : g b < 0 := (ga ap bp hab).trans_le (le_of_not_gt ga')
        let s := {w : Point n | b < ‖w-v‖}
        have so : IsOpen s := isOpen_lt continuous_const (by fun_prop)
        refine ⟨s, so.mem_nhds hb, dom v hv iv s so.measurableSet (-g b) (neg_pos.mpr gn) ?_⟩
        intro w hw
        exact (neg_le_neg (ga bp (bp.trans hw) hw).le).trans (neg_le_abs _)
    rcases lt_or_gt_of_ne dz with hd | hd
    · exact helper z y hz' hy iz iy hd pz
    · exact helper y z hy hz' iy iz hd py
  obtain ⟨y, hy, iy, _⟩ := pick 0 0
  let s := closedBall y R
  have hi := loc.integrableOn_isCompact (isCompact_closedBall y R)
  have ht : IntegrableOn f sᶜ := by
    apply dom y hy iy _ measurableSet_closedBall.compl (-g R) (neg_pos.mpr Rn)
    intro x hx
    have hd : R < ‖x-y‖ := by simpa [s, mem_closedBall, dist_eq_norm] using hx
    exact (neg_le_neg (ga Rp (Rp.trans hd) hd).le).trans (neg_le_abs _)
  simpa [s] using hi.union ht

theorem signed_le (rf : Rearrangement f F) (rh : Rearrangement h H)
    (riesz : NonnegativeRiesz f h F H)
    (mass : Integrable (fun z : Point n × Point n => f z.1 * h z.2))
    (mass' : Integrable (fun z : Point n × Point n => F z.1 * H z.2))
    (gm : Measurable g) (ga : AntitoneOn g (Ioi 0))
    (gi : Integrable (interaction f h g)) (gi' : Integrable (interaction F H g)) :
    energy f h g ≤ energy F H g := by
  let k (j : ℕ) (r : ℝ) := max (g r) (-(j:ℝ))
  have aux {u v : Point n → ℝ} (um : Measurable u) (vm : Measurable v)
      (i : Integrable (interaction u v g)) :
      (∀ j, Integrable (interaction u v (k j))) ∧
        Tendsto (fun j => energy u v (k j)) atTop (𝓝 (energy u v g)) := by
    have eq (j : ℕ) (z : Point n × Point n) :
        interaction u v (k j) z = u z.1 * v z.2 * max (g ‖z.1-z.2‖) (-(j:ℝ)) := rfl
    have bd (j : ℕ) (z : Point n × Point n) :
        ‖interaction u v (k j) z‖ ≤ ‖interaction u v g z‖ := by
      simp only [interaction, k, Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [abs_le]
      constructor
      · exact (neg_abs_le _).trans (le_max_left _ _)
      · exact max_le (le_abs_self _) ((neg_nonpos.mpr (Nat.cast_nonneg j)).trans (abs_nonneg _))
    have ms (j : ℕ) : Measurable (interaction u v (k j)) := by
      unfold interaction k
      fun_prop
    refine ⟨fun j => i.norm.mono' (ms j).aestronglyMeasurable (.of_forall (bd j)), ?_⟩
    apply tendsto_integral_of_dominated_convergence _ (fun j => (ms j).aestronglyMeasurable) i.norm (fun j => .of_forall (bd j))
    apply Filter.Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_ge (-g ‖z.1-z.2‖)
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [eq, interaction, max_eq_left]
    exact neg_le.mpr (hN.trans (by exact_mod_cast hj))
  have ⟨i1,t1⟩ := aux rf.1 rh.1 gi
  have ⟨i2,t2⟩ := aux rf.2.1 rh.2.1 gi'
  apply le_of_tendsto_of_tendsto' t1 t2
  intro j
  let l (r : ℝ) := k j r + j
  have lm : Measurable l := by unfold l k; fun_prop
  have ln (r : ℝ) : 0 ≤ l r := by dsimp [l,k]; linarith [le_max_right (g r) (-(j:ℝ))]
  have la : AntitoneOn l (Ioi 0) := fun x hx y hy hxy =>
    add_le_add_left (max_le_max (ga hx hy hxy) le_rfl) _
  have eq {u v : Point n → ℝ} :
      interaction u v l = fun z => interaction u v (k j) z + (u z.1 * v z.2) * j := by
    funext z; unfold interaction l; ring
  have il := (i1 j).add (mass.mul_const (j:ℝ))
  have il' := (i2 j).add (mass'.mul_const (j:ℝ))
  have cmp := (riesz l lm ln la (by rwa [eq]) (by rwa [eq])).1
  unfold energy at cmp ⊢
  rw [eq, eq, integral_add (i1 j) (mass.mul_const _), integral_add (i2 j) (mass'.mul_const _),
    integral_mul_const, integral_mul_const, Measure.volume_eq_prod, integral_prod_mul, integral_prod_mul,
    int_eq rf, int_eq rh] at cmp
  rw [Measure.volume_eq_prod]
  linarith

end OMA.P_mo_390230

open OMA.P_mo_390230

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_390230.main := by
  intro n hn f h F H g rf rh nf nh riesz gm ga gi gi'
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nontrivial (Point n) := inferInstance
  have tr : CommonTranslate f h F H → energy f h g = energy F H g := by
    rintro ⟨a,fa,ha⟩
    have eq : interaction f h g =ᵐ[volume] fun z => interaction F H g (z - (a,a)) := by
      rw [Measure.volume_eq_prod]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp fa, Measure.quasiMeasurePreserving_snd.ae_eq_comp ha] with z hz hw
      change f z.1 = F (z.1-a) at hz
      change h z.2 = H (z.2-a) at hw
      simp [interaction, hz, hw, sub_sub_sub_cancel_right]
    unfold energy
    refine (integral_congr_ae eq).trans ?_
    rw [Measure.volume_eq_prod]
    exact integral_sub_right_eq_self _ _
  by_cases gp : ∀ r : ℝ, 0 < r → 0 ≤ g r
  · let k (r : ℝ) := max (g r) 0
    have ka : StrictAntiOn k (Ioi 0) := by
      intro x hx y hy hxy
      simp only [k, max_eq_left (gp _ hx), max_eq_left (gp _ hy)]
      exact ga hx hy hxy
    have ae : ∀ᵐ z : Point n × Point n ∂volume, 0 < ‖z.1-z.2‖ := by
      rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (by
        exact measurableSet_lt measurable_const (by fun_prop))]
      apply Filter.Eventually.of_forall
      intro x
      filter_upwards [volume.ae_ne x] with y hy
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have eq (u v : Point n → ℝ) : interaction u v g =ᵐ[volume] interaction u v k := by
      filter_upwards [ae] with z hz
      simp [interaction, k, max_eq_left (gp _ hz)]
    have cmp := riesz k (gm.max measurable_const) (fun _ => le_max_right _ _) ka.antitoneOn
      (gi.congr (eq f h)) (gi'.congr (eq F H))
    have ef : energy f h g = energy f h k := integral_congr_ae (eq f h)
    have eh : energy F H g = energy F H k := integral_congr_ae (eq F H)
    refine ⟨by simpa only [← ef, ← eh] using cmp.1, ?_⟩
    exact ⟨fun e => cmp.2 ka (ef.symm.trans (e.trans eh)), tr⟩
  · push_neg at gp
    obtain ⟨R,Rp,Rn⟩ := gp
    have fi := slice_mass rf.1 rf.2.2.1 rh.2.2.1 nh ga R Rp Rn (by
      have hi := gi
      rw [Measure.volume_eq_prod] at hi
      exact hi.prod_left_ae)
    have hi := slice_mass rh.1 rh.2.2.1 rf.2.2.1 nf ga R Rp Rn (by
      have hi := gi
      rw [Measure.volume_eq_prod] at hi
      filter_upwards [hi.prod_right_ae] with x hx
      simpa [interaction, mul_comm (h _) (f x), norm_sub_rev] using hx)
    have mass : Integrable (fun z : Point n × Point n => f z.1 * h z.2) := by
      rw [Measure.volume_eq_prod]
      exact fi.mul_prod hi
    have mass' : Integrable (fun z : Point n × Point n => F z.1 * H z.2) := by
      rw [Measure.volume_eq_prod]
      exact (int_transfer rf fi).mul_prod (int_transfer rh hi)
    let k (r : ℝ) := Real.arctan (g r) + Real.pi / 2
    have km : Measurable k := (Real.continuous_arctan.measurable.comp gm).add measurable_const
    have kn (r : ℝ) : 0 ≤ k r := by
      dsimp [k]; linarith [Real.neg_pi_div_two_lt_arctan (g r)]
    have ka : StrictAntiOn k (Ioi 0) := fun x hx y hy hxy =>
      add_lt_add_left (Real.arctan_strictMono (ga hx hy hxy)) _
    have ki {u v : Point n → ℝ} (um : Measurable u) (vm : Measurable v)
        (un : ∀ x, 0 ≤ u x) (vn : ∀ x, 0 ≤ v x)
        (mi : Integrable (fun z : Point n × Point n => u z.1 * v z.2)) :
        Integrable (interaction u v k) := by
      apply (mi.mul_const Real.pi).mono' (by unfold interaction; fun_prop)
      apply Filter.Eventually.of_forall
      intro z
      rw [interaction, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (un _) (vn _)) (kn _))]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (un _) (vn _))
      dsimp [k]
      linarith [Real.arctan_lt_pi_div_two (g ‖z.1-z.2‖)]
    have ik := ki rf.1 rh.1 rf.2.2.1 rh.2.2.1 mass
    have ik' := ki rf.2.1 rh.2.1 rf.2.2.2.1 rh.2.2.2.1 mass'
    let l (r : ℝ) := g r - k r
    have lm : Measurable l := gm.sub km
    have mono : Monotone (fun t : ℝ => t - (Real.arctan t + Real.pi / 2)) := by
      have d : Differentiable ℝ (fun t : ℝ => Real.arctan t + Real.pi / 2) :=
        Real.differentiable_arctan.add (differentiable_const _)
      apply monotone_of_deriv_nonneg (differentiable_id.sub d)
      intro t
      change 0 ≤ deriv (id - (fun t : ℝ => Real.arctan t + Real.pi / 2)) t
      rw [deriv_sub differentiableAt_id d.differentiableAt, deriv_id, deriv_add_const, Real.deriv_arctan]
      exact sub_nonneg.mpr ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg t]))
    have la : AntitoneOn l (Ioi 0) := fun x hx y hy hxy => mono (ga.antitoneOn hx hy hxy)
    have eq {u v : Point n → ℝ} : interaction u v l = fun z => interaction u v g z - interaction u v k z := by
      funext z; unfold interaction l; ring
    have il : Integrable (interaction f h l) := by rw [eq]; exact gi.sub ik
    have il' : Integrable (interaction F H l) := by rw [eq]; exact gi'.sub ik'
    have cmp := riesz k km kn ka.antitoneOn ik ik'
    have cmp' := signed_le rf rh riesz mass mass' lm la il il'
    have es {u v : Point n → ℝ} (i : Integrable (interaction u v g)) (j : Integrable (interaction u v k)) :
        energy u v l = energy u v g - energy u v k := by
      unfold energy
      rw [eq, integral_sub i j]
    rw [es gi ik, es gi' ik'] at cmp'
    have le := cmp.1
    refine ⟨by linarith, ⟨?_,tr⟩⟩
    intro e
    exact cmp.2 ka (by linarith)
