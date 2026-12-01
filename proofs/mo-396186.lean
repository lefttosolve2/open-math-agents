import OMAStatements.S_mo_396186

/-!
# A counterexample to the boundary-pole extension in MathOverflow 396186

Take `f(z) = 1/(1 - exp(2πiz)) + i/(z + 1)`. The periodic term has the same
simple pole at every integer. The second term changes only the residue at `-1`.
At every real nonpole the real part of the periodic term is `1/2`, while the
second term is purely imaginary. Thus no other real point is a zero.

Uwe Müller proposed a counterexample series in the original discussion.
Source: https://mathoverflow.net/questions/396186
Credit: @shalunov
-/

open Complex Filter
open scoped Topology
noncomputable section
namespace CarlsonExample
open OMA.S_mo_396186

def a : ℂ := (2 * Real.pi : ℝ) * Complex.I
def phase (z : ℂ) : ℂ := Complex.exp (a * z)
def f (z : ℂ) : ℂ := (1 - phase z)⁻¹ + Complex.I / (z+1)
def r : ℂ := -a⁻¹

private lemma phase_norm (z : ℂ) : ‖phase z‖ = Real.exp (-2 * Real.pi * z.im) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [a, Complex.mul_re, Complex.mul_im]

lemma diff : DifferentiableOn ℂ f upper := by
  intro z hz
  change 0 < z.im at hz
  have hp : 1 - phase z ≠ 0 := by
    intro h
    have hlt : ‖phase z‖ < 1 := by
      rw [phase_norm, Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hz
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  have hz' : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hd : DifferentiableAt ℂ f z := by
    unfold f phase
    unfold phase at hp
    fun_prop (disch := assumption)
  exact hd.differentiableWithinAt

lemma growth : ∃ C : ℝ, 0 < C ∧ Tendsto (fun z : ℂ => f z / z ^ (C : ℂ))
        (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
          Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  refine ⟨1, zero_lt_one, ?_⟩
  simp only [Complex.ofReal_one, Complex.cpow_one]
  let q := Real.exp (-2 * Real.pi)
  have hq : 0 < 1 - q := by
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
  let B := (1 - q)⁻¹ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let F := Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
      Filter.principal {z : ℂ | 1 ≤ z.im}
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) F atTop :=
    tendsto_comap.mono_left inf_le_left
  have him : ∀ᶠ z in F, 1 ≤ z.im :=
    (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [him, (tendsto_atTop.mp hnorm) (B / ε + 1)] with z hz hz'
  have hph : ‖phase z‖ ≤ q := by
    rw [phase_norm]
    apply Real.exp_le_exp.mpr
    have hneg : -2 * Real.pi ≤ 0 := (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos).le
    simpa using mul_le_mul_of_nonpos_left hz hneg
  have hden : 1 - q ≤ ‖1 - phase z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (phase z)
    rw [norm_one] at h
    linarith
  have hz1 : 1 ≤ ‖z + 1‖ := by
    apply le_trans hz
    simpa using Complex.im_le_norm (z + 1)
  have hub : ‖f z‖ ≤ B := by
    apply (norm_add_le _ _).trans
    unfold B
    rw [norm_inv, norm_div, Complex.norm_I]
    exact add_le_add ((inv_le_inv₀ (hq.trans_le hden) hq).mpr hden)
      (by simpa using one_div_le_one_div_of_le zero_lt_one hz1)
  have hr : B / ε < ‖z‖ := by linarith
  have hp : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg hB hε.le) hr
  rw [dist_zero_right, norm_div, div_lt_iff₀ hp]
  exact hub.trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hr)

private lemma slope_a_ne : a ≠ 0 := by
  unfold a
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

private lemma upper_punctured (x : ℝ) : 𝓝[upper] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) := by
  apply nhdsWithin_mono
  intro z hz
  rintro (rfl : z = (x : ℂ))
  simpa [upper] using hz

lemma sing_limit (x : ℝ) (hx : phase x = 1) :
    Tendsto (fun z : ℂ => (z - (x : ℂ)) * f z) (𝓝[upper] (x : ℂ))
      (𝓝 (r + if x = -1 then I else 0)) := by
  have hd : HasDerivAt (fun z : ℂ => 1 - phase z) (-a) (x : ℂ) := by
    have hp := ((hasDerivAt_id (x : ℂ)).const_mul a).cexp
    simpa [phase, id_eq, show exp (a * (x : ℂ)) = 1 from hx] using hp.const_sub (1 : ℂ)
  have hbase : Tendsto (fun z : ℂ => (z - (x : ℂ)) * (1 - phase z)⁻¹)
      (𝓝[upper] (x : ℂ)) (𝓝 r) := by
    have h := (hd.tendsto_slope.inv₀ (neg_ne_zero.mpr slope_a_ne)).mono_left (upper_punctured x)
    simpa [slope_def_field, hx, div_eq_mul_inv, r] using h
  have ht : Tendsto (fun z : ℂ => (z - (x : ℂ)) * (I / (z + 1)))
      (𝓝[upper] (x : ℂ)) (𝓝 (if x = -1 then I else 0)) := by
    by_cases h : x = -1
    · subst x
      simp only [if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := upper) (a := ((-1 : ℝ) : ℂ))] with z hz
      have hne : z + 1 ≠ 0 := by
        intro eq
        have hi : z.im = 0 := by simpa using congrArg Complex.im eq
        exact hi.not_gt hz
      simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add]
      field_simp
    · have hne : (x : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (by intro hz; exact h (by linarith) : x + 1 ≠ 0)
      have hid : Tendsto (fun z : ℂ => z) (𝓝[upper] (x : ℂ)) (𝓝 (x : ℂ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [h] using (hid.sub_const (x : ℂ)).mul
        (tendsto_const_nhds.div (hid.add_const 1) hne : Tendsto _ _ (𝓝 (I / ((x : ℂ) + 1))))
  simpa only [f, mul_add] using hbase.add ht

lemma residue_ne (x : ℝ) : r + (if x = -1 then I else 0) ≠ 0 := by
  by_cases h : x = -1
  · simp only [h, if_true, r]
    intro eq
    have hei : I * a = 1 := by
      have hh : I = a⁻¹ := by linear_combination eq
      rw [hh, inv_mul_cancel₀ slope_a_ne]
    have hh : (-(2 * Real.pi) : ℝ) = 1 := by
      have hmul : I * a = -(2 * (Real.pi : ℂ)) := by
        unfold a
        push_cast
        calc
          _ = (2 * (Real.pi : ℂ)) * (I * I) := by ring
          _ = _ := by rw [I_mul_I]; ring
      rw [hmul] at hei
      exact_mod_cast hei
    linarith [Real.pi_pos]
  · simpa [h, r] using (neg_ne_zero.mpr (inv_ne_zero slope_a_ne))

lemma sing_order (x : ℝ) (hx : phase x = 1) : hasOrder f x (-1) := by
  refine ⟨_, residue_ne x, ?_⟩
  simpa [Complex.cpow_neg_one, div_eq_mul_inv, mul_comm] using sing_limit x hx

lemma poleData_zero_iff (g : ℂ → ℂ) (x : ℝ) (b : ℂ) :
    poleData g x 0 b ↔ b ≠ 0 ∧
      Tendsto (fun z : ℂ => (z - (x : ℂ)) * g z) (𝓝[upper] (x : ℂ)) (𝓝 b) := by
  constructor
  · rintro ⟨v, hv, heq, hlim⟩
    subst b
    refine ⟨hv, ?_⟩
    simpa using hlim.add_const (v 0)
  · rintro ⟨hb, hlim⟩
    refine ⟨fun _ => b, hb, rfl, ?_⟩
    simpa using hlim.sub_const b

lemma upper_neBot (x : ℝ) : NeBot (𝓝[upper] (x : ℂ)) := by
  let v (h : ℝ) : ℂ := (x : ℂ) + h * I
  have hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝[upper] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hh : ContinuousAt v 0 := by dsimp [v]; fun_prop
      simpa [v] using (hh.continuousWithinAt (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa [upper, v] using hh
  exact hv.neBot

private lemma order_not_lt {g : ℂ → ℂ} {x t u : ℝ}
    (ht : hasOrder g x t) (hu : hasOrder g x u) (htu : t < u) : False := by
  let L := 𝓝[upper] (x : ℂ)
  let : NeBot L := upper_neBot x
  obtain ⟨b, hb, ht⟩ := ht
  obtain ⟨c, _, hu⟩ := hu
  have hn : Tendsto (fun z : ℂ => ‖z - (x : ℂ)‖) L (𝓝 (0 : ℝ)) := by
    have h : ContinuousAt (fun z : ℂ => ‖z - (x : ℂ)‖) (x : ℂ) := by fun_prop
    simpa [L] using (h.continuousWithinAt (s := upper)).tendsto
  have hp : Tendsto (fun z : ℂ => ‖z - (x : ℂ)‖ ^ (u - t)) L (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def, Real.zero_rpow (sub_ne_zero.mpr htu.ne')] using
      (Real.continuousAt_rpow_const 0 (u-t) (Or.inr (sub_nonneg.mpr htu.le))).tendsto.comp hn
  have hzero : Tendsto (fun z : ℂ => ‖g z / (z - (x : ℂ)) ^ (t : ℂ)‖) L (𝓝 0) := by
    have hm := hu.norm.mul hp
    rw [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzx : z ≠ x := by
      rintro rfl
      simp [upper] at hz
    have hpos : 0 < ‖z - (x : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    simp only [norm_div, Complex.norm_cpow_real, Real.rpow_sub hpos]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hpos u), ne_of_gt (Real.rpow_pos_of_pos hpos t)]
  exact hb (norm_eq_zero.mp (tendsto_nhds_unique ht.norm hzero))

lemma unique_order {g : ℂ → ℂ} {x t u : ℝ} (ht : hasOrder g x t) (hu : hasOrder g x u) : t = u := by
  exact le_antisymm (not_lt.mp (order_not_lt hu ht)) (not_lt.mp (order_not_lt ht hu))

lemma regular (x : ℝ) (hx : phase x ≠ 1) (hx' : x ≠ -1) : hasOrder f x 0 := by
  have hden : 1 - phase x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hnorm : Complex.normSq (phase x) = 1 := by
    simp [phase, Complex.normSq_eq_norm_sq, Complex.norm_exp, a]
  have hre : ((1 - phase x)⁻¹).re = 1 / 2 := by
    rw [Complex.inv_re, div_eq_iff (ne_of_gt (Complex.normSq_pos.mpr hden))]
    rw [Complex.normSq_sub, hnorm]
    simp
    ring
  have hval : (f x).re = 1 / 2 := by
    rw [f, Complex.add_re, hre, Complex.div_re]
    simp
  have hne : f x ≠ 0 := by
    intro hz
    rw [hz] at hval
    norm_num at hval
  refine ⟨f x, hne, ?_⟩
  have hz : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (show x + 1 ≠ 0 by grind)
  have hc : ContinuousAt f (x : ℂ) := by
    unfold f
    apply ContinuousAt.add
    · have h : ContinuousAt (fun z : ℂ => 1 - phase z) (x : ℂ) := by unfold phase; fun_prop
      exact h.inv₀ hden
    · exact continuousAt_const.div (continuousAt_id.add continuousAt_const) hz
  simpa using (hc.continuousWithinAt (s := upper)).tendsto

/-- Integer translates have the same exponential phase. -/
private lemma phase_int (n : ℤ) : phase (n : ℂ) = 1 := by
  simpa only [phase, a, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (↑n : ℂ)] using
    Complex.exp_int_mul_two_pi_mul_I n

private lemma all_orders (x : ℝ) : ∃ m : ℤ, hasOrder f x (m : ℝ) ∧
    ∀ t : ℝ, hasOrder f x t → t = (m : ℝ) := by
  by_cases hx : phase x = 1
  · have h := sing_order x hx
    refine ⟨-1, by simpa using h, ?_⟩
    intro t ht
    simpa using unique_order ht h
  · have hn : x ≠ -1 := by
      rintro rfl
      exact hx (by simpa using phase_int (-1))
    have h := regular x hx hn
    refine ⟨0, by simpa using h, ?_⟩
    intro t ht
    simpa using unique_order ht h

/-- At every natural number the second summand is regular and the residue is `r`. -/
private lemma natural_data (n : ℕ) : poleData f n 0 r := by
  have hn : (n : ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : phase (n : ℂ) = 1 := by simpa using phase_int (n : ℤ)
  have hl := sing_limit (n : ℝ) (by simpa using hp)
  exact (poleData_zero_iff f (n : ℝ) r).mpr
    ⟨by simpa [hn] using residue_ne (n : ℝ), by simpa [hn] using hl⟩

/-- The extra simple pole at `-1` changes the residue by `I`. -/
private lemma negative_data : ¬ poleData f (-1) 0 r := by
  intro hp
  let _ := upper_neBot (-1)
  have ha := ((poleData_zero_iff f (-1) r).mp hp).2
  have hb := sing_limit (-1) (by simpa using phase_int (-1))
  have he : r = r + I := by simpa using tendsto_nhds_unique ha hb
  exact Complex.I_ne_zero (by simpa using he.symm)

end CarlsonExample

open CarlsonExample

theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro h
  have hn := h f diff all_orders growth 0 r natural_data (-1) (by decide)
  exact negative_data (by simpa using hn)
