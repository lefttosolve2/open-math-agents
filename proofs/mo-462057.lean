import Mathlib
import OMAStatements.S_mo_462057

namespace OMA.S_mo_462057
open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal Topology
open Set


variable {n : ℕ}

private def act (w : List Letter) (p : Point n) : Point n :=
  w.foldr step p

private lemma act_append (a b : List Letter) (p : Point n) :
    act (a ++ b) p = act a (act b p) := by simp [act, List.foldr_append]

private lemma endpoint_act (w : List Letter) :
    endpoint (n := n) w = act w ⟨0,0,0⟩ := by
  induction w with
  | nil => rfl
  | cons l w ih => simpa only [endpoint, act, List.foldr_cons] using congrArg (step l) ih

private lemma act_x (u : Bool) (k : ℕ) (p : Point n) :
    act (List.replicate k (.x u)) p =
      ⟨(k : ZMod n) * sign u + p.x, p.y, (k : ZMod n) * sign u * p.y + p.z⟩ := by
  induction k with
  | zero => simp [act]
  | succ k ih =>
    rw [List.replicate_succ]
    change step (.x u) (act _ p) = _
    rw [ih]
    simp only [step, Nat.cast_succ]
    congr 1 <;> ring

private lemma act_y (u : Bool) (k : ℕ) (p : Point n) :
    act (List.replicate k (.y u)) p =
      ⟨p.x, (k : ZMod n) * sign u + p.y, p.z⟩ := by
  induction k with
  | zero => simp [act]
  | succ k ih =>
    rw [List.replicate_succ]
    change step (.y u) (act _ p) = _
    rw [ih]
    simp only [step, Nat.cast_succ]
    congr 1 <;> ring

private def commWord (a b : ℕ) : List Letter :=
    List.replicate a (.x true) ++ List.replicate b (.y true) ++
      List.replicate a (.x false) ++ List.replicate b (.y false)

private lemma act_comm (a b : ℕ) (p : Point n) :
    act (commWord a b) p = ⟨p.x, p.y, p.z + (a : ZMod n) * b⟩ := by
  simp only [commWord, act_append, act_x, act_y, sign, Bool.false_eq_true, if_false, if_true]
  congr 1 <;> ring

private lemma len_comm (a b : ℕ) : (commWord a b).length = 2*(a+b) := by
  simp [commWord]; omega


def cyclicLen (a : ZMod n) : ℕ := min a.val (n-a.val)

private def coordSign (a : ZMod n) : Bool := decide (a.val ≤ n-a.val)

private lemma coord_mul [NeZero n] (a : ZMod n) :
    (cyclicLen a : ZMod n) * sign (coordSign a) = a := by
  by_cases h : a.val ≤ n-a.val
  · simp [cyclicLen, coordSign, h, sign, Nat.min_eq_left h, ZMod.natCast_zmod_val]
  · simp only [cyclicLen, coordSign, h, decide_false, sign, Bool.false_eq_true,
      if_false, Nat.min_eq_right (Nat.le_of_not_ge h), mul_neg_one]
    rw [Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_self, zero_sub, neg_neg,
      ZMod.natCast_zmod_val]

private lemma central_bound [NeZero n] (z : ZMod n) (b : ℕ) (hb : 0 < b)
    (hsize : n ≤ b*b) :
    ∃ w : List Letter, (∀ p : Point n, act w p = ⟨p.x,p.y,p.z+z⟩) ∧
      w.length ≤ 6*b := by
  have hq : z.val / b < b := (Nat.div_lt_iff_lt_mul hb).2
    ((ZMod.val_lt z).trans_le hsize)
  have hr : z.val % b < b := Nat.mod_lt _ hb
  refine ⟨commWord b (z.val / b) ++ commWord (z.val % b) 1, ?_, ?_⟩
  · intro p
    rw [act_append, act_comm, act_comm]
    push_cast
    congr 1
    have hval := congrArg (fun t : ℕ => (t : ZMod n)) (Nat.mod_add_div z.val b)
    push_cast at hval
    rw [ZMod.natCast_zmod_val] at hval
    linear_combination hval
  · simp only [List.length_append, len_comm]
    omega

lemma distance_upper [NeZero n] (p : Point n) :
    distance p ≤ cyclicLen p.x + cyclicLen p.y + 6*(n.sqrt+1) := by
  let b := n.sqrt+1
  obtain ⟨w, hw, hlen⟩ := central_bound (p.z-p.x*p.y) b (by unfold b; omega)
      (Nat.lt_succ_sqrt n).le
  let whole := List.replicate (cyclicLen p.x) (.x (coordSign p.x)) ++
    List.replicate (cyclicLen p.y) (.y (coordSign p.y)) ++ w
  have hwhole : endpoint whole = p := by
    rw [endpoint_act]
    simp only [whole, act_append, hw, act_x, act_y, coord_mul, add_zero, zero_add]
    congr 1
    ring
  have hdist : distance p ≤ whole.length := Nat.sInf_le (s := {k | ∃ w : List Letter,
      endpoint w = p ∧ w.length = k}) ⟨whole,hwhole,rfl⟩
  apply hdist.trans
  simpa [whole, add_assoc] using Nat.add_le_add_left hlen (cyclicLen p.x + cyclicLen p.y)


private lemma cyclicLen_neg [NeZero n] (a : ZMod n) :
    cyclicLen (-a) = cyclicLen a := by
  by_cases h : a = 0
  · simp [h]
  · letI : NeZero a := ⟨h⟩
    unfold cyclicLen
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt a
    omega

private lemma cyclicLen_add_one [NeZero n] (a : ZMod n) :
    cyclicLen (a+1) ≤ cyclicLen a + 1 := by
  by_cases hₙ : n = 1
  · subst n
    have h1 := ZMod.val_lt (a+1)
    have h2 := ZMod.val_lt a
    unfold cyclicLen
    omega
  letI : Fact (1 < n) := ⟨by have := NeZero.ne n; omega⟩
  unfold cyclicLen
  rw [ZMod.val_add, ZMod.val_one]
  have ha := ZMod.val_lt a
  by_cases h : a.val+1<n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have he : a.val+1=n := by omega
    rw [he, Nat.mod_self]
    omega

private lemma cyclicLen_step [NeZero n] (a : ZMod n) (u : Bool) :
    cyclicLen (sign u + a) ≤ cyclicLen a + 1 := by
  cases u with
  | false =>
    have h := cyclicLen_add_one (-a)
    rw [cyclicLen_neg] at h
    simpa only [sign, Bool.false_eq_true, if_false, ← cyclicLen_neg (-(1 : ZMod n) + a),
      neg_add_rev, neg_neg] using h
  | true =>
    simp only [sign, if_true]; rw [add_comm]; exact cyclicLen_add_one a

private lemma word_lower [NeZero n] (w : List Letter) :
    cyclicLen (endpoint (n := n) w).x + cyclicLen (endpoint (n := n) w).y ≤ w.length := by
  induction w with
  | nil => simp [endpoint, cyclicLen]
  | cons l w ih =>
    cases l with
    | x u =>
      have h := cyclicLen_step (endpoint (n := n) w).x u
      simp only [endpoint, step, List.length_cons]
      omega
    | y u =>
      have h := cyclicLen_step (endpoint (n := n) w).y u
      simp only [endpoint, step, List.length_cons]
      omega

lemma distance_lower [NeZero n] (p : Point n) :
    cyclicLen p.x + cyclicLen p.y ≤ distance p := by
  obtain ⟨w0, hw0⟩ := central_bound (p.z-p.x*p.y) (n.sqrt+1) (by omega)
      (Nat.lt_succ_sqrt n).le
  let whole := List.replicate (cyclicLen p.x) (.x (coordSign p.x)) ++
    List.replicate (cyclicLen p.y) (.y (coordSign p.y)) ++ w0
  have hwhole : endpoint whole = p := by
    rw [endpoint_act]
    simp only [whole, act_append, hw0.1, act_x, act_y, coord_mul, add_zero, zero_add]
    congr 1
    ring
  have hn : {k | ∃ w : List Letter, endpoint w = p ∧ w.length = k}.Nonempty :=
    ⟨whole.length, ⟨whole, hwhole, rfl⟩⟩
  obtain ⟨w, rfl, hlen⟩ := Nat.sInf_mem hn
  change _ ≤ sInf _; rw [← hlen]; exact word_lower w

def tent (u : ℝ) : ℝ := min u (1-u)

private lemma residue_approx [NeZero n] (u : I) :
    |((cyclicLen (residue n u) : ℕ) : ℝ) - n * tent u| ≤ 1 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  by_cases h₁ : (u : ℝ) = 1
  · simp [residue, h₁, cyclicLen, tent]
  have hlt : (u : ℝ) < 1 := lt_of_le_of_ne hu1 h₁
  have hul : (n : ℝ) * u < n := by simpa using mul_lt_mul_of_pos_left hlt hn
  have hnonneg : 0 ≤ (n : ℝ) * u := mul_nonneg hn.le hu0
  have hf : ⌊(n : ℝ)*u⌋₊ < n := (Nat.floor_lt hnonneg).2 hul
  have hval : (residue n u).val = ⌊(n : ℝ)*u⌋₊ := by
    unfold residue
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hf]
  have hfl := Nat.floor_le hnonneg
  have hlf := Nat.lt_floor_add_one ((n : ℝ)*u)
  unfold cyclicLen tent
  rw [hval, Nat.cast_min, Nat.cast_sub hf.le, mul_min_of_nonneg _ _ hn.le]
  rw [mul_sub, mul_one, abs_le]
  let f : ℝ := ↑⌊(n : ℝ)*u⌋₊
  let t : ℝ := n*u
  change -1 ≤ min f (n-f) - min t (n-t) ∧
    min f (n-f) - min t (n-t) ≤ 1
  constructor
  · have hmin : min t (n-t) ≤ min (f+1) (n-f+1) :=
      min_le_min (by dsimp [f,t]; linarith) (by dsimp [f,t]; linarith)
    rw [min_add_add_right] at hmin
    linarith
  · have hmin : min f (n-f) ≤ min (t+1) (n-t+1) :=
      min_le_min (by dsimp [f,t]; linarith) (by dsimp [f,t]; linarith)
    rw [min_add_add_right] at hmin
    linarith

def distanceLimit (s : Cube) : ℝ := tent s.1 + tent s.2.1

lemma distance_approx [NeZero n] (s : Cube) :
    |sampleDistance n s - distanceLimit s| ≤ (2+6*(n.sqrt+1) : ℝ)/n := by
  let p : Point n := ⟨residue n s.1, residue n s.2.1,residue n s.2.2⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h₁ := abs_le.mp (residue_approx (n:=n) s.1)
  have h₂ := abs_le.mp (residue_approx (n:=n) s.2.1)
  have hl := distance_lower p
  have hu := distance_upper p
  change |(distance p : ℝ)/n - (tent s.1 + tent s.2.1)| ≤ _
  have div_eq : (distance p : ℝ) / n - (tent s.1 + tent s.2.1) =
      ((distance p : ℝ) - (tent s.1 + tent s.2.1) * n) / n := by field_simp
  rw [div_eq, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn,
    abs_le, add_mul]
  push_cast at *
  change _ at hl hu
  have hl' : (cyclicLen p.x : ℝ) + (cyclicLen p.y : ℝ) ≤ (distance p : ℝ) := by exact_mod_cast hl
  have hu' : (distance p : ℝ) ≤ (cyclicLen p.x : ℝ) + (cyclicLen p.y : ℝ) + 6*(n.sqrt + 1) := by exact_mod_cast hu
  change -1 ≤ (cyclicLen p.x : ℝ) - n * tent s.1 ∧ _ at h₁
  change -1 ≤ (cyclicLen p.y : ℝ) - n * tent s.2.1 ∧ _ at h₂
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]


private lemma measurable_sample (n : ℕ) : Measurable (sampleDistance n) := by
  let f (s : Cube) : ℕ × ℕ × ℕ :=
    (⌊(n : ℝ)*s.1⌋₊, ⌊(n : ℝ)*s.2.1⌋₊, ⌊(n : ℝ)*s.2.2⌋₊)
  let g (x : ℕ × ℕ × ℕ) : ℝ :=
    (distance (⟨x.1, x.2.1, x.2.2⟩ : Point n) : ℝ) / n
  change Measurable (g ∘ f)
  refine (measurable_of_countable g).comp ?_
  unfold f
  exact (Measurable.nat_floor (by fun_prop)).prodMk
    ((Measurable.nat_floor (by fun_prop)).prodMk (Measurable.nat_floor (by fun_prop)))

private lemma cont_limit : Continuous distanceLimit := by
  unfold distanceLimit tent
  fun_prop

private lemma limit_bounds (s : Cube) : distanceLimit s ∈ Set.Icc 0 1 := by
  have b (u : I) : 0 ≤ tent u ∧ tent u ≤ 1/2 := by
    have h₀ := u.2.1
    have h₁ := u.2.2
    unfold tent
    constructor
    · exact le_min h₀ (sub_nonneg.mpr h₁)
    · by_cases h : (u : ℝ) ≤ 1/2
      · exact (min_le_left ..).trans h
      · have : 1 - (u : ℝ) ≤ 1/2 := by linarith
        exact (min_le_right ..).trans this
  exact ⟨add_nonneg (b s.1).1 (b s.2.1).1, by unfold distanceLimit; linarith [(b s.1).2, (b s.2.1).2]⟩

private noncomputable def majorant (n : ℕ) : ℝ :=
  8 * (n : ℝ)⁻¹ + 6 * (Real.sqrt n)⁻¹

private lemma majorant_tendsto : Tendsto majorant atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hs : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  change Tendsto (fun n : ℕ ↦ (8 : ℝ) * (n : ℝ)⁻¹ + 6 * (Real.sqrt n)⁻¹) atTop (𝓝 0)
  simpa using (hi.const_mul 8).add (hs.const_mul 6)

private lemma approx_majorant {n : ℕ} (hn : 0 < n) (s : Cube) :
    |sampleDistance n s - distanceLimit s| ≤ majorant n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt hr.le
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hr
  have hb : ((n.sqrt : ℕ) : ℝ) ≤ Real.sqrt n := by
    have h : ((n.sqrt : ℕ) : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have hp : (0:ℝ) ≤ n.sqrt := by positivity
    nlinarith
  have hd : ((n.sqrt : ℕ) : ℝ) / n ≤ (Real.sqrt n)⁻¹ := by
    apply (div_le_iff₀ hr).2
    calc
      _ ≤ Real.sqrt n := hb
      _ = (Real.sqrt n)⁻¹ * (Real.sqrt n)^2 := by field_simp
      _ = (Real.sqrt n)⁻¹ * (n : ℝ) := by rw [hsq]
  refine (distance_approx s).trans ?_
  unfold majorant
  simp only [add_mul, mul_add, mul_one, add_div, mul_div_assoc]
  rw [div_eq_mul_inv, div_eq_mul_inv 6]
  linarith

private lemma tendsto_sample (s : Cube) : Tendsto (fun n ↦ sampleDistance n s) atTop
    (𝓝 (distanceLimit s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he := (Metric.tendsto_atTop.1 majorant_tendsto) ε hε
  obtain ⟨N,hN⟩ := he
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have ha := approx_majorant (n := n) (by omega) s
  have hb := hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_lt] at hb
  rw [Real.dist_eq]
  linarith

private lemma eventually_sample_bound :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ s, ‖sampleDistance n s‖ ≤ (2 : ℝ) := by
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 majorant_tendsto) 1 (by norm_num)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn s
  have ha := abs_le.mp (approx_majorant (n := n) (by omega) s)
  have hb := hN n (by omega)
  have hc := limit_bounds s
  rw [Real.dist_eq, sub_zero, abs_lt] at hb
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hc.1, hb.2, ha.1], by linarith [hc.2, hb.2, ha.2]⟩


private lemma variance_limit_pos : 0 < variance distanceLimit volume := by
  by_contra! h
  have hv : variance distanceLimit volume = 0 := le_antisymm h (variance_nonneg _ _)
  have hm : MemLp distanceLimit 2 volume :=
    MemLp.of_bound cont_limit.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (limit_bounds s).1]
        exact (limit_bounds s).2)
  have ha := ae_eq_integral_of_variance_eq_zero hm hv
  let a : I := ⟨1/8, by constructor <;> norm_num⟩
  let b : I := ⟨3/8, by constructor <;> norm_num⟩
  let c : I := ⟨5/8, by constructor <;> norm_num⟩
  let L : Set Cube := (Set.Iic a).prod ((Set.Iic a).prod Set.univ)
  let H : Set Cube := (Set.Icc b c).prod ((Set.Icc b c).prod Set.univ)
  have hL : (volume : Measure Cube) L ≠ 0 := by
    have hprod :
        (volume : Measure Cube) L = (volume : Measure I) (Set.Iic a) *
          ((volume : Measure I) (Set.Iic a) * (volume : Measure I) Set.univ) := by
      simp only [L, Measure.volume_eq_prod]
      let V : Measure I := volume
      exact (Measure.prod_prod (μ := V) (ν := V.prod V) (Set.Iic a)
        ((Set.Iic a).prod Set.univ)).trans
          (congrArg (V (Set.Iic a) * ·)
            (Measure.prod_prod (μ := V) (ν := V) (Set.Iic a) Set.univ))
    rw [hprod]
    norm_num [a]
  have hH : (volume : Measure Cube) H ≠ 0 := by
    have hprod :
        (volume : Measure Cube) H = (volume : Measure I) (Set.Icc b c) *
          ((volume : Measure I) (Set.Icc b c) * (volume : Measure I) Set.univ) := by
      simp only [H, Measure.volume_eq_prod]
      let V : Measure I := volume
      exact (Measure.prod_prod (μ := V) (ν := V.prod V) (Set.Icc b c)
        ((Set.Icc b c).prod Set.univ)).trans
          (congrArg (V (Set.Icc b c) * ·)
            (Measure.prod_prod (μ := V) (ν := V) (Set.Icc b c) Set.univ))
    rw [hprod]
    norm_num [b, c]
  have find (A : Set Cube) (hA : (volume : Measure Cube) A ≠ 0) :
      ∃ x ∈ A, distanceLimit x = ∫ y, distanceLimit y := by
    by_contra! hh
    apply hA
    exact measure_mono_null (fun x hx => hh x hx) (ae_iff.1 ha)
  obtain ⟨x,hx,heqx⟩ := find L hL
  obtain ⟨y,hy,heqy⟩ := find H hH
  have hx1 : (x.1 : ℝ) ≤ 1/8 := hx.1
  have hx2 : (x.2.1 : ℝ) ≤ 1/8 := hx.2.1
  have hy1 : 3/8 ≤ (y.1 : ℝ) ∧ (y.1 : ℝ) ≤ 5/8 := hy.1
  have hy2 : 3/8 ≤ (y.2.1 : ℝ) ∧ (y.2.1 : ℝ) ≤ 5/8 := hy.2.1
  have hl₁ := (min_le_left (x.1 : ℝ) (1-x.1)).trans hx1
  have hl₂ := (min_le_left (x.2.1 : ℝ) (1-x.2.1)).trans hx2
  have hh₁ : (3/8 : ℝ) ≤ min (y.1 : ℝ) (1-y.1) := le_min hy1.1 (by linarith [hy1.2])
  have hh₂ : (3/8 : ℝ) ≤ min (y.2.1 : ℝ) (1-y.2.1) := le_min hy2.1 (by linarith [hy2.2])
  have heq := heqx.trans heqy.symm
  simp only [distanceLimit, tent] at heq
  linarith

private lemma tendsto_means : Tendsto (fun n ↦ ∫ s, sampleDistance n s) atTop
    (𝓝 (∫ s, distanceLimit s)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Cube => (2:ℝ))
  · exact .of_forall fun n => (measurable_sample n).aestronglyMeasurable
  · exact eventually_sample_bound.mono fun _ h => ae_of_all _ h
  · exact integrable_const _
  · exact ae_of_all _ tendsto_sample

private lemma tendsto_vars : Tendsto (fun n ↦ variance (sampleDistance n) volume) atTop
    (𝓝 (variance distanceLimit volume)) := by
  simp_rw [variance_eq_integral (measurable_sample _).aemeasurable,
    variance_eq_integral cont_limit.measurable.aemeasurable]
  let m : ℝ := ∫ s, distanceLimit s
  have hm : ∀ᶠ n in (atTop : Filter ℕ), ‖∫ s, sampleDistance n s‖ ≤ ‖m‖ + 1 := by
    filter_upwards [tendsto_means.norm.eventually (gt_mem_nhds (show ‖m‖ < ‖m‖ + 1 by linarith))]
      with n hn
    exact hn.le
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Cube => (2 + (‖m‖ + 1))^2)
  · exact .of_forall fun n => (((measurable_sample n).sub_const _).pow_const _).aestronglyMeasurable
  · filter_upwards [eventually_sample_bound, hm] with n h₁ h₂
    apply ae_of_all
    intro s
    rw [norm_pow]
    have htri := norm_sub_le (sampleDistance n s) (∫ x, sampleDistance n x)
    gcongr
    linarith [h₁ s]
  · exact integrable_const _
  · exact ae_of_all _ fun s => ((tendsto_sample s).sub tendsto_means).pow 2

noncomputable def standardizedLimit (s : Cube) : ℝ :=
  (distanceLimit s - ∫ x, distanceLimit x) / Real.sqrt (variance distanceLimit volume)

private lemma tendsto_standardized_point (s : Cube) :
    Tendsto (fun n ↦ standardized n s) atTop
      (𝓝 (standardizedLimit s)) := by
  apply ((tendsto_sample s).sub tendsto_means).div
    ((Real.continuous_sqrt.continuousAt).tendsto.comp tendsto_vars)
    (Real.sqrt_pos.2 variance_limit_pos).ne'


theorem solution_proof : ¬ TendstoInDistribution standardized atTop (fun x : ℝ => x)
    (fun _ => (volume : Measure Cube)) (gaussianReal 0 1) := by
  intro h
  have hmeas : AEMeasurable standardizedLimit volume :=
    ((cont_limit.sub continuous_const).div_const _).measurable.aemeasurable
  have ha : TendstoInDistribution standardized atTop standardizedLimit
      (fun _ => (volume : Measure Cube)) volume :=
    tendstoInDistribution_of_ae_tendsto h.forall_aemeasurable hmeas
      (ae_of_all _ tendsto_standardized_point)
  have he := tendstoInDistribution_unique standardized ha h
  change Measure.map standardizedLimit volume = Measure.map id (gaussianReal 0 1) at he
  rw [Measure.map_id] at he
  let R : ℝ := (1 - ∫ x, distanceLimit x) / Real.sqrt (variance distanceLimit volume)
  have hle (x : Cube) : standardizedLimit x ≤ R := by
    unfold standardizedLimit R
    gcongr
    exact (limit_bounds x).2
  have hzero : gaussianReal 0 1 (Set.Ioi R) = 0 := by
    rw [← he, Measure.map_apply_of_aemeasurable hmeas measurableSet_Ioi]
    have hempty : standardizedLimit ⁻¹' Set.Ioi R = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => (hle x).not_gt hx
    simp [hempty]
  have hzero' : (volume : Measure ℝ) (Set.Ioi R) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero) hzero
  exact (Measure.measure_Ioi_pos (volume : Measure ℝ) R).ne' hzero'

end OMA.S_mo_462057

open OMA.S_mo_462057 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462057.main) := by
  exact solution_proof
