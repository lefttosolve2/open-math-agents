import OMAStatements.S_mo_488766

namespace OMA.S_mo_488766
noncomputable section
open Real Finset MeasureTheory Filter Topology

private lemma unit (p : ℝ × ℝ) : dot (sphere p) (sphere p) = 1 := by
  unfold dot sphere
  dsimp only
  nlinarith [Real.sin_sq_add_cos_sq (π*p.1),
    congrArg (fun t : ℝ => sin (π*p.1)^2 * t) (Real.sin_sq_add_cos_sq (2*π*p.2))]

/-- A certificate holds over the whole parameter plane. -/
private structure Good (f : ℝ × ℝ → ℝ) (a : Cap) : Prop where
  pos : 0 ≤ a.slope
  size : ∀ p, |f p| ≤ a.size
  diff : ∀ p q, |f p - f q| ≤ a.slope * dist p q

private lemma Good.nonneg {f : ℝ × ℝ → ℝ} {a : Cap} (h : Good f a) : 0 ≤ a.size :=
  (abs_nonneg _).trans (h.size 0)

private lemma constCap (c : ℝ) : Good (fun _ => c) (fixed c) :=
  ⟨le_rfl, fun _ => le_rfl, by simp [fixed]⟩

variable {f g : ℝ × ℝ → ℝ} {a b : Cap} {r : ℝ}

private lemma Good.add (u : Good f a) (v : Good g b) :
    Good (fun p => f p + g p) (a.plus b) := by
  refine ⟨add_nonneg u.pos v.pos, fun p => (abs_add_le _ _).trans
    (add_le_add (u.size p) (v.size p)), fun p q => ?_⟩
  rw [show f p + g p - (f q + g q) = (f p - f q) + (g p - g q) by ring]
  simp only [Cap.plus, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u.diff _ _) (v.diff _ _))

private lemma Good.sub (u : Good f a) (v : Good g b) :
    Good (fun p => f p - g p) (a.plus b) := by
  have h : Good (fun p => -g p) b := by
    refine ⟨v.pos, fun p => by simpa using v.size p, fun p q => ?_⟩
    rw [show -g p - -g q = -(g p - g q) by ring, abs_neg]
    exact v.diff _ _
  simpa only [sub_eq_add_neg] using u.add h

private lemma Good.mul (u : Good f a) (v : Good g b) :
    Good (fun p => f p * g p) (a.times b) := by
  refine ⟨add_nonneg (mul_nonneg u.nonneg v.pos) (mul_nonneg u.pos v.nonneg), ?_, ?_⟩
  · intro p
    rw [abs_mul]
    exact mul_le_mul (u.size p) (v.size p) (abs_nonneg _) u.nonneg
  intro p q
  rw [show f p * g p - f q * g q = f p * (g p - g q) + (f p - f q) * g q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (u.size p) (v.diff p q) (abs_nonneg _) u.nonneg)
    (mul_le_mul (u.diff p q) (v.size q) (abs_nonneg _) (mul_nonneg u.pos dist_nonneg))).trans
    (le_of_eq (by simp only [Cap.times]; ring))

private lemma Good.root (u : Good f a) (hr : 0 < r) (h : ∀ p, r ≤ f p) :
    Good (fun p => √(f p)) (a.root r) := by
  have hp (p) := hr.trans_le (h p)
  refine ⟨div_nonneg u.pos (Real.sqrt_nonneg _), fun p => ?_, fun p q => ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (u.size p))
  simp only [Cap.root, div_mul_eq_mul_div]
  rw [le_div_iff₀ (Real.sqrt_pos.2 hr)]
  calc
    _ ≤ |√(f p) - √(f q)| * (√(f p) + √(f q)) := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (h p)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ = |f p - f q| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (f p)) (Real.sqrt_nonneg (f q))),
        ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp p).le, Real.sq_sqrt (hp q).le]
    _ ≤ _ := u.diff p q

private lemma Good.recip (u : Good f a) (hr : 0 < r) (h : ∀ p, r ≤ f p) :
    Good (fun p => (f p)⁻¹) (a.recip r) := by
  have hp (p) := hr.trans_le (h p)
  refine ⟨div_nonneg u.pos (mul_pos hr hr).le, fun p => ?_, fun p q => ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hp p)), ← one_div]
    exact one_div_le_one_div_of_le hr (h p)
  simp only [Cap.recip, div_mul_eq_mul_div]
  rw [show (f p)⁻¹ - (f q)⁻¹ = (f q - f p) / (f p * f q) by
    field_simp [(hp p).ne', (hp q).ne'], abs_div, abs_of_pos (mul_pos (hp p) (hp q)), abs_sub_comm]
  exact div_le_div₀ (mul_nonneg u.pos dist_nonneg) (u.diff _ _) (mul_pos hr hr)
    (mul_le_mul (h p) (h q) hr.le (hp p).le)

private lemma Good.logarithm (u : Good f a) (hr : 0 < r) (h : ∀ p, r ≤ f p) :
    Good (fun p => Real.log (f p)) (a.logarithm r) := by
  have hp (p) := hr.trans_le (h p)
  have aux (p q) : Real.log (f p) - Real.log (f q) ≤ a.slope / r * dist p q := by
    rw [← Real.log_div (hp p).ne' (hp q).ne', div_mul_eq_mul_div]
    refine (Real.log_le_sub_one_of_pos (div_pos (hp p) (hp q))).trans ?_
    rw [show f p / f q - 1 = (f p - f q) / f q by field_simp [(hp q).ne']]
    exact div_le_div₀ (mul_nonneg u.pos dist_nonneg) ((le_abs_self _).trans (u.diff p q)) hr (h q)
  refine ⟨div_nonneg u.pos hr.le, fun p => ?_, fun p q => ?_⟩
  · simp only [Cap.logarithm, one_div]
    rw [abs_le]
    constructor
    · linarith [Real.one_sub_inv_le_log_of_pos (hp p), inv_anti₀ hr (h p),
        le_max_right a.size r⁻¹]
    · linarith [Real.log_le_sub_one_of_pos (hp p), (le_abs_self _).trans (u.size p),
        le_max_left a.size r⁻¹]
  rw [abs_sub_le_iff]
  exact ⟨aux p q, (dist_comm p q) ▸ aux q p⟩

private lemma gapBound (x : Point) (hx : dot x x ≠ 1) :
    0 < gap x ∧ ∀ p, gap x ≤ sqDist x (sphere p) := by
  have hn : 0 ≤ dot x x := by unfold dot; nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]
  have hd : 0 < 2 * (dot x x + 1) := by linarith
  unfold gap
  refine ⟨div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) hd, fun p => ?_⟩
  let z := sphere p
  let t := dot x z
  have hu : dot z z = 1 := unit p
  have hsq : t^2 ≤ dot x x := by
    have d : 0 ≤ dot x x - 2*t*dot x z + t^2*dot z z := by
      unfold dot
      linarith [sq_nonneg (x.1-t*z.1), sq_nonneg (x.2.1-t*z.2.1), sq_nonneg (x.2.2-t*z.2.2)]
    rw [hu] at d
    change 0 ≤ dot x x - 2*t*t + t^2*1 at d
    linarith
  rw [div_le_iff₀ hd]
  change (dot x x - 1)^2 ≤ (dot x x + dot z z - 2*t) * _
  rw [hu]
  linarith [sq_nonneg (dot x x + 1 - 2*t)]

private lemma latSin : Good (fun p => Real.sin (π*p.1)) ⟨1,π⟩ := by
  refine ⟨pi_pos.le, fun _ => abs_sin_le_one _, fun p q => ?_⟩
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos pi_pos, Prod.dist_eq, Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) pi_pos.le

private lemma latCos : Good (fun p => Real.cos (π*p.1)) ⟨1,π⟩ := by
  refine ⟨pi_pos.le, fun _ => abs_cos_le_one _, fun p q => ?_⟩
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos pi_pos, Prod.dist_eq, Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) pi_pos.le

private lemma lonSin : Good (fun p => Real.sin (2*π*p.2)) ⟨1,2*π⟩ := by
  have hp : 0 < 2 * π := by positivity
  refine ⟨hp.le, fun _ => abs_sin_le_one _, fun p q => ?_⟩
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos hp, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le

private lemma lonCos : Good (fun p => Real.cos (2*π*p.2)) ⟨1,2*π⟩ := by
  have hp : 0 < 2 * π := by positivity
  refine ⟨hp.le, fun _ => abs_cos_le_one _, fun p q => ?_⟩
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos hp, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le

private lemma dotBound (x : Point) : Good (fun p => dot x (sphere p)) (capDot x) :=
  (((constCap x.1).mul (latSin.mul lonCos)).add
    ((constCap x.2.1).mul (latSin.mul lonSin))).add ((constCap x.2.2).mul latCos)

private lemma sqBound (x : Point) : Good (fun p => sqDist x (sphere p)) (capSq x) := by
  simp only [sqDist, unit]
  exact (constCap _).sub ((constCap 2).mul (dotBound x))

private lemma integrandBound (x y : Point) (hx : dot x x < 1) (hy : 1 < dot y y) :
    Good (integrand x y) (integrandCap x y) := by
  obtain ⟨ha, hb⟩ := gapBound x hx.ne
  obtain ⟨hc, hd⟩ := gapBound y hy.ne'
  have hj := (constCap (2*π^2)).mul latSin
  have dr := (sqBound y).recip hc hd
  have hw := (constCap 1).sub ((constCap ((dot y y - 1)^2)).mul (dr.mul dr))
  have hr := (sqBound x).root ha hb
  have hi := (constCap 2).mul (hr.recip (Real.sqrt_pos.2 ha) (fun p => Real.sqrt_le_sqrt (hb p)))
  have hl := ((hr.sub (dotBound x)).add (constCap 1)).logarithm
    (show 0 < (1-dot x x)/2 by linarith) (by
      intro p
      have hp := ha.trans_le (hb p)
      rw [sqDist, unit] at hp
      linarith [Real.sqrt_nonneg (sqDist x (sphere p))])
  have h := (hj.mul hw).mul (hi.sub hl)
  have he : integrand x y = fun p =>
      2 * π^2 * Real.sin (π*p.1) *
      (1 - (dot y y - 1)^2 * ((sqDist y (sphere p))⁻¹ * (sqDist y (sphere p))⁻¹)) *
      (2 * (√(sqDist x (sphere p)))⁻¹ -
        Real.log (√(sqDist x (sphere p)) - dot x (sphere p) + 1)) := by
    funext p
    simp only [integrand, div_eq_mul_inv, inv_pow, ← sq]
  rw [he]
  exact h

private lemma mesh {N : ℕ} (hn : 0 < N) {C : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |s - t| ≤ (N:ℝ)⁻¹ → |f s - g t| ≤ C) :
    |(∫ s in (0:ℝ)..1, f s) - average N g| ≤ C := by
  let a (i : ℕ) := (i:ℝ) / N
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have split : (∑ i ∈ range N, ∫ s in a i..a (i+1), f s) = ∫ s in (0:ℝ)..1, f s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _)]
    simp [a, np.ne']
  rw [← split, average, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have val : (∑ _i ∈ range N, C * (N:ℝ)⁻¹) = C := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  refine (Finset.sum_le_sum ?_).trans val.le
  intro i hi
  have ih : ((i:ℝ) + 1) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have al : 0 ≤ a i := by unfold a; positivity
  have ar : a (i+1) ≤ 1 := by simpa [a, div_le_iff₀ np] using ih
  have delta : a (i+1) - a i = (N:ℝ)⁻¹ := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have am : a i ≤ a (i+1) := sub_nonneg.mp (delta.symm ▸ inv_nonneg.mpr np.le)
  change |(∫ s in a i..a (i+1), f s) - g (a i) * (N:ℝ)⁻¹| ≤ C * (N:ℝ)⁻¹
  have hc : (∫ _s in a i..a (i+1), g (a i)) = g (a i) * (N:ℝ)⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, delta, mul_comm]
  rw [← hc, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a i) (b := a (i+1)) (f := fun s => f s - g (a i)) (C := C) (by
      intro s hs
      rw [Set.uIoc_of_le am] at hs
      rw [Real.norm_eq_abs]
      apply h s ⟨al.trans hs.1.le, hs.2.trans ar⟩ _ ⟨al, am.trans ar⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le), ← delta]
      exact sub_le_sub hs.2 le_rfl)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr am), delta] at bound

private lemma rate (x y : Point) (hx : dot x x < 1) (hy : 1 < dot y y) :
    ∀ n : ℕ, |surface x y - grid x y n| ≤ errorConstant x y * (1/2:ℝ)^n := by
  have hb := integrandBound x y hx hy
  let K : NNReal := ⟨errorConstant x y, hb.pos⟩
  have H : LipschitzWith K (integrand x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq]
    exact hb.diff _ _
  intro n
  have hp : (0:ℕ) < 2^n := by positivity
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun u v => integrand x y (u,v)) H.continuous 0 1
  apply mesh hp hc
  intro s _ t _ hst
  have hc' : Continuous (fun u => integrand x y (s, u)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  apply mesh hp hc'
  intro u _ v _ huv
  have h := hb.diff (s,u) (t,v)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hb.pos)
  simpa [one_div] using max_le hst huv

private lemma expansion (x y : Point) (C : ℝ)
    (h : ∀ n : ℕ, |surface x y - grid x y n| ≤ C * (1/2:ℝ)^n) :
    Summable (fun n => |block x y n|) ∧ HasSum (block x y) (surface x y - grid x y 0) := by
  have hg : Summable (fun n : ℕ => C * (1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have he := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h hg
  have hb : Summable (fun n => |block x y n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (((summable_nat_add_iff 1).2 he).add he)
    intro n
    exact (abs_sub_le _ (surface x y) _).trans (le_of_eq (by rw [abs_sub_comm (grid x y (n+1))]))
  refine ⟨hb, (hasSum_iff_tendsto_nat_of_summable_norm (by simpa [Real.norm_eq_abs] using hb)).2 ?_⟩
  have ht : Tendsto (grid x y) atTop (𝓝 (surface x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, abs_sub_comm (surface x y)] using he.tendsto_atTop_zero
  simp only [block, Finset.sum_range_sub]
  exact ht.sub_const _

end
end OMA.S_mo_488766

open OMA.S_mo_488766 in
theorem OMA.solution : type_of% @OMA.S_mo_488766.main := by
  intro x y hx hy
  have h := rate x y hx hy
  obtain ⟨a,b⟩ := expansion x y _ h
  have zero : grid x y 0 = 0 := by simp [grid, average, integrand]
  rw [zero, sub_zero] at b
  have hb := integrandBound x y hx hy
  have hc : LipschitzWith ⟨errorConstant x y, hb.pos⟩ (integrand x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq]
    exact hb.diff _ _
  exact ⟨hc.continuous, a, b, h⟩
