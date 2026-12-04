import OMAStatements.S_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
noncomputable def eps : ℝ := 1 / 1000

noncomputable def sp (k : ℕ) (x : V) : ℝ := ∑ i, x i ^ k
noncomputable def s (x : V) : ℝ := sp 2 x
noncomputable def p (x : V) : ℝ := sp 8 x
noncomputable def mix (k : ℕ) (x h : V) : ℝ := ∑ i, x i ^ k * h i
noncomputable def mixSq (k : ℕ) (x h : V) : ℝ := ∑ i, x i ^ k * h i ^ 2

noncomputable def q (x : V) : ℝ := (1 - eps) * s x + eps * (p x / s x ^ 3)
noncomputable def gauge (x : V) : ℝ := Real.sqrt (q x)

lemma eps_pos : 0 < eps := by norm_num [eps]
lemma eps_lt_one : eps < 1 := by norm_num [eps]

lemma s_nonneg (x : V) : 0 ≤ s x := by
  unfold s sp
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)
lemma sq_le_s (x : V) (i : Fin 3) : x i ^ 2 ≤ s x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

lemma s_pos {x : V} (hx : x ≠ 0) : 0 < s x := by
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hi
  exact (sq_pos_of_ne_zero hi).trans_le (sq_le_s x i)

lemma p_nonneg (x : V) : 0 ≤ p x := by
  unfold p sp
  exact Finset.sum_nonneg fun i _ => by positivity

lemma sp_smul (k : ℕ) (c : ℝ) (x : V) : sp k (c • x) = c ^ k * sp k x := by
  simp [sp, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma p_bound (x : V) : p x ≤ s x ^ 4 := by
  calc
    p x ≤ ∑ i : Fin 3, s x ^ 3 * x i ^ 2 := by
      unfold p sp
      apply Finset.sum_le_sum
      intro i _
      rw [show x i ^ 8 = (x i ^ 2) ^ 3 * x i ^ 2 by ring]
      gcongr
      exact sq_le_s x i
    _ = s x ^ 4 := by rw [← Finset.mul_sum]; change s x ^ 3 * s x = _; ring

lemma q_smul (c : ℝ) (x : V) : q (c • x) = c ^ 2 * q x := by
  by_cases hc : c = 0
  · simp [hc, q, p, s, sp]
  by_cases hx : x = 0
  · simp [hx, q, p, s, sp]
  unfold q s p
  simp only [sp_smul]
  field_simp [hc, show sp 2 x ≠ 0 from (s_pos hx).ne']

lemma q_zero : q 0 = 0 := by simp [q, s, p, sp]

lemma q_le_s (x : V) : q x ≤ s x := by
  by_cases hx : x = 0
  · simp [hx, q_zero, s, sp]
  have h : p x / s x ^ 3 ≤ s x := (div_le_iff₀ (pow_pos (s_pos hx) _)).2 (by
    rw [show s x * s x ^ 3 = s x ^ 4 by ring]
    exact p_bound x)
  unfold q
  nlinarith [mul_le_mul_of_nonneg_left h eps_pos.le]

lemma q_pos {x : V} (hx : x ≠ 0) : 0 < q x := by
  have h := mul_pos (sub_pos.mpr eps_lt_one) (s_pos hx)
  have hp := mul_nonneg eps_pos.le (div_nonneg (p_nonneg x) (pow_nonneg (s_nonneg x) 3))
  exact add_pos_of_pos_of_nonneg h hp

lemma q_nonneg (x : V) : 0 ≤ q x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [q_zero]
  · exact (q_pos h).le

lemma gauge_sq (x : V) : gauge x ^ 2 = q x := Real.sq_sqrt (q_nonneg x)
lemma gauge_nonneg (x : V) : 0 ≤ gauge x := Real.sqrt_nonneg _
lemma gauge_pos {x : V} (hx : x ≠ 0) : 0 < gauge x := Real.sqrt_pos.2 (q_pos hx)
lemma gauge_zero : gauge 0 = 0 := by simp [gauge, q_zero]

lemma gauge_smul (c : ℝ) (x : V) : gauge (c • x) = |c| * gauge x := by
  unfold gauge
  rw [q_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma q_coordinate (x : V) (i : Fin 3) : x i ^ 2 ≤ q x := by
  by_cases hx : x = 0
  · simp [hx, q_zero]
  let u := x i ^ 2 / s x
  have hs := s_pos hx
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hs.le
  have hu1 : u ≤ 1 := (div_le_one hs).2 (sq_le_s x i)
  have hprod : 0 ≤ (1 - u) * (1 - eps * (1 + u + u^2 + u^3)) := by
    have h2 : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu1 2
    have h3 : u ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu1 3
    exact mul_nonneg (sub_nonneg.mpr hu1) (by norm_num [eps]; linarith)
  have hpoly : u ≤ (1 - eps) + eps * u ^ 4 := by nlinarith only [hprod]
  have hp : x i ^ 8 ≤ p x := by
    unfold p sp
    exact Finset.single_le_sum (f := fun j => x j ^ 8)
      (fun j _ => by positivity) (mem_univ i)
  have huu : u * s x = x i ^ 2 := div_mul_cancel₀ _ hs.ne'
  have hpow : u ^ 4 * s x = x i ^ 8 / s x ^ 3 := by
    dsimp [u]
    field_simp [hs.ne']
  calc
    x i ^ 2 = u * s x := huu.symm
    _ ≤ ((1 - eps) + eps * u ^ 4) * s x := mul_le_mul_of_nonneg_right hpoly hs.le
    _ = (1 - eps) * s x + eps * (x i ^ 8 / s x ^ 3) := by rw [add_mul, mul_assoc, hpow]
    _ ≤ q x := by
      unfold q
      gcongr
      exact eps_pos.le

lemma analytic_sp (k : ℕ) (x : V) : AnalyticAt ℝ (sp k) x := by
  unfold sp
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt x).pow k

lemma analytic_q {x : V} (hx : x ≠ 0) : AnalyticAt ℝ q x := by
  have hs : AnalyticAt ℝ s x := analytic_sp 2 x
  have hp : AnalyticAt ℝ p x := analytic_sp 8 x
  unfold q
  exact (analyticAt_const.mul hs).add
    (analyticAt_const.mul (hp.div (hs.pow 3) (pow_ne_zero _ (s_pos hx).ne')))

lemma smooth_gauge : ContDiffOn ℝ (⊤ : ℕ∞) gauge ({0} : Set V)ᶜ := by
  intro x hx
  have h : x ≠ 0 := hx
  exact ((analytic_q h).contDiffAt.sqrt (ne_of_gt (q_pos h))).contDiffWithinAt

lemma q_cont : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : V => 0) (h := s) (by simp [q_zero])
      (by
        have h := (analytic_sp 2 (0 : V)).continuousAt.tendsto
        change Tendsto (sp 2) (𝓝 0) (𝓝 (q 0))
        simpa only [show sp 2 (0 : V) = 0 by simp [sp], q_zero] using h)
      (Eventually.of_forall q_nonneg) (Eventually.of_forall q_le_s)
  · exact (analytic_q hx).continuousAt

end OMA.X_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

noncomputable def path (x h : V) (t : ℝ) : V := x + t • h

lemma hasDeriv_sp (k : ℕ) (x h : V) (t : ℝ) :
    HasDerivAt (fun z => sp k (path x h z)) ((k : ℝ) * mix (k - 1) (path x h t) h) t := by
  rw [mix, Finset.mul_sum]
  unfold sp
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hh := ((hasDerivAt_mul_const (x := t) (h i)).const_add (x i)).fun_pow k
  simpa only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hh

lemma hasDeriv_mix (k : ℕ) (x h : V) (t : ℝ) :
    HasDerivAt (fun z => mix k (path x h z) h) ((k : ℝ) * mixSq (k - 1) (path x h t) h) t := by
  rw [mixSq, Finset.mul_sum]
  unfold mix
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hh := (((hasDerivAt_mul_const (x := t) (h i)).const_add (x i)).fun_pow k).mul_const (h i)
  simpa only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc] using hh

noncomputable def first (x h : V) : ℝ :=
  (1 - eps) * (2 * mix 1 x h) + eps *
    (8 * mix 7 x h / s x ^ 3 - 6 * p x * mix 1 x h / s x ^ 4)

noncomputable def second (x h : V) : ℝ :=
  (1 - eps) * s h + eps *
    (28 * mixSq 6 x h / s x ^ 3 - 48 * mix 7 x h * mix 1 x h / s x ^ 4 -
      3 * p x * s h / s x ^ 4 + 24 * p x * (mix 1 x h) ^ 2 / s x ^ 5)

lemma hasDeriv_q (x h : V) (t : ℝ) (hx : path x h t ≠ 0) :
    HasDerivAt (fun z => q (path x h z)) (first (path x h t) h) t := by
  have hs : HasDerivAt (fun z => s (path x h z)) (2 * mix 1 (path x h t) h) t := by
    simpa [s] using hasDeriv_sp 2 x h t
  have hp : HasDerivAt (fun z => p (path x h z)) (8 * mix 7 (path x h t) h) t := by
    simpa [p] using hasDeriv_sp 8 x h t
  have hn := (s_pos hx).ne'
  unfold first q
  convert (hs.const_mul (1 - eps)).add
    ((hp.fun_div (hs.pow 3) (pow_ne_zero 3 hn)).const_mul eps) using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.mul_apply]; field_simp [hn]; ring)

lemma hasDeriv_first (x h : V) (t : ℝ) (hx : path x h t ≠ 0) :
    HasDerivAt (fun z => first (path x h z) h) (2 * second (path x h t) h) t := by
  have hs : HasDerivAt (fun z => s (path x h z)) (2 * mix 1 (path x h t) h) t := by
    simpa [s] using hasDeriv_sp 2 x h t
  have hp : HasDerivAt (fun z => p (path x h z)) (8 * mix 7 (path x h t) h) t := by
    simpa [p] using hasDeriv_sp 8 x h t
  have ha : HasDerivAt (fun z => mix 1 (path x h z) h) (s h) t := by
    simpa [mixSq, s, sp] using hasDeriv_mix 1 x h t
  have hc : HasDerivAt (fun z => mix 7 (path x h z) h)
      (7 * mixSq 6 (path x h t) h) t := by
    simpa using hasDeriv_mix 7 x h t
  have hn := (s_pos hx).ne'
  unfold second first
  convert ((ha.const_mul 2).const_mul (1 - eps)).add
    ((((hc.const_mul 8).fun_div (hs.pow 3) (pow_ne_zero 3 hn)).sub
      (((hp.const_mul 6).mul ha).fun_div (hs.pow 4) (pow_ne_zero 4 hn))).const_mul eps) using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.mul_apply]; field_simp [hn]; ring)

lemma path_cont (x h : V) : Continuous (path x h) := by
  unfold path
  fun_prop

lemma second_deriv (x h : V) (t : ℝ) (hx : path x h t ≠ 0) :
    deriv (deriv (fun z => q (path x h z))) t = 2 * second (path x h t) h := by
  have hnon : ∀ᶠ z in 𝓝 t, path x h z ≠ 0 :=
    (path_cont x h).continuousAt.eventually_ne hx
  have he : deriv (fun z => q (path x h z)) =ᶠ[𝓝 t] (fun z => first (path x h z) h) :=
    hnon.mono fun z hz => (hasDeriv_q x h z hz).deriv
  rw [he.deriv_eq, (hasDeriv_first x h t hx).deriv]

lemma sp_even_bound (x : V) (k : ℕ) : sp (2 * (k + 1)) x ≤ s x ^ (k + 1) := by
  unfold sp
  calc
    ∑ i : Fin 3, x i ^ (2 * (k + 1)) ≤ ∑ i : Fin 3, s x ^ k * x i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_mul, pow_succ]
      gcongr
      exact sq_le_s x i
    _ = s x ^ (k + 1) := by rw [← Finset.mul_sum, pow_succ]; rfl

lemma mix_one_sq (x h : V) : mix 1 x h ^ 2 ≤ s x * s h := by
  simpa [mix, s, sp] using Finset.sum_mul_sq_le_sq_mul_sq univ x h

lemma mix_seven_sq (x h : V) : mix 7 x h ^ 2 ≤ s x ^ 7 * s h := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => x i ^ 7) h
  simp only [← pow_mul] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (sp_even_bound x 6) (s_nonneg h))

lemma mix_prod (x h : V) : mix 7 x h * mix 1 x h ≤ s x ^ 4 * s h := by
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg (s_nonneg x) _) (s_nonneg h))
  calc
    (mix 7 x h * mix 1 x h) ^ 2 ≤ (s x ^ 7 * s h) * (s x * s h) := by
      rw [mul_pow]
      exact mul_le_mul (mix_seven_sq x h) (mix_one_sq x h) (sq_nonneg _)
        (mul_nonneg (pow_nonneg (s_nonneg x) _) (s_nonneg h))
    _ = (s x ^ 4 * s h) ^ 2 := by ring

lemma second_pos {x h : V} (hx : x ≠ 0) (hh : h ≠ 0) : 0 < second x h := by
  have hs := s_pos hx
  have hb := s_pos hh
  have hcross : mix 7 x h * mix 1 x h / s x ^ 4 ≤ s h := by
    apply (div_le_iff₀ (pow_pos hs _)).2
    exact (mix_prod x h).trans_eq (mul_comm _ _)
  have hp : p x * s h / s x ^ 4 ≤ s h := by
    apply (div_le_iff₀ (pow_pos hs _)).2
    exact (mul_le_mul_of_nonneg_right (p_bound x) hb.le).trans_eq (mul_comm _ _)
  have hd : 0 ≤ mixSq 6 x h := by
    unfold mixSq
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hd' : 0 ≤ 28 * mixSq 6 x h / s x ^ 3 := by positivity
  have hl : 0 ≤ 24 * p x * mix 1 x h ^ 2 / s x ^ 5 := by
    have := p_nonneg x
    positivity
  unfold second
  have hu : 0 < (1 - 52 * eps) * s h := mul_pos (by norm_num [eps]) hb
  have hv : -51 * s h ≤ 28 * mixSq 6 x h / s x ^ 3 -
      48 * mix 7 x h * mix 1 x h / s x ^ 4 - 3 * p x * s h / s x ^ 4 +
      24 * p x * mix 1 x h ^ 2 / s x ^ 5 := by
    rw [mul_assoc (48 : ℝ), mul_div_assoc (48 : ℝ), mul_assoc (3 : ℝ),
      mul_div_assoc (3 : ℝ)]
    linarith
  have hw := mul_le_mul_of_nonneg_left hv eps_pos.le
  linarith

end OMA.X_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

noncomputable def osculating (x : V) : M := Matrix.of fun i j =>
  (if i = j then (1 - eps) + eps * (28 * x i ^ 6 / s x ^ 3 - 3 * p x / s x ^ 4) else 0) +
    eps * (-24 * (x i ^ 7 * x j + x i * x j ^ 7) / s x ^ 4 +
      24 * p x * x i * x j / s x ^ 5)

lemma osculating_symm (x : V) : (osculating x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, osculating, of_apply]
  by_cases hij : i = j
  · subst j
    rfl
  · rw [if_neg (Ne.symm hij), if_neg hij]
    ring

set_option maxHeartbeats 1000000 in
lemma osculating_quad (x h : V) : quad (osculating x) h = second x h := by
  simp only [quad, osculating, of_apply, mulVec, dotProduct, second,
    mix, mixSq, Fin.sum_univ_three]
  rw [show s h = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 by simp [s, sp, Fin.sum_univ_three]]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
  ring

lemma osculating_pos {x : V} (hx : x ≠ 0) : (osculating x).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (osculating_symm x) fun h hh => by
    rw [star_trivial]
    change 0 < quad (osculating x) h
    rw [osculating_quad]
    exact second_pos hx hh

lemma simplex_term (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 6 * u - 56 * u ^ 3 + 66 * u ^ 4 ∧
      (u ≠ 0 → 0 < 6 * u - 56 * u ^ 3 + 66 * u ^ 4) := by
  have h : 0 < 6 - 56 * u ^ 2 + 66 * u ^ 3 := by
    have hsq := mul_nonneg (sq_nonneg (u - 56 / 99))
      (show 0 ≤ 66 * u + 56 / 3 by linarith)
    nlinarith only [hsq]
  have he : 6 * u - 56 * u ^ 3 + 66 * u ^ 4 = u * (6 - 56 * u ^ 2 + 66 * u ^ 3) := by ring
  rw [he]
  exact ⟨mul_nonneg hu h.le, fun h0 => mul_pos (lt_of_le_of_ne hu (Ne.symm h0)) h⟩

set_option maxHeartbeats 1000000 in
lemma osculating_trace_formula {x : V} (hx : x ≠ 0) :
    (osculating x).trace = 3 - eps / 2 * (∑ i : Fin 3,
      (6 * (x i ^ 2 / s x) - 56 * (x i ^ 2 / s x) ^ 3 + 66 * (x i ^ 2 / s x) ^ 4)) := by
  have hs := (s_pos hx).ne'
  have hsx : s x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [s, sp, Fin.sum_univ_three]
  have hpx : p x = x 0 ^ 8 + x 1 ^ 8 + x 2 ^ 8 := by simp [p, sp, Fin.sum_univ_three]
  simp only [Matrix.trace, Matrix.diag, osculating, of_apply, Fin.sum_univ_three, if_true]
  field_simp [hs]
  rw [hsx, hpx]
  <;> ring

lemma osculating_trace {x : V} (hx : x ≠ 0) : (osculating x).trace < 3 := by
  rw [osculating_trace_formula hx]
  have h (i : Fin 3) := simplex_term (x i ^ 2 / s x)
    (div_nonneg (sq_nonneg _) (s_nonneg _))
  have hix : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i, hi⟩ := hix
  have hsum : 0 < ∑ j : Fin 3,
      (6 * (x j ^ 2 / s x) - 56 * (x j ^ 2 / s x) ^ 3 + 66 * (x j ^ 2 / s x) ^ 4) :=
    Finset.sum_pos' (fun j _ => (h j).1)
      ⟨i, mem_univ i, (h i).2 (div_ne_zero (pow_ne_zero 2 hi) (s_pos hx).ne')⟩
  linarith [mul_pos (div_pos eps_pos (by norm_num : (0 : ℝ) < 2)) hsum]

end OMA.X_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

lemma line_convex (x h : V) (hh : h ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun t => q (path x h t)) := by
  refine strictConvexOn_univ_of_deriv2_pos (q_cont.comp (path_cont x h)) fun t => ?_
  change 0 < deriv (deriv (fun z => q (path x h z))) t
  by_cases hex : ∃ t₀, path x h t₀ = 0
  · obtain ⟨t₀, ht₀⟩ := hex
    have hline : (fun z => q (path x h z)) = fun z => (z - t₀) ^ 2 * q h := by
      funext z
      rw [show path x h z = (z - t₀) • h by
        ext i
        have he := congrFun ht₀ i
        change x i + t₀ * h i = 0 at he
        change x i + z * h i = (z - t₀) * h i
        linarith, q_smul]
    have hd (z : ℝ) : HasDerivAt (fun u => (u - t₀) ^ 2 * q h) (2 * (z - t₀) * q h) z := by
      simpa using (((hasDerivAt_id' z).sub_const t₀).fun_pow 2).mul_const (q h)
    have hdd : HasDerivAt (fun z => 2 * (z - t₀) * q h) (2 * q h) t := by
      simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul 2).mul_const (q h)
    rw [hline]
    rw [show deriv (fun z => (z - t₀) ^ 2 * q h) = fun z => 2 * (z - t₀) * q h from
      funext fun z => (hd z).deriv, hdd.deriv]
    exact mul_pos (by norm_num) (q_pos hh)
  · rw [second_deriv x h t (fun ht => hex ⟨t, ht⟩)]
    exact mul_pos (by norm_num) (second_pos (fun ht => hex ⟨t, ht⟩) hh)

lemma q_strict_convex : StrictConvexOn ℝ Set.univ q := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hh : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h := (line_convex x (y - x) hh).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≠ 1) ha hb hab
  have hcomb : path x (y - x) (a • (0 : ℝ) + b • 1) = a • x + b • y := by
    ext i
    simp only [path, smul_eq_mul, mul_zero, mul_one, zero_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    linear_combination -(x i) * hab
  change q (path x (y - x) (a • (0 : ℝ) + b • 1)) <
    a • q (path x (y - x) 0) + b • q (path x (y - x) 1) at h
  rw [hcomb] at h
  simpa [path, add_sub_cancel_right, add_sub_cancel, add_comm] using h

lemma gauge_le_one_iff (x : V) : gauge x ≤ 1 ↔ q x ≤ 1 := by
  rw [← gauge_sq x]
  simpa using (sq_le_sq₀ (gauge_nonneg x) zero_le_one).symm

lemma gauge_triangle (x y : V) : gauge (x + y) ≤ gauge x + gauge y := by
  by_cases hx : x = 0
  · simp [hx, gauge_zero]
  by_cases hy : y = 0
  · simp [hy, gauge_zero]
  have hxp := gauge_pos hx
  have hyp := gauge_pos hy
  let u := (gauge x)⁻¹ • x
  let v := (gauge y)⁻¹ • y
  let c := gauge x + gauge y
  have hc : 0 < c := add_pos hxp hyp
  have hu : gauge u = 1 := by
    dsimp [u]
    rw [gauge_smul, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
  have hv : gauge v = 1 := by
    dsimp [v]
    rw [gauge_smul, abs_of_pos (inv_pos.mpr hyp), inv_mul_cancel₀ hyp.ne']
  have hqu : q u = 1 := by rw [← gauge_sq, hu, one_pow]
  have hqv : q v = 1 := by rw [← gauge_sq, hv, one_pow]
  let a := gauge x / c
  let b := gauge y / c
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div]
    exact div_self hc.ne'
  have hbound := q_strict_convex.convexOn.2 (Set.mem_univ u) (Set.mem_univ v)
    (div_nonneg hxp.le hc.le) (div_nonneg hyp.le hc.le) hab
  rw [hqu, hqv, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab] at hbound
  have he : a • u + b • v = c⁻¹ • (x + y) := by
    dsimp [a, b, u, v]
    rw [smul_smul, smul_smul, smul_add]
    rw [show gauge x / c * (gauge x)⁻¹ = c⁻¹ by field_simp [hc.ne', hxp.ne']]
    rw [show gauge y / c * (gauge y)⁻¹ = c⁻¹ by field_simp [hc.ne', hyp.ne']]
  rw [he] at hbound
  have hg := (gauge_le_one_iff _).2 hbound
  rw [gauge_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one] at hg
  exact hg

lemma gauge_midpoint (x y : V) (hx : gauge x ≤ 1) (hy : gauge y ≤ 1) (hne : x ≠ y) :
    gauge ((1 / 2 : ℝ) • (x + y)) < 1 := by
  have h := q_strict_convex.2 (Set.mem_univ x) (Set.mem_univ y) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [← smul_add, smul_eq_mul, smul_eq_mul] at h
  have hq : q ((1 / 2 : ℝ) • (x + y)) < 1 := by
    linarith [(gauge_le_one_iff _).mp hx, (gauge_le_one_iff _).mp hy]
  rw [← gauge_sq] at hq
  nlinarith only [hq, gauge_nonneg ((1 / 2 : ℝ) • (x + y))]

end OMA.X_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

@[simp] lemma path_zero (x h : V) : path x h 0 = x := by simp [path]

lemma path_one (x h : V) : path x h 1 = x + h := by simp [path]

set_option maxHeartbeats 1000000 in
lemma quad_line {x : V} (hx : x ≠ 0) (h : V) (t : ℝ) :
    quad (osculating x) (path x h t) = q x + t * first x h + t ^ 2 * second x h := by
  have hs : s (path x h t) = s x + 2 * t * mix 1 x h + t ^ 2 * s h := by
    simp [s, sp, mix, path, Fin.sum_univ_three]
    ring
  have h₁ : mix 1 x (path x h t) = s x + t * mix 1 x h := by
    simp [s, sp, mix, path, Fin.sum_univ_three]
    ring
  have h₇ : mix 7 x (path x h t) = p x + t * mix 7 x h := by
    simp [p, sp, mix, path, Fin.sum_univ_three]
    ring
  have h₆ : mixSq 6 x (path x h t) = p x + 2 * t * mix 7 x h + t ^ 2 * mixSq 6 x h := by
    simp [p, sp, mix, mixSq, path, Fin.sum_univ_three]
    ring
  rw [osculating_quad]
  unfold second first q
  rw [hs, h₁, h₇, h₆]
  field_simp [(s_pos hx).ne']
  <;> ring

lemma line_coeff (x h : V) {ps : FormalMultilinearSeries ℝ V ℝ}
    (hp : HasFPowerSeriesAt q ps x) (k : ℕ) :
    k.factorial • ps k (fun _ => h) = iteratedDeriv k (fun t => q (path x h t)) 0 := by
  let c : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  have htrans : HasFPowerSeriesAt (fun y => q (x + y)) ps 0 := by
    simpa [sub_eq_add_neg, add_comm] using hp.comp_sub (-x)
  have hline : HasFPowerSeriesAt (fun t => q (path x h t)) (ps.compContinuousLinearMap c) 0 := by
    have h0 : c 0 = 0 := map_zero c
    have htrans' : HasFPowerSeriesAt (fun y => q (x + y)) ps (c 0) := h0.symm ▸ htrans
    exact htrans'.compContinuousLinearMap
  obtain ⟨r, hr⟩ := hline
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hr.factorial_smul]
  change k.factorial • ps k (fun _ => h) = k.factorial • ps k (fun _ => c 1)
  simp [c]

lemma second_coeff {x : V} (hx : x ≠ 0) (h : V)
    {ps : FormalMultilinearSeries ℝ V ℝ} (hp : HasFPowerSeriesAt q ps x) :
    ps 2 (fun _ => h) = second x h := by
  have h₂ := line_coeff x h hp 2
  rw [iteratedDeriv_succ', iteratedDeriv_one, second_deriv x h 0 (by simpa using hx),
    path_zero] at h₂
  norm_num [nsmul_eq_mul] at h₂
  linarith

lemma first_coeff {x : V} (hx : x ≠ 0) (h : V)
    {ps : FormalMultilinearSeries ℝ V ℝ} (hp : HasFPowerSeriesAt q ps x) :
    ps 1 (fun _ => h) = first x h := by
  have h₁ := line_coeff x h hp 1
  simpa [iteratedDeriv_one, (hasDeriv_q x h 0 (by simpa using hx)).deriv, path_zero] using h₁

lemma quadratic_contact {x : V} (hx : x ≠ 0) :
    IsLittleO (𝓝 x) (fun y => q y - quad (osculating x) y) (fun y => ‖y - x‖ ^ 2) := by
  obtain ⟨ps, hp⟩ := analytic_q hx
  have he (h : V) : ps.partialSum 3 h = quad (osculating x) (x + h) := by
    simp only [FormalMultilinearSeries.partialSum, sum_range_succ, sum_range_zero, zero_add]
    rw [hp.coeff_zero, first_coeff hx h hp, second_coeff hx h hp, ← path_one, quad_line hx]
    ring
  have hO := (hp.isBigO_sub_partialSum_pow 3).congr_left (fun h => by rw [he])
  have ho := hO.trans_isLittleO
    (isLittleO_norm_pow_norm_pow (E' := V) (show (2 : ℕ) < 3 by decide))
  have ht : Tendsto (fun y : V => y - x) (𝓝 x) (𝓝 0) := by
    change Tendsto ((id : V → V) - fun _ : V => x) (𝓝 x) (𝓝 0)
    simpa only [Pi.sub_apply, id_eq, sub_self] using ((continuousAt_id (x := x)).sub (continuousAt_const (y := x))).tendsto
  exact (ho.comp_tendsto ht).congr_left fun y => by
    simp only [Function.comp_apply, add_sub_cancel]

lemma gauge_has_osculating (x : V) (hx : gauge x = 1) :
    ∃ A : M, IsOsculating gauge A x := by
  have hx0 : x ≠ 0 := fun h => by simp [h, gauge_zero] at hx
  refine ⟨osculating x, osculating_pos hx0, ?_⟩
  simpa only [gauge_sq] using quadratic_contact hx0

lemma quad_smul (A : M) (c : ℝ) (y : V) : quad A (c • y) = c ^ 2 * quad A y := by
  simp only [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma quadratic_even (A : M) (x h : V) (t : ℝ) :
    quad A (path x h t) + quad A (path x (-h) t) =
      2 * quad A x + 2 * t ^ 2 * quad A h := by
  simp only [quad, path, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg,
    dotProduct_add, add_dotProduct, dotProduct_neg, neg_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

lemma littleO_line {x : V} {f : V → ℝ}
    (hf : IsLittleO (𝓝 x) f (fun y => ‖y - x‖ ^ 2)) (h : V) :
    IsLittleO (𝓝 (0 : ℝ)) (fun t => f (path x h t)) (fun t => t ^ 2) := by
  have ht : Tendsto (path x h) (𝓝 0) (𝓝 x) := by
    simpa using ((path_cont x h).continuousAt (x := (0 : ℝ))).tendsto
  have he (t : ℝ) : ‖path x h t - x‖ ^ 2 = ‖h‖ ^ 2 * t ^ 2 := by
    rw [show path x h t - x = t • h by simp [path], norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hO : (fun t => ‖path x h t - x‖ ^ 2) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 :=
    (isBigO_const_mul_self (‖h‖ ^ 2) (fun t : ℝ => t ^ 2) _).congr_left fun t => (he t).symm
  exact (hf.comp_tendsto ht).trans_isBigO hO

lemma unique_quad {x : V} (hx : x ≠ 0) {A : M} (hA : IsOsculating gauge A x) (h : V) :
    quad A h = quad (osculating x) h := by
  have h₁ : IsLittleO (𝓝 x) (fun y => q y - quad A y) (fun y => ‖y - x‖ ^ 2) := by
    simpa only [gauge_sq] using hA.2
  let D := fun y : V => quad A y - quad (osculating x) y
  have hD : IsLittleO (𝓝 x) D (fun y => ‖y - x‖ ^ 2) :=
    ((quadratic_contact hx).sub h₁).congr_left fun y => by dsimp [D]; ring
  have hzero : D x = 0 := by
    have ht := (hD.def (c := 1) zero_lt_one).self_of_nhds
    simpa using ht
  have he (t : ℝ) : D (path x h t) + D (path x (-h) t) = (2 * D h) * t ^ 2 := by
    calc
      _ = (quad A (path x h t) + quad A (path x (-h) t)) -
          (quad (osculating x) (path x h t) + quad (osculating x) (path x (-h) t)) := by
        dsimp [D]
        ring
      _ = 2 * D x + (2 * D h) * t ^ 2 := by
        rw [quadratic_even, quadratic_even]
        dsimp [D]
        ring
      _ = _ := by rw [hzero]; ring
  have hl : IsLittleO (𝓝 (0 : ℝ)) (fun t => (2 * D h) * t ^ 2) (fun t => t ^ 2) :=
    ((littleO_line hD h).add (littleO_line hD (-h))).congr_left he
  by_contra hn
  have hn' : 2 * D h ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  have hbad := (isLittleO_const_mul_left_iff hn').mp hl
  have hbad' := hbad.mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
  refine isLittleO_irrefl ?_ hbad'
  have hevent : ∀ᶠ t in 𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  exact (hevent.mono fun t ht => pow_ne_zero 2 ht).frequently

end OMA.X_mo_219837

namespace OMA.X_mo_219837
open OMA.S_mo_219837 Matrix Finset Filter Asymptotics
open scoped Topology ContDiff Matrix

lemma quad_single (A : M) (i : Fin 3) : quad A (Pi.single i (1 : ℝ)) = A i i := by
  simp [quad, dotProduct_comm]

lemma trace_of_contact {x : V} (hx : x ≠ 0) {A : M} (hA : IsOsculating gauge A x) :
    A.trace < 3 := by
  have he : A.trace = (osculating x).trace := by
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [quad_single] using unique_quad hx hA (Pi.single i (1 : ℝ))
  rw [he]
  exact osculating_trace hx

lemma det_rpow_bound {A : M} (hA : A.PosDef) :
    A.det ^ (1 / 3 : ℝ) ≤ A.trace / 3 := by
  have ham := Real.geom_mean_le_arith_mean (univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) hA.1.eigenvalues
    (fun _ _ => zero_le_one) (by norm_num) (fun i _ => (hA.eigenvalues_pos i).le)
  rw [hA.1.det_eq_prod_eigenvalues, hA.1.trace_eq_sum_eigenvalues]
  simpa [Finset.sum_const] using ham

lemma all_coordinate_bound {A S : M} (hA : A.PosDef)
    (hfit : ∀ y, quad A y ≤ 1 → gauge (S *ᵥ y) ≤ 1) (y : V) (i : Fin 3) :
    (S *ᵥ y) i ^ 2 ≤ quad A y := by
  by_cases hy : y = 0
  · simp [hy, quad]
  have hpos : 0 < quad A y := by
    simpa only [quad, star_trivial] using hA.dotProduct_mulVec_pos hy
  let c := (Real.sqrt (quad A y))⁻¹
  have hcv : c ^ 2 = (quad A y)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hpos.le]
  have hscale : quad A (c • y) ≤ 1 := by
    rw [quad_smul, hcv, inv_mul_cancel₀ hpos.ne']
  have hb := q_coordinate (S *ᵥ (c • y)) i |>.trans
    ((gauge_le_one_iff _).mp (hfit _ hscale))
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, hcv, ← div_eq_inv_mul] at hb
  exact (div_le_one hpos).mp hb

lemma congruent_quad (A U : M) (y : V) :
    quad (Uᴴ * A * U) y = quad A (U *ᵥ y) := by
  simp only [quad, ← mulVec_mulVec, dotProduct_mulVec y Uᴴ, vecMul_conjTranspose, star_trivial]

lemma inverse_trace_le {B : M} (hB : B.PosDef)
    (hbound : ∀ (v : V) (i : Fin 3), v i ^ 2 ≤ quad B v) : (B⁻¹).trace ≤ 3 := by
  have hd (i : Fin 3) : B⁻¹ i i ≤ 1 := by
    let e : V := Pi.single i 1
    let v : V := B⁻¹ *ᵥ e
    have he : e ≠ 0 := by
      intro h
      have hi := congrFun h i
      simpa [e] using hi
    have hBv : B *ᵥ v = e := by
      rw [show v = B⁻¹ *ᵥ e from rfl, mulVec_mulVec,
        mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
    have hvi : v i = B⁻¹ i i := by simp [v, e]
    have hq : quad B v = B⁻¹ i i := by simp [quad, hBv, e, hvi]
    have hv := hbound v i
    rw [hvi, hq] at hv
    have hp : 0 < B⁻¹ i i := by
      have hpos : 0 < quad (B⁻¹) e := by
        simpa only [quad, star_trivial] using hB.inv.dotProduct_mulVec_pos he
      simpa only [e, quad_single] using hpos
    by_contra! hh
    nlinarith only [hv, mul_pos hp (sub_pos.mpr hh)]
  calc
    (B⁻¹).trace ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hd i
    _ = 3 := by norm_num

lemma no_fit {x : V} (hx : gauge x = 1) {A : M} (hA : IsOsculating gauge A x)
    (T : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hf : ∀ y, quad A y ≤ 1 → gauge ((T : M) *ᵥ y) ≤ 1) : False := by
  have hx0 : x ≠ 0 := fun h => by simp [h, gauge_zero] at hx
  have htrace := trace_of_contact hx0 hA
  have hdet : A.det < 1 := by
    have hh := (det_rpow_bound hA.1).trans_lt (show A.trace / 3 < 1 by linarith)
    exact (Real.rpow_lt_one_iff' hA.1.det_pos.le (by norm_num)).mp hh
  let U : M := ↑(T⁻¹)
  let B : M := Uᴴ * A * U
  have hU : U.det = 1 := Matrix.SpecialLinearGroup.det_coe _
  have hTU : (T : M) * U = 1 := by
    change (T : M) * (↑(T⁻¹) : M) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hUp : Function.Injective U.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det U).mpr (hU.symm ▸ isUnit_one))
  have hB : B.PosDef := hA.1.conjTranspose_mul_mul_same hUp
  have hBd : B.det = A.det := by
    simp [B, Matrix.det_mul, hU]
  have hbound (v : V) (i : Fin 3) : v i ^ 2 ≤ quad B v := by
    have hb := all_coordinate_bound hA.1 hf (U *ᵥ v) i
    rw [mulVec_mulVec, hTU, one_mulVec] at hb
    exact (congruent_quad A U v).symm ▸ hb
  have ht := inverse_trace_le hB hbound
  have hz := (det_rpow_bound hB.inv).trans (show (B⁻¹).trace / 3 ≤ 1 by linarith)
  have hz' : (B⁻¹).det ^ (1 / 3 : ℝ) ≤ (1 : ℝ) ^ (1 / 3 : ℝ) := by
    simpa only [Real.one_rpow] using hz
  have hdinv := (Real.rpow_le_rpow_iff hB.inv.det_pos.le zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 3)).mp hz'
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hBd, inv_le_one₀ hA.1.det_pos] at hdinv
  exact hdet.not_ge hdinv

end OMA.X_mo_219837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219837.main) := by
  intro hm
  open OMA.X_mo_219837 in
  obtain ⟨x, hx, A, hA, T, hT⟩ := hm 3 (by decide) gauge smooth_gauge
    (fun _ hx => gauge_pos hx) gauge_zero gauge_smul gauge_triangle gauge_midpoint gauge_has_osculating
  exact OMA.X_mo_219837.no_fit hx hA T hT
