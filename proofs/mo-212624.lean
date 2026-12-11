import OMAStatements.S_mo_212624

open OMA.S_mo_212624 MeasureTheory
open scoped BigOperators

private lemma L_continuous {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p : Profile} (hp : Continuous p) : Continuous (L f g p) := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hp1 : Continuous (fun s => (p s).1) := continuous_fst.comp hp
  have hp2 : Continuous (fun s => (p s).2) := continuous_snd.comp hp
  have h1 : Continuous (fun s => 2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) :=
    ((continuous_const.mul hdf).mul hp1).add (hdg.mul (hp1.add hp2))
  have h2 : Continuous (fun s => 2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) :=
    ((continuous_const.mul hdg).mul hp2).add (hdf.mul (hp1.add hp2))
  refine Continuous.prodMk ?_ ?_
  · exact intervalIntegral.continuous_primitive (fun a b => h1.intervalIntegrable a b) 0
  · exact intervalIntegral.continuous_primitive (fun a b => h2.intervalIntegrable a b) 0

private lemma L_iter_continuous {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p : Profile} (hp : Continuous p) : ∀ n : ℕ, Continuous ((L f g)^[n] p)
  | 0 => hp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact L_continuous hf hg (L_iter_continuous hf hg hp n)

private lemma L_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p q : Profile} (hp : Continuous p) (hq : Continuous q) :
    L f g (p + q) = L f g p + L f g q := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hp1 : Continuous (fun s => (p s).1) := continuous_fst.comp hp
  have hp2 : Continuous (fun s => (p s).2) := continuous_snd.comp hp
  have hq1 : Continuous (fun s => (q s).1) := continuous_fst.comp hq
  have hq2 : Continuous (fun s => (q s).2) := continuous_snd.comp hq
  funext t
  refine Prod.ext ?_ ?_
  · change (∫ s in (0 : ℝ)..t,
        2 * deriv f s * ((p s).1 + (q s).1) + deriv g s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
      (∫ s in (0 : ℝ)..t, 2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) +
      (∫ s in (0 : ℝ)..t, 2 * deriv f s * (q s).1 + deriv g s * ((q s).1 + (q s).2))
    have hsplit : ∀ s,
        2 * deriv f s * ((p s).1 + (q s).1) + deriv g s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2)) =
        (2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) +
        (2 * deriv f s * (q s).1 + deriv g s * ((q s).1 + (q s).2)) := fun s => by ring
    simp_rw [hsplit]
    exact intervalIntegral.integral_add
      ((((continuous_const.mul hdf).mul hp1).add (hdg.mul (hp1.add hp2))).intervalIntegrable 0 t)
      ((((continuous_const.mul hdf).mul hq1).add (hdg.mul (hq1.add hq2))).intervalIntegrable 0 t)
  · change (∫ s in (0 : ℝ)..t,
        2 * deriv g s * ((p s).2 + (q s).2) + deriv f s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
      (∫ s in (0 : ℝ)..t, 2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) +
      (∫ s in (0 : ℝ)..t, 2 * deriv g s * (q s).2 + deriv f s * ((q s).1 + (q s).2))
    have hsplit : ∀ s,
        2 * deriv g s * ((p s).2 + (q s).2) + deriv f s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2)) =
        (2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) +
        (2 * deriv g s * (q s).2 + deriv f s * ((q s).1 + (q s).2)) := fun s => by ring
    simp_rw [hsplit]
    exact intervalIntegral.integral_add
      ((((continuous_const.mul hdg).mul hp2).add (hdf.mul (hp1.add hp2))).intervalIntegrable 0 t)
      ((((continuous_const.mul hdg).mul hq2).add (hdf.mul (hq1.add hq2))).intervalIntegrable 0 t)

private lemma L_zero (f g : ℝ → ℝ) : L f g 0 = 0 := by
  funext t
  exact Prod.ext (by simp [L]) (by simp [L])

private lemma L_sum {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (P : ℕ → Profile) (hP : ∀ k, Continuous (P k)) :
    ∀ n : ℕ, L f g (∑ k ∈ Finset.range n, P k) = ∑ k ∈ Finset.range n, L f g (P k)
  | 0 => by simp [L_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_cont : Continuous (∑ k ∈ Finset.range n, P k) := by
      have : (∑ k ∈ Finset.range n, P k) = fun t => ∑ k ∈ Finset.range n, P k t := by
        funext t; simp [Finset.sum_apply]
      rw [this]
      exact continuous_finsetSum _ fun k _ => hP k
    rw [L_add hf hg hsum_cont (hP n), L_sum hf hg P hP n]

theorem OMA.solution : type_of% @OMA.S_mo_212624.main := by
  intro f g x y hf hg hf0 h0 hinit hderiv
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hp0_cont : Continuous (fun s => (f s, 1 - f s)) := by
    have := hf.continuous; fun_prop
  have hb_cont : Continuous (b f g) :=
    Continuous.prodMk (continuous_const.sub (hg.continuous.sub continuous_const))
      (hf.continuous.sub continuous_const).neg
  have hxy_cont : ∀ n : ℕ, Continuous (fun t => (x n t, y n t)) := by
    intro n
    cases n with
    | zero =>
      have : (fun t => (x 0 t, y 0 t)) = fun t => (f t, 1 - f t) :=
        funext fun t => Prod.ext (h0 t).1 (h0 t).2
      rw [this]; exact hp0_cont
    | succ k =>
      have hx_cont : Continuous (x (k + 1)) :=
        Differentiable.continuous fun t => (hderiv k t).1.differentiableAt
      have hy_cont : Continuous (y (k + 1)) :=
        Differentiable.continuous fun t => (hderiv k t).2.differentiableAt
      exact hx_cont.prodMk hy_cont
  have hstep : ∀ n : ℕ,
      (fun t => (x (n + 1) t, y (n + 1) t)) = L f g (fun s => (x n s, y n s)) + b f g := by
    intro n
    have hxn_cont : Continuous (x n) := continuous_fst.comp (hxy_cont n)
    have hyn_cont : Continuous (y n) := continuous_snd.comp (hxy_cont n)
    funext t
    refine Prod.ext ?_ ?_
    · have hint1 : IntervalIntegrable
          (fun s => 2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s)) volume 0 t :=
        (show Continuous (fun s => 2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s)) from ((continuous_const.mul hdf).mul hxn_cont).sub (hdg.mul ((continuous_const.sub hxn_cont).sub hyn_cont))).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hderiv n s).1) hint1
      have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hg_diff s).hasDerivAt) (hdg.intervalIntegrable 0 t)
      have hsplit : ∀ s, 2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s) =
          (2 * deriv f s * x n s + deriv g s * (x n s + y n s)) - deriv g s := fun s => by ring
      simp_rw [hsplit] at hftc
      have hc1 : Continuous (fun s => 2 * deriv f s * x n s + deriv g s * (x n s + y n s)) :=
        ((continuous_const.mul hdf).mul hxn_cont).add (hdg.mul (hxn_cont.add hyn_cont))
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t)
        (hdg.intervalIntegrable 0 t), hftc_g, (hinit (n + 1)).1] at hftc
      change x (n + 1) t = (L f g (fun s => (x n s, y n s)) t).1 + (1 - (g t - g 0))
      unfold L
      dsimp only
      linarith
    · have hint2 : IntervalIntegrable
          (fun s => 2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s)) volume 0 t :=
        (show Continuous (fun s => 2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s)) from ((continuous_const.mul hdg).mul hyn_cont).sub (hdf.mul ((continuous_const.sub hxn_cont).sub hyn_cont))).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hderiv n s).2) hint2
      have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hf_diff s).hasDerivAt) (hdf.intervalIntegrable 0 t)
      have hsplit : ∀ s, 2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s) =
          (2 * deriv g s * y n s + deriv f s * (x n s + y n s)) - deriv f s := fun s => by ring
      simp_rw [hsplit] at hftc
      have hc2 : Continuous (fun s => 2 * deriv g s * y n s + deriv f s * (x n s + y n s)) :=
        ((continuous_const.mul hdg).mul hyn_cont).add (hdf.mul (hxn_cont.add hyn_cont))
      rw [intervalIntegral.integral_sub (hc2.intervalIntegrable 0 t)
        (hdf.intervalIntegrable 0 t), hftc_f, (hinit (n + 1)).2] at hftc
      change y (n + 1) t = (L f g (fun s => (x n s, y n s)) t).2 + (-(f t - f 0))
      unfold L
      dsimp only
      linarith
  have hmain : ∀ n : ℕ,
      (fun t => (x n t, y n t)) =
        (L f g)^[n] (fun s => (f s, 1 - f s)) + ∑ k ∈ Finset.range n, (L f g)^[k] (b f g) := by
    intro n
    induction n with
    | zero =>
      funext t
      simp [h0 t]
    | succ n ih =>
      rw [hstep n, ih]
      have hsum_cont : Continuous (∑ k ∈ Finset.range n, (L f g)^[k] (b f g)) := by
        have : (∑ k ∈ Finset.range n, (L f g)^[k] (b f g)) =
            fun t => ∑ k ∈ Finset.range n, ((L f g)^[k] (b f g)) t := by
          funext t; simp [Finset.sum_apply]
        rw [this]
        exact continuous_finsetSum _ fun k _ => L_iter_continuous hf hg hb_cont k
      rw [L_add hf hg (L_iter_continuous hf hg hp0_cont n) hsum_cont,
          L_sum hf hg (fun k => (L f g)^[k] (b f g)) (L_iter_continuous hf hg hb_cont) n,
          ← Function.iterate_succ_apply' (L f g) n (fun s => (f s, 1 - f s)),
          add_assoc]
      congr 1
      rw [Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Function.iterate_succ_apply' (L f g) k (b f g)]
  intro n t
  exact congrFun (hmain n) t
