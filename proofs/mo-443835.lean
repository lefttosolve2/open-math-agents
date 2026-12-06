import OMAStatements.S_mo_443835

open OMA.S_mo_443835 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  classical
  intro n hn Ω u hΩ hb hu hd hL hbd x hx
  by_contra! hpos
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ 0 < u y :=
    Filter.Eventually.and (p := fun y => y ∈ Ω) (hΩ.mem_nhds hx)
      ((hu.continuousAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)).tendsto.eventually_const_lt hpos)
  obtain ⟨y, hy, hy0, hyu⟩ : ∃ y ∈ Ω, y ≠ 0 ∧ 0 < u y := by
    by_cases hx0 : x = 0
    · subst x
      have h : ∀ᶠ y in 𝓝[≠] (0 : Fin n → ℝ), y ∈ Ω ∧ y ≠ 0 ∧ 0 < u y := by
        filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
        exact ⟨hy.1, hy0, hy.2⟩
      exact h.exists
    · exact ⟨x, hx, hx0, hpos⟩
  -- A positive maximum of this product lies away from both the origin and the boundary.
  let v := fun z => weight z * u z ^ 3
  have hwc : Continuous (weight (n := n)) := by unfold weight; fun_prop
  obtain ⟨a, ha, hmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨y, subset_closure hy⟩
    (show ContinuousOn v (closure Ω) from hwc.continuousOn.mul (hu.pow 3))
  have hva : 0 < v a := lt_of_lt_of_le (mul_pos (weight_pos hy0) (pow_pos hyu 3))
    (isMaxOn_iff.mp hmax y (subset_closure hy))
  have ha0 : a ≠ 0 := by rintro rfl; simp [v, weight] at hva
  have hwa := weight_pos ha0
  have hua : 0 < u a := by
    by_contra! hn
    have hc : u a ^ 3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
    exact hva.not_ge (mul_nonpos_of_nonneg_of_nonpos hwa.le hc)
  have hai : a ∈ Ω := by
    by_contra ho
    have hz := hbd a (show a ∈ frontier Ω from ⟨ha, by simpa [hΩ.interior_eq] using ho⟩)
    simp [v, hz] at hva
  have hneg (i : Fin n) : deriv (coordLine (flux u i) a i) (a i) < 0 := by
    let line := Function.update a i
    let p := coordLine weight a i
    let g := coordLine u a i
    have hl : Continuous line := continuous_const.update i continuous_id
    have hl0 : line (a i) = a := Function.update_eq_self i a
    have ht : Tendsto line (𝓝 (a i)) (𝓝 a) := by
      simpa only [hl0] using (hl.continuousAt (x := a i)).tendsto
    have he : ∀ᶠ t in 𝓝 (a i), line t ∈ Ω ∧ line t ≠ 0 :=
      ht.eventually (Filter.Eventually.and (p := fun z => z ∈ Ω) (hΩ.mem_nhds hai) (isOpen_ne.mem_nhds ha0))
    have hline (t : ℝ) : coordLine u (line t) i = g := by
      funext s
      simp [g, line, coordLine, Function.update_idem]
    have hg : ∀ᶠ t in 𝓝 (a i), DifferentiableAt ℝ g t := by
      filter_upwards [he] with t ht
      simpa only [hline, line, Function.update_self] using (hd (line t) ht.1 ht.2 i).1
    have hflux : coordLine (flux u i) a i = fun t => p t * deriv g t := by
      funext t
      change weight (line t) * deriv (coordLine u (line t) i) ((line t) i) = _
      rw [hline]
      simp [p, line, coordLine]
    rw [hflux]
    apply flux_neg p g (a i) (weight_deriv a i) hg
    · simpa only [p, coordLine, hl0, Function.update_eq_self] using hwa
    · simpa only [p, coordLine, Function.update_eq_self, weight] using
        (Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg (a j))
          (Finset.mem_univ i))
    · simpa [g, coordLine] using hua
    · simpa only [← hflux] using (hd a hai ha0 i).2
    · filter_upwards [he] with t ht
      simpa [p, g, coordLine, v, line] using isMaxOn_iff.mp hmax (line t) (subset_closure ht.1)
  have hs := Finset.sum_neg (fun i (_ : i ∈ Finset.univ) => hneg i) Finset.univ_nonempty
  exact (not_le_of_gt (div_pos (neg_pos.mpr hs) hwa)) (hL a hai ha0)
where
  weight_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum
      (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  weight_deriv {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
      HasDerivAt (coordLine weight x i) (2 * t) t := by
    classical
    have he : coordLine weight x i = fun s => (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2 := by
      funext s
      unfold coordLine weight
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he]
    simpa using (((hasDerivAt_id t).fun_pow 2).const_add (∑ j ∈ Finset.univ.erase i, x j ^ 2))
  flux_neg (p g : ℝ → ℝ) (a : ℝ) (hp : ∀ t, HasDerivAt p (2 * t) t)
      (hg : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g t) (hp0 : 0 < p a)
      (hbound : a ^ 2 ≤ p a) (hg0 : 0 < g a)
      (hq : DifferentiableAt ℝ (fun t => p t * deriv g t) a)
      (hm : IsLocalMax (fun t => p t * g t ^ 3) a) :
      deriv (fun t => p t * deriv g t) a < 0 := by
    let f := fun t => p t * g t ^ 3
    let q := fun t => p t * deriv g t
    let d := fun t => 2 * t * g t ^ 3 + 3 * g t ^ 2 * q t
    have hd : deriv f =ᶠ[𝓝 a] d := by
      filter_upwards [hg] with t h
      dsimp [f, d, q]
      change deriv (p * g ^ 3) t = _
      rw [((hp t).mul (h.hasDerivAt.pow 3)).deriv]
      simp only [Pi.pow_apply, Nat.cast_ofNat]
      ring
    have hga := hg.self_of_nhds.hasDerivAt
    have hzero : d a = 0 := hd.self_of_nhds ▸ hm.deriv_eq_zero
    have hdd : HasDerivAt d
        (2 * g a ^ 3 + 6 * a * g a ^ 2 * deriv g a +
         6 * g a * deriv g a * q a + 3 * g a ^ 2 * deriv q a) a := by
      have H := ((((hasDerivAt_id a).const_mul 2).mul (hga.pow 3)).add
        (((hga.pow 2).const_mul 3).mul (show HasDerivAt q (deriv q a) a from hq.hasDerivAt)))
      apply H.congr_deriv
      simp only [Pi.pow_apply, Nat.cast_ofNat, id_eq]
      ring
    have hsecond : deriv (deriv f) a ≤ 0 := by
      by_contra! h
      have hc : ContinuousAt f a := (hp a).continuousAt.mul (hga.continuousAt.pow 3)
      have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
      have he : f =ᶠ[𝓝 a] fun _ => f a := by
        filter_upwards [hmin, hm] with t hl hh using le_antisymm hh hl
      exact h.ne' (by simpa using he.deriv.deriv_eq)
    rw [hd.deriv_eq, hdd.deriv] at hsecond
    change 2 * a * g a ^ 3 + 3 * g a ^ 2 * q a = 0 at hzero
    -- Use the vanishing first derivative to eliminate the flux from the second derivative.
    have hfirst : 2 * a * g a + 3 * q a = 0 := by
      have hprod : g a ^ 2 * (2 * a * g a + 3 * q a) = 0 := by nlinarith only [hzero]
      exact (mul_eq_zero.mp hprod).resolve_left (pow_pos hg0 2).ne'
    by_contra! hn
    change 0 ≤ deriv q a at hn
    have hs : 2 * g a ^ 3 + 2 * a * g a ^ 2 * deriv g a ≤ 0 := by
      nlinarith only [hsecond, mul_nonneg (sq_nonneg (g a)) hn,
        congrArg (fun z : ℝ => 2 * g a * deriv g a * z) hfirst]
    have hrel : 2 * a * g a + 3 * (p a * deriv g a) = 0 := hfirst
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp0.le hs,
      congrArg (fun z : ℝ => 2 * a * g a ^ 2 * z) hrel,
      mul_nonneg (sub_nonneg.mpr hbound) (pow_pos hg0 3).le,
      mul_pos hp0 (pow_pos hg0 3)]
