import OMAStatements.S_mo_432553

namespace OMA.S_mo_432553

private theorem profile_injective : Function.Injective profile := by
  intro u v huv
  have atZero := congrFun huv 0
  have atOne := congrFun huv 1
  have atNegOne := congrFun huv (-1)
  norm_num [profile] at atZero atOne atNegOne
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

private theorem continuous_flow : Continuous (fun q : ℝ × State => flow q.1 q.2) := by
  unfold flow
  fun_prop

private theorem flow_zero (u : State) : flow 0 u = u := by
  apply Prod.ext <;> simp [flow]

private theorem flow_add (t s : ℝ) (u : State) : flow (t + s) u = flow t (flow s u) := by
  apply Prod.ext
  · simp only [flow]
    ring
  · apply Prod.ext
    · simp only [flow]
      ring
    · rfl

private theorem profile_flow (t : ℝ) (u : State) (x : ℝ) :
    profile (flow t u) x = profile u (x + t) := by
  simp only [profile, flow]
  ring

private theorem polynomial_deriv (u : State) (x : ℝ) :
    HasDerivAt (profile u) (profile (spatial u) x) x := by
  have derivative := ((hasDerivAt_const x u.1).add
    ((hasDerivAt_id x).const_mul u.2.1)).add
    (((hasDerivAt_id x).pow 2).const_mul u.2.2)
  convert derivative using 1 <;> first
    | rfl
    | (norm_num [profile, spatial, id_eq]; ring)

private theorem transport_deriv (t : ℝ) (u : State) (x : ℝ) :
    HasDerivAt (fun s => profile (flow s u) x) (profile (spatial (flow t u)) x) t ∧
    HasDerivAt (profile (flow t u)) (profile (spatial (flow t u)) x) x := by
  refine ⟨?_, polynomial_deriv (flow t u) x⟩
  have h₁ : (fun s => profile (flow s u) x) = fun s => profile u (x + s) :=
    funext fun s => profile_flow s u x
  rw [h₁]
  have derivative := (polynomial_deriv u (x + t)).comp t
    ((hasDerivAt_const t x).add (hasDerivAt_id t))
  convert derivative using 1 <;> first
    | rfl
    | (norm_num [profile, flow, spatial]; ring)

private theorem has_covers (t ε : ℝ) (hε : 0 < ε) : ∃ centers, Covers t ε centers := by
  have compact : IsCompact (reachable t) := by
    unfold reachable
    have cont : Continuous (fun c : ℝ => flow t (0, 0, c)) := by
      unfold flow
      fun_prop
    exact isCompact_Icc.image cont
  obtain ⟨centers, _, hfin, cover⟩ := compact.finite_cover_balls hε
  refine ⟨hfin.toFinset, ?_⟩
  intro v hv
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (cover hv)
  obtain ⟨hc', hvc⟩ := Set.mem_iUnion.mp hc
  exact ⟨c, hfin.mem_toFinset.mpr hc', hvc⟩

private theorem covers_lower (t ε : ℝ) (hε : ε < 1 / 2) (centers : Finset State)
    (cover : Covers t ε centers) : 2 ≤ centers.card := by
  let left := flow t (0, 0, 1)
  let right := flow t (0, 0, 2)
  obtain ⟨a, ha, hleft⟩ := cover left ⟨1, by norm_num, rfl⟩
  obtain ⟨b, hb, hright⟩ := cover right ⟨2, by norm_num, rfl⟩
  have hdist : 1 ≤ dist left right := by
    rw [Prod.dist_eq, Prod.dist_eq]
    calc
      1 = dist left.2.2 right.2.2 := by norm_num [left, right, flow, Real.dist_eq]
      _ ≤ max (dist left.1 right.1) (max (dist left.2.1 right.2.1)
          (dist left.2.2 right.2.2)) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hab : a ≠ b := by
    intro h
    subst b
    have ht := dist_triangle left a right
    rw [dist_comm a right] at ht
    linarith
  exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩

private theorem taylor_update (h : ℝ) (u : State) (k : ℕ) :
    taylorApprox h u (k + 1) = taylorStep h (taylorApprox h u k) := by
  apply Prod.ext
  · simp [taylorApprox, taylorStep, flow, spatial]
    ring
  · apply Prod.ext
    · simp [taylorApprox, taylorStep, flow, spatial]
      ring
    · simp [taylorApprox, taylorStep, flow, spatial]

private theorem two_step_start (h : ℝ) (u : State) :
    twoStepApprox h u 0 = u ∧ twoStepApprox h u 1 = flow h u := by
  constructor
  · apply Prod.ext
    · norm_num [twoStepApprox, flow]
    · apply Prod.ext <;> norm_num [twoStepApprox, flow]
  · apply Prod.ext
    · norm_num [twoStepApprox, flow]
    · norm_num [twoStepApprox, flow]

private theorem two_step_update (h : ℝ) (u : State) (k : ℕ) :
    twoStepApprox h u (k + 2) = twoStep h (twoStepApprox h u k) (twoStepApprox h u (k + 1)) := by
  apply Prod.ext
  · simp [twoStepApprox, twoStep, flow, spatial, pow_add, smul_eq_mul]
    ring
  · apply Prod.ext
    · simp [twoStepApprox, twoStep, flow, spatial, smul_eq_mul]
      ring
    · simp [twoStepApprox, twoStep, flow, spatial, smul_eq_mul]
      ring

private theorem defect (h : ℝ) (u : State) (k : ℕ) :
    taylorApprox h u (k + 2) - twoStep h (taylorApprox h u k) (taylorApprox h u (k + 1)) =
      (3 * h ^ 2 * u.2.2, 0, 0) := by
  apply Prod.ext
  · simp [taylorApprox, twoStep, flow, spatial, smul_eq_mul]
    ring
  · apply Prod.ext
    · simp [taylorApprox, twoStep, flow, spatial, smul_eq_mul]
      ring
    · simp [taylorApprox, twoStep, flow, spatial, smul_eq_mul]
      ring

private theorem quadratic_le_growth (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ)^2 ≤ 2^n - (n : ℝ) - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 5 ≤ n
    · have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn'
      have ih' := ih hn'
      rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    · have heq : n = 4 := by omega
      subst n
      norm_num

private theorem at_time_one (n : ℕ) (hn : 5 ≤ n) :
    taylorApprox (1 / (n : ℝ)) (0, 0, 1) n = flow 1 (0, 0, 1) ∧
    1 ≤ dist (twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n) (flow 1 (0, 0, 1)) := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hgrid : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  constructor
  · simp only [taylorApprox, hgrid]
  · rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    have hscale : 0 ≤ (1 / (n : ℝ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (quadratic_le_growth n hn) hscale
    have hunit : (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm (1 / (n : ℝ)) (n : ℝ), hgrid, one_pow]
    rw [hunit] at hmul
    simp only [twoStepApprox, hgrid, flow, Real.dist_eq, mul_one]
    apply le_trans _ (neg_le_abs _)
    simp only [zero_add, one_pow, add_zero, mul_one]
    linarith

private theorem failure_to_converge :
    ¬ Filter.Tendsto (fun n : ℕ => twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n)
      Filter.atTop (nhds (flow 1 (0, 0, 1))) := by
  intro convergence
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp convergence 1 zero_lt_one
  exact (not_lt_of_ge (at_time_one (max N 5) (le_max_right _ _)).2)
    (hN (max N 5) (le_max_left _ _))

theorem solution :
    Function.Injective profile ∧
    Continuous (fun q : ℝ × State => flow q.1 q.2) ∧
    (∀ u, flow 0 u = u) ∧
    (∀ t s u, flow (t + s) u = flow t (flow s u)) ∧
    (∀ t u x, profile (flow t u) x = profile u (x + t)) ∧
    (∀ t u x,
      HasDerivAt (fun s => profile (flow s u) x) (profile (spatial (flow t u)) x) t ∧
      HasDerivAt (profile (flow t u)) (profile (spatial (flow t u)) x) x) ∧
    (∀ t ε, 0 < ε → ∃ centers, Covers t ε centers) ∧
    (∀ t ε, ε < 1 / 2 → ∀ centers, Covers t ε centers → 2 ≤ centers.card) ∧
    (∀ h u k, taylorApprox h u (k + 1) = taylorStep h (taylorApprox h u k)) ∧
    (∀ h u, twoStepApprox h u 0 = u ∧ twoStepApprox h u 1 = flow h u) ∧
    (∀ h u k, twoStepApprox h u (k + 2) =
      twoStep h (twoStepApprox h u k) (twoStepApprox h u (k + 1))) ∧
    (∀ h u k, taylorApprox h u (k + 2) -
      twoStep h (taylorApprox h u k) (taylorApprox h u (k + 1)) =
        (3 * h ^ 2 * u.2.2, 0, 0)) ∧
    (∀ n : ℕ, 5 ≤ n →
      taylorApprox (1 / (n : ℝ)) (0, 0, 1) n = flow 1 (0, 0, 1) ∧
      1 ≤ dist (twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n) (flow 1 (0, 0, 1))) ∧
    Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) ∧
    ¬ Filter.Tendsto (fun n : ℕ => twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n)
      Filter.atTop (nhds (flow 1 (0, 0, 1))) :=
  ⟨profile_injective, continuous_flow, flow_zero, flow_add, profile_flow,
    transport_deriv, has_covers, covers_lower, taylor_update, two_step_start,
    two_step_update, defect, at_time_one, tendsto_one_div_atTop_nhds_zero_nat,
    failure_to_converge⟩

end OMA.S_mo_432553

theorem OMA.solution : type_of% @OMA.S_mo_432553.main := OMA.S_mo_432553.solution
