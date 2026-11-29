import OMAStatements.S_mo_92680

open OMA.S_mo_92680

theorem OMA.solution : type_of% @OMA.S_mo_92680.main := by
  intro H
  -- the counterexample
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have δpos : ∀ n, 0 < δ n := fun n => by positivity
  have δle : ∀ n, δ n ≤ 1 := fun n => by
    simp only [hδ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set fn : ℕ → ℂ → ℂ := fun n z => (δ n : ℂ) * (1 + z) ^ ((-(δ n) : ℝ) : ℂ) with hfn
  have slit : ∀ z ∈ closedHalfPlane, 1 + z ∈ Complex.slitPlane := fun z hz =>
    Or.inl (by simp only [Complex.add_re, Complex.one_re]; simp only [closedHalfPlane, Set.mem_ofPred_eq] at hz; linarith)
  have opn : ∀ z ∈ halfPlane, z ∈ closedHalfPlane := fun z hz => by
    simp only [halfPlane, closedHalfPlane, Set.mem_ofPred_eq] at hz ⊢; exact le_of_lt hz
  have big : ∀ z ∈ closedHalfPlane, 1 ≤ ‖1 + z‖ ∧ ‖z‖ ≤ ‖1 + z‖ := by
    intro z hz
    simp only [closedHalfPlane, Set.mem_ofPred_eq] at hz
    have h1 : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    constructor
    · nlinarith [norm_nonneg (1 + z), sq_nonneg z.im]
    · nlinarith [norm_nonneg (1 + z), norm_nonneg z]
  have normfn : ∀ n, ∀ z ∈ closedHalfPlane, ‖fn n z‖ = δ n * ‖1 + z‖ ^ (-(δ n)) := by
    intro n z hz
    simp only [hfn, norm_mul, Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (δpos n)]
  have bound1 : ∀ n, ∀ z ∈ closedHalfPlane, ‖fn n z‖ ≤ δ n := by
    intro n z hz
    rw [normfn n z hz]
    have : ‖1 + z‖ ^ (-(δ n)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (big z hz).1 (by linarith [δpos n])
    nlinarith [δpos n]
  have inA : ∀ n, fn n ∈ A := by
    intro n
    refine ⟨?_, ⟨1, fun z hz => (bound1 n z (opn z hz)).trans (δle n)⟩, ?_, δ n, δpos n, 2, by norm_num, ?_⟩
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.mul (differentiableAt_const _)
      exact DifferentiableAt.cpow ((differentiableAt_const _).add differentiableAt_id)
        (differentiableAt_const _) (slit z (opn z hz))
    · intro z hz
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul continuousAt_const
      exact ContinuousAt.cpow (continuousAt_const.add continuousAt_id) continuousAt_const (slit z hz)
    · intro z hz
      rw [normfn n z hz]
      have hb := big z hz
      have hpos : 0 < (1 + ‖z‖) / 2 := by positivity
      have hle : (1 + ‖z‖) / 2 ≤ ‖1 + z‖ := by linarith [hb.1, hb.2]
      have h1 : ‖1 + z‖ ^ (-(δ n)) ≤ ((1 + ‖z‖) / 2) ^ (-(δ n)) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by linarith [δpos n])
      have h2 : ((1 + ‖z‖) / 2) ^ (-(δ n)) = (1 + ‖z‖) ^ (-(δ n)) * 2 ^ (δ n) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
      have h3 : (2:ℝ) ^ (δ n) ≤ 2 := by
        calc (2:ℝ) ^ (δ n) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (δle n)
          _ = 2 := Real.rpow_one 2
      have h4 : 0 ≤ (1 + ‖z‖) ^ (-(δ n)) := Real.rpow_nonneg (by positivity) _
      calc δ n * ‖1 + z‖ ^ (-(δ n)) ≤ 1 * (((1 + ‖z‖)) ^ (-(δ n)) * 2) := by
            have h5 : ‖1 + z‖ ^ (-(δ n)) ≤ (1 + ‖z‖) ^ (-(δ n)) * 2 := by
              rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h3 h4)
            exact mul_le_mul (δle n) h5 (by positivity) (by norm_num)
        _ = 2 * (1 + ‖z‖) ^ (-(δ n)) := by ring
  have zeroA : (0 : ℂ → ℂ) ∈ A := by
    refine ⟨differentiableOn_const 0, ⟨0, fun z _ => by simp⟩, continuousOn_const, 1, one_pos, 1, one_pos,
      fun z _ => by simp only [Pi.zero_apply, norm_zero]; exact mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)⟩
  have unif : TendstoUniformlyOn fn 0 Filter.atTop halfPlane := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    rw [Pi.zero_apply, dist_zero_left]
    calc ‖fn n z‖ ≤ δ n := bound1 n z (opn z hz)
      _ ≤ 1 / ((N : ℝ) + 1) := by
          simp only [hδ]; gcongr
      _ < ε := hN
  obtain ⟨ε, hε, M, hM, hb⟩ := H 0 zeroA fn inA unif
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hdn : δ n < ε := hn
  have hgap : 0 < ε - δ n := by linarith
  have ev := (tendsto_rpow_atTop hgap).eventually (Filter.eventually_gt_atTop (M / δ n))
  obtain ⟨x, hx⟩ := (ev.and (Filter.eventually_ge_atTop (1:ℝ))).exists
  have hz : ((x - 1 : ℝ) : ℂ) ∈ closedHalfPlane := by
    simp only [closedHalfPlane, Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [hx.2]
  have key := hb n _ hz
  rw [normfn n _ hz] at key
  have e1 : ‖1 + ((x - 1 : ℝ) : ℂ)‖ = x := by
    rw [show (1 : ℂ) + ((x - 1 : ℝ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith [hx.2])]
  have e2 : 1 + ‖((x - 1 : ℝ) : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]; ring
  rw [e1, e2] at key
  have xpos : 0 < x := by linarith [hx.2]
  have hmul : δ n * x ^ (ε - δ n) ≤ M := by
    have := mul_le_mul_of_nonneg_right key (Real.rpow_nonneg xpos.le ε)
    rw [mul_assoc, mul_assoc, ← Real.rpow_add xpos, ← Real.rpow_add xpos] at this
    simpa [show -δ n + ε = ε - δ n by ring] using this
  have := hx.1
  rw [div_lt_iff₀ (δpos n)] at this
  linarith [mul_comm (x ^ (ε - δ n)) (δ n)]

