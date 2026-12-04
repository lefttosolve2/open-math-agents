import OMAStatements.S_arxiv_2501_04676

open Filter Topology OMA.S_arxiv_2501_04676

private abbrev EndR := ℝ →L[ℝ] ℝ

private noncomputable def growth (n : ℤ) : ℝ :=
  Real.exp (n : ℝ)

private def tail (n : ℤ) : ℝ := max (n : ℝ) 0

/-- Constant on the negative half-line and exponentially decaying on the positive half-line. -/
private noncomputable def evolve (k n : ℤ) : EndR :=
  Real.exp (tail n - tail k) • (1 : EndR)

private theorem int_cast_at_bot : Tendsto (fun k : ℤ => (k : ℝ)) atBot atBot :=
  tendsto_intCast_atBot_iff.mpr tendsto_id

private theorem growth_spec : IsGrowth growth := by
  refine ⟨fun n => Real.exp_pos _, ?_, by simp [growth], ?_, ?_⟩
  · intro a b h
    exact Real.exp_le_exp.mpr (by exact_mod_cast h)
  · exact Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop
  · exact Real.tendsto_exp_atBot.comp int_cast_at_bot

private theorem evolve_spec : IsEvolution evolve := by
  refine ⟨fun n => by simp [evolve], ?_⟩
  intro k m n
  simp only [evolve, smul_mul_smul_comm, mul_one, ← Real.exp_add]
  congr 2
  ring

private theorem evolve_norm (k n : ℤ) :
    ‖evolve k n‖ = Real.exp (tail n - tail k) := by
  simp [evolve, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show ‖(1 : EndR)‖ = 1 from ContinuousLinearMap.norm_id]

private theorem int_sign_weight (n : ℤ) : (n : ℝ) * (n.sign : ℝ) = |(n : ℝ)| := by
  rw [mul_comm, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.natCast_natAbs, Int.cast_abs]

private theorem growth_ratio (k n : ℤ) (a : ℝ) :
    (growth k / growth n) ^ a = Real.exp (((k : ℝ) - (n : ℝ)) * a) := by
  rw [growth, growth, ← Real.exp_sub, Real.exp_mul]

private theorem id_is_slow : SlowDichotomy growth evolve (fun _ => 1) := by
  refine ⟨by simp, by simp, 1, -1, 1, 1, 0, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro k n hnk
    simp only [mul_one, evolve_norm, one_mul, growth_ratio]
    rw [growth, ← Real.exp_mul, int_sign_weight, ← Real.exp_add, Real.exp_le_exp]
    have h : (n : ℝ) ≤ k := by exact_mod_cast hnk
    unfold tail
    rcases le_total (n : ℝ) 0 with hn | hn
    · rw [max_eq_right hn, abs_of_nonpos hn]
      linarith [le_max_left (k : ℝ) 0]
    · rw [max_eq_left hn, max_eq_left (hn.trans h), abs_of_nonneg hn]
      linarith
  · intro k n _
    simp only [sub_self, mul_zero, norm_zero, one_mul, mul_zero, Real.rpow_zero, mul_one]
    exact (Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) _)

private theorem nonzero_bounded : ¬ USP evolve := by
  intro h
  apply one_ne_zero (h 1 ⟨1, ?_⟩)
  intro k
  simp only [evolve, tail, Int.cast_zero, max_self, zero_sub, smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))

private theorem scalar_projector (p : EndR) (hp : p * p = p) : p = 0 ∨ p = 1 := by
  have action (v : ℝ) : p v = v * p 1 := by
    simpa using p.map_smul v (1 : ℝ)
  have e := congrArg (fun q : EndR => q (1 : ℝ)) hp
  change p (p 1) = p 1 at e
  rw [action] at e
  have e' : p 1 * (p 1 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e' with z | o
  · left
    apply ContinuousLinearMap.ext_ring
    simpa using z
  · right
    apply ContinuousLinearMap.ext_ring
    simpa using sub_eq_zero.mp o

private theorem zero_at_origin_impossible (P : ℤ → EndR)
    (hP : SlowDichotomy growth evolve P) : P 0 ≠ 0 := by
  intro zero
  obtain ⟨_, _, K, α, β, θ, ν, _, _, hβ, _, _, _, hback⟩ := hP
  have decay : Tendsto (fun k : ℤ => K * Real.exp ((k : ℝ) * β)) atBot (𝓝 0) := by
    have scaled : Tendsto (fun k : ℤ => (k : ℝ) * β) atBot atBot :=
      (tendsto_mul_const_atBot_of_pos hβ).mpr int_cast_at_bot
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp scaled).const_mul K
  have small : ∀ᶠ k : ℤ in atBot, K * Real.exp ((k : ℝ) * β) < 1 :=
    decay.eventually_lt_const zero_lt_one
  obtain ⟨k, hk, hs⟩ := (eventually_le_atBot (0 : ℤ)).and small |>.exists
  have estimate := hback k 0 hk
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  rw [zero, sub_zero, mul_one, evolve_norm, growth_ratio] at estimate
  simp [tail, max_eq_right hk', growth] at estimate
  exact (not_lt_of_ge estimate) hs

private theorem unique_projector (P : ℤ → EndR)
    (hP : SlowDichotomy growth evolve P) : P = fun _ => 1 := by
  have origin : P 0 = 1 :=
    (scalar_projector _ (hP.1 0)).resolve_left (zero_at_origin_impossible P hP)
  funext n
  apply (scalar_projector _ (hP.1 n)).resolve_left
  intro z
  have commute := hP.2.1 n 0
  rw [origin, z, mul_one, zero_mul] at commute
  have e := congrArg (fun q : EndR => q (1 : ℝ)) commute
  simp [evolve] at e

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_04676.main) := by
  intro h
  have unique : UPP growth evolve := by
    intro P Q hP hQ
    rw [unique_projector P hP, unique_projector Q hQ]
  exact nonzero_bounded ((h ℝ growth evolve growth_spec evolve_spec
    ⟨_, id_is_slow⟩).1.mpr unique)
