import OMAStatements.S_mo_441273

open Real Filter Topology

lemma st_deriv_support : HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma st_iter_support (n : ℕ) : HasCompactSupport (iteratedDeriv (n+1) Real.smoothTransition) := by
  induction n with
  | zero => simpa [iteratedDeriv_one] using st_deriv_support
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma st_iter_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ C := by
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun x => ?_⟩
    simp only [iteratedDeriv_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ k =>
    obtain ⟨C, hC⟩ := (Real.smoothTransition.contDiff (n := ⊤).continuous_iteratedDeriv (k+1)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (st_iter_support k)
    exact ⟨max C 1, by positivity, fun x => (hC x).trans (le_max_left _ _)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 1 one_pos (fun v t => Real.smoothTransition (v + 1 - t)) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    · intro t
      exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).sub contDiff_const)
    · intro v t h1 h2
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · intro v t h1
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · intro n
      obtain ⟨C, hC, hb⟩ := st_iter_bound n
      refine ⟨C, hC, fun v t => ?_⟩
      have := iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := n) (f := Real.smoothTransition) (s := v + 1)
      have e : (fun t => Real.smoothTransition (v + 1 - t)) = fun z => Real.smoothTransition ((v+1) - z) := rfl
      show ‖iteratedDeriv n (fun z => Real.smoothTransition ((v+1) - z)) t‖ ≤ C / 1 ^ n
      rw [this]
      simp only [one_pow, div_one, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_mul]
      exact hb _)
  obtain ⟨x0, hx0⟩ : ∃ x0, deriv Real.smoothTransition x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := is_const_of_deriv_eq_zero (Real.smoothTransition.contDiff (n := 1).differentiable
      (by norm_num)) hcon 0 1
    rw [Real.smoothTransition.zero, Real.smoothTransition.one] at this
    norm_num at this
  set a := |deriv Real.smoothTransition x0|
  have ha : 0 < a := abs_pos.mpr hx0
  set v := C / a + 2
  have hv : 1 < v := by have : 0 ≤ C / a := by positivity
                        linarith
  have key := hb v (v + 1 - x0) hv
  have hd : deriv (fun x => Real.smoothTransition (x + 1 - (v + 1 - x0))) v
      = deriv Real.smoothTransition x0 := by
    have h1 : HasDerivAt (fun x => Real.smoothTransition (x + 1 - (v + 1 - x0)))
        (deriv Real.smoothTransition (v + 1 - (v + 1 - x0)) * 1) v := by
      exact HasDerivAt.comp v
        (Real.smoothTransition.contDiff (n := 1).differentiable (by norm_num) _).hasDerivAt
        (((hasDerivAt_id v).add_const 1).sub_const _)
    rw [h1.deriv]; ring_nf
  rw [hd, Real.norm_eq_abs] at key
  have hvpos : 0 < v := by linarith
  rw [le_div_iff₀ hvpos] at key
  have : a * v = C + 2 * a := by
    simp only [v]; field_simp
  linarith
