import OMAStatements.S_mo_490734

open OMA.S_mo_490734

theorem OMA.solution : type_of% @OMA.S_mo_490734.main := by
  constructor
  · let u : ℝ → ℝ → ℝ := fun t x => (1 - Real.cos t) * Real.sin x
    let c : ℝ → ℝ → ℝ := fun t x =>
      (Real.sin t + (1 - Real.cos t) / 2) * Real.sin x
    have hu_t (t x : ℝ) :
        deriv (fun s => u s x) t = Real.sin t * Real.sin x := by
      simp [u]
    have hu_x (t x : ℝ) :
        deriv (u t) x = (1 - Real.cos t) * Real.cos x := by
      simp [u]
    have hu_xx (t x : ℝ) :
        deriv (deriv (u t)) x = -(1 - Real.cos t) * Real.sin x := by
      have hfun : deriv (u t) = fun y => (1 - Real.cos t) * Real.cos y := by
        funext y
        exact hu_x t y
      rw [hfun]
      simpa only [mul_neg, neg_mul] using
        ((Real.hasDerivAt_cos x).const_mul (1 - Real.cos t)).deriv
    refine ⟨1, u, 0, 0, 0, c, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨2, fun t x => ?_⟩
      have hcos' : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 :=
        abs_le.mp (Real.abs_cos_le_one t)
      have hA : |1 - Real.cos t| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hcos'.1, hcos'.2]
      change |(1 - Real.cos t) * Real.sin x| ≤ 2
      rw [abs_mul]
      calc
        |1 - Real.cos t| * |Real.sin x| ≤ 2 * 1 :=
          mul_le_mul hA (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · refine ⟨2, fun t x => ?_⟩
      have hcos' : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 :=
        abs_le.mp (Real.abs_cos_le_one t)
      have hs : -1 ≤ Real.sin t ∧ Real.sin t ≤ 1 :=
        abs_le.mp (Real.abs_sin_le_one t)
      have hB : |Real.sin t + (1 - Real.cos t) / 2| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hcos'.1, hcos'.2, hs.1, hs.2]
      change |(Real.sin t + (1 - Real.cos t) / 2) * Real.sin x| ≤ 2
      rw [abs_mul]
      calc
        |Real.sin t + (1 - Real.cos t) / 2| * |Real.sin x| ≤ 2 * 1 :=
          mul_le_mul hB (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · change DifferentiableAt ℝ (fun s => (1 - Real.cos s) * Real.sin x) t
        fun_prop
      · change DifferentiableAt ℝ (fun y => (1 - Real.cos t) * Real.sin y) x
        fun_prop
      · have hfun : deriv (u t) = fun y => (1 - Real.cos t) * Real.cos y := by
          funext y
          exact hu_x t y
        rw [hfun]
        fun_prop
    · intro t x
      rw [hu_t, hu_xx]
      simp [c]
      ring
    · intro t x
      refine ⟨?_, by simp, ?_⟩
      · simp [u, Real.sin_neg]
      · simp [c, Real.sin_neg]
    · intro t x
      refine ⟨by simp, ?_⟩
      rw [hu_t, hu_xx]
      simp [c]
      ring
    · intro hmono
      have hcross : Crossings (u Real.pi) 1 := by
        refine ⟨![-(Real.pi / 2), Real.pi / 2], ?_, ?_⟩
        · intro i j hij
          have hp : 0 < Real.pi / 2 := by positivity
          fin_cases i <;> fin_cases j <;> simp_all <;> linarith
        · intro i
          fin_cases i
          norm_num [u, Real.sin_neg]
      have hz := hmono 0 Real.pi (le_refl 0) Real.pi_pos.le 1 hcross
      obtain ⟨y, hy, hneg⟩ := hz
      have hbad := hneg 0
      simp [u] at hbad
  · intro σ u a b c hσ hBa hBb hDu heq
    rintro ⟨K, hK⟩
    intro hzero
    let B : ℝ → ℝ → ℝ := fun t x =>
      if u t x = 0 then b t x else b t x + c t x / u t x
    have hBB : Bounded B := by
      rcases hBb with ⟨M, hM⟩
      refine ⟨M + |K|, fun t x => ?_⟩
      by_cases hu : u t x = 0
      · simp only [B, hu, if_pos]
        exact (hM t x).trans (le_add_of_nonneg_right (abs_nonneg K))
      · have hupos : 0 < |u t x| := abs_pos.mpr hu
        have hratio : |c t x / u t x| ≤ |K| := by
          rw [abs_div]
          have hle : |c t x| / |u t x| ≤ K := by
            apply (div_le_iff₀ hupos).2
            exact hK t x
          exact hle.trans (le_abs_self K)
        calc
          |B t x| = |b t x + c t x / u t x| := by simp [B, hu]
          _ ≤ |b t x| + |c t x / u t x| := abs_add_le _ _
          _ ≤ M + |K| := add_le_add (hM t x) hratio
    have hEqB : Equation σ u a B (fun _ _ => 0) := by
      intro t x
      have hbase := heq t x
      by_cases hu : u t x = 0
      · have hc : c t x = 0 := by
          have h := hK t x
          rw [hu] at h
          have hc0 : |c t x| ≤ 0 := by simpa using h
          exact abs_eq_zero.mp (le_antisymm hc0 (abs_nonneg _))
        simpa [B, hu, hc] using hbase
      · have hBu : B t x * u t x = b t x * u t x + c t x := by
          simp only [B, if_neg hu]
          field_simp [hu]
          <;> ring
        rw [hBu]
        simpa only [add_zero, add_assoc] using hbase
    exact hzero B hBB hEqB
