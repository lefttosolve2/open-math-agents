import OMAStatements.S_mo_306278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro h
  have hpi := Real.pi_gt_three
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2p : (0:ℝ) < 2 * Real.pi := by positivity
  set a : ℝ := Real.arccos (-(1 / (2 * Real.pi))) / (2 * Real.pi) with ha_def
  set b : ℝ := Real.arccos (-(Real.sqrt 2 / (2 * Real.pi))) / (2 * Real.pi) with hb_def
  have ha : 1 + 2 * Real.pi * Real.cos (2 * Real.pi * a) = 0 := by
    have e : 2 * Real.pi * a = Real.arccos (-(1 / (2 * Real.pi))) := by
      rw [ha_def]; field_simp
    have h1 : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one h2p]; linarith
    have h0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
    rw [e, Real.cos_arccos (by linarith) (by linarith)]
    field_simp; ring
  have hb : Real.sqrt 2 + 2 * Real.pi * Real.cos (2 * Real.pi * b) = 0 := by
    have e : 2 * Real.pi * b = Real.arccos (-(Real.sqrt 2 / (2 * Real.pi))) := by
      rw [hb_def]; field_simp
    have h1 : Real.sqrt 2 / (2 * Real.pi) ≤ 1 := by rw [div_le_one h2p]; linarith
    have h0 : 0 ≤ Real.sqrt 2 / (2 * Real.pi) := by positivity
    rw [e, Real.cos_arccos (by linarith) (by linarith)]
    field_simp; ring
  let x : ℕ → ℝ × ℝ := fun k => (a + (⌊Real.sqrt 2 * k⌋ : ℝ), b - k)
  have hF : ∃ C : ℝ, ∀ n : ℕ, |OMA.S_mo_306278.F (x n)| ≤ C := by
    refine ⟨|a| + |Real.sqrt 2 * b| + 3, fun k => ?_⟩
    have t1 : ((⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ) ≤ Real.sqrt 2 * k := Int.floor_le _
    have t2 : Real.sqrt 2 * k < ((⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have e : Real.sqrt 2 * (b - k) = Real.sqrt 2 * b - Real.sqrt 2 * k := by ring
    have s1 := Real.neg_one_le_sin (2 * Real.pi * (a + (⌊Real.sqrt 2 * k⌋ : ℝ)))
    have s2 := Real.sin_le_one (2 * Real.pi * (a + (⌊Real.sqrt 2 * k⌋ : ℝ)))
    have s3 := Real.neg_one_le_sin (2 * Real.pi * (b - k))
    have s4 := Real.sin_le_one (2 * Real.pi * (b - k))
    have u1 := le_abs_self a
    have u2 := neg_abs_le a
    have u3 := le_abs_self (Real.sqrt 2 * b)
    have u4 := neg_abs_le (Real.sqrt 2 * b)
    simp only [OMA.S_mo_306278.F, x]
    rw [abs_le]; constructor <;> linarith
  have hg : Filter.Tendsto (fun n : ℕ => OMA.S_mo_306278.gradF (x n)) Filter.atTop (nhds 0) := by
    have : (fun n : ℕ => OMA.S_mo_306278.gradF (x n)) = fun _ => 0 := by
      funext k
      simp only [OMA.S_mo_306278.gradF, x]
      have c1 : Real.cos (2 * Real.pi * (a + (⌊Real.sqrt 2 * k⌋ : ℝ))) = Real.cos (2 * Real.pi * a) := by
        rw [show 2 * Real.pi * (a + (⌊Real.sqrt 2 * k⌋ : ℝ)) = 2 * Real.pi * a + ((⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_add_int_mul_two_pi _ _
      have c2 : Real.cos (2 * Real.pi * (b - k)) = Real.cos (2 * Real.pi * b) := by
        rw [show 2 * Real.pi * (b - k) = 2 * Real.pi * b - (k : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_sub_nat_mul_two_pi _ _
      rw [c1, c2, ha, hb]; rfl
    rw [this]; exact tendsto_const_nhds
  obtain ⟨φ, hφ, y, hy⟩ := h x hF hg
  have h2 := (continuous_snd.tendsto y).comp hy
  rw [Metric.tendsto_atTop] at h2
  obtain ⟨N, hN⟩ := h2 1 one_pos
  set n := N + Nat.ceil (|b| + |y.2| + 2)
  have hn := hN n (by omega)
  have hφn : n ≤ φ n := hφ.id_le n
  have hc : (|b| + |y.2| + 2 : ℝ) ≤ (n : ℝ) := by
    have := Nat.le_ceil (|b| + |y.2| + 2)
    have : ((Nat.ceil (|b| + |y.2| + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hφr : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφn
  simp only [Function.comp, x, Real.dist_eq] at hn
  rw [abs_lt] at hn
  have := le_abs_self b
  have := neg_abs_le y.2
  linarith [hn.1]
