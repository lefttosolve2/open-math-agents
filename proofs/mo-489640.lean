import OMAStatements.S_mo_489640

open Filter Topology
open scoped ContDiff

namespace ZetaAux489640

noncomputable def mult (n : ℕ) : ℝ := -(1 - (-1 : ℝ) ^ n / ((n : ℝ) + 1))

noncomputable def gg (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) * x ^ 2 / (1 + (n : ℝ) * x ^ 2)

noncomputable def ff (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (mult n * p.1, gg n p.1)

lemma gg_zero (n : ℕ) : gg n 0 = 0 := by simp [gg]

lemma gg_cont (n : ℕ) : Continuous (gg n) := by
  unfold gg
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  positivity

lemma mult_ne_one (n : ℕ) : mult n ≠ 1 := by
  unfold mult
  have h1 : (-1 : ℝ) ^ n / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (-1 : ℝ) ^ n ≤ |(-1 : ℝ) ^ n| := le_abs_self _
      _ = 1 := by simp
      _ ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  intro h
  linarith

lemma iter_eq (n : ℕ) (x y : ℝ) (k : ℕ) :
    (ff n)^[k + 1] (x, y) = (mult n ^ (k + 1) * x, gg n (mult n ^ k * x)) := by
  induction k with
  | zero => simp [ff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ff, pow_succ]
    ext <;> simp <;> ring_nf

lemma stable_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ OMA.S_mo_489640.stable (ff n) ↔
      Tendsto (fun k : ℕ => mult n ^ k * p.1) atTop (𝓝 0) := by
  obtain ⟨x, y⟩ := p
  unfold OMA.S_mo_489640.stable
  show Tendsto (fun k : ℕ => (ff n)^[k] (x, y)) atTop (𝓝 0) ↔ _
  rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_add_atTop_iff_nat (f := fun k : ℕ => mult n ^ k * x) 1]
  simp only [iter_eq]
  constructor
  · intro h
    have := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp h
    simpa [Function.comp_def] using this
  · intro h
    have h0 : Tendsto (fun k : ℕ => mult n ^ k * x) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp h
    have h2 : Tendsto (fun k : ℕ => gg n (mult n ^ k * x)) atTop (𝓝 0) := by
      have := ((gg_cont n).tendsto 0).comp h0
      rw [gg_zero] at this
      exact this
    exact h.prodMk_nhds h2

lemma ff_contDiff (n : ℕ) : ContDiff ℝ ∞ (ff n) := by
  unfold ff gg
  refine ContDiff.prodMk (contDiff_const.mul contDiff_fst) ?_
  refine ContDiff.div (by fun_prop) (by fun_prop) ?_
  intro p
  positivity

lemma mult_tendsto : Tendsto mult atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1))
    · intro n
      rw [norm_div, norm_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      simp
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := (tendsto_const_nhds (x := (-1 : ℝ))).add h
  simp only [add_zero] at this
  refine this.congr (fun n => ?_)
  unfold mult
  ring

lemma mult_abs_even (m : ℕ) : |mult (2 * m)| < 1 := by
  have h0 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) / (2 * (m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one h0]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : (0 : ℝ) < 1 / (2 * (m : ℝ) + 1) := by positivity
  have e : mult (2 * m) = -(1 - 1 / (2 * (m : ℝ) + 1)) := by
    unfold mult
    rw [pow_mul]
    simp
  rw [e, abs_neg, abs_of_nonneg (by linarith)]
  linarith

lemma mult_abs_odd (m : ℕ) : 1 ≤ |mult (2 * m + 1)| := by
  have h2 : (0 : ℝ) < 1 / (2 * (m : ℝ) + 2) := by positivity
  have e : mult (2 * m + 1) = -(1 + 1 / (2 * (m : ℝ) + 2)) := by
    unfold mult
    rw [pow_succ, pow_mul]
    push_cast
    simp
    ring_nf
  rw [e, abs_neg, abs_of_nonneg (by linarith)]
  linarith

lemma ff_contDiff' (n : ℕ) : ContDiff ℝ ∞ (ff n) := ff_contDiff n

lemma ff_tendsto (p : ℝ × ℝ) :
    Tendsto (fun n => ff n p) atTop (𝓝 (OMA.S_mo_489640.limitMap p)) := by
  obtain ⟨x, y⟩ := p
  unfold ff OMA.S_mo_489640.limitMap
  simp only
  refine Tendsto.prodMk_nhds ?_ ?_
  · have := mult_tendsto.mul_const x
    simpa using this
  · by_cases hx : x = 0
    · simp [hx, gg_zero]
    · simp only [hx, if_false]
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * x ^ 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      have h2 : Tendsto (fun n : ℕ => 1 / (1 + (n : ℝ) * x ^ 2)) atTop (𝓝 0) := by
        simp_rw [one_div]
        exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ h1)
      have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
      rw [sub_zero] at h3
      refine h3.congr (fun n => ?_)
      unfold gg
      have : (1 + (n : ℝ) * x ^ 2) ≠ 0 := by positivity
      field_simp
      ring

theorem main_proof : ∃ f : ℕ → OMA.S_mo_489640.Plane → OMA.S_mo_489640.Plane,
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ p, Tendsto (fun n => f n p) atTop (𝓝 (OMA.S_mo_489640.limitMap p))) ∧
    ¬ContinuousAt OMA.S_mo_489640.limitMap 0 ∧
    (∀ p, OMA.S_mo_489640.limitMap p = p ↔ p = 0) ∧
    (∀ n p, f n p = p ↔ p = 0) ∧
    (∀ n, OMA.S_mo_489640.stable (f (2*n)) = Set.univ) ∧
    (∀ n, OMA.S_mo_489640.stable (f (2*n+1)) = {p | p.1 = 0}) := by
  refine ⟨ff, ff_contDiff, ff_tendsto, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hseq : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1), (0 : ℝ))) atTop
        (𝓝 (0 : ℝ × ℝ)) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds
        (tendsto_const_nhds (x := (0 : ℝ)))
      rw [← Prod.mk_zero_zero]
      simpa using h2
    have h3 := (continuous_snd.tendsto (OMA.S_mo_489640.limitMap 0)).comp (hc.tendsto.comp hseq)
    have h4 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ((OMA.S_mo_489640.limitMap 0).2)) := by
      refine h3.congr (fun n => ?_)
      have : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Function.comp, OMA.S_mo_489640.limitMap]
      rw [if_neg this]
    have h5 := tendsto_nhds_unique h4 tendsto_const_nhds
    simp [OMA.S_mo_489640.limitMap] at h5
  · rintro ⟨x, y⟩
    unfold OMA.S_mo_489640.limitMap
    by_cases hx : x = 0
    · simp [hx, Prod.ext_iff, eq_comm]
    · simp only [hx, if_false, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, _⟩
        exact absurd (by linarith) hx
      · intro h
        simp at h
        exact absurd h.1 hx
  · intro n p
    obtain ⟨x, y⟩ := p
    unfold ff
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 0 := by
        have : (mult n - 1) * x = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by linarith) (mult_ne_one n)
        · exact h
      subst hx
      rw [gg_zero] at h2
      simp [← h2]
    · intro h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      simp [gg_zero]
  · intro n
    ext p
    rw [stable_iff]
    simp only [Set.mem_univ, iff_true]
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (mult_abs_even n)).mul_const p.1
    simpa using this
  · intro n
    ext p
    rw [stable_iff]
    show _ ↔ p.1 = 0
    constructor
    · intro h
      by_contra hx
      have hpos : 0 < |p.1| := abs_pos.mpr hx
      have := h.eventually (Metric.ball_mem_nhds 0 hpos)
      obtain ⟨k, hk⟩ := this.exists
      rw [Real.dist_eq, sub_zero, abs_mul, abs_pow] at hk
      have h1 : (1 : ℝ) ≤ |mult (2 * n + 1)| ^ k := one_le_pow₀ (mult_abs_odd n)
      nlinarith
    · intro h
      simp [h]

end ZetaAux489640

theorem OMA.solution : type_of% @OMA.S_mo_489640.main :=
  ZetaAux489640.main_proof
