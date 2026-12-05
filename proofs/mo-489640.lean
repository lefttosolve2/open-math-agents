import OMAStatements.S_mo_489640

namespace OMA.S_mo_489640.Aux
open Filter Topology

noncomputable def c (n : ℕ) : ℝ := -1 + (-1 : ℝ) ^ n / ((n : ℝ) + 2)

noncomputable def g (n : ℕ) (x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + 1 / ((n : ℝ) + 1))

noncomputable def F (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (c n * p.1, g n p.1)

lemma den_pos (n : ℕ) (x : ℝ) : 0 < x ^ 2 + 1 / ((n : ℝ) + 1) := by positivity

lemma g_zero (n : ℕ) : g n 0 = 0 := by simp [g]

lemma g_cont (n : ℕ) : Continuous (g n) := by
  unfold g
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => (den_pos n x).ne')

lemma g_smooth (n : ℕ) : ContDiff ℝ ⊤ (g n) := by
  unfold g
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => (den_pos n x).ne')

lemma c_even (n : ℕ) : |c (2 * n)| < 1 := by
  have e : c (2 * n) = -1 + 1 / (2 * (n:ℝ) + 2) := by
    unfold c; rw [pow_mul]; push_cast; norm_num
  rw [e, abs_lt]
  have h0 : (0:ℝ) < 1 / (2 * (n:ℝ) + 2) := by positivity
  have h1 : 1 / (2 * (n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
    linarith
  constructor <;> linarith

lemma c_odd (n : ℕ) : 1 < |c (2 * n + 1)| := by
  have e : c (2 * n + 1) = -1 - 1 / (2 * (n:ℝ) + 3) := by
    unfold c; rw [pow_succ, pow_mul]; push_cast; ring
  rw [e]
  have : (0:ℝ) < 1 / (2 * (n:ℝ) + 3) := by positivity
  rw [lt_abs]; right; linarith

lemma c_ne_one (n : ℕ) : c n ≠ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · intro h; have := c_even m; rw [h] at this; simp at this
  · intro h; have := c_odd m; rw [h] at this; simp at this

lemma c_tendsto : Tendsto c atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (tendsto_add_atTop_iff_nat 1).mpr this
      refine h2.congr (fun n => ?_)
      push_cast; ring_nf
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr (fun n => ?_)
    rw [norm_div, norm_pow]
    simp only [norm_neg, norm_one, one_pow, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
  have := h.const_add (-1 : ℝ)
  rw [add_zero] at this
  refine this.congr (fun n => ?_)
  simp [c]

lemma iter (n k : ℕ) (p : ℝ × ℝ) :
    (F n)^[k+1] p = (c n ^ (k+1) * p.1, g n (c n ^ k * p.1)) := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [F]
    congr 1
    ring

end OMA.S_mo_489640.Aux

namespace OMA.S_mo_489640.Aux
open Filter Topology

lemma stable_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ stable (F n) ↔ Tendsto (fun k : ℕ => (c n ^ (k+1) * p.1, g n (c n ^ k * p.1))) atTop (𝓝 0) := by
  unfold stable
  rw [Set.mem_setOf_eq, ← tendsto_add_atTop_iff_nat 1]
  simp only [iter]

lemma g_tend (n : ℕ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => g n (u k)) atTop (𝓝 0) := by
  have := ((g_cont n).tendsto 0).comp hu
  rw [g_zero] at this
  exact this

lemma limit_ne (p : ℝ × ℝ) (n : ℕ) : F n p = p ↔ p = 0 := by
  constructor
  · intro h
    obtain ⟨x, y⟩ := p
    simp only [F, Prod.mk.injEq] at h
    have hx : x = 0 := by
      have : (c n - 1) * x = 0 := by linarith [h.1]
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by linarith) (c_ne_one n)
      · exact h'
    subst hx
    rw [g_zero] at h
    simp [← h.2]
  · rintro rfl; simp [F, g_zero]

end OMA.S_mo_489640.Aux

open OMA.S_mo_489640 OMA.S_mo_489640.Aux Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold F
    exact (contDiff_const.mul contDiff_fst).prodMk (((g_smooth n).of_le le_top).comp contDiff_fst)
  · intro p
    obtain ⟨x, y⟩ := p
    unfold F limitMap
    refine Tendsto.prodMk_nhds ?_ ?_
    · have := c_tendsto.mul_const x
      simpa using this
    · by_cases hx : x = 0
      · subst hx; simp [g]
      · simp only [hx, if_false]
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hc : ContinuousAt (fun t : ℝ => x ^ 2 / (x ^ 2 + t)) 0 := by
          apply ContinuousAt.div (by fun_prop) (by fun_prop)
          simp; positivity
        have := hc.tendsto.comp h1
        have e : x ^ 2 / (x ^ 2 + 0) = 1 := by
          rw [add_zero, div_self (by positivity)]
        rw [e] at this
        exact this
  · intro hcont
    have hs : Tendsto (fun k : ℕ => ((1 / ((k:ℝ) + 1), (0:ℝ)) : ℝ × ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]
      exact h1.prodMk_nhds tendsto_const_nhds
    have := (hcont.tendsto.comp hs)
    have h2 := (continuous_snd.tendsto _).comp this
    have e : (Prod.snd ∘ limitMap ∘ fun k : ℕ => ((1 / ((k:ℝ) + 1), (0:ℝ)) : ℝ × ℝ)) = fun _ => (1:ℝ) := by
      funext k; simp [limitMap]; positivity
    rw [e] at h2
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    simp [limitMap] at this
  · intro p
    obtain ⟨x, y⟩ := p
    unfold limitMap
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      have hx : x = 0 := by linarith [h.1]
      subst hx
      simp at h
      simp [← h]
    · intro h
      simp only [Prod.mk_eq_zero] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  · intro n p
    exact limit_ne p n
  · intro n
    ext p
    simp only [Set.mem_univ, iff_true]
    rw [stable_iff]
    have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (c_even n)
    have ha : Tendsto (fun k : ℕ => c (2*n) ^ k * p.1) atTop (𝓝 0) := by
      simpa using h0.mul_const p.1
    have hb : Tendsto (fun k : ℕ => c (2*n) ^ (k+1) * p.1) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr ha
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]
    exact hb.prodMk_nhds (g_tend (2*n) ha)
  · intro n
    ext p
    rw [stable_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hx
      have h1 := (continuous_fst.tendsto _).comp h
      simp only [Function.comp_def, Prod.fst_zero] at h1
      have hpos : 0 < |p.1| := abs_pos.mpr hx
      have hge : ∀ k : ℕ, |p.1| ≤ |c (2*n+1) ^ (k+1) * p.1| := by
        intro k
        rw [abs_mul, abs_pow]
        have : 1 ≤ |c (2*n+1)| ^ (k+1) := one_le_pow₀ (c_odd n).le
        nlinarith
      have := (Metric.tendsto_atTop.mp h1) (|p.1|) hpos
      obtain ⟨N, hN⟩ := this
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at this
      linarith [hge N]
    · intro hx
      obtain ⟨x, y⟩ := p
      simp only at hx
      subst hx
      simp [g_zero]
