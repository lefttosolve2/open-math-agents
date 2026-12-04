import OMAStatements.S_mo_303109
import Mathlib

/-!
Upper bound: the entries of `A` are bounded on the compact set, and `|v i| * |v j| ≤ ∑ v k ^ 2`.
Lower bound: the quadratic form is continuous and positive on the compact set `K × sphere 0 1`
(sup norm), so it has a positive minimum `m`; scaling gives `m / (n + 1) * ∑ v k ^ 2 ≤ q x v`.
Second claim: apply the hypothesis to `K = {x}`. Third: `lam` has a positive minimum on `K`.
Fourth: `A x = diag x` on `(0,1)` with `x → 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  have hconv : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      ∑ i, v i * (M.mulVec v) i = ∑ i, ∑ j, v i * (M i j * v j) := by
    intro n M v
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hN0 : ∀ (n : ℕ) (v : Fin n → ℝ), 0 ≤ ∑ i, v i * v i :=
    fun n v => Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hNi : ∀ (n : ℕ) (v : Fin n → ℝ) (i : Fin n), v i * v i ≤ ∑ i, v i * v i :=
    fun n v i => Finset.single_le_sum (f := fun k => v k * v k)
      (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
  have hNpos : ∀ (n : ℕ) (v : Fin n → ℝ), v ≠ 0 → 0 < ∑ i, v i * v i := by
    intro n v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) (hNi n v i)
  have hU : ∀ (n : ℕ) (K : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsCompact K → ContinuousOn A K → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : Fin n → ℝ,
        ∑ i, v i * ((A x).mulVec v) i ≤ C * ∑ i, v i * v i := by
    intro n K A hK hA
    have hAij : ∀ i j, ContinuousOn (fun x => A x i j) K := fun i j =>
      (continuous_id.matrix_elem i j).comp_continuousOn hA
    choose M hM using fun i j => hK.exists_bound_of_continuousOn (hAij i j)
    refine ⟨∑ i, ∑ j, |M i j|,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
    intro x hx v
    rw [hconv, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |A x i j| ≤ |M i j| := by
      have := hM i j x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have h2 : |v i| * |v j| ≤ ∑ k, v k * v k := by
      have hi := hNi n v i
      have hj := hNi n v j
      nlinarith [sq_nonneg (|v i| - |v j|), abs_mul_abs_self (v i), abs_mul_abs_self (v j)]
    calc v i * (A x i j * v j) ≤ |v i * (A x i j * v j)| := le_abs_self _
      _ = |A x i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |M i j| * ∑ k, v k * v k := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  have hL : ∀ (n : ℕ) (K : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsCompact K → ContinuousOn A K →
      (∀ x ∈ K, ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i, v i * ((A x).mulVec v) i) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : Fin n → ℝ,
        c * ∑ i, v i * v i ≤ ∑ i, v i * ((A x).mulVec v) i := by
    intro n K A hK hA hpos
    have hAij : ∀ i j, ContinuousOn (fun x => A x i j) K := fun i j =>
      (continuous_id.matrix_elem i j).comp_continuousOn hA
    simp only [hconv] at hpos ⊢
    have hhom : ∀ x (t : ℝ) (w : Fin n → ℝ), ∑ i, ∑ j, (t • w) i * (A x i j * (t • w) j)
        = t * t * ∑ i, ∑ j, w i * (A x i j * w j) := by
      intro x t w
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcont : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, ∑ j, p.2 i * (A p.1 i j * p.2 j)) (K ×ˢ Metric.sphere 0 1) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((continuous_apply i).comp continuous_snd).continuousOn.mul
          (((hAij i j).comp continuousOn_fst fun p hp => hp.1).mul
            ((continuous_apply j).comp continuous_snd).continuousOn)
    rcases (K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with hE | hne
    · refine ⟨1, one_pos, fun x hx v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exfalso
        have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1 := Set.mk_mem_prod hx hw
        rw [hE] at this
        exact this
    · obtain ⟨p0, hp0, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn hne hcont
      obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ∑ i, ∑ j, p0.2 i * (A p0.1 i j * p0.2 j) := ⟨_, rfl⟩
      have hm : 0 < m := by
        rw [hm_def]
        apply hpos p0.1 hp0.1
        intro h
        have := hp0.2
        rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
        exact zero_ne_one this
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      refine ⟨m / (n + 1), div_pos hm hn1, fun x hx v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖v‖ := ⟨_, rfl⟩
      have htpos : 0 < t := ht ▸ norm_pos_iff.mpr hv
      have hw : t⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos,
          ← ht, inv_mul_cancel₀ htpos.ne']
      have hmin' : m ≤ ∑ i, ∑ j, (t⁻¹ • v) i * (A x i j * (t⁻¹ • v) j) := by
        rw [hm_def]
        exact isMinOn_iff.mp hmin (x, t⁻¹ • v) (Set.mk_mem_prod hx hw)
      have hNv : ∑ i, v i * v i ≤ (n + 1) * (t * t) := by
        have h1 : ∀ i, v i * v i ≤ t * t := by
          intro i
          have h := norm_le_pi_norm v i
          rw [Real.norm_eq_abs, ← ht] at h
          rw [← abs_mul_abs_self (v i)]
          exact mul_self_le_mul_self (abs_nonneg _) h
        calc ∑ i, v i * v i ≤ ∑ _i : Fin n, t * t := Finset.sum_le_sum fun i _ => h1 i
          _ = n * (t * t) := by simp
          _ ≤ (n + 1) * (t * t) := by nlinarith [mul_self_nonneg t]
      have hcm : m / (n + 1) * (n + 1) = m := div_mul_cancel₀ _ hn1.ne'
      calc m / (n + 1) * ∑ i, v i * v i ≤ m / (n + 1) * ((n + 1) * (t * t)) :=
            mul_le_mul_of_nonneg_left hNv (div_pos hm hn1).le
        _ = (m / (n + 1) * (n + 1)) * (t * t) := by ring
        _ = m * (t * t) := by rw [hcm]
        _ ≤ (∑ i, ∑ j, (t⁻¹ • v) i * (A x i j * (t⁻¹ • v) j)) * (t * t) :=
            mul_le_mul_of_nonneg_right hmin' (by positivity)
        _ = ∑ i, ∑ j, (t • t⁻¹ • v) i * (A x i j * (t • t⁻¹ • v) j) := by rw [hhom x t (t⁻¹ • v)]; ring
        _ = ∑ i, ∑ j, v i * (A x i j * v j) := by rw [smul_inv_smul₀ htpos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n U A _ hA hpos K hKU hK
    obtain ⟨c, hc, hcK⟩ := hL n K A hK (hA.mono hKU) fun x hx => hpos x (hKU hx)
    obtain ⟨C, _, hCK⟩ := hU n K A hK (hA.mono hKU)
    exact ⟨c, max c C, hc, le_max_left _ _, fun x hx v => ⟨hcK x hx v,
      (hCK x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hN0 n v))⟩⟩
  · intro n U A _ _ h x hx v hv
    obtain ⟨c, C, hc, _, h'⟩ := h {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
    exact lt_of_lt_of_le (mul_pos hc (hNpos n v hv)) (h' x (Set.mem_singleton x) v).1
  · intro n U A lam _ hA hlam hlpos hlb K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, le_rfl, fun x hx => absurd hx (Set.notMem_empty x)⟩
    obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (hlam.mono hKU)
    obtain ⟨C, _, hCK⟩ := hU n K A hK (hA.mono hKU)
    refine ⟨lam x0, max (lam x0) C, hlpos x0 (hKU hx0), le_max_left _ _,
      fun x hx v => ⟨?_, ?_⟩⟩
    · exact (mul_le_mul_of_nonneg_right (isMinOn_iff.mp hmin x hx) (hN0 n v)).trans
        (hlb x (hKU hx) v)
    · exact (hCK x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hN0 n v))
  · exact (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).continuousOn
  · intro x hx v hv
    have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    simp only [Fin.sum_univ_one, Matrix.mulVec_diagonal]
    have := mul_self_pos.mpr h0
    nlinarith [hx.1]
  · rintro ⟨c, hc, h⟩
    have hm : 0 < min c 1 := lt_min hc one_pos
    have := h (min c 1 / 2) ⟨by linarith, by linarith [min_le_right c 1]⟩ (fun _ => 1)
    simp only [Fin.sum_univ_one, Matrix.mulVec_diagonal, mul_one] at this
    linarith [min_le_left c 1]
