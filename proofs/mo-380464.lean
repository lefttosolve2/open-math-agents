import OMAStatements.S_mo_380464
import Mathlib

open OMA.S_mo_380464

open MeasureTheory Finset

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rank-one projection onto the `n`-th vector of an orthonormal family. -/
noncomputable def pr380464 (e : ℕ → H) (n : ℕ) : H →L[ℂ] H := (innerSL ℂ (e n)).smulRight (e n)

/-- The diagonal coefficient `A ↦ ⟪e k, A (e k)⟫`. -/
noncomputable def psi380464 (e : ℕ → H) (k : ℕ) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ (e k)).comp (ContinuousLinearMap.apply ℂ H (e k))

lemma pr_apply_380464 (e : ℕ → H) (n : ℕ) (x : H) :
    pr380464 e n x = (inner ℂ (e n) x) • e n := by
  simp [pr380464]

lemma psi_apply_380464 (e : ℕ → H) (k : ℕ) (A : H →L[ℂ] H) :
    psi380464 e k A = inner ℂ (e k) (A (e k)) := by
  simp [psi380464]

lemma psi_pr_380464 (e : ℕ → H) (he : Orthonormal ℂ e) (k n : ℕ) :
    psi380464 e k (pr380464 e n) = if n = k then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp he
  rw [psi_apply_380464, pr_apply_380464, inner_smul_right, ho, ho]
  by_cases h : n = k
  · subst h; simp
  · simp [h, Ne.symm h]

lemma psi_le_380464 (e : ℕ → H) (he : Orthonormal ℂ e) (k : ℕ) (A : H →L[ℂ] H) :
    ‖psi380464 e k A‖ ≤ ‖A‖ := by
  rw [psi_apply_380464]
  calc ‖inner ℂ (e k) (A (e k))‖ ≤ ‖e k‖ * ‖A (e k)‖ := norm_inner_le_norm _ _
    _ ≤ ‖e k‖ * (‖A‖ * ‖e k‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ := by rw [he.norm_eq_one]; ring

lemma sum_norm_le_380464 (e : ℕ → H) (he : Orthonormal ℂ e) (F : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) : ‖∑ n ∈ F, c n • pr380464 e n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  set l : ℕ → ℂ := fun n => c n * inner ℂ (e n) x with hl
  have hy : (∑ n ∈ F, c n • pr380464 e n) x = ∑ n ∈ F, l n • e n := by
    simp [pr_apply_380464, smul_smul, hl]
  rw [hy, one_mul]
  have h1 : ‖∑ n ∈ F, l n • e n‖ ^ 2 = ∑ n ∈ F, ‖l n‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, he.inner_sum l l F]
    rw [map_sum]
    apply sum_congr rfl; intro n _
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h2 : ∑ n ∈ F, ‖l n‖ ^ 2 ≤ ∑ n ∈ F, ‖inner ℂ (e n) x‖ ^ 2 := by
    apply sum_le_sum; intro n _
    rw [hl]; simp only [norm_mul]
    have := hc n
    have h0 : 0 ≤ ‖inner ℂ (e n) x‖ := norm_nonneg _
    have h0' : 0 ≤ ‖c n‖ := norm_nonneg _
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) h0' this) (sq_nonneg ‖inner ℂ (e n) x‖)]
  have h3 := he.sum_inner_products_le (s := F) (x := x)
  nlinarith [norm_nonneg (∑ n ∈ F, l n • e n), norm_nonneg x]

lemma summable_380464 (e : ℕ → H) (he : Orthonormal ℂ e) (φ : (H →L[ℂ] H) →L[ℂ] ℂ) :
    Summable (fun n => ‖φ (pr380464 e n)‖) := by
  refine summable_of_sum_le (c := ‖φ‖) (fun n => norm_nonneg _) (fun F => ?_)
  set c : ℕ → ℂ := fun n => star (φ (pr380464 e n)) / (‖φ (pr380464 e n)‖ : ℂ) with hc
  have hc1 : ∀ n, ‖c n‖ ≤ 1 := by
    intro n
    rw [hc]; simp only [norm_div, Complex.norm_real, norm_star, norm_norm]
    exact div_self_le_one _
  have hcz : ∀ n, c n * φ (pr380464 e n) = (‖φ (pr380464 e n)‖ : ℂ) := by
    intro n
    by_cases hz : φ (pr380464 e n) = 0
    · simp [hc, hz]
    · rw [hc, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul]
      have : (‖φ (pr380464 e n)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      field_simp
      simp
  have key : ((∑ n ∈ F, ‖φ (pr380464 e n)‖ : ℝ) : ℂ) = φ (∑ n ∈ F, c n • pr380464 e n) := by
    rw [map_sum]; push_cast
    apply sum_congr rfl; intro n _
    rw [map_smul, smul_eq_mul, hcz]
  have hnn : 0 ≤ ∑ n ∈ F, ‖φ (pr380464 e n)‖ := sum_nonneg (fun n _ => norm_nonneg _)
  calc ∑ n ∈ F, ‖φ (pr380464 e n)‖ = ‖((∑ n ∈ F, ‖φ (pr380464 e n)‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_of_nonneg hnn]
    _ = ‖φ (∑ n ∈ F, c n • pr380464 e n)‖ := by rw [key]
    _ ≤ ‖φ‖ * ‖∑ n ∈ F, c n • pr380464 e n‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (sum_norm_le_380464 e he F c hc1) (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

lemma integral_380464 (e : ℕ → H) (he : Orthonormal ℂ e) (φ : (H →L[ℂ] H) →L[ℂ] ℂ) :
    ∫ n in Set.univ, φ (pr380464 e n) ∂Measure.count = ∑' n, φ (pr380464 e n) := by
  rw [Measure.restrict_univ, integral_countable (integrable_count_iff.mpr (summable_380464 e he φ))]
  simp [Measure.real]

lemma not_pettis_380464 [CompleteSpace H] (e : ℕ → H) (he : Orthonormal ℂ e) :
    ¬ (∃ T : H →L[ℂ] H, ∀ φ : (H →L[ℂ] H) →L[ℂ] ℂ,
      (∫ n in Set.univ, φ (pr380464 e n) ∂Measure.count) = φ T) := by
  rintro ⟨T, hT⟩
  have hTk : ∀ k, psi380464 e k T = 1 := by
    intro k
    rw [← hT, integral_380464 e he]
    simp [psi_pr_380464 e he]
  set S := Submodule.span ℂ (Set.range (pr380464 e)) with hS
  set p := S.topologicalClosure with hp
  have hTp : T ∉ p := by
    intro hT'
    have hcl : T ∈ closure (S : Set (H →L[ℂ] H)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hT'
    obtain ⟨A, hA, hd⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hA
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset c.support
    have h0 : psi380464 e k (c.sum fun i a => a • pr380464 e i) = 0 := by
      rw [Finsupp.sum, map_sum]
      apply sum_eq_zero; intro i hi
      rw [map_smul, psi_pr_380464 e he]
      have : i ≠ k := fun h => hk (h ▸ hi)
      simp [this]
    have h1 := psi_le_380464 e he k (T - c.sum fun i a => a • pr380464 e i)
    rw [map_sub, hTk, h0, sub_zero, norm_one, ← dist_eq_norm] at h1
    linarith
  have : IsClosed (p : Set (H →L[ℂ] H)) := Submodule.isClosed_topologicalClosure S
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℂ (p.mkQ T)
  have hne : ‖p.mkQ T‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0; exact hTp ((Submodule.Quotient.mk_eq_zero p).mp h0)
  have hφ := hT (g.comp p.mkQL)
  rw [integral_380464 e he] at hφ
  have hz : ∀ n, (g.comp p.mkQL) (pr380464 e n) = 0 := by
    intro n
    have hm : pr380464 e n ∈ p :=
      Submodule.le_topologicalClosure S (Submodule.subset_span ⟨n, rfl⟩)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.mkQL_apply]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).mpr hm, map_zero]
  simp only [hz, tsum_zero] at hφ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.mkQL_apply] at hφ
  have : g (p.mkQ T) = 0 := by rw [Submodule.mkQ_apply]; exact hφ.symm
  rw [hg] at this
  exact hne (by simpa using this)

end

lemma ortho_380464 : Orthonormal ℂ (fun n : ℕ => (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Counterexample: on `ℓ²(ℕ)` with the counting measure on `ℕ`, the map `n ↦ P_n` (the
projection onto the `n`-th basis vector) is scalarly integrable, because
`∑ |φ(P_n)| ≤ ‖φ‖` for every functional `φ` (the operators `∑_(n ∈ F) c_n P_n` with `|c_n| ≤ 1`
have norm at most `1`).  It is not Pettis integrable over `ℕ`: a representing operator `T`
would satisfy `⟪e_k, T e_k⟫ = 1` for all `k`, so `T` lies at distance at least `1` from the span
of the `P_n`, and a Hahn-Banach functional vanishing on that closed span but not at `T`
contradicts `φ(T) = ∑ φ(P_n) = 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_380464.main := by
  refine ⟨lp (fun _ : ℕ => ℂ) 2, inferInstance, inferInstance, inferInstance, ℕ, inferInstance,
    Measure.count, pr380464 (fun n : ℕ => (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)), ?_, ?_⟩
  · intro φ
    exact integrable_count_iff.mpr (summable_380464 _ ortho_380464 φ)
  · intro h
    exact not_pettis_380464 _ ortho_380464 (h Set.univ MeasurableSet.univ)
