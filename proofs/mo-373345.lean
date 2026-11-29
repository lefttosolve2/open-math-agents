import OMAStatements.S_mo_373345

namespace OMA.P_mo_373345

open MeasureTheory OMA.S_mo_373345
open scoped Matrix

/-- The real vector space of `n × n` symmetric matrices as a submodule of `Matrix (Fin n) (Fin n) ℝ`. -/
private def SymSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c _ ha => ha.smul c

/-- For `P` positive semidefinite and nonzero, and `M` symmetric with `vᵀ M v > 0` for all `v ≠ 0`,
we have `tr(P M) > 0`. -/
private lemma trace_mul_pos_of_posSemidef_of_posDef {n : ℕ}
    {P M : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hP0 : P ≠ 0)
    (hM : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v)) :
    0 < (P * M).trace := by
  have hH : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hspec : P = U * Matrix.diagonal μ * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_orth : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUrow_ne : ∀ i : Fin n, Uᵀ i ≠ 0 := by
    intro i h0
    have h1 : (Uᵀ * U) i i = 1 := by rw [hU_orth, Matrix.one_apply_eq]
    have h2 : (Uᵀ * U) i i = 0 := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : U j i = 0 := by simpa [Matrix.transpose_apply] using congr_fun h0 j
      simp [hj]
    linarith
  have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := hP.eigenvalues_nonneg
  have hex_μ : ∃ i₀ : Fin n, 0 < μ i₀ := by
    by_contra hall
    push Not at hall
    have hμ0 : μ = 0 := funext fun i => le_antisymm (hall i) (hμ_nonneg i)
    apply hP0
    rw [hspec, hμ0]
    simp
  obtain ⟨i₀, hi₀⟩ := hex_μ
  have htr : (P * M).trace = ∑ i : Fin n, μ i * dotProduct (Uᵀ i) (M.mulVec (Uᵀ i)) := by
    calc (P * M).trace = (U * Matrix.diagonal μ * Uᵀ * M).trace := by rw [hspec]
      _ = (U * (Matrix.diagonal μ * (Uᵀ * M))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal μ * (Uᵀ * M) * U).trace := Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal μ * (Uᵀ * M * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin n, (Matrix.diagonal μ * (Uᵀ * M * U)) i i := rfl
      _ = ∑ i : Fin n, μ i * (Uᵀ * M * U) i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.diagonal_mul]
      _ = ∑ i : Fin n, μ i * dotProduct (Uᵀ i) (M.mulVec (Uᵀ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [htr]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hμ_nonneg i) (hM (Uᵀ i) (hUrow_ne i)).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hM (Uᵀ i₀) (hUrow_ne i₀))⟩

/-- The set of symmetric matrices satisfying `vᵀ A v > 0` for all `v ≠ 0` is open in `SymSubmodule n`. -/
private lemma isOpen_posDef_sym (n : ℕ) :
    IsOpen {A : SymSubmodule n | ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.1.mulVec v)} := by
  rw [isOpen_iff_mem_nhds]
  intro A hA
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let U : Set (SymSubmodule n × (Fin n → ℝ)) :=
    {p | 0 < dotProduct p.2 (p.1.1.mulVec p.2)}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun p : SymSubmodule n × (Fin n → ℝ) =>
        dotProduct p.2 (p.1.1.mulVec p.2)) := by
      have h1 : Continuous (fun p : SymSubmodule n × (Fin n → ℝ) =>
          ∑ i : Fin n, p.2 i * ∑ j : Fin n, p.1.1 i j * p.2 j) := by
        refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
        · exact (continuous_apply i).comp continuous_snd
        · refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
          · have hM : Continuous (fun p : SymSubmodule n × (Fin n → ℝ) => (p.1.1 : Fin n → Fin n → ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            exact (continuous_apply j).comp ((continuous_apply i).comp hM)
          · exact (continuous_apply j).comp continuous_snd
      exact h1
    exact isOpen_Ioi.preimage hcont
  have hsub : ({A} : Set (SymSubmodule n)) ×ˢ S ⊆ U := by
    rintro ⟨B, v⟩ ⟨hBA, hvS⟩
    have hBeq : B = A := Set.mem_singleton_iff.mp hBA
    have hv_ne : v ≠ 0 := by
      intro h0
      simp [S, h0] at hvS
    simpa [U, hBeq] using hA v hv_ne
  obtain ⟨V, W, hV_open, _, hAV, hSW, hVWU⟩ :=
    generalized_tube_lemma isCompact_singleton hS_comp hU_open hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hAV rfl)) ?_
  intro B hBV v hv
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Fin n → ℝ := ‖v‖⁻¹ • v
  have huS : u ∈ S := by
    simp [S, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hqB_u : 0 < dotProduct u (B.1.mulVec u) :=
    hVWU (a := (B, u)) ⟨hBV, hSW huS⟩
  have hscale : dotProduct v (B.1.mulVec v) = ‖v‖ ^ 2 * dotProduct u (B.1.mulVec u) := by
    simp only [u, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [hnorm_pos.ne']
  rw [hscale]
  exact mul_pos (sq_pos_of_pos hnorm_pos) hqB_u

/-- Elementwise integral of `u * S` is symmetric when `S x` is symmetric for every `x`. -/
private lemma weightedMatrixIntegral_isSymm {n d : ℕ}
    (S : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ x, (S x).IsSymm)
    (u : (Fin d → ℝ) → ℝ) : (weightedMatrixIntegral S u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedMatrixIntegral, Matrix.of_apply]
  congr 1
  ext x
  rw [(hS x).apply i j]

/-- Trace commutes with elementwise integration for `P` constant and `u` bounded measurable. -/
private lemma trace_mul_weightedMatrixIntegral {n d : ℕ}
    (S : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS_int : ∀ i j, Integrable (fun x => S x i j) volume)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin d → ℝ) → ℝ) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ C : ℝ, ∀ᵐ x, |u x| ≤ C) :
    (P * weightedMatrixIntegral S u).trace = ∫ x, u x * (P * S x).trace := by
  obtain ⟨C, hC⟩ := hu_bdd
  have huS_int : ∀ i j, Integrable (fun x => u x * S x i j) volume := fun i j =>
    (hS_int i j).bdd_mul hu_meas (by simpa [Real.norm_eq_abs] using hC)
  have hLHS : (P * weightedMatrixIntegral S u).trace =
      ∑ i : Fin n, ∑ j : Fin n, ∫ x, P i j * (u x * S x j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, weightedMatrixIntegral, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  rw [hLHS]
  have hint_ij : ∀ i j : Fin n, Integrable (fun x => P i j * (u x * S x j i)) volume :=
    fun i j => (huS_int j i).const_mul (P i j)
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hint_ij _ j)]
  rw [← integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
  congr 1
  ext x
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every linear functional `f` on `SymSubmodule n` is given by `A ↦ tr(P * A)` for a symmetric `P`. -/
private lemma exists_symm_matrix_repr {n : ℕ} (f : SymSubmodule n →ₗ[ℝ] ℝ) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧
      ∀ A : SymSubmodule n, f A = (P * A.1).trace := by
  let E : Fin n → Fin n → SymSubmodule n := fun i j =>
    ⟨((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))), by
      show (((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)))).IsSymm
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_single, Matrix.transpose_single, add_comm]⟩
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f (E i j)
  have hPsym : P.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, P, Matrix.of_apply]
    congr 1
    apply Subtype.ext
    simp only [E, add_comm]
  refine ⟨P, hPsym, fun A => ?_⟩
  have hAdecomp : A = ∑ i : Fin n, ∑ j : Fin n, A.1 i j • E i j := by
    apply Subtype.ext
    ext a b
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, E, Matrix.add_apply, Matrix.single_apply]
    have hsplit : ∀ i j : Fin n,
        A.1 i j * ((1 / 2 : ℝ) * ((if i = a ∧ j = b then (1 : ℝ) else 0) +
          (if j = a ∧ i = b then (1 : ℝ) else 0))) =
        (if i = a ∧ j = b then (1 / 2 : ℝ) * A.1 i j else 0) +
        (if j = a ∧ i = b then (1 / 2 : ℝ) * A.1 i j else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j = b then (1 / 2 : ℝ) * A.1 i j else 0) =
        (1 / 2 : ℝ) * A.1 a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have s2 : ∑ i : Fin n, ∑ j : Fin n, (if j = a ∧ i = b then (1 / 2 : ℝ) * A.1 i j else 0) =
        (1 / 2 : ℝ) * A.1 b a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hib]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [s1, s2, Matrix.IsSymm.apply A.2 b a]
    ring
  conv_lhs => rw [hAdecomp]
  rw [map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.IsSymm.apply A.2 j i, mul_comm]

end OMA.P_mo_373345

open MeasureTheory OMA.S_mo_373345 OMA.P_mo_373345 in
theorem OMA.solution : type_of% @OMA.S_mo_373345.main := by
  intro n d hn S hS_symm hS_int
  constructor
  · -- (→): Hahn-Banach separation in SymSubmodule n
    intro hno_pd
    let W : Set (SymSubmodule n) :=
      {M | ∃ u : (Fin d → ℝ) → ℝ,
        AEStronglyMeasurable u volume ∧ (∃ C : ℝ, ∀ᵐ x, |u x| ≤ C) ∧
        M.1 = weightedMatrixIntegral S u}
    let K : Set (SymSubmodule n) :=
      {A | ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.1.mulVec v)}
    have hW_zero : (0 : SymSubmodule n) ∈ W := by
      refine ⟨0, aestronglyMeasurable_const, ⟨0, ae_of_all _ fun _ => by simp⟩, ?_⟩
      ext i j; simp [weightedMatrixIntegral]
    have hW_smul : ∀ (r : ℝ) (M : SymSubmodule n), M ∈ W → r • M ∈ W := by
      rintro r M ⟨u, hu_m, ⟨C, hC⟩, hM⟩
      refine ⟨fun x => r * u x, hu_m.const_mul r,
        ⟨|r| * C, hC.mono fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)⟩, ?_⟩
      ext i j
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, hM, weightedMatrixIntegral, Matrix.of_apply]
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have hW_add : ∀ (M₁ M₂ : SymSubmodule n), M₁ ∈ W → M₂ ∈ W → M₁ + M₂ ∈ W := by
      rintro M₁ M₂ ⟨u₁, hm₁, ⟨C₁, hC₁⟩, hM₁⟩ ⟨u₂, hm₂, ⟨C₂, hC₂⟩, hM₂⟩
      refine ⟨fun x => u₁ x + u₂ x, hm₁.add hm₂,
        ⟨C₁ + C₂, (hC₁.and hC₂).mono fun x ⟨h1, h2⟩ => (abs_add_le _ _).trans (add_le_add h1 h2)⟩, ?_⟩
      ext i j
      have hi1 : Integrable (fun x => u₁ x * S x i j) volume :=
        (hS_int i j).bdd_mul hm₁ (by simpa [Real.norm_eq_abs] using hC₁)
      have hi2 : Integrable (fun x => u₂ x * S x i j) volume :=
        (hS_int i j).bdd_mul hm₂ (by simpa [Real.norm_eq_abs] using hC₂)
      change (M₁.1 + M₂.1) i j = ∫ x, (u₁ x + u₂ x) * S x i j
      rw [Matrix.add_apply, hM₁, hM₂]
      simp only [weightedMatrixIntegral, Matrix.of_apply]
      rw [← integral_add hi1 hi2]
      congr 1; ext x; ring
    have hW_conv : Convex ℝ W := by
      intro M₁ h1 M₂ h2 a b _ _ _
      exact hW_add _ _ (hW_smul a M₁ h1) (hW_smul b M₂ h2)
    have hK_conv : Convex ℝ K := by
      intro A hA B hB a b ha hb hab v hv
      have hrew : dotProduct v ((a • A.1 + b • B.1).mulVec v) =
          a * dotProduct v (A.1.mulVec v) + b * dotProduct v (B.1.mulVec v) := by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      show 0 < dotProduct v ((a • A.1 + b • B.1).mulVec v)
      rw [hrew]
      have hAv := hA v hv
      have hBv := hB v hv
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have : 0 < a * dotProduct v (A.1.mulVec v) := mul_pos ha' hAv
        have : 0 ≤ b * dotProduct v (B.1.mulVec v) := mul_nonneg hb hBv.le
        linarith
    have hK_open : IsOpen K := isOpen_posDef_sym n
    have hdisj : Disjoint W K := by
      rw [Set.disjoint_left]
      rintro M ⟨u, hm, hbdd, hM⟩ hMK
      obtain ⟨v, hv, hle⟩ := hno_pd u hm hbdd
      have hgt := hMK v hv
      rw [hM] at hgt
      linarith
    obtain ⟨f₀, c, hfK₀, hfW₀⟩ := geometric_hahn_banach_open hK_conv hK_open hW_conv hdisj.symm
    let f : SymSubmodule n →L[ℝ] ℝ := -f₀
    -- Since W is a linear subspace, f vanishes on W and c ≤ 0
    have hfW_zero : ∀ M ∈ W, f M = 0 := by
      intro M hM
      have hf₀M : f₀ M = 0 := by
        by_contra hne
        have hle := hfW₀ (((c - 1) / f₀ M) • M) (hW_smul _ M hM)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hle
        linarith
      simp [f, hf₀M]
    have hc_nonpos : c ≤ 0 := by
      have := hfW₀ 0 hW_zero
      simpa using this
    have hfK_pos : ∀ A ∈ K, 0 < f A := by
      intro A hA
      have := hfK₀ A hA
      simp only [f, neg_apply]
      linarith
    -- Represent f by a symmetric matrix P
    obtain ⟨P, hPsym, hPrepr⟩ := exists_symm_matrix_repr f.toLinearMap
    have hP_K : ∀ A ∈ K, 0 < (P * A.1).trace := by
      intro A hA
      have := hfK_pos A hA
      rwa [show f A = f.toLinearMap A from rfl, hPrepr A] at this
    -- Show P ≠ 0 by testing the identity matrix I ∈ K
    have hI_K : (⟨1, Matrix.isSymm_one⟩ : SymSubmodule n) ∈ K := by
      intro v hv
      simp only [Matrix.one_mulVec]
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hP_tr_pos : 0 < P.trace := by
      have := hP_K ⟨1, Matrix.isSymm_one⟩ hI_K
      simpa using this
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at hP_tr_pos; exact lt_irrefl 0 hP_tr_pos
    -- Show P.PosSemidef by testing v vᵀ + ε I ∈ K for all ε > 0
    have hP_psd : P.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, hPsym.apply], fun v => ?_⟩
      by_contra hlt
      push Not at hlt
      set val := dotProduct v (P.mulVec v)
      have hval_neg : val < 0 := by simpa [val] using hlt
      set ε : ℝ := (-val) / (2 * P.trace)
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr hval_neg) (by linarith)
      let Aε : SymSubmodule n := ⟨Matrix.vecMulVec v v + ε • 1, by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
        ring⟩
      have hAε_K : Aε ∈ K := by
        intro w hw
        have h1 : dotProduct w ((Matrix.vecMulVec v v).mulVec w) = (dotProduct v w) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have h2 : 0 < dotProduct w ((ε • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec w) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_pos hε_pos (hI_K w hw)
        show 0 < dotProduct w ((Matrix.vecMulVec v v + ε • 1).mulVec w)
        rw [Matrix.add_mulVec, dotProduct_add, h1]
        linarith [sq_nonneg (dotProduct v w)]
      have hpos := hP_K Aε hAε_K
      have htr_eval : (P * Aε.1).trace = val + ε * P.trace := by
        simp only [Aε, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
        congr 1
        simp only [val, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPsym.apply j i]; ring
      rw [htr_eval] at hpos
      have hcancel : ε * P.trace = -val / 2 := by
        simp only [ε]
        field_simp [hP_tr_pos.ne']
      linarith
    -- Show (P * S x).trace = 0 a.e. using u(x) = sign(tr(P * S x))
    refine ⟨P, hP_psd, hP_ne, ?_⟩
    let g : (Fin d → ℝ) → ℝ := fun x => (P * S x).trace
    have hg_int : Integrable g volume := by
      have : g = fun x => ∑ i : Fin n, ∑ j : Fin n, P i j * S x j i := by
        ext x; simp [g, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [this]
      exact integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => (hS_int j i).const_mul (P i j)
    let g' : (Fin d → ℝ) → ℝ := hg_int.aestronglyMeasurable.mk g
    have hg'_meas : StronglyMeasurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk
    have hg_ae : g =ᵐ[volume] g' := hg_int.aestronglyMeasurable.ae_eq_mk
    let u : (Fin d → ℝ) → ℝ := fun x => if 0 ≤ g' x then 1 else -1
    have hu_meas : AEStronglyMeasurable u volume := by
      have hm : Measurable u := Measurable.ite (measurableSet_le measurable_const hg'_meas.measurable)
        measurable_const measurable_const
      exact hm.aestronglyMeasurable
    have hu_bdd : ∃ C : ℝ, ∀ᵐ x, |u x| ≤ C :=
      ⟨1, ae_of_all _ fun x => by simp only [u]; split_ifs <;> norm_num⟩
    have hM_W : (⟨weightedMatrixIntegral S u, weightedMatrixIntegral_isSymm S hS_symm u⟩ : SymSubmodule n) ∈ W :=
      ⟨u, hu_meas, hu_bdd, rfl⟩
    have htr0 : (P * weightedMatrixIntegral S u).trace = 0 := by
      have := hfW_zero _ hM_W
      rwa [show f _ = f.toLinearMap _ from rfl, hPrepr _] at this
    rw [trace_mul_weightedMatrixIntegral S hS_int P u hu_meas hu_bdd] at htr0
    have habs_ae : (fun x => u x * g x) =ᵐ[volume] (fun x => |g x|) := by
      filter_upwards [hg_ae] with x hx
      simp only [u, ← hx]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have habs_int0 : ∫ x, |g x| = 0 := by
      rw [← integral_congr_ae habs_ae]
      exact htr0
    have habs_zero : (fun x => |g x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg (g x)) hg_int.abs).mp habs_int0
    filter_upwards [habs_zero] with x hx
    exact abs_eq_zero.mp hx
  · -- (←): Direct trace contradiction
    rintro ⟨P, hP_psd, hP_ne, hae⟩ u hu_meas hu_bdd
    by_contra hno
    push Not at hno
    have htr_pos : 0 < (P * weightedMatrixIntegral S u).trace :=
      trace_mul_pos_of_posSemidef_of_posDef hP_psd hP_ne hno
    rw [trace_mul_weightedMatrixIntegral S hS_int P u hu_meas hu_bdd] at htr_pos
    have h0 : ∫ x, u x * (P * S x).trace = 0 := by
      have hmul0 : (fun x => u x * (P * S x).trace) =ᵐ[volume] (fun _ => 0) := by
        filter_upwards [hae] with x hx
        simp [hx]
      rw [integral_congr_ae hmul0, integral_zero]
    linarith
