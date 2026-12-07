import OMAStatements.S_mo_324647

open scoped InnerProductSpace

namespace OMA.S_mo_324647

private lemma eigenspace_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (μ : ℂ) :
    IsClosed ((Module.End.eigenspace K.toLinearMap μ : Submodule ℂ H) : Set H) := by
  have h_eq : ((Module.End.eigenspace K.toLinearMap μ : Submodule ℂ H) : Set H) =
      (fun v : H => K v - μ • v) ⁻¹' {0} := by
    ext v
    simp [sub_eq_zero]
  rw [h_eq]
  exact isClosed_singleton.preimage (K.continuous.sub (continuous_const.smul continuous_id))

private lemma eigenspace_real_eigenvalue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) {μ : ℂ} {v : H}
    (hv : v ∈ Module.End.eigenspace K.toLinearMap μ) (hv0 : v ≠ 0) :
    starRingEnd ℂ μ = μ := by
  rw [Module.End.mem_eigenspace_iff] at hv
  change K v = μ • v at hv
  have h1 : ⟪K v, v⟫_ℂ = ⟪v, K v⟫_ℂ := hK v v
  rw [hv, inner_smul_left, inner_smul_right] at h1
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv0
  exact mul_right_cancel₀ hvv h1

private lemma eigenspace_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) {μ₁ μ₂ : ℂ}
    (hne : μ₁ ≠ μ₂) {v₁ v₂ : H}
    (hv₁ : v₁ ∈ Module.End.eigenspace K.toLinearMap μ₁)
    (hv₂ : v₂ ∈ Module.End.eigenspace K.toLinearMap μ₂) :
    ⟪v₁, v₂⟫_ℂ = 0 := by
  by_cases h0 : v₁ = 0
  · simp [h0]
  have hstar : starRingEnd ℂ μ₁ = μ₁ := eigenspace_real_eigenvalue K hK hv₁ h0
  rw [Module.End.mem_eigenspace_iff] at hv₁ hv₂
  change K v₁ = μ₁ • v₁ at hv₁
  change K v₂ = μ₂ • v₂ at hv₂
  have h1 : ⟪K v₁, v₂⟫_ℂ = ⟪v₁, K v₂⟫_ℂ := hK v₁ v₂
  rw [hv₁, hv₂, inner_smul_left, inner_smul_right, hstar] at h1
  have hsub : (μ₁ - μ₂) * ⟪v₁, v₂⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma eigenComponent_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    eigenComponent K μ x ∈ Module.End.eigenspace K.toLinearMap μ := by
  have : CompleteSpace (Module.End.eigenspace K.toLinearMap μ) :=
    (eigenspace_isClosed K μ).completeSpace_coe
  exact (Module.End.eigenspace K.toLinearMap μ).starProjection_apply_mem x

private lemma eigenComponent_inner_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H)
    {y : H} (hy : y ∈ Module.End.eigenspace K.toLinearMap μ) :
    ⟪y, x⟫_ℂ = ⟪y, eigenComponent K μ x⟫_ℂ := by
  have : CompleteSpace (Module.End.eigenspace K.toLinearMap μ) :=
    (eigenspace_isClosed K μ).completeSpace_coe
  have hperp := (Module.End.eigenspace K.toLinearMap μ).sub_starProjection_mem_orthogonal x
  rw [Submodule.mem_orthogonal] at hperp
  have h0 : ⟪y, x - eigenComponent K μ x⟫_ℂ = 0 := hperp y hy
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0

private lemma eigenComponent_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    ⟪eigenComponent K μ x, x⟫_ℂ = (‖eigenComponent K μ x‖ ^ 2 : ℂ) := by
  rw [eigenComponent_inner_eq_self K μ x (eigenComponent_mem K μ x), inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma eigenComponent_inner_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (μ z : ℂ) (x : H) :
    ⟪eigenComponent K μ x, K x - z • x⟫_ℂ = (μ - z) * (‖eigenComponent K μ x‖ ^ 2 : ℂ) := by
  set v := eigenComponent K μ x
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv : v ∈ Module.End.eigenspace K.toLinearMap μ := eigenComponent_mem K μ x
  have hstar : starRingEnd ℂ μ = μ := eigenspace_real_eigenvalue K hK hv hv0
  rw [Module.End.mem_eigenspace_iff] at hv
  change K v = μ • v at hv
  have hKv : ⟪v, K x⟫_ℂ = ⟪K v, x⟫_ℂ := (hK v x).symm
  rw [inner_sub_right, inner_smul_right, hKv, hv, inner_smul_left, hstar,
    eigenComponent_inner_self]
  push_cast
  ring

private lemma norm_sum_sq_of_pairwise_orthogonal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (F : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ F, f i‖ ^ 2 = ∑ i ∈ F, ‖f i‖ ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hperp : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => has (h ▸ hi))
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) hperp
    simp only [← sq] at h
    rw [h]
    congr 1
    exact ih fun i hi j hj hij =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

private lemma finset_bessel_weighted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (x : H) (z : ℂ) (F : Finset ℂ) :
    ∑ μ ∈ F, ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 ≤ ‖K x - z • x‖ ^ 2 := by
  set v : ℂ → H := fun μ => eigenComponent K μ x
  set w : H := ∑ μ ∈ F, (μ - z) • v μ
  have horth : ∀ μ₁ ∈ F, ∀ μ₂ ∈ F, μ₁ ≠ μ₂ → ⟪(μ₁ - z) • v μ₁, (μ₂ - z) • v μ₂⟫_ℂ = 0 := by
    intro μ₁ _ μ₂ _ hne
    rw [inner_smul_left, inner_smul_right,
      eigenspace_orthogonal K hK hne (eigenComponent_mem K μ₁ x) (eigenComponent_mem K μ₂ x)]
    simp
  have hw_norm : ‖w‖ ^ 2 = ∑ μ ∈ F, ‖μ - z‖ ^ 2 * ‖v μ‖ ^ 2 := by
    rw [norm_sum_sq_of_pairwise_orthogonal F (fun μ => (μ - z) • v μ) horth]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [norm_smul, mul_pow]
  have hw_inner : ⟪w, K x - z • x⟫_ℂ = (‖w‖ ^ 2 : ℂ) := by
    calc ⟪w, K x - z • x⟫_ℂ
        = ∑ μ ∈ F, ⟪(μ - z) • v μ, K x - z • x⟫_ℂ := by dsimp [w]; rw [sum_inner]
      _ = ∑ μ ∈ F, star (μ - z) * ⟪v μ, K x - z • x⟫_ℂ := by
          refine Finset.sum_congr rfl fun μ _ => inner_smul_left _ _ _
      _ = ∑ μ ∈ F, star (μ - z) * ((μ - z) * (‖v μ‖ ^ 2 : ℂ)) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [eigenComponent_inner_sub K hK μ z x]
      _ = ∑ μ ∈ F, ((‖μ - z‖ ^ 2 * ‖v μ‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hconj : star (μ - z) * (μ - z) = (‖μ - z‖ ^ 2 : ℂ) := by
            simpa [Complex.star_def] using Complex.conj_mul' (μ - z)
          rw [← mul_assoc, hconj]
          norm_cast
      _ = (‖w‖ ^ 2 : ℂ) := by
          norm_cast
          exact hw_norm.symm
  have hcs : ‖w‖ ^ 2 ≤ ‖w‖ * ‖K x - z • x‖ := by
    have hnorm : ‖⟪w, K x - z • x⟫_ℂ‖ = ‖w‖ ^ 2 := by
      rw [hw_inner, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    rw [← hnorm]
    exact norm_inner_le_norm w (K x - z • x)
  rw [← hw_norm]
  by_cases hw0 : ‖w‖ = 0
  · simp [hw0]
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
  have hle : ‖w‖ ≤ ‖K x - z • x‖ := by nlinarith
  exact pow_le_pow_left₀ (norm_nonneg w) hle 2

private lemma part1_finset_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (x : H) (z : ℂ) (ε : ℝ) (hε : ‖K x - z • x‖ ≤ ε) (δ : ℝ) (hδ : 0 < δ)
    (F : Finset ℂ) :
    ∑ μ ∈ F, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ (ε / δ) ^ 2 := by
  classical
  let F' := F.filter (fun μ => δ ≤ ‖μ - z‖)
  have hsum_eq : ∑ μ ∈ F, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) =
      ∑ μ ∈ F', ‖eigenComponent K μ x‖ ^ 2 := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have h1 : δ ^ 2 * ∑ μ ∈ F', ‖eigenComponent K μ x‖ ^ 2 ≤
      ∑ μ ∈ F', ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => ?_
    have hμ_ge : δ ≤ ‖μ - z‖ := (Finset.mem_filter.mp hμ).2
    have hsq : δ ^ 2 ≤ ‖μ - z‖ ^ 2 := pow_le_pow_left₀ hδ.le hμ_ge 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h2 : ∑ μ ∈ F', ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 ≤ ‖K x - z • x‖ ^ 2 :=
    finset_bessel_weighted K hK x z F'
  have h3 : ‖K x - z • x‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hε 2
  have h4 : δ ^ 2 * ∑ μ ∈ F', ‖eigenComponent K μ x‖ ^ 2 ≤ ε ^ 2 := h1.trans (h2.trans h3)
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [div_pow, le_div_iff₀ hδ2]
  linarith

private lemma part1_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (x : H) (z : ℂ) (ε : ℝ) (hε : ‖K x - z • x‖ ≤ ε) (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) :=
  summable_of_sum_le
    (fun μ => by dsimp; split_ifs <;> positivity)
    (part1_finset_bound K hK x z ε hε δ hδ)

private lemma part1_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (x : H) (z : ℂ) (ε : ℝ) (hε : ‖K x - z • x‖ ≤ ε) (δ : ℝ) (hδ : 0 < δ) :
    (∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ (ε / δ) ^ 2 :=
  Real.tsum_le_of_sum_le
    (fun μ => by dsimp; split_ifs <;> positivity)
    (part1_finset_bound K hK x z ε hε δ hδ)

private lemma mem_iSup_eigenspace_exists_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : H →L[ℂ] H) {y : H}
    (hy : y ∈ ⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ) :
    ∃ F : Finset ℂ, y ∈ ⨆ μ ∈ F, Module.End.eigenspace K.toLinearMap μ := by
  refine Submodule.iSup_induction (p := fun μ => Module.End.eigenspace K.toLinearMap μ)
    (motive := fun w => ∃ F : Finset ℂ, w ∈ ⨆ μ ∈ F, Module.End.eigenspace K.toLinearMap μ)
    hy ?_ ?_ ?_
  · intro μ w hw
    refine ⟨{μ}, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self μ) hw)⟩
  · exact ⟨∅, Submodule.zero_mem _⟩
  · rintro w₁ w₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
    classical
    have hle₁ : (⨆ μ ∈ F₁, Module.End.eigenspace K.toLinearMap μ) ≤
        ⨆ μ ∈ F₁ ∪ F₂, Module.End.eigenspace K.toLinearMap μ :=
      iSup₂_le fun μ hμ => le_iSup_of_le μ (le_iSup_of_le (Finset.mem_union_left F₂ hμ) le_rfl)
    have hle₂ : (⨆ μ ∈ F₂, Module.End.eigenspace K.toLinearMap μ) ≤
        ⨆ μ ∈ F₁ ∪ F₂, Module.End.eigenspace K.toLinearMap μ :=
      iSup₂_le fun μ hμ => le_iSup_of_le μ (le_iSup_of_le (Finset.mem_union_right F₁ hμ) le_rfl)
    exact ⟨F₁ ∪ F₂, Submodule.add_mem _ (hle₁ hF₁) (hle₂ hF₂)⟩

private lemma part2_exists {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H)
    (hKc : IsCompactOperator K) (hKs : K.IsSymmetric)
    (x : H) (z : ℂ) (ε : ℝ) (hx : ‖x‖ = 1) (hε : ‖K x - z • x‖ ≤ ε)
    (δ : ℝ) (hδ : ε < δ) :
    ∃ (μ : ℂ) (v : H), ‖μ - z‖ < δ ∧ K v = μ • v ∧ inner ℂ v x ≠ 0 := by
  by_contra! hno
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hδ0 : 0 < δ := lt_of_le_of_lt hε0 hδ
  have hcomp_zero : ∀ μ : ℂ, ‖μ - z‖ < δ → eigenComponent K μ x = 0 := by
    intro μ hμ
    have hv_mem := eigenComponent_mem K μ x
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hinner0 : ⟪eigenComponent K μ x, x⟫_ℂ = 0 := hno μ (eigenComponent K μ x) hμ hv_mem
    rw [eigenComponent_inner_self] at hinner0
    have hsq0 : ‖eigenComponent K μ x‖ ^ 2 = 0 := by exact_mod_cast hinner0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hfun_eq : (fun μ : ℂ => ‖eigenComponent K μ x‖ ^ 2) =
      (fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) := by
    ext μ
    split_ifs with h
    · rfl
    · simp [hcomp_zero μ (lt_of_not_ge h)]
  have hsummable : Summable (fun μ : ℂ => ‖eigenComponent K μ x‖ ^ 2) := by
    rw [hfun_eq]
    exact part1_summable K hKs x z ε hε δ hδ0
  have htsum_le : (∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2) ≤ (ε / δ) ^ 2 := by
    rw [hfun_eq]
    exact part1_bound K hKs x z ε hε δ hδ0
  have hratio_nonneg : 0 ≤ ε / δ := div_nonneg hε0 hδ0.le
  have hratio_lt : ε / δ < 1 := (div_lt_one hδ0).mpr hδ
  have hsq_lt : (ε / δ) ^ 2 < 1 := by nlinarith
  set r : ℝ := Real.sqrt (1 - (ε / δ) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 1 - (ε / δ) ^ 2 := Real.sq_sqrt (by linarith)
  have hbot : (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ)ᗮ = ⊥ :=
    K.orthogonalComplement_iSup_eigenspaces_eq_bot hKc hKs
  have hclosure : (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hbot
  have hx_mem : x ∈ (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ).topologicalClosure := by
    rw [hclosure]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx_mem
  obtain ⟨y, hy_mem, hy_dist⟩ := hx_mem r hr_pos
  rw [SetLike.mem_coe] at hy_mem
  obtain ⟨F, hyF⟩ := mem_iSup_eigenspace_exists_finset K hy_mem
  classical
  set p : H := ∑ μ ∈ F, eigenComponent K μ x
  have hp_mem : p ∈ ⨆ μ ∈ F, Module.End.eigenspace K.toLinearMap μ := by
    refine Submodule.sum_mem _ fun μ hμ => ?_
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (eigenComponent_mem K μ x))
  have hxp_orth_elem : ∀ μ ∈ F, ∀ w ∈ Module.End.eigenspace K.toLinearMap μ, ⟪w, x - p⟫_ℂ = 0 := by
    intro μ hμ w hw
    have hwp : ⟪w, p⟫_ℂ = ⟪w, x⟫_ℂ := by
      dsimp [p]
      rw [inner_sum, Finset.sum_eq_single μ]
      · exact (eigenComponent_inner_eq_self K μ x hw).symm
      · intro μ' _ hne
        exact eigenspace_orthogonal K hKs hne.symm hw (eigenComponent_mem K μ' x)
      · intro hnot
        exact absurd hμ hnot
    rw [inner_sub_right, hwp, sub_self]
  have hxp_orth : x - p ∈ (⨆ μ ∈ F, Module.End.eigenspace K.toLinearMap μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal]
    intro w hw
    by_cases hμ : μ ∈ F
    · have hw' : w ∈ Module.End.eigenspace K.toLinearMap μ := by simpa [hμ] using hw
      exact hxp_orth_elem μ hμ w hw'
    · have hw0 : w = 0 := by simpa [hμ] using hw
      simp [hw0]
  rw [Submodule.mem_orthogonal] at hxp_orth
  have hp_orth : ⟪x - p, p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hxp_orth p hp_mem)
  have hpy_orth : ⟪x - p, p - y⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hxp_orth (p - y) (Submodule.sub_mem _ hp_mem hyF))
  have hx_pyth : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - p) p hp_orth
    rw [sub_add_cancel] at h
    simpa only [← sq] using h
  have hxy_pyth : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - y‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - p) (p - y) hpy_orth
    have hsub : (x - p) + (p - y) = x - y := by abel
    rw [hsub] at h
    simpa only [← sq] using h
  have hxy_lt : ‖x - y‖ < r := by simpa [dist_eq_norm] using hy_dist
  have hxy_sq_lt : ‖x - y‖ ^ 2 < r ^ 2 := by
    nlinarith [norm_nonneg (x - y)]
  have hxp_sq_lt : ‖x - p‖ ^ 2 < 1 - (ε / δ) ^ 2 := by
    have hle : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith [sq_nonneg ‖p - y‖]
    linarith
  have hp_sq_gt : (ε / δ) ^ 2 < ‖p‖ ^ 2 := by
    rw [hx, one_pow] at hx_pyth
    linarith
  have hp_norm_sum : ‖p‖ ^ 2 = ∑ μ ∈ F, ‖eigenComponent K μ x‖ ^ 2 := by
    refine norm_sum_sq_of_pairwise_orthogonal F (fun μ => eigenComponent K μ x) ?_
    intro μ₁ _ μ₂ _ hne
    exact eigenspace_orthogonal K hKs hne (eigenComponent_mem K μ₁ x) (eigenComponent_mem K μ₂ x)
  have hsum_le_tsum : ∑ μ ∈ F, ‖eigenComponent K μ x‖ ^ 2 ≤ ∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2 :=
    hsummable.sum_le_tsum F (fun _ _ => sq_nonneg _)
  linarith

end OMA.S_mo_324647

theorem OMA.solution : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hKc hKs x z ε hx hε
  refine ⟨fun δ hδ => OMA.S_mo_324647.part1_bound K hKs x z ε hε δ hδ, ?_⟩
  intro δ hδ
  exact OMA.S_mo_324647.part2_exists K hKc hKs x z ε hx hε δ hδ
