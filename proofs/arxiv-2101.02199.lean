import OMAStatements.S_arxiv_2101_02199

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OMA.P_arxiv_2101_02199

private lemma memLp_two_of_comp_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g)
    (hcomp : MemLp (g ∘ φ) 2 μ) : MemLp g 2 ν := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  have hnorm : eLpNorm g 2 ν = eLpNorm (g ∘ φ) 2 μ :=
    (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hφ).symm
  rw [hnorm]
  exact hcomp.eLpNorm_lt_top

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hg)]

private lemma variance_comp_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g) :
    Var[g ∘ φ; μ] = Var[g; ν] := by
  have hgφ : AEMeasurable (g ∘ φ) μ := (hg.comp hφ.measurable).aemeasurable
  rw [variance_eq_integral hgφ, variance_eq_integral hg.aemeasurable]
  have hint : μ[g ∘ φ] = ν[g] := integral_comp_measurePreserving hφ hg.aestronglyMeasurable
  simp_rw [hint]
  exact integral_comp_measurePreserving hφ ((hg.sub_const _).pow_const 2).aestronglyMeasurable

private lemma sq_integral_le_integral_sq {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {h : E → ℝ} (hh : MemLp h 2 ν) :
    (∫ x, h x ∂ν) ^ 2 ≤ ∫ x, h x ^ 2 ∂ν := by
  have hvar := variance_nonneg h ν
  rw [variance_eq_sub hh] at hvar
  simpa [Pi.pow_apply] using hvar

private lemma variance_eq_half_double_integral {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {h : E → ℝ} (hh : MemLp h 2 ν) :
    Var[h; ν] = (1 / 2 : ℝ) * ∫ x, ∫ y, (h x - h y) ^ 2 ∂ν ∂ν := by
  have h1 : Integrable h ν := hh.integrable one_le_two
  have h2 : Integrable (fun x => h x ^ 2) ν := hh.integrable_sq
  have hinner : ∀ x : E,
      ∫ y, (h x - h y) ^ 2 ∂ν = h x ^ 2 - 2 * h x * ν[h] + ∫ y, h y ^ 2 ∂ν := by
    intro x
    have hi : Integrable (fun y => h x ^ 2 - 2 * h x * h y) ν :=
      (integrable_const (h x ^ 2)).sub (h1.const_mul (2 * h x))
    have hsub : (fun y => (h x - h y) ^ 2) = fun y => h x ^ 2 - 2 * h x * h y + h y ^ 2 := by
      ext y; ring
    rw [hsub, integral_add hi h2, integral_sub (integrable_const (h x ^ 2)) (h1.const_mul (2 * h x)),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]
  simp_rw [hinner]
  have hi_outer : Integrable (fun x => h x ^ 2 - 2 * h x * ν[h]) ν :=
    h2.sub ((h1.const_mul 2).mul_const (ν[h]))
  rw [integral_add hi_outer (integrable_const _),
    integral_sub h2 ((h1.const_mul 2).mul_const (ν[h])),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hmul : ∫ x, 2 * h x * ν[h] ∂ν = 2 * ν[h] * ν[h] := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_const]
  rw [hmul, variance_eq_sub hh]
  simp only [Pi.pow_apply]
  ring

private lemma measurePreserving_update {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 j p.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 j p.2) := by
    refine measurable_pi_lambda _ (fun k => ?_)
    by_cases hk : k = j
    · subst hk
      simpa [Function.update] using measurable_snd
    · simp only [Function.update, dif_neg hk]
      exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k => if k = j then Set.univ else s k) ×ˢ s j := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = j
        · simp [hk]
        · simpa [hk, Function.update] using h k
      · simpa [Function.update] using h j
    · rintro ⟨hy, hz⟩ k
      by_cases hk : k = j
      · subst hk; simpa [Function.update] using hz
      · simpa [hk, Function.update] using hy k
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ k : Fin n, μ k (if k = j then Set.univ else s k)) * μ j (s j) =
      (∏ k ∈ Finset.univ.erase j, μ k (s k)) * μ j (s j) := by
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, measure_univ, one_mul]
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [hkj]
  rw [hprod, mul_comm, Finset.mul_prod_erase Finset.univ (fun k => μ k (s k)) (Finset.mem_univ j)]

private lemma integrable_sq_update {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin n → ℝ) → ℝ}
    (hf2 : MemLp f 2 (Measure.pi μ)) (i : Fin n) :
    Integrable (fun p : (Fin n → ℝ) × ℝ => (f p.1 - f (Function.update p.1 i p.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) := by
  have h1 : MemLp (fun p : (Fin n → ℝ) × ℝ => f p.1) 2 ((Measure.pi μ).prod (μ i)) :=
    hf2.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun p : (Fin n → ℝ) × ℝ => f (Function.update p.1 i p.2)) 2
      ((Measure.pi μ).prod (μ i)) :=
    hf2.comp_measurePreserving (measurePreserving_update μ i)
  exact (h1.sub h2).integrable_sq

private lemma variance_prod_decomp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : α × β → ℝ) (hg_meas : Measurable g) (hg2 : MemLp g 2 (μ.prod ν)) :
    let F : β → ℝ := fun y => ∫ x, g (x, y) ∂μ
    Measurable F ∧ MemLp F 2 ν ∧
      Var[g; μ.prod ν] =
        (1 / 2 : ℝ) * ∫ y, ∫ x, ∫ x', (g (x, y) - g (x', y)) ^ 2 ∂μ ∂μ ∂ν + Var[F; ν] := by
  intro F
  have hF_sm : StronglyMeasurable F :=
    hg_meas.stronglyMeasurable.integral_prod_left'
  have hF_meas : Measurable F := hF_sm.measurable
  have hg1 : Integrable g (μ.prod ν) := hg2.integrable one_le_two
  have hg_sq : Integrable (fun p => g p ^ 2) (μ.prod ν) := hg2.integrable_sq
  have hae_sq : ∀ᵐ y ∂ν, Integrable (fun x => g (x, y) ^ 2) μ := hg_sq.prod_left_ae
  have hae_memLp : ∀ᵐ y ∂ν, MemLp (fun x => g (x, y)) 2 μ := by
    filter_upwards [hae_sq] with y hy
    exact (memLp_two_iff_integrable_sq
      (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hy
  have hF_sq_bound : ∀ᵐ y ∂ν, F y ^ 2 ≤ ∫ x, g (x, y) ^ 2 ∂μ := by
    filter_upwards [hae_memLp] with y hy
    exact sq_integral_le_integral_sq μ hy
  have hint_sq_y : Integrable (fun y => ∫ x, g (x, y) ^ 2 ∂μ) ν := hg_sq.integral_prod_right
  have hF_sq_int : Integrable (fun y => F y ^ 2) ν := by
    refine Integrable.mono' hint_sq_y (hF_sm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hF_sq_bound] with y hy
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F y))] using hy
  have hF2 : MemLp F 2 ν :=
    (memLp_two_iff_integrable_sq hF_sm.aestronglyMeasurable).2 hF_sq_int
  refine ⟨hF_meas, hF2, ?_⟩
  have hvar_g : Var[g; μ.prod ν] = (∫ y, ∫ x, g (x, y) ^ 2 ∂μ ∂ν) - (∫ y, F y ∂ν) ^ 2 := by
    rw [variance_eq_sub hg2]
    congr 1
    · exact integral_prod_symm (fun p => g p ^ 2) hg_sq
    · rw [integral_prod_symm g hg1]
  have hvar_F : Var[F; ν] = (∫ y, F y ^ 2 ∂ν) - (∫ y, F y ∂ν) ^ 2 :=
    variance_eq_sub hF2
  have hdiff : Var[g; μ.prod ν] - Var[F; ν] =
      ∫ y, (∫ x, g (x, y) ^ 2 ∂μ - F y ^ 2) ∂ν := by
    rw [hvar_g, hvar_F, integral_sub hint_sq_y hF_sq_int]
    ring
  have hae_slice : ∀ᵐ y ∂ν,
      ∫ x, g (x, y) ^ 2 ∂μ - F y ^ 2 =
        (1 / 2 : ℝ) * ∫ x, ∫ x', (g (x, y) - g (x', y)) ^ 2 ∂μ ∂μ := by
    filter_upwards [hae_memLp] with y hy
    have hv := variance_eq_half_double_integral μ hy
    rw [variance_eq_sub hy] at hv
    simpa [F, Pi.pow_apply] using hv
  have heq : Var[g; μ.prod ν] - Var[F; ν] =
      (1 / 2 : ℝ) * ∫ y, ∫ x, ∫ x', (g (x, y) - g (x', y)) ^ 2 ∂μ ∂μ ∂ν := by
    rw [hdiff, integral_congr_ae hae_slice, integral_const_mul]
  linarith

private lemma insertNth_zero_update_zero {n : ℕ} (x x' : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) 0 x' y =
      Function.update (Fin.insertNth (α := fun _ => ℝ) 0 x y) 0 x' := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [Function.update]
  · intro j
    simp [Function.update, Fin.succ_ne_zero]

private lemma insertNth_zero_update_succ {n : ℕ} (x : ℝ) (y : Fin n → ℝ) (j : Fin n) (z : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) 0 x (Function.update y j z) =
      Function.update (Fin.insertNth (α := fun _ => ℝ) 0 x y) j.succ z := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [Function.update, (Fin.succ_ne_zero j).symm]
  · intro i
    by_cases hij : i = j
    · subst hij
      simp [Function.update]
    · simp [Function.update, hij, Fin.succ_inj]

private lemma efron_stein_fin : ∀ (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin n → ℝ) → ℝ),
    Measurable f → MemLp f 2 (Measure.pi μ) →
    Var[f; Measure.pi μ] ≤
      (1 / 2 : ℝ) * ∑ i : Fin n,
        ∫ y : Fin n → ℝ, ∫ z : ℝ, (f y - f (Function.update y i z)) ^ 2 ∂(μ i) ∂(Measure.pi μ)
  | 0, μ, _, f, hf, _ => by
    have hconst : ∀ y : Fin 0 → ℝ, f y = f default := fun y => congrArg f (Subsingleton.elim y default)
    have hvar : Var[f; Measure.pi μ] = 0 := by
      rw [variance_eq_integral hf.aemeasurable]
      have hint : (Measure.pi μ)[f] = f default := by
        simp_rw [hconst]
        rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      simp [hconst]
    simp [hvar]
  | n + 1, μ, hprob, f, hf, hf2 => by
    let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he : MeasurePreserving e ((μ 0).prod (Measure.pi fun j => μ j.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have he_apply : ∀ (x : ℝ) (y : Fin n → ℝ), e (x, y) = Fin.insertNth 0 x y :=
      fun x y => rfl
    let ν₀ : Measure ℝ := μ 0
    let ν₁ : Measure (Fin n → ℝ) := Measure.pi (fun j => μ j.succ)
    let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e
    have hg_meas : Measurable g := hf.comp e.measurable
    have hg2 : MemLp g 2 (ν₀.prod ν₁) := hf2.comp_measurePreserving he
    have hvar : Var[f; Measure.pi μ] = Var[g; ν₀.prod ν₁] :=
      (variance_comp_measurePreserving he hf).symm
    rcases variance_prod_decomp ν₀ ν₁ g hg_meas hg2 with ⟨hF_meas, hF2, hdecomp⟩
    let F : (Fin n → ℝ) → ℝ := fun y => ∫ x, g (x, y) ∂ν₀
    have hIH := efron_stein_fin n (fun j => μ j.succ) F hF_meas hF2
    have h0_eq :
        ∫ y, ∫ x, ∫ x', (g (x, y) - g (x', y)) ^ 2 ∂ν₀ ∂ν₀ ∂ν₁ =
          ∫ v : Fin (n + 1) → ℝ, ∫ z : ℝ,
            (f v - f (Function.update v 0 z)) ^ 2 ∂(μ 0) ∂(Measure.pi μ) := by
      let H : (Fin (n + 1) → ℝ) → ℝ := fun v => ∫ z : ℝ, (f v - f (Function.update v 0 z)) ^ 2 ∂(μ 0)
      have hH_int : Integrable H (Measure.pi μ) :=
        (integrable_sq_update μ hf2 0).integral_prod_left
      have hHe_int : Integrable (fun p => H (e p)) (ν₀.prod ν₁) :=
        (he.integrable_comp_emb e.measurableEmbedding).2 hH_int
      have hH_eq : ∫ v : Fin (n + 1) → ℝ, H v ∂(Measure.pi μ) =
          ∫ y : Fin n → ℝ, ∫ x : ℝ, H (e (x, y)) ∂ν₀ ∂ν₁ := by
        rw [← integral_comp_measurePreserving he hH_int.aestronglyMeasurable]
        exact integral_prod_symm (fun p => H (e p)) hHe_int
      rw [hH_eq]
      congr 1 with y
      congr 1 with x
      congr 1 with z
      simp only [Function.comp_apply, g, he_apply, insertNth_zero_update_zero x z y]
    have hsucc_le : ∀ j : Fin n,
        ∫ y, ∫ z, (F y - F (Function.update y j z)) ^ 2 ∂(μ j.succ) ∂ν₁ ≤
          ∫ v : Fin (n + 1) → ℝ, ∫ z : ℝ,
            (f v - f (Function.update v j.succ z)) ^ 2 ∂(μ j.succ) ∂(Measure.pi μ) := by
      intro j
      have hF_sq : Integrable (fun q : (Fin n → ℝ) × ℝ => (F q.1 - F (Function.update q.1 j q.2)) ^ 2)
          (ν₁.prod (μ j.succ)) :=
        integrable_sq_update (fun k => μ k.succ) hF2 j
      rw [← integral_prod _ hF_sq]
      let K : ((Fin (n + 1) → ℝ) × ℝ) → ℝ :=
        fun q => (f q.1 - f (Function.update q.1 j.succ q.2)) ^ 2
      have hK_int : Integrable K ((Measure.pi μ).prod (μ j.succ)) :=
        integrable_sq_update μ hf2 j.succ
      let ψ : ℝ × ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) × ℝ :=
        MeasurableEquiv.prodAssoc.symm.trans (e.prodCongr (MeasurableEquiv.refl ℝ))
      have hψ : MeasurePreserving ψ (ν₀.prod (ν₁.prod (μ j.succ))) ((Measure.pi μ).prod (μ j.succ)) :=
        (he.prod (MeasurePreserving.id (μ j.succ))).comp (measurePreserving_prodAssoc ν₀ ν₁ (μ j.succ)).symm
      have hKψ_int : Integrable (fun r => K (ψ r)) (ν₀.prod (ν₁.prod (μ j.succ))) :=
        (hψ.integrable_comp_emb ψ.measurableEmbedding).2 hK_int
      have hKψ_int_yz : Integrable (fun q : (Fin n → ℝ) × ℝ => ∫ x : ℝ, K (ψ (x, q)) ∂ν₀)
          (ν₁.prod (μ j.succ)) :=
        hKψ_int.integral_prod_right
      have hae_memLp_q1 : ∀ᵐ q : (Fin n → ℝ) × ℝ ∂(ν₁.prod (μ j.succ)),
          MemLp (fun x => g (x, q.1)) 2 ν₀ := by
        have hae_y : ∀ᵐ y ∂ν₁, MemLp (fun x => g (x, y)) 2 ν₀ := by
          filter_upwards [hg2.integrable_sq.prod_left_ae] with y hy
          exact (memLp_two_iff_integrable_sq
            (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hy
        exact measurePreserving_fst.quasiMeasurePreserving.ae hae_y
      have hae_memLp_q2 : ∀ᵐ q : (Fin n → ℝ) × ℝ ∂(ν₁.prod (μ j.succ)),
          MemLp (fun x => g (x, Function.update q.1 j q.2)) 2 ν₀ := by
        have hae_y : ∀ᵐ y ∂ν₁, MemLp (fun x => g (x, y)) 2 ν₀ := by
          filter_upwards [hg2.integrable_sq.prod_left_ae] with y hy
          exact (memLp_two_iff_integrable_sq
            (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hy
        exact (measurePreserving_update (fun k => μ k.succ) j).quasiMeasurePreserving.ae hae_y
      have hmono_ae : ∀ᵐ q : (Fin n → ℝ) × ℝ ∂(ν₁.prod (μ j.succ)),
          (F q.1 - F (Function.update q.1 j q.2)) ^ 2 ≤ ∫ x : ℝ, K (ψ (x, q)) ∂ν₀ := by
        filter_upwards [hae_memLp_q1, hae_memLp_q2] with q hq1 hq2
        have hdiff_Lp : MemLp (fun x => g (x, q.1) - g (x, Function.update q.1 j q.2)) 2 ν₀ :=
          hq1.sub hq2
        have hFdiff : F q.1 - F (Function.update q.1 j q.2) =
            ∫ x, (g (x, q.1) - g (x, Function.update q.1 j q.2)) ∂ν₀ := by
          dsimp [F]
          rw [← integral_sub (hq1.integrable one_le_two) (hq2.integrable one_le_two)]
        rw [hFdiff]
        have hle := sq_integral_le_integral_sq ν₀ hdiff_Lp
        refine hle.trans_eq (integral_congr_ae (.of_forall fun x => ?_))
        have hψ_apply : ∀ (x : ℝ) (q : (Fin n → ℝ) × ℝ), ψ (x, q) = (e (x, q.1), q.2) :=
          fun _ _ => rfl
        simp only [hψ_apply, K, g, he_apply, insertNth_zero_update_succ, Function.comp_apply]
      have hle_prod :
          ∫ q : (Fin n → ℝ) × ℝ, (F q.1 - F (Function.update q.1 j q.2)) ^ 2 ∂(ν₁.prod (μ j.succ)) ≤
            ∫ q : (Fin n → ℝ) × ℝ, ∫ x : ℝ, K (ψ (x, q)) ∂ν₀ ∂(ν₁.prod (μ j.succ)) :=
        integral_mono_ae hF_sq hKψ_int_yz hmono_ae
      refine hle_prod.trans_eq ?_
      rw [← integral_prod_symm (fun r => K (ψ r)) hKψ_int,
        integral_comp_measurePreserving hψ hK_int.aestronglyMeasurable, ← integral_prod K hK_int]
    rw [hvar, hdecomp, h0_eq, Fin.sum_univ_succ]
    have hsum_le : ∑ j : Fin n, ∫ y, ∫ z, (F y - F (Function.update y j z)) ^ 2 ∂(μ j.succ) ∂ν₁ ≤
        ∑ j : Fin n, ∫ v, ∫ z, (f v - f (Function.update v j.succ z)) ^ 2 ∂(μ j.succ) ∂(Measure.pi μ) :=
      Finset.sum_le_sum (fun j _ => hsucc_le j)
    linarith

end OMA.P_arxiv_2101_02199

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf h_indep h_id hf2
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let ν : Fin n → Measure ℝ := fun i => P.map (fun ω => η ω (e.symm i))
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    Measure.isProbabilityMeasure_map ((measurable_pi_apply (e.symm i)).comp hη).aemeasurable
  let eSum : Fin n ⊕ Fin n ≃ ι ⊕ ι := Equiv.sumCongr e.symm e.symm
  let X : ι ⊕ ι → Ω → ℝ := fun k => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k
  have hX_meas : ∀ k, Measurable (X k) := by
    rintro (x | x)
    · exact (measurable_pi_apply x).comp hη
    · exact (measurable_pi_apply x).comp hη'
  have h_indep' : iIndepFun (fun k => X (eSum k)) P :=
    h_indep.precomp eSum.injective
  let Φ₀ : Ω → (Fin n ⊕ Fin n → ℝ) := fun ω k => X (eSum k) ω
  have hΦ₀_meas : Measurable Φ₀ :=
    measurable_pi_lambda _ (fun k => hX_meas (eSum k))
  have hΦ₀_map : P.map Φ₀ = Measure.pi (Sum.elim ν ν) := by
    rw [h_indep'.map_fun_eq_pi_map (fun k => (hX_meas (eSum k)).aemeasurable)]
    congr 1
    funext k
    rcases k with i | i
    · rfl
    · exact (h_id (e.symm i)).map_eq.symm
  have : ∀ k : Fin n ⊕ Fin n, IsProbabilityMeasure (Sum.elim ν ν k) := by
    rintro (i | i) <;> dsimp [Sum.elim] <;> infer_instance
  let S : (Fin n ⊕ Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  have hS : MeasurePreserving S (Measure.pi (Sum.elim ν ν)) ((Measure.pi ν).prod (Measure.pi ν)) :=
    measurePreserving_sumPiEquivProdPi (Sum.elim ν ν)
  let Φ : Ω → (Fin n → ℝ) × (Fin n → ℝ) := fun ω => (fun i => η ω (e.symm i), fun i => η' ω (e.symm i))
  have hΦ_eq : Φ = S ∘ Φ₀ := by
    funext ω
    rfl
  have hΦ : MeasurePreserving Φ P ((Measure.pi ν).prod (Measure.pi ν)) := by
    rw [hΦ_eq]
    exact hS.comp ⟨hΦ₀_meas, hΦ₀_map⟩
  let g : (Fin n → ℝ) → ℝ := fun v => f (fun x => v (e x))
  have hg_meas : Measurable g :=
    hf.comp (measurable_pi_lambda _ (fun x => measurable_pi_apply (e x)))
  have h_fstΦ : MeasurePreserving (Prod.fst ∘ Φ) P (Measure.pi ν) :=
    measurePreserving_fst.comp hΦ
  have hfg_eq : (fun ω => f (η ω)) = g ∘ (Prod.fst ∘ Φ) := by
    ext ω
    simp [g, Φ, Function.comp_apply, Equiv.symm_apply_apply]
  have hg2 : MemLp g 2 (Measure.pi ν) :=
    OMA.P_arxiv_2101_02199.memLp_two_of_comp_measurePreserving h_fstΦ hg_meas (hfg_eq ▸ hf2)
  have hvar : Var[fun ω => f (η ω); P] = Var[g; Measure.pi ν] := by
    rw [hfg_eq]
    exact OMA.P_arxiv_2101_02199.variance_comp_measurePreserving h_fstΦ hg_meas
  have hES := OMA.P_arxiv_2101_02199.efron_stein_fin n ν g hg_meas hg2
  have hterm : ∀ x : ι,
      ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P =
        ∫ y : Fin n → ℝ, ∫ z : ℝ, (g y - g (Function.update y (e x) z)) ^ 2 ∂(ν (e x)) ∂(Measure.pi ν) := by
    intro x
    let K : (Fin n → ℝ) × ℝ → ℝ := fun q => (g q.1 - g (Function.update q.1 (e x) q.2)) ^ 2
    have hK_int : Integrable K ((Measure.pi ν).prod (ν (e x))) :=
      OMA.P_arxiv_2101_02199.integrable_sq_update ν hg2 (e x)
    let ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun p => (p.1, p.2 (e x))
    have hψ : MeasurePreserving ψ ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (ν (e x))) :=
      (MeasurePreserving.id (Measure.pi ν)).prod (measurePreserving_eval ν (e x))
    have hcomp_eq : (fun ω => (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2) =
        fun ω => K ((ψ ∘ Φ) ω) := by
      ext ω
      simp only [Function.comp_apply, K, ψ, Φ, g]
      have h1 : (fun y => η ω (e.symm (e y))) = η ω := by
        ext y; simp [Equiv.symm_apply_apply]
      have h2 : (fun y => Function.update (fun i => η ω (e.symm i)) (e x) (η' ω (e.symm (e x))) (e y)) =
          Function.update (η ω) x (η' ω x) := by
        ext y
        by_cases hy : y = x
        · subst hy; simp [Function.update, Equiv.symm_apply_apply]
        · have hey : e y ≠ e x := fun h => hy (e.injective h)
          simp [Function.update, hy, hey, Equiv.symm_apply_apply]
      rw [h1, h2]
    rw [hcomp_eq,
      OMA.P_arxiv_2101_02199.integral_comp_measurePreserving (hψ.comp hΦ) hK_int.aestronglyMeasurable,
      integral_prod K hK_int]
  rw [hvar]
  refine hES.trans_eq ?_
  congr 1
  simp_rw [hterm]
  exact (Fintype.sum_equiv e (fun x => ∫ y, ∫ z, (g y - g (Function.update y (e x) z)) ^ 2 ∂(ν (e x)) ∂(Measure.pi ν))
    (fun i => ∫ y, ∫ z, (g y - g (Function.update y i z)) ^ 2 ∂(ν i) ∂(Measure.pi ν)) (fun _ => rfl)).symm
