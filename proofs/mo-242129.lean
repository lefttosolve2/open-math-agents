import OMAStatements.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology
open scoped ENNReal Topology

lemma card_nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) [DecidableRel G.Adj] :
    Nat.card (G.neighborSet v) = (Finset.univ.filter (fun w => G.Adj v w)).card := by
  rw [Nat.card_eq_fintype_card]
  show Fintype.card {w // G.Adj v w} = _
  rw [Fintype.card_subtype]

lemma prod_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n → ℝ) :
    (∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2), a ij.1 * a ij.2)
      = ∏ v, a v ^ (Finset.univ.filter (fun w => G.Adj v w)).card := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have h1 : ∀ i j : Fin n, (if i < j ∧ G.Adj i j then a i * a j else 1)
      = (if i < j ∧ G.Adj i j then a i else 1) * (if i < j ∧ G.Adj i j then a j else 1) := by
    intro i j; split_ifs <;> simp
  simp_rw [h1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if i < j ∧ G.Adj i j then a j else 1)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h2 : ∀ x : Fin n, ((if i < x ∧ G.Adj i x then a i else 1) *
      if x < i ∧ G.Adj x i then a i else 1) = if G.Adj i x then a i else 1 := by
    intro x
    by_cases hx : G.Adj i x
    · have hne : i ≠ x := G.ne_of_adj hx
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hx, h, not_lt_of_gt h]
      · simp [hx, h, not_lt_of_gt h, hx.symm]
    · have : ¬ G.Adj x i := fun h => hx h.symm
      simp [hx, this]
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun x _ => h2 x), ← Finset.prod_filter, Finset.prod_const]

instance unitLaw_fin : IsFiniteMeasure unitLaw := by
  unfold unitLaw; infer_instance

instance unitLaw_prob : IsProbabilityMeasure unitLaw := by
  constructor; unfold unitLaw; simp

instance sampleLaw_prob (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  unfold sampleLaw; infer_instance

lemma pair_map {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (sampleLaw n).map (fun x => (x i, x j)) = unitLaw.prod unitLaw := by
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hm : Measurable (fun x : Fin n → ℝ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply hm (hs.prod ht)]
  have : (fun x : Fin n → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t)
      = Set.univ.pi (Function.update (Function.update (fun _ => Set.univ) i s) j t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = j
      · subst hk; simpa using h2
      · rw [Function.update_of_ne hk]
        by_cases hk' : k = i
        · subst hk'; simpa using h1
        · rw [Function.update_of_ne hk']; trivial
    · intro h
      refine ⟨?_, ?_⟩
      · have := h i; rwa [Function.update_of_ne hij, Function.update_self] at this
      · have := h j; rwa [Function.update_self] at this
  rw [this]
  unfold sampleLaw
  rw [Measure.pi_pi]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton j _ (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ \ {j}) i _
    (fun h => absurd (by simp [hij]) h)]
  rw [Finset.prod_eq_one]
  · simp [Function.update_of_ne hij, mul_comm]
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and] at hk
    rw [Function.update_of_ne hk.1, Function.update_of_ne hk.2]; simp

lemma ae_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ z ∂(unitLaw.prod unitLaw), P z) : ∀ᵐ x ∂(sampleLaw n), P (x i, x j) := by
  have hm : Measurable (fun x : Fin n → ℝ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [← pair_map hij] at h
  exact ae_of_ae_map hm.aemeasurable h

lemma ae_unit : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0:ℝ) 1 := by
  unfold unitLaw; exact ae_restrict_mem measurableSet_Icc

lemma ae_sample (n : ℕ) : ∀ᵐ x ∂(sampleLaw n), ∀ i, x i ∈ Set.Icc (0:ℝ) 1 := by
  rw [ae_all_iff]; intro i
  unfold sampleLaw
  exact (measurePreserving_eval (μ := fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
    ae_unit

lemma bdd_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using h x))

lemma jensen_pow {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (n : ℕ) : (∫ x, f x ∂μ) ^ n ≤ ∫ x, f x ^ n ∂μ := by
  have hi : Integrable f μ := bdd_integrable μ f hf 1 (fun x => by
    rw [abs_of_nonneg (h0 x)]; exact h1 x)
  have hi2 : Integrable (fun x => f x ^ n) μ := bdd_integrable μ _ (hf.pow n) 1 (fun x => by
    rw [abs_of_nonneg (pow_nonneg (h0 x) n)]; exact pow_le_one₀ (h0 x) (h1 x))
  exact (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (ae_of_all _ (fun x => Set.mem_Ici.2 (h0 x))) hi hi2

lemma sido (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (W : ℝ × ℝ → ℝ) (hm : Measurable W) (h0 : ∀ z, 0 ≤ W z) (h1 : ∀ z, W z ≤ 1) (n : ℕ) :
    (∫ z, W z ∂(α.prod β)) ^ (n * n) ≤ ∫ xy, ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)
      ∂((Measure.pi fun _ => α).prod (Measure.pi fun _ => β)) := by
  set G : (Fin n → ℝ) → ℝ := fun x => ∫ y0, ∏ i, W (x i, y0) ∂β with hG
  have hF : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i, W (p.1 i, p.2)) := by
    apply Finset.measurable_prod; intro i _
    exact hm.comp ((measurable_pi_apply i).comp measurable_fst |>.prodMk measurable_snd)
  have hF0 : ∀ (x : Fin n → ℝ) (y0 : ℝ), 0 ≤ ∏ i : Fin n, W (x i, y0) := fun x y0 =>
    Finset.prod_nonneg (fun i _ => h0 _)
  have hF1 : ∀ (x : Fin n → ℝ) (y0 : ℝ), ∏ i : Fin n, W (x i, y0) ≤ 1 := fun x y0 =>
    Finset.prod_le_one (fun i _ => h0 _) (fun i _ => h1 _)
  have hGm : Measurable G := (hF.stronglyMeasurable.integral_prod_right').measurable
  have hG0 : ∀ x, 0 ≤ G x := fun x => integral_nonneg (fun y0 => hF0 x y0)
  have hG1 : ∀ x, G x ≤ 1 := fun x => by
    calc G x ≤ ∫ y0, (1:ℝ) ∂β := integral_mono_of_nonneg (ae_of_all _ (fun y0 => hF0 x y0))
            (integrable_const 1) (ae_of_all _ (fun y0 => hF1 x y0))
      _ = 1 := by simp
  -- RHS = ∫ G^n
  have hR : ∫ xy, ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)
      ∂((Measure.pi fun _ => α).prod (Measure.pi fun _ => β)) = ∫ x, G x ^ n ∂(Measure.pi fun _ => α) := by
    have hmeas : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)) := by
      apply Finset.measurable_prod; intro i _
      apply Finset.measurable_prod; intro j _
      exact hm.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    rw [integral_prod _ (bdd_integrable _ _ hmeas.aestronglyMeasurable 1 (fun xy => by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => h0 _)))]
      exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg (fun j _ => h0 _))
        (fun i _ => Finset.prod_le_one (fun j _ => h0 _) (fun j _ => h1 _))))]
    congr 1; ext x
    simp only
    simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := fun i j => W (x i, _))]
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := β) (fun y0 => ∏ i, W (x i, y0))
    simpa using this
  -- ∫ G = ∫ y0, (∫ W(·,y0) dα)^n
  have hL : ∫ x, G x ∂(Measure.pi fun _ => α) = ∫ y0, (∫ x0, W (x0, y0) ∂α) ^ n ∂β := by
    show ∫ x, ∫ y0, ∏ i, W (x i, y0) ∂β ∂(Measure.pi fun _ => α) = _
    rw [integral_integral_swap (μ := Measure.pi fun _ => α) (ν := β)
      (f := fun (x : Fin n → ℝ) (y0 : ℝ) => ∏ i, W (x i, y0))
      (bdd_integrable _ _ hF.aestronglyMeasurable 1 (fun p => by
        show |∏ i, W (p.1 i, p.2)| ≤ 1
        rw [abs_of_nonneg (hF0 _ _)]; exact hF1 _ _))]
    congr 1; ext y0
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := α) (fun x0 => W (x0, y0))
    simpa using this
  have hW : ∫ z, W z ∂(α.prod β) = ∫ y0, ∫ x0, W (x0, y0) ∂α ∂β :=
    integral_prod_symm _ (bdd_integrable _ _ hm.aestronglyMeasurable 1 (fun z => by
      rw [abs_of_nonneg (h0 z)]; exact h1 z))
  have hHm : Measurable (fun y0 => ∫ x0, W (x0, y0) ∂α) :=
    (hm.stronglyMeasurable.integral_prod_left').measurable
  have hH0 : ∀ y0, 0 ≤ ∫ x0, W (x0, y0) ∂α := fun y0 => integral_nonneg (fun _ => h0 _)
  have hH1 : ∀ y0, ∫ x0, W (x0, y0) ∂α ≤ 1 := fun y0 => by
    calc ∫ x0, W (x0, y0) ∂α ≤ ∫ x0, (1:ℝ) ∂α := integral_mono_of_nonneg
            (ae_of_all _ (fun _ => h0 _)) (integrable_const 1) (ae_of_all _ (fun _ => h1 _))
      _ = 1 := by simp
  have j1 := jensen_pow β _ hHm.aestronglyMeasurable hH0 hH1 n
  have j2 := jensen_pow (Measure.pi fun _ => α) G hGm.aestronglyMeasurable hG0 hG1 n
  rw [hR, pow_mul, hW]
  calc ((∫ y0, ∫ x0, W (x0, y0) ∂α ∂β) ^ n) ^ n ≤ (∫ x, G x ∂(Measure.pi fun _ => α)) ^ n := by
        rw [hL]
        exact pow_le_pow_left₀ (pow_nonneg (integral_nonneg hH0) n) j1 n
    _ ≤ _ := j2

lemma pi_smul_eq (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (α : Measure ℝ) [IsFiniteMeasure α] :
    Measure.pi (fun _ : Fin n => c • α) = c ^ n • Measure.pi (fun _ : Fin n => α) := by
  have : IsFiniteMeasure (c • α) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) (measure_lt_top _ _)
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp [Finset.prod_mul_distrib]

noncomputable def nrm (A : Set ℝ) : Measure ℝ := (volume A)⁻¹ • volume.restrict A

lemma nrm_prob (A : Set ℝ) (h0 : volume A ≠ 0) (h1 : volume A ≠ ⊤) : IsProbabilityMeasure (nrm A) := by
  constructor
  simp [nrm, ENNReal.inv_mul_cancel h0 h1]

lemma box_lb (V : ℝ × ℝ → ℝ) (hm : Measurable V) (h0 : ∀ z, 0 ≤ V z) (h1 : ∀ z, V z ≤ 1)
    (n : ℕ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAs : A ⊆ Set.Icc 0 1) (hBs : B ⊆ Set.Icc 0 1)
    (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) :
    (volume.real A) ^ n * (volume.real B) ^ n * (⨍ z in A ×ˢ B, V z) ^ (n * n) ≤
      ∫ xy, ∏ i : Fin n, ∏ j : Fin n, V (xy.1 i, xy.2 j)
        ∂((sampleLaw n).prod (sampleLaw n)) := by
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hAs)
  have hBt : volume B ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hBs)
  have := nrm_prob A hA0 hAt
  have := nrm_prob B hB0 hBt
  set I : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy => ∏ i : Fin n, ∏ j : Fin n, V (xy.1 i, xy.2 j)
  have hIm : Measurable I := by
    apply Finset.measurable_prod; intro i _
    apply Finset.measurable_prod; intro j _
    exact hm.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hI0 : ∀ xy, 0 ≤ I xy := fun xy =>
    Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => h0 _))
  have hI1 : ∀ xy, I xy ≤ 1 := fun xy =>
    Finset.prod_le_one (fun i _ => Finset.prod_nonneg (fun j _ => h0 _))
        (fun i _ => Finset.prod_le_one (fun j _ => h0 _) (fun j _ => h1 _))
  have key := sido (nrm A) (nrm B) V hm h0 h1 n
  -- restrict
  have hS : ∫ xy in (Set.univ.pi fun _ : Fin n => A) ×ˢ (Set.univ.pi fun _ : Fin n => B), I xy
      ∂((sampleLaw n).prod (sampleLaw n)) ≤ ∫ xy, I xy ∂((sampleLaw n).prod (sampleLaw n)) :=
    setIntegral_le_integral (bdd_integrable _ _ hIm.aestronglyMeasurable 1 (fun xy => by
      rw [abs_of_nonneg (hI0 xy)]; exact hI1 xy)) (ae_of_all _ hI0)
  have hres : ∀ (C : Set ℝ), MeasurableSet C → C ⊆ Set.Icc 0 1 → volume C ≠ 0 → volume C ≠ ⊤ →
      (sampleLaw n).restrict (Set.univ.pi fun _ : Fin n => C) =
        (volume C) ^ n • Measure.pi (fun _ : Fin n => nrm C) := by
    intro C hC hCs hC0 hCt
    have := nrm_prob C hC0 hCt
    unfold sampleLaw
    rw [Measure.restrict_pi_pi]
    have : unitLaw.restrict C = volume C • nrm C := by
      unfold unitLaw nrm
      rw [Measure.restrict_restrict hC, Set.inter_eq_left.2 hCs, smul_smul,
        ENNReal.mul_inv_cancel hC0 hCt, one_smul]
    rw [this, pi_smul_eq n _ hCt]
  rw [← Measure.prod_restrict, hres A hA hAs hA0 hAt, hres B hB hBs hB0 hBt,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure] at hS
  have hav : ⨍ z in A ×ˢ B, V z = ∫ z, V z ∂((nrm A).prod (nrm B)) := by
    rw [setAverage_eq', nrm, nrm, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt), mul_comm]
  rw [hav]
  refine le_trans ?_ hS
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  simp only [Measure.real] at *
  exact mul_le_mul_of_nonneg_left key (by positivity)

lemma ae_P2_pair (n : ℕ) {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂(unitLaw.prod unitLaw), P z) :
    ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)), ∀ i j : Fin n, P (xy.1 i, xy.2 j) := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  have hq := MeasureTheory.QuasiMeasurePreserving.prodMap
    (measurePreserving_eval (μ := fun _ : Fin n => unitLaw) i).quasiMeasurePreserving
    (measurePreserving_eval (μ := fun _ : Fin n => unitLaw) j).quasiMeasurePreserving
  exact hq.ae h

noncomputable def Ib (b : Bool) (W : Kernel) {n : ℕ} (xy : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if b && decide (i = j) then 1 else W (xy.1 i, xy.2 j)

lemma Ib_meas (b : Bool) (W : Kernel) (hm : Measurable W) (n : ℕ) :
    Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => Ib b W xy) := by
  unfold Ib
  apply Finset.measurable_prod; intro i _
  apply Finset.measurable_prod; intro j _
  apply Measurable.ite (by simp) measurable_const
  exact hm.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

lemma prod_offdiag (M : ℝ) (n : ℕ) :
    ∏ i : Fin n, ∏ j : Fin n, (if i = j then (1:ℝ) else M) = M ^ (n * (n - 1)) := by
  classical
  have : ∀ i : Fin n, ∏ j : Fin n, (if i = j then (1:ℝ) else M) = M ^ (n - 1) := by
    intro i
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm]

lemma bip_bounds (W : Kernel) (hm : Measurable W) (M : ℝ) (hM1 : M ≤ 1)
    (hWM : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ∈ Set.Icc 0 M) (b : Bool) (n : ℕ) :
    0 ≤ bipartiteDensity b W n ∧ bipartiteDensity b W n ≤ M ^ (n * (n - 1)) ∧
      bipartiteDensity false W n ≤ bipartiteDensity b W n := by
  have hp := ae_P2_pair n hWM
  have hint : ∀ b', Integrable (fun xy => Ib b' W xy) ((sampleLaw n).prod (sampleLaw n)) := by
    intro b'
    refine (integrable_const (1:ℝ)).mono' (Ib_meas b' W hm n).aestronglyMeasurable ?_
    filter_upwards [hp] with xy hxy
    unfold Ib
    rw [Real.norm_eq_abs, abs_le]
    have h0 : ∀ i j : Fin n, 0 ≤ (if b' && decide (i = j) then 1 else W (xy.1 i, xy.2 j)) := by
      intro i j; split_ifs
      · norm_num
      · exact (hxy i j).1
    have h1 : ∀ i j : Fin n, (if b' && decide (i = j) then 1 else W (xy.1 i, xy.2 j)) ≤ 1 := by
      intro i j; split_ifs
      · norm_num
      · exact (hxy i j).2.trans hM1
    constructor
    · exact le_trans (by norm_num) (Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => h0 i j)))
    · exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg (fun j _ => h0 i j))
        (fun i _ => Finset.prod_le_one (fun j _ => h0 i j) (fun j _ => h1 i j))
  have hbd : bipartiteDensity b W n = ∫ xy, Ib b W xy ∂((sampleLaw n).prod (sampleLaw n)) := rfl
  have hbd' : bipartiteDensity false W n = ∫ xy, Ib false W xy ∂((sampleLaw n).prod (sampleLaw n)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hbd]
    apply integral_nonneg_of_ae
    filter_upwards [hp] with xy hxy
    unfold Ib
    refine Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => ?_))
    split_ifs
    · norm_num
    · exact (hxy i j).1
  · rw [hbd]
    have : ∫ xy, (M ^ (n * (n - 1)) : ℝ) ∂((sampleLaw n).prod (sampleLaw n)) = M ^ (n * (n - 1)) := by
      simp
    rw [← this]
    apply integral_mono_ae (hint b) (integrable_const _)
    filter_upwards [hp] with xy hxy
    unfold Ib
    rw [← prod_offdiag]
    apply Finset.prod_le_prod
    · intro i _; refine Finset.prod_nonneg (fun j _ => ?_)
      split_ifs
      · norm_num
      · exact (hxy i j).1
    · intro i _; apply Finset.prod_le_prod
      · intro j _; split_ifs
        · norm_num
        · exact (hxy i j).1
      · intro j _
        by_cases hij : i = j
        · simp only [hij, if_true]
          split_ifs
          · norm_num
          · exact (hxy j j).2.trans hM1
        · simp [hij, (hxy i j).2]
  · rw [hbd, hbd']
    apply integral_mono_ae (hint false) (hint b)
    filter_upwards [hp] with xy hxy
    unfold Ib
    apply Finset.prod_le_prod
    · intro i _; refine Finset.prod_nonneg (fun j _ => ?_)
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      exact (hxy i j).1
    · intro i _; apply Finset.prod_le_prod
      · intro j _
        simp only [Bool.false_and, Bool.false_eq_true, if_false]
        exact (hxy i j).1
      · intro j _
        simp only [Bool.false_and, Bool.false_eq_true, if_false]
        split_ifs
        · exact (hxy i j).2.trans hM1
        · exact le_rfl

lemma mu_eq : unitLaw.prod unitLaw =
    (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1) := by
  unfold unitLaw
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict, ← Measure.volume_eq_prod]

lemma ae_sq : ∀ᵐ z ∂(unitLaw.prod unitLaw), z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  rw [mu_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩

noncomputable def clampK (W : Kernel) : Kernel := fun z => max 0 (min 1 (W z))

lemma clampK_eq (W : Kernel) (hW : IsGraphon W) (z : ℝ × ℝ)
    (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) : clampK W z = W z := by
  have := (hW.2 z.1 z.2 hz.1 hz.2).2
  unfold clampK
  rw [min_eq_right this.2, max_eq_right this.1]

lemma dens_square (W : Kernel) (hW : IsGraphon W) (a : ℝ)
    (ha : a < essSup W (unitLaw.prod unitLaw)) :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ Set.Icc 0 1 ∧ B ⊆ Set.Icc 0 1 ∧
      volume A ≠ 0 ∧ volume B ≠ 0 ∧ a < ⨍ z in A ×ˢ B, clampK W z := by
  set U := Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1 with hU
  have hUm : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  set E := {z | a < W z} ∩ U with hE
  have hEm : MeasurableSet E := (measurableSet_lt measurable_const hW.1).inter hUm
  have hE0 : volume E ≠ 0 := by
    intro h0
    have hae : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ≤ a := by
      rw [mu_eq]
      have h1 : (volume.restrict U) E = 0 := by
        rw [Measure.restrict_apply hEm]; exact measure_mono_null Set.inter_subset_left h0
      have h2 : ∀ᵐ z ∂(volume.restrict U), z ∉ E := measure_eq_zero_iff_ae_notMem.1 h1
      filter_upwards [h2, ae_restrict_mem hUm] with z hz hzU
      by_contra hc
      exact hz ⟨lt_of_not_ge hc, hzU⟩
    have hne : (unitLaw.prod unitLaw) ≠ 0 := by
      intro h; have := measure_univ (μ := unitLaw.prod unitLaw); rw [h] at this; simp at this
    have hcob : IsCoboundedUnder (· ≤ ·) (ae (unitLaw.prod unitLaw)) W := by
      have : (ae (unitLaw.prod unitLaw)).NeBot := ae_neBot.2 hne
      apply Filter.IsBoundedUnder.isCoboundedUnder_le
      refine ⟨0, ?_⟩
      simp only [eventually_map]
      filter_upwards [ae_sq] with z hz
      exact (hW.2 z.1 z.2 hz.1 hz.2).2.1
    have := essSup_le_of_ae_le a hae hcob
    linarith
  have hloc : LocallyIntegrable (clampK W) (volume : Measure (ℝ × ℝ)) := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    refine Measure.integrableOn_of_bounded (M := 1) (measure_closedBall_lt_top).ne
      ?_ (ae_of_all _ (fun z => ?_))
    · exact (measurable_const.max (measurable_const.min hW.1)).aestronglyMeasurable
    · unfold clampK
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (ℝ × ℝ))) hloc 1
  obtain ⟨z, hzE, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hE0
    (ae_restrict_of_ae hleb)
  have hlim := hz (l := 𝓝[>] (0:ℝ)) (fun _ => z) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [id, one_mul, Metric.mem_closedBall, dist_self]; exact le_of_lt hr)
  have hzU : z ∈ U := hzE.2
  have hWz : clampK W z = W z := clampK_eq W hW z
    ⟨Set.Ioo_subset_Icc_self hzU.1, Set.Ioo_subset_Icc_self hzU.2⟩
  rw [hWz] at hlim
  have ev1 := hlim.eventually (lt_mem_nhds hzE.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.prod isOpen_Ioo) z hzU
  have ev2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ε := by
    apply nhdsWithin_le_nhds
    exact gt_mem_nhds hε
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (ev1.and ev2).and self_mem_nhdsWithin |>.exists
  have hsub : Metric.closedBall z r ⊆ U := (Metric.closedBall_subset_ball hr2).trans hball
  rw [← closedBall_prod_same] at hsub hr1
  have hr0 : (0:ℝ) < r := hr3
  refine ⟨Metric.closedBall z.1 r, Metric.closedBall z.2 r, Metric.isClosed_closedBall.measurableSet,
    Metric.isClosed_closedBall.measurableSet, ?_, ?_, ?_, ?_, hr1⟩
  · intro x hx
    have := hsub (Set.mk_mem_prod hx (Metric.mem_closedBall_self hr0.le) : (x, z.2) ∈ _)
    exact Set.Ioo_subset_Icc_self this.1
  · intro x hx
    have := hsub (Set.mk_mem_prod (Metric.mem_closedBall_self hr0.le) hx : (z.1, x) ∈ _)
    exact Set.Ioo_subset_Icc_self this.2
  · rw [Real.volume_closedBall]; simp; linarith
  · rw [Real.volume_closedBall]; simp; linarith

lemma bip_box (W : Kernel) (hW : IsGraphon W) (n : ℕ) (A B : Set ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAs : A ⊆ Set.Icc 0 1) (hBs : B ⊆ Set.Icc 0 1)
    (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) :
    (volume.real A * volume.real B) ^ n * (⨍ z in A ×ˢ B, clampK W z) ^ (n * n) ≤
      bipartiteDensity false W n := by
  have hm : Measurable (clampK W) := measurable_const.max (measurable_const.min hW.1)
  have := box_lb (clampK W) hm (fun z => le_max_left _ _)
    (fun z => max_le zero_le_one (min_le_left _ _)) n A B hA hB hAs hBs hA0 hB0
  rw [mul_pow]
  refine this.trans (le_of_eq ?_)
  unfold bipartiteDensity
  apply integral_congr_ae
  filter_upwards [ae_P2_pair n ae_sq] with xy hxy
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  exact clampK_eq W hW _ (hxy i j)

lemma part1 (W : Kernel) (hW : IsGraphon W) (b : Bool) :
    Tendsto (fun n : ℕ => (bipartiteDensity b W n) ^ (1 / (n : ℝ) ^ 2)) atTop
      (𝓝 (essSup W (unitLaw.prod unitLaw))) := by
  set M := essSup W (unitLaw.prod unitLaw) with hMdef
  have hne : (unitLaw.prod unitLaw) ≠ 0 := by
    intro h; have := measure_univ (μ := unitLaw.prod unitLaw); rw [h] at this; simp at this
  have : (ae (unitLaw.prod unitLaw)).NeBot := ae_neBot.2 hne
  have hcob : IsCoboundedUnder (· ≤ ·) (ae (unitLaw.prod unitLaw)) W := by
    apply Filter.IsBoundedUnder.isCoboundedUnder_le
    refine ⟨0, ?_⟩
    simp only [eventually_map]
    filter_upwards [ae_sq] with z hz
    exact (hW.2 z.1 z.2 hz.1 hz.2).2.1
  have hbdd : IsBoundedUnder (· ≤ ·) (ae (unitLaw.prod unitLaw)) W := by
    refine ⟨1, ?_⟩
    simp only [eventually_map]
    filter_upwards [ae_sq] with z hz
    exact (hW.2 z.1 z.2 hz.1 hz.2).2.2
  have hle : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ≤ M := ae_le_essSup hbdd
  have hM1 : M ≤ 1 := essSup_le_of_ae_le 1 (by
    filter_upwards [ae_sq] with z hz
    exact (hW.2 z.1 z.2 hz.1 hz.2).2.2) hcob
  have hWM : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ∈ Set.Icc 0 M := by
    filter_upwards [ae_sq, hle] with z hz h2
    exact ⟨(hW.2 z.1 z.2 hz.1 hz.2).2.1, h2⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hWM.exists
    exact hz.1.trans hz.2
  have hbds := bip_bounds W hW.1 M hM1 hWM b
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall (fun n => lt_of_lt_of_le ha0
        (Real.rpow_nonneg (hbds n).1 _))
    push Not at ha0
    obtain ⟨A, B, hA, hB, hAs, hBs, hA0, hB0, hv⟩ := dens_square W hW a ha
    set v := ⨍ z in A ×ˢ B, clampK W z
    set c := volume.real A * volume.real B with hc
    have hc0 : 0 < c := by
      have h1 : 0 < volume.real A := by
        rw [Measure.real]; exact ENNReal.toReal_pos hA0
          (ne_top_of_le_ne_top (by simp) (measure_mono hAs))
      have h2 : 0 < volume.real B := by
        rw [Measure.real]; exact ENNReal.toReal_pos hB0
          (ne_top_of_le_ne_top (by simp) (measure_mono hBs))
      positivity
    have hv0 : 0 ≤ v := ha0.trans hv.le
    have hlow : ∀ n : ℕ, 1 ≤ n → c ^ ((1:ℝ) / n) * v ≤ (bipartiteDensity b W n) ^ (1 / (n : ℝ) ^ 2) := by
      intro n hn
      have h1 := (bip_box W hW n A B hA hB hAs hBs hA0 hB0).trans (hbds n).2.2
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      calc c ^ ((1:ℝ) / n) * v = (c ^ n * v ^ (n * n)) ^ (1 / (n : ℝ) ^ 2) := by
            have e1 : (c ^ n) ^ (1/(n:ℝ)^2) = c ^ ((1:ℝ)/n) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; field_simp
            have e2 : (v ^ (n*n)) ^ (1/(n:ℝ)^2) = v := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hv0,
                show ((n * n : ℕ) : ℝ) * (1 / (n:ℝ) ^ 2) = 1 by push_cast; field_simp]
              simp
            rw [Real.mul_rpow (x := c ^ n) (by positivity) (by positivity), e1, e2]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have htend : Tendsto (fun n : ℕ => c ^ ((1:ℝ) / n) * v) atTop (𝓝 v) := by
      have : Tendsto (fun n : ℕ => c ^ ((1:ℝ) / n)) atTop (𝓝 1) := by
        have h := ((Real.continuousAt_const_rpow (a := c) (b := 0) hc0.ne').tendsto).comp
          tendsto_one_div_atTop_nhds_zero_nat
        rw [Real.rpow_zero] at h; exact h
      simpa using this.mul_const v
    filter_upwards [htend.eventually (lt_mem_nhds hv), eventually_ge_atTop 1] with n h1 h2
    exact lt_of_lt_of_le h1 (hlow n h2)
  · intro a ha
    have hup : ∀ n : ℕ, 1 ≤ n → (bipartiteDensity b W n) ^ (1 / (n : ℝ) ^ 2) ≤
        M ^ (1 - 1 / (n:ℝ)) := by
      intro n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      calc (bipartiteDensity b W n) ^ (1 / (n : ℝ) ^ 2) ≤ (M ^ (n * (n - 1))) ^ (1 / (n : ℝ) ^ 2) :=
            Real.rpow_le_rpow (hbds n).1 (hbds n).2.1 (by positivity)
        _ = M ^ (1 - 1 / (n:ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]
            congr 1
            push_cast [Nat.cast_sub hn]
            field_simp
    have htend : Tendsto (fun n : ℕ => M ^ (1 - 1 / (n:ℝ))) atTop (𝓝 M) := by
      have hs : Tendsto (fun n : ℕ => 1 - 1 / (n:ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      have h := ((Real.continuousAt_const_rpow' (a := M) (b := 1) one_ne_zero).tendsto).comp hs
      rw [Real.rpow_one] at h; exact h
    filter_upwards [htend.eventually (gt_mem_nhds ha), eventually_ge_atTop 1] with n h1 h2
    exact lt_of_le_of_lt (hup n h2) h1

lemma part3 (n : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) :
    density G (fun z => f z.1 * f z.2) =
        ∏ v : Fin n, ∫ x, (f x) ^ Nat.card (G.neighborSet v) ∂unitLaw := by
  classical
  unfold density sampleLaw
  have : ∀ x : Fin n → ℝ, (∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2), f (x ij.1) * f (x ij.2))
      = ∏ v, f (x v) ^ Nat.card (G.neighborSet v) := by
    intro x
    rw [prod_edges G (fun v => f (x v))]
    simp only [card_nbr]
  simp only [this]
  exact integral_fintype_prod_eq_prod (fun v y => f y ^ Nat.card (G.neighborSet v))

lemma part4 (n : ℕ) (G : SimpleGraph (Fin n)) :
    density G (fun z => z.1 * z.2) =
        ∏ v : Fin n, 1 / ((Nat.card (G.neighborSet v) : ℝ) + 1) := by
  have := part3 n G id
  simp only [id] at this
  rw [this]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold unitLaw
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp

end OMA.S_mo_242129

-- PART2
namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

lemma pair_map_gen {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi μ).map (fun x => (x i, x j)) = (μ i).prod (μ j) := by
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hm : Measurable (fun x : Fin n → ℝ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply hm (hs.prod ht)]
  have : (fun x : Fin n → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t)
      = Set.univ.pi (Function.update (Function.update (fun _ => Set.univ) i s) j t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = j
      · subst hk; simpa using h2
      · rw [Function.update_of_ne hk]
        by_cases hk' : k = i
        · subst hk'; simpa using h1
        · rw [Function.update_of_ne hk']; trivial
    · intro h
      refine ⟨?_, ?_⟩
      · have := h i; rwa [Function.update_of_ne hij, Function.update_self] at this
      · have := h j; rwa [Function.update_self] at this
  rw [this, Measure.pi_pi]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton j _ (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ \ {j}) i _
    (fun h => absurd (by simp [hij]) h)]
  rw [Finset.prod_eq_one]
  · simp [Function.update_of_ne hij, mul_comm]
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and] at hk
    rw [Function.update_of_ne hk.1, Function.update_of_ne hk.2]; simp

lemma pi_const_mono (ν ρ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (h : ν ≤ ρ) :
    ∀ n : ℕ, Measure.pi (fun _ : Fin n => ν) ≤ Measure.pi (fun _ : Fin n => ρ)
  | 0 => by
    rw [Measure.pi_of_empty (x := fun i => i.elim0), Measure.pi_of_empty (x := fun i => i.elim0)]
  | n+1 => by
    have e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0
    have e2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) 0
    rw [← e1.symm.map_eq, ← e2.symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono h (pi_const_mono ν ρ h n))
      (MeasurableEquiv.measurable _)

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

def prs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 < ij.2)

lemma prs_card (n : ℕ) : (prs n).card = n.choose 2 := by
  unfold prs
  have := Fintype.card_product_filter_lt (α := Fin n)
  simpa using this

noncomputable def Sfun (V : Kernel) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ ij ∈ prs n, Real.log (V (x ij.1, x ij.2))

lemma density_top_eq (V : Kernel) (hpos : ∀ z, 0 < V z) (n : ℕ) :
    density (⊤ : SimpleGraph (Fin n)) V = ∫ x, Real.exp (Sfun V n x) ∂(sampleLaw n) := by
  classical
  unfold density Sfun prs
  congr 1; ext x
  rw [Real.exp_sum]
  simp only [SimpleGraph.top_adj]
  have : ∀ ij : Fin n × Fin n, (ij.1 < ij.2 ∧ ij.1 ≠ ij.2) ↔ ij.1 < ij.2 :=
    fun ij => ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  rw [Finset.filter_congr (fun ij _ => this ij)]
  exact Finset.prod_congr rfl (fun ij _ => (Real.exp_log (hpos _)).symm)

lemma log_bds {V : Kernel} {δ : ℝ} (hδ : 0 < δ) (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (z : ℝ × ℝ) :
    Real.log δ ≤ Real.log (V z) ∧ Real.log (V z) ≤ 0 :=
  ⟨Real.log_le_log hδ (hV z).1, Real.log_nonpos (hδ.le.trans (hV z).1) (hV z).2⟩

lemma Sfun_meas (V : Kernel) (hVm : Measurable V) (n : ℕ) : Measurable (Sfun V n) := by
  unfold Sfun
  apply Finset.measurable_sum; intro ij _
  exact Real.measurable_log.comp (hVm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

lemma Sfun_bds {V : Kernel} {δ : ℝ} (hδ : 0 < δ) (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ)
    (x : Fin n → ℝ) : (prs n).card * Real.log δ ≤ Sfun V n x ∧ Sfun V n x ≤ 0 := by
  unfold Sfun
  constructor
  · have := Finset.card_nsmul_le_sum (prs n) (fun ij => Real.log (V (x ij.1, x ij.2)))
      (Real.log δ) (fun ij _ => (log_bds hδ hV _).1)
    simpa [nsmul_eq_mul] using this
  · exact Finset.sum_nonpos (fun ij _ => (log_bds hδ hV _).2)

lemma integral_Sfun (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫ x, Sfun V n x ∂(Measure.pi μ) =
      ∑ ij ∈ prs n, ∫ z, Real.log (V z) ∂((μ ij.1).prod (μ ij.2)) := by
  unfold Sfun
  have hgm : Measurable (fun z => Real.log (V z)) := Real.measurable_log.comp hVm
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun ij hij => ?_)
    have hne : ij.1 ≠ ij.2 := by
      unfold prs at hij; simp at hij; exact hij.ne
    rw [← pair_map_gen μ hne, integral_map
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable
      hgm.aestronglyMeasurable]
  · intro ij _
    refine bdd_integrable _ _ (hgm.comp ((measurable_pi_apply _).prodMk
      (measurable_pi_apply _))).aestronglyMeasurable (-Real.log δ) (fun x => ?_)
    have := log_bds hδ hV (x ij.1, x ij.2)
    show |Real.log (V (x ij.1, x ij.2))| ≤ -Real.log δ
    rw [abs_le]; constructor <;> linarith

lemma lower_bd (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] (C : ℝ≥0∞)
    (hC : C < ⊤) (hνC : ν ≤ C • unitLaw) (n : ℕ) :
    (n.choose 2 : ℝ) * ∫ z, Real.log (V z) ∂(ν.prod ν) - n * Real.log C.toReal ≤
      Real.log (density (⊤ : SimpleGraph (Fin n)) V) := by
  have hpos : ∀ z, 0 < V z := fun z => hδ.trans_le (hV z).1
  have hC0 : C ≠ 0 := by
    intro h; rw [h, zero_smul] at hνC
    have := hνC Set.univ; simp at this
  have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hC.ne
  set S := Sfun V n
  have hSm := Sfun_meas V hVm n
  have hb := Sfun_bds hδ hV n
  set K := ((prs n).card : ℝ) * Real.log δ
  have hSi : ∀ μ : Measure (Fin n → ℝ), IsFiniteMeasure μ → Integrable S μ := fun μ _ =>
    bdd_integrable μ S hSm.aestronglyMeasurable (-K) (fun x => by
      rw [abs_le]; constructor <;> linarith [(hb x).1, (hb x).2])
  have hEi : ∀ μ : Measure (Fin n → ℝ), IsFiniteMeasure μ →
      Integrable (fun x => Real.exp (S x)) μ := fun μ _ =>
    bdd_integrable μ _ (Real.measurable_exp.comp hSm).aestronglyMeasurable 1 (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (hb x).2)
  have hJ : Real.exp (∫ x, S x ∂(Measure.pi fun _ : Fin n => ν)) ≤
      ∫ x, Real.exp (S x) ∂(Measure.pi fun _ : Fin n => ν) :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => Set.mem_univ _)) (hSi _ inferInstance) (hEi _ inferInstance)
  rw [integral_Sfun V hVm hδ hV n (fun _ => ν)] at hJ
  simp only [Finset.sum_const, prs_card, nsmul_eq_mul] at hJ
  have hfin : IsFiniteMeasure (C • unitLaw) := by
    constructor; rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hC (measure_lt_top _ _)
  have hM : ∫ x, Real.exp (S x) ∂(Measure.pi fun _ : Fin n => ν) ≤
      C.toReal ^ n * density (⊤ : SimpleGraph (Fin n)) V := by
    refine (integral_mono_measure (pi_const_mono ν (C • unitLaw) hνC n)
      (ae_of_all _ (fun x => (Real.exp_pos _).le)) (hEi _ inferInstance)).trans (le_of_eq ?_)
    rw [pi_smul_eq n C hC.ne, integral_smul_measure, density_top_eq V hpos n, sampleLaw,
      ENNReal.toReal_pow, smul_eq_mul]
  have hd : 0 < density (⊤ : SimpleGraph (Fin n)) V := by
    rw [density_top_eq V hpos n]
    exact integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le)
      (hEi _ inferInstance) |>.2 (by
        rw [Function.support_eq_univ (fun x => (Real.exp_pos _).ne')]; simp)
  have := hJ.trans hM
  have h2 := Real.log_le_log (Real.exp_pos _) this
  rw [Real.log_exp, Real.log_mul (by positivity) hd.ne', Real.log_pow] at h2
  linarith

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def Ubox {n : ℕ} (x : Fin n → ℝ) (r : ℝ) (i : Fin n) : Measure ℝ :=
  ENNReal.ofReal ((2*r)⁻¹) • volume.restrict (Set.Icc (x i - r) (x i + r))

lemma Ubox_prob {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin n) :
    IsProbabilityMeasure (Ubox x r i) := by
  constructor
  simp only [Ubox, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [show (2*r)⁻¹ * (x i + r - (x i - r)) = 1 by field_simp; ring]
  simp

lemma pi_smul_gen (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] :
    Measure.pi (fun i => c • μ i) = c ^ n • Measure.pi μ := by
  have : ∀ i, IsFiniteMeasure (c • μ i) := fun i => by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) (measure_lt_top _ _)
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp [Finset.prod_mul_distrib]

lemma Ubox_pi {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Measure.pi (Ubox x r) =
      ENNReal.ofReal ((2*r)⁻¹) ^ n • volume.restrict (Metric.closedBall x r) := by
  rw [closedBall_pi x hr.le]
  simp_rw [Real.closedBall_eq_Icc]
  rw [volume_pi, Measure.restrict_pi_pi]
  exact pi_smul_gen n _ ENNReal.ofReal_ne_top _

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def Dfun (V : Kernel) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log (V (x i, x j))

lemma integral_Dfun (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫ x, Dfun V n x ∂(Measure.pi μ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ z, Real.log (V z) ∂((μ i).prod (μ j)) := by
  unfold Dfun
  have hgm : Measurable (fun z => Real.log (V z)) := Real.measurable_log.comp hVm
  have hI : ∀ i j : Fin n, Integrable (fun x : Fin n → ℝ => Real.log (V (x i, x j)))
      (Measure.pi μ) := by
    intro i j
    refine bdd_integrable _ _ (hgm.comp ((measurable_pi_apply _).prodMk
      (measurable_pi_apply _))).aestronglyMeasurable (-Real.log δ) (fun x => ?_)
    have := log_bds hδ hV (x i, x j)
    show |Real.log (V (x i, x j))| ≤ -Real.log δ
    rw [abs_le]; constructor <;> linarith
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hne : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 (h ▸ rfl)
  rw [← pair_map_gen μ hne, integral_map
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable
      hgm.aestronglyMeasurable]

lemma box_nu (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hsub : ∀ i, Set.Icc (x i - r) (x i + r) ⊆ Set.Icc 0 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧
      n * Real.log δ + ∫ y, Dfun V n y ∂(Measure.pi (Ubox x r)) ≤
        (n:ℝ)^2 * ∫ z, Real.log (V z) ∂(ν.prod ν) := by
  haveI : ∀ i, IsProbabilityMeasure (Ubox x r i) := Ubox_prob x hr
  set a : ℝ≥0∞ := (n:ℝ≥0∞)⁻¹ with ha
  have hn0 : (n:ℝ≥0∞) ≠ 0 := by simp; omega
  have hna : (n:ℝ≥0∞) * a = 1 := ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)
  have hat : a.toReal = (n:ℝ)⁻¹ := by rw [ha, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  set m : Fin n → Measure ℝ := fun i => a • Ubox x r i with hm
  have hprob : IsProbabilityMeasure (Measure.sum m) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [hm, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hna
  refine ⟨Measure.sum m, hprob, ?_, ?_⟩
  · set c : ℝ≥0∞ := ENNReal.ofReal ((2*r)⁻¹)
    refine ⟨n * (a * c), ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      (ENNReal.mul_lt_top (by rw [ha]; exact ENNReal.inv_lt_top.2 (by simp; omega))
        ENNReal.ofReal_lt_top), ?_⟩
    refine Measure.le_iff.2 (fun s hs => ?_)
    rw [Measure.sum_apply _ hs, tsum_fintype]
    calc ∑ i, m i s ≤ ∑ _i : Fin n, a * (c * unitLaw s) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          simp only [hm, Ubox, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
            unitLaw]
          exact mul_le_mul_right (mul_le_mul_right
            (measure_mono (Set.inter_subset_inter_right _ (hsub i))) _) _
      _ = (((n:ℝ≥0∞) * (a * c)) • unitLaw) s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Measure.smul_apply, smul_eq_mul]; ring
  · have hgm : Measurable (fun z => Real.log (V z)) := Real.measurable_log.comp hVm
    have hint : Integrable (fun z => Real.log (V z)) ((Measure.sum m).prod (Measure.sum m)) :=
      bdd_integrable _ _ hgm.aestronglyMeasurable (-Real.log δ) (fun z => by
        have := log_bds hδ hV z; rw [abs_le]; constructor <;> linarith)
    rw [Measure.prod_sum] at hint ⊢
    rw [integral_sum_measure hint, tsum_fintype, Fintype.sum_prod_type]
    simp only [hm, Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
      smul_eq_mul, hat]
    rw [integral_Dfun V hVm hδ hV n (Ubox x r)]
    set f : Fin n → Fin n → ℝ := fun i j =>
      ∫ z, Real.log (V z) ∂((Ubox x r i).prod (Ubox x r j)) with hf
    have hdiag : ∀ i, Real.log δ ≤ f i i := by
      intro i
      have : ∫ z, Real.log δ ∂((Ubox x r i).prod (Ubox x r i)) ≤ f i i :=
        integral_mono (integrable_const _) (bdd_integrable _ _ hgm.aestronglyMeasurable
          (-Real.log δ) (fun z => by
            have := log_bds hδ hV z; rw [abs_le]; constructor <;> linarith))
          (fun z => (log_bds hδ hV z).1)
      simpa using this
    have hsplit : ∀ i, ∑ j, f i j = f i i + ∑ j ∈ Finset.univ.erase i, f i j := fun i =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hnr : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e1 : (n:ℝ)^2 * ∑ i, ∑ j, (n:ℝ)⁻¹ * ((n:ℝ)⁻¹ * f i j) = ∑ i, ∑ j, f i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    rw [e1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have : (n:ℝ) * Real.log δ ≤ ∑ i, f i i := by
      have := Finset.card_nsmul_le_sum Finset.univ (fun i => f i i) (Real.log δ)
        (fun i _ => hdiag i)
      simpa [nsmul_eq_mul] using this
    linarith

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

lemma Dfun_meas (V : Kernel) (hVm : Measurable V) (n : ℕ) : Measurable (Dfun V n) := by
  unfold Dfun
  apply Finset.measurable_sum; intro i _
  apply Finset.measurable_sum; intro j _
  exact Real.measurable_log.comp (hVm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

lemma Dfun_lb {V : Kernel} {δ : ℝ} (hδ : 0 < δ) (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ)
    (x : Fin n → ℝ) : (n:ℝ)^2 * Real.log δ ≤ Dfun V n x := by
  have hl : Real.log δ ≤ 0 := Real.log_nonpos hδ.le ((hV (0,0)).1.trans (hV (0,0)).2)
  unfold Dfun
  have : ∀ i : Fin n, (n:ℝ) * Real.log δ ≤ ∑ j ∈ Finset.univ.erase i, Real.log (V (x i, x j)) := by
    intro i
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j => Real.log (V (x i, x j)))
      (Real.log δ) (fun j _ => (log_bds hδ hV _).1)
    rw [nsmul_eq_mul] at h1
    have h2 : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ n := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin n))) (a := i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  have h3 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => this i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  nlinarith

lemma unitLaw_Ioo : unitLaw = volume.restrict (Set.Ioo (0:ℝ) 1) := by
  unfold unitLaw
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

lemma sampleLaw_le (n : ℕ) : sampleLaw n ≤ volume := by
  unfold sampleLaw unitLaw
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  exact Measure.restrict_le_self

lemma sampleLaw_Ooc (n : ℕ) :
    sampleLaw n (Set.univ.pi (fun _ : Fin n => Set.Ioo (0:ℝ) 1))ᶜ = 0 := by
  have h : ∀ᵐ x ∂(sampleLaw n), ∀ i, x i ∈ Set.Ioo (0:ℝ) 1 := by
    rw [ae_all_iff]; intro i
    unfold sampleLaw
    have hu : ∀ᵐ y ∂unitLaw, y ∈ Set.Ioo (0:ℝ) 1 := by
      rw [unitLaw_Ioo]; exact ae_restrict_mem measurableSet_Ioo
    exact (measurePreserving_eval (μ := fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae hu
  rw [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_) h
  simp only [Set.mem_compl_iff, Set.mem_univ_pi] at hx
  exact hx

lemma upper_ae (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (E : ℝ)
    (hE : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) →
      ∫ z, Real.log (V z) ∂(ν.prod ν) ≤ E) (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ x ∂(sampleLaw n), Dfun V n x ≤ (n:ℝ)^2 * E - n * Real.log δ := by
  set R := (n:ℝ)^2 * E - n * Real.log δ with hR
  set D := Dfun V n
  have hDm : Measurable D := Dfun_meas V hVm n
  by_contra hcon
  rw [ae_iff] at hcon
  have hex : ∃ m : ℕ, sampleLaw n {x | R + 1/((m:ℝ)+1) < D x} ≠ 0 := by
    by_contra h
    push Not at h
    apply hcon
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h)
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    exact Set.mem_iUnion.2 ⟨m, by simp only [Set.mem_ofPred_eq]; linarith⟩
  obtain ⟨m, hm⟩ := hex
  set η : ℝ := 1/((m:ℝ)+1) with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  set O : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Ioo (0:ℝ) 1) with hOdef
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  set B := O ∩ {x | R + η < D x} with hBdef
  have hBm : MeasurableSet B := hO.measurableSet.inter (measurableSet_lt measurable_const hDm)
  have hB0 : volume B ≠ 0 := by
    intro h0; apply hm
    have h1 : sampleLaw n B = 0 := nonpos_iff_eq_zero.1 ((sampleLaw_le n B).trans (le_of_eq h0))
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 (sampleLaw_Ooc n))
    by_cases hxO : x ∈ O
    · exact Or.inl ⟨hxO, hx⟩
    · exact Or.inr hxO
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure (Fin n → ℝ)) hBm
  haveI : (ae (volume.restrict B)).NeBot := ae_restrict_neBot.2 hB0
  obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_of_ae hd).and (ae_restrict_mem hBm)).exists
  rw [Set.indicator_of_mem hx2, Pi.one_apply] at hx1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx2.1
  set K := (n:ℝ)^2 * Real.log δ
  set Mx := max (R + η - K) 0
  set θ := η / (2 * (Mx + 1)) with hθdef
  have hMx0 : 0 ≤ Mx := le_max_right _ _
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1/2 := by
    rw [hθdef, div_le_iff₀ (by positivity)]; nlinarith
  have hMθ : Mx * θ ≤ η / 2 := by
    rw [hθdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlt : ENNReal.ofReal (1 - θ) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨r, hr1, hr2⟩ := ((hx1.eventually (lt_mem_nhds hlt)).and (Ioo_mem_nhdsGT hε)).exists
  have hr : 0 < r := hr2.1
  have hsub : ∀ i, Set.Icc (x i - r) (x i + r) ⊆ Set.Icc 0 1 := by
    intro i t ht
    have hmem : Function.update x i t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt ((dist_pi_le_iff hr.le).2 (fun j => ?_)) hr2.2
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · rw [Function.update_of_ne hj, dist_self]; exact hr.le
    have := Set.mem_univ_pi.1 (hball hmem) i
    rw [Function.update_self] at this
    exact Set.Ioo_subset_Icc_self this
  obtain ⟨ν, hν1, hν2, hν3⟩ := box_nu V hVm hδ hV n hn x hr hsub
  have hEν := hE ν hν1 hν2
  haveI : ∀ i, IsProbabilityMeasure (Ubox x r i) := Ubox_prob x hr
  set P := Measure.pi (Ubox x r) with hPdef
  have hPB : ENNReal.ofReal (1 - θ) < P B := by
    convert hr1 using 1
    rw [hPdef, Ubox_pi x hr, Measure.smul_apply, Measure.restrict_apply hBm, smul_eq_mul,
      volume_pi_closedBall x hr.le]
    simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [div_eq_mul_inv, mul_comm, ENNReal.inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hPBr : 1 - θ < P.real B :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 hPB
  have hPB1 : P.real B ≤ 1 := measureReal_le_one
  have hint : Integrable D P := bdd_integrable P D hDm.aestronglyMeasurable (-K) (fun y => by
    have h1 := Dfun_lb hδ hV n y
    have h2 : D y ≤ 0 := by
      show Dfun V n y ≤ 0
      unfold Dfun
      exact Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => (log_bds hδ hV _).2))
    have hK : K ≤ 0 := by
      have : Real.log δ ≤ 0 := Real.log_nonpos hδ.le ((hV (0,0)).1.trans (hV (0,0)).2)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    rw [abs_le]; constructor <;> linarith)
  have hI1 : P.real B • (R + η) ≤ ∫ y in B, D y ∂P :=
    setIntegral_ge_of_const_le hBm (measure_ne_top _ _) (fun y hy => hy.2.le) hint.integrableOn
  have hI2 : P.real Bᶜ • K ≤ ∫ y in Bᶜ, D y ∂P :=
    setIntegral_ge_of_const_le hBm.compl (measure_ne_top _ _)
      (fun y _ => Dfun_lb hδ hV n y) hint.integrableOn
  have hsum := integral_add_compl hBm hint
  rw [probReal_compl_eq_one_sub hBm, smul_eq_mul] at hI2
  rw [smul_eq_mul] at hI1
  have hRK : R + η - K ≤ Mx := le_max_left _ _
  have hkey : R + η / 2 ≤ ∫ y, D y ∂P := by
    have : (R + η - K) * (1 - P.real B) ≤ Mx * θ := by
      calc (R + η - K) * (1 - P.real B) ≤ Mx * (1 - P.real B) :=
            mul_le_mul_of_nonneg_right hRK (by linarith)
        _ ≤ Mx * θ := mul_le_mul_of_nonneg_left (by linarith) hMx0
    nlinarith
  have hn2 : (0:ℝ) ≤ (n:ℝ)^2 := by positivity
  have := mul_le_mul_of_nonneg_left hEν hn2
  linarith

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

lemma Dfun_eq (V : Kernel) (hs : ∀ a b, V (a, b) = V (b, a)) (n : ℕ) (x : Fin n → ℝ) :
    Dfun V n x = 2 * Sfun V n x := by
  unfold Dfun Sfun prs
  set h : Fin n → Fin n → ℝ := fun i j => Real.log (V (x i, x j)) with hh
  have hsym : ∀ i j, h i j = h j i := fun i j => by simp only [hh, hs]
  show ∑ i, ∑ j ∈ Finset.univ.erase i, h i j = 2 * ∑ p ∈ Finset.univ.filter
    (fun ij : Fin n × Fin n => ij.1 < ij.2), h p.1 p.2
  have e1 : ∀ i, ∑ j ∈ Finset.univ.erase i, h i j =
      ∑ j, (if i < j then h i j else 0) + ∑ j, (if j < i then h i j else 0) := by
    intro i
    have h0 := Finset.add_sum_erase Finset.univ (h i) (Finset.mem_univ i)
    have e2 : ∑ j, h i j = ∑ j, (if i < j then h i j else 0) +
        ∑ j, (if j < i then h i j else 0) + ∑ j, (if i = j then h i j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.ne, not_lt.2 hij.le]
      · subst hij; simp
      · simp [hij, hij.ne', not_lt.2 hij.le]
    rw [Finset.sum_ite_eq] at e2
    simp only [Finset.mem_univ, if_true] at e2
    linarith
  simp_rw [e1]
  rw [Finset.sum_add_distrib]
  have e3 : ∑ i, ∑ j, (if j < i then h i j else 0) = ∑ i, ∑ j, (if i < j then h i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs
    · exact hsym _ _
    · rfl
  rw [e3, Finset.sum_filter, Fintype.sum_prod_type]
  ring

lemma arith_lower (n : ℕ) (hn : 2 ≤ n) (e l T : ℝ)
    (h : (n.choose 2 : ℝ) * e - n * l ≤ T) : e - 4 * |l| / n ≤ T / (n.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two] at h ⊢
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hch : 0 < (n:ℝ) * (n - 1) / 2 := by
    apply div_pos _ two_pos; nlinarith
  rw [le_div_iff₀ hch]
  have hl : (n:ℝ) * l ≤ n * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) (by linarith)
  have ha : 0 ≤ |l| := abs_nonneg l
  have : 4 * |l| / n * ((n:ℝ) * (n - 1) / 2) = 2 * |l| * (n - 1) := by
    field_simp; ring
  have h3 : (e - 4 * |l| / n) * ((n:ℝ) * (n - 1) / 2) =
      e * ((n:ℝ) * (n - 1) / 2) - 2 * |l| * (n - 1) := by rw [sub_mul, this]
  rw [h3]
  nlinarith

lemma arith_upper (n : ℕ) (hn : 2 ≤ n) (E d T : ℝ)
    (h : T ≤ ((n:ℝ)^2 * E - n * d) / 2) : T / (n.choose 2 : ℝ) ≤ E + 2 * |E - d| / n := by
  rw [Nat.cast_choose_two]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hch : 0 < (n:ℝ) * (n - 1) / 2 := by
    apply div_pos _ two_pos; nlinarith
  rw [div_le_iff₀ hch]
  have ha : (E - d) ≤ |E - d| := le_abs_self _
  have ha0 : 0 ≤ |E - d| := abs_nonneg _
  have : (E + 2 * |E - d| / n) * ((n:ℝ) * (n - 1) / 2) =
      E * ((n:ℝ) * (n - 1) / 2) + |E - d| * (n - 1) := by
    field_simp
  rw [this]
  nlinarith

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

lemma dens_pos (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (n : ℕ) :
    0 < ∫ x, Real.exp (Sfun V n x) ∂(sampleLaw n) := by
  have hb := Sfun_bds hδ hV n
  have hi : Integrable (fun x => Real.exp (Sfun V n x)) (sampleLaw n) :=
    bdd_integrable _ _ (Real.measurable_exp.comp (Sfun_meas V hVm n)).aestronglyMeasurable 1
      (fun x => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (hb x).2)
  exact integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hi |>.2 (by
    rw [Function.support_eq_univ (fun x => (Real.exp_pos _).ne')]; simp)

lemma part2V (V : Kernel) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z, δ ≤ V z ∧ V z ≤ 1) (hs : ∀ a b, V (a, b) = V (b, a)) :
    Tendsto (fun n : ℕ =>
      Real.log (density (⊤ : SimpleGraph (Fin n)) V) / (n.choose 2 : ℝ))
      atTop (𝓝 (cliqueEnergy V)) := by
  have hpos : ∀ z, 0 < V z := fun z => hδ.trans_le (hV z).1
  set Es := {e : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧
    e = ∫ z, Real.log (V z) ∂(ν.prod ν)} with hEs
  have hEdef : cliqueEnergy V = sSup Es := rfl
  have hbdd : BddAbove Es := ⟨0, by
    rintro e ⟨ν, hν, _, rfl⟩
    exact integral_nonpos (fun z => (log_bds hδ hV z).2)⟩
  have hne : Es.Nonempty := ⟨_, unitLaw, inferInstance,
    ⟨1, ENNReal.one_lt_top, by rw [one_smul]⟩, rfl⟩
  set E := cliqueEnergy V with hE0
  have hE : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) →
      ∫ z, Real.log (V z) ∂(ν.prod ν) ≤ E := fun ν hν hC => by
    rw [hEdef]; exact le_csSup hbdd ⟨ν, hν, hC, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [hEdef] at ha
    obtain ⟨e, ⟨ν, hν, ⟨C, hC, hνC⟩, rfl⟩, hae⟩ := exists_lt_of_lt_csSup hne ha
    set l := Real.log C.toReal
    have hlow : ∀ n : ℕ, 2 ≤ n → (∫ z, Real.log (V z) ∂(ν.prod ν)) - 4 * |l| / n ≤
        Real.log (density (⊤ : SimpleGraph (Fin n)) V) / (n.choose 2 : ℝ) :=
      fun n hn => arith_lower n hn _ _ _ (lower_bd V hVm hδ hV ν C hC hνC n)
    have ht : Tendsto (fun n : ℕ => (∫ z, Real.log (V z) ∂(ν.prod ν)) - 4 * |l| / n) atTop
        (𝓝 (∫ z, Real.log (V z) ∂(ν.prod ν))) := by
      simpa using (tendsto_const_nhds (x := ∫ z, Real.log (V z) ∂(ν.prod ν))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (4 * |l|))
    filter_upwards [ht.eventually (lt_mem_nhds hae), eventually_ge_atTop 2] with n h1 h2
    exact h1.trans_le (hlow n h2)
  · intro a ha
    have hup : ∀ n : ℕ, 2 ≤ n →
        Real.log (density (⊤ : SimpleGraph (Fin n)) V) / (n.choose 2 : ℝ) ≤
          E + 2 * |E - Real.log δ| / n := by
      intro n hn
      apply arith_upper n hn
      have hae := upper_ae V hVm hδ hV E hE n (by omega)
      set c := ((n:ℝ)^2 * E - n * Real.log δ) / 2
      have hS : ∀ᵐ x ∂(sampleLaw n), Real.exp (Sfun V n x) ≤ Real.exp c :=
        hae.mono (fun x hx => by
          rw [Dfun_eq V hs] at hx
          exact Real.exp_le_exp.2 (by simp only [c]; linarith))
      have hb := Sfun_bds hδ hV n
      have hi : Integrable (fun x => Real.exp (Sfun V n x)) (sampleLaw n) :=
        bdd_integrable _ _ (Real.measurable_exp.comp (Sfun_meas V hVm n)).aestronglyMeasurable 1
          (fun x => by
            rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (hb x).2)
      have hint : ∫ x, Real.exp (Sfun V n x) ∂(sampleLaw n) ≤ Real.exp c := by
        calc _ ≤ ∫ _x, Real.exp c ∂(sampleLaw n) :=
              integral_mono_ae hi (integrable_const _) hS
          _ = Real.exp c := by simp
      rw [density_top_eq V hpos n]
      calc Real.log (∫ x, Real.exp (Sfun V n x) ∂(sampleLaw n)) ≤ Real.log (Real.exp c) :=
            Real.log_le_log (dens_pos V hVm hδ hV n) hint
        _ = c := Real.log_exp c
    have ht : Tendsto (fun n : ℕ => E + 2 * |E - Real.log δ| / n) atTop (𝓝 E) := by
      simpa using (tendsto_const_nhds (x := E)).add
        (tendsto_const_div_atTop_nhds_zero_nat (2 * |E - Real.log δ|))
    filter_upwards [ht.eventually (gt_mem_nhds ha), eventually_ge_atTop 2] with n h1 h2
    exact (hup n h2).trans_lt h1

end OMA.S_mo_242129

namespace OMA.S_mo_242129
open Filter MeasureTheory
open scoped ENNReal Topology

lemma part2 (W : Kernel) (hW : IsGraphon W)
    (hδ0 : ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) :
    Tendsto (fun n : ℕ =>
      Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ))
      atTop (𝓝 (cliqueEnergy W)) := by
  classical
  obtain ⟨δ0, hδ0, hW0⟩ := hδ0
  set δ := min δ0 1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set Q : Set (ℝ × ℝ) := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 with hQ
  set V : Kernel := fun z => if z ∈ Q then max δ (min 1 (W z)) else 1 with hVdef
  have hVm : Measurable V :=
    Measurable.ite (measurableSet_Icc.prod measurableSet_Icc)
      (measurable_const.max (measurable_const.min hW.1)) measurable_const
  have hV : ∀ z, δ ≤ V z ∧ V z ≤ 1 := by
    intro z
    simp only [hVdef]
    split_ifs
    · exact ⟨le_max_left _ _, max_le hδ1 (min_le_left _ _)⟩
    · exact ⟨hδ1, le_rfl⟩
  have hs : ∀ a b, V (a, b) = V (b, a) := by
    intro a b
    simp only [hVdef, hQ, Set.mem_prod]
    by_cases h : a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, (hW.2 a b h.1 h.2).1]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  have hWV : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z = V z := by
    filter_upwards [ae_sq, hW0] with z hz h
    have h01 := (hW.2 z.1 z.2 hz.1 hz.2).2
    have hzQ : z ∈ Q := hz
    simp only [hVdef]
    rw [if_pos hzQ, min_eq_right h01.2, max_eq_right ((min_le_left _ _).trans h)]
  have hdens : ∀ n : ℕ, density (⊤ : SimpleGraph (Fin n)) W = density (⊤ : SimpleGraph (Fin n)) V := by
    intro n
    unfold density
    apply integral_congr_ae
    have hall : ∀ᵐ x ∂(sampleLaw n), ∀ i j : Fin n, i ≠ j → W (x i, x j) = V (x i, x j) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ (fun x h => absurd hij h)
      · exact (ae_pair hij hWV).mono (fun x hx _ => hx)
    filter_upwards [hall] with x hx
    exact Finset.prod_congr rfl (fun ij hij => hx _ _ (by simp only [Finset.mem_filter] at hij; exact hij.2.1.ne))
  have hen : cliqueEnergy W = cliqueEnergy V := by
    unfold cliqueEnergy
    congr 1
    ext e
    constructor
    · rintro ⟨ν, hν, ⟨C, hC, hνC⟩, rfl⟩
      refine ⟨ν, hν, ⟨C, hC, hνC⟩, ?_⟩
      have hac : ν.prod ν ≪ unitLaw.prod unitLaw :=
        (Measure.absolutelyContinuous_of_le_smul hνC).prod
          (Measure.absolutelyContinuous_of_le_smul hνC)
      exact integral_congr_ae (hac.ae_le (hWV.mono (fun z h => by simp only [h])))
    · rintro ⟨ν, hν, ⟨C, hC, hνC⟩, rfl⟩
      refine ⟨ν, hν, ⟨C, hC, hνC⟩, ?_⟩
      have hac : ν.prod ν ≪ unitLaw.prod unitLaw :=
        (Measure.absolutelyContinuous_of_le_smul hνC).prod
          (Measure.absolutelyContinuous_of_le_smul hνC)
      exact integral_congr_ae (hac.ae_le (hWV.mono (fun z h => by simp only [h])))
  rw [hen]
  simp_rw [hdens]
  exact part2V V hVm hδ hV hs

end OMA.S_mo_242129

theorem OMA.solution : type_of% @OMA.S_mo_242129.main := by
  refine ⟨fun W hW => ⟨fun b => OMA.S_mo_242129.part1 W hW b, OMA.S_mo_242129.part2 W hW⟩,
    fun n G f hf h01 => ?_, fun n G => OMA.S_mo_242129.part4 n G⟩
  exact OMA.S_mo_242129.part3 n G f
