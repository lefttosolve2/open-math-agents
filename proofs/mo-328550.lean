import OMAStatements.S_mo_328550

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace OMA.Aux

lemma tendsto_one_of_compl {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Set Ω)
    (h : Tendsto (fun n => (P (S n)ᶜ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (P (S n)).toReal) atTop (𝓝 1) := by
  have hle : ∀ n, (P (S n)).toReal ≤ 1 := fun n => by
    have := prob_le_one (μ := P) (s := S n)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hge : ∀ n, 1 - (P (S n)ᶜ).toReal ≤ (P (S n)).toReal := fun n => by
    have h1 : P Set.univ ≤ P (S n) + P (S n)ᶜ := by
      rw [← Set.union_compl_self (S n)]; exact measure_union_le _ _
    rw [measure_univ] at h1
    have a1 : P (S n) ≠ ⊤ := measure_ne_top _ _
    have a2 : P (S n)ᶜ ≠ ⊤ := measure_ne_top _ _
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a1, a2⟩) h1
    rw [ENNReal.toReal_add a1 a2] at this
    simp at this; linarith
  have h' : Tendsto (fun n => 1 - (P (S n)ᶜ).toReal) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds hge hle

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma gram_set_nonempty {Ω : Type*} (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    { r | ∃ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) = 1 ∧
      r = ∫ t in (0 : ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2 }.Nonempty := by
  refine ⟨_, Pi.single 0 1, by simp [Pi.single_apply], rfl⟩

lemma gram_set_bdd {Ω : Type*} (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    BddBelow { r | ∃ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) = 1 ∧
      r = ∫ t in (0 : ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2 } := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, -, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)

lemma leastGram_nonneg {Ω : Type*} (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ leastGramEigenvalue n W ω := by
  unfold leastGramEigenvalue
  apply le_csInf (gram_set_nonempty n W ω)
  rintro r ⟨x, -, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)

lemma le_leastGram_iff {Ω : Type*} (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) (c : ℝ) :
    c ≤ leastGramEigenvalue n W ω ↔ ∀ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) = 1 →
      c ≤ ∫ t in (0 : ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2 := by
  unfold leastGramEigenvalue
  rw [le_csInf_iff (gram_set_bdd n W ω) (gram_set_nonempty n W ω)]
  constructor
  · intro h x hx; exact h _ ⟨x, hx, rfl⟩
  · rintro h r ⟨x, hx, rfl⟩; exact h x hx

end OMA.Aux


namespace OMA.Aux

lemma cont_comb {n : ℕ} (V : Fin (n+1) → ℝ≥0 → ℝ) (hV : ∀ i, Continuous (V i))
    (x : Fin (n+1) → ℝ) : Continuous (fun t : ℝ => ∑ i, x i * V i t.toNNReal) := by
  fun_prop

lemma Q_lower {n : ℕ} (V : Fin (n+1) → ℝ≥0 → ℝ) (hV : ∀ i, Continuous (V i))
    (x y : Fin (n+1) → ℝ) :
    (∫ t in (0:ℝ)..1, (∑ i, y i * V i t.toNNReal) ^ 2) / 2
      - (∑ i, (x i - y i) ^ 2) * (∑ i, ∫ t in (0:ℝ)..1, (V i t.toNNReal) ^ 2)
      ≤ ∫ t in (0:ℝ)..1, (∑ i, x i * V i t.toNNReal) ^ 2 := by
  have hc : ∀ i, Continuous (fun t : ℝ => V i t.toNNReal) := fun i => by fun_prop
  have key : ∀ t : ℝ, (∑ i, y i * V i t.toNNReal) ^ 2 / 2
      - (∑ i, (x i - y i) ^ 2) * (∑ i, (V i t.toNNReal) ^ 2)
      ≤ (∑ i, x i * V i t.toNNReal) ^ 2 := by
    intro t
    have cs2 : (∑ i, (x i - y i) * V i t.toNNReal) ^ 2 ≤
        (∑ i, (x i - y i) ^ 2) * (∑ i, (V i t.toNNReal) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have e : ∑ i, y i * V i t.toNNReal = ∑ i, x i * V i t.toNNReal
        - ∑ i, (x i - y i) * V i t.toNNReal := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
    rw [e]
    nlinarith [sq_nonneg (∑ i, x i * V i t.toNNReal + ∑ i, (x i - y i) * V i t.toNNReal)]
  have i1 : IntervalIntegrable (fun t : ℝ => (∑ i, y i * V i t.toNNReal) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : ∀ i, IntervalIntegrable (fun t : ℝ => (V i t.toNNReal) ^ 2) volume 0 1 :=
    fun i => (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => (∑ i, x i * V i t.toNNReal) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((i1.div_const 2).sub ((IntervalIntegrable.sum Finset.univ (fun i _ => i2 i)).const_mul
      (∑ i, (x i - y i) ^ 2))) i3 (fun t _ => by simpa [Finset.sum_apply] using key t)
  rw [intervalIntegral.integral_sub (i1.div_const 2)
    ((IntervalIntegrable.sum Finset.univ (fun i _ => i2 i)).const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    ] at hmono
  have hs : ∫ t in (0:ℝ)..1, (∑ i, fun t : ℝ => V i t.toNNReal ^ 2) t
      = ∑ i, ∫ t in (0:ℝ)..1, (V i t.toNNReal) ^ 2 := by
    simp only [Finset.sum_apply]
    exact intervalIntegral.integral_finsetSum (fun i _ => i2 i)
  rw [hs] at hmono
  exact hmono

end OMA.Aux


namespace OMA.Aux

lemma gaussianPDF_le (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    gaussianPDF 0 v x ≤ ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDF_def]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg (x - 0)]
    · positivity
  have h2 : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
  simpa using mul_le_of_le_one_right h2 h1

lemma gaussianReal_smallBall (v : ℝ≥0) (hv : v ≠ 0) (r : ℝ) (_hr : 0 ≤ r) :
    gaussianReal 0 v (Set.Icc (-r) r) ≤ ENNReal.ofReal (2 * r * (√(2 * Real.pi * v))⁻¹) := by
  rw [gaussianReal_apply 0 hv]
  calc ∫⁻ x in Set.Icc (-r) r, gaussianPDF 0 v x
      ≤ ∫⁻ x in Set.Icc (-r) r, ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ :=
        lintegral_mono (fun x => gaussianPDF_le v hv x)
    _ = ENNReal.ofReal (2 * r * (√(2 * Real.pi * v))⁻¹) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end OMA.Aux


namespace OMA.Aux

lemma joint_gaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (I : Finset ℝ≥0) :
    HasGaussianLaw (fun ω => fun (i : Fin (n+1)) => I.restrict (fun t => W i t ω)) P := by
  have hind' : iIndepFun (fun (i : Fin (n+1)) ω => I.restrict (fun t => W i t ω)) P := by
    have h1 := hind.precomp (g := fun (i : Fin (n+1)) => (i : ℕ)) Fin.val_injective
    exact h1.comp (fun _ f => I.restrict f) (fun _ => measurable_pi_lambda _
      (fun j => measurable_pi_apply _))
  have hg : ∀ i : Fin (n+1), HasGaussianLaw (fun ω => I.restrict (fun t => W i t ω)) P :=
    fun i => ((hW i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw I
  exact iIndepFun.hasGaussianLaw hg hind'

end OMA.Aux


namespace OMA.Aux

lemma comb_gaussianProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (x : Fin (n+1) → ℝ) :
    IsGaussianProcess (fun t ω => ∑ i : Fin (n+1), x i * W i t ω) P where
  hasGaussianLaw I := by
    let L₀ : (Fin (n+1) → I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun v t => ∑ i, x i * v i t
        map_add' := by intro a b; ext t; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by intro c a; ext t; simp [Finset.mul_sum]; congr 1; ext i; ring }
    have h := (joint_gaussian P W hW hind n I).map (LinearMap.toContinuousLinearMap L₀)
    have e : (fun ω => I.restrict (fun t => ∑ i : Fin (n+1), x i * W i t ω)) =
        (LinearMap.toContinuousLinearMap L₀) ∘
          (fun ω => fun (i : Fin (n+1)) => I.restrict (fun t => W i t ω)) := by
      ext ω t; rfl
    rw [e]; exact h

end OMA.Aux


namespace OMA.Aux

lemma comb_cov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (s t : ℝ≥0) :
    cov[fun ω => ∑ i : Fin (n+1), x i * W i s ω, fun ω => ∑ i : Fin (n+1), x i * W i t ω; P]
      = min s t := by
  have hm : ∀ (i : ℕ) (u : ℝ≥0), MemLp (W i u) 2 P := fun i u =>
    (((hW i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval u).memLp_two
  have hm' : ∀ (i : Fin (n+1)) (u : ℝ≥0), MemLp (fun ω => x i * W i u ω) 2 P :=
    fun i u => (hm i u).const_mul (x i)
  have hsum : ∀ u : ℝ≥0, MemLp (fun ω => ∑ i : Fin (n+1), x i * W i u ω) 2 P := fun u =>
    memLp_finsetSum Finset.univ (fun i _ => hm' i u)
  rw [covariance_fun_sum_left (fun i => hm' i s) (hsum t)]
  have hij : ∀ i j : Fin (n+1), cov[fun ω => x i * W i s ω, fun ω => x j * W j t ω; P]
      = if i = j then x i ^ 2 * (min s t : ℝ) else 0 := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with h
    · subst h; rw [(hW i).toIsPreBrownianReal.covariance_eval]; push_cast; ring
    · have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      have hindij : IndepFun (W i s) (W j t) P := by
        have := hind.indepFun hne
        exact this.comp (measurable_pi_apply s) (measurable_pi_apply t)
      rw [hindij.covariance_eq_zero (hm i s) (hm j t)]; ring
  have : ∀ i : Fin (n+1), cov[fun ω => x i * W i s ω,
      fun ω => ∑ j : Fin (n+1), x j * W j t ω; P] = x i ^ 2 * (min s t : ℝ) := by
    intro i
    rw [covariance_fun_sum_right (fun j => hm' j t) (hm' i s)]
    simp_rw [hij]; simp
  simp_rw [this]
  rw [← Finset.sum_mul, hx, one_mul]; push_cast; rfl

end OMA.Aux


namespace OMA.Aux

lemma riemann_tendsto (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun M : ℕ => (1 / (M:ℝ)) * ∑ k ∈ Finset.range M, g ((k + 1) / M)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
  have huc : UniformContinuousOn g (Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨δ, hδ, hδ'⟩ := huc (e / 2) (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  refine ⟨N0 + 1, fun M hM => ?_⟩
  have hMpos : (0:ℝ) < M := by
    have : (1:ℝ) ≤ M := by exact_mod_cast (le_trans (Nat.le_add_left 1 N0) hM)
    linarith
  have hMδ : 1 / (M:ℝ) < δ := by
    have h1 : (N0:ℝ) + 1 ≤ M := by exact_mod_cast hM
    have h2 : 1 / δ < M := by linarith
    rw [div_lt_iff₀ hMpos]; rw [div_lt_iff₀ hδ] at h2; linarith
  set a : ℕ → ℝ := fun k => k / M with ha
  have hint : ∀ k < M, IntervalIntegrable g volume (a k) (a (k+1)) :=
    fun k _ => hg.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [ha]
  have haM : a M = 1 := by simp [ha, hMpos.ne']
  rw [ha0, haM] at hsum
  rw [Real.dist_eq, ← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range M,
      |1 / (M:ℝ) * g ((k + 1) / M) - ∫ x in a k..a (k+1), g x| ≤ e / 2 * (1 / M) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ M := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    have hlen : a (k+1) - a k = 1 / M := by
      simp only [ha]; push_cast; field_simp; ring
    have hconst : ∫ x in a k..a (k+1), g ((k+1)/M) = 1 / (M:ℝ) * g ((k + 1) / M) := by
      rw [intervalIntegral.integral_const, hlen]; simp
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k
      (Finset.mem_range.1 hk))]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k+1))
      (f := fun x => g ((k+1)/M) - g x) (C := e / 2) ?_
    · rw [hlen, abs_of_pos (by positivity)] at this
      simpa [Real.norm_eq_abs] using this
    · intro x hx
      have hak : a k ≤ a (k+1) := by linarith [show (0:ℝ) < 1 / M by positivity]
      rw [Set.uIoc_of_le hak] at hx
      have hx0 : 0 ≤ x := by
        have : 0 ≤ a k := by simp only [ha]; positivity
        linarith [hx.1]
      have hx1 : x ≤ 1 := by
        have : a (k+1) ≤ 1 := by
          simp only [ha]; push_cast; rw [div_le_one hMpos]; linarith
        linarith [hx.2]
      have hp0 : 0 ≤ ((k:ℝ)+1)/M := by positivity
      have hp1 : ((k:ℝ)+1)/M ≤ 1 := by rw [div_le_one hMpos]; linarith
      have hd : dist (((k:ℝ)+1)/M) x < δ := by
        rw [Real.dist_eq]
        have e1 : a (k+1) = ((k:ℝ)+1)/M := by simp only [ha]; push_cast; ring
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      have := hδ' _ ⟨hp0, hp1⟩ x ⟨hx0, hx1⟩ hd
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; exact this.le
  calc |∑ k ∈ Finset.range M, (1 / (M:ℝ) * g ((k + 1) / M) - ∫ x in a k..a (k+1), g x)|
      ≤ ∑ k ∈ Finset.range M, |1 / (M:ℝ) * g ((k + 1) / M) - ∫ x in a k..a (k+1), g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range M, e / 2 * (1 / M) := Finset.sum_le_sum hterm
    _ = e / 2 := by simp; field_simp
    _ < e := by linarith

end OMA.Aux


namespace OMA.Aux

noncomputable def epsC (m l : ℕ) : ℝ := if l < m then 1 else -1

lemma sum_blocks (F : ℕ → ℝ) (b L : ℕ) :
    ∑ k ∈ Finset.range (b * L), F k = ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range b, F (b * j + l) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma block_bound (h : ℕ → ℝ) (m L : ℕ) (hm : 0 < m) (hL : 0 < L) :
    (L:ℝ) * ∑ j ∈ Finset.range L,
      (1 / ((2*m*L : ℕ):ℝ) * ∑ l ∈ Finset.range (2*m), epsC m l * h (2*m*j + l)) ^ 2
      ≤ 1 / ((2*m*L : ℕ):ℝ) * ∑ k ∈ Finset.range (2*m*L), h k ^ 2 := by
  set M : ℝ := ((2*m*L : ℕ):ℝ) with hM
  have hMpos : 0 < M := by simp only [hM]; positivity
  have hcs : ∀ j, (∑ l ∈ Finset.range (2*m), epsC m l * h (2*m*j + l)) ^ 2 ≤
      (2*m:ℝ) * ∑ l ∈ Finset.range (2*m), h (2*m*j + l) ^ 2 := by
    intro j
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2*m)) (fun l => epsC m l)
      (fun l => h (2*m*j + l))
    have he : ∑ l ∈ Finset.range (2*m), epsC m l ^ 2 = 2*m := by
      have : ∀ l, epsC m l ^ 2 = 1 := fun l => by unfold epsC; split_ifs <;> norm_num
      simp [this]
    rw [he] at this; exact this
  rw [sum_blocks (fun k => h k ^ 2) (2*m) L]
  have hML : M = 2 * m * L := by simp [hM]
  calc (L:ℝ) * ∑ j ∈ Finset.range L,
        (1 / M * ∑ l ∈ Finset.range (2*m), epsC m l * h (2*m*j + l)) ^ 2
      = (L:ℝ) / M ^ 2 * ∑ j ∈ Finset.range L,
        (∑ l ∈ Finset.range (2*m), epsC m l * h (2*m*j + l)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext j; ring
    _ ≤ (L:ℝ) / M ^ 2 * ∑ j ∈ Finset.range L,
        (2*m:ℝ) * ∑ l ∈ Finset.range (2*m), h (2*m*j + l) ^ 2 := by
        gcongr with j hj; exact hcs j
    _ = 1 / M * ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range (2*m), h (2*m*j + l) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc]; congr 1
        rw [hML]; field_simp

variable {N : ℕ}

noncomputable def combG (g : Fin N → ℕ → ℝ) (x : Fin N → ℝ) (k : ℕ) : ℝ := ∑ i, x i * g i k

noncomputable def Qd (g : Fin N → ℕ → ℝ) (M : ℕ) (x : Fin N → ℝ) : ℝ :=
  1 / (M:ℝ) * ∑ k ∈ Finset.range M, combG g x k ^ 2

noncomputable def Sd (g : Fin N → ℕ → ℝ) (M : ℕ) : ℝ :=
  1 / (M:ℝ) * ∑ k ∈ Finset.range M, ∑ i, g i k ^ 2

noncomputable def Dd (g : Fin N → ℕ → ℝ) (m L : ℕ) (x : Fin N → ℝ) (j : ℕ) : ℝ :=
  1 / ((2*m*L : ℕ):ℝ) * ∑ l ∈ Finset.range (2*m), epsC m l * combG g x (2*m*j + l)

lemma Qd_le (g : Fin N → ℕ → ℝ) (M : ℕ) (z : Fin N → ℝ) :
    Qd g M z ≤ (∑ i, z i ^ 2) * Sd g M := by
  unfold Qd Sd combG
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma Dd_sq_le (g : Fin N → ℕ → ℝ) (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (x : Fin N → ℝ)
    (j : ℕ) (hj : j < L) : Dd g m L x j ^ 2 ≤ Qd g (2*m*L) x := by
  have hb := block_bound (combG g x) m L hm hL
  have h1 : Dd g m L x j ^ 2 ≤ ∑ j ∈ Finset.range L, Dd g m L x j ^ 2 :=
    Finset.single_le_sum (f := fun j => Dd g m L x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 hj)
  have h2 : ∑ j ∈ Finset.range L, Dd g m L x j ^ 2 ≤
      (L:ℝ) * ∑ j ∈ Finset.range L, Dd g m L x j ^ 2 := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range L) => sq_nonneg (Dd g m L x j))]
  unfold Qd; unfold Dd at h1 h2 ⊢
  linarith

lemma Dd_sub (g : Fin N → ℕ → ℝ) (m L : ℕ) (x y : Fin N → ℝ) (j : ℕ) :
    Dd g m L y j = Dd g m L x j - Dd g m L (fun i => x i - y i) j := by
  unfold Dd combG
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  apply Finset.sum_congr rfl; intro l _
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  apply Finset.sum_congr rfl; intro i _; ring

lemma Dd_main (g : Fin N → ℕ → ℝ) (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (x y : Fin N → ℝ)
    (j : ℕ) (hj : j < L) :
    Dd g m L y j ^ 2 ≤ 2 * Qd g (2*m*L) x + 2 * (∑ i, (x i - y i) ^ 2) * Sd g (2*m*L) := by
  rw [Dd_sub g m L x y j]
  have a1 := Dd_sq_le g m L hm hL x j hj
  have a2 := Dd_sq_le g m L hm hL (fun i => x i - y i) j hj
  have a3 := Qd_le g (2*m*L) (fun i => x i - y i)
  nlinarith [sq_nonneg (Dd g m L x j + Dd g m L (fun i => x i - y i) j)]

end OMA.Aux


namespace OMA.Aux

lemma net_exists (N T : ℕ) (hT : 0 < T) (hNT : (N:ℝ) ≤ (T:ℝ)^2) :
    ∃ Y : Finset (Fin N → ℝ), Y.card ≤ (4*T+1)^N ∧ (∀ y ∈ Y, 1/4 ≤ ∑ i, y i ^ 2) ∧
      ∀ x : Fin N → ℝ, ∑ i, x i ^ 2 = 1 →
        ∃ y ∈ Y, ∑ i, (x i - y i) ^ 2 ≤ N / (4 * (T:ℝ)^2) := by
  classical
  let f : (Fin N → Fin (4*T+1)) → (Fin N → ℝ) := fun z i => (((z i : ℕ) : ℝ) - 2*T) / T
  let Y := (Finset.univ.image f).filter (fun y => 1/4 ≤ ∑ i, y i ^ 2)
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  refine ⟨Y, ?_, ?_, ?_⟩
  · calc Y.card ≤ (Finset.univ.image f).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin N → Fin (4*T+1))).card := Finset.card_image_le
      _ = (4*T+1)^N := by simp
  · intro y hy; exact (Finset.mem_filter.1 hy).2
  · intro x hx
    have hxi : ∀ i, |x i| ≤ 1 := by
      intro i
      have : x i ^ 2 ≤ 1 := by
        rw [← hx]
        exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [← abs_one, ← sq_le_sq]; simpa using this
    let q : Fin N → ℤ := fun i => round (x i * T)
    have hq : ∀ i, |x i * T - q i| ≤ 1/2 := fun i => abs_sub_round _
    have hqb : ∀ i, -(T:ℤ) ≤ q i ∧ q i ≤ T := by
      intro i
      have h1 := hq i
      have h2 : |x i * T| ≤ T := by
        rw [abs_mul, abs_of_pos hTpos]; nlinarith [hxi i, abs_nonneg (x i)]
      rw [abs_le] at h1 h2
      constructor
      · have : (-(T:ℝ)) - 1 < q i := by linarith
        have : -(T:ℤ) - 1 < q i := by exact_mod_cast this
        omega
      · have : (q i : ℝ) < T + 1 := by linarith
        have : q i < (T:ℤ) + 1 := by exact_mod_cast this
        omega
    let z : Fin N → Fin (4*T+1) := fun i => ⟨(q i + 2*T).toNat, by
      have := hqb i; omega⟩
    have hz : ∀ i, (((z i : ℕ) : ℝ)) = q i + 2*T := by
      intro i
      have := hqb i
      have e : (((q i + 2*T).toNat : ℕ) : ℤ) = q i + 2*T := Int.toNat_of_nonneg (by omega)
      have e' : (((q i + 2*T).toNat : ℕ) : ℝ) = ((q i + 2*T : ℤ) : ℝ) := by exact_mod_cast e
      push_cast at e'
      exact e'
    have hfz : f z = fun i => (q i : ℝ) / T := by
      ext i; simp only [f, hz]; ring
    have hdiff : ∑ i, (x i - f z i) ^ 2 ≤ N / (4 * (T:ℝ)^2) := by
      rw [hfz]
      have : ∀ i, (x i - (q i:ℝ) / T) ^ 2 ≤ 1 / (4 * (T:ℝ)^2) := by
        intro i
        have e : x i - (q i:ℝ)/T = (x i * T - q i) / T := by field_simp
        rw [e, div_pow]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := hq i
        have : (x i * T - q i)^2 ≤ (1/2)^2 := by
          rw [sq_le_sq]; rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; exact this
        nlinarith
      calc ∑ i, (x i - (q i:ℝ) / T) ^ 2 ≤ ∑ _i : Fin N, 1 / (4 * (T:ℝ)^2) :=
            Finset.sum_le_sum (fun i _ => this i)
        _ = N / (4 * (T:ℝ)^2) := by simp; ring
    refine ⟨f z, ?_, hdiff⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hpt : ∀ i, x i ^ 2 ≤ 2 * f z i ^ 2 + 2 * (x i - f z i) ^ 2 := fun i => by
      nlinarith [sq_nonneg (x i - 2 * f z i)]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have : (N:ℝ) / (4 * (T:ℝ)^2) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

end OMA.Aux


namespace OMA.Aux

lemma eps_sum (m : ℕ) : ∑ l ∈ Finset.range (2*m), epsC m l = 0 := by
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∑ l ∈ Finset.range m, epsC m l = m := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]; · simp
    intro l hl; simp [epsC, Finset.mem_range.1 hl]
  have h2 : ∑ l ∈ Finset.range m, epsC m (m + l) = -m := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1:ℝ))]; · simp
    intro l hl; simp [epsC]
  rw [h1, h2]; ring

lemma eps_partial (m p : ℕ) (hp : p < m) :
    ∑ l ∈ Finset.range (2*m), epsC m l * (if p < l then 1 else 0) = -((p:ℝ) + 1) := by
  have e : ∀ l, epsC m l * (if p < l then (1:ℝ) else 0) =
      epsC m l - (if l < p + 1 then epsC m l else 0) := by
    intro l; split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, eps_sum, ← Finset.sum_filter]
  have : (Finset.range (2*m)).filter (fun l => l < p + 1) = Finset.range (p+1) := by
    ext l; simp; omega
  rw [this, Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
  · simp
  · intro l hl; simp [epsC]; have := Finset.mem_range.1 hl; omega

lemma sq_sum_lower (m : ℕ) : (m:ℝ)^3 / 3 ≤ ∑ p ∈ Finset.range m, ((p:ℝ) + 1)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; push_cast
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

lemma T_lower (m : ℕ) : (m:ℝ)^3 / 3 ≤ ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
    epsC m l * epsC m l' * ((min l l' : ℕ) : ℝ) := by
  have hmin : ∀ l ∈ Finset.range (2*m), ∀ l' ∈ Finset.range (2*m),
      ((min l l' : ℕ) : ℝ) = ∑ p ∈ Finset.range (2*m),
        (if p < l then (1:ℝ) else 0) * (if p < l' then 1 else 0) := by
    intro l hl l' hl'
    have : ∀ p, (if p < l then (1:ℝ) else 0) * (if p < l' then 1 else 0) =
        if (p < l ∧ p < l') then 1 else 0 := by
      intro p; split_ifs <;> simp_all
    simp_rw [this]
    rw [Finset.sum_boole]
    have : (Finset.range (2*m)).filter (fun p => p < l ∧ p < l') = Finset.range (min l l') := by
      ext p; simp at hl hl' ⊢; omega
    rw [this]; simp
  have hT : ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
      epsC m l * epsC m l' * ((min l l' : ℕ) : ℝ) =
      ∑ p ∈ Finset.range (2*m), (∑ l ∈ Finset.range (2*m), epsC m l * (if p < l then 1 else 0))^2 := by
    set I : ℕ → ℕ → ℝ := fun p l => if p < l then 1 else 0 with hI
    calc ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
          epsC m l * epsC m l' * ((min l l' : ℕ) : ℝ)
        = ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m), ∑ p ∈ Finset.range (2*m),
          epsC m l * epsC m l' * (I p l * I p l') := by
          apply Finset.sum_congr rfl; intro l hl; apply Finset.sum_congr rfl; intro l' hl'
          rw [hmin l hl l' hl', Finset.mul_sum]
      _ = ∑ l ∈ Finset.range (2*m), ∑ p ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
          epsC m l * epsC m l' * (I p l * I p l') := by
          apply Finset.sum_congr rfl; intro l _; exact Finset.sum_comm
      _ = ∑ p ∈ Finset.range (2*m), ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
          epsC m l * epsC m l' * (I p l * I p l') := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro p _
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro l' _
          ring
  rw [hT]
  have hsub : ∑ p ∈ Finset.range m, (∑ l ∈ Finset.range (2*m), epsC m l * (if p < l then 1 else 0))^2
      ≤ ∑ p ∈ Finset.range (2*m), (∑ l ∈ Finset.range (2*m), epsC m l * (if p < l then 1 else 0))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun _ _ _ => sq_nonneg _)
  have heq : ∑ p ∈ Finset.range m, (∑ l ∈ Finset.range (2*m), epsC m l * (if p < l then 1 else 0))^2
      = ∑ p ∈ Finset.range m, ((p:ℝ) + 1)^2 := by
    apply Finset.sum_congr rfl; intro p hp
    rw [eps_partial m p (Finset.mem_range.1 hp)]; ring
  linarith [sq_sum_lower m]

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma W_memLp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P) (i : ℕ) (u : ℝ≥0) :
    MemLp (W i u) 2 P :=
  (((hW i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval u).memLp_two

lemma comb_memLp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P) (n : ℕ) (x : Fin (n+1) → ℝ)
    (u : ℝ≥0) : MemLp (fun ω => ∑ i : Fin (n+1), x i * W i u ω) 2 P :=
  memLp_finsetSum Finset.univ (fun i _ => (W_memLp P W hW i u).const_mul (x i))

lemma comb_cov' {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (x : Fin (n+1) → ℝ) (s t : ℝ≥0) :
    cov[fun ω => ∑ i : Fin (n+1), x i * W i s ω, fun ω => ∑ i : Fin (n+1), x i * W i t ω; P]
      = (∑ i, x i ^ 2) * ((min s t : ℝ≥0) : ℝ) := by
  have hm : ∀ (i : ℕ) (u : ℝ≥0), MemLp (W i u) 2 P := W_memLp P W hW
  have hm' : ∀ (i : Fin (n+1)) (u : ℝ≥0), MemLp (fun ω => x i * W i u ω) 2 P :=
    fun i u => (hm i u).const_mul (x i)
  rw [covariance_fun_sum_left (fun i => hm' i s) (comb_memLp P W hW n x t)]
  have hij : ∀ i j : Fin (n+1), cov[fun ω => x i * W i s ω, fun ω => x j * W j t ω; P]
      = if i = j then x i ^ 2 * ((min s t : ℝ≥0) : ℝ) else 0 := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with h
    · subst h; rw [(hW i).toIsPreBrownianReal.covariance_eval]; push_cast; ring
    · have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      have hindij : IndepFun (W i s) (W j t) P := by
        have := hind.indepFun hne
        exact this.comp (measurable_pi_apply s) (measurable_pi_apply t)
      rw [hindij.covariance_eq_zero (hm i s) (hm j t)]; ring
  have : ∀ i : Fin (n+1), cov[fun ω => x i * W i s ω,
      fun ω => ∑ j : Fin (n+1), x j * W j t ω; P] = x i ^ 2 * ((min s t : ℝ≥0) : ℝ) := by
    intro i
    rw [covariance_fun_sum_right (fun j => hm' j t) (hm' i s)]
    simp_rw [hij]; simp
  simp_rw [this]
  rw [← Finset.sum_mul]

lemma cov_sums {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, MemLp (X k) 2 P) (s u : Finset ℕ) (a b : ℕ → ℝ) (p q : ℕ → ℕ) :
    cov[fun ω => ∑ k ∈ s, a k * X (p k) ω, fun ω => ∑ l ∈ u, b l * X (q l) ω; P]
      = ∑ k ∈ s, ∑ l ∈ u, a k * b l * cov[X (p k), X (q l); P] := by
  have hm : ∀ (c : ℝ) k, MemLp (fun ω => c * X k ω) 2 P := fun c k => (hX k).const_mul c
  rw [covariance_fun_sum_left' (fun k _ => hm (a k) (p k))
    (memLp_finsetSum u (fun l _ => hm (b l) (q l)))]
  apply Finset.sum_congr rfl; intro k _
  rw [covariance_fun_sum_right' (fun l _ => hm (b l) (q l)) (hm (a k) (p k))]
  apply Finset.sum_congr rfl; intro l _
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

noncomputable def gridT (M k : ℕ) : ℝ≥0 := (((k:ℝ) + 1) / M).toNNReal

lemma gridT_min (M a b : ℕ) :
    ((min (gridT M a) (gridT M b) : ℝ≥0) : ℝ) = (((min a b : ℕ) : ℝ) + 1) / M := by
  rw [NNReal.coe_min]
  unfold gridT
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (by positivity)
  · rw [min_eq_right h, min_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (by positivity)

lemma cross_zero (m j j' : ℕ) (hjj : j < j') :
    ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
      epsC m l * epsC m l' * (((min (2*m*j + l) (2*m*j' + l') : ℕ) : ℝ) + 1) = 0 := by
  have : ∀ l ∈ Finset.range (2*m), ∀ l' ∈ Finset.range (2*m),
      epsC m l * epsC m l' * (((min (2*m*j + l) (2*m*j' + l') : ℕ) : ℝ) + 1)
      = epsC m l * (((2*m*j + l : ℕ) : ℝ) + 1) * epsC m l' := by
    intro l hl l' _
    have hl := Finset.mem_range.1 hl
    have : 2*m*j + l ≤ 2*m*j' + l' := by
      have : 2*m*j + 2*m ≤ 2*m*j' := by
        have := Nat.mul_le_mul_left (2*m) hjj; rw [Nat.mul_succ] at this; exact this
      omega
    rw [min_eq_left this]; ring
  rw [Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (this l hl))]
  simp_rw [← Finset.mul_sum, eps_sum]; simp

lemma diag_lower (m j : ℕ) :
    (m:ℝ)^3 / 3 ≤ ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
      epsC m l * epsC m l' * (((min (2*m*j + l) (2*m*j + l') : ℕ) : ℝ) + 1) := by
  have : ∀ l ∈ Finset.range (2*m), ∀ l' ∈ Finset.range (2*m),
      epsC m l * epsC m l' * (((min (2*m*j + l) (2*m*j + l') : ℕ) : ℝ) + 1)
      = epsC m l * epsC m l' * ((min l l' : ℕ) : ℝ) +
        epsC m l * (((2*m*j : ℕ) : ℝ) + 1) * epsC m l' := by
    intro l _ l' _
    rw [Nat.add_min_add_left]; push_cast; ring
  rw [Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (this l hl))]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, eps_sum]; simp
  simpa [Nat.cast_min] using T_lower m

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

noncomputable def gW {Ω : Type} (W : ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ) (M : ℕ) (ω : Ω) :
    Fin (n+1) → ℕ → ℝ := fun i k => W i (gridT M k) ω

lemma gauss_vec {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (y : Fin (n+1) → ℝ) (m L : ℕ) :
    HasGaussianLaw (fun ω => fun j : Fin L => Dd (gW W n (2*m*L) ω) m L y j) P := by
  classical
  set M := 2*m*L with hM
  have hGP := comb_gaussianProcess P W hW hind n y
  let I : Finset ℝ≥0 := (Finset.range M).image (gridT M)
  have hI := hGP.hasGaussianLaw I
  let ext : (I → ℝ) →ₗ[ℝ] (ℝ≥0 → ℝ) :=
    { toFun := fun v t => if h : t ∈ I then v ⟨t, h⟩ else 0
      map_add' := by intro a b; ext t; split_ifs <;> simp [*]
      map_smul' := by intro c a; ext t; split_ifs <;> simp [*] }
  let L₀ : (I → ℝ) →ₗ[ℝ] (Fin L → ℝ) :=
    { toFun := fun v j => 1 / (M:ℝ) * ∑ l ∈ Finset.range (2*m), epsC m l * ext v (gridT M (2*m*j + l))
      map_add' := by
        intro a b; ext j; simp only [map_add, Pi.add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        apply Finset.sum_congr rfl; intro l _; ring
      map_smul' := by
        intro c a; ext j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; ring }
  have h := hI.map (LinearMap.toContinuousLinearMap L₀)
  have e : (fun ω => fun j : Fin L => Dd (gW W n M ω) m L y j) =
      (LinearMap.toContinuousLinearMap L₀) ∘
        (fun ω => I.restrict (fun t => ∑ i : Fin (n+1), y i * W i t ω)) := by
    ext ω j
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L₀]
    unfold Dd combG gW
    congr 1
    apply Finset.sum_congr rfl; intro l hl
    have hmem : gridT M (2*m*j + l) ∈ I := by
      apply Finset.mem_image_of_mem
      have hj := j.isLt; have hl := Finset.mem_range.1 hl
      rw [Finset.mem_range, hM]
      calc 2*m*(j:ℕ) + l < 2*m*(j:ℕ) + 2*m := by omega
        _ = 2*m*((j:ℕ)+1) := by ring
        _ ≤ 2*m*L := Nat.mul_le_mul_left _ hj
    simp only [ext, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hmem, Finset.restrict]
  rw [e]; exact h

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma D_cov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (y : Fin (n+1) → ℝ) (m L j j' : ℕ) :
    cov[fun ω => Dd (gW W n (2*m*L) ω) m L y j, fun ω => Dd (gW W n (2*m*L) ω) m L y j'; P]
      = (1 / ((2*m*L : ℕ):ℝ)) * (1 / ((2*m*L : ℕ):ℝ)) * ((∑ i, y i ^ 2) / ((2*m*L : ℕ):ℝ)) *
        ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
          epsC m l * epsC m l' * (((min (2*m*j + l) (2*m*j' + l') : ℕ) : ℝ) + 1) := by
  set M := 2*m*L
  let X : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin (n+1), y i * W i (gridT M k) ω
  have hX : ∀ k, MemLp (X k) 2 P := fun k => comb_memLp P W hW n y _
  have e : ∀ j, (fun ω => Dd (gW W n M ω) m L y j) =
      fun ω => (1 / (M:ℝ)) * ∑ l ∈ Finset.range (2*m), epsC m l * X (2*m*j + l) ω := by
    intro j; rfl
  rw [e j, e j', covariance_const_mul_left, covariance_const_mul_right,
    cov_sums P X hX]
  simp only [X]
  simp_rw [comb_cov' P W hW hind n y, gridT_min]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro l' _
  ring

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma smallball {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ) (y : Fin (n+1) → ℝ)
    (hc : 1/4 ≤ ∑ i, y i ^ 2) (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) :
    P {ω | ∀ j < L, |Dd (gW W n (2*m*L) ω) m L y j| ≤ r} ≤ ENNReal.ofReal (20 * r * L^2) ^ L := by
  classical
  set M := 2*m*L with hM
  set D : Fin L → Ω → ℝ := fun j ω => Dd (gW W n M ω) m L y j with hD
  have hG : HasGaussianLaw (fun ω => (D · ω)) P := gauss_vec P W hW hind n y m L
  have hMpos : (0:ℝ) < M := by simp only [hM]; push_cast; positivity
  have hcov : ∀ j j' : Fin L, cov[D j, D j'; P] =
      (1 / (M:ℝ)) * (1 / (M:ℝ)) * ((∑ i, y i ^ 2) / (M:ℝ)) *
        ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
          epsC m l * epsC m l' * (((min (2*m*(j:ℕ) + l) (2*m*(j':ℕ) + l') : ℕ) : ℝ) + 1) :=
    fun j j' => D_cov P W hW hind n y m L j j'
  have hindD : iIndepFun D P := by
    apply hG.iIndepFun_of_covariance_eq_zero
    intro j j' hjj
    rcases lt_or_gt_of_ne hjj with h | h
    · rw [hcov, cross_zero m j j' h, mul_zero]
    · rw [covariance_comm, hcov, cross_zero m j' j h, mul_zero]
  have hDj : ∀ j, HasGaussianLaw (D j) P := fun j => by
    have := hG.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) j)
    exact this
  have hmean : ∀ j, P[D j] = 0 := by
    intro j
    simp only [hD, Dd, combG, gW]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [integral_const_mul]
      rw [Finset.sum_eq_zero]; · simp
      intro l _
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_zero]; · simp
        intro i _
        rw [integral_const_mul, (hW i).toIsPreBrownianReal.integral_eval, mul_zero]
      · intro i _; exact ((hW i).toIsPreBrownianReal.integrable_eval _).const_mul _
    · intro l _
      exact ((comb_memLp P W hW n y _).integrable one_le_two).const_mul _
  have hvar : ∀ j, 1 / (96 * (L:ℝ)^3) ≤ Var[D j; P] := by
    intro j
    rw [← covariance_self (hDj j).aemeasurable, hcov]
    have hd := diag_lower m j
    set S := ∑ l ∈ Finset.range (2*m), ∑ l' ∈ Finset.range (2*m),
        epsC m l * epsC m l' * (((min (2*m*(j:ℕ) + l) (2*m*(j:ℕ) + l') : ℕ) : ℝ) + 1) with hSdef
    have hMe : (M:ℝ) = 2 * m * L := by simp [hM]
    have hmr : (0:ℝ) < m := by exact_mod_cast hm
    have hLr : (0:ℝ) < L := by exact_mod_cast hL
    calc 1 / (96 * (L:ℝ)^3) = (1/4) / (M:ℝ)^3 * ((m:ℝ)^3/3) := by
          rw [hMe]; field_simp; ring
      _ ≤ (∑ i, y i ^ 2) / (M:ℝ)^3 * ((m:ℝ)^3/3) := by gcongr
      _ ≤ (∑ i, y i ^ 2) / (M:ℝ)^3 * S := by
          apply mul_le_mul_of_nonneg_left hd; positivity
      _ = _ := by ring
  have hone : ∀ j : Fin L, P (D j ⁻¹' Set.Icc (-r) r) ≤ ENNReal.ofReal (20 * r * L^2) := by
    intro j
    have hv := hvar j
    have hvpos : 0 < Var[D j; P] := lt_of_lt_of_le (by positivity) hv
    set v : ℝ≥0 := (Var[D j; P]).toNNReal with hvdef
    have hvne : v ≠ 0 := by
      rw [hvdef]; exact (Real.toNNReal_pos.2 hvpos).ne'
    have hvv : (v:ℝ) = Var[D j; P] := Real.coe_toNNReal _ hvpos.le
    rw [← Measure.map_apply₀ (hDj j).aemeasurable measurableSet_Icc.nullMeasurableSet,
      (hDj j).map_eq_gaussianReal, hmean j]
    refine le_trans (gaussianReal_smallBall v hvne r hr) (ENNReal.ofReal_le_ofReal ?_)
    have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hsq : 1 / (10 * (L:ℝ)^2) ≤ √(2 * Real.pi * v) := by
      rw [Real.le_sqrt (by positivity) (by positivity), hvv]
      have hpi : (3:ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have h1 : (1 / (10 * (L:ℝ)^2))^2 ≤ 6 * (1 / (96 * (L:ℝ)^3)) := by
        rw [div_pow, mul_pow]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hLr 3,
          mul_le_mul_of_nonneg_left hLr (by positivity : (0:ℝ) ≤ (L:ℝ)^3)]
      nlinarith
    have hinv : (√(2 * Real.pi * v))⁻¹ ≤ 10 * (L:ℝ)^2 := by
      have hpos : 0 < 1 / (10 * (L:ℝ)^2) := by positivity
      calc (√(2 * Real.pi * v))⁻¹ ≤ (1 / (10 * (L:ℝ)^2))⁻¹ := inv_anti₀ hpos hsq
        _ = 10 * (L:ℝ)^2 := by simp
    nlinarith
  have hset : {ω | ∀ j < L, |Dd (gW W n M ω) m L y j| ≤ r} =
      ⋂ j ∈ (Finset.univ : Finset (Fin L)), D j ⁻¹' Set.Icc (-r) r := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc,
      Finset.mem_univ, true_imp_iff, hD, ← abs_le]
    constructor
    · intro h j; exact h j j.isLt
    · intro h j hj; exact h ⟨j, hj⟩
  rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hindD) Finset.univ
    (fun _ _ => measurableSet_Icc)]
  calc ∏ j ∈ (Finset.univ : Finset (Fin L)), P (D j ⁻¹' Set.Icc (-r) r)
      ≤ ∏ _j ∈ (Finset.univ : Finset (Fin L)), ENNReal.ofReal (20 * r * L^2) :=
        Finset.prod_le_prod (fun _ _ => bot_le) (fun j _ => hone j)
    _ = _ := by simp

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma W_sq_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P) (i : ℕ) (t : ℝ≥0) :
    ∫ ω, (W i t ω) ^ 2 ∂P = t := by
  have h := (hW i).toIsPreBrownianReal.covariance_eval t t
  unfold covariance at h
  rw [(hW i).toIsPreBrownianReal.integral_eval] at h
  simp only [sub_zero, min_self] at h
  rw [← h]; congr 1; ext ω; ring

lemma markov_S {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P) (n M : ℕ) (hM : 0 < M)
    (K : ℝ) (hK : 0 < K) :
    P {ω | K ≤ Sd (gW W n M ω) M} ≤ ENNReal.ofReal (((n:ℝ) + 1) / K) := by
  set f : Ω → ℝ := fun ω => Sd (gW W n M ω) M with hf
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hsq : ∀ (i : ℕ) (k : ℕ), Integrable (fun ω => (W i (gridT M k) ω) ^ 2) P :=
    fun i k => (W_memLp P W hW i _).integrable_sq
  have hint : Integrable f P := by
    simp only [hf, Sd, gW]
    apply Integrable.const_mul
    apply integrable_finsetSum; intro k _
    apply integrable_finsetSum; intro i _
    exact hsq i k
  have hnn : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall (fun ω => by
    simp only [hf, Sd, Pi.zero_apply]; positivity)
  have hE : ∫ ω, f ω ∂P ≤ (n:ℝ) + 1 := by
    simp only [hf, Sd, gW]
    rw [integral_const_mul, integral_finsetSum]
    · rw [Finset.sum_congr rfl (fun k _ => integral_finsetSum (Finset.univ : Finset (Fin (n+1)))
        (fun i _ => hsq (i:ℕ) k))]
      simp_rw [W_sq_integral P W hW]
      have hle : ∀ k ∈ Finset.range M, ∑ _i : Fin (n+1), ((gridT M k : ℝ≥0) : ℝ) ≤ (n:ℝ) + 1 := by
        intro k hk
        have hk' : (k:ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hk
        have : ((gridT M k : ℝ≥0) : ℝ) ≤ 1 := by
          unfold gridT; rw [Real.coe_toNNReal _ (by positivity), div_le_one hMpos]; exact hk'
        calc ∑ _i : Fin (n+1), ((gridT M k : ℝ≥0) : ℝ) ≤ ∑ _i : Fin (n+1), (1:ℝ) :=
              Finset.sum_le_sum (fun _ _ => this)
          _ = (n:ℝ) + 1 := by simp
      calc 1 / (M:ℝ) * ∑ k ∈ Finset.range M, ∑ _i : Fin (n+1), ((gridT M k : ℝ≥0) : ℝ)
          ≤ 1 / (M:ℝ) * ∑ _k ∈ Finset.range M, ((n:ℝ) + 1) := by
            gcongr with k hk; exact hle k hk
        _ = (n:ℝ) + 1 := by simp; field_simp
    · intro k _
      exact integrable_finsetSum _ (fun i _ => hsq i k)
  have hm := mul_meas_ge_le_integral_of_nonneg hnn hint K
  have hreal : P.real {ω | K ≤ f ω} ≤ ((n:ℝ) + 1) / K := by
    rw [le_div_iff₀ hK]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (by rw [← measureReal_def]; exact hreal)

end OMA.Aux


namespace OMA.Aux
open OMA.S_mo_328550

lemma bad_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (n : ℕ)
    (T : ℕ) (hT : 0 < T) (hNT : (n:ℝ) + 1 ≤ (T:ℝ)^2) (L : ℕ) (hL : 0 < L)
    (K η r : ℝ) (hK : 0 < K) (hη : 0 < η) (hr : 0 ≤ r)
    (hc3 : 4 * η + 2 * (((n:ℝ) + 1) / (4 * (T:ℝ)^2)) * K ≤ r^2) :
    P {ω | leastGramEigenvalue n W ω ≤ η} ≤ ENNReal.ofReal (((n:ℝ) + 1) / K) +
      (((4*T+1)^(n+1) : ℕ) : ENNReal) * ENNReal.ofReal (20 * r * L^2) ^ L := by
  classical
  obtain ⟨Y, hYc, hY4, hYnet⟩ := net_exists (n+1) T hT (by push_cast; exact hNT)
  let F : ℕ → Set Ω := fun m =>
    {ω | K ≤ Sd (gW W n (2*(m+1)*L) ω) (2*(m+1)*L)} ∪
      ⋃ y ∈ Y, {ω | ∀ j < L, |Dd (gW W n (2*(m+1)*L) ω) (m+1) L y j| ≤ r}
  set B := ENNReal.ofReal (((n:ℝ) + 1) / K) +
      (((4*T+1)^(n+1) : ℕ) : ENNReal) * ENNReal.ofReal (20 * r * L^2) ^ L with hB
  have hF : ∀ m, P (F m) ≤ B := by
    intro m
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact markov_S P W hW n _ (by positivity) K hK
    · refine (measure_biUnion_finset_le Y _).trans ?_
      calc ∑ y ∈ Y, P {ω | ∀ j < L, |Dd (gW W n (2*(m+1)*L) ω) (m+1) L y j| ≤ r}
          ≤ ∑ _y ∈ Y, ENNReal.ofReal (20 * r * L^2) ^ L :=
            Finset.sum_le_sum (fun y hy =>
              smallball P W hW hind n y (hY4 y hy) (m+1) L (Nat.succ_pos m) hL r hr)
        _ = (Y.card : ENNReal) * ENNReal.ofReal (20 * r * L^2) ^ L := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
  let G : ℕ → Set Ω := fun m0 => ⋂ m, ⋂ (_ : m0 ≤ m), F m
  have hGmono : Monotone G := by
    intro a b hab ω hω
    simp only [G, Set.mem_iInter] at hω ⊢
    intro m hm; exact hω m (le_trans hab hm)
  have hGle : ∀ m0, P (G m0) ≤ B := fun m0 =>
    (measure_mono (Set.iInter₂_subset m0 le_rfl)).trans (hF m0)
  have hC : ∀ᵐ ω ∂P, ∀ i : Fin (n+1), Continuous (fun t => W i t ω) :=
    ae_all_iff.2 (fun i => (hW i).cont)
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | leastGramEigenvalue n W ω ≤ η} → ω ∈ ⋃ m0, G m0 := by
    filter_upwards [hC] with ω hω hlam
    change leastGramEigenvalue n W ω ≤ η at hlam
    have : ∃ x : Fin (n+1) → ℝ, ∑ i, x i ^ 2 = 1 ∧
        ∫ t in (0:ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2 < 2 * η := by
      by_contra hcon
      push_neg at hcon
      have := (le_leastGram_iff n W ω (2*η)).2 hcon
      linarith
    obtain ⟨x, hx, hQ⟩ := this
    have hc : ∀ i : Fin (n+1), Continuous fun t : ℝ => W i t.toNNReal ω :=
      fun i => (hω i).comp continuous_real_toNNReal
    set g : ℝ → ℝ := fun t => (∑ i, x i * W i.val t.toNNReal ω) ^ 2 with hgdef
    have hg : Continuous g :=
      (continuous_finset_sum _ (fun i _ => continuous_const.mul (hc i))).pow 2
    have hR := riemann_tendsto g hg
    have hMt : Tendsto (fun m : ℕ => 2*(m+1)*L) atTop atTop := by
      apply Filter.tendsto_atTop_mono (f := fun m : ℕ => m)
      · intro m; nlinarith
      · exact Filter.tendsto_id
    have hev := (hR.comp hMt).eventually_lt_const hQ
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 hev
    refine Set.mem_iUnion.2 ⟨m0, ?_⟩
    simp only [G, Set.mem_iInter]
    intro m hm
    have hQd : Qd (gW W n (2*(m+1)*L) ω) (2*(m+1)*L) x < 2 * η := hm0 m hm
    by_cases hS : K ≤ Sd (gW W n (2*(m+1)*L) ω) (2*(m+1)*L)
    · exact Or.inl hS
    · push_neg at hS
      obtain ⟨y, hy, hxy⟩ := hYnet x hx
      refine Or.inr (Set.mem_biUnion hy ?_)
      intro j hj
      have hD := Dd_main (gW W n (2*(m+1)*L) ω) (m+1) L (Nat.succ_pos m) hL x y j hj
      have hSnn : 0 ≤ Sd (gW W n (2*(m+1)*L) ω) (2*(m+1)*L) := by
        unfold Sd; positivity
      have hxy' : ∑ i, (x i - y i) ^ 2 ≤ ((n:ℝ) + 1) / (4 * (T:ℝ)^2) := by
        have := hxy; push_cast at this; exact this
      have h2 : (∑ i, (x i - y i) ^ 2) * Sd (gW W n (2*(m+1)*L) ω) (2*(m+1)*L) ≤
          ((n:ℝ) + 1) / (4 * (T:ℝ)^2) * K :=
        mul_le_mul hxy' hS.le hSnn (by positivity)
      apply abs_le_of_sq_le_sq _ hr
      nlinarith
  calc P {ω | leastGramEigenvalue n W ω ≤ η} ≤ P (⋃ m0, G m0) := measure_mono_ae hsub
    _ ≤ B := le_of_tendsto' (tendsto_measure_iUnion_atTop hGmono) hGle

end OMA.Aux

namespace OMA.Aux

lemma arith (N : ℕ) (hx : (200:ℝ) ≤ N) :
    ((4 * (N:ℝ)^10 + 1) ^ N) * (20 * (1 / (N:ℝ)^8) * (2 * (N:ℝ))^2) ^ (2*N)
      ≤ 32000 / (N:ℝ)^2 := by
  have hx0 : (0:ℝ) < N := by linarith
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hx
  have h1 : 4 * (N:ℝ)^10 + 1 ≤ 5 * (N:ℝ)^10 := by
    have : (1:ℝ) ≤ (N:ℝ)^10 := one_le_pow₀ (by linarith)
    linarith
  have h2 : (20 * (1 / (N:ℝ)^8) * (2 * (N:ℝ))^2) ^ (2*N) = (6400 / (N:ℝ)^12) ^ N := by
    rw [pow_mul]; congr 1; field_simp; ring
  rw [h2]
  calc (4 * (N:ℝ)^10 + 1) ^ N * (6400 / (N:ℝ)^12) ^ N
      ≤ (5 * (N:ℝ)^10) ^ N * (6400 / (N:ℝ)^12) ^ N := by
        gcongr
    _ = (32000 / (N:ℝ)^2) ^ N := by
        rw [← mul_pow]; congr 1; field_simp; ring
    _ ≤ 32000 / (N:ℝ)^2 := by
        apply pow_le_of_le_one (by positivity) _ hN0
        rw [div_le_one (by positivity)]; nlinarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_328550.main := by
  refine ⟨17, by norm_num, ?_⟩
  intro Ω _ P _ W hW hind ε hε
  apply OMA.Aux.tendsto_one_of_compl
  have key : ∀ n : ℕ, max (4 * ε + 1) 200 ≤ ((n+1 : ℕ) : ℝ) →
      (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ (17:ℝ) * OMA.S_mo_328550.leastGramEigenvalue n W ω}ᶜ).toReal
        ≤ 1 / ((n+1 : ℕ) : ℝ) + 32000 / ((n+1 : ℕ) : ℝ)^2 := by
    intro n hn
    set N : ℕ := n + 1 with hNdef
    have hN200 : (200:ℝ) ≤ N := le_trans (le_max_right _ _) hn
    have hNe : 4 * ε + 1 ≤ (N:ℝ) := le_trans (le_max_left _ _) hn
    have hN0 : (0:ℝ) < N := by linarith
    have hrp : ((N:ℝ)) ^ (17:ℝ) = (N:ℝ)^(17:ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    have hset : {ω | ε < (N:ℝ) ^ (17:ℝ) * OMA.S_mo_328550.leastGramEigenvalue n W ω}ᶜ =
        {ω | OMA.S_mo_328550.leastGramEigenvalue n W ω ≤ ε / (N:ℝ)^17} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt, hrp]
      rw [le_div_iff₀ (by positivity), mul_comm]
    rw [hset]
    have hNT : (n:ℝ) + 1 ≤ ((N^10 : ℕ) : ℝ)^2 := by
      have h1 : (N:ℝ) ≤ (N:ℝ)^20 := by
        calc (N:ℝ) = (N:ℝ)^1 := (pow_one _).symm
          _ ≤ (N:ℝ)^20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : (n:ℝ) + 1 = N := by rw [hNdef]; push_cast; ring
      rw [h2]; push_cast; rw [← pow_mul]; exact h1
    have hb := OMA.Aux.bad_bound P W hW hind n (N^10) (by positivity)
      hNT (2*N) (by omega)
      ((N:ℝ)^2) (ε / (N:ℝ)^17) (1 / (N:ℝ)^8) (by positivity) (by positivity) (by positivity)
      (by
        have h2 : (n:ℝ) + 1 = N := by rw [hNdef]; push_cast; ring
        rw [h2]; push_cast
        have e1 : 2 * ((N:ℝ) / (4 * ((N:ℝ)^10)^2)) * (N:ℝ)^2 = 1 / (2 * (N:ℝ)^17) := by
          field_simp <;> ring
        have e2 : (1 / (N:ℝ)^8)^2 = (N:ℝ) / (N:ℝ)^17 := by
          field_simp <;> ring
        rw [e1, e2]
        rw [show 4 * (ε / (N:ℝ)^17) + 1 / (2 * (N:ℝ)^17) = (4 * ε + 1/2) / (N:ℝ)^17 by
          field_simp <;> ring]
        gcongr; linarith)
    have hA := OMA.Aux.arith N hN200
    have hpos1 : 0 ≤ 20 * (1 / (N:ℝ)^8) * ((2*N : ℕ):ℝ)^2 := by positivity
    have hcast : ((((4 * N^10 + 1)^N : ℕ) : ENNReal)) = ENNReal.ofReal ((4 * (N:ℝ)^10 + 1) ^ N) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [hcast, ← ENNReal.ofReal_pow hpos1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hb
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at hb'
    refine hb'.trans ?_
    have e3 : (N:ℝ) / (N:ℝ)^2 = 1 / N := by field_simp
    have h2 : (n:ℝ) + 1 = N := by rw [hNdef]; push_cast; ring
    have hc2 : (((2 * N : ℕ)) : ℝ) = 2 * (N:ℝ) := by push_cast; ring
    rw [h2, e3, hc2]
    linarith
  have hlim : Tendsto (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ) + 32000 / ((n+1 : ℕ) : ℝ)^2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have a1 := h1.inv_tendsto_atTop
    have a2 := ((Filter.tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h1).inv_tendsto_atTop
    have := a1.add (a2.const_mul 32000)
    simpa [div_eq_mul_inv] using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall (fun n => ENNReal.toReal_nonneg)
  · have h1 : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    filter_upwards [h1.eventually_ge_atTop (max (4 * ε + 1) 200)] with n hn
    exact key n hn
