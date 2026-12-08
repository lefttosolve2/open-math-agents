import OMAStatements.S_mo_401716

open Filter
open scoped Topology

namespace OMA.S_mo_401716

abbrev Op := ell1 →L[ℝ] ell1

noncomputable def unitVec (n : ℕ) : ell1 := lp.single 1 n (1 : ℝ)

@[simp] lemma norm_unitVec (n : ℕ) : ‖unitVec n‖ = 1 := by
  simp [unitVec]

noncomputable def total : ell1 →L[ℝ] ℝ := lp.tsumCLM ℝ ℕ ℝ

lemma total_bound (x : ell1) : ‖total x‖ ≤ ‖x‖ := by
  simpa [total] using lp.norm_tsum_le x

@[simp] lemma total_unitVec (n : ℕ) : total (unitVec n) = 1 := by
  simp [total, unitVec, lp.single_apply]

noncomputable def coord (n : ℕ) : ell1 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n

@[simp] lemma coord_apply (n : ℕ) (x : ell1) : coord n x = x n := rfl

noncomputable def flipCoord (n : ℕ) : Op :=
  ContinuousLinearMap.id ℝ ell1 - (2 • coord n).smulRight (unitVec n)

lemma flip_apply (n : ℕ) (x : ell1) : flipCoord n x = x - (2 * x n) • unitVec n := by
  simp [flipCoord, two_mul, two_smul]

lemma flip_norm (n : ℕ) (x : ell1) : ‖flipCoord n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono one_ne_zero
  intro j
  rw [flip_apply, lp.coeFn_sub, lp.coeFn_smul]
  by_cases h : j = n
  · subst j
    have he : unitVec n n = 1 := lp.single_apply_self _ _ _
    simp only [Pi.sub_apply, Pi.smul_apply, he, smul_eq_mul, mul_one]
    rw [show x n - 2 * x n = -x n by ring, norm_neg]
  · have he : unitVec n j = 0 := lp.single_apply_ne _ _ _ h
    simp [he]

noncomputable def sample (b : Bool) (n : ℕ) : Op →L[ℝ] ℝ :=
  (total.comp (if b then flipCoord (n+1) else ContinuousLinearMap.id ℝ ell1)).comp
    (ContinuousLinearMap.apply ℝ ell1 (unitVec (n+1)))

lemma sample_bound (b : Bool) (n : ℕ) (T : Op) : ‖sample b n T‖ ≤ ‖T‖ := by
  have hT : ‖T (unitVec (n+1))‖ ≤ ‖T‖ := by simpa using T.le_opNorm (unitVec (n+1))
  cases b
  · exact (total_bound _).trans hT
  · exact (total_bound _).trans ((flip_norm _ _).trans hT)

lemma sample_diff (n : ℕ) (T : Op) :
    sample true n T = sample false n T - 2 * (T (unitVec (n+1))) (n+1) := by
  change total (flipCoord (n+1) (T (unitVec (n+1)))) = _
  rw [flip_apply, map_sub, map_smul, total_unitVec, smul_eq_mul, mul_one]
  rfl

noncomputable def freeU : Ultrafilter ℕ := Ultrafilter.of atTop

lemma freeU_le : (freeU : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

lemma compact_limit {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) (f : ℕ → E) (hf : ∀ n, f n ∈ s) :
    ∃ x, Tendsto f (freeU : Filter ℕ) (𝓝 x) := by
  have hm : s ∈ freeU.map f := Ultrafilter.mem_map.mpr (Eventually.of_forall hf)
  obtain ⟨x, _, hx⟩ := hs.ultrafilter_le_nhds' (freeU.map f) hm
  exact ⟨x, hx⟩

lemma compact_diag (T : Op) (hT : IsCompactOperator T) :
    Tendsto (fun n : ℕ => T (unitVec (n+1)) (n+1)) (freeU : Filter ℕ) (𝓝 0) := by
  let v : ℕ → ell1 := fun n => T (unitVec (n+1))
  have hc := hT.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  obtain ⟨x, hx⟩ := compact_limit hc v (fun n => subset_closure ⟨unitVec (n+1), by simp [Metric.mem_closedBall, dist_zero_right], rfl⟩)
  have hxs : Summable (fun j : ℕ => x j) := (lp.memℓp x).summable_of_one
  have hx0 : Tendsto (fun n : ℕ => x (n+1)) (freeU : Filter ℕ) (𝓝 0) :=
    (hxs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).mono_left freeU_le
  have hdiff : Tendsto (fun n : ℕ => (v n - x) (n+1)) (freeU : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => ‖v n - x‖)
    · exact Eventually.of_forall (fun n => lp.norm_apply_le_norm one_ne_zero _ _)
    · have hconst : Tendsto (fun _ : ℕ => x) (freeU : Filter ℕ) (𝓝 x) := tendsto_const_nhds
      simpa using (hx.sub hconst).norm
  simpa [v, lp.coeFn_sub] using hdiff.add hx0

noncomputable def sampleLim (b : Bool) (T : Op) : ℝ :=
  (freeU : Filter ℕ).limUnder (fun n => sample b n T)

lemma tendsto_sampleLim (b : Bool) (T : Op) :
    Tendsto (fun n => sample b n T) (freeU : Filter ℕ) (𝓝 (sampleLim b T)) := by
  apply tendsto_nhds_limUnder
  apply compact_limit (isCompact_closedBall (0 : ℝ) ‖T‖)
  intro n
  simpa [Metric.mem_closedBall, dist_zero_right] using sample_bound b n T

noncomputable def limitFunctional (b : Bool) : StrongDual ℝ Op :=
  LinearMap.mkContinuous
    { toFun := sampleLim b
      map_add' := by
        intro T S
        apply tendsto_nhds_unique (tendsto_sampleLim b (T + S))
        simpa only [map_add] using (tendsto_sampleLim b T).add (tendsto_sampleLim b S)
      map_smul' := by
        intro c T
        apply tendsto_nhds_unique (tendsto_sampleLim b (c • T))
        simpa only [map_smul, RingHom.id_apply] using (tendsto_sampleLim b T).const_smul c }
    1 (by
      intro T
      change ‖sampleLim b T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact le_of_tendsto (tendsto_sampleLim b T).norm (Eventually.of_forall (fun n => sample_bound b n T)))

lemma limitFunctional_le (b : Bool) : ‖limitFunctional b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  change ‖sampleLim b T‖ ≤ 1 * ‖T‖
  rw [one_mul]
  exact le_of_tendsto (tendsto_sampleLim b T).norm (Eventually.of_forall (fun n => sample_bound b n T))

lemma limitFunctional_eq (T : Op) (hT : IsCompactOperator T) :
    limitFunctional true T = limitFunctional false T := by
  change sampleLim true T = sampleLim false T
  apply tendsto_nhds_unique (tendsto_sampleLim true T)
  simpa only [sample_diff, mul_zero, sub_zero] using
    (tendsto_sampleLim false T).sub ((compact_diag T hT).const_mul (2 : ℝ))

noncomputable def rankOp : Op := total.smulRight (unitVec 0)

lemma rankOp_compact : IsCompactOperator rankOp := by
  let L : ℝ →L[ℝ] ell1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitVec 0)
  have hL : IsCompactOperator L := isCompactOperator_of_locallyCompactSpace_rng L
  exact hL.comp_clm total

lemma rankOp_le : ‖rankOp‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa [rankOp, norm_smul] using total_bound x

lemma limitFunctional_rank : limitFunctional false rankOp = 1 := by
  change sampleLim false rankOp = 1
  apply tendsto_nhds_unique (tendsto_sampleLim false rankOp)
  have hs (n : ℕ) : sample false n rankOp = 1 := by
    change total (rankOp (unitVec (n+1))) = 1
    simp [rankOp]
  simp only [hs]
  exact tendsto_const_nhds

lemma limitFunctional_ne : limitFunctional true ≠ limitFunctional false := by
  let I : Op := ContinuousLinearMap.id ℝ ell1
  have hs (n : ℕ) : sample false n I = 1 := total_unitVec _
  have ht (n : ℕ) : sample true n I = -1 := by
    rw [sample_diff, hs]
    change 1 - 2 * unitVec (n+1) (n+1) = -1
    norm_num [unitVec, lp.single_apply_self]
  have hf : limitFunctional false I = 1 := by
    apply tendsto_nhds_unique (tendsto_sampleLim false I)
    simpa only [hs] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) (freeU : Filter ℕ) (𝓝 1))
  have hg : limitFunctional true I = -1 := by
    apply tendsto_nhds_unique (tendsto_sampleLim true I)
    simpa only [ht] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) (freeU : Filter ℕ) (𝓝 (-1)))
  intro h
  rw [h, hf] at hg
  norm_num at hg

lemma reject_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (K : Y) (hK : ‖K‖ ≤ 1)
    (f g : StrongDual ℝ X) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hfK : f (K : X) = 1) (hfg : ∀ T : Y, g (T : X) = f (T : X))
    (hne : g ≠ f) : ¬ IsWeakHahnBanachSmooth Y := by
  intro hs
  let y : StrongDual ℝ Y := f.comp Y.subtypeL
  have hy : ‖y‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖f (T : X)‖ ≤ 1 * ‖(T : X)‖
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have hyK : y K = 1 := hfK
  have hprod := y.le_opNorm K
  rw [hyK, norm_one] at hprod
  have hKn : ‖K‖ = 1 := le_antisymm hK (hprod.trans (by simpa using mul_le_mul_of_nonneg_right hy (norm_nonneg K)))
  have hyn : ‖y‖ = 1 := le_antisymm hy (by simpa [hKn] using hprod)
  obtain ⟨F, _, huniq⟩ := hs y ⟨K, hKn, by rw [hyK, hyn, norm_one]⟩
  have hnorm (a : StrongDual ℝ X) (ha : ‖a‖ ≤ 1) (haK : a (K : X) = 1) : ‖a‖ = ‖y‖ := by
    rw [hyn]
    apply le_antisymm ha
    have hh := a.le_opNorm (K : X)
    rw [haK, norm_one, show ‖(K : X)‖ = 1 from hKn, mul_one] at hh
    exact hh
  have heF := huniq f ⟨fun _ => rfl, hnorm f hf hfK⟩
  have heG := huniq g ⟨hfg, hnorm g hg ((hfg K).trans hfK)⟩
  exact hne (heG.trans heF.symm)

end OMA.S_mo_401716

open OMA.S_mo_401716

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401716.main) := by
  exact reject_smooth compactOpsEll1 ⟨rankOp, rankOp_compact⟩ rankOp_le
    (limitFunctional false) (limitFunctional true) (limitFunctional_le false)
    (limitFunctional_le true) limitFunctional_rank
    (fun T => limitFunctional_eq T T.property) limitFunctional_ne
