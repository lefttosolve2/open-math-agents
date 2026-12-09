import OMAStatements.S_arxiv_2208_09404
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology

namespace Arxiv220809404Proof

open OMA.S_arxiv_2208_09404

private abbrev smoothTop : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec3 (a b c : ℝ) : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
private noncomputable def vec2 (a b : ℝ) : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma vec3_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl
private lemma vec2_0 (a b : ℝ) : vec2 a b 0 = a := rfl
private lemma vec2_1 (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma smoothTop_ne_zero : smoothTop ≠ 0 := by simp [smoothTop]

private lemma contDiff_fderiv_top {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ smoothTop f) :
    ContDiff ℝ smoothTop (fderiv ℝ f) :=
  hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp [smoothTop])

private lemma contDiff_deriv_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ smoothTop f) :
    ContDiff ℝ smoothTop (deriv f) :=
  (ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff.comp (contDiff_fderiv_top hf)

private lemma hdProd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t :=
by simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private noncomputable def form1ToCLMGen (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦
        LinearMap.mkContinuous
          { toFun := fun v ↦ A ![v]
            map_add' := fun u w ↦ by
              have h := A.map_update_add ![u] 0 u w
              have h0 : Function.update ![u] 0 (u + w) = ![u + w] :=
                funext fun i ↦ by fin_cases i; rfl
              have h1 : Function.update ![u] 0 u = ![u] := funext fun i ↦ by fin_cases i; rfl
              have h2 : Function.update ![u] 0 w = ![w] := funext fun i ↦ by fin_cases i; rfl
              rwa [h0, h1, h2] at h
            map_smul' := fun c u ↦ by
              have h := A.map_update_smul ![u] 0 c u
              have h0 : Function.update ![u] 0 (c • u) = ![c • u] :=
                funext fun i ↦ by fin_cases i; rfl
              have h1 : Function.update ![u] 0 u = ![u] := funext fun i ↦ by fin_cases i; rfl
              rw [h0, h1] at h; simpa using h }
          ‖A‖ (fun v ↦ by simpa [Fin.prod_univ_one] using A.le_opNorm ![v])
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ by
        simpa [Fin.prod_univ_one] using A.le_opNorm ![v])

private noncomputable def form1ToCLM (n : ℕ) :
    (AmbientSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (AmbientSpace n →L[ℝ] ℝ) :=
  form1ToCLMGen (AmbientSpace n)

private noncomputable def form2Apply1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (u : V) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ A ![u, w]
      map_add' := fun w₁ w₂ ↦ by
        have h := A.map_update_add ![u, w₁] 1 w₁ w₂
        have h0 : Function.update ![u, w₁] 1 (w₁ + w₂) = ![u, w₁ + w₂] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h1 : Function.update ![u, w₁] 1 w₁ = ![u, w₁] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h2 : Function.update ![u, w₁] 1 w₂ = ![u, w₂] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rwa [h0, h1, h2] at h
      map_smul' := fun c w ↦ by
        have h := A.map_update_smul ![u, w] 1 c w
        have h0 : Function.update ![u, w] 1 (c • w) = ![u, c • w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h1 : Function.update ![u, w] 1 w = ![u, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [h0, h1] at h; simpa using h }
    (‖A‖ * ‖u‖) (fun w ↦ by simpa [Fin.prod_univ_two, mul_assoc] using A.le_opNorm ![u, w])

private noncomputable def form2Apply0 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := form2Apply1 A
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun w ↦ by
        change A ![u₁ + u₂, w] = A ![u₁, w] + A ![u₂, w]
        have h := A.map_update_add ![u₁, w] 0 u₁ u₂
        have h0 : Function.update ![u₁, w] 0 (u₁ + u₂) = ![u₁ + u₂, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h1 : Function.update ![u₁, w] 0 u₁ = ![u₁, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h2 : Function.update ![u₁, w] 0 u₂ = ![u₂, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rwa [h0, h1, h2] at h
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun w ↦ by
        change A ![c • u, w] = c * A ![u, w]
        have h := A.map_update_smul ![u, w] 0 c u
        have h0 : Function.update ![u, w] 0 (c • u) = ![c • u, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have h1 : Function.update ![u, w] 0 u = ![u, w] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [h0, h1] at h; simpa using h }
    ‖A‖ (fun u ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg A) (norm_nonneg u)) fun w ↦ by
        simpa [form2Apply1, Fin.prod_univ_two, mul_assoc] using A.le_opNorm ![u, w])

private noncomputable def form2LinearGen (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) where
  toFun A := form2Apply0 A
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

private lemma form2Apply0_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) : ‖form2Apply0 A‖ ≤ 1 * ‖A‖ := by
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound (form2Apply0 A) (norm_nonneg A) fun u ↦
    ContinuousLinearMap.opNorm_le_bound (form2Apply1 A u)
      (mul_nonneg (norm_nonneg A) (norm_nonneg u)) fun w ↦ by
        simpa [form2Apply1, Fin.prod_univ_two, mul_assoc] using A.le_opNorm ![u, w]

private noncomputable def form2ToBilinGen (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  { toLinearMap := form2LinearGen V
    cont := AddMonoidHomClass.continuous_of_bound (form2LinearGen V) 1 form2Apply0_norm_le }

private noncomputable def form2ToBilin (n : ℕ) :
    (AmbientSpace n [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (AmbientSpace n →L[ℝ] AmbientSpace n →L[ℝ] ℝ) :=
  form2ToBilinGen (AmbientSpace n)

private lemma form2ToBilin_apply {n : ℕ} (A : AmbientSpace n [⋀^Fin 2]→L[ℝ] ℝ)
    (u w : AmbientSpace n) : form2ToBilin n A u w = A ![u, w] := rfl

private lemma form1_zero {n : ℕ} (A : AmbientSpace n [⋀^Fin 1]→L[ℝ] ℝ) : A ![0] = 0 :=
  map_zero (form1ToCLM n A)

private lemma form2_zero_right {n : ℕ} (A : AmbientSpace n [⋀^Fin 2]→L[ℝ] ℝ)
    (v : AmbientSpace n) : A ![v, 0] = 0 :=
  map_zero (form2ToBilin n A v)

private lemma form2_zero_left {n : ℕ} (A : AmbientSpace n [⋀^Fin 2]→L[ℝ] ℝ)
    (v : AmbientSpace n) : A ![0, v] = 0 := by
  change (form2ToBilin n A 0) v = 0; simp

private lemma contDiff_clm_apply_pair {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E → (F →L[ℝ] G) × F} (hp : ContDiff ℝ smoothTop p) :
    ContDiff ℝ smoothTop (fun x ↦ (p x).1 (p x).2) :=
  (contDiff_fst.comp hp).clm_apply (contDiff_snd.comp hp)

private lemma continuous_clm_apply_pair {E F G : Type*}
    [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E → (F →L[ℝ] G) × F} (hp : Continuous p) :
    Continuous (fun x ↦ (p x).1 (p x).2) :=
  (continuous_fst.comp hp).clm_apply (continuous_snd.comp hp)

private lemma contDiff_update_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {w : E → Fin m → ℝ} {s : E → ℝ} (k : Fin m)
    (hw : ContDiff ℝ smoothTop w) (hs : ContDiff ℝ smoothTop s) :
    ContDiff ℝ smoothTop (fun x ↦ Function.update (w x) k (s x)) := by
  refine contDiff_pi.mpr fun l ↦ ?_
  by_cases hlk : l = k
  · subst hlk
    have h : (fun x ↦ Function.update (w x) l (s x) l) = s := funext fun _ ↦ by simp
    rwa [h]
  · have h : (fun x ↦ Function.update (w x) k (s x) l) = fun x ↦ w x l :=
      funext fun _ ↦ by simp [hlk]
    rw [h]; exact (contDiff_apply ℝ ℝ l).comp hw

private lemma hasDerivAt_pi_iff {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  have hf : HasFDerivAt f (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) t :=
    hasFDerivAt_pi'.mpr fun i ↦ (h i).hasFDerivAt
  simpa using hf.hasDerivAt

private lemma contDiff_vec3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {f g h : E → ℝ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (hh : ContDiff ℝ r h) :
    ContDiff ℝ r (fun x ↦ vec3 (f x) (g x) (h x)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma contDiff_vec2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {f g : E → ℝ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun x ↦ vec2 (f x) (g x)) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma contDiff_coord3 (i : Fin 3) :
    ContDiff ℝ smoothTop (fun p : E3 ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_coord2 (i : Fin 2) :
    ContDiff ℝ smoothTop (fun z : E2 ↦ z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ vec3 (f s) (g s) (h s)) (vec3 f' g' h') t :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi_iff fun i ↦ by fin_cases i <;> assumption)

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi_iff fun i ↦ by fin_cases i <;> assumption)

private lemma norm_sq_vec3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_three]

private lemma norm_sq_vec2 (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two]

private lemma inner_vec3 (p q : E3) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma inner_vec2 (z w : E2) :
    inner ℝ z w = z 0 * w 0 + z 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-! ### Section 1: Parametric interval integrals, Fubini, and pullback exterior derivatives -/

private lemma continuousOn_param_intervalIntegral {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E × ℝ → F}
    (hf : ContinuousOn f (s ×ˢ univ)) (a b : ℝ) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f (x, t)) s := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  have hcb : Metric.closedBall x₀ (δ / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hK : IsCompact (Metric.closedBall x₀ (δ / 2) ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ (δ / 2)).prod isCompact_uIcc
  have hfK : ContinuousOn f (Metric.closedBall x₀ (δ / 2) ×ˢ uIcc a b) :=
    hf.mono (prod_mono hcb (subset_univ _))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfK
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hδ)] with x hx
    exact (hf.comp_continuous (Continuous.prodMk_right x)
      fun t ↦ ⟨hcb hx, trivial⟩).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hδ)] with x hx
    exact Eventually.of_forall fun t ht ↦ hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ ↦
      (hf.continuousAt ((hs.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩)).comp
        (Continuous.prodMk_left t).continuousAt

private lemma hasFDerivAt_param_intervalIntegral {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ (1 : ℕ) f (s ×ˢ univ)) (a b : ℝ) {x₀ : E} (hx₀ : x₀ ∈ s) :
    HasFDerivAt (fun x ↦ ∫ t in a..b, f (x, t))
      (∫ t in a..b, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  have hcb : Metric.closedBall x₀ (δ / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  let inlL : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  let f' : E → ℝ → E →L[ℝ] F := fun x t ↦ inlL (fderiv ℝ f (x, t))
  have hf_cont : ContinuousOn f (s ×ˢ univ) := hf.continuousOn
  have hf'_cont : ContinuousOn (fun p : E × ℝ ↦ f' p.1 p.2) (s ×ˢ univ) :=
    inlL.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl)
  have hK : IsCompact (Metric.closedBall x₀ (δ / 2) ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ (δ / 2)).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf'_cont.mono (prod_mono hcb (subset_univ _)))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume) (F := fun x t ↦ f (x, t)) (F' := f') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds x₀ (half_pos hδ)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hδ)] with x hx
    exact (hf_cont.comp_continuous (Continuous.prodMk_right x)
      fun t ↦ ⟨hcb hx, trivial⟩).aestronglyMeasurable
  · exact (hf_cont.comp_continuous (Continuous.prodMk_right x₀)
      fun t ↦ ⟨hx₀, trivial⟩).intervalIntegrable a b
  · exact (hf'_cont.comp_continuous (Continuous.prodMk_right x₀)
      fun t ↦ ⟨hx₀, trivial⟩).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx ↦ hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ x hx ↦
      ((hf.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hcb hx, trivial⟩)).differentiableAt
        one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

private lemma contDiffOn_param_intervalIntegral_nat {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {s : Set E} (_ : IsOpen s) {f : E × ℝ → F}
      (_ : ContDiffOn ℝ k f (s ×ˢ univ)) (a b : ℝ),
      ContDiffOn ℝ k (fun x ↦ ∫ t in a..b, f (x, t)) s
  | 0, _, _, _, _, _, hs, _, hf, a, b =>
      contDiffOn_zero.mpr (continuousOn_param_intervalIntegral hs hf.continuousOn a b)
  | k + 1, F, _, _, _, s, hs, f, hf, a, b => by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hs]
      have hf1 : ContDiffOn ℝ (1 : ℕ) f (s ×ˢ univ) :=
        hf.of_le (by exact_mod_cast Nat.le_add_left 1 k)
      refine ⟨fun x hx ↦ (hasFDerivAt_param_intervalIntegral hs hf1 a b hx).differentiableAt
        |>.differentiableWithinAt, by simp, ?_⟩
      let inlL : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
      have hfd : ContDiffOn ℝ k (fun p : E × ℝ ↦ inlL (fderiv ℝ f p)) (s ×ˢ univ) :=
        inlL.contDiff.comp_contDiffOn
          (hf.fderiv_of_isOpen (hs.prod isOpen_univ) (by exact_mod_cast le_rfl))
      have hih := contDiffOn_param_intervalIntegral_nat k hs hfd a b
      refine hih.congr fun x hx ↦
        (hasFDerivAt_param_intervalIntegral hs hf1 a b hx).fderiv

private lemma contDiffOn_param_intervalIntegral {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ smoothTop f (s ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ smoothTop (fun x ↦ ∫ t in a..b, f (x, t)) s :=
  contDiffOn_infty.mpr fun k ↦
    contDiffOn_param_intervalIntegral_nat k hs (hf.of_le (WithTop.coe_le_coe.mpr le_top)) a b

private lemma contDiff_param_intervalIntegral {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} (hf : ContDiff ℝ smoothTop f) (a b : ℝ) :
    ContDiff ℝ smoothTop (fun x ↦ ∫ t in a..b, f (x, t)) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_param_intervalIntegral isOpen_univ
    (by simpa using hf.contDiffOn) a b

private lemma contDiff_var_intervalIntegral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ smoothTop f)
    {u : E → ℝ} (hu : ContDiff ℝ smoothTop u) :
    ContDiff ℝ smoothTop (fun x ↦ ∫ t in (0 : ℝ)..(u x), f (x, t)) := by
  have heq : (fun x ↦ ∫ t in (0 : ℝ)..(u x), f (x, t)) =
      fun x ↦ u x * ∫ s in (0 : ℝ)..1, f (x, s * u x) := by
    ext x
    rcases eq_or_ne (u x) 0 with h0 | h0
    · simp [h0]
    · have hsub := intervalIntegral.integral_comp_mul_right (fun t ↦ f (x, t)) h0 (a := 0) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hsub
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [heq]
  have hcomp : ContDiff ℝ smoothTop (fun p : E × ℝ ↦ f (p.1, p.2 * u p.1)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.mul (hu.comp contDiff_fst)))
  exact hu.mul (contDiff_param_intervalIntegral hcomp 0 1)

private lemma one_le_smoothTop : (1 : WithTop ℕ∞) ≤ smoothTop :=
  WithTop.coe_le_coe.mpr le_top

private lemma two_le_smoothTop : (2 : WithTop ℕ∞) ≤ smoothTop :=
  WithTop.coe_le_coe.mpr le_top

private lemma hasDerivAt_param_intervalIntegral {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ smoothTop (Function.uncurry f)) (a b x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in a..b, f x t)
      (∫ t in a..b, deriv (fun x ↦ f x t) x₀) x₀ := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (Function.uncurry f) (univ ×ˢ univ) :=
    (hf.of_le one_le_smoothTop).contDiffOn
  have hfd := (hasFDerivAt_param_intervalIntegral isOpen_univ h1 a b (mem_univ x₀)).hasDerivAt
  have happ : (∫ t in a..b,
      (fderiv ℝ (Function.uncurry f) (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
      ∫ t in a..b,
        ((fderiv ℝ (Function.uncurry f) (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 := by
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    have hint : IntervalIntegrable (fun t ↦
        (fderiv ℝ (Function.uncurry f) (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
        volume a b := by
      let inlL : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
      exact (inlL.continuous.comp
        ((hf.continuous_fderiv smoothTop_ne_zero).comp
          (Continuous.prodMk_right x₀))).intervalIntegrable a b
    exact (ev1.intervalIntegral_comp_comm hint).symm
  rw [happ] at hfd
  have hpt : ∀ t, ((fderiv ℝ (Function.uncurry f) (x₀, t)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = deriv (fun x ↦ f x t) x₀ := fun t ↦ by
    have hd1 : HasDerivAt (fun x ↦ f x t)
        (fderiv ℝ (Function.uncurry f) (x₀, t) (1, 0)) x₀ :=
      by
        have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x₀, t))
            (x₀, t) := (hf.differentiable smoothTop_ne_zero (x₀, t)).hasFDerivAt
        exact h1.comp_hasDerivAt x₀ (hdProd (hasDerivAt_id' x₀) (hasDerivAt_const x₀ t))
    exact hd1.deriv.symm
  have hint_eq : (∫ t in a..b, ((fderiv ℝ (Function.uncurry f) (x₀, t)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) = ∫ t in a..b, deriv (fun x ↦ f x t) x₀ :=
    congrArg (fun g ↦ ∫ t in a..b, g t) (funext hpt)
  rwa [hint_eq] at hfd

private lemma integral_swap_smooth {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ smoothTop (Function.uncurry f)) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  let L : ℝ → ℝ := fun u ↦ ∫ x in a..u, ∫ y in c..d, f x y
  let R : ℝ → ℝ := fun u ↦ ∫ y in c..d, ∫ x in a..u, f x y
  have hcont_inner : Continuous (fun x ↦ ∫ y in c..d, f x y) :=
    (contDiff_param_intervalIntegral hf c d).continuous
  have hL : ∀ u, HasDerivAt L (∫ y in c..d, f u y) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_inner.intervalIntegrable a u)
      (hcont_inner.stronglyMeasurableAtFilter volume (𝓝 u)) hcont_inner.continuousAt
  have hG : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ ∫ x in a..p.1, f x p.2) := by
    have hsw : ContDiff ℝ smoothTop (fun q : (ℝ × ℝ) × ℝ ↦ f q.2 q.1.2) :=
      hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hsub : (fun p : ℝ × ℝ ↦ ∫ x in a..p.1, f x p.2) =
        fun p ↦ ∫ t in (0 : ℝ)..(p.1 - a), f (t + a) p.2 := by
      ext p
      have := intervalIntegral.integral_comp_add_right (fun x ↦ f x p.2) a (a := 0) (b := p.1 - a)
      simpa using this.symm
    rw [hsub]
    exact contDiff_var_intervalIntegral (f := fun q : (ℝ × ℝ) × ℝ ↦ f (q.2 + a) q.1.2)
      (hf.comp ((contDiff_snd.add contDiff_const).prodMk (contDiff_snd.comp contDiff_fst)))
      (contDiff_fst.sub contDiff_const)
  have hR : ∀ u, HasDerivAt R (∫ y in c..d, f u y) u := by
    intro u
    have hd := hasDerivAt_param_intervalIntegral (f := fun v y ↦ ∫ x in a..v, f x y) hG c d u
    have hpt : ∀ y, deriv (fun v ↦ ∫ x in a..v, f x y) u = f u y := fun y ↦ by
      have hfy : Continuous (fun x ↦ f x y) := hf.continuous.comp (Continuous.prodMk_left y)
      exact (intervalIntegral.integral_hasDerivAt_right (hfy.intervalIntegrable a u)
        (hfy.stronglyMeasurableAtFilter volume (𝓝 u)) hfy.continuousAt).deriv
    simpa only [hpt] using hd
  have hdiff : ∀ u, HasDerivAt (fun v ↦ L v - R v) 0 u := fun u ↦ by
    have h := (hL u).sub (hR u); rw [sub_self] at h; exact h
  have hconst := is_const_of_deriv_eq_zero
    (fun u ↦ (hdiff u).differentiableAt) (fun u ↦ (hdiff u).deriv) b a
  have ha : L a - R a = 0 := by simp [L, R]
  linarith

private lemma second_partials_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ smoothTop γ) (x y : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ γ (s, t)) y) x =
      deriv (fun t ↦ deriv (fun s ↦ γ (s, t)) x) y := by
  have hsym := ((hγ.of_le two_le_smoothTop).contDiffAt (x := (x, y))).isSymmSndFDerivAt (by simp)
  have h1 : ∀ s, deriv (fun t ↦ γ (s, t)) y = fderiv ℝ γ (s, y) (0, 1) := fun s ↦
    (((hγ.differentiable smoothTop_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt y
      (hdProd (hasDerivAt_const y s) (hasDerivAt_id' y)))).deriv
  have h2 : ∀ t, deriv (fun s ↦ γ (s, t)) x = fderiv ℝ γ (x, t) (1, 0) := fun t ↦
    (((hγ.differentiable smoothTop_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x
      (hdProd (hasDerivAt_id' x) (hasDerivAt_const x t)))).deriv
  simp_rw [h1, h2]
  have hfd : Differentiable ℝ (fderiv ℝ γ) :=
    (contDiff_fderiv_top hγ).differentiable smoothTop_ne_zero
  let ev01 : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0, 1)
  let ev10 : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1, 0)
  have hd1 : HasDerivAt (fun s ↦ ev01 (fderiv ℝ γ (s, y)))
      (fderiv ℝ (fderiv ℝ γ) (x, y) (1, 0) (0, 1)) x :=
    (ev01.hasFDerivAt.comp_hasDerivAt x
      ((hfd (x, y)).hasFDerivAt.comp_hasDerivAt x
        (hdProd (hasDerivAt_id' x) (hasDerivAt_const x y))))
  have hd2 : HasDerivAt (fun t ↦ ev10 (fderiv ℝ γ (x, t)))
      (fderiv ℝ (fderiv ℝ γ) (x, y) (0, 1) (1, 0)) y :=
    (ev10.hasFDerivAt.comp_hasDerivAt y
      ((hfd (x, y)).hasFDerivAt.comp_hasDerivAt y
        (hdProd (hasDerivAt_const y x) (hasDerivAt_id' y))))
  change deriv (fun s ↦ ev01 (fderiv ℝ γ (s, y))) x =
    deriv (fun t ↦ ev10 (fderiv ℝ γ (x, t))) y
  rw [hd1.deriv, hd2.deriv]
  exact hsym.eq (1, 0) (0, 1)

private lemma hasDerivAt_form1_eval {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    {c v : ℝ → AmbientSpace n} {c' v' : AmbientSpace n} {t : ℝ}
    (hc : HasDerivAt c c' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ α (c s) ![v s])
      ((fderiv ℝ α (c t) c') ![v t] + α (c t) ![v']) t := by
  let L : (AmbientSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (AmbientSpace n →L[ℝ] ℝ) :=
    (form1ToCLM n)
  have hαc : HasDerivAt (fun s ↦ α (c s)) (fderiv ℝ α (c t) c') t :=
    ((hα.differentiable smoothTop_ne_zero (c t)).hasFDerivAt).comp_hasDerivAt t hc
  have hLc : HasDerivAt (fun s ↦ L (α (c s))) (L (fderiv ℝ α (c t) c')) t :=
    L.hasFDerivAt.comp_hasDerivAt t hαc
  have heq : (fun s ↦ α (c s) ![v s]) = fun s ↦ (L (α (c s))) (v s) := by
    ext s; rfl
  rw [heq]
  exact hLc.clm_apply hv

private lemma pullback_extDeriv_one {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    {γ : ℝ × ℝ → AmbientSpace n} (hγ : ContDiff ℝ smoothTop γ) (x y : ℝ) :
    deriv (fun s ↦ α (γ (s, y)) ![deriv (fun t ↦ γ (s, t)) y]) x -
      deriv (fun t ↦ α (γ (x, t)) ![deriv (fun s ↦ γ (s, t)) x]) y =
      extDeriv α (γ (x, y))
        ![deriv (fun s ↦ γ (s, y)) x, deriv (fun t ↦ γ (x, t)) y] := by
  let d1 : ℝ → ℝ → AmbientSpace n := fun s t ↦ deriv (fun u ↦ γ (u, t)) s
  let d2 : ℝ → ℝ → AmbientSpace n := fun s t ↦ deriv (fun v ↦ γ (s, v)) t
  have hd2_smooth : ContDiff ℝ smoothTop (fun s ↦ d2 s y) := by
    have heq : (fun s ↦ d2 s y) = fun s ↦ fderiv ℝ γ (s, y) (0, 1) := funext fun s ↦
      (((hγ.differentiable smoothTop_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt y
        (hdProd (hasDerivAt_const y s) (hasDerivAt_id' y)))).deriv
    rw [heq]
    let ev01 : (ℝ × ℝ →L[ℝ] AmbientSpace n) →L[ℝ] AmbientSpace n :=
      ContinuousLinearMap.apply ℝ (AmbientSpace n) (0, 1)
    exact ev01.contDiff.comp ((contDiff_fderiv_top hγ).comp (contDiff_id.prodMk contDiff_const))
  have hd1_smooth : ContDiff ℝ smoothTop (fun t ↦ d1 x t) := by
    have heq : (fun t ↦ d1 x t) = fun t ↦ fderiv ℝ γ (x, t) (1, 0) := funext fun t ↦
      (((hγ.differentiable smoothTop_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x
        (hdProd (hasDerivAt_id' x) (hasDerivAt_const x t)))).deriv
    rw [heq]
    let ev10 : (ℝ × ℝ →L[ℝ] AmbientSpace n) →L[ℝ] AmbientSpace n :=
      ContinuousLinearMap.apply ℝ (AmbientSpace n) (1, 0)
    exact ev10.contDiff.comp ((contDiff_fderiv_top hγ).comp (contDiff_const.prodMk contDiff_id))
  have hc1 : HasDerivAt (fun s ↦ γ (s, y)) (d1 x y) x :=
    ((hγ.comp (contDiff_id.prodMk contDiff_const)).differentiable smoothTop_ne_zero x).hasDerivAt
  have hc2 : HasDerivAt (fun t ↦ γ (x, t)) (d2 x y) y :=
    ((hγ.comp ((contDiff_const (c := (_ : ℝ))).prodMk contDiff_id)).differentiable
      smoothTop_ne_zero y).hasDerivAt
  have hv1 := hasDerivAt_form1_eval hα hc1
    ((hd2_smooth.differentiable smoothTop_ne_zero x).hasDerivAt)
  have hv2 := hasDerivAt_form1_eval hα hc2
    ((hd1_smooth.differentiable smoothTop_ne_zero y).hasDerivAt)
  rw [hv1.deriv, hv2.deriv]
  have hcomm : deriv (fun s ↦ d2 s y) x = deriv (fun t ↦ d1 x t) y :=
    second_partials_comm hγ x y
  rw [hcomm, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![d1 x y, d2 x y] = ![d2 x y] :=
    funext fun i ↦ by fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![d1 x y, d2 x y] = ![d1 x y] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hr0, hr1]
  have hv0 : (![d1 x y, d2 x y] : Fin 2 → AmbientSpace n) 0 = d1 x y := rfl
  have hv1 : (![d1 x y, d2 x y] : Fin 2 → AmbientSpace n) 1 = d2 x y := rfl
  rw [hv0, hv1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_smul, one_smul]
  ring

private lemma isBoundedBilinearMap_form2Apply1 (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsBoundedBilinearMap ℝ (fun p : (V [⋀^Fin 2]→L[ℝ] ℝ) × V ↦ form2Apply1 p.1 p.2) where
  add_left _ _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  smul_left _ _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  add_right A u₁ u₂ := ContinuousLinearMap.ext fun w ↦ map_add (form2Apply0 A) u₁ u₂ ▸ rfl
  smul_right c A u := ContinuousLinearMap.ext fun w ↦ map_smul (form2Apply0 A) c u ▸ rfl
  bound := ⟨1, one_pos, fun A u ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound (form2Apply1 A u)
      (mul_nonneg (norm_nonneg A) (norm_nonneg u)) fun w ↦ by
        simpa [form2Apply1, Fin.prod_univ_two, mul_assoc] using A.le_opNorm ![u, w]⟩

private lemma hasDerivAt_form2_eval_gen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hω : ContDiff ℝ smoothTop ω)
    {c u w : ℝ → V} {c' u' w' : V} {t : ℝ}
    (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ ω (c s) ![u s, w s])
      ((fderiv ℝ ω (c t) c') ![u t, w t] + ω (c t) ![u', w t] + ω (c t) ![u t, w']) t := by
  have hωc : HasDerivAt (fun s ↦ ω (c s)) (fderiv ℝ ω (c t) c') t :=
    ((hω.differentiable smoothTop_ne_zero (c t)).hasFDerivAt).comp_hasDerivAt t hc
  let Bp : (V [⋀^Fin 2]→L[ℝ] ℝ) × V → (V →L[ℝ] ℝ) := fun p ↦ form2Apply1 p.1 p.2
  have hBp : HasFDerivAt Bp
      ((isBoundedBilinearMap_form2Apply1 V).deriv (ω (c t), u t)) (ω (c t), u t) :=
    (isBoundedBilinearMap_form2Apply1 V).hasFDerivAt (ω (c t), u t)
  have h1 := hBp.comp_hasDerivAt t (hdProd hωc hu)
  have hres : HasDerivAt (fun s ↦ ω (c s) ![u s, w s])
      ((((isBoundedBilinearMap_form2Apply1 V).deriv (ω (c t), u t))
        (fderiv ℝ ω (c t) c', u')) (w t) + (form2Apply1 (ω (c t)) (u t)) w') t :=
    h1.clm_apply hw
  have hval : (((isBoundedBilinearMap_form2Apply1 V).deriv (ω (c t), u t))
        (fderiv ℝ ω (c t) c', u')) (w t) + (form2Apply1 (ω (c t)) (u t)) w' =
      (fderiv ℝ ω (c t) c') ![u t, w t] + ω (c t) ![u', w t] + ω (c t) ![u t, w'] := by
    change ω (c t) ![u', w t] + (fderiv ℝ ω (c t) c') ![u t, w t] + ω (c t) ![u t, w'] = _
    ring
  rwa [hval] at hres

private lemma hasDerivAt_form2_eval {n : ℕ} {ω : DiffForm n 2} (hω : IsSmoothForm ω)
    {c u w : ℝ → AmbientSpace n} {c' u' w' : AmbientSpace n} {t : ℝ}
    (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ ω (c s) ![u s, w s])
      ((fderiv ℝ ω (c t) c') ![u t, w t] + ω (c t) ![u', w t] + ω (c t) ![u t, w']) t :=
  hasDerivAt_form2_eval_gen hω hc hu hw

private lemma alt2_swap {n : ℕ} (A : AmbientSpace n [⋀^Fin 2]→L[ℝ] ℝ) (u w : AmbientSpace n) :
    A ![w, u] = -A ![u, w] := by
  have h := A.map_swap ![u, w] (by norm_num : (0 : Fin 2) ≠ 1)
  have hsw : ![u, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := funext fun i ↦ by fin_cases i <;> rfl
  rwa [hsw] at h

private lemma pullback_extDeriv_two {n : ℕ} {ω : DiffForm n 2} (hω : IsSmoothForm ω)
    {γ : (Fin 3 → ℝ) → AmbientSpace n} (hγ : ContDiff ℝ smoothTop γ) (y : Fin 3 → ℝ) :
    let dγ : Fin 3 → (Fin 3 → ℝ) → AmbientSpace n :=
      fun i z ↦ deriv (fun s ↦ γ (Function.update z i s)) (z i)
    deriv (fun s ↦ ω (γ (Function.update y 0 s))
        ![dγ 1 (Function.update y 0 s), dγ 2 (Function.update y 0 s)]) (y 0) -
      deriv (fun s ↦ ω (γ (Function.update y 1 s))
        ![dγ 0 (Function.update y 1 s), dγ 2 (Function.update y 1 s)]) (y 1) +
      deriv (fun s ↦ ω (γ (Function.update y 2 s))
        ![dγ 0 (Function.update y 2 s), dγ 1 (Function.update y 2 s)]) (y 2) =
      extDeriv ω (γ y) ![dγ 0 y, dγ 1 y, dγ 2 y] := by
  intro dγ
  have hupd_smooth : ∀ i : Fin 3, ContDiff ℝ smoothTop (fun s : ℝ ↦ Function.update y i s) :=
    fun i ↦ contDiff_update_fun i (contDiff_const (c := y)) contDiff_id
  have hd_eq : ∀ (i : Fin 3) (z : Fin 3 → ℝ), dγ i z = fderiv ℝ γ z (Pi.single i 1) := by
    intro i z
    have hu : HasDerivAt (fun s : ℝ ↦ Function.update z i s) (Pi.single i 1) (z i) := by
      refine hasDerivAt_pi_iff fun j ↦ ?_
      by_cases hij : j = i
      · subst hij
        have hf : (fun s ↦ Function.update z j s j) = fun s ↦ s := funext fun _ ↦ by simp
        rw [hf, Pi.single_eq_same]; exact hasDerivAt_id' (z j)
      · have hf : (fun s ↦ Function.update z i s j) = fun _ ↦ z j := funext fun _ ↦ by simp [hij]
        rw [hf, Pi.single_eq_of_ne hij]; exact hasDerivAt_const (z i) (z j)
    have h1 : HasFDerivAt γ (fderiv ℝ γ z) (Function.update z i (z i)) := by
      rw [Function.update_eq_self]; exact (hγ.differentiable smoothTop_ne_zero z).hasFDerivAt
    exact (h1.comp_hasDerivAt (z i) hu).deriv
  have hd_smooth : ∀ i j : Fin 3,
      ContDiff ℝ smoothTop (fun s ↦ dγ j (Function.update y i s)) := by
    intro i j
    have heq : (fun s ↦ dγ j (Function.update y i s)) =
        fun s ↦ fderiv ℝ γ (Function.update y i s) (Pi.single j 1) := funext fun s ↦ hd_eq j _
    rw [heq]
    let ev : ((Fin 3 → ℝ) →L[ℝ] AmbientSpace n) →L[ℝ] AmbientSpace n :=
      ContinuousLinearMap.apply ℝ (AmbientSpace n) (Pi.single j 1)
    exact ev.contDiff.comp ((contDiff_fderiv_top hγ).comp (hupd_smooth i))
  have hc : ∀ i : Fin 3, HasDerivAt (fun s ↦ γ (Function.update y i s)) (dγ i y) (y i) := by
    intro i
    exact ((hγ.comp (hupd_smooth i)).differentiable smoothTop_ne_zero (y i)).hasDerivAt
  have hdd : ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ dγ j (Function.update y i s))
        (deriv (fun s ↦ dγ j (Function.update y i s)) (y i)) (y i) := fun i j ↦
    ((hd_smooth i j).differentiable smoothTop_ne_zero (y i)).hasDerivAt
  have hcomm : ∀ i j : Fin 3, i ≠ j →
      deriv (fun s ↦ dγ j (Function.update y i s)) (y i) =
        deriv (fun s ↦ dγ i (Function.update y j s)) (y j) := by
    intro i j hij
    let g : ℝ × ℝ → AmbientSpace n :=
      fun p ↦ γ (Function.update (Function.update y i p.1) j p.2)
    have hg : ContDiff ℝ smoothTop g := by
      refine hγ.comp (contDiff_update_fun j
        (contDiff_update_fun i (contDiff_const (c := y)) contDiff_fst) contDiff_snd)
    have hsc := second_partials_comm hg (y i) (y j)
    have h1 : (fun s ↦ deriv (fun t ↦ g (s, t)) (y j)) =
        fun s ↦ dγ j (Function.update y i s) :=
      funext fun s ↦ by simp only [g, dγ, Function.update_of_ne hij.symm]
    have h2 : (fun t ↦ deriv (fun s ↦ g (s, t)) (y i)) =
        fun t ↦ dγ i (Function.update y j t) :=
      funext fun t ↦ by
        have hfn : (fun s ↦ g (s, t)) = fun s ↦ γ (Function.update (Function.update y j t) i s) :=
          funext fun s ↦ congrArg γ (Function.update_comm hij _ _ _)
        have hyi : Function.update y j t i = y i := Function.update_of_ne hij _ _
        simp only [dγ, hyi, hfn]
    rwa [h1, h2] at hsc
  have h0 := (hasDerivAt_form2_eval hω (hc 0) (hdd 0 1) (hdd 0 2)).deriv
  have h1 := (hasDerivAt_form2_eval hω (hc 1) (hdd 1 0) (hdd 1 2)).deriv
  have h2 := (hasDerivAt_form2_eval hω (hc 2) (hdd 2 0) (hdd 2 1)).deriv
  have hy0 : Function.update y 0 (y 0) = y := Function.update_eq_self 0 y
  have hy1 : Function.update y 1 (y 1) = y := Function.update_eq_self 1 y
  have hy2 : Function.update y 2 (y 2) = y := Function.update_eq_self 2 y
  rw [h0, h1, h2, hy0, hy1, hy2,
    hcomm 1 0 (Fin.ne_of_val_ne (by norm_num)),
    hcomm 2 0 (Fin.ne_of_val_ne (by norm_num)),
    hcomm 2 1 (Fin.ne_of_val_ne (by norm_num))]
  have hsw : ω (γ y) ![deriv (fun s ↦ dγ 2 (Function.update y 0 s)) (y 0), dγ 1 y] =
      -ω (γ y) ![dγ 1 y, deriv (fun s ↦ dγ 2 (Function.update y 0 s)) (y 0)] :=
    alt2_swap (ω (γ y)) _ _
  rw [hsw, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hr0 : Fin.removeNth (0 : Fin 3) ![dγ 0 y, dγ 1 y, dγ 2 y] = ![dγ 1 y, dγ 2 y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) ![dγ 0 y, dγ 1 y, dγ 2 y] = ![dγ 0 y, dγ 2 y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) ![dγ 0 y, dγ 1 y, dγ 2 y] = ![dγ 0 y, dγ 1 y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hr0, hr1, hr2]
  have hv0 : (![dγ 0 y, dγ 1 y, dγ 2 y] : Fin 3 → AmbientSpace n) 0 = dγ 0 y := rfl
  have hv1 : (![dγ 0 y, dγ 1 y, dγ 2 y] : Fin 3 → AmbientSpace n) 1 = dγ 1 y := rfl
  have hv2 : (![dγ 0 y, dγ 1 y, dγ 2 y] : Fin 3 → AmbientSpace n) 2 = dγ 2 y := rfl
  rw [hv0, hv1, hv2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow,
    one_pow, neg_smul, one_smul]
  ring

/-! ### Section 2: Geometry of `S² × T^{2n-2}`, spherical coordinates, and stereographic charts -/

private noncomputable def unitCirc (s : ℝ) : E2 := vec2 (Real.cos s) (Real.sin s)
private noncomputable def unitCircD (s : ℝ) : E2 := vec2 (-Real.sin s) (Real.cos s)

private lemma norm_unitCirc (s : ℝ) : ‖unitCirc s‖ = 1 := by
  have h : ‖unitCirc s‖ ^ 2 = 1 := by
    rw [norm_sq_vec2]; simp [unitCirc, vec2_0, vec2_1, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCirc s)]

private lemma norm_unitCircD (s : ℝ) : ‖unitCircD s‖ = 1 := by
  have h : ‖unitCircD s‖ ^ 2 = 1 := by
    rw [norm_sq_vec2]; simp [unitCircD, vec2_0, vec2_1, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (unitCircD s)]

private lemma inner_unitCirc_unitCircD (s : ℝ) : inner ℝ (unitCirc s) (unitCircD s) = 0 := by
  rw [inner_vec2]; simp [unitCirc, unitCircD, vec2_0, vec2_1]; ring

private lemma hasDerivAt_unitCirc (s : ℝ) : HasDerivAt unitCirc (unitCircD s) s :=
  hasDerivAt_vec2 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)

private lemma unitCirc_add_two_pi (s : ℝ) : unitCirc (s + 2 * Real.pi) = unitCirc s := by
  simp [unitCirc, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma unitCircD_add_two_pi (s : ℝ) : unitCircD (s + 2 * Real.pi) = unitCircD s := by
  simp [unitCircD, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma contDiff_unitCirc : ContDiff ℝ smoothTop unitCirc :=
  contDiff_vec2 Real.contDiff_cos Real.contDiff_sin

private noncomputable def coverMap (n : ℕ) (p : E3) (u : Fin (2 * n - 2) → ℝ) : AmbientSpace n :=
  (p, fun k ↦ unitCirc (u k))

private noncomputable def sphVec (n : ℕ) (v : E3) : AmbientSpace n := (v, 0)

private noncomputable def torVec (n : ℕ) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    AmbientSpace n :=
  (0, Pi.single k (unitCircD (u k)))

private lemma contDiff_coverMap (n : ℕ) :
    ContDiff ℝ smoothTop (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ coverMap n q.1 q.2) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun k ↦
    contDiff_unitCirc.comp ((contDiff_apply ℝ ℝ k).comp contDiff_snd))

private lemma coverMap_mem {n : ℕ} {p : E3} (hp : ‖p‖ = 1) (u : Fin (2 * n - 2) → ℝ) :
    coverMap n p u ∈ prodManifold n :=
  ⟨hp, fun k ↦ norm_unitCirc (u k)⟩

private lemma isTangent_sphVec {n : ℕ} {p v : E3} (hpv : inner ℝ p v = 0)
    (u : Fin (2 * n - 2) → ℝ) :
    IsTangent n (coverMap n p u) (sphVec n v) :=
  ⟨hpv, fun _ ↦ by simp [coverMap, sphVec]⟩

private lemma isTangent_torVec {n : ℕ} (p : E3) (u : Fin (2 * n - 2) → ℝ)
    (k : Fin (2 * n - 2)) :
    IsTangent n (coverMap n p u) (torVec n u k) := by
  refine ⟨by simp [coverMap, torVec], fun j ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk; simpa [coverMap, torVec] using inner_unitCirc_unitCircD (u j)
  · simp [coverMap, torVec, hjk]

private lemma norm_sphVec (n : ℕ) (v : E3) : ‖sphVec n v‖ = ‖v‖ := by
  simp [sphVec, Prod.norm_def]

private lemma norm_torVec (n : ℕ) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    ‖torVec n u k‖ = 1 := by
  simp [torVec, Prod.norm_def, Pi.norm_single, norm_unitCircD]

private lemma hasDerivAt_coverMap_tor (n : ℕ) (p : E3) (u : Fin (2 * n - 2) → ℝ)
    (k : Fin (2 * n - 2)) (s : ℝ) :
    HasDerivAt (fun τ ↦ coverMap n p (Function.update u k τ))
      (torVec n (Function.update u k s) k) s := by
  refine hdProd (hasDerivAt_const s p) (hasDerivAt_pi_iff fun j ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; simpa [Function.update_self] using hasDerivAt_unitCirc s
  · simpa [hjk] using hasDerivAt_const s (unitCirc (u j))

private lemma hasDerivAt_coverMap_sph (n : ℕ) {c : ℝ → E3} {c' : E3} {s : ℝ}
    (hc : HasDerivAt c c' s) (u : Fin (2 * n - 2) → ℝ) :
    HasDerivAt (fun τ ↦ coverMap n (c τ) u) (sphVec n c') s :=
  hdProd hc (hasDerivAt_const s _)

private noncomputable def northPole : E3 := vec3 0 0 1
private noncomputable def equatorPt : E3 := vec3 1 0 0

private lemma norm_northPole : ‖northPole‖ = 1 := by
  have h : ‖northPole‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [northPole, vec3_0, vec3_1, vec3_2]
  nlinarith [norm_nonneg northPole]

private noncomputable def sphMap (ϑ φ : ℝ) : E3 :=
  vec3 (Real.sin ϑ * Real.cos φ) (Real.sin ϑ * Real.sin φ) (Real.cos ϑ)

private noncomputable def sphDϑ (ϑ φ : ℝ) : E3 :=
  vec3 (Real.cos ϑ * Real.cos φ) (Real.cos ϑ * Real.sin φ) (-Real.sin ϑ)

private noncomputable def sphDφ (ϑ φ : ℝ) : E3 :=
  vec3 (-Real.sin ϑ * Real.sin φ) (Real.sin ϑ * Real.cos φ) 0

private lemma contDiff_sphMap : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ sphMap p.1 p.2) :=
  contDiff_vec3
    ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))
    ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))
    (Real.contDiff_cos.comp contDiff_fst)

private lemma norm_sphMap (ϑ φ : ℝ) : ‖sphMap ϑ φ‖ = 1 := by
  have h : ‖sphMap ϑ φ‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]; simp only [sphMap, vec3_0, vec3_1, vec3_2]
    have h1 := Real.sin_sq_add_cos_sq ϑ
    have h2 := Real.sin_sq_add_cos_sq φ
    calc (Real.sin ϑ * Real.cos φ) ^ 2 + (Real.sin ϑ * Real.sin φ) ^ 2 + Real.cos ϑ ^ 2
        = Real.sin ϑ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos ϑ ^ 2 := by ring
      _ = Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 := by rw [h2]; ring
      _ = 1 := h1
  nlinarith [norm_nonneg (sphMap ϑ φ)]

private lemma norm_sphDϑ (ϑ φ : ℝ) : ‖sphDϑ ϑ φ‖ = 1 := by
  have h : ‖sphDϑ ϑ φ‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]; simp only [sphDϑ, vec3_0, vec3_1, vec3_2]
    have h1 := Real.sin_sq_add_cos_sq ϑ
    have h2 := Real.sin_sq_add_cos_sq φ
    calc (Real.cos ϑ * Real.cos φ) ^ 2 + (Real.cos ϑ * Real.sin φ) ^ 2 + (-Real.sin ϑ) ^ 2
        = Real.cos ϑ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.sin ϑ ^ 2 := by ring
      _ = 1 := by rw [h2, mul_one]; linarith
  nlinarith [norm_nonneg (sphDϑ ϑ φ)]

private lemma norm_sphDφ_le_one (ϑ φ : ℝ) : ‖sphDφ ϑ φ‖ ≤ 1 := by
  have h : ‖sphDφ ϑ φ‖ ^ 2 = Real.sin ϑ ^ 2 := by
    rw [norm_sq_vec3]; simp only [sphDφ, vec3_0, vec3_1, vec3_2]
    calc (-Real.sin ϑ * Real.sin φ) ^ 2 + (Real.sin ϑ * Real.cos φ) ^ 2 + 0 ^ 2
        = Real.sin ϑ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = Real.sin ϑ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hs : Real.sin ϑ ^ 2 ≤ 1 := Real.sin_sq_le_one ϑ
  nlinarith [norm_nonneg (sphDφ ϑ φ)]

private lemma inner_sphMap_Dϑ (ϑ φ : ℝ) : inner ℝ (sphMap ϑ φ) (sphDϑ ϑ φ) = 0 := by
  rw [inner_vec3]; simp only [sphMap, sphDϑ, vec3_0, vec3_1, vec3_2]
  calc Real.sin ϑ * Real.cos φ * (Real.cos ϑ * Real.cos φ) +
        Real.sin ϑ * Real.sin φ * (Real.cos ϑ * Real.sin φ) +
        Real.cos ϑ * -Real.sin ϑ
      = Real.sin ϑ * Real.cos ϑ * (Real.sin φ ^ 2 + Real.cos φ ^ 2 - 1) := by ring
    _ = 0 := by rw [Real.sin_sq_add_cos_sq]; ring

private lemma inner_sphMap_Dφ (ϑ φ : ℝ) : inner ℝ (sphMap ϑ φ) (sphDφ ϑ φ) = 0 := by
  rw [inner_vec3]; simp only [sphMap, sphDφ, vec3_0, vec3_1, vec3_2]; ring

private lemma hasDerivAt_sphMap_ϑ (ϑ φ : ℝ) :
    HasDerivAt (fun s ↦ sphMap s φ) (sphDϑ ϑ φ) ϑ :=
  hasDerivAt_vec3
    ((Real.hasDerivAt_sin ϑ).mul_const (Real.cos φ))
    ((Real.hasDerivAt_sin ϑ).mul_const (Real.sin φ))
    (Real.hasDerivAt_cos ϑ)

private lemma hasDerivAt_sphMap_φ (ϑ φ : ℝ) :
    HasDerivAt (fun s ↦ sphMap ϑ s) (sphDφ ϑ φ) φ := by
  have h1 : HasDerivAt (fun s ↦ Real.sin ϑ * Real.cos s) (-Real.sin ϑ * Real.sin φ) φ := by
    have := (Real.hasDerivAt_cos φ).const_mul (Real.sin ϑ)
    rwa [show Real.sin ϑ * -Real.sin φ = -Real.sin ϑ * Real.sin φ by ring] at this
  exact hasDerivAt_vec3 h1 ((Real.hasDerivAt_sin φ).const_mul (Real.sin ϑ))
    (hasDerivAt_const φ (Real.cos ϑ))

private lemma sphDφ_zero (φ : ℝ) : sphDφ 0 φ = 0 := by
  refine (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    (funext fun i ↦ by fin_cases i <;> simp [sphDφ, vec3])

private lemma sphDφ_pi (φ : ℝ) : sphDφ Real.pi φ = 0 := by
  refine (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    (funext fun i ↦ by fin_cases i <;> simp [sphDφ, vec3])

private lemma sphMap_add_two_pi (ϑ φ : ℝ) : sphMap ϑ (φ + 2 * Real.pi) = sphMap ϑ φ := by
  simp [sphMap, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sphDϑ_add_two_pi (ϑ φ : ℝ) : sphDϑ ϑ (φ + 2 * Real.pi) = sphDϑ ϑ φ := by
  simp [sphDϑ, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sphDφ_add_two_pi (ϑ φ : ℝ) : sphDφ ϑ (φ + 2 * Real.pi) = sphDφ ϑ φ := by
  simp [sphDφ, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sphereAreaVal_sph (ϑ φ : ℝ) :
    sphereAreaVal (sphMap ϑ φ) (sphDϑ ϑ φ) (sphDφ ϑ φ) = Real.sin ϑ := by
  simp only [sphereAreaVal, sphMap, sphDϑ, sphDφ, vec3_0, vec3_1, vec3_2]
  have h1 := Real.sin_sq_add_cos_sq ϑ
  have h2 := Real.sin_sq_add_cos_sq φ
  calc Real.sin ϑ * Real.cos φ * (Real.cos ϑ * Real.sin φ * 0 - -Real.sin ϑ *
          (Real.sin ϑ * Real.cos φ)) +
        Real.sin ϑ * Real.sin φ * (-Real.sin ϑ * (-Real.sin ϑ * Real.sin φ) -
          Real.cos ϑ * Real.cos φ * 0) +
        Real.cos ϑ * (Real.cos ϑ * Real.cos φ * (Real.sin ϑ * Real.cos φ) -
          Real.cos ϑ * Real.sin φ * (-Real.sin ϑ * Real.sin φ))
      = Real.sin ϑ * (Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2) *
          (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = Real.sin ϑ := by rw [h1, h2]; ring

/-- Inverse stereographic projections `σ_± : ℝ² → S²` from south/north pole (`sign = ±1`). -/
private noncomputable def stereo (ε : ℝ) (y : ℝ × ℝ) : E3 :=
  let d := (1 + y.1 ^ 2 + y.2 ^ 2)⁻¹
  vec3 (2 * y.1 * d) (2 * y.2 * d) (ε * (1 - y.1 ^ 2 - y.2 ^ 2) * d)

private noncomputable def stereoInv (ε : ℝ) (p : E3) : ℝ × ℝ :=
  ((1 + ε * p 2)⁻¹ * p 0, (1 + ε * p 2)⁻¹ * p 1)

private lemma contDiffOn_stereoInv (ε : ℝ) :
    ContDiffOn ℝ smoothTop (stereoInv ε) {p : E3 | 1 + ε * p 2 ≠ 0} := by
  have hd : ContDiffOn ℝ smoothTop (fun p : E3 ↦ (1 + ε * p 2)⁻¹) {p : E3 | 1 + ε * p 2 ≠ 0} :=
    (contDiff_const.add (contDiff_const.mul (contDiff_coord3 2))).contDiffOn.inv fun _ hp ↦ hp
  exact (hd.mul (contDiff_coord3 0).contDiffOn).prodMk (hd.mul (contDiff_coord3 1).contDiffOn)

private lemma isOpen_stereoDom (ε : ℝ) : IsOpen {p : E3 | 1 + ε * p 2 ≠ 0} :=
  isOpen_ne.preimage (continuous_const.add (continuous_const.mul (contDiff_coord3 2).continuous))

private lemma contDiff_stereoInv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) {f : E → E3} (hf : ContDiff ℝ smoothTop f)
    (hne : ∀ x, 1 + ε * (f x) 2 ≠ 0) :
    ContDiff ℝ smoothTop (fun x ↦ stereoInv ε (f x)) :=
  (contDiffOn_stereoInv ε).comp_contDiff hf hne

private lemma contDiffAt_stereoInv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) {f : E → E3} {x₀ : E} (hf : ContDiffAt ℝ smoothTop f x₀)
    (hne : 1 + ε * (f x₀) 2 ≠ 0) :
    ContDiffAt ℝ smoothTop (fun x ↦ stereoInv ε (f x)) x₀ :=
  ((contDiffOn_stereoInv ε).contDiffAt ((isOpen_stereoDom ε).mem_nhds hne)).comp x₀ hf

private lemma stereo_denom_pos (y : ℝ × ℝ) : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity

private lemma contDiff_stereo (ε : ℝ) : ContDiff ℝ smoothTop (stereo ε) := by
  have hd : ContDiff ℝ smoothTop (fun y : ℝ × ℝ ↦ (1 + y.1 ^ 2 + y.2 ^ 2)⁻¹) :=
    ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).inv
      fun y ↦ (stereo_denom_pos y).ne'
  exact contDiff_vec3
    ((contDiff_const.mul contDiff_fst).mul hd)
    ((contDiff_const.mul contDiff_snd).mul hd)
    ((contDiff_const.mul ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2))).mul
      hd)

private lemma norm_stereo {ε : ℝ} (hε : ε ^ 2 = 1) (y : ℝ × ℝ) : ‖stereo ε y‖ = 1 := by
  have hd : 1 + y.1 ^ 2 + y.2 ^ 2 ≠ 0 := (stereo_denom_pos y).ne'
  have h : ‖stereo ε y‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]; simp only [stereo, vec3_0, vec3_1, vec3_2]
    have hnum : (2 * y.1) ^ 2 + (2 * y.2) ^ 2 + (ε * (1 - y.1 ^ 2 - y.2 ^ 2)) ^ 2 =
        (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by linear_combination (1 - y.1 ^ 2 - y.2 ^ 2) ^ 2 * hε
    field_simp; linarith
  nlinarith [norm_nonneg (stereo ε y)]

private lemma stereo_zero_one : stereo 1 (0, 0) = northPole := by
  ext i; fin_cases i <;> simp [stereo, northPole, vec3_0, vec3_1, vec3_2]

private lemma stereo_eq_equator {ε : ℝ} : stereo ε (1, 0) = equatorPt := by
  ext i; fin_cases i <;> (simp [stereo, equatorPt, vec3_0, vec3_1, vec3_2]; try norm_num)

private lemma stereo_stereoInv {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (hp : ‖p‖ = 1)
    (hp2 : 1 + ε * p 2 ≠ 0) :
    stereo ε (stereoInv ε p) = p := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 := by
    have := norm_sq_vec3 p; rw [hp, one_pow] at this; linarith
  have hden : (1 + ((1 + ε * p 2)⁻¹ * p 0) ^ 2 + ((1 + ε * p 2)⁻¹ * p 1) ^ 2)⁻¹ =
      (1 + ε * p 2) / 2 := by
    have h1 : 1 + ((1 + ε * p 2)⁻¹ * p 0) ^ 2 + ((1 + ε * p 2)⁻¹ * p 1) ^ 2 =
        2 / (1 + ε * p 2) := by
      rw [eq_div_iff hp2]
      have hlin : (1 + ε * p 2) ^ 2 + (p 0 ^ 2 + p 1 ^ 2) = 2 * (1 + ε * p 2) := by
        linear_combination hsq + p 2 ^ 2 * hε
      have h0c : (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 0) = p 0 := mul_inv_cancel_left₀ hp2 _
      have h1c : (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 1) = p 1 := mul_inv_cancel_left₀ hp2 _
      apply (mul_left_inj' hp2).mp
      linear_combination hlin + (p 0 + (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 0)) * h0c +
        (p 1 + (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 1)) * h1c
    rw [h1, inv_div]
  have hnum : 1 - ((1 + ε * p 2)⁻¹ * p 0) ^ 2 - ((1 + ε * p 2)⁻¹ * p 1) ^ 2 =
      2 * ε * p 2 / (1 + ε * p 2) := by
    rw [eq_div_iff hp2]
    have hlin : (1 + ε * p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2) = 2 * ε * p 2 * (1 + ε * p 2) := by
      linear_combination -hsq - p 2 ^ 2 * hε
    have h0c : (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 0) = p 0 := mul_inv_cancel_left₀ hp2 _
    have h1c : (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 1) = p 1 := mul_inv_cancel_left₀ hp2 _
    apply (mul_left_inj' hp2).mp
    linear_combination hlin - (p 0 + (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 0)) * h0c -
      (p 1 + (1 + ε * p 2) * ((1 + ε * p 2)⁻¹ * p 1)) * h1c
  have hcan : (1 + ε * p 2)⁻¹ * (1 + ε * p 2) = 1 := inv_mul_cancel₀ hp2
  ext i; fin_cases i
  · change 2 * ((1 + ε * p 2)⁻¹ * p 0) * (1 + ((1 + ε * p 2)⁻¹ * p 0) ^ 2 +
      ((1 + ε * p 2)⁻¹ * p 1) ^ 2)⁻¹ = p 0
    rw [hden]; linear_combination p 0 * hcan
  · change 2 * ((1 + ε * p 2)⁻¹ * p 1) * (1 + ((1 + ε * p 2)⁻¹ * p 0) ^ 2 +
      ((1 + ε * p 2)⁻¹ * p 1) ^ 2)⁻¹ = p 1
    rw [hden]; linear_combination p 1 * hcan
  · change ε * (1 - ((1 + ε * p 2)⁻¹ * p 0) ^ 2 - ((1 + ε * p 2)⁻¹ * p 1) ^ 2) *
      (1 + ((1 + ε * p 2)⁻¹ * p 0) ^ 2 + ((1 + ε * p 2)⁻¹ * p 1) ^ 2)⁻¹ = p 2
    rw [hden, hnum, div_eq_mul_inv]; linear_combination ε ^ 2 * p 2 * hcan + p 2 * hε

private lemma inner_stereo_radial {ε : ℝ} (hε : ε ^ 2 = 1) (y : ℝ × ℝ) (s : ℝ) :
    inner ℝ (stereo ε (s * y.1, s * y.2))
      (deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s) = 0 := by
  let c : ℝ → E3 := fun τ ↦ stereo ε (τ * y.1, τ * y.2)
  have hc : ContDiff ℝ smoothTop c :=
    (contDiff_stereo ε).comp ((contDiff_id.mul contDiff_const).prodMk
      (contDiff_id.mul contDiff_const))
  have hd : HasDerivAt c (deriv c s) s := (hc.differentiable smoothTop_ne_zero s).hasDerivAt
  have hconst : (fun τ ↦ inner ℝ (c τ) (c τ)) = fun _ ↦ (1 : ℝ) := by
    ext τ; rw [real_inner_self_eq_norm_sq, norm_stereo hε, one_pow]
  have hi : HasDerivAt (fun τ ↦ inner ℝ (c τ) (c τ))
      (inner ℝ (c s) (deriv c s) + inner ℝ (deriv c s) (c s)) s := hd.inner ℝ hd
  have hisym : inner ℝ (deriv c s) (c s) = inner ℝ (c s) (deriv c s) := real_inner_comm _ _
  have h0 : HasDerivAt (fun τ ↦ inner ℝ (c τ) (c τ)) 0 s := by
    rw [hconst]; exact hasDerivAt_const s 1
  linarith [hi.unique h0, hisym]

private lemma norm_stereo_radial_le {ε : ℝ} (hε : ε ^ 2 = 1) (y : ℝ × ℝ) (s : ℝ) :
    ‖deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s‖ ≤
      2 * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
  let r2 := y.1 ^ 2 + y.2 ^ 2
  let D : ℝ → ℝ := fun τ ↦ 1 + τ ^ 2 * r2
  have hr2_nn : 0 ≤ r2 := by positivity
  have hDpos : ∀ τ, 0 < D τ := fun τ ↦ by dsimp only [D]; positivity
  have hDd : HasDerivAt D (2 * s * r2) s := by
    simpa [D] using ((hasDerivAt_pow 2 s).mul_const r2).const_add 1
  have hDinv : HasDerivAt (fun τ ↦ (D τ)⁻¹) (-(2 * s * r2) / D s ^ 2) s :=
    hDd.inv (hDpos s).ne'
  have hc : (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) = fun τ ↦
      vec3 ((2 * y.1 * τ) * (D τ)⁻¹) ((2 * y.2 * τ) * (D τ)⁻¹)
        ((ε * (1 - τ ^ 2 * r2)) * (D τ)⁻¹) := by
    ext τ i; fin_cases i <;> simp [stereo, D, r2, vec3_0, vec3_1, vec3_2] <;> ring
  have halg_lin : ∀ a : ℝ, 2 * a * (1 - s ^ 2 * r2) / D s ^ 2 =
      2 * a * 1 * (D s)⁻¹ + 2 * a * s * (-(2 * s * r2) / D s ^ 2) := fun a ↦ by
    have hne : D s ≠ 0 := (hDpos s).ne'
    have hDs : D s = 1 + s ^ 2 * r2 := rfl
    have hc1 : (D s)⁻¹ * D s = 1 := inv_mul_cancel₀ hne
    have hc2 : (D s ^ 2)⁻¹ * D s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hne)
    apply (mul_right_inj' (pow_ne_zero 2 hne)).mp
    simp only [div_eq_mul_inv]
    linear_combination 2 * a * (1 - s ^ 2 * r2) * hc2 - 2 * a * D s * hc1 +
      4 * a * s ^ 2 * r2 * hc2 - 2 * a * hDs
  have hd0 : HasDerivAt (fun τ ↦ (2 * y.1 * τ) * (D τ)⁻¹)
      (2 * y.1 * (1 - s ^ 2 * r2) / D s ^ 2) s := by
    rw [halg_lin y.1]; exact ((hasDerivAt_id' s).const_mul (2 * y.1)).mul hDinv
  have hd1 : HasDerivAt (fun τ ↦ (2 * y.2 * τ) * (D τ)⁻¹)
      (2 * y.2 * (1 - s ^ 2 * r2) / D s ^ 2) s := by
    rw [halg_lin y.2]; exact ((hasDerivAt_id' s).const_mul (2 * y.2)).mul hDinv
  have hd2 : HasDerivAt (fun τ ↦ (ε * (1 - τ ^ 2 * r2)) * (D τ)⁻¹)
      (-(4 * ε * s * r2) / D s ^ 2) s := by
    have hn : HasDerivAt (fun τ ↦ ε * (1 - τ ^ 2 * r2)) (ε * -(2 * s * r2)) s := by
      simpa using (((hasDerivAt_pow 2 s).mul_const r2).const_sub 1).const_mul ε
    have hne : D s ≠ 0 := (hDpos s).ne'
    have hDs : D s = 1 + s ^ 2 * r2 := rfl
    have h2alg : -(4 * ε * s * r2) / D s ^ 2 =
        ε * -(2 * s * r2) * (D s)⁻¹ + ε * (1 - s ^ 2 * r2) * (-(2 * s * r2) / D s ^ 2) := by
      have hc1 : (D s)⁻¹ * D s = 1 := inv_mul_cancel₀ hne
      have hc2 : (D s ^ 2)⁻¹ * D s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hne)
      apply (mul_right_inj' (pow_ne_zero 2 hne)).mp
      simp only [div_eq_mul_inv]
      linear_combination -(4 * ε * s * r2) * hc2 + 2 * ε * s * r2 * D s * hc1 +
        2 * ε * s * r2 * (1 - s ^ 2 * r2) * hc2 + 2 * ε * s * r2 * hDs
    rw [h2alg]; exact hn.mul hDinv
  have hvec := hasDerivAt_vec3 hd0 hd1 hd2
  rw [← hc] at hvec
  rw [hvec.deriv]
  have hnsq : ‖vec3 (2 * y.1 * (1 - s ^ 2 * r2) / D s ^ 2)
      (2 * y.2 * (1 - s ^ 2 * r2) / D s ^ 2) (-(4 * ε * s * r2) / D s ^ 2)‖ ^ 2 =
      4 * r2 / D s ^ 2 := by
    rw [norm_sq_vec3]; simp only [vec3_0, vec3_1, vec3_2]
    have hDne : D s ≠ 0 := (hDpos s).ne'
    have hnum : (2 * y.1 * (1 - s ^ 2 * r2)) ^ 2 + (2 * y.2 * (1 - s ^ 2 * r2)) ^ 2 +
        (-(4 * ε * s * r2)) ^ 2 = 4 * r2 * D s ^ 2 := by
      calc (2 * y.1 * (1 - s ^ 2 * r2)) ^ 2 + (2 * y.2 * (1 - s ^ 2 * r2)) ^ 2 +
            (-(4 * ε * s * r2)) ^ 2
          = 4 * (y.1 ^ 2 + y.2 ^ 2) * (1 - s ^ 2 * r2) ^ 2 + 16 * ε ^ 2 * s ^ 2 * r2 ^ 2 := by
              ring
        _ = 4 * r2 * ((1 - s ^ 2 * r2) ^ 2 + 4 * s ^ 2 * r2) := by
              rw [hε]; simp only [r2]; ring
        _ = 4 * r2 * D s ^ 2 := by simp only [D]; ring
    field_simp; linarith
  have hDge : (1 : ℝ) ≤ D s ^ 2 := by
    have : 1 ≤ D s := by simp only [D]; nlinarith [sq_nonneg s, sq_nonneg y.1, sq_nonneg y.2]
    nlinarith
  have hle : 4 * r2 / D s ^ 2 ≤ (2 * Real.sqrt r2) ^ 2 := by
    have hsq2 : (2 * Real.sqrt r2) ^ 2 = 4 * r2 := by
      rw [mul_pow, Real.sq_sqrt hr2_nn]; ring
    rw [hsq2]; exact div_le_self (mul_nonneg (by norm_num) hr2_nn) hDge
  rw [← hnsq] at hle
  have hpos : 0 ≤ 2 * Real.sqrt r2 := by positivity
  nlinarith [norm_nonneg (vec3 (2 * y.1 * (1 - s ^ 2 * r2) / D s ^ 2)
    (2 * y.2 * (1 - s ^ 2 * r2) / D s ^ 2) (-(4 * ε * s * r2) / D s ^ 2))]

/-! ### Section 3: Closed `1`-form decomposition and de Rham exactness on `S² × T^{2n-2}` -/

private noncomputable def leePeriod {n : ℕ} (α : DiffForm n 1) (k : Fin (2 * n - 2)) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ s in (0 : ℝ)..(2 * Real.pi),
      α (coverMap n northPole (Pi.single k s)) ![torVec n (Pi.single k s) k]

private lemma period_shift_invariant {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    (∫ s in (0 : ℝ)..(2 * Real.pi),
      α (coverMap n northPole (Function.update u k s)) ![torVec n (Function.update u k s) k]) =
      2 * Real.pi * leePeriod α k := by
  have hstep : ∀ (w : Fin (2 * n - 2) → ℝ) (j : Fin (2 * n - 2)), j ≠ k →
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        α (coverMap n northPole (Function.update (Function.update w j 0) k s))
          ![torVec n (Function.update (Function.update w j 0) k s) k]) =
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        α (coverMap n northPole (Function.update w k s))
          ![torVec n (Function.update w k s) k] := by
    intro w j hjk
    let γ : ℝ × ℝ → AmbientSpace n := fun p ↦
      coverMap n northPole (Function.update (Function.update w j p.1) k p.2)
    have hγ : ContDiff ℝ smoothTop γ := by
      refine (contDiff_coverMap n).comp (contDiff_const.prodMk (contDiff_update_fun k
        (contDiff_update_fun j (contDiff_const (c := w)) contDiff_fst) contDiff_snd))
    let d1 : ℝ → ℝ → AmbientSpace n := fun r s ↦ deriv (fun τ ↦ γ (τ, s)) r
    let d2 : ℝ → ℝ → AmbientSpace n := fun r s ↦ deriv (fun τ ↦ γ (r, τ)) s
    have hd1 : ∀ r s, d1 r s = torVec n (Function.update (Function.update w j r) k s) j := by
      intro r s
      have heq : (fun τ ↦ γ (τ, s)) =
          fun τ ↦ coverMap n northPole (Function.update (Function.update w k s) j τ) :=
        funext fun τ ↦ congrArg (coverMap n northPole) (Function.update_comm hjk _ _ _)
      simpa [d1, heq, Function.update_comm hjk] using
        (hasDerivAt_coverMap_tor n northPole (Function.update w k s) j r).deriv
    have hd2 : ∀ r s, d2 r s = torVec n (Function.update (Function.update w j r) k s) k := by
      intro r s
      exact (hasDerivAt_coverMap_tor n northPole (Function.update w j r) k s).deriv
    let F : ℝ → ℝ → ℝ := fun r s ↦ α (γ (r, s)) ![d2 r s]
    have hF : ContDiff ℝ smoothTop (Function.uncurry F) := by
      have heq : Function.uncurry F = fun p : ℝ × ℝ ↦
          ((form1ToCLM n)
            (α (γ p))) (torVec n (Function.update (Function.update w j p.1) k p.2) k) := by
        ext ⟨r, s⟩; simp only [Function.uncurry, F, hd2]
        rfl
      rw [heq]
      refine ContDiff.clm_apply ((form1ToCLM n).contDiff.comp (hα.comp hγ)) ?_
      refine (contDiff_const (c := (0 : E3))).prodMk (contDiff_pi.mpr fun l ↦ ?_)
      by_cases hlk : l = k
      · subst hlk
        have hl : (fun p : ℝ × ℝ ↦ (Pi.single l (unitCircD (Function.update
            (Function.update w j p.1) l p.2 l)) : Fin (2 * n - 2) → E2) l) =
            fun p ↦ unitCircD p.2 := funext fun _ ↦ by simp
        change ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ (Pi.single l _ : Fin _ → E2) l)
        rw [hl]
        exact contDiff_vec2 (Real.contDiff_sin.neg.comp contDiff_snd)
          (Real.contDiff_cos.comp contDiff_snd)
      · have hl : (fun p : ℝ × ℝ ↦ (Pi.single k (unitCircD (Function.update
            (Function.update w j p.1) k p.2 k)) : Fin (2 * n - 2) → E2) l) = fun _ ↦ 0 :=
          funext fun _ ↦ by simp [hlk]
        change ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ (Pi.single k _ : Fin _ → E2) l)
        rw [hl]; exact contDiff_const
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), F r s
    have hId : ∀ r, HasDerivAt I 0 r := by
      intro r
      have hd := hasDerivAt_param_intervalIntegral hF 0 (2 * Real.pi) r
      have hpoint : ∀ s, deriv (fun τ ↦ F τ s) r =
          deriv (fun τ ↦ α (γ (r, τ)) ![d1 r τ]) s := by
        intro s
        have hpb := pullback_extDeriv_one hα hγ r s
        have h0 : extDeriv α (γ (r, s)) ![d1 r s, d2 r s] = 0 :=
          hcl _ (coverMap_mem norm_northPole _) _ _
            (hd1 r s ▸ isTangent_torVec _ _ _) (hd2 r s ▸ isTangent_torVec _ _ _)
        linarith
      simp_rw [hpoint] at hd
      let G : ℝ → ℝ := fun s ↦ α (γ (r, s)) ![d1 r s]
      have hGs : ContDiff ℝ smoothTop G := by
        have heq : G = fun s ↦
            ((form1ToCLM n)
              (α (γ (r, s)))) (d1 r s) := by
          ext s; rfl
        rw [heq]
        refine ContDiff.clm_apply ((form1ToCLM n).contDiff.comp
          (hα.comp (hγ.comp ((contDiff_const (c := r)).prodMk contDiff_id)))) ?_
        have hd1c : ∀ s, d1 r s = ((0 : E3), Pi.single j (unitCircD r)) :=
          fun s ↦ by rw [hd1]; simp [torVec, Function.update_of_ne hjk]
        have hce : (fun s ↦ d1 r s) =
            fun _ : ℝ ↦ ((0 : E3), (Pi.single j (unitCircD r) : Fin (2 * n - 2) → E2)) :=
          funext hd1c
        change ContDiff ℝ smoothTop (fun s ↦ d1 r s); rw [hce]; exact contDiff_const
      have hftc : (∫ s in (0 : ℝ)..(2 * Real.pi), deriv G s) = G (2 * Real.pi) - G 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hGs.differentiable smoothTop_ne_zero s).hasDerivAt)
          (((contDiff_deriv_top hGs)).continuous.intervalIntegrable _ _)
      have hper : G (2 * Real.pi) = G 0 := by
        have hgper : γ (r, 2 * Real.pi) = γ (r, 0) := by
          simp only [γ, coverMap, Prod.mk.injEq, true_and]
          refine funext fun l ↦ ?_
          by_cases hlk : l = k
          · subst hlk; simpa using unitCirc_add_two_pi 0
          · simp [hlk]
        have hdper : d1 r (2 * Real.pi) = d1 r 0 := by
          rw [hd1, hd1]; simp [torVec, Function.update_of_ne hjk]
        simp [G, hgper, hdper]
      rw [hftc, hper, sub_self] at hd
      exact hd
    have hc := is_const_of_deriv_eq_zero
      (fun r ↦ (hId r).differentiableAt) (fun r ↦ (hId r).deriv) 0 (w j)
    simpa [I, F, γ, hd2, Function.update_idem] using hc
  have hzero : ∀ (S : Finset (Fin (2 * n - 2))) (w : Fin (2 * n - 2) → ℝ),
      (∀ j ∉ S, j ≠ k → w j = 0) →
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        α (coverMap n northPole (Function.update w k s)) ![torVec n (Function.update w k s) k]) =
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        α (coverMap n northPole (Pi.single k s)) ![torVec n (Pi.single k s) k] := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro w hw
      congr 1; ext s
      have heq : Function.update w k s = Pi.single k s := funext fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, hw j (Finset.notMem_empty j) hjk]
      rw [heq]
    · intro j S hjS ih w hw
      by_cases hjk : j = k
      · refine ih w fun l hl hlk ↦ hw l ?_ hlk
        simp [Finset.mem_insert, hl, show l ≠ j from hjk ▸ hlk]
      · rw [← hstep w j hjk]
        refine ih (Function.update w j 0) fun l hl hlk ↦ ?_
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj, hw l (by simp [Finset.mem_insert, hlj, hl]) hlk]
  rw [hzero Finset.univ u (fun j hj _ ↦ (hj (Finset.mem_univ j)).elim), leePeriod, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Radial Poincare primitive in stereographic chart `σ_ε`. -/
private noncomputable def chartPrim {n : ℕ} (α : DiffForm n 1) (ε : ℝ)
    (y : ℝ × ℝ) (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    α (coverMap n (stereo ε (s * y.1, s * y.2)) u)
      ![sphVec n (deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s)]

private lemma contDiff_chartPrim {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α) (ε : ℝ) :
    ContDiff ℝ smoothTop
      (fun q : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ chartPrim α ε q.1 q.2) := by
  refine contDiff_param_intervalIntegral (E := (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) (F := ℝ)
    (f := fun p : ((ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) × ℝ ↦
      α (coverMap n (stereo ε (p.2 * p.1.1.1, p.2 * p.1.1.2)) p.1.2)
        ![sphVec n (deriv (fun τ ↦ stereo ε (τ * p.1.1.1, τ * p.1.1.2)) p.2)]) ?_ 0 1
  let mapS : ((ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) × ℝ → E3 :=
    fun p ↦ stereo ε (p.2 * p.1.1.1, p.2 * p.1.1.2)
  have hmapS : ContDiff ℝ smoothTop mapS :=
    (contDiff_stereo ε).comp
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))
  let dmapS : ((ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) × ℝ → E3 :=
    fun p ↦ fderiv ℝ (stereo ε) (p.2 * p.1.1.1, p.2 * p.1.1.2) p.1.1
  have hd_eq : ∀ p : ((ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) × ℝ,
      deriv (fun τ ↦ stereo ε (τ * p.1.1.1, τ * p.1.1.2)) p.2 = dmapS p := fun p ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ * p.1.1.1, τ * p.1.1.2)) p.1.1 p.2 := by
      simpa using hdProd ((hasDerivAt_id' p.2).mul_const p.1.1.1)
        ((hasDerivAt_id' p.2).mul_const p.1.1.2)
    have hst : HasFDerivAt (stereo ε) (fderiv ℝ (stereo ε) (p.2 * p.1.1.1, p.2 * p.1.1.2))
        (p.2 * p.1.1.1, p.2 * p.1.1.2) :=
      ((contDiff_stereo ε).differentiable smoothTop_ne_zero _).hasFDerivAt
    exact (hst.comp_hasDerivAt p.2 hlin).deriv
  have hdmapS : ContDiff ℝ smoothTop dmapS :=
    ContDiff.clm_apply ((contDiff_fderiv_top (contDiff_stereo ε)).comp
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
      (contDiff_fst.comp contDiff_fst)
  have heq : (fun p : ((ℝ × ℝ) × (Fin (2 * n - 2) → ℝ)) × ℝ ↦
      α (coverMap n (stereo ε (p.2 * p.1.1.1, p.2 * p.1.1.2)) p.1.2)
        ![sphVec n (deriv (fun τ ↦ stereo ε (τ * p.1.1.1, τ * p.1.1.2)) p.2)]) =
      fun p ↦ (form1ToCLM n (α (coverMap n (mapS p) p.1.2))) (sphVec n (dmapS p)) :=
    funext fun p ↦ by rw [hd_eq p]; rfl
  rw [heq]
  exact ContDiff.clm_apply ((form1ToCLM n).contDiff.comp (hα.comp ((contDiff_coverMap n).comp
      (hmapS.prodMk (contDiff_snd.comp contDiff_fst)))))
    (hdmapS.prodMk (contDiff_const (c := (0 : Fin (2 * n - 2) → E2))))

private lemma chartPrim_zero {n : ℕ} (α : DiffForm n 1) (ε : ℝ) (u : Fin (2 * n - 2) → ℝ) :
    chartPrim α ε (0, 0) u = 0 := by
  have hd : ∀ s, deriv (fun τ : ℝ ↦ stereo ε (τ * 0, τ * 0)) s = 0 := by
    intro s; simp only [mul_zero]; exact deriv_const s (stereo ε (0, 0))
  have hv : ∀ s, α (coverMap n (stereo ε (s * 0, s * 0)) u)
      ![sphVec n (deriv (fun τ : ℝ ↦ stereo ε (τ * 0, τ * 0)) s)] = 0 := by
    intro s; rw [hd s]; exact form1_zero (α _)
  simp only [chartPrim, hv, intervalIntegral.integral_zero]

private lemma chartPrim_hasDeriv_curve {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {ε : ℝ} (hε : ε ^ 2 = 1)
    {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ smoothTop c) (u : Fin (2 * n - 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ chartPrim α ε (c t) u)
      (α (coverMap n (stereo ε (c t₀)) u)
        ![sphVec n (deriv (fun t ↦ stereo ε (c t)) t₀)]) t₀ := by
  let γ : ℝ × ℝ → AmbientSpace n :=
    fun p ↦ coverMap n (stereo ε (p.2 * (c p.1).1, p.2 * (c p.1).2)) u
  have hγ : ContDiff ℝ smoothTop γ :=
    (contDiff_coverMap n).comp
      (((contDiff_stereo ε).comp
        ((contDiff_snd.mul (contDiff_fst.comp (hc.comp contDiff_fst))).prodMk
          (contDiff_snd.mul (contDiff_snd.comp (hc.comp contDiff_fst))))).prodMk
        (contDiff_const (c := u)))
  let F : ℝ → ℝ → ℝ := fun t s ↦ α (γ (t, s)) ![deriv (fun τ ↦ γ (t, τ)) s]
  have hF_eq : ∀ t s, F t s = α (coverMap n (stereo ε (s * (c t).1, s * (c t).2)) u)
      ![sphVec n (deriv (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2)) s)] := by
    intro t s
    have hcs : HasDerivAt (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2))
        (deriv (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2)) s) s :=
      (((contDiff_stereo ε).comp ((contDiff_id.mul contDiff_const).prodMk
        (contDiff_id.mul contDiff_const))).differentiable smoothTop_ne_zero s).hasDerivAt
    simp only [F, γ, (hasDerivAt_coverMap_sph n hcs u).deriv]
  have hF : ContDiff ℝ smoothTop (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : ℝ × ℝ ↦
        (form1ToCLM n (α (γ p)))
          (sphVec n (fderiv ℝ (stereo ε) (p.2 * (c p.1).1, p.2 * (c p.1).2) (c p.1))) := by
      ext ⟨t, s⟩
      have hlin : HasDerivAt (fun τ : ℝ ↦ (τ * (c t).1, τ * (c t).2)) (c t) s := by
        simpa using hdProd ((hasDerivAt_id' s).mul_const (c t).1)
          ((hasDerivAt_id' s).mul_const (c t).2)
      have hst : HasFDerivAt (stereo ε) (fderiv ℝ (stereo ε) (s * (c t).1, s * (c t).2))
          (s * (c t).1, s * (c t).2) :=
        ((contDiff_stereo ε).differentiable smoothTop_ne_zero _).hasFDerivAt
      have hds : deriv (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2)) s =
          fderiv ℝ (stereo ε) (s * (c t).1, s * (c t).2) (c t) :=
        HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (τ * (c t).1, τ * (c t).2))
          s hst hlin)
      simp only [Function.uncurry, hF_eq, hds]; rfl
    rw [heq]
    have hfdS : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦
        fderiv ℝ (stereo ε) (p.2 * (c p.1).1, p.2 * (c p.1).2) (c p.1)) :=
      ContDiff.clm_apply ((contDiff_fderiv_top (contDiff_stereo ε)).comp
        ((contDiff_snd.mul (contDiff_fst.comp (hc.comp contDiff_fst))).prodMk
          (contDiff_snd.mul (contDiff_snd.comp (hc.comp contDiff_fst))))) (hc.comp contDiff_fst)
    exact ContDiff.clm_apply ((form1ToCLM n).contDiff.comp (hα.comp hγ))
      (hfdS.prodMk (contDiff_const (c := (0 : Fin (2 * n - 2) → E2))))
  have hd := hasDerivAt_param_intervalIntegral hF 0 1 t₀
  have htan1 : ∀ t s, IsTangent n (γ (t, s)) (deriv (fun τ ↦ γ (τ, s)) t) := by
    intro t s
    let cs : ℝ → E3 := fun τ ↦ stereo ε (s * (c τ).1, s * (c τ).2)
    have hcs : ContDiff ℝ smoothTop cs :=
      (contDiff_stereo ε).comp
        ((contDiff_const.mul (contDiff_fst.comp hc)).prodMk
          (contDiff_const.mul (contDiff_snd.comp hc)))
    have hcd : HasDerivAt cs (deriv cs t) t := (hcs.differentiable smoothTop_ne_zero t).hasDerivAt
    have hgd := (hasDerivAt_coverMap_sph n hcd u).deriv
    change IsTangent n (coverMap n (cs t) u) (deriv (fun τ ↦ coverMap n (cs τ) u) t)
    rw [hgd]
    refine isTangent_sphVec ?_ u
    have hconst : (fun τ ↦ inner ℝ (cs τ) (cs τ)) = fun _ ↦ (1 : ℝ) := by
      ext τ; rw [real_inner_self_eq_norm_sq, norm_stereo hε, one_pow]
    have hi : HasDerivAt (fun τ ↦ inner ℝ (cs τ) (cs τ))
        (inner ℝ (cs t) (deriv cs t) + inner ℝ (deriv cs t) (cs t)) t := hcd.inner ℝ hcd
    have hisym : inner ℝ (deriv cs t) (cs t) = inner ℝ (cs t) (deriv cs t) := real_inner_comm _ _
    have h0 : HasDerivAt (fun τ ↦ inner ℝ (cs τ) (cs τ)) 0 t := by
      rw [hconst]; exact hasDerivAt_const t 1
    linarith [hi.unique h0, hisym]
  have htan2 : ∀ t s, IsTangent n (γ (t, s)) (deriv (fun τ ↦ γ (t, τ)) s) := by
    intro t s
    have hcs : HasDerivAt (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2))
        (deriv (fun τ ↦ stereo ε (τ * (c t).1, τ * (c t).2)) s) s :=
      (((contDiff_stereo ε).comp ((contDiff_id.mul contDiff_const).prodMk
        (contDiff_id.mul contDiff_const))).differentiable smoothTop_ne_zero s).hasDerivAt
    simp only [γ, (hasDerivAt_coverMap_sph n hcs u).deriv]
    exact isTangent_sphVec (inner_stereo_radial hε (c t) s) u
  have hpoint : ∀ s, deriv (fun t ↦ F t s) t₀ =
      deriv (fun s ↦ α (γ (t₀, s)) ![deriv (fun τ ↦ γ (τ, s)) t₀]) s := by
    intro s
    have hpb := pullback_extDeriv_one hα hγ t₀ s
    have h0 : extDeriv α (γ (t₀, s))
        ![deriv (fun τ ↦ γ (τ, s)) t₀, deriv (fun τ ↦ γ (t₀, τ)) s] = 0 :=
      hcl _ (coverMap_mem (norm_stereo hε _) u) _ _ (htan1 t₀ s) (htan2 t₀ s)
    linarith
  simp_rw [hpoint] at hd
  let G : ℝ → ℝ := fun s ↦ α (γ (t₀, s)) ![deriv (fun τ ↦ γ (τ, s)) t₀]
  have hGs : ContDiff ℝ smoothTop G := by
    have heq : G = fun s ↦
        ((form1ToCLM n)
          (α (γ (t₀, s)))) (fderiv ℝ γ (t₀, s) (1, 0)) := by
      ext s
      have h1 : deriv (fun τ ↦ γ (τ, s)) t₀ = fderiv ℝ γ (t₀, s) (1, 0) := by
        have hg1 : HasFDerivAt γ (fderiv ℝ γ (t₀, s)) (t₀, s) :=
          (hγ.differentiable smoothTop_ne_zero (t₀, s)).hasFDerivAt
        exact (hg1.comp_hasDerivAt t₀ (hdProd (hasDerivAt_id' t₀) (hasDerivAt_const t₀ s))).deriv
      simp only [G, h1]; rfl
    rw [heq]
    let ev10 : (ℝ × ℝ →L[ℝ] AmbientSpace n) →L[ℝ] AmbientSpace n :=
      ContinuousLinearMap.apply ℝ (AmbientSpace n) (1, 0)
    exact contDiff_clm_apply_pair
      ((((form1ToCLM n)).contDiff.comp
        (hα.comp (hγ.comp ((contDiff_const (c := (_ : ℝ))).prodMk contDiff_id)))).prodMk
        (ev10.contDiff.comp ((contDiff_fderiv_top hγ).comp (contDiff_const.prodMk contDiff_id))))
  have hftc : (∫ s in (0 : ℝ)..1, deriv G s) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hGs.differentiable smoothTop_ne_zero s).hasDerivAt)
      (((contDiff_deriv_top hGs)).continuous.intervalIntegrable 0 1)
  have hG0 : G 0 = 0 := by
    have hd0 : deriv (fun τ ↦ γ (τ, 0)) t₀ = 0 := by
      simp only [γ, zero_mul]; exact deriv_const t₀ _
    simp only [G, hd0]; simpa [sphVec] using form1_zero (α _)
  have hG1 : G 1 = α (coverMap n (stereo ε (c t₀)) u)
      ![sphVec n (deriv (fun t ↦ stereo ε (c t)) t₀)] := by
    have hcd : HasDerivAt (fun t ↦ stereo ε (c t)) (deriv (fun t ↦ stereo ε (c t)) t₀) t₀ :=
      (((contDiff_stereo ε).comp hc).differentiable smoothTop_ne_zero t₀).hasDerivAt
    simp only [G, γ, one_mul, (hasDerivAt_coverMap_sph n hcd u).deriv]
  rw [hftc, hG0, sub_zero, hG1] at hd
  simpa only [chartPrim, ← hF_eq] using hd

private lemma chartPrim_hasDeriv_tor {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {ε : ℝ} (hε : ε ^ 2 = 1)
    (y : ℝ × ℝ) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    HasDerivAt (fun τ ↦ chartPrim α ε y (Function.update u k τ))
      (α (coverMap n (stereo ε y) u) ![torVec n u k] -
        α (coverMap n (stereo ε (0, 0)) u) ![torVec n u k]) (u k) := by
  let γ : ℝ × ℝ → AmbientSpace n :=
    fun p ↦ coverMap n (stereo ε (p.2 * y.1, p.2 * y.2)) (Function.update u k p.1)
  have hγ : ContDiff ℝ smoothTop γ := by
    refine (contDiff_coverMap n).comp
      (((contDiff_stereo ε).comp
        ((contDiff_snd.mul contDiff_const).prodMk
          (contDiff_snd.mul contDiff_const))).prodMk
        (contDiff_update_fun k (contDiff_const (c := u)) contDiff_fst))
  let F : ℝ → ℝ → ℝ := fun τ s ↦ α (γ (τ, s)) ![deriv (fun r ↦ γ (τ, r)) s]
  have hF_eq : ∀ τ s, F τ s =
      α (coverMap n (stereo ε (s * y.1, s * y.2)) (Function.update u k τ))
        ![sphVec n (deriv (fun r ↦ stereo ε (r * y.1, r * y.2)) s)] := by
    intro τ s
    have hcs : HasDerivAt (fun r ↦ stereo ε (r * y.1, r * y.2))
        (deriv (fun r ↦ stereo ε (r * y.1, r * y.2)) s) s :=
      (((contDiff_stereo ε).comp ((contDiff_id.mul contDiff_const).prodMk
        (contDiff_id.mul contDiff_const))).differentiable smoothTop_ne_zero s).hasDerivAt
    simp only [F, γ, (hasDerivAt_coverMap_sph n hcs _).deriv]
  have hF : ContDiff ℝ smoothTop (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : ℝ × ℝ ↦
        ((form1ToCLM n) (α (γ p)))
          (fderiv ℝ γ p (0, 1)) := by
      ext ⟨τ, s⟩
      have h1 : deriv (fun r ↦ γ (τ, r)) s = fderiv ℝ γ (τ, s) (0, 1) := by
        have hg1 : HasFDerivAt γ (fderiv ℝ γ (τ, s)) (τ, s) :=
          (hγ.differentiable smoothTop_ne_zero (τ, s)).hasFDerivAt
        exact (hg1.comp_hasDerivAt s (hdProd (hasDerivAt_const s τ) (hasDerivAt_id' s))).deriv
      simp only [Function.uncurry, F, h1]; rfl
    rw [heq]
    let ev01 : (ℝ × ℝ →L[ℝ] AmbientSpace n) →L[ℝ] AmbientSpace n :=
      ContinuousLinearMap.apply ℝ (AmbientSpace n) (0, 1)
    exact ContDiff.clm_apply ((form1ToCLM n).contDiff.comp (hα.comp hγ))
      (ev01.contDiff.comp (contDiff_fderiv_top hγ))
  have hd := hasDerivAt_param_intervalIntegral hF 0 1 (u k)
  have hd1 : ∀ τ s, deriv (fun r ↦ γ (r, s)) τ =
      torVec n (Function.update u k τ) k := fun τ s ↦
    (hasDerivAt_coverMap_tor n (stereo ε (s * y.1, s * y.2)) u k τ).deriv
  have hpoint : ∀ s, deriv (fun τ ↦ F τ s) (u k) =
      deriv (fun s ↦ α (γ (u k, s)) ![deriv (fun r ↦ γ (r, s)) (u k)]) s := by
    intro s
    have hpb := pullback_extDeriv_one hα hγ (u k) s
    have hcs : HasDerivAt (fun r ↦ stereo ε (r * y.1, r * y.2))
        (deriv (fun r ↦ stereo ε (r * y.1, r * y.2)) s) s :=
      (((contDiff_stereo ε).comp ((contDiff_id.mul contDiff_const).prodMk
        (contDiff_id.mul contDiff_const))).differentiable smoothTop_ne_zero s).hasDerivAt
    have h0 : extDeriv α (γ (u k, s))
        ![deriv (fun r ↦ γ (r, s)) (u k), deriv (fun r ↦ γ (u k, r)) s] = 0 :=
      hcl _ (coverMap_mem (norm_stereo hε _) _) _ _
        (by rw [hd1 (u k) s]; exact isTangent_torVec _ _ k)
        (by
          have hd2s : deriv (fun r ↦ γ (u k, r)) s =
              sphVec n (deriv (fun r ↦ stereo ε (r * y.1, r * y.2)) s) :=
            (hasDerivAt_coverMap_sph n hcs (Function.update u k (u k))).deriv
          rw [hd2s]; exact isTangent_sphVec (inner_stereo_radial hε y s) _)
    linarith
  simp_rw [hpoint] at hd
  let G : ℝ → ℝ := fun s ↦ α (γ (u k, s)) ![deriv (fun r ↦ γ (r, s)) (u k)]
  have hGs : ContDiff ℝ smoothTop G := by
    have heq : G = fun s ↦
        ((form1ToCLM n)
          (α (γ (u k, s)))) (torVec n u k) := by
      ext s; simp only [G, hd1, Function.update_eq_self]; rfl
    rw [heq]
    exact ContDiff.clm_apply ((form1ToCLM n).contDiff.comp
        (hα.comp (hγ.comp ((contDiff_const (c := u k)).prodMk contDiff_id))))
      (contDiff_const (c := torVec n u k))
  have hftc : (∫ s in (0 : ℝ)..1, deriv G s) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hGs.differentiable smoothTop_ne_zero s).hasDerivAt)
      (((contDiff_deriv_top hGs)).continuous.intervalIntegrable 0 1)
  rw [hftc] at hd
  have hsub : G 1 - G 0 = α (coverMap n (stereo ε y) u) ![torVec n u k] -
      α (coverMap n (stereo ε (0, 0)) u) ![torVec n u k] := by
    simp only [G, γ, hd1, Function.update_eq_self, one_mul, zero_mul]
  rw [hsub] at hd
  exact (show (fun τ ↦ ∫ s in (0 : ℝ)..1, F τ s) =
    fun τ ↦ chartPrim α ε y (Function.update u k τ) from
      funext fun τ ↦ congrArg (fun g ↦ ∫ s in (0 : ℝ)..1, g s) (funext (hF_eq τ))) ▸ hd

private noncomputable def plusPrim {n : ℕ} (α : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  chartPrim α 1 (stereoInv 1 p) u

private noncomputable def minusPrim {n : ℕ} (α : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  chartPrim α (-1) (stereoInv (-1) p) u +
    chartPrim α 1 (1, 0) u - chartPrim α (-1) (1, 0) u

private lemma plusPrim_eq_minusPrim {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : ‖p‖ = 1) (hlo : -1 < p 2) (hhi : p 2 < 1)
    (u : Fin (2 * n - 2) → ℝ) :
    plusPrim α p u = minusPrim α p u := by
  have hdiff_sph : ∀ (ϑ φ : ℝ), 0 < ϑ → ϑ < Real.pi →
      plusPrim α (sphMap ϑ φ) u = minusPrim α (sphMap ϑ φ) u := by
    have hcos : ∀ ϑ, 0 < ϑ → ϑ < Real.pi → -1 < Real.cos ϑ ∧ Real.cos ϑ < 1 := by
      intro ϑ h0 hpi
      refine ⟨?_, ?_⟩
      · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
      · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0
    have hφ_const : ∀ ϑ, 0 < ϑ → ϑ < Real.pi → ∀ φ,
        plusPrim α (sphMap ϑ φ) u - minusPrim α (sphMap ϑ φ) u =
          plusPrim α (sphMap ϑ 0) u - minusPrim α (sphMap ϑ 0) u := by
      intro ϑ h0 hpi φ
      have ⟨hc1, hc2⟩ := hcos ϑ h0 hpi
      let cP : ℝ → ℝ × ℝ := fun s ↦ stereoInv 1 (sphMap ϑ s)
      let cM : ℝ → ℝ × ℝ := fun s ↦ stereoInv (-1) (sphMap ϑ s)
      have hsp_φ : ContDiff ℝ smoothTop (fun s : ℝ ↦ sphMap ϑ s) :=
        contDiff_vec3 (contDiff_const.mul Real.contDiff_cos)
          (contDiff_const.mul Real.contDiff_sin) contDiff_const
      have hcP : ContDiff ℝ smoothTop cP :=
        contDiff_stereoInv_comp (E := ℝ) 1 hsp_φ fun _ ↦ by simp [sphMap, vec3_2]; linarith
      have hcM : ContDiff ℝ smoothTop cM :=
        contDiff_stereoInv_comp (E := ℝ) (-1) hsp_φ fun _ ↦ by simp [sphMap, vec3_2]; linarith
      have hd : ∀ s, HasDerivAt (fun τ ↦ plusPrim α (sphMap ϑ τ) u - minusPrim α (sphMap ϑ τ) u)
          0 s := by
        intro s
        have h1 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (1 : ℝ) ^ 2 = 1) hcP u s
        have h2 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (-1 : ℝ) ^ 2 = 1) hcM u s
        have hs1 : (fun τ ↦ stereo 1 (cP τ)) = fun τ ↦ sphMap ϑ τ := by
          ext τ : 1; exact stereo_stereoInv (by norm_num) (norm_sphMap ϑ τ)
            (by simp [sphMap, vec3_2]; linarith)
        have hs2 : (fun τ ↦ stereo (-1) (cM τ)) = fun τ ↦ sphMap ϑ τ := by
          ext τ : 1; exact stereo_stereoInv (by norm_num) (norm_sphMap ϑ τ)
            (by simp [sphMap, vec3_2]; linarith)
        simp only [hs1] at h1; simp only [hs2] at h2
        rw [congrFun hs1 s] at h1; rw [congrFun hs2 s] at h2
        let val := α (coverMap n (sphMap ϑ s) u) ![sphVec n (deriv (fun τ ↦ sphMap ϑ τ) s)]
        have h1' : HasDerivAt (fun τ ↦ plusPrim α (sphMap ϑ τ) u) val s := h1
        have h2' : HasDerivAt (fun τ ↦ minusPrim α (sphMap ϑ τ) u) val s :=
          (h2.add_const (chartPrim α 1 (1, 0) u)).sub_const (chartPrim α (-1) (1, 0) u)
        have h12 : HasDerivAt (fun τ ↦ plusPrim α (sphMap ϑ τ) u - minusPrim α (sphMap ϑ τ) u)
            (val - val) s := h1'.sub h2'
        rwa [sub_self] at h12
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) φ 0
    intro ϑ φ h0 hpi
    suffices h0eq : plusPrim α (sphMap ϑ 0) u - minusPrim α (sphMap ϑ 0) u = 0 by
      linarith [hφ_const ϑ h0 hpi φ]
    have hdϑ : ∀ t ∈ Ioo 0 Real.pi,
        HasDerivAt (fun τ ↦ plusPrim α (sphMap τ 0) u - minusPrim α (sphMap τ 0) u) 0 t := by
      intro t ⟨ht0, htpi⟩
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ⟨ht0, htpi⟩
      -- reparametrize smoothly from ℝ into Ioo 0 π around t
      let ψ : ℝ → ℝ := fun r ↦ t + (δ / 2) * Real.sin (r - t)
      have hψ_mem : ∀ r, ψ r ∈ Ioo 0 Real.pi := fun r ↦ by
        apply hsub; rw [Metric.mem_ball, Real.dist_eq]
        have := Real.abs_sin_le_one (r - t)
        simp only [ψ, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
        nlinarith
      have hψ_s : ContDiff ℝ smoothTop ψ :=
        contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
          (contDiff_id.sub contDiff_const)))
      have hψ_d : HasDerivAt ψ (δ / 2) t := by
        have := (((hasDerivAt_id' t).sub_const t).sin.const_mul (δ / 2)).const_add t
        simpa [ψ] using this
      let cP : ℝ → ℝ × ℝ := fun r ↦ stereoInv 1 (sphMap (ψ r) 0)
      let cM : ℝ → ℝ × ℝ := fun r ↦ stereoInv (-1) (sphMap (ψ r) 0)
      have hsp_ψ : ContDiff ℝ smoothTop (fun r : ℝ ↦ sphMap (ψ r) 0) :=
        contDiff_vec3 ((Real.contDiff_sin.comp hψ_s).mul contDiff_const)
          ((Real.contDiff_sin.comp hψ_s).mul contDiff_const) (Real.contDiff_cos.comp hψ_s)
      have hcP : ContDiff ℝ smoothTop cP := contDiff_stereoInv_comp (E := ℝ) 1 hsp_ψ fun r ↦ by
        have := (hcos (ψ r) (hψ_mem r).1 (hψ_mem r).2).1; simp [sphMap, vec3_2]; linarith
      have hcM : ContDiff ℝ smoothTop cM := contDiff_stereoInv_comp (E := ℝ) (-1) hsp_ψ fun r ↦ by
        have := (hcos (ψ r) (hψ_mem r).1 (hψ_mem r).2).2; simp [sphMap, vec3_2]; linarith
      have h1 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (1 : ℝ) ^ 2 = 1) hcP u t
      have h2 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (-1 : ℝ) ^ 2 = 1) hcM u t
      have hs1 : (fun r ↦ stereo 1 (cP r)) = fun r ↦ sphMap (ψ r) 0 := by
        ext r : 1; exact stereo_stereoInv (by norm_num) (norm_sphMap _ 0) (by
          have := (hcos (ψ r) (hψ_mem r).1 (hψ_mem r).2).1; simp [sphMap, vec3_2]; linarith)
      have hs2 : (fun r ↦ stereo (-1) (cM r)) = fun r ↦ sphMap (ψ r) 0 := by
        ext r : 1; exact stereo_stereoInv (by norm_num) (norm_sphMap _ 0) (by
          have := (hcos (ψ r) (hψ_mem r).1 (hψ_mem r).2).2; simp [sphMap, vec3_2]; linarith)
      simp only [hs1] at h1; simp only [hs2] at h2
      let D : ℝ → ℝ := fun τ ↦ plusPrim α (sphMap τ 0) u - minusPrim α (sphMap τ 0) u
      have hDψ : HasDerivAt (D ∘ ψ) 0 t := by
        rw [congrFun hs1 t] at h1; rw [congrFun hs2 t] at h2
        let val := α (coverMap n (sphMap (ψ t) 0) u)
          ![sphVec n (deriv (fun r ↦ sphMap (ψ r) 0) t)]
        have h1' : HasDerivAt (fun r ↦ plusPrim α (sphMap (ψ r) 0) u) val t := h1
        have h2' : HasDerivAt (fun r ↦ minusPrim α (sphMap (ψ r) 0) u) val t :=
          (h2.add_const (chartPrim α 1 (1, 0) u)).sub_const (chartPrim α (-1) (1, 0) u)
        have h12 : HasDerivAt (D ∘ ψ) (val - val) t := h1'.sub h2'
        rwa [sub_self] at h12
      have hDt : DifferentiableAt ℝ D t := by
        have hsp_t : ContDiffAt ℝ smoothTop (fun τ : ℝ ↦ sphMap τ 0) t :=
          (contDiff_vec3 (Real.contDiff_sin.mul contDiff_const)
            (Real.contDiff_sin.mul contDiff_const) Real.contDiff_cos).contDiffAt
        have hpt : 1 + (1 : ℝ) * (sphMap t 0) 2 ≠ 0 := by
          simp [sphMap, vec3_2]; linarith [(hcos t ht0 htpi).1]
        have hmt : 1 + (-1 : ℝ) * (sphMap t 0) 2 ≠ 0 := by
          simp [sphMap, vec3_2]; linarith [(hcos t ht0 htpi).2]
        let GP : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) → ℝ := fun q ↦ chartPrim α 1 q.1 q.2
        let GM : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) → ℝ := fun q ↦ chartPrim α (-1) q.1 q.2
        let HP : ℝ → (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) := fun τ ↦ (stereoInv 1 (sphMap τ 0), u)
        let HM : ℝ → (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) := fun τ ↦ (stereoInv (-1) (sphMap τ 0), u)
        have hdP : DifferentiableAt ℝ GP (HP t) :=
          (contDiff_chartPrim hα 1).differentiable smoothTop_ne_zero (HP t)
        have hdM : DifferentiableAt ℝ GM (HM t) :=
          (contDiff_chartPrim hα (-1)).differentiable smoothTop_ne_zero (HM t)
        have hiP : DifferentiableAt ℝ HP t :=
          ((contDiffAt_stereoInv_comp 1 hsp_t hpt).differentiableAt smoothTop_ne_zero).prodMk
            (differentiableAt_const u)
        have hiM : DifferentiableAt ℝ HM t :=
          ((contDiffAt_stereoInv_comp (-1) hsp_t hmt).differentiableAt smoothTop_ne_zero).prodMk
            (differentiableAt_const u)
        exact (hdP.comp t hiP).sub
          (((hdM.comp t hiM).add (differentiableAt_const _)).sub (differentiableAt_const _))
      have hψt : ψ t = t := by simp [ψ]
      have hchain : HasDerivAt (D ∘ ψ) (deriv D t * (δ / 2)) t := by
        have hd0 : HasDerivAt D (deriv D t) (ψ t) := by rw [hψt]; exact hDt.hasDerivAt
        exact hd0.comp t hψ_d
      have hzero : deriv D t = 0 := by
        have := hchain.unique hDψ; nlinarith [half_pos hδ]
      have hres := hDt.hasDerivAt
      rwa [hzero] at hres
    let D0 : ℝ → ℝ := fun τ ↦ plusPrim α (sphMap τ 0) u - minusPrim α (sphMap τ 0) u
    have hconst := (convex_Ioo 0 Real.pi).is_const_of_fderivWithin_eq_zero (f := D0)
      (fun t ht ↦ (hdϑ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht) (hdϑ t ht).differentiableAt,
          (hdϑ t ht).hasFDerivAt.fderiv]
        ext; simp)
      (⟨by positivity, by linarith [Real.pi_pos]⟩ : Real.pi / 2 ∈ Ioo 0 Real.pi) ⟨h0, hpi⟩
    have heq_mid : plusPrim α (sphMap (Real.pi / 2) 0) u -
        minusPrim α (sphMap (Real.pi / 2) 0) u = 0 := by
      have hsi1 : stereoInv 1 (sphMap (Real.pi / 2) 0) = (1, 0) := by
        simp [stereoInv, sphMap, vec3_0, vec3_1, vec3_2]
      have hsi2 : stereoInv (-1) (sphMap (Real.pi / 2) 0) = (1, 0) := by
        simp [stereoInv, sphMap, vec3_0, vec3_1, vec3_2]
      simp [plusPrim, minusPrim, hsi1, hsi2]
    linarith
  -- express p as sphMap ϑ φ with ϑ = arccos (p 2) ∈ (0, π)
  let ϑ := Real.arccos (p 2)
  have hϑ0 : 0 < ϑ := Real.arccos_pos.mpr hhi
  have hϑpi : ϑ < Real.pi := Real.arccos_lt_pi.mpr hlo
  have hsin : Real.sin ϑ = Real.sqrt (1 - p 2 ^ 2) := Real.sin_arccos (p 2)
  have hsin_pos : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑ0 hϑpi
  have hr2 : (p 0 / Real.sin ϑ) ^ 2 + (p 1 / Real.sin ϑ) ^ 2 = 1 := by
    have hsq := norm_sq_vec3 p; rw [hp, one_pow] at hsq
    have hs2 : Real.sin ϑ ^ 2 = 1 - p 2 ^ 2 := by
      rw [hsin, Real.sq_sqrt (by nlinarith)]
    field_simp; linarith
  obtain ⟨φ, hcosφ, hsinφ⟩ : ∃ φ : ℝ, Real.cos φ = p 0 / Real.sin ϑ ∧
      Real.sin φ = p 1 / Real.sin ϑ := by
    let a := p 0 / Real.sin ϑ
    let b := p 1 / Real.sin ϑ
    have ha : a ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    by_cases hb : 0 ≤ b
    · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
      rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
    · push Not at hb
      refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith,
        Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]
  have hpsph : sphMap ϑ φ = p := by
    have hne := hsin_pos.ne'
    ext i; fin_cases i
    · simp [sphMap, vec3_0, hcosφ, mul_div_cancel₀ _ hne]
    · simp [sphMap, vec3_1, hsinφ, mul_div_cancel₀ _ hne]
    · simp [sphMap, vec3_2, ϑ, Real.cos_arccos hlo.le hhi.le]
  rw [← hpsph]
  exact hdiff_sph ϑ φ hϑ0 hϑpi

private noncomputable def spherePrim {n : ℕ} (α : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  if 0 ≤ p 2 then plusPrim α p u else minusPrim α p u

private lemma spherePrim_eq_plus {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : ‖p‖ = 1) (hp2 : -1 < p 2)
    (u : Fin (2 * n - 2) → ℝ) :
    spherePrim α p u = plusPrim α p u := by
  simp only [spherePrim]
  split_ifs with h
  · rfl
  · push Not at h
    exact (plusPrim_eq_minusPrim hα hcl hp hp2 (by linarith) u).symm

private lemma spherePrim_eq_minus {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : ‖p‖ = 1) (hp2 : p 2 < 1)
    (u : Fin (2 * n - 2) → ℝ) :
    spherePrim α p u = minusPrim α p u := by
  simp only [spherePrim]
  split_ifs with h
  · exact plusPrim_eq_minusPrim hα hcl hp (by linarith) hp2 u
  · rfl

private lemma contDiffOn_spherePrim_norm {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) :
    ContDiffOn ℝ smoothTop
      (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ spherePrim α (‖q.1‖⁻¹ • q.1) q.2)
      ({q | q.1 ≠ 0}) := by
  intro q₀ (hq₀ : q₀.1 ≠ 0)
  have hn0 : ‖‖q₀.1‖⁻¹ • q₀.1‖ = 1 := norm_smul_inv_norm hq₀
  have hnorm_s : ContDiffAt ℝ smoothTop (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ ‖q.1‖⁻¹ • q.1) q₀ :=
    ((contDiffAt_fst.norm ℝ hq₀).inv (norm_ne_zero_iff.mpr hq₀)).smul contDiffAt_fst
  by_cases hz : -1 < (‖q₀.1‖⁻¹ • q₀.1) 2
  · have hopen : IsOpen {q : E3 × (Fin (2 * n - 2) → ℝ) | q.1 ≠ 0 ∧ -1 < (‖q.1‖⁻¹ • q.1) 2} := by
      refine isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ ↦ ?_
      have hc : ContinuousAt (fun r : E3 × (Fin (2 * n - 2) → ℝ) ↦ (‖r.1‖⁻¹ • r.1) 2) q :=
        (contDiff_coord3 2).continuous.continuousAt.comp
          (((continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.mpr hq1)).smul continuousAt_fst))
      exact Filter.inter_mem ((isOpen_ne.preimage continuous_fst).mem_nhds hq1)
        (hc.preimage_mem_nhds (Ioi_mem_nhds hq2))
    have hP : ContDiffAt ℝ smoothTop
        (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ plusPrim α (‖q.1‖⁻¹ • q.1) q.2) q₀ := by
      have hsi : ContDiffAt ℝ smoothTop
          (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ stereoInv 1 (‖q.1‖⁻¹ • q.1)) q₀ :=
        contDiffAt_stereoInv_comp (E := E3 × (Fin (2 * n - 2) → ℝ)) 1 hnorm_s (by linarith)
      have hcp1 : ContDiffAt ℝ smoothTop
          (fun r : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ chartPrim α 1 r.1 r.2)
          (stereoInv 1 (‖q₀.1‖⁻¹ • q₀.1), q₀.2) := (contDiff_chartPrim hα 1).contDiffAt
      exact hcp1.comp q₀ (hsi.prodMk contDiffAt_snd)
    refine (hP.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen.mem_nhds ⟨hq₀, hz⟩] with q ⟨hq1, hq2⟩
    exact spherePrim_eq_plus hα hcl (norm_smul_inv_norm hq1) hq2 q.2
  · have hz' : (‖q₀.1‖⁻¹ • q₀.1) 2 < 1 := by linarith
    have hopen : IsOpen {q : E3 × (Fin (2 * n - 2) → ℝ) | q.1 ≠ 0 ∧ (‖q.1‖⁻¹ • q.1) 2 < 1} := by
      refine isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ ↦ ?_
      have hc : ContinuousAt (fun r : E3 × (Fin (2 * n - 2) → ℝ) ↦ (‖r.1‖⁻¹ • r.1) 2) q :=
        (contDiff_coord3 2).continuous.continuousAt.comp
          (((continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.mpr hq1)).smul continuousAt_fst))
      exact Filter.inter_mem ((isOpen_ne.preimage continuous_fst).mem_nhds hq1)
        (hc.preimage_mem_nhds (Iio_mem_nhds hq2))
    have hM : ContDiffAt ℝ smoothTop
        (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ minusPrim α (‖q.1‖⁻¹ • q.1) q.2) q₀ := by
      have hsi : ContDiffAt ℝ smoothTop
          (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ stereoInv (-1) (‖q.1‖⁻¹ • q.1)) q₀ :=
        contDiffAt_stereoInv_comp (E := E3 × (Fin (2 * n - 2) → ℝ)) (-1) hnorm_s (by linarith)
      have hcpM : ContDiffAt ℝ smoothTop
          (fun r : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ chartPrim α (-1) r.1 r.2)
          (stereoInv (-1) (‖q₀.1‖⁻¹ • q₀.1), q₀.2) := (contDiff_chartPrim hα (-1)).contDiffAt
      have hcp1e : ContDiffAt ℝ smoothTop
          (fun r : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ chartPrim α 1 r.1 r.2) ((1, 0), q₀.2) :=
        (contDiff_chartPrim hα 1).contDiffAt
      have hcpMe : ContDiffAt ℝ smoothTop
          (fun r : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ chartPrim α (-1) r.1 r.2) ((1, 0), q₀.2) :=
        (contDiff_chartPrim hα (-1)).contDiffAt
      exact ((hcpM.comp q₀ (hsi.prodMk contDiffAt_snd)).add
        (hcp1e.comp q₀ ((contDiffAt_const (c := ((1 : ℝ), (0 : ℝ)))).prodMk contDiffAt_snd))).sub
        (hcpMe.comp q₀ ((contDiffAt_const (c := ((1 : ℝ), (0 : ℝ)))).prodMk contDiffAt_snd))
    refine (hM.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen.mem_nhds ⟨hq₀, hz'⟩] with q ⟨hq1, hq2⟩
    exact spherePrim_eq_minus hα hcl (norm_smul_inv_norm hq1) hq2 q.2

private lemma contDiffAt_spherePrim_norm {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : p ≠ 0) (u : Fin (2 * n - 2) → ℝ) :
    ContDiffAt ℝ smoothTop
      (fun q : E3 × (Fin (2 * n - 2) → ℝ) ↦ spherePrim α (‖q.1‖⁻¹ • q.1) q.2) (p, u) :=
  (contDiffOn_spherePrim_norm hα hcl).contDiffAt
    ((isOpen_ne.preimage
      (continuous_fst : Continuous (Prod.fst : E3 × (Fin (2 * n - 2) → ℝ) → E3))).mem_nhds hp)

private lemma differentiableAt_spherePrim_left {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : p ≠ 0) (u : Fin (2 * n - 2) → ℝ) :
    DifferentiableAt ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p := by
  let G : E3 × (Fin (2 * n - 2) → ℝ) → ℝ := fun q ↦ spherePrim α (‖q.1‖⁻¹ • q.1) q.2
  let H : E3 → E3 × (Fin (2 * n - 2) → ℝ) := fun q ↦ (q, u)
  have hG : DifferentiableAt ℝ G (H p) :=
    (contDiffAt_spherePrim_norm hα hcl hp u).differentiableAt smoothTop_ne_zero
  have hH : DifferentiableAt ℝ H p := differentiableAt_id.prodMk (differentiableAt_const u)
  exact hG.comp p hH

private lemma spherePrim_northPole {n : ℕ} (α : DiffForm n 1) (u : Fin (2 * n - 2) → ℝ) :
    spherePrim α northPole u = 0 := by
  have hz : (0 : ℝ) ≤ northPole 2 := by simp [northPole, vec3_2]
  have hsi : stereoInv 1 northPole = (0, 0) := by
    simp [stereoInv, northPole, vec3_0, vec3_1, vec3_2]
  rw [spherePrim, if_pos hz, plusPrim, hsi, chartPrim_zero]

private lemma spherePrim_hasDeriv_sph {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p v : E3} (hp : ‖p‖ = 1) (hpv : inner ℝ p v = 0)
    (u : Fin (2 * n - 2) → ℝ) :
    fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v =
      α (coverMap n p u) ![sphVec n v] := by
  -- use curve c(t) = ‖p + t•v‖⁻¹ • (p + t•v) for small t
  let c : ℝ → E3 := fun t ↦ ‖p + t • v‖⁻¹ • (p + t • v)
  have hnorm_pos : ∀ t : ℝ, 0 < ‖p + t • v‖ := by
    intro t
    have hsq : ‖p + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, hp, inner_smul_right, hpv, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have : 0 < ‖p + t • v‖ ^ 2 := by rw [hsq]; positivity
    exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at this
  have hc_s : ContDiff ℝ smoothTop c := by
    have hlin : ContDiff ℝ smoothTop (fun t : ℝ ↦ p + t • v) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact ((hlin.norm ℝ fun t ↦ norm_pos_iff.mp (hnorm_pos t)).inv
      fun t ↦ (hnorm_pos t).ne').smul hlin
  have hc_d : HasDerivAt c v 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add p
    have hnsq : HasDerivAt (fun t : ℝ ↦ ‖p + t • v‖ ^ 2) 0 0 := by
      have heq : (fun t : ℝ ↦ ‖p + t • v‖ ^ 2) = fun t ↦ 1 + t ^ 2 * ‖v‖ ^ 2 := by
        ext t
        rw [norm_add_sq_real, hp, inner_smul_right, hpv, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      rw [heq]
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add 1
    have hn : HasDerivAt (fun t : ℝ ↦ ‖p + t • v‖) 0 0 := by
      have heq : (fun t : ℝ ↦ ‖p + t • v‖) = fun t ↦ Real.sqrt (‖p + t • v‖ ^ 2) := by
        ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]; simpa [hp] using hnsq.sqrt (by simp [hp])
    have hinv : HasDerivAt (fun t : ℝ ↦ (‖p + t • v‖)⁻¹) (-(0 : ℝ) / ‖p + (0 : ℝ) • v‖ ^ 2) 0 :=
      hn.inv (show ‖p + (0 : ℝ) • v‖ ≠ 0 by simp [hp])
    have hsm := hinv.smul hlin
    have hval : (‖p + (0 : ℝ) • v‖)⁻¹ • v +
        (-(0 : ℝ) / ‖p + (0 : ℝ) • v‖ ^ 2) • (p + (0 : ℝ) • v) = v := by simp [hp]
    rwa [hval] at hsm
  have hgn : ∀ t, ‖c t‖⁻¹ • c t = c t := fun t ↦ by
    have : ‖c t‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp (hnorm_pos t))
    rw [this, inv_one, one_smul]
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hgd : DifferentiableAt ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p :=
    differentiableAt_spherePrim_left hα hcl hp0 u
  have hchain : HasDerivAt (fun t ↦ spherePrim α (c t) u)
      (fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v) 0 := by
    have hgd0 : HasFDerivAt (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u)
        (fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p) (c 0) := by
      have hc0 : c 0 = p := by simp [c, hp]
      rw [hc0]; exact hgd.hasFDerivAt
    have hcp := hgd0.comp_hasDerivAt 0 hc_d
    exact (show (fun t ↦ spherePrim α (‖c t‖⁻¹ • c t) u) = fun t ↦ spherePrim α (c t) u from
      funext fun t ↦ by rw [hgn t]) ▸ hcp
  -- compute derivative of t ↦ spherePrim α (c t) u at 0 via chartPrim_hasDeriv_curve
  have hval : HasDerivAt (fun t ↦ spherePrim α (c t) u)
      (α (coverMap n p u) ![sphVec n v]) 0 := by
    by_cases hz : -1 < p 2
    · have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < (c t) 2 :=
        ((contDiff_coord3 2).continuous.comp hc_s.continuous).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (by simpa [c, hp] using hz))
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hmem
      let ψ : ℝ → ℝ := fun r ↦ (δ / 2) * Real.sin r
      have hψ_s : ContDiff ℝ smoothTop ψ := contDiff_const.mul Real.contDiff_sin
      have hψ_mem : ∀ r, -1 < (c (ψ r)) 2 := fun r ↦ hsub (by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hδ)]
        nlinarith [Real.abs_sin_le_one r])
      let cP : ℝ → ℝ × ℝ := fun r ↦ stereoInv 1 (c (ψ r))
      have hcP : ContDiff ℝ smoothTop cP :=
        contDiff_stereoInv_comp 1 (hc_s.comp hψ_s) fun r ↦ by linarith [hψ_mem r]
      have h1 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (1 : ℝ) ^ 2 = 1) hcP u 0
      have hs1 : (fun r ↦ stereo 1 (cP r)) = fun r ↦ c (ψ r) := by
        ext r : 1
        exact stereo_stereoInv (by norm_num)
          (norm_smul_inv_norm (norm_pos_iff.mp (hnorm_pos _))) (by linarith [hψ_mem r])
      have hψd : HasDerivAt ψ (δ / 2) 0 := by
        simpa [ψ] using (Real.hasDerivAt_sin 0).const_mul (δ / 2)
      have hcψd : HasDerivAt (fun r ↦ c (ψ r)) ((δ / 2) • v) 0 := by
        have hc0 : HasDerivAt c v (ψ 0) := by
          have : ψ 0 = 0 := by simp [ψ]
          rwa [this]
        exact hc0.scomp 0 hψd
      have hcd_eq : deriv (fun r ↦ c (ψ r)) 0 = (δ / 2) • v := hcψd.deriv
      have h1rw : HasDerivAt (fun t ↦ chartPrim α 1 (cP t) u)
          (α (coverMap n (c (ψ 0)) u) ![sphVec n ((δ / 2) • v)]) 0 := by
        have htmp := h1; rw [hs1, congrFun hs1 0, hcd_eq] at htmp; exact htmp
      have hlin_α : α (coverMap n (c (ψ 0)) u) ![sphVec n ((δ / 2) • v)] =
          (δ / 2) * α (coverMap n p u) ![sphVec n v] := by
        have hsv : sphVec n ((δ / 2) • v) = (δ / 2) • sphVec n v := by simp [sphVec]
        have hsm := (α (coverMap n p u)).map_update_smul ![sphVec n v] 0 (δ / 2) (sphVec n v)
        have hup : Function.update ![sphVec n v] 0 ((δ / 2) • sphVec n v) =
            ![sphVec n ((δ / 2) • v)] := funext fun i ↦ by fin_cases i; exact hsv.symm
        have hup0 : Function.update ![sphVec n v] 0 (sphVec n v) = ![sphVec n v] :=
          funext fun i ↦ by fin_cases i; rfl
        rw [hup, hup0] at hsm
        simpa [ψ, c, hp] using hsm
      rw [hlin_α] at h1rw
      have hcomp : HasDerivAt (fun r ↦ spherePrim α (c (ψ r)) u)
          ((δ / 2) * fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v) 0 := by
        let gS : ℝ → ℝ := fun t ↦ spherePrim α (c t) u
        let dS : ℝ := fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        have hg0 : HasDerivAt gS dS (ψ 0) := by rw [hψ0]; exact hchain
        have hc1 : HasDerivAt (gS ∘ ψ) (dS * (δ / 2)) 0 := hg0.comp 0 hψd
        rw [mul_comm] at hc1; exact hc1
      have heq_f : (fun r ↦ spherePrim α (c (ψ r)) u) = fun r ↦ chartPrim α 1 (cP r) u := by
        ext r; exact spherePrim_eq_plus hα hcl
          (norm_smul_inv_norm (norm_pos_iff.mp (hnorm_pos _))) (hψ_mem r) u
      rw [← heq_f] at h1rw
      have hmul := hcomp.unique h1rw
      have hres : fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v =
          α (coverMap n p u) ![sphVec n v] :=
        mul_left_cancel₀ (half_pos hδ).ne' hmul
      rwa [← hres]
    · have hz' : p 2 < 1 := by linarith
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (c t) 2 < 1 :=
        ((contDiff_coord3 2).continuous.comp hc_s.continuous).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simpa [c, hp] using hz'))
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hmem
      let ψ : ℝ → ℝ := fun r ↦ (δ / 2) * Real.sin r
      have hψ_s : ContDiff ℝ smoothTop ψ := contDiff_const.mul Real.contDiff_sin
      have hψ_mem : ∀ r, (c (ψ r)) 2 < 1 := fun r ↦ hsub (by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hδ)]
        nlinarith [Real.abs_sin_le_one r])
      let cM : ℝ → ℝ × ℝ := fun r ↦ stereoInv (-1) (c (ψ r))
      have hcM : ContDiff ℝ smoothTop cM :=
        contDiff_stereoInv_comp (-1) (hc_s.comp hψ_s) fun r ↦ by linarith [hψ_mem r]
      have h1 := chartPrim_hasDeriv_curve hα hcl (by norm_num : (-1 : ℝ) ^ 2 = 1) hcM u 0
      have hs1 : (fun r ↦ stereo (-1) (cM r)) = fun r ↦ c (ψ r) := by
        ext r : 1
        exact stereo_stereoInv (by norm_num)
          (norm_smul_inv_norm (norm_pos_iff.mp (hnorm_pos _))) (by linarith [hψ_mem r])
      have hψd : HasDerivAt ψ (δ / 2) 0 := by
        simpa [ψ] using (Real.hasDerivAt_sin 0).const_mul (δ / 2)
      have hcψd : HasDerivAt (fun r ↦ c (ψ r)) ((δ / 2) • v) 0 := by
        have hc0 : HasDerivAt c v (ψ 0) := by
          have : ψ 0 = 0 := by simp [ψ]
          rwa [this]
        exact hc0.scomp 0 hψd
      have hcd_eq : deriv (fun r ↦ c (ψ r)) 0 = (δ / 2) • v := hcψd.deriv
      have h1rw : HasDerivAt (fun t ↦ chartPrim α (-1) (cM t) u)
          (α (coverMap n (c (ψ 0)) u) ![sphVec n ((δ / 2) • v)]) 0 := by
        have htmp := h1; rw [hs1, congrFun hs1 0, hcd_eq] at htmp; exact htmp
      have hlin_α : α (coverMap n (c (ψ 0)) u) ![sphVec n ((δ / 2) • v)] =
          (δ / 2) * α (coverMap n p u) ![sphVec n v] := by
        have hsv : sphVec n ((δ / 2) • v) = (δ / 2) • sphVec n v := by simp [sphVec]
        have hsm := (α (coverMap n p u)).map_update_smul ![sphVec n v] 0 (δ / 2) (sphVec n v)
        have hup : Function.update ![sphVec n v] 0 ((δ / 2) • sphVec n v) =
            ![sphVec n ((δ / 2) • v)] := funext fun i ↦ by fin_cases i; exact hsv.symm
        have hup0 : Function.update ![sphVec n v] 0 (sphVec n v) = ![sphVec n v] :=
          funext fun i ↦ by fin_cases i; rfl
        rw [hup, hup0] at hsm
        simpa [ψ, c, hp] using hsm
      rw [hlin_α] at h1rw
      have h1' : HasDerivAt (fun r ↦ minusPrim α (c (ψ r)) u)
          ((δ / 2) * α (coverMap n p u) ![sphVec n v]) 0 :=
        (h1rw.add_const (chartPrim α 1 (1, 0) u)).sub_const (chartPrim α (-1) (1, 0) u)
      have hcomp : HasDerivAt (fun r ↦ spherePrim α (c (ψ r)) u)
          ((δ / 2) * fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v) 0 := by
        let gS : ℝ → ℝ := fun t ↦ spherePrim α (c t) u
        let dS : ℝ := fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) p v
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        have hg0 : HasDerivAt gS dS (ψ 0) := by rw [hψ0]; exact hchain
        have hc1 : HasDerivAt (gS ∘ ψ) (dS * (δ / 2)) 0 := hg0.comp 0 hψd
        rw [mul_comm] at hc1; exact hc1
      have heq_f : (fun r ↦ spherePrim α (c (ψ r)) u) = fun r ↦ minusPrim α (c (ψ r)) u := by
        ext r; exact spherePrim_eq_minus hα hcl
          (norm_smul_inv_norm (norm_pos_iff.mp (hnorm_pos _))) (hψ_mem r) u
      rw [← heq_f] at h1'
      exact (mul_left_cancel₀ (half_pos hδ).ne' (hcomp.unique h1')) ▸ hchain
  exact hchain.unique hval

private lemma spherePrim_hasDeriv_tor {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) {p : E3} (hp : ‖p‖ = 1) (u : Fin (2 * n - 2) → ℝ)
    (k : Fin (2 * n - 2)) :
    HasDerivAt (fun τ ↦ spherePrim α p (Function.update u k τ))
      (α (coverMap n p u) ![torVec n u k] - α (coverMap n northPole u) ![torVec n u k])
      (u k) := by
  simp only [spherePrim]
  split_ifs with hz
  · have h := chartPrim_hasDeriv_tor hα hcl (by norm_num : (1 : ℝ) ^ 2 = 1) (stereoInv 1 p) u k
    rw [stereo_stereoInv (by norm_num) hp (by linarith), stereo_zero_one] at h
    exact h
  · push Not at hz
    have h1 := chartPrim_hasDeriv_tor hα hcl (by norm_num : (-1 : ℝ) ^ 2 = 1) (stereoInv (-1) p) u k
    have h2 := chartPrim_hasDeriv_tor hα hcl (by norm_num : (1 : ℝ) ^ 2 = 1) (1, 0) u k
    have h3 := chartPrim_hasDeriv_tor hα hcl (by norm_num : (-1 : ℝ) ^ 2 = 1) (1, 0) u k
    rw [stereo_stereoInv (by norm_num) hp (by linarith)] at h1
    rw [stereo_eq_equator, stereo_zero_one] at h2
    rw [stereo_eq_equator] at h3
    have h123 := (h1.add h2).sub h3
    rwa [show (α (coverMap n p u) ![torVec n u k] -
          α (coverMap n (stereo (-1) (0, 0)) u) ![torVec n u k] +
          (α (coverMap n equatorPt u) ![torVec n u k] -
            α (coverMap n northPole u) ![torVec n u k]) -
          (α (coverMap n equatorPt u) ![torVec n u k] -
            α (coverMap n (stereo (-1) (0, 0)) u) ![torVec n u k])) =
        α (coverMap n p u) ![torVec n u k] - α (coverMap n northPole u) ![torVec n u k] by ring]
      at h123

private lemma spherePrim_periodic {n : ℕ} (α : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    spherePrim α p (Function.update u k (u k + 2 * Real.pi)) = spherePrim α p u := by
  have hcov : ∀ q : E3, coverMap n q (Function.update u k (u k + 2 * Real.pi)) =
      coverMap n q u := by
    intro q; simp only [coverMap, Prod.mk.injEq, true_and]
    refine funext fun j ↦ ?_; by_cases hjk : j = k
    · subst hjk; simp [unitCirc_add_two_pi]
    · simp [hjk]
  simp only [spherePrim, plusPrim, minusPrim, chartPrim, hcov]

private lemma abs_spherePrim_le {n : ℕ} (α : DiffForm n 1) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ prodManifold n, ∀ v, IsTangent n x v → ‖v‖ ≤ 1 → |α x ![v]| ≤ M)
    {p : E3} (hp : ‖p‖ = 1) (u : Fin (2 * n - 2) → ℝ) :
    |spherePrim α p u| ≤ 8 * M := by
  have hform_le : ∀ x ∈ prodManifold n, ∀ v, IsTangent n x v → |α x ![v]| ≤ M * ‖v‖ := by
    intro x hx v hv
    rcases eq_or_ne ‖v‖ 0 with h0 | h0
    · rw [norm_eq_zero.mp h0, norm_zero, mul_zero]
      have : α x ![0] = 0 := form1_zero (α x)
      simp [this]
    · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) h0.symm
      let w := ‖v‖⁻¹ • v
      have hw : IsTangent n x w :=
        ⟨by simp [w, inner_smul_right, hv.1], fun k ↦ by simp [w, inner_smul_right, hv.2 k]⟩
      have hwn : ‖w‖ ≤ 1 := by simp [w, norm_smul, inv_mul_cancel₀ h0]
      have hsm : α x ![v] = ‖v‖ * α x ![w] := by
        have := (α x).map_update_smul ![w] 0 ‖v‖ w
        have hu1 : Function.update ![w] 0 (‖v‖ • w) = ![v] :=
          funext fun i ↦ by fin_cases i; exact smul_inv_smul₀ h0 v
        have hu2 : Function.update ![w] 0 w = ![w] := funext fun i ↦ by fin_cases i; rfl
        rw [hu1, hu2] at this; simpa using this
      rw [hsm, abs_mul, abs_of_pos hpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd x hx w hw hwn) hpos.le
  have hcp : ∀ {ε : ℝ}, ε ^ 2 = 1 → ∀ y : ℝ × ℝ,
      |chartPrim α ε y u| ≤ 2 * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) * M := by
    intro ε hε y
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) * M) fun s _ ↦ by
        rw [Real.norm_eq_abs]
        refine (hform_le _ (coverMap_mem (norm_stereo hε _) u) _
          (isTangent_sphVec (inner_stereo_radial hε y s) u)).trans ?_
        rw [norm_sphVec, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_stereo_radial_le hε y s) hM
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos one_pos, mul_one] at h1; exact h1
  have hsi_le : ∀ {ε : ℝ}, ε ^ 2 = 1 → 0 ≤ ε * p 2 →
      Real.sqrt ((stereoInv ε p).1 ^ 2 + (stereoInv ε p).2 ^ 2) ≤ 1 := by
    intro ε hε hge
    have hsq := norm_sq_vec3 p; rw [hp, one_pow] at hsq
    have hpos : 0 < 1 + ε * p 2 := by linarith
    refine Real.sqrt_le_one.mpr ?_
    simp only [stereoInv]
    have hnum : p 0 ^ 2 + p 1 ^ 2 ≤ (1 + ε * p 2) ^ 2 := by
      have : (1 + ε * p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2) = 2 * ε * p 2 + 2 * p 2 ^ 2 := by
        calc (1 + ε * p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2)
            = 1 + 2 * ε * p 2 + ε ^ 2 * p 2 ^ 2 - (1 - p 2 ^ 2) := by
                rw [show p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 by linarith]; ring
          _ = 2 * ε * p 2 + 2 * p 2 ^ 2 := by rw [hε]; ring
      nlinarith [sq_nonneg (p 2)]
    calc ((1 + ε * p 2)⁻¹ * p 0) ^ 2 + ((1 + ε * p 2)⁻¹ * p 1) ^ 2
        = (p 0 ^ 2 + p 1 ^ 2) / (1 + ε * p 2) ^ 2 := by field_simp [hpos.ne']
      _ ≤ 1 := (div_le_one (sq_pos_of_pos hpos)).mpr hnum
  simp only [spherePrim]
  split_ifs with hz
  · have h1 := hcp (by norm_num : (1 : ℝ) ^ 2 = 1) (stereoInv 1 p)
    have h2 := hsi_le (by norm_num : (1 : ℝ) ^ 2 = 1) (by linarith)
    calc |plusPrim α p u| ≤ 2 * Real.sqrt ((stereoInv 1 p).1 ^ 2 + (stereoInv 1 p).2 ^ 2) * M := h1
      _ ≤ 2 * 1 * M := by nlinarith
      _ ≤ 8 * M := by linarith
  · push Not at hz
    have h1 := hcp (by norm_num : (-1 : ℝ) ^ 2 = 1) (stereoInv (-1) p)
    have h2 := hsi_le (by norm_num : (-1 : ℝ) ^ 2 = 1) (by linarith)
    have hs10 : 2 * Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * M = 2 * M := by
      rw [one_pow, sq, mul_zero, add_zero, Real.sqrt_one, mul_one]
    have h3 : |chartPrim α 1 (1, 0) u| ≤ 2 * M := hs10 ▸ hcp (by norm_num : (1 : ℝ) ^ 2 = 1) (1, 0)
    have h4 : |chartPrim α (-1) (1, 0) u| ≤ 2 * M :=
      hs10 ▸ hcp (by norm_num : (-1 : ℝ) ^ 2 = 1) (1, 0)
    have h1' : |chartPrim α (-1) (stereoInv (-1) p) u| ≤ 2 * M := by nlinarith
    have htri : |minusPrim α p u| ≤ |chartPrim α (-1) (stereoInv (-1) p) u| +
        |chartPrim α 1 (1, 0) u| + |chartPrim α (-1) (1, 0) u| := by
      refine (abs_sub _ _).trans ?_
      linarith [abs_add_le (chartPrim α (-1) (stereoInv (-1) p) u) (chartPrim α 1 (1, 0) u)]
    linarith

private noncomputable def prefixVec {m : ℕ} (u : Fin m → ℝ) (k : Fin m) (s : ℝ) (j : Fin m) : ℝ :=
  if j.1 < k.1 then u j else if j = k then s else 0

private noncomputable def torusPrim {n : ℕ} (α : DiffForm n 1) (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  ∑ k : Fin (2 * n - 2),
    ∫ s in (0 : ℝ)..(u k),
      (α (coverMap n northPole (prefixVec u k s)) ![torVec n (prefixVec u k s) k] -
        leePeriod α k)

private lemma contDiff_torusPrim {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α) :
    ContDiff ℝ smoothTop (torusPrim α) := by
  refine ContDiff.sum fun k _ ↦ ?_
  let pv : (Fin (2 * n - 2) → ℝ) × ℝ → Fin (2 * n - 2) → ℝ :=
    fun q ↦ prefixVec q.1 k q.2
  refine contDiff_var_intervalIntegral
    (f := fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦
      α (coverMap n northPole (pv q)) ![torVec n (pv q) k] - leePeriod α k)
    ?_ (contDiff_apply ℝ ℝ k)
  have hpv : ContDiff ℝ smoothTop pv := by
    refine contDiff_pi.mpr fun j ↦ ?_
    by_cases h1 : j.1 < k.1
    · have : (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ pv q j) = fun q ↦ q.1 j :=
        funext fun q ↦ by simp [pv, prefixVec, h1]
      rw [this]; exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
    · by_cases h2 : j = k
      · have : (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ pv q j) = Prod.snd :=
          funext fun q ↦ by simp [pv, prefixVec, h2]
        rw [this]; exact contDiff_snd
      · have : (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ pv q j) = fun _ ↦ 0 :=
          funext fun q ↦ by dsimp only [pv, prefixVec]; rw [if_neg h1, if_neg h2]
        rw [this]; exact contDiff_const
  refine (ContDiff.clm_apply ((form1ToCLM n).contDiff.comp
    (hα.comp ((contDiff_coverMap n).comp ((contDiff_const (c := northPole)).prodMk hpv))))
    ((contDiff_const (c := (0 : E3))).prodMk (contDiff_pi.mpr fun j ↦ ?_))).sub contDiff_const
  by_cases hjk : j = k
  · subst hjk
    have : (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ (torVec n (pv q) j).2 j) =
        fun q ↦ unitCircD q.2 := funext fun q ↦ by simp [torVec, pv, prefixVec]
    change ContDiff ℝ smoothTop (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ (torVec n (pv q) j).2 j)
    rw [this]
    exact contDiff_vec2 (Real.contDiff_sin.neg.comp contDiff_snd)
      (Real.contDiff_cos.comp contDiff_snd)
  · have : (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ (torVec n (pv q) k).2 j) = fun _ ↦ (0 : E2) :=
      funext fun q ↦ by simp [torVec, Pi.single_eq_of_ne hjk]
    change ContDiff ℝ smoothTop (fun q : (Fin (2 * n - 2) → ℝ) × ℝ ↦ (torVec n (pv q) k).2 j)
    rw [this]; exact contDiff_const

private lemma torusPrim_hasDeriv {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) (u : Fin (2 * n - 2) → ℝ) (j : Fin (2 * n - 2)) :
    HasDerivAt (fun τ ↦ torusPrim α (Function.update u j τ))
      (α (coverMap n northPole u) ![torVec n u j] - leePeriod α j) (u j) := by
  let term : Fin (2 * n - 2) → ℝ → ℝ := fun k τ ↦
    ∫ s in (0 : ℝ)..(Function.update u j τ k),
      (α (coverMap n northPole (prefixVec (Function.update u j τ) k s))
        ![torVec n (prefixVec (Function.update u j τ) k s) k] - leePeriod α k)
  let dterm : Fin (2 * n - 2) → ℝ := fun k ↦
    if k.1 < j.1 then 0
    else if k = j then
      α (coverMap n northPole (prefixVec u j (u j))) ![torVec n (prefixVec u j (u j)) j] -
        leePeriod α j
    else
      α (coverMap n northPole (prefixVec u k (u k))) ![torVec n (prefixVec u k (u k)) j] -
        α (coverMap n northPole (prefixVec u k 0)) ![torVec n (prefixVec u k 0) j]
  have hterm : ∀ k : Fin (2 * n - 2), HasDerivAt (term k) (dterm k) (u j) := by
    intro k
    by_cases hlt : k.1 < j.1
    · have hne : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hconst : term k = fun _ ↦ term k (u j) := by
        ext τ; simp only [term, Function.update_of_ne hne]
        refine congrArg (fun g : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..(u k), g s) (funext fun s ↦ ?_)
        have hpv : prefixVec (Function.update u j τ) k s = prefixVec u k s := by
          ext l; simp only [prefixVec]
          split_ifs with h1
          · exact Function.update_of_ne (show l ≠ j from fun h ↦ by subst h; omega) τ u
          · rfl
          · rfl
        have hpv2 : prefixVec (Function.update u j (u j)) k s = prefixVec u k s := by
          rw [Function.update_eq_self]
        rw [hpv, hpv2]
      simp only [dterm, hlt, ↓reduceIte]; exact hconst ▸ hasDerivAt_const (u j) (term k (u j))
    · by_cases heq : k = j
      · subst heq
        simp only [dterm, lt_irrefl, ↓reduceIte]
        have hpv : ∀ τ s, prefixVec (Function.update u k τ) k s = prefixVec u k s := by
          intro τ s; ext l; simp only [prefixVec]
          split_ifs with h1
          · exact Function.update_of_ne
              (show l ≠ k from fun h ↦ by subst h; exact lt_irrefl _ h1) τ u
          · rfl
          · rfl
        have hteq : term k = fun τ ↦ ∫ s in (0 : ℝ)..τ,
            (α (coverMap n northPole (prefixVec u k s)) ![torVec n (prefixVec u k s) k] -
              leePeriod α k) := by
          ext τ; simp [term, hpv]
        rw [hteq]
        have hcont : Continuous (fun s : ℝ ↦
            α (coverMap n northPole (prefixVec u k s)) ![torVec n (prefixVec u k s) k] -
              leePeriod α k) := by
          have hpvs : Continuous (fun s ↦ prefixVec u k s) := by
            refine continuous_pi fun l ↦ ?_
            by_cases h1 : l.1 < k.1
            · exact (continuous_const : Continuous fun _ : ℝ ↦ u l).congr
                fun s ↦ by simp [prefixVec, h1]
            · by_cases h2 : l = k
              · exact continuous_id.congr fun s ↦ by simp [prefixVec, h2]
              · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr
                  fun s ↦ by simp [prefixVec, h1, h2]
          refine (Continuous.clm_apply ((form1ToCLM n).continuous.comp
              (hα.continuous.comp ((contDiff_coverMap n).continuous.comp
                ((continuous_const : Continuous fun _ : ℝ ↦ northPole).prodMk hpvs))))
            ((continuous_const : Continuous fun _ : ℝ ↦ (0 : E3)).prodMk
              (continuous_pi fun l ↦ ?_))).sub continuous_const
          by_cases hlk : l = k
          · subst hlk
            exact ((contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos :
              ContDiff ℝ smoothTop _).continuous).congr
              fun s ↦ by simp [prefixVec, unitCircD]
          · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : E2)).congr
              fun s ↦ by simp [Pi.single_eq_of_ne hlk]
        exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 _)) hcont.continuousAt
      · have hgt : j.1 < k.1 := Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne heq).symm
        simp only [dterm, hlt, heq, ↓reduceIte]
        have hpv : ∀ τ s, prefixVec (Function.update u j τ) k s =
            Function.update (Function.update (prefixVec u k 0) j τ) k s := by
          intro τ s; ext l
          by_cases hlk : l = k
          · subst hlk; simp [prefixVec]
          · by_cases hlj : l = j
            · subst hlj; simp [prefixVec, hgt, hlk]
            · simp [prefixVec, hlk, hlj]
        let γ : ℝ × ℝ → AmbientSpace n := fun p ↦
          coverMap n northPole (Function.update (Function.update (prefixVec u k 0) j p.1) k p.2)
        have hγ : ContDiff ℝ smoothTop γ := by
          exact (contDiff_coverMap n).comp ((contDiff_const (c := northPole)).prodMk
            (contDiff_update_fun k
              (contDiff_update_fun j (contDiff_const (c := prefixVec u k 0)) contDiff_fst)
              contDiff_snd))
        let F : ℝ → ℝ → ℝ := fun τ s ↦
          α (γ (τ, s)) ![deriv (fun r ↦ γ (τ, r)) s] - leePeriod α k
        have hd2 : ∀ τ s, deriv (fun r ↦ γ (τ, r)) s =
            torVec n (prefixVec (Function.update u j τ) k s) k := by
          intro τ s
          have h0 := (hasDerivAt_coverMap_tor n northPole
            (Function.update (prefixVec u k 0) j τ) k s).deriv
          rw [← hpv τ s] at h0; exact h0
        have hd1 : ∀ τ s, deriv (fun r ↦ γ (r, s)) τ =
            torVec n (prefixVec (Function.update u j τ) k s) j := by
          intro τ s
          have hgc : (fun r ↦ γ (r, s)) = fun r ↦ coverMap n northPole
              (Function.update (Function.update (prefixVec u k 0) k s) j r) :=
            funext fun r ↦ congrArg (coverMap n northPole)
              (Function.update_comm (Ne.symm heq) r s (prefixVec u k 0))
          rw [hgc, (hasDerivAt_coverMap_tor n northPole _ j τ).deriv,
            Function.update_comm heq, ← hpv τ s]
        have hF : ContDiff ℝ smoothTop (Function.uncurry F) := by
          have heqF : Function.uncurry F = fun p : ℝ × ℝ ↦
              (form1ToCLM n (α (γ p))) (torVec n (Function.update
                (Function.update (prefixVec u k 0) j p.1) k p.2) k) - leePeriod α k := by
            ext ⟨τ, s⟩; simp only [Function.uncurry, F, hd2 τ s, hpv τ s]; rfl
          have htv : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ torVec n (Function.update
              (Function.update (prefixVec u k 0) j p.1) k p.2) k) := by
            refine (contDiff_const (c := (0 : E3))).prodMk (contDiff_pi.mpr fun l ↦ ?_)
            by_cases hlk : l = k
            · subst hlk
              have hfn : (fun p : ℝ × ℝ ↦ (torVec n (Function.update
                  (Function.update (prefixVec u l 0) j p.1) l p.2) l).2 l) =
                  fun p ↦ unitCircD p.2 := funext fun p ↦ by simp [torVec]
              change ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ (torVec n (Function.update
                (Function.update (prefixVec u l 0) j p.1) l p.2) l).2 l)
              rw [hfn]
              exact (contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos).comp contDiff_snd
            · change ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ (torVec n (Function.update
                (Function.update (prefixVec u k 0) j p.1) k p.2) k).2 l)
              have hfn : (fun p : ℝ × ℝ ↦ (torVec n (Function.update
                  (Function.update (prefixVec u k 0) j p.1) k p.2) k).2 l) =
                  fun _ ↦ (0 : E2) := funext fun p ↦ by simp [torVec, Pi.single_eq_of_ne hlk]
              rw [hfn]; exact contDiff_const
          rw [heqF]
          exact (((form1ToCLM n).contDiff.comp (hα.comp hγ)).clm_apply htv).sub contDiff_const
        have hteq : term k = fun τ ↦ ∫ s in (0 : ℝ)..(u k), F τ s := by
          ext τ; simp only [term, Function.update_of_ne heq, F, hd2, γ, hpv]
        rw [hteq]
        have hd := hasDerivAt_param_intervalIntegral hF 0 (u k) (u j)
        have hpoint : ∀ s, deriv (fun τ ↦ F τ s) (u j) =
            deriv (fun s ↦ α (γ (u j, s)) ![deriv (fun r ↦ γ (r, s)) (u j)]) s := by
          intro s
          have hsub : deriv (fun τ ↦ F τ s) (u j) =
              deriv (fun τ ↦ α (γ (τ, s)) ![deriv (fun r ↦ γ (τ, r)) s]) (u j) := by
            exact deriv_sub_const (f := fun τ ↦
              α (γ (τ, s)) ![deriv (fun r ↦ γ (τ, r)) s]) (leePeriod α k)
          rw [hsub]
          have hpb := pullback_extDeriv_one hα hγ (u j) s
          have h0 : extDeriv α (γ (u j, s))
              ![deriv (fun r ↦ γ (r, s)) (u j), deriv (fun r ↦ γ (u j, r)) s] = 0 :=
            hcl _ (coverMap_mem norm_northPole _) _ _
              (by rw [hd1, ← hpv]; exact isTangent_torVec _ _ j)
              (by rw [hd2, ← hpv]; exact isTangent_torVec _ _ k)
          linarith
        simp_rw [hpoint] at hd
        let G : ℝ → ℝ := fun s ↦ α (γ (u j, s)) ![deriv (fun r ↦ γ (r, s)) (u j)]
        have hGs : ContDiff ℝ smoothTop G := by
          let vj : AmbientSpace n := ((0 : E3), Pi.single j (unitCircD (u j)))
          have heqG : G = fun s ↦ (form1ToCLM n (α (γ (u j, s)))) vj := funext fun s ↦ by
            have htv : torVec n (prefixVec u k s) j = vj := by simp [vj, torVec, prefixVec, hgt]
            simp only [G, hd1, Function.update_eq_self, htv]; rfl
          rw [heqG]
          exact ContDiff.clm_apply ((form1ToCLM n).contDiff.comp
              (hα.comp (hγ.comp ((contDiff_const (c := u j)).prodMk contDiff_id))))
            (contDiff_const (c := vj))
        have hftc : (∫ s in (0 : ℝ)..(u k), deriv G s) = G (u k) - G 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ (hGs.differentiable smoothTop_ne_zero s).hasDerivAt)
            (((contDiff_deriv_top hGs)).continuous.intervalIntegrable _ _)
        rw [hftc] at hd
        have hg_eq : ∀ s, γ (u j, s) = coverMap n northPole (prefixVec u k s) := fun s ↦ by
          have h1 := hpv (u j) s; rw [Function.update_eq_self] at h1; simp [γ, h1]
        simpa only [dterm, hlt, heq, ↓reduceIte, G, hd1,
          Function.update_eq_self, hg_eq] using hd
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin (2 * n - 2), term k τ)
      (∑ k : Fin (2 * n - 2), dterm k) (u j) := by
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := term) (A' := dterm) fun k _ ↦ hterm k
  -- telescope ∑ k, dterm k
  let m := 2 * n - 2
  let val : ℕ → ℝ := fun r ↦
    α (coverMap n northPole (fun l : Fin m ↦ if l.1 < r then u l else 0))
      ![torVec n (fun l : Fin m ↦ if l.1 < r then u l else 0) j]
  have hpv_succ : ∀ k : Fin m, prefixVec u k (u k) =
      fun l : Fin m ↦ if l.1 < k.1 + 1 then u l else 0 := by
    intro k; ext l; simp only [prefixVec]
    by_cases h1 : l.1 < k.1
    · have h2 : l.1 < k.1 + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : l = k
      · subst h2; simp
      · have h3 : ¬ l.1 < k.1 + 1 := by have := Fin.val_ne_of_ne h2; omega
        simp [h1, h2, h3]
  have hpv_zero : ∀ k : Fin m, prefixVec u k 0 =
      fun l : Fin m ↦ if l.1 < k.1 then u l else 0 := by
    intro k; ext l; simp only [prefixVec]
    by_cases h1 : l.1 < k.1
    · simp [h1]
    · simp [h1]
  have htele : ∀ r : ℕ, j.1 < r → r ≤ m →
      (∑ k : Fin m with k.1 < r, dterm k) = val r - leePeriod α j := by
    intro r hjr hrm
    induction r with
    | zero => omega
    | succ r ih =>
      let kr : Fin m := ⟨r, hrm⟩
      have hsplit : (Finset.univ.filter fun k : Fin m ↦ k.1 < r + 1) =
          insert kr (Finset.univ.filter fun k : Fin m ↦ k.1 < r) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kr]; omega
      have hnotmem : kr ∉ Finset.univ.filter (fun k : Fin m ↦ k.1 < r) := by simp [kr]
      rw [hsplit, Finset.sum_insert hnotmem]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjr) with rfl | hlt
      · have hkj : kr = j := Fin.ext rfl
        have hprev : (∑ k : Fin m with k.1 < j.1, dterm k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            dsimp only [dterm]; rw [if_pos hk]
        rw [hprev, add_zero, hkj]
        simp only [dterm, lt_irrefl, ↓reduceIte, hpv_succ j, val]
      · rw [ih hlt (Nat.le_of_succ_le hrm)]
        have h1 : ¬ kr.1 < j.1 := by simp [kr]; omega
        have h2 : kr ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [kr] at this; omega
        simp only [dterm, h1, h2, ↓reduceIte, hpv_succ kr, hpv_zero kr, val, kr]
        ring
  have htot : (∑ k : Fin m, dterm k) = val m - leePeriod α j := by
    have hfilt : (Finset.univ.filter fun k : Fin m ↦ k.1 < m) = Finset.univ := by
      ext k; simp
    rw [← hfilt]; exact htele m j.2 le_rfl
  have hvalm : val m = α (coverMap n northPole u) ![torVec n u j] := by
    have : (fun l : Fin m ↦ if l.1 < m then u l else 0) = u := by ext l; simp [l.2]
    dsimp only [val]; rw [this]
  rw [htot, hvalm] at hsum
  exact hsum

private lemma torusPrim_periodic {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    torusPrim α (Function.update u k (u k + 2 * Real.pi)) = torusPrim α u := by
  let D : ℝ → ℝ := fun s ↦
    torusPrim α (Function.update u k (s + 2 * Real.pi)) - torusPrim α (Function.update u k s)
  have hDd : ∀ s, HasDerivAt D 0 s := by
    intro s
    have h1 := torusPrim_hasDeriv hα hcl (Function.update u k (s + 2 * Real.pi)) k
    have h2 := torusPrim_hasDeriv hα hcl (Function.update u k s) k
    simp only [Function.update_self, Function.update_idem] at h1 h2
    have h1' : HasDerivAt (fun τ ↦ torusPrim α (Function.update u k (τ + 2 * Real.pi)))
        (α (coverMap n northPole (Function.update u k (s + 2 * Real.pi)))
          ![torVec n (Function.update u k (s + 2 * Real.pi)) k] - leePeriod α k) s := by
      have h1c : HasDerivAt (fun τ ↦ torusPrim α (Function.update u k τ)) _ (s + 2 * Real.pi) := h1
      have hcp := h1c.comp s ((hasDerivAt_id' s).add_const (2 * Real.pi))
      rwa [mul_one] at hcp
    have hcov : coverMap n northPole (Function.update u k (s + 2 * Real.pi)) =
        coverMap n northPole (Function.update u k s) := by
      simp only [coverMap, Prod.mk.injEq, true_and]; refine funext fun j ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [unitCirc_add_two_pi]
      · simp [hjk]
    have htv : torVec n (Function.update u k (s + 2 * Real.pi)) k =
        torVec n (Function.update u k s) k := by
      simp [torVec, unitCircD_add_two_pi]
    rw [hcov, htv] at h1'
    have := h1'.sub h2; rwa [sub_self] at this
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hDd s).differentiableAt)
    (fun s ↦ (hDd s).deriv) (u k) 0
  suffices hD0 : D 0 = 0 by
    have hDu : D (u k) = 0 := hc.trans hD0
    have hself : Function.update u k (u k) = u := Function.update_eq_self k u
    dsimp only [D] at hDu; rw [hself] at hDu; linarith
  -- At s = 0, compare summands of torusPrim directly
  simp only [D, zero_add, torusPrim, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have hpv : ∀ c s, prefixVec (Function.update u j c) j s = prefixVec u j s := by
      intro c s; ext l; simp only [prefixVec]
      split_ifs with h1
      · exact Function.update_of_ne (show l ≠ j from fun h ↦ by subst h; exact lt_irrefl _ h1) c u
      · rfl
      · rfl
    simp only [Function.update_self, hpv, intervalIntegral.integral_same, sub_zero]
    have hupd : ∀ s, prefixVec u j s = Function.update (prefixVec u j 0) j s := by
      intro s; ext l; by_cases hlj : l = j
      · subst hlj; simp [prefixVec]
      · simp [prefixVec, hlj]
    have hint_upd : (∫ s in (0 : ℝ)..(2 * Real.pi),
        (α (coverMap n northPole (prefixVec u j s)) ![torVec n (prefixVec u j s) j] -
          leePeriod α j)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (α (coverMap n northPole (Function.update (prefixVec u j 0) j s))
            ![torVec n (Function.update (prefixVec u j 0) j s) j] - leePeriod α j) :=
      congrArg (fun g ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), g s) (funext fun s ↦ by rw [hupd s])
    rw [hint_upd]
    have hcont : Continuous (fun s ↦
        α (coverMap n northPole (Function.update (prefixVec u j 0) j s))
          ![torVec n (Function.update (prefixVec u j 0) j s) j]) := by
      have hev : (fun s ↦ α (coverMap n northPole (Function.update (prefixVec u j 0) j s))
          ![torVec n (Function.update (prefixVec u j 0) j s) j]) = fun s ↦
          ((form1ToCLM n)
            (α (coverMap n northPole (Function.update (prefixVec u j 0) j s))))
            (torVec n (Function.update (prefixVec u j 0) j s) j) := by
        ext s; rfl
      rw [hev]
      refine continuous_clm_apply_pair
        ((((form1ToCLM n)).continuous.comp
          (hα.continuous.comp ((contDiff_coverMap n).continuous.comp
            (continuous_const.prodMk (continuous_pi fun l ↦ ?_))))).prodMk
          (continuous_const.prodMk (continuous_pi fun l ↦ ?_)))
      · by_cases hlj : l = j
        · subst hlj
          exact continuous_id.congr fun s ↦
            show id s = Function.update (prefixVec u l 0) l s l from
              (Function.update_self l s (prefixVec u l 0)).symm
        · exact (continuous_const : Continuous fun _ : ℝ ↦ prefixVec u j 0 l).congr fun s ↦
            show prefixVec u j 0 l = Function.update (prefixVec u j 0) j s l from
              (Function.update_of_ne hlj s (prefixVec u j 0)).symm
      · by_cases hlj : l = j
        · subst hlj
          exact ((contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos :
            ContDiff ℝ smoothTop _).continuous).congr
            fun s ↦ by simp [unitCircD]
        · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : E2)).congr
            fun s ↦ by simp [Pi.single_eq_of_ne hlj]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      period_shift_invariant hα hcl (prefixVec u j 0) j, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]; ring
  · simp only [Function.update_of_ne hjk]
    have hcov : ∀ s, coverMap n northPole (prefixVec (Function.update u k (2 * Real.pi)) j s) =
        coverMap n northPole (prefixVec (Function.update u k 0) j s) := by
      intro s; simp only [coverMap, Prod.mk.injEq, true_and]; refine funext fun l ↦ ?_
      by_cases hlk : l = k
      · subst hlk; simp only [prefixVec, Ne.symm hjk, ↓reduceIte]
        split_ifs
        · simpa using unitCirc_add_two_pi 0
        · rfl
      · simp [prefixVec, hlk]
    have htv : ∀ s, torVec n (prefixVec (Function.update u k (2 * Real.pi)) j s) j =
        torVec n (prefixVec (Function.update u k 0) j s) j := by
      intro s; simp [torVec, prefixVec]
    simp_rw [hcov, htv]; ring

private lemma abs_leePeriod_le {n : ℕ} (α : DiffForm n 1) {M : ℝ}
    (hbd : ∀ x ∈ prodManifold n, ∀ v, IsTangent n x v → ‖v‖ ≤ 1 → |α x ![v]| ≤ M)
    (k : Fin (2 * n - 2)) :
    |leePeriod α k| ≤ M := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := M) fun s _ ↦ by
      rw [Real.norm_eq_abs]
      exact hbd (coverMap n northPole (Pi.single k s))
        (coverMap_mem norm_northPole (Pi.single k s))
        (torVec n (Pi.single k s) k)
        (isTangent_torVec northPole (Pi.single k s) k)
        (norm_torVec n (Pi.single k s) k).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
  rw [leePeriod, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos]
  calc (2 * Real.pi)⁻¹ * |∫ s in (0 : ℝ)..(2 * Real.pi),
        α (coverMap n northPole (Pi.single k s)) ![torVec n (Pi.single k s) k]|
      ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M := by field_simp [Real.two_pi_pos.ne']

private lemma abs_torusPrim_zero_le {n : ℕ} (α : DiffForm n 1) :
    torusPrim α 0 = 0 := by
  simp [torusPrim]

private noncomputable def fullPrim {n : ℕ} (α : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  spherePrim α p u + torusPrim α u

private lemma fullPrim_sub {n : ℕ} (α₁ α₂ : DiffForm n 1) (p : E3)
    (u : Fin (2 * n - 2) → ℝ)
    (hα₁ : IsSmoothForm α₁) (hα₂ : IsSmoothForm α₂) :
    fullPrim α₁ p u - fullPrim α₂ p u = fullPrim (α₁ - α₂) p u := by
  have hcp : ∀ ε y, chartPrim α₁ ε y u - chartPrim α₂ ε y u = chartPrim (α₁ - α₂) ε y u := by
    intro ε y
    have hc : ∀ (β : DiffForm n 1), IsSmoothForm β → Continuous (fun s : ℝ ↦
        β (coverMap n (stereo ε (s * y.1, s * y.2)) u)
          ![sphVec n (deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s)]) := by
      intro β hβ
      have heq : (fun s : ℝ ↦ β (coverMap n (stereo ε (s * y.1, s * y.2)) u)
          ![sphVec n (deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s)]) = fun s ↦
          ((form1ToCLM n)
            (β (coverMap n (stereo ε (s * y.1, s * y.2)) u)))
            (sphVec n (fderiv ℝ (stereo ε) (s * y.1, s * y.2) y)) := by
        ext s
        have hl : HasDerivAt (fun τ : ℝ ↦ (τ * y.1, τ * y.2)) y s := by
          simpa using hdProd ((hasDerivAt_id' s).mul_const y.1) ((hasDerivAt_id' s).mul_const y.2)
        have hst : HasFDerivAt (stereo ε) (fderiv ℝ (stereo ε) (s * y.1, s * y.2))
            (s * y.1, s * y.2) :=
          ((contDiff_stereo ε).differentiable smoothTop_ne_zero _).hasFDerivAt
        have hds : deriv (fun τ ↦ stereo ε (τ * y.1, τ * y.2)) s =
            fderiv ℝ (stereo ε) (s * y.1, s * y.2) y :=
          HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (τ * y.1, τ * y.2))
            s hst hl)
        rw [hds]; rfl
      rw [heq]
      have hst : Continuous (fun s : ℝ ↦ (s * y.1, s * y.2)) :=
        (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
      exact continuous_clm_apply_pair
        ((((form1ToCLM n)).continuous.comp
          (hβ.continuous.comp ((contDiff_coverMap n).continuous.comp
            (((contDiff_stereo ε).continuous.comp hst).prodMk continuous_const)))).prodMk
          ((continuous_clm_apply_pair
            (((contDiff_fderiv_top (contDiff_stereo ε)).continuous.comp hst).prodMk
              continuous_const)).prodMk continuous_const))
    simp only [chartPrim, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    exact (intervalIntegral.integral_sub ((hc α₁ hα₁).intervalIntegrable 0 1)
      ((hc α₂ hα₂).intervalIntegrable 0 1)).symm
  have hsp : spherePrim α₁ p u - spherePrim α₂ p u = spherePrim (α₁ - α₂) p u := by
    simp only [spherePrim]
    split_ifs
    · exact hcp 1 (stereoInv 1 p)
    · simp only [minusPrim]
      linarith [hcp (-1) (stereoInv (-1) p), hcp 1 (1, 0), hcp (-1) (1, 0)]
  have hper : ∀ k, leePeriod α₁ k - leePeriod α₂ k = leePeriod (α₁ - α₂) k := by
    intro k
    have hc : ∀ (β : DiffForm n 1), IsSmoothForm β → Continuous (fun s : ℝ ↦
        β (coverMap n northPole (Pi.single k s)) ![torVec n (Pi.single k s) k]) := by
      intro β hβ
      have heq : (fun s : ℝ ↦ β (coverMap n northPole (Pi.single k s))
          ![torVec n (Pi.single k s) k]) = fun s ↦
          ((form1ToCLM n)
            (β (coverMap n northPole (Pi.single k s)))) (torVec n (Pi.single k s) k) := by
        ext s; rfl
      rw [heq]
      refine continuous_clm_apply_pair
        ((((form1ToCLM n)).continuous.comp
          (hβ.continuous.comp ((contDiff_coverMap n).continuous.comp
            (continuous_const.prodMk (continuous_pi fun l ↦ ?_))))).prodMk
          (continuous_const.prodMk (continuous_pi fun l ↦ ?_)))
      · by_cases hlk : l = k
        · subst hlk
          exact continuous_id.congr fun s ↦
            (Pi.single_eq_same (M := fun _ : Fin (2 * n - 2) ↦ ℝ) l s).symm
        · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr fun s ↦
            show (0 : ℝ) = (Pi.single k s : Fin (2 * n - 2) → ℝ) l from
              (Pi.single_eq_of_ne (M := fun _ : Fin (2 * n - 2) ↦ ℝ) hlk s).symm
      · by_cases hlk : l = k
        · subst hlk
          exact ((contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos :
            ContDiff ℝ smoothTop _).continuous).congr
            fun s ↦ by simp [unitCircD]
        · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : E2)).congr
            fun s ↦ by simp [Pi.single_eq_of_ne hlk]
    simp only [leePeriod, ← mul_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    rw [intervalIntegral.integral_sub ((hc α₁ hα₁).intervalIntegrable _ _)
      ((hc α₂ hα₂).intervalIntegrable _ _)]
  have htp : torusPrim α₁ u - torusPrim α₂ u = torusPrim (α₁ - α₂) u := by
    simp only [torusPrim, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ∀ (β : DiffForm n 1), IsSmoothForm β → Continuous (fun s : ℝ ↦
        β (coverMap n northPole (prefixVec u k s)) ![torVec n (prefixVec u k s) k] -
          leePeriod β k) := by
      intro β hβ
      refine (Continuous.clm_apply ((form1ToCLM n).continuous.comp
          (hβ.continuous.comp ((contDiff_coverMap n).continuous.comp
            ((continuous_const : Continuous fun _ : ℝ ↦ northPole).prodMk
              (continuous_pi fun l ↦ ?_)))))
          ((continuous_const : Continuous fun _ : ℝ ↦ (0 : E3)).prodMk
            (continuous_pi fun l ↦ ?_))).sub continuous_const
      · by_cases h1 : l.1 < k.1
        · exact (continuous_const : Continuous fun _ : ℝ ↦ u l).congr fun s ↦ by
            change u l = prefixVec u k s l; dsimp only [prefixVec]; rw [if_pos h1]
        · by_cases h2 : l = k
          · exact continuous_id.congr fun s ↦ by
              change s = prefixVec u k s l; dsimp only [prefixVec]; rw [if_neg h1, if_pos h2]
          · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr fun s ↦ by
              change (0 : ℝ) = prefixVec u k s l; dsimp only [prefixVec]; rw [if_neg h1, if_neg h2]
      · by_cases hlk : l = k
        · subst hlk
          exact ((contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos :
            ContDiff ℝ smoothTop _).continuous).congr
            fun s ↦ by simp [prefixVec, unitCircD]
        · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : E2)).congr
            fun s ↦ by simp [Pi.single_eq_of_ne hlk]
    rw [← intervalIntegral.integral_sub ((hc α₁ hα₁).intervalIntegrable _ _)
      ((hc α₂ hα₂).intervalIntegrable _ _)]
    congr 1; ext s
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, ← hper k]; ring
  simp only [fullPrim]; linarith

private lemma fullPrim_periodic {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) (p : E3) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    fullPrim α p (Function.update u k (u k + 2 * Real.pi)) = fullPrim α p u := by
  simp only [fullPrim, spherePrim_periodic, torusPrim_periodic hα hcl]

/-- Smooth local branch of argument on `E2 \ {0}` with values in `(-π, π]`. -/
private lemma vec2_ext {z w : E2} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private noncomputable def argBranch (z : E2) : ℝ :=
  if 0 < z 0 then Real.arctan (z 1 / z 0)
  else if 0 < z 1 then Real.pi / 2 - Real.arctan (z 0 / z 1)
  else if z 1 < 0 then -(Real.pi / 2) - Real.arctan (z 0 / z 1)
  else Real.pi

private lemma unitCirc_arctan_pos {z : E2} (h0 : 0 < z 0) :
    unitCirc (Real.arctan (z 1 / z 0)) = ‖z‖⁻¹ • z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at h0
  have hsq : Real.sqrt (1 + (z 1 / z 0) ^ 2) = ‖z‖ / z 0 := by
    rw [show 1 + (z 1 / z 0) ^ 2 = ‖z‖ ^ 2 / z 0 ^ 2 by
      rw [norm_sq_vec2]; field_simp [h0.ne'],
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn.le, Real.sqrt_sq h0.le]
  refine vec2_ext ?_ ?_
  · change Real.cos _ = ‖z‖⁻¹ * z 0; rw [Real.cos_arctan, hsq, one_div, inv_div, div_eq_inv_mul]
  · change Real.sin _ = ‖z‖⁻¹ * z 1
    rw [Real.sin_arctan, hsq, div_div_div_cancel_right₀ h0.ne', div_eq_inv_mul]

private lemma unitCirc_arctan_neg {z : E2} (h0 : z 0 < 0) :
    unitCirc (Real.pi + Real.arctan (z 1 / z 0)) = ‖z‖⁻¹ • z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at h0
  have hsq : Real.sqrt (1 + (z 1 / z 0) ^ 2) = ‖z‖ / (-z 0) := by
    rw [show 1 + (z 1 / z 0) ^ 2 = ‖z‖ ^ 2 / (-z 0) ^ 2 by
      rw [norm_sq_vec2]; have := h0.ne; field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn.le, Real.sqrt_sq (neg_nonneg.mpr h0.le)]
  have hc : Real.cos (Real.pi + Real.arctan (z 1 / z 0)) =
      -Real.cos (Real.arctan (z 1 / z 0)) := by rw [add_comm, Real.cos_add_pi]
  have hs : Real.sin (Real.pi + Real.arctan (z 1 / z 0)) =
      -Real.sin (Real.arctan (z 1 / z 0)) := by rw [add_comm, Real.sin_add_pi]
  refine vec2_ext ?_ ?_
  · change Real.cos _ = ‖z‖⁻¹ * z 0
    rw [hc, Real.cos_arctan, hsq]; have := h0.ne; have := hn.ne'; field_simp
  · change Real.sin _ = ‖z‖⁻¹ * z 1
    rw [hs, Real.sin_arctan, hsq]; have := h0.ne; have := hn.ne'; field_simp

private lemma unitCirc_acot_pos {z : E2} (h1 : 0 < z 1) :
    unitCirc (Real.pi / 2 - Real.arctan (z 0 / z 1)) = ‖z‖⁻¹ • z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at h1
  have hsq : Real.sqrt (1 + (z 0 / z 1) ^ 2) = ‖z‖ / z 1 := by
    rw [show 1 + (z 0 / z 1) ^ 2 = ‖z‖ ^ 2 / z 1 ^ 2 by
      rw [norm_sq_vec2, add_div, div_self (pow_ne_zero 2 h1.ne'), div_pow, add_comm],
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn.le, Real.sqrt_sq h1.le]
  refine vec2_ext ?_ ?_
  · change Real.cos _ = ‖z‖⁻¹ * z 0
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsq, div_div_div_cancel_right₀ h1.ne',
      div_eq_inv_mul]
  · change Real.sin _ = ‖z‖⁻¹ * z 1
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsq, one_div, inv_div, div_eq_inv_mul]

private lemma unitCirc_acot_neg {z : E2} (h1 : z 1 < 0) :
    unitCirc (-(Real.pi / 2) - Real.arctan (z 0 / z 1)) = ‖z‖⁻¹ • z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at h1
  have hsq : Real.sqrt (1 + (z 0 / z 1) ^ 2) = ‖z‖ / (-z 1) := by
    rw [show 1 + (z 0 / z 1) ^ 2 = ‖z‖ ^ 2 / (-z 1) ^ 2 by
      rw [neg_sq, norm_sq_vec2, add_div, div_self (pow_ne_zero 2 h1.ne), div_pow, add_comm],
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn.le, Real.sqrt_sq (neg_nonneg.mpr h1.le)]
  have hrw : -(Real.pi / 2) - Real.arctan (z 0 / z 1) =
      -(Real.arctan (z 0 / z 1) + Real.pi / 2) := by ring
  refine vec2_ext ?_ ?_
  · change Real.cos _ = ‖z‖⁻¹ * z 0
    rw [hrw, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_arctan, hsq]
    have := h1.ne; have := hn.ne'; field_simp
  · change Real.sin _ = ‖z‖⁻¹ * z 1
    rw [hrw, Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_arctan, hsq]
    have := h1.ne; have := hn.ne'; field_simp

private lemma unitCirc_argBranch {z : E2} (hz : z ≠ 0) :
    unitCirc (argBranch z) = ‖z‖⁻¹ • z := by
  unfold argBranch
  split_ifs with h0 h1 h2
  · exact unitCirc_arctan_pos h0
  · exact unitCirc_acot_pos h1
  · exact unitCirc_acot_neg h2
  · have hz1 : z 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    have hz0 : z 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) fun h ↦ hz (vec2_ext h hz1)
    simpa [hz1] using unitCirc_arctan_neg hz0

private lemma unitCirc_eq_iff_two_pi_int {a b : ℝ} (h : unitCirc a = unitCirc b) :
    ∃ m : ℤ, a = b + m * (2 * Real.pi) := by
  have hc : Real.cos a = Real.cos b := congrArg (fun z : E2 ↦ z 0) h
  have hs : Real.sin a = Real.sin b := congrArg (fun z : E2 ↦ z 1) h
  have hcd : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs]; linarith [Real.sin_sq_add_cos_sq b]
  rw [Real.cos_eq_one_iff] at hcd
  obtain ⟨m, hm⟩ := hcd
  exact ⟨m, by linarith⟩

private lemma exists_local_smooth_arg {z₀ : E2} (hz₀ : z₀ ≠ 0) :
    ∃ g : E2 → ℝ, ContDiffAt ℝ smoothTop g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, unitCirc (g z) = ‖z‖⁻¹ • z := by
  have hca : ∀ {f : E2 → ℝ}, ContDiffAt ℝ smoothTop f z₀ →
      ContDiffAt ℝ smoothTop (fun z ↦ Real.arctan (f z)) z₀ := fun hf ↦
    (Real.contDiff_arctan.contDiffAt.of_le le_top).comp z₀ hf
  by_cases h0 : 0 < z₀ 0
  · refine ⟨fun z ↦ Real.arctan (z 1 / z 0),
      hca ((contDiff_coord2 1).contDiffAt.div (contDiff_coord2 0).contDiffAt h0.ne'), ?_⟩
    filter_upwards [((contDiff_coord2 0).continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds h0]
      with z hz using unitCirc_arctan_pos hz
  · by_cases h1 : 0 < z₀ 1
    · refine ⟨fun z ↦ Real.pi / 2 - Real.arctan (z 0 / z 1),
        contDiffAt_const.sub
          (hca ((contDiff_coord2 0).contDiffAt.div (contDiff_coord2 1).contDiffAt h1.ne')), ?_⟩
      filter_upwards [((contDiff_coord2 1).continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds h1]
        with z hz using unitCirc_acot_pos hz
    · by_cases h2 : z₀ 1 < 0
      · refine ⟨fun z ↦ -(Real.pi / 2) - Real.arctan (z 0 / z 1),
          contDiffAt_const.sub
            (hca ((contDiff_coord2 0).contDiffAt.div (contDiff_coord2 1).contDiffAt h2.ne)), ?_⟩
        filter_upwards [((contDiff_coord2 1).continuous.isOpen_preimage _ isOpen_Iio).mem_nhds h2]
          with z hz using unitCirc_acot_neg hz
      · have hz1 : z₀ 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        have hz0 : z₀ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) fun h ↦ hz₀ (vec2_ext h hz1)
        refine ⟨fun z ↦ Real.pi + Real.arctan (z 1 / z 0),
          contDiffAt_const.add
            (hca ((contDiff_coord2 1).contDiffAt.div (contDiff_coord2 0).contDiffAt hz0.ne)), ?_⟩
        filter_upwards [((contDiff_coord2 0).continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hz0]
          with z hz using unitCirc_arctan_neg hz

private lemma fullPrim_eq_of_unitCirc_eq {n : ℕ} {α : DiffForm n 1} (hα : IsSmoothForm α)
    (hcl : IsClosedOneForm α) (p : E3) {u w : Fin (2 * n - 2) → ℝ}
    (h : ∀ k, unitCirc (u k) = unitCirc (w k)) :
    fullPrim α p u = fullPrim α p w := by
  have hint_shift : ∀ (v : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) (m : ℤ),
      fullPrim α p (Function.update v k (v k + m * (2 * Real.pi))) = fullPrim α p v := by
    intro v k m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have heq : v k + ↑((m : ℤ) + 1) * (2 * Real.pi) =
          v k + (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
      rw [heq, ← ih]
      simpa using fullPrim_periodic hα hcl p (Function.update v k (v k + m * (2 * Real.pi))) k
    | pred m ih =>
      have hstep := fullPrim_periodic hα hcl p
        (Function.update v k (v k + ↑(-↑m - 1 : ℤ) * (2 * Real.pi))) k
      simp only [Function.update_self, Function.update_idem] at hstep
      have heq : v k + ↑(-↑m - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
          v k + ↑(-(m : ℤ)) * (2 * Real.pi) := by push_cast; ring
      rw [heq, ih] at hstep
      simpa [sub_eq_add_neg] using hstep.symm
  have hfin : ∀ (S : Finset (Fin (2 * n - 2))) (v : Fin (2 * n - 2) → ℝ),
      (∀ k, unitCirc (v k) = unitCirc (w k)) → (∀ k ∉ S, v k = w k) →
      fullPrim α p v = fullPrim α p w := by
    intro S; refine Finset.induction_on S ?_ ?_
    · intro v _ hS; congr 1; ext k; exact hS k (Finset.notMem_empty k)
    · intro k S hkS ih v huc hS
      obtain ⟨m, hm⟩ := unitCirc_eq_iff_two_pi_int (huc k)
      have hv : v = Function.update (Function.update v k (w k)) k
          (w k + m * (2 * Real.pi)) := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [hm]
        · simp [hjk]
      rw [hv]
      have hs := hint_shift (Function.update v k (w k)) k m
      have h1 : Function.update (Function.update v k (w k)) k
          (Function.update v k (w k) k + m * (2 * Real.pi)) =
          Function.update (Function.update v k (w k)) k (w k + m * (2 * Real.pi)) := by simp
      rw [h1] at hs; rw [hs]
      refine ih (Function.update v k (w k)) (fun j ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, huc j]
      · by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, hS j (by simp [Finset.mem_insert, hjk, hj])]
  exact hfin Finset.univ u h fun k hk ↦ (hk (Finset.mem_univ k)).elim

/-- If all `2n - 2` torus periods of a smooth closed `1`-form `α` vanish, then `α` is de Rham
exact on `S² × T^{2n-2}`. -/
private lemma isDeRhamExact_of_periods_zero {n : ℕ} {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α)
    (hper : ∀ k : Fin (2 * n - 2), leePeriod α k = 0) :
    IsDeRhamExact α := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hb_s : ContDiff ℝ smoothTop b := b.contDiff
  have hb_one : ∀ s : ℝ, |s - 1| ≤ 1 / 2 → b s = 1 := fun s hs ↦
    b.one_of_mem_closedBall (show dist s 1 ≤ b.rIn by change |s - 1| ≤ 1 / 2; exact hs)
  have hb_zero : ∀ s : ℝ, s ≤ 1 / 4 → b s = 0 := fun s hs ↦
    b.zero_of_le_dist (show b.rOut ≤ dist s 1 by
      change (3 / 4 : ℝ) ≤ |s - 1|; rw [abs_of_nonpos (by linarith)]; linarith)
  let cutoff : AmbientSpace n → ℝ :=
    fun x ↦ b (‖x.1‖ ^ 2) * ∏ k : Fin (2 * n - 2), b (‖x.2 k‖ ^ 2)
  have hcut_s : ContDiff ℝ smoothTop cutoff := by
    have hnsq3 : ContDiff ℝ smoothTop (fun x : AmbientSpace n ↦ ‖x.1‖ ^ 2) := by
      have : (fun x : AmbientSpace n ↦ ‖x.1‖ ^ 2) =
          fun x ↦ x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by ext x; exact norm_sq_vec3 x.1
      rw [this]
      exact ((((contDiff_coord3 0).comp contDiff_fst).pow 2).add
        (((contDiff_coord3 1).comp contDiff_fst).pow 2)).add
        (((contDiff_coord3 2).comp contDiff_fst).pow 2)
    have hnsq2 : ∀ k : Fin (2 * n - 2),
        ContDiff ℝ smoothTop (fun x : AmbientSpace n ↦ ‖x.2 k‖ ^ 2) := fun k ↦ by
      have : (fun x : AmbientSpace n ↦ ‖x.2 k‖ ^ 2) =
          fun x ↦ (x.2 k 0) ^ 2 + (x.2 k 1) ^ 2 := by ext x; exact norm_sq_vec2 (x.2 k)
      rw [this]
      have hk : ContDiff ℝ smoothTop (fun x : AmbientSpace n ↦ x.2 k) :=
        (contDiff_apply ℝ E2 k).comp contDiff_snd
      exact (((contDiff_coord2 0).comp hk).pow 2).add (((contDiff_coord2 1).comp hk).pow 2)
    have hprod : ∀ S : Finset (Fin (2 * n - 2)),
        ContDiff ℝ smoothTop (fun x : AmbientSpace n ↦ ∏ k ∈ S, b (‖x.2 k‖ ^ 2)) := fun S ↦ by
      refine Finset.induction_on S contDiff_const fun k S hkS ih ↦ ?_
      have hm : ContDiff ℝ smoothTop (fun x : AmbientSpace n ↦
          b (‖x.2 k‖ ^ 2) * ∏ j ∈ S, b (‖x.2 j‖ ^ 2)) := (hb_s.comp (hnsq2 k)).mul ih
      exact (show (fun x : AmbientSpace n ↦ ∏ j ∈ insert k S, b (‖x.2 j‖ ^ 2)) =
        fun x ↦ b (‖x.2 k‖ ^ 2) * ∏ j ∈ S, b (‖x.2 j‖ ^ 2) from
          funext fun _ ↦ Finset.prod_insert hkS) ▸ hm
    exact (hb_s.comp hnsq3).mul (hprod Finset.univ)
  let raw : AmbientSpace n → ℝ :=
    fun x ↦ fullPrim α (‖x.1‖⁻¹ • x.1) (fun k ↦ argBranch (x.2 k))
  let F : AmbientSpace n → ℝ := fun x ↦ cutoff x * raw x
  have hraw_s : ∀ x₀ : AmbientSpace n, x₀.1 ≠ 0 → (∀ k, x₀.2 k ≠ 0) →
      ContDiffAt ℝ smoothTop raw x₀ := by
    intro x₀ hx1 hx2
    have hch := fun k ↦ exists_local_smooth_arg (hx2 k)
    choose g hg_s hg_eq using hch
    let loc : AmbientSpace n → ℝ :=
      fun x ↦ spherePrim α (‖x.1‖⁻¹ • x.1) (fun k ↦ g k (x.2 k)) +
        torusPrim α (fun k ↦ g k (x.2 k))
    have hg_vec : ContDiffAt ℝ smoothTop
        (fun x : AmbientSpace n ↦ fun k ↦ g k (x.2 k)) x₀ :=
      contDiffAt_pi.mpr fun k ↦
        (hg_s k).comp x₀ (((contDiff_apply ℝ E2 k).comp contDiff_snd).contDiffAt)
    have hloc_s : ContDiffAt ℝ smoothTop loc x₀ := by
      have h1 : ContDiffAt ℝ smoothTop
          (fun x : AmbientSpace n ↦ spherePrim α (‖x.1‖⁻¹ • x.1) (fun k ↦ g k (x.2 k))) x₀ := by
        let G : E3 × (Fin (2 * n - 2) → ℝ) → ℝ := fun q ↦ spherePrim α (‖q.1‖⁻¹ • q.1) q.2
        let H : AmbientSpace n → E3 × (Fin (2 * n - 2) → ℝ) :=
          fun x ↦ (x.1, fun k ↦ g k (x.2 k))
        have hG : ContDiffAt ℝ smoothTop G (H x₀) :=
          contDiffAt_spherePrim_norm hα hcl hx1 (fun k ↦ g k (x₀.2 k))
        have hH : ContDiffAt ℝ smoothTop H x₀ := contDiffAt_fst.prodMk hg_vec
        exact hG.comp x₀ hH
      have h2 : ContDiffAt ℝ smoothTop
          (fun x : AmbientSpace n ↦ torusPrim α (fun k ↦ g k (x.2 k))) x₀ :=
        (contDiff_torusPrim hα).contDiffAt.comp x₀ hg_vec
      exact h1.add h2
    refine hloc_s.congr_of_eventuallyEq ?_
    have hev_all : ∀ᶠ x : AmbientSpace n in 𝓝 x₀,
        (∀ k, x.2 k ≠ 0) ∧ ∀ k, unitCirc (g k (x.2 k)) = ‖x.2 k‖⁻¹ • x.2 k := by
      refine Filter.eventually_and.mpr ⟨Filter.eventually_all.mpr fun k ↦
        (((continuous_apply k).comp (continuous_snd : Continuous
          (Prod.snd : AmbientSpace n → Fin (2 * n - 2) → E2))).isOpen_preimage _
          isOpen_ne).mem_nhds (hx2 k),
        Filter.eventually_all.mpr fun k ↦
          (((continuous_apply k).comp (continuous_snd : Continuous
            (Prod.snd : AmbientSpace n → Fin (2 * n - 2) → E2))).continuousAt).eventually
            (hg_eq k)⟩
    filter_upwards [hev_all] with x ⟨hne, hgk⟩
    exact (fullPrim_eq_of_unitCirc_eq hα hcl (‖x.1‖⁻¹ • x.1) fun k ↦
      (unitCirc_argBranch (hne k)).trans (hgk k).symm)
  have hF_s : ContDiff ℝ smoothTop F := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    by_cases h1 : x₀.1 = 0
    · have hev : ∀ᶠ x : AmbientSpace n in 𝓝 x₀, F x = 0 := by
        have hlt : ‖x₀.1‖ ^ 2 < 1 / 4 := by rw [h1, norm_zero]; norm_num
        filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hlt)] with x (hx : ‖x.1‖ ^ 2 < 1 / 4)
        simp [F, cutoff, hb_zero _ hx.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · by_cases h2 : ∀ k, x₀.2 k ≠ 0
      · exact hcut_s.contDiffAt.mul (hraw_s x₀ h1 h2)
      · push Not at h2; obtain ⟨k, hk⟩ := h2
        have hev : ∀ᶠ x : AmbientSpace n in 𝓝 x₀, F x = 0 := by
          have hlt : ‖x₀.2 k‖ ^ 2 < 1 / 4 := by rw [hk, norm_zero]; norm_num
          have hck : Continuous (fun x : AmbientSpace n ↦ ‖x.2 k‖ ^ 2) :=
            (((continuous_apply k).comp continuous_snd).norm).pow 2
          filter_upwards [hck.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)]
            with x (hx : ‖x.2 k‖ ^ 2 < 1 / 4)
          have hp0 : (∏ j : Fin (2 * n - 2), b (‖x.2 j‖ ^ 2)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (hb_zero _ hx.le)
          simp [F, cutoff, hp0]
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  refine ⟨F, hF_s, fun x hx v hv ↦ ?_⟩
  have hF_eq_raw : F =ᶠ[𝓝 x] raw := by
    have hev1 : ∀ᶠ y : AmbientSpace n in 𝓝 x, |‖y.1‖ ^ 2 - 1| < 1 / 2 :=
      ((continuous_fst.norm.pow 2).sub continuous_const).norm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp [hx.1]))
    have hev2 : ∀ᶠ y : AmbientSpace n in 𝓝 x, ∀ k, |‖y.2 k‖ ^ 2 - 1| < 1 / 2 :=
      Filter.eventually_all.mpr fun k ↦
        ((((continuous_apply k).comp continuous_snd).norm.pow 2).sub
          continuous_const).norm.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simp [hx.2 k]))
    filter_upwards [hev1, hev2] with y hy1 hy2
    have hc1 : b (‖y.1‖ ^ 2) = 1 := hb_one _ (by simpa [Real.norm_eq_abs] using hy1.le)
    have hc2 : ∀ k, b (‖y.2 k‖ ^ 2) = 1 := fun k ↦
      hb_one _ (by simpa [Real.norm_eq_abs] using (hy2 k).le)
    simp [F, cutoff, hc1, hc2]
  have hfd_eq : fderiv ℝ F x = fderiv ℝ raw x := hF_eq_raw.fderiv_eq
  rw [hfd_eq]
  -- decompose v = sphVec n v.1 + ∑ k, c_k • torVec n u₀ k where u₀ k = argBranch (x.2 k)
  let u₀ : Fin (2 * n - 2) → ℝ := fun k ↦ argBranch (x.2 k)
  have hx1_ne : x.1 ≠ 0 := fun h ↦ by have := hx.1; simp [h] at this
  have hx2_ne : ∀ k, x.2 k ≠ 0 := fun k h ↦ by have := hx.2 k; simp [h] at this
  have hcov_x : coverMap n x.1 u₀ = x :=
    Prod.ext rfl (funext fun k ↦ by
      have h := unitCirc_argBranch (hx2_ne k)
      rwa [hx.2 k, inv_one, one_smul] at h)
  let a : Fin (2 * n - 2) → ℝ := fun k ↦ inner ℝ (unitCircD (u₀ k)) (v.2 k)
  have hv_decomp : v = sphVec n v.1 + ∑ k : Fin (2 * n - 2), a k • torVec n u₀ k := by
    apply Prod.ext
    · have hsum0 : (∑ j : Fin (2 * n - 2), a j • torVec n u₀ j).1 = 0 := by
        have : ∀ S : Finset (Fin (2 * n - 2)), (∑ j ∈ S, a j • torVec n u₀ j).1 = 0 := fun S ↦
          Finset.induction_on S rfl fun j S hj ih ↦ by
            rw [Finset.sum_insert hj, Prod.fst_add, ih]; simp [torVec]
        exact this Finset.univ
      simp [sphVec, hsum0]
    · refine funext fun k ↦ ?_
      have hzk : x.2 k = unitCirc (u₀ k) := by
        have h := unitCirc_argBranch (hx2_ne k)
        rw [hx.2 k, inv_one, one_smul] at h; exact h.symm
      have horth : Real.cos (u₀ k) * v.2 k 0 + Real.sin (u₀ k) * v.2 k 1 = 0 := by
        have h0 := hv.2 k; rw [hzk, inner_vec2] at h0
        simpa only [unitCirc, vec2_0, vec2_1] using h0
      have hak : a k = -Real.sin (u₀ k) * v.2 k 0 + Real.cos (u₀ k) * v.2 k 1 := by
        simp [a, inner_vec2, unitCircD, vec2_0, vec2_1]
      have hcs := Real.cos_sq_add_sin_sq (u₀ k)
      have hvk : v.2 k = a k • unitCircD (u₀ k) := vec2_ext
        (by
          change v.2 k 0 = a k * -Real.sin (u₀ k)
          rw [hak]; linear_combination -v.2 k 0 * hcs + Real.cos (u₀ k) * horth)
        (by
          change v.2 k 1 = a k * Real.cos (u₀ k)
          rw [hak]; linear_combination -v.2 k 1 * hcs + Real.sin (u₀ k) * horth)
      have hrhs : (sphVec n v.1 + ∑ j : Fin (2 * n - 2), a j • torVec n u₀ j).2 k =
          a k • unitCircD (u₀ k) := by
        have hsum2 : ∀ S : Finset (Fin (2 * n - 2)),
            (∑ j ∈ S, a j • torVec n u₀ j).2 k = if k ∈ S then a k • unitCircD (u₀ k) else 0 :=
          fun S ↦ Finset.induction_on S (by simp) fun j S hj ih ↦ by
            rw [Finset.sum_insert hj, Prod.snd_add, Pi.add_apply, ih]
            by_cases hkj : k = j
            · subst hkj; simp [torVec, hj]
            · simp [torVec, Finset.mem_insert, hkj]
        simp [sphVec, hsum2 Finset.univ]
      rw [hrhs, hvk]
  have hraw_d : DifferentiableAt ℝ raw x :=
    (hraw_s x hx1_ne hx2_ne).differentiableAt smoothTop_ne_zero
  -- directional derivative along sphVec n v.1
  have hsph : fderiv ℝ raw x (sphVec n v.1) = α x ![sphVec n v.1] := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ raw (x + t • sphVec n v.1))
        (fderiv ℝ raw x (sphVec n v.1)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t • sphVec n v.1) (sphVec n v.1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sphVec n v.1)).const_add x
      have h0 : HasFDerivAt raw (fderiv ℝ raw x) (x + (0 : ℝ) • sphVec n v.1) := by
        simpa using hraw_d.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hlin
    have heq : (fun t : ℝ ↦ raw (x + t • sphVec n v.1)) =
        fun t ↦ spherePrim α (‖x.1 + t • v.1‖⁻¹ • (x.1 + t • v.1)) u₀ + torusPrim α u₀ := by
      ext t; simp [raw, fullPrim, sphVec, u₀]
    rw [heq] at hcomp
    have hlin1 : HasDerivAt (fun t : ℝ ↦ x.1 + t • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v.1).const_add x.1
    have hgd : DifferentiableAt ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u₀) x.1 :=
      differentiableAt_spherePrim_left hα hcl hx1_ne u₀
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ spherePrim α (‖x.1 + t • v.1‖⁻¹ • (x.1 + t • v.1)) u₀ + torusPrim α u₀)
        (fderiv ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u₀) x.1 v.1) 0 :=
      ((by simpa using hgd.hasFDerivAt : HasFDerivAt _ _ (x.1 + (0 : ℝ) • v.1)).comp_hasDerivAt
        0 hlin1).add_const _
    rw [hcomp.unique hd2, spherePrim_hasDeriv_sph hα hcl hx.1 hv.1 u₀, hcov_x]
  -- directional derivative along torVec n u₀ k
  have htor : ∀ k : Fin (2 * n - 2),
      fderiv ℝ raw x (torVec n u₀ k) = α x ![torVec n u₀ k] := by
    intro k
    let γ : ℝ → AmbientSpace n := fun τ ↦ coverMap n x.1 (Function.update u₀ k τ)
    have hγ0 : γ (u₀ k) = x := by simpa [γ] using hcov_x
    have hγd : HasDerivAt γ (torVec n u₀ k) (u₀ k) := by
      simpa [γ] using hasDerivAt_coverMap_tor n x.1 u₀ k (u₀ k)
    have hcomp : HasDerivAt (raw ∘ γ) (fderiv ℝ raw x (torVec n u₀ k)) (u₀ k) := by
      have hr0 : HasFDerivAt raw (fderiv ℝ raw x) (γ (u₀ k)) := by
        rw [hγ0]; exact hraw_d.hasFDerivAt
      exact hr0.comp_hasDerivAt (u₀ k) hγd
    have hraw_γ : ∀ τ, (raw ∘ γ) τ = fullPrim α x.1 (Function.update u₀ k τ) := by
      intro τ
      simp only [Function.comp, raw, γ, coverMap, hx.1, inv_one, one_smul]
      refine fullPrim_eq_of_unitCirc_eq hα hcl x.1 fun j ↦ ?_
      have hne : unitCirc (Function.update u₀ k τ j) ≠ 0 := fun h ↦ by
        have := norm_unitCirc (Function.update u₀ k τ j); simp [h] at this
      rw [unitCirc_argBranch hne, norm_unitCirc, inv_one, one_smul]
    have hfp : HasDerivAt (fun τ ↦ fullPrim α x.1 (Function.update u₀ k τ))
        (α x ![torVec n u₀ k]) (u₀ k) := by
      have h1 := spherePrim_hasDeriv_tor hα hcl hx.1 u₀ k
      have h2 := torusPrim_hasDeriv hα hcl u₀ k
      have h12 := h1.add h2
      rwa [hper k, hcov_x,
        show α x ![torVec n u₀ k] - α (coverMap n northPole u₀) ![torVec n u₀ k] +
        (α (coverMap n northPole u₀) ![torVec n u₀ k] - 0) = α x ![torVec n u₀ k] by ring] at h12
    simp_rw [← hraw_γ] at hfp
    exact hcomp.unique hfp
  let L : AmbientSpace n →L[ℝ] ℝ :=
    (form1ToCLM n) (α x)
  have hL : ∀ w, L w = α x ![w] := fun w ↦
    congrArg (α x) (funext fun i ↦ by fin_cases i; rfl)
  rw [← hL, hv_decomp, map_add, map_add, map_sum, map_sum, hsph, hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, htor k, hL]

/-! ### Section 4: Conformally rescaled sphere area and the period ODE -/

private noncomputable def sphereArea {n : ℕ} (ω : DiffForm n 2) (α : DiffForm n 1)
    (u : Fin (2 * n - 2) → ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..Real.pi,
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-fullPrim α (sphMap ϑ φ) u) *
        ω (coverMap n (sphMap ϑ φ) u) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)]

private lemma contDiff_fullPrim_sph {n : ℕ} {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α) :
    ContDiff ℝ smoothTop
      (fun q : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ fullPrim α (sphMap q.1.1 q.1.2) q.2) := by
  have heq : (fun q : (ℝ × ℝ) × (Fin (2 * n - 2) → ℝ) ↦ spherePrim α (sphMap q.1.1 q.1.2) q.2) =
      fun q ↦ spherePrim α (‖sphMap q.1.1 q.1.2‖⁻¹ • sphMap q.1.1 q.1.2) q.2 := by
    ext q; simp [norm_sphMap]
  refine ContDiff.add ?_ ((contDiff_torusPrim hα).comp contDiff_snd)
  rw [heq]
  rw [contDiff_iff_contDiffAt]; intro q
  have hne : sphMap q.1.1 q.1.2 ≠ 0 := fun h ↦ by
    have := norm_sphMap q.1.1 q.1.2; rw [h, norm_zero] at this; norm_num at this
  exact (contDiffAt_spherePrim_norm hα hcl hne q.2).comp q
    ((contDiff_sphMap.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd)

private lemma contDiff_exp_neg_fullPrim {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α)
    {f g : E → ℝ} {w : E → Fin (2 * n - 2) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) (hw : ContDiff ℝ smoothTop w) :
    ContDiff ℝ smoothTop (fun x ↦ Real.exp (-fullPrim α (sphMap (f x) (g x)) (w x))) := by
  have hexp : ContDiff ℝ smoothTop Real.exp := Real.contDiff_exp.of_le le_top
  have h1 : ContDiff ℝ smoothTop (fun x ↦ -fullPrim α (sphMap (f x) (g x)) (w x)) :=
    ((contDiff_fullPrim_sph hα hcl).comp ((hf.prodMk hg).prodMk hw)).neg
  exact hexp.comp h1

private lemma hasDerivAt_fullPrim_ϑ {n : ℕ} {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α)
    (ϑ φ : ℝ) (u : Fin (2 * n - 2) → ℝ) :
    HasDerivAt (fun s ↦ fullPrim α (sphMap s φ) u)
      (α (coverMap n (sphMap ϑ φ) u) ![sphVec n (sphDϑ ϑ φ)]) ϑ := by
  have hp0 : sphMap ϑ φ ≠ 0 := fun h ↦ by have := norm_sphMap ϑ φ; simp [h] at this
  have hgd : DifferentiableAt ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) (sphMap ϑ φ) :=
    differentiableAt_spherePrim_left hα hcl hp0 u
  have hc := (hgd.hasFDerivAt.comp_hasDerivAt ϑ (hasDerivAt_sphMap_ϑ ϑ φ)).add_const (torusPrim α u)
  rw [spherePrim_hasDeriv_sph hα hcl (norm_sphMap ϑ φ) (inner_sphMap_Dϑ ϑ φ) u] at hc
  simpa [fullPrim, norm_sphMap] using hc

private lemma hasDerivAt_fullPrim_φ {n : ℕ} {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α)
    (ϑ φ : ℝ) (u : Fin (2 * n - 2) → ℝ) :
    HasDerivAt (fun s ↦ fullPrim α (sphMap ϑ s) u)
      (α (coverMap n (sphMap ϑ φ) u) ![sphVec n (sphDφ ϑ φ)]) φ := by
  have hp0 : sphMap ϑ φ ≠ 0 := fun h ↦ by have := norm_sphMap ϑ φ; simp [h] at this
  have hgd : DifferentiableAt ℝ (fun q : E3 ↦ spherePrim α (‖q‖⁻¹ • q) u) (sphMap ϑ φ) :=
    differentiableAt_spherePrim_left hα hcl hp0 u
  have hc := (hgd.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sphMap_φ ϑ φ)).add_const (torusPrim α u)
  rw [spherePrim_hasDeriv_sph hα hcl (norm_sphMap ϑ φ) (inner_sphMap_Dφ ϑ φ) u] at hc
  simpa [fullPrim, norm_sphMap] using hc

private lemma hasDerivAt_fullPrim_tor {n : ℕ} {α : DiffForm n 1}
    (hα : IsSmoothForm α) (hcl : IsClosedOneForm α)
    {p : E3} (hp : ‖p‖ = 1) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    HasDerivAt (fun τ ↦ fullPrim α p (Function.update u k τ))
      (α (coverMap n p u) ![torVec n u k] - leePeriod α k) (u k) := by
  have h := (spherePrim_hasDeriv_tor hα hcl hp u k).add (torusPrim_hasDeriv hα hcl u k)
  rwa [show α (coverMap n p u) ![torVec n u k] - α (coverMap n northPole u) ![torVec n u k] +
        (α (coverMap n northPole u) ![torVec n u k] - leePeriod α k) =
      α (coverMap n p u) ![torVec n u k] - leePeriod α k by ring] at h

private lemma contDiff_form2_eval_gen {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hω : ContDiff ℝ smoothTop ω) {c v₀ v₁ : E → V}
    (hc : ContDiff ℝ smoothTop c) (hv₀ : ContDiff ℝ smoothTop v₀)
    (hv₁ : ContDiff ℝ smoothTop v₁) :
    ContDiff ℝ smoothTop (fun x ↦ ω (c x) ![v₀ x, v₁ x]) :=
by
  have hB : ContDiff ℝ smoothTop
      (fun p : (V [⋀^Fin 2]→L[ℝ] ℝ) × V ↦ form2Apply1 p.1 p.2) :=
    (isBoundedBilinearMap_form2Apply1 V).contDiff.of_le le_top
  have h1 : ContDiff ℝ smoothTop (fun x ↦ form2Apply1 (ω (c x)) (v₀ x)) :=
    hB.comp ((hω.comp hc).prodMk hv₀)
  exact h1.clm_apply hv₁

private lemma contDiff_sphVec (n : ℕ) : ContDiff ℝ smoothTop (sphVec n) :=
  contDiff_id.prodMk (contDiff_const (c := (0 : Fin (2 * n - 2) → E2)))

private lemma contDiff_sphVec_Dϑ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f g : E → ℝ} (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) :
    ContDiff ℝ smoothTop (fun x ↦ sphVec n (sphDϑ (f x) (g x))) :=
  (contDiff_sphVec n).comp (contDiff_vec3
    ((Real.contDiff_cos.comp hf).mul (Real.contDiff_cos.comp hg))
    ((Real.contDiff_cos.comp hf).mul (Real.contDiff_sin.comp hg))
    (Real.contDiff_sin.neg.comp hf))

private lemma contDiff_sphVec_Dφ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f g : E → ℝ} (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) :
    ContDiff ℝ smoothTop (fun x ↦ sphVec n (sphDφ (f x) (g x))) :=
  (contDiff_sphVec n).comp (contDiff_vec3
    ((Real.contDiff_sin.neg.comp hf).mul (Real.contDiff_sin.comp hg))
    ((Real.contDiff_sin.comp hf).mul (Real.contDiff_cos.comp hg))
    contDiff_const)

private lemma contDiff_form2_eval {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : DiffForm n 2} (hω : IsSmoothForm ω) {c v₀ v₁ : E → AmbientSpace n}
    (hc : ContDiff ℝ smoothTop c) (hv₀ : ContDiff ℝ smoothTop v₀)
    (hv₁ : ContDiff ℝ smoothTop v₁) :
    ContDiff ℝ smoothTop (fun x ↦ ω (c x) ![v₀ x, v₁ x]) :=
  contDiff_form2_eval_gen hω hc hv₀ hv₁

private lemma continuous_form2_eval_gen {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace E]
    {ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hω : Continuous ω) {c v₀ v₁ : E → V}
    (hc : Continuous c) (hv₀ : Continuous v₀) (hv₁ : Continuous v₁) :
    Continuous (fun x ↦ ω (c x) ![v₀ x, v₁ x]) :=
  ((isBoundedBilinearMap_form2Apply1 V).continuous.comp
    ((hω.comp hc).prodMk hv₀)).clm_apply hv₁

private lemma sphereArea_pointwise_id {n : ℕ} {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) (s₀ ϑ φ : ℝ) :
    let W : ℝ → ℝ → ℝ → ℝ := fun s τ ρ ↦
      Real.exp (-fullPrim α (sphMap τ ρ) (Function.update u k s))
    let x : ℝ → ℝ → ℝ → AmbientSpace n := fun s τ ρ ↦
      coverMap n (sphMap τ ρ) (Function.update u k s)
    deriv (fun s ↦ W s ϑ φ * ω (x s ϑ φ) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)]) s₀ -
      deriv (fun τ ↦ W s₀ τ φ * ω (x s₀ τ φ)
        ![torVec n (Function.update u k s₀) k, sphVec n (sphDφ τ φ)]) ϑ +
      deriv (fun ρ ↦ W s₀ ϑ ρ * ω (x s₀ ϑ ρ)
        ![torVec n (Function.update u k s₀) k, sphVec n (sphDϑ ϑ ρ)]) φ =
      leePeriod α k *
        (W s₀ ϑ φ * ω (x s₀ ϑ φ) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)]) := by
  obtain ⟨hω, hα, _, hcl, hdω⟩ := hlcs
  let W : ℝ → ℝ → ℝ → ℝ := fun s τ ρ ↦
    Real.exp (-fullPrim α (sphMap τ ρ) (Function.update u k s))
  let γ : (Fin 3 → ℝ) → AmbientSpace n := fun y ↦
    coverMap n (sphMap (y 1) (y 2)) (Function.update u k (y 0))
  have hγ : ContDiff ℝ smoothTop γ :=
    (contDiff_coverMap n).comp
      ((contDiff_sphMap.comp ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))).prodMk
        (contDiff_update_fun k (contDiff_const (c := u)) (contDiff_apply ℝ ℝ 0)))
  have hd0 : ∀ z : Fin 3 → ℝ, deriv (fun s ↦ γ (Function.update z 0 s)) (z 0) =
      torVec n (Function.update u k (z 0)) k := fun z ↦ by
    simpa [γ] using (hasDerivAt_coverMap_tor n (sphMap (z 1) (z 2)) u k (z 0)).deriv
  have hd1 : ∀ z : Fin 3 → ℝ, deriv (fun s ↦ γ (Function.update z 1 s)) (z 1) =
      sphVec n (sphDϑ (z 1) (z 2)) := fun z ↦ by
    simpa [γ] using (hasDerivAt_coverMap_sph n (hasDerivAt_sphMap_ϑ (z 1) (z 2)) _).deriv
  have hd2 : ∀ z : Fin 3 → ℝ, deriv (fun s ↦ γ (Function.update z 2 s)) (z 2) =
      sphVec n (sphDφ (z 1) (z 2)) := fun z ↦ by
    simpa [γ] using (hasDerivAt_coverMap_sph n (hasDerivAt_sphMap_φ (z 1) (z 2)) _).deriv
  let K12 : ℝ → ℝ → ℝ → ℝ := fun s τ ρ ↦
    W s τ ρ * ω (γ ![s, τ, ρ]) ![sphVec n (sphDϑ τ ρ), sphVec n (sphDφ τ ρ)]
  let K02 : ℝ → ℝ → ℝ → ℝ := fun s τ ρ ↦
    W s τ ρ * ω (γ ![s, τ, ρ]) ![torVec n (Function.update u k s) k, sphVec n (sphDφ τ ρ)]
  let K01 : ℝ → ℝ → ℝ → ℝ := fun s τ ρ ↦
    W s τ ρ * ω (γ ![s, τ, ρ]) ![torVec n (Function.update u k s) k, sphVec n (sphDϑ τ ρ)]
  change deriv (fun s ↦ K12 s ϑ φ) s₀ - deriv (fun τ ↦ K02 s₀ τ φ) ϑ +
    deriv (fun τ ↦ K01 s₀ ϑ τ) φ = leePeriod α k * K12 s₀ ϑ φ
  let y : Fin 3 → ℝ := ![s₀, ϑ, φ]
  let u₀ := Function.update u k s₀
  have hpb := pullback_extDeriv_two hω hγ y
  simp only [hd0, hd1, hd2] at hpb
  have hup0 : ∀ s, Function.update y 0 s = ![s, ϑ, φ] := fun s ↦ by
    ext i; fin_cases i <;> rfl
  have hup1 : ∀ s, Function.update y 1 s = ![s₀, s, φ] := fun s ↦ by
    ext i; fin_cases i <;> rfl
  have hup2 : ∀ s, Function.update y 2 s = ![s₀, ϑ, s] := fun s ↦ by
    ext i; fin_cases i <;> rfl
  simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hup0, hup1, hup2]
    at hpb
  have hlcs_pt := hdω (γ y) (coverMap_mem (norm_sphMap ϑ φ) u₀)
    ![torVec n u₀ k, sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)] fun i ↦ by
      fin_cases i
      · exact isTangent_torVec _ _ k
      · exact isTangent_sphVec (inner_sphMap_Dϑ ϑ φ) u₀
      · exact isTangent_sphVec (inner_sphMap_Dφ ϑ φ) u₀
  have hWs : HasDerivAt (fun s ↦ W s ϑ φ)
      (-((α (γ y) ![torVec n u₀ k] - leePeriod α k)) * W s₀ ϑ φ) s₀ := by
    have hf := hasDerivAt_fullPrim_tor hα hcl (norm_sphMap ϑ φ) u₀ k
    simp only [u₀, Function.update_self, Function.update_idem] at hf
    have he : HasDerivAt (fun s ↦ W s ϑ φ)
        (W s₀ ϑ φ * -((α (γ y) ![torVec n u₀ k] - leePeriod α k))) s₀ := hf.neg.exp
    rwa [mul_comm] at he
  have hWϑ : HasDerivAt (fun τ ↦ W s₀ τ φ)
      (-(α (γ y) ![sphVec n (sphDϑ ϑ φ)]) * W s₀ ϑ φ) ϑ := by
    have he : HasDerivAt (fun τ ↦ W s₀ τ φ)
        (W s₀ ϑ φ * -(α (γ y) ![sphVec n (sphDϑ ϑ φ)])) ϑ :=
      (hasDerivAt_fullPrim_ϑ hα hcl ϑ φ u₀).neg.exp
    rwa [mul_comm] at he
  have hWφ : HasDerivAt (fun τ ↦ W s₀ ϑ τ)
      (-(α (γ y) ![sphVec n (sphDφ ϑ φ)]) * W s₀ ϑ φ) φ := by
    have he : HasDerivAt (fun τ ↦ W s₀ ϑ τ)
        (W s₀ ϑ φ * -(α (γ y) ![sphVec n (sphDφ ϑ φ)])) φ :=
      (hasDerivAt_fullPrim_φ hα hcl ϑ φ u₀).neg.exp
    rwa [mul_comm] at he
  have hOs : DifferentiableAt ℝ
      (fun s ↦ ω (γ ![s, ϑ, φ]) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)]) s₀ :=
    (contDiff_form2_eval hω (hγ.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const)) contDiff_const contDiff_const).differentiable smoothTop_ne_zero s₀
  have hOϑ : DifferentiableAt ℝ
      (fun τ ↦ ω (γ ![s₀, τ, φ]) ![torVec n u₀ k, sphVec n (sphDφ τ φ)]) ϑ :=
    (contDiff_form2_eval hω (hγ.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const)) contDiff_const
(contDiff_sphVec_Dφ n contDiff_id contDiff_const)).differentiable smoothTop_ne_zero ϑ
  have hOφ : DifferentiableAt ℝ
      (fun τ ↦ ω (γ ![s₀, ϑ, τ]) ![torVec n u₀ k, sphVec n (sphDϑ ϑ τ)]) φ :=
    (contDiff_form2_eval hω (hγ.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_id)) contDiff_const
(contDiff_sphVec_Dϑ n contDiff_const contDiff_id)).differentiable smoothTop_ne_zero φ
  have hdK12 : deriv (fun s ↦ K12 s ϑ φ) s₀ = _ := (hWs.mul hOs.hasDerivAt).deriv
  have hdK02 : deriv (fun τ ↦ K02 s₀ τ φ) ϑ = _ := (hWϑ.mul hOϑ.hasDerivAt).deriv
  have hdK01 : deriv (fun τ ↦ K01 s₀ ϑ τ) φ = _ := (hWφ.mul hOφ.hasDerivAt).deriv
  rw [hdK12, hdK02, hdK01]
  simp only [wedgeOneTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlcs_pt
  have heq_pb : deriv (fun s ↦ ω (γ ![s, ϑ, φ]) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)])
        s₀ -
      deriv (fun τ ↦ ω (γ ![s₀, τ, φ]) ![torVec n u₀ k, sphVec n (sphDφ τ φ)]) ϑ +
      deriv (fun τ ↦ ω (γ ![s₀, ϑ, τ]) ![torVec n u₀ k, sphVec n (sphDϑ ϑ τ)]) φ =
      extDeriv ω (γ y) ![torVec n u₀ k, sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)] := hpb
  simp only [K12, y, u₀] at *
  linarith [congrArg (fun z ↦ W s₀ ϑ φ * z) (heq_pb.trans hlcs_pt)]
/-- Key differential identity for the conformally rescaled sphere area:
`d/ds A(u[k := s]) = c_k(α) * A(u[k := s])`. -/
private lemma contDiff_partial_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothTop f) :
    ContDiff ℝ smoothTop (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, q.2)) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, q.2)) q.1) =
      fun q ↦ fderiv ℝ f q (1, 0) := funext fun q ↦
    ((hf.differentiable smoothTop_ne_zero q).hasFDerivAt.comp_hasDerivAt q.1
      (hdProd (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (contDiff_fderiv_top hf)

private lemma contDiff_coverMap_triple (n : ℕ) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) :
    ContDiff ℝ smoothTop (fun q : (ℝ × ℝ) × ℝ ↦
      coverMap n (sphMap q.1.2 q.2) (Function.update u k q.1.1)) :=
  (contDiff_coverMap n).comp
    ((contDiff_sphMap.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      (contDiff_update_fun k (contDiff_const (c := u)) (contDiff_fst.comp contDiff_fst)))

private lemma hasDerivAt_double_integral_stokes
    {K12 : ℝ → ℝ → ℝ → ℝ} {K02 K01 : ℝ → ℝ → ℝ} {c s₀ : ℝ}
    (hK12 : ContDiff ℝ smoothTop (fun q : (ℝ × ℝ) × ℝ ↦ K12 q.1.1 q.1.2 q.2))
    (hK02 : ContDiff ℝ smoothTop (fun q : ℝ × ℝ ↦ K02 q.1 q.2))
    (hK01 : ∀ ϑ, ContDiff ℝ smoothTop (fun φ ↦ K01 ϑ φ))
    (hpt : ∀ ϑ φ, deriv (fun s ↦ K12 s ϑ φ) s₀ - deriv (fun τ ↦ K02 τ φ) ϑ +
      deriv (fun τ ↦ K01 ϑ τ) φ = c * K12 s₀ ϑ φ)
    (hper : ∀ ϑ, K01 ϑ (2 * Real.pi) = K01 ϑ 0)
    (hpole : ∀ φ, K02 0 φ = 0 ∧ K02 Real.pi φ = 0) :
    HasDerivAt (fun s ↦ ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K12 s ϑ φ)
      (c * ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K12 s₀ ϑ φ) s₀ := by
  have hdK02 : ContDiff ℝ smoothTop (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ K02 τ q.2) q.1) :=
    contDiff_partial_fst hK02
  let innerI : ℝ → ℝ → ℝ := fun s ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), K12 s ϑ φ
  have hinner_s : ContDiff ℝ smoothTop (Function.uncurry innerI) :=
    contDiff_param_intervalIntegral hK12 0 (2 * Real.pi)
  have hd_outer := hasDerivAt_param_intervalIntegral hinner_s 0 Real.pi s₀
  have hd_inner : ∀ ϑ, deriv (fun s ↦ innerI s ϑ) s₀ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ K12 s ϑ φ) s₀ := fun ϑ ↦ by
    have hs : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦ K12 p.1 ϑ p.2) :=
      hK12.comp ((contDiff_fst.prodMk (contDiff_const (c := ϑ))).prodMk contDiff_snd)
    exact (hasDerivAt_param_intervalIntegral (f := fun s φ ↦ K12 s ϑ φ) hs 0 (2 * Real.pi) s₀).deriv
  simp_rw [hd_inner] at hd_outer
  have hrew : ∀ ϑ, (∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ K12 s ϑ φ) s₀) =
      c * innerI s₀ ϑ + ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun τ ↦ K02 τ φ) ϑ := by
    intro ϑ
    have hpt' : ∀ φ, deriv (fun s ↦ K12 s ϑ φ) s₀ =
        (c * K12 s₀ ϑ φ + deriv (fun τ ↦ K02 τ φ) ϑ) - deriv (fun τ ↦ K01 ϑ τ) φ :=
      fun φ ↦ by linarith [hpt ϑ φ]
    simp_rw [hpt']
    have hi1 : IntervalIntegrable (fun φ ↦ c * K12 s₀ ϑ φ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hK12.continuous.comp
        ((continuous_const.prodMk continuous_const).prodMk continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ ↦ deriv (fun τ ↦ K02 τ φ) ϑ) volume 0 (2 * Real.pi) :=
      (hdK02.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun φ ↦ deriv (fun τ ↦ K01 ϑ τ) φ) volume 0 (2 * Real.pi) :=
      ((contDiff_deriv_top (hK01 ϑ)).continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ _ ↦ ((hK01 ϑ).differentiable smoothTop_ne_zero φ).hasDerivAt) hi3,
      hper ϑ, sub_self, sub_zero]
  simp_rw [hrew] at hd_outer
  have hj1 : IntervalIntegrable (fun ϑ ↦ c * innerI s₀ ϑ) volume 0 Real.pi :=
    (continuous_const.mul (hinner_s.continuous.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hj2 : IntervalIntegrable
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun τ ↦ K02 τ φ) ϑ) volume 0 Real.pi :=
    ((contDiff_param_intervalIntegral hdK02 0 (2 * Real.pi)).continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hj1 hj2, intervalIntegral.integral_const_mul,
    integral_swap_smooth (f := fun ϑ φ ↦ deriv (fun τ ↦ K02 τ φ) ϑ)
      hdK02 0 Real.pi 0 (2 * Real.pi)] at hd_outer
  have hvan : ∀ φ, (∫ ϑ in (0 : ℝ)..Real.pi, deriv (fun τ ↦ K02 τ φ) ϑ) = 0 := fun φ ↦ by
    have hs : ContDiff ℝ smoothTop (fun τ ↦ K02 τ φ) :=
      hK02.comp (contDiff_id.prodMk contDiff_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hs.differentiable smoothTop_ne_zero τ).hasDerivAt)
      ((contDiff_deriv_top hs).continuous.intervalIntegrable _ _),
      (hpole φ).2, (hpole φ).1, sub_self]
  simp_rw [hvan, intervalIntegral.integral_zero, add_zero] at hd_outer
  exact hd_outer

private lemma hasDerivAt_sphereArea {n : ℕ} {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ sphereArea ω α (Function.update u k s))
      (leePeriod α k * sphereArea ω α (Function.update u k s₀)) s₀ := by
  have hω := hlcs.1; have hα := hlcs.2.1; have hcl := hlcs.2.2.2.1
  let u₀ := Function.update u k s₀
  let tv₀ : AmbientSpace n := torVec n u₀ k
  refine hasDerivAt_double_integral_stokes
    (K02 := fun ϑ φ ↦ Real.exp (-fullPrim α (sphMap ϑ φ) u₀) *
      ω (coverMap n (sphMap ϑ φ) u₀) ![tv₀, sphVec n (sphDφ ϑ φ)])
    (K01 := fun ϑ φ ↦ Real.exp (-fullPrim α (sphMap ϑ φ) u₀) *
      ω (coverMap n (sphMap ϑ φ) u₀) ![tv₀, sphVec n (sphDϑ ϑ φ)])
    ?_ ?_ ?_ (fun ϑ φ ↦ sphereArea_pointwise_id hlcs u k s₀ ϑ φ) (fun ϑ ↦ ?_) (fun φ ↦ ?_)
  · exact (contDiff_exp_neg_fullPrim hα hcl (contDiff_snd.comp contDiff_fst) contDiff_snd
        (contDiff_update_fun k (contDiff_const (c := u)) (contDiff_fst.comp contDiff_fst))).mul
      (contDiff_form2_eval hω (contDiff_coverMap_triple n u k)
        (contDiff_sphVec_Dϑ n (contDiff_snd.comp contDiff_fst) contDiff_snd)
        (contDiff_sphVec_Dφ n (contDiff_snd.comp contDiff_fst) contDiff_snd))
  · exact (contDiff_exp_neg_fullPrim hα hcl contDiff_fst contDiff_snd
        (contDiff_const (c := u₀))).mul
      (contDiff_form2_eval hω
        ((contDiff_coverMap n).comp (contDiff_sphMap.prodMk (contDiff_const (c := u₀))))
        (contDiff_const (c := tv₀)) (contDiff_sphVec_Dφ n contDiff_fst contDiff_snd))
  · intro ϑ
    exact (contDiff_exp_neg_fullPrim hα hcl (contDiff_const (c := ϑ)) contDiff_id
        (contDiff_const (c := u₀))).mul
      (contDiff_form2_eval hω
        ((contDiff_coverMap n).comp
          ((contDiff_sphMap.comp ((contDiff_const (c := ϑ)).prodMk contDiff_id)).prodMk
            (contDiff_const (c := u₀))))
        (contDiff_const (c := tv₀)) (contDiff_sphVec_Dϑ n (contDiff_const (c := ϑ)) contDiff_id))
  · simpa only [zero_add] using
      show Real.exp (-fullPrim α (sphMap ϑ (0 + 2 * Real.pi)) u₀) *
          ω (coverMap n (sphMap ϑ (0 + 2 * Real.pi)) u₀)
            ![tv₀, sphVec n (sphDϑ ϑ (0 + 2 * Real.pi))] =
        Real.exp (-fullPrim α (sphMap ϑ 0) u₀) *
          ω (coverMap n (sphMap ϑ 0) u₀) ![tv₀, sphVec n (sphDϑ ϑ 0)] by
        rw [sphMap_add_two_pi, sphDϑ_add_two_pi]
  · have hz : ∀ p : E3, ω (coverMap n p u₀) ![tv₀, sphVec n 0] = 0 := fun p ↦ by
      exact form2_zero_right (ω (coverMap n p u₀)) tv₀
    exact ⟨by rw [sphDφ_zero, hz, mul_zero], by rw [sphDφ_pi, hz, mul_zero]⟩

private lemma sphereArea_update_eq {n : ℕ} {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (u : Fin (2 * n - 2) → ℝ) (k : Fin (2 * n - 2)) (s : ℝ) :
    sphereArea ω α (Function.update u k s) =
      Real.exp (leePeriod α k * s) * sphereArea ω α (Function.update u k 0) := by
  let g : ℝ → ℝ := fun τ ↦
    Real.exp (-(leePeriod α k * τ)) * sphereArea ω α (Function.update u k τ)
  have hgd : ∀ τ, HasDerivAt g 0 τ := by
    intro τ
    have hlin : HasDerivAt (fun r ↦ -(leePeriod α k * r)) (-(leePeriod α k * 1)) τ :=
      ((hasDerivAt_id' τ).const_mul (leePeriod α k)).neg
    have he := hlin.exp
    have hm := he.mul (hasDerivAt_sphereArea hlcs u k τ)
    have h0 : Real.exp (-(leePeriod α k * τ)) * -(leePeriod α k * 1) *
        sphereArea ω α (Function.update u k τ) +
        Real.exp (-(leePeriod α k * τ)) *
          (leePeriod α k * sphereArea ω α (Function.update u k τ)) = 0 := by ring
    rwa [h0] at hm
  have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hgd τ).differentiableAt)
    (fun τ ↦ (hgd τ).deriv) s 0
  simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul] at hc
  calc sphereArea ω α (Function.update u k s)
      = Real.exp (leePeriod α k * s) *
          (Real.exp (-(leePeriod α k * s)) * sphereArea ω α (Function.update u k s)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (leePeriod α k * s) * sphereArea ω α (Function.update u k 0) := by rw [hc]

private lemma periods_zero_of_sphereArea_ne_zero {n : ℕ} {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (hne : sphereArea ω α 0 ≠ 0) :
    ∀ k : Fin (2 * n - 2), leePeriod α k = 0 := by
  intro k
  have hode := sphereArea_update_eq hlcs 0 k (2 * Real.pi)
  have hup0 : Function.update (0 : Fin (2 * n - 2) → ℝ) k 0 = 0 := by simp
  have hper : sphereArea ω α (Function.update 0 k (2 * Real.pi)) = sphereArea ω α 0 := by
    have hfp : ∀ p : E3, fullPrim α p (Function.update 0 k (2 * Real.pi)) = fullPrim α p 0 := by
      intro p
      simpa using fullPrim_periodic hlcs.2.1 hlcs.2.2.2.1 p 0 k
    have hcov : ∀ p : E3, coverMap n p (Function.update 0 k (2 * Real.pi)) = coverMap n p 0 := by
      intro p; simp only [coverMap, Prod.mk.injEq, true_and]; refine funext fun j ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simpa using unitCirc_add_two_pi 0
      · simp [hjk]
    simp only [sphereArea, hfp, hcov]
  rw [hper, hup0] at hode
  have hexp : Real.exp (leePeriod α k * (2 * Real.pi)) = 1 :=
    mul_right_cancel₀ hne (by linarith)
  rw [Real.exp_eq_one_iff] at hexp
  exact (mul_eq_zero.mp hexp).resolve_right Real.two_pi_pos.ne'

private lemma sphereArea_const_of_periods_zero {n : ℕ} {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (hper : ∀ k : Fin (2 * n - 2), leePeriod α k = 0)
    (u : Fin (2 * n - 2) → ℝ) :
    sphereArea ω α u = sphereArea ω α 0 := by
  have hfin : ∀ (S : Finset (Fin (2 * n - 2))) (w : Fin (2 * n - 2) → ℝ),
      (∀ k ∉ S, w k = 0) → sphereArea ω α w = sphereArea ω α 0 := by
    intro S; refine Finset.induction_on S ?_ ?_
    · intro w hw; congr 1; ext k; exact hw k (Finset.notMem_empty k)
    · intro k S hkS ih w hw
      have h1 := sphereArea_update_eq hlcs w k (w k)
      rw [Function.update_eq_self, hper k, zero_mul, Real.exp_zero, one_mul] at h1
      rw [h1]
      refine ih (Function.update w k 0) fun j hj ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, hw j (by simp [Finset.mem_insert, hjk, hj])]
  exact hfin Finset.univ u fun k hk ↦ (hk (Finset.mem_univ k)).elim

private lemma intervalIntegral_pos_of_pos_on {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous f) (hpos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in a..b, f x := by
  have hnn : ∀ x ∈ Icc a b, 0 ≤ f x := by
    have hsub : Ioo a b ⊆ {x | 0 ≤ f x} := fun x hx ↦ (hpos x hx).le
    have hcl := closure_minimal hsub (isClosed_le continuous_const hcont)
    rwa [closure_Ioo hab.ne] at hcl
  exact intervalIntegral.integral_pos hab hcont.continuousOn
    (fun x hx ↦ hnn x (Ioc_subset_Icc_self hx))
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos _ ⟨by linarith, by linarith⟩⟩

/-! ### Section 5: Nonvanishing of conformally rescaled sphere area when all Lee periods vanish -/

private def evenI {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1, by omega⟩

private def oddI {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1 + 1, by omega⟩

private lemma evenI_ne_oddI {m : ℕ} (i j : Fin m) : evenI i ≠ oddI j := by
  intro h; have := congrArg Fin.val h; dsimp [evenI, oddI] at this; omega

private lemma evenI_inj {m : ℕ} {i j : Fin m} (h : evenI i = evenI j) : i = j := by
  ext; have := congrArg Fin.val h; dsimp [evenI] at this; omega

private lemma oddI_inj {m : ℕ} {i j : Fin m} (h : oddI i = oddI j) : i = j := by
  ext; have := congrArg Fin.val h; dsimp [oddI] at this; omega

private lemma eq_evenI_or_oddI {m : ℕ} (j : Fin (2 * m)) :
    (∃ i : Fin m, j = evenI i) ∨ (∃ i : Fin m, j = oddI i) := by
  have hi : j.1 / 2 < m := by omega
  by_cases h : j.1 % 2 = 0
  · left; exact ⟨⟨j.1 / 2, hi⟩, Fin.ext (by dsimp [evenI]; omega)⟩
  · right; exact ⟨⟨j.1 / 2, hi⟩, Fin.ext (by dsimp [oddI]; omega)⟩

private noncomputable def pfSum (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ (evenI i)) (σ (oddI i))

private lemma pfSum_eq_zero_of_row_col_zero {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (a : Fin (2 * m)) (hz : ∀ b, M a b = 0 ∧ M b a = 0) :
    pfSum m M = 0 := by
  refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_
  rcases eq_evenI_or_oddI (σ.symm a) with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : σ (evenI i) = a := by rw [← hi, Equiv.apply_symm_apply]
    rw [this]; exact (hz _).1
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : σ (oddI i) = a := by rw [← hi, Equiv.apply_symm_apply]
    rw [this]; exact (hz _).2

private lemma pfSum_scale_row_col {m : ℕ} {M M' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (a₀ : Fin (2 * m)) (c : ℝ)
    (h1 : ∀ b, b ≠ a₀ → M' a₀ b = c * M a₀ b ∧ M' b a₀ = c * M b a₀)
    (h2 : ∀ a b, a ≠ a₀ → b ≠ a₀ → M' a b = M a b) :
    pfSum m M' = c * pfSum m M := by
  simp only [pfSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  suffices hp : (∏ i : Fin m, M' (σ (evenI i)) (σ (oddI i))) =
      c * ∏ i : Fin m, M (σ (evenI i)) (σ (oddI i)) by rw [hp]; ring
  rcases eq_evenI_or_oddI (σ.symm a₀) with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M' (σ (evenI i)) (σ (oddI i)))
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ (evenI i)) (σ (oddI i)))
        (Finset.mem_univ i₀), ← mul_assoc]
    have ha : σ (evenI i₀) = a₀ := by rw [← hi₀, Equiv.apply_symm_apply]
    have hb : σ (oddI i₀) ≠ a₀ := fun h ↦
      evenI_ne_oddI i₀ i₀ (σ.injective (ha.trans h.symm))
    simp only [ha, (h1 _ hb).1, mul_assoc]
    refine congrArg (fun t ↦ c * (M a₀ (σ (oddI i₀)) * t))
      (Finset.prod_congr rfl fun i hi ↦ h2 _ _ ?_ ?_)
    · intro h; exact (Finset.mem_erase.mp hi).1 (evenI_inj (σ.injective (h.trans ha.symm)))
    · intro h; exact evenI_ne_oddI i₀ i (σ.injective (ha.trans h.symm))
  · rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M' (σ (evenI i)) (σ (oddI i)))
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ (evenI i)) (σ (oddI i)))
        (Finset.mem_univ i₀), ← mul_assoc]
    have hb : σ (oddI i₀) = a₀ := by rw [← hi₀, Equiv.apply_symm_apply]
    have ha : σ (evenI i₀) ≠ a₀ := fun h ↦
      evenI_ne_oddI i₀ i₀ (σ.injective (h.trans hb.symm))
    simp only [hb, (h1 _ ha).2, mul_assoc]
    refine congrArg (fun t ↦ c * (M (σ (evenI i₀)) a₀ * t))
      (Finset.prod_congr rfl fun i hi ↦ h2 _ _ ?_ ?_)
    · intro h; exact evenI_ne_oddI i i₀ (σ.injective (h.trans hb.symm))
    · intro h; exact (Finset.mem_erase.mp hi).1 (oddI_inj (σ.injective (h.trans hb.symm)))

private def pairFunEquiv (m : ℕ) :
    (Fin m → Fin (2 * m) × Fin (2 * m)) ≃ (Fin (2 * m) → Fin (2 * m)) where
  toFun g j := if j.1 % 2 = 0 then (g ⟨j.1 / 2, by omega⟩).1 else (g ⟨j.1 / 2, by omega⟩).2
  invFun f i := (f (evenI i), f (oddI i))
  left_inv g := funext fun i ↦ Prod.ext
    (by
      have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      dsimp only [evenI]; rw [if_pos (by omega), hdiv])
    (by
      have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      dsimp only [oddI]; rw [if_neg hmod, hdiv])
  right_inv f := funext fun j ↦ by
    by_cases h : j.1 % 2 = 0
    · have hj : evenI (⟨j.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [evenI]; omega)
      simp [h, hj]
    · have hj : oddI (⟨j.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [oddI]; omega)
      simp [h, hj]

private lemma pfSum_congr (m : ℕ) (M Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    pfSum m (Q.transpose * M * Q) = Q.det * pfSum m M := by
  have hentry : ∀ a b : Fin (2 * m), (Q.transpose * M * Q) a b =
      ∑ pq : Fin (2 * m) × Fin (2 * m), Q pq.1 a * Q pq.2 b * M pq.1 pq.2 := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hprod_split : ∀ (f : Fin (2 * m) → Fin (2 * m)) (σ : Equiv.Perm (Fin (2 * m))),
      (∏ i : Fin m, Q (f (evenI i)) (σ (evenI i)) * Q (f (oddI i)) (σ (oddI i))) =
        ∏ j : Fin (2 * m), Q (f j) (σ j) := by
    intro f σ
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim evenI oddI
        invFun := fun j ↦
          if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | i
          · have hm : (2 * i.1) % 2 = 0 := by omega
            simp only [Sum.elim_inl, evenI, hm, ↓reduceIte, Sum.inl.injEq]
            exact Fin.ext (by dsimp; omega)
          · have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
            simp only [Sum.elim_inr, oddI, hm, ↓reduceIte, Sum.inr.injEq]
            exact Fin.ext (by dsimp; omega)
        right_inv := fun j ↦ by
          by_cases h : j.1 % 2 = 0
          · simp only [h, ↓reduceIte, Sum.elim_inl]; exact Fin.ext (by dsimp [evenI]; omega)
          · simp only [h, ↓reduceIte, Sum.elim_inr]; exact Fin.ext (by dsimp [oddI]; omega) }
    rw [← Equiv.prod_comp e (fun j ↦ Q (f j) (σ j)), Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    rfl
  have hexp : ∀ σ : Equiv.Perm (Fin (2 * m)),
      (∏ i : Fin m, (Q.transpose * M * Q) (σ (evenI i)) (σ (oddI i))) =
        ∑ f : Fin (2 * m) → Fin (2 * m),
          (∏ j : Fin (2 * m), Q (f j) (σ j)) * ∏ i : Fin m, M (f (evenI i)) (f (oddI i)) := by
    intro σ
    simp_rw [hentry]
    rw [Fintype.prod_sum, ← Equiv.sum_comp (pairFunEquiv m).symm (fun g ↦
      ∏ i : Fin m, Q (g i).1 (σ (evenI i)) * Q (g i).2 (σ (oddI i)) * M (g i).1 (g i).2)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← hprod_split f σ]
    rfl
  have hS_not_inj : ∀ f : Fin (2 * m) → Fin (2 * m), ¬ Function.Injective f →
      (∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (2 * m), Q (f j) (σ j)) = 0 := by
    intro f hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨j₁, j₂, hfeq, hjne⟩ := hni
    set S := ∑ σ : Equiv.Perm (Fin (2 * m)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (2 * m), Q (f j) (σ j)
    have hneg : S = -S := by
      conv_lhs => dsimp only [S]; rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j₁ j₂))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsgn : ((Equiv.Perm.sign (σ * Equiv.swap j₁ j₂) : ℤ) : ℝ) =
          -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap hjne]; push_cast; ring
      have hpr : (∏ j : Fin (2 * m), Q (f j) ((σ * Equiv.swap j₁ j₂) j)) =
          ∏ j : Fin (2 * m), Q (f j) (σ j) := by
        rw [← Equiv.prod_comp (Equiv.swap j₁ j₂)
          (fun j ↦ Q (f j) ((σ * Equiv.swap j₁ j₂) j))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hfj : f (Equiv.swap j₁ j₂ j) = f j := by
          by_cases h1 : j = j₁
          · subst h1; simp [hfeq]
          · by_cases h2 : j = j₂
            · subst h2; simp [hfeq]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [Equiv.Perm.mul_apply, hfj]
      simp only [Equiv.coe_mulRight]
      rw [hsgn, hpr, neg_mul]
    linarith
  have hS_perm : ∀ τ : Equiv.Perm (Fin (2 * m)),
      (∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (2 * m), Q (τ j) (σ j)) =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * Q.det := by
    intro τ
    rw [Matrix.det_apply', Finset.mul_sum]
    let e : Equiv.Perm (Fin (2 * m)) ≃ Equiv.Perm (Fin (2 * m)) :=
      { toFun := fun ρ ↦ ρ⁻¹ * τ
        invFun := fun σ ↦ τ * σ⁻¹
        left_inv := fun ρ ↦ by simp
        right_inv := fun σ ↦ by simp [mul_assoc] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hsgn : ((Equiv.Perm.sign (ρ⁻¹ * τ) : ℤ) : ℝ) =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) := by
      have hinv : (Equiv.Perm.sign ρ)⁻¹ = Equiv.Perm.sign ρ := Int.units_inv_eq_self _
      rw [map_mul, map_inv, hinv]; push_cast; ring
    have hpr : (∏ j : Fin (2 * m), Q (τ j) ((ρ⁻¹ * τ) j)) =
        ∏ k : Fin (2 * m), Q (ρ k) k := by
      rw [← Equiv.prod_comp (ρ⁻¹ * τ).symm (fun j ↦ Q (τ j) ((ρ⁻¹ * τ) j))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : τ ((ρ⁻¹ * τ).symm k) = ρ k := by
        change (τ * (ρ⁻¹ * τ)⁻¹) k = ρ k; simp [mul_inv_rev, ← mul_assoc]
      have hk2 : (ρ⁻¹ * τ) ((ρ⁻¹ * τ).symm k) = k := Equiv.apply_symm_apply _ k
      rw [hk, hk2]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hsgn, hpr]; ring
  simp only [pfSum, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ f : Fin (2 * m) → Fin (2 * m),
      (∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ j : Fin (2 * m), Q (f j) (σ j)) *
            ∏ i : Fin m, M (f (evenI i)) (f (oddI i)))) =
        (∑ σ : Equiv.Perm (Fin (2 * m)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (2 * m), Q (f j) (σ j)) *
          ∏ i : Fin m, M (f (evenI i)) (f (oddI i)) := fun f ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hsplit]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f : Fin (2 * m) → Fin (2 * m) ↦ Function.Injective f)]
  have hz2 : (∑ f ∈ Finset.univ.filter
      (fun f : Fin (2 * m) → Fin (2 * m) ↦ ¬ Function.Injective f),
      (∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (2 * m), Q (f j) (σ j)) *
        ∏ i : Fin m, M (f (evenI i)) (f (oddI i))) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ by
      rw [hS_not_inj f (Finset.mem_filter.mp hf).2, zero_mul]
  rw [hz2, add_zero]
  exact (Finset.sum_bij (fun (τ : Equiv.Perm (Fin (2 * m))) _ ↦ (τ : Fin (2 * m) → Fin (2 * m)))
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦
      let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2)
      ⟨τ, Finset.mem_univ _, rfl⟩)
    (fun τ _ ↦ by rw [hS_perm τ]; ring)).symm

private def stdSymp (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun a b ↦
    if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1
    else if b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -1
    else 0

private lemma stdSymp_even_odd {m : ℕ} (r : Fin m) :
    stdSymp m (evenI r) (oddI r) = 1 := by
  have h : (evenI r).1 % 2 = 0 ∧ (oddI r).1 = (evenI r).1 + 1 := by dsimp [evenI, oddI]; omega
  simp [stdSymp, h]

private lemma stdSymp_odd_even {m : ℕ} (r : Fin m) :
    stdSymp m (oddI r) (evenI r) = -1 := by
  have h1 : ¬ ((oddI r).1 % 2 = 0 ∧ (evenI r).1 = (oddI r).1 + 1) := by dsimp [evenI, oddI]; omega
  have h2 : (evenI r).1 % 2 = 0 ∧ (oddI r).1 = (evenI r).1 + 1 := by dsimp [evenI, oddI]; omega
  dsimp only [stdSymp]; rw [if_neg h1, if_pos h2]

private lemma stdSymp_eq_zero_of_other {m : ℕ} {a b : Fin (2 * m)}
    (h1 : ∀ r : Fin m, ¬ (a = evenI r ∧ b = oddI r))
    (h2 : ∀ r : Fin m, ¬ (a = oddI r ∧ b = evenI r)) :
    stdSymp m a b = 0 := by
  have hn1 : ¬ (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) := fun ⟨ha, hb⟩ ↦
    h1 ⟨a.1 / 2, by omega⟩ ⟨Fin.ext (by dsimp [evenI]; omega), Fin.ext (by dsimp [oddI]; omega)⟩
  have hn2 : ¬ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1) := fun ⟨hb, ha⟩ ↦
    h2 ⟨b.1 / 2, by omega⟩ ⟨Fin.ext (by dsimp [oddI]; omega), Fin.ext (by dsimp [evenI]; omega)⟩
  simp [stdSymp, hn1, hn2]

private lemma pfSum_stdSymp_pos : ∀ m : ℕ, 0 < pfSum m (stdSymp m)
  | 0 => by
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Equiv.ext fun x ↦ Fin.elim0 x
      rw [pfSum, huniv]; simp
  | m + 1 => by
      have ih := pfSum_stdSymp_pos m
      let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let e0 : Fin (2 * (m + 1)) := evenI i0
      let o0 : Fin (2 * (m + 1)) := oddI i0
      let shift2 : Fin (2 * m) → Fin (2 * (m + 1)) := fun j ↦ ⟨j.1 + 2, by omega⟩
      let Sfix : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
        Finset.univ.filter fun σ ↦ σ e0 = e0 ∧ σ o0 = o0
      let term : Equiv.Perm (Fin (2 * (m + 1))) → ℝ := fun σ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin (m + 1), stdSymp (m + 1) (σ (evenI i)) (σ (oddI i))
      have hfix : (∑ σ ∈ Sfix, term σ) = pfSum m (stdSymp m) := by
        let splitE : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
          { toFun := Sum.elim (fun a ↦ ⟨a.1, by omega⟩) shift2
            invFun := fun j ↦
              if h : j.1 < 2 then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - 2, by omega⟩
            left_inv := fun x ↦ by
              rcases x with a | b
              · simp [a.2]
              · have h : ¬ (b.1 + 2 < 2) := by omega
                simp only [Sum.elim_inr, shift2, h, ↓reduceDIte, Sum.inr.injEq]
                exact Fin.ext (by dsimp; omega)
            right_inv := fun j ↦ by
              by_cases h : j.1 < 2
              · simp [h]
              · simp only [h, ↓reduceDIte, Sum.elim_inr, shift2]
                exact Fin.ext (by dsimp; omega) }
        let lift : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * (m + 1))) := fun τ ↦
          splitE.symm.trans ((Equiv.Perm.sumCongr (Equiv.refl (Fin 2)) τ).trans splitE)
        have hlift_e0 : ∀ τ, lift τ e0 = e0 := fun _ ↦ Fin.ext rfl
        have hlift_o0 : ∀ τ, lift τ o0 = o0 := fun _ ↦ Fin.ext rfl
        have hlift_sh : ∀ τ j, lift τ (shift2 j) = shift2 (τ j) := fun τ j ↦ by
          have h : ¬ (j.1 + 2 < 2) := by omega
          simp only [lift, Equiv.trans_apply, splitE, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            shift2, h, ↓reduceDIte]
          exact congrArg shift2 (congrArg τ (Fin.ext (by dsimp; omega)))
        have hlift_sign : ∀ τ, Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := fun τ ↦ by
          change Equiv.Perm.sign (splitE.permCongr
            (Equiv.Perm.sumCongr (Equiv.refl (Fin 2)) τ)) = _
          rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul]
        refine (Finset.sum_bij (fun τ _ ↦ lift τ)
          (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_e0 τ, hlift_o0 τ⟩)
          (fun τ₁ _ τ₂ _ h ↦ Equiv.ext fun j ↦ by
            have := congrArg Fin.val (Equiv.congr_fun h (shift2 j))
            rw [hlift_sh, hlift_sh] at this; dsimp [shift2] at this; exact Fin.ext (by omega))
          (fun σ hσ ↦ by
            obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
            have hge : ∀ j : Fin (2 * m), 2 ≤ (σ (shift2 j)).1 := fun j ↦ by
              by_contra hlt
              rcases (show (σ (shift2 j)).1 = 0 ∨ (σ (shift2 j)).1 = 1 by omega) with h0 | h1
              · have := congrArg Fin.val (σ.injective ((Fin.ext h0 : σ (shift2 j) = e0).trans
                  he.symm))
                dsimp [shift2, e0, evenI, i0] at this; omega
              · have := congrArg Fin.val (σ.injective ((Fin.ext h1 : σ (shift2 j) = o0).trans
                  ho.symm))
                change j.1 + 2 = 1 at this; omega
            let f : Fin (2 * m) → Fin (2 * m) := fun j ↦
              ⟨(σ (shift2 j)).1 - 2, by have := (σ (shift2 j)).2; have := hge j; omega⟩
            have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
              have h1 := hge j₁; have h2 := hge j₂
              have hval := congrArg Fin.val h; dsimp [f] at hval
              have hseq : σ (shift2 j₁) = σ (shift2 j₂) := Fin.ext (by omega)
              have := congrArg Fin.val (σ.injective hseq); dsimp [shift2] at this
              exact Fin.ext (by omega)
            let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
            refine ⟨τ, Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
            by_cases hx : x.1 < 2
            · rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with h0 | h1
              · have hxe : x = e0 := Fin.ext h0; rw [hxe, hlift_e0, he]
              · have hxo : x = o0 := Fin.ext h1; rw [hxo, hlift_o0, ho]
            · let j : Fin (2 * m) := ⟨x.1 - 2, by omega⟩
              have hxj : x = shift2 j := Fin.ext (by dsimp [shift2, j]; omega)
              rw [hxj, hlift_sh]; have hg := hge j
              exact Fin.ext (by change (σ (shift2 j)).1 - 2 + 2 = (σ (shift2 j)).1; omega))
          (fun τ _ ↦ ?_)).symm
        dsimp only [term]
        rw [hlift_sign, Fin.prod_univ_succ]
        have h0 : stdSymp (m + 1) (lift τ (evenI 0)) (lift τ (oddI 0)) = 1 := by
          change stdSymp (m + 1) (lift τ e0) (lift τ o0) = 1
          rw [hlift_e0, hlift_o0]; exact stdSymp_even_odd i0
        rw [h0, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have he : evenI i.succ = shift2 (evenI i) :=
          Fin.ext (by dsimp [evenI, shift2, Fin.succ]; omega)
        have ho : oddI i.succ = shift2 (oddI i) :=
          Fin.ext (by dsimp [oddI, shift2, Fin.succ]; omega)
        rw [he, ho, hlift_sh, hlift_sh]
        dsimp only [stdSymp, shift2]
        have hm1 : ((τ (evenI i)).1 + 2) % 2 = (τ (evenI i)).1 % 2 := by omega
        have hm2 : ((τ (oddI i)).1 + 2) % 2 = (τ (oddI i)).1 % 2 := by omega
        have he1 : ((τ (oddI i)).1 + 2 = (τ (evenI i)).1 + 2 + 1) ↔
            ((τ (oddI i)).1 = (τ (evenI i)).1 + 1) := by omega
        have he2 : ((τ (evenI i)).1 + 2 = (τ (oddI i)).1 + 2 + 1) ↔
            ((τ (evenI i)).1 = (τ (oddI i)).1 + 1) := by omega
        simp only [hm1, hm2, he1, he2]
      let Sev (r : Fin (m + 1)) :=
        Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          σ e0 = evenI r ∧ σ o0 = oddI r
      let Sod (r : Fin (m + 1)) :=
        Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          σ e0 = oddI r ∧ σ o0 = evenI r
      have hev_eq : ∀ r : Fin (m + 1), (∑ σ ∈ Sev r, term σ) = pfSum m (stdSymp m) := by
        intro r; rw [← hfix]
        let π : Equiv.Perm (Fin (2 * (m + 1))) :=
          Equiv.swap e0 (evenI r) * Equiv.swap o0 (oddI r)
        have hπ_sign : Equiv.Perm.sign π = 1 := by
          by_cases hr : r = i0
          · subst hr; simp [π, e0, o0]
          · have h1 : e0 ≠ evenI r := fun h ↦ hr (evenI_inj h).symm
            have h2 : o0 ≠ oddI r := fun h ↦ hr (oddI_inj h).symm
            rw [map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]; norm_num
        have hπ_e : ∀ s : Fin (m + 1), π (evenI s) = evenI (Equiv.swap i0 r s) := fun s ↦ by
          change Equiv.swap e0 (evenI r) (Equiv.swap o0 (oddI r) (evenI s)) = _
          rw [Equiv.swap_apply_of_ne_of_ne (evenI_ne_oddI s i0) (evenI_ne_oddI s r)]
          by_cases h1 : s = i0
          · subst h1; simp [e0]
          · by_cases h2 : s = r
            · subst h2; simp [e0]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (evenI_inj h))
                  (fun h ↦ h2 (evenI_inj h))]
        have hπ_o : ∀ s : Fin (m + 1), π (oddI s) = oddI (Equiv.swap i0 r s) := fun s ↦ by
          simp only [π, Equiv.Perm.mul_apply]
          have hos : Equiv.swap o0 (oddI r) (oddI s) = oddI (Equiv.swap i0 r s) := by
            by_cases h1 : s = i0
            · subst h1; simp [o0]
            · by_cases h2 : s = r
              · subst h2; simp [o0]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (oddI_inj h))
                    (fun h ↦ h2 (oddI_inj h))]
          rw [hos, Equiv.swap_apply_of_ne_of_ne (evenI_ne_oddI _ _).symm
            (evenI_ne_oddI _ _).symm]
        have hπ_inv : ∀ x, π (π x) = x := fun x ↦ by
          rcases eq_evenI_or_oddI x with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · rw [hπ_e, hπ_e, Equiv.swap_apply_self]
          · rw [hπ_o, hπ_o, Equiv.swap_apply_self]
        have hπ_e0 : π e0 = evenI r := by simpa [e0] using hπ_e i0
        have hπ_o0 : π o0 = oddI r := by simpa [o0] using hπ_o i0
        have hπ_symp : ∀ a b, stdSymp (m + 1) (π a) (π b) = stdSymp (m + 1) a b := by
          intro a b
          rcases eq_evenI_or_oddI a with ⟨sa, rfl⟩ | ⟨sa, rfl⟩ <;>
            rcases eq_evenI_or_oddI b with ⟨sb, rfl⟩ | ⟨sb, rfl⟩
          · rw [hπ_e, hπ_e,
              stdSymp_eq_zero_of_other (fun _ ⟨_, h⟩ ↦ evenI_ne_oddI _ _ h)
                (fun _ ⟨h, _⟩ ↦ evenI_ne_oddI _ _ h),
              stdSymp_eq_zero_of_other (fun _ ⟨_, h⟩ ↦ evenI_ne_oddI _ _ h)
                (fun _ ⟨h, _⟩ ↦ evenI_ne_oddI _ _ h)]
          · rw [hπ_e, hπ_o]
            by_cases hab : sa = sb
            · subst hab; rw [stdSymp_even_odd, stdSymp_even_odd]
            · have hab' : Equiv.swap i0 r sa ≠ Equiv.swap i0 r sb :=
                fun h ↦ hab ((Equiv.swap i0 r).injective h)
              rw [stdSymp_eq_zero_of_other
                  (fun _ ⟨h1, h2⟩ ↦ hab' ((evenI_inj h1).trans (oddI_inj h2).symm))
                  (fun _ ⟨h1, _⟩ ↦ evenI_ne_oddI _ _ h1),
                stdSymp_eq_zero_of_other
                  (fun _ ⟨h1, h2⟩ ↦ hab ((evenI_inj h1).trans (oddI_inj h2).symm))
                  (fun _ ⟨h1, _⟩ ↦ evenI_ne_oddI _ _ h1)]
          · rw [hπ_o, hπ_e]
            by_cases hab : sa = sb
            · subst hab; rw [stdSymp_odd_even, stdSymp_odd_even]
            · have hab' : Equiv.swap i0 r sa ≠ Equiv.swap i0 r sb :=
                fun h ↦ hab ((Equiv.swap i0 r).injective h)
              rw [stdSymp_eq_zero_of_other
                  (fun _ ⟨h1, _⟩ ↦ evenI_ne_oddI _ _ h1.symm)
                  (fun _ ⟨h1, h2⟩ ↦ hab' ((oddI_inj h1).trans (evenI_inj h2).symm)),
                stdSymp_eq_zero_of_other
                  (fun _ ⟨h1, _⟩ ↦ evenI_ne_oddI _ _ h1.symm)
                  (fun _ ⟨h1, h2⟩ ↦ hab ((oddI_inj h1).trans (evenI_inj h2).symm))]
          · rw [hπ_o, hπ_o,
              stdSymp_eq_zero_of_other (fun _ ⟨h, _⟩ ↦ evenI_ne_oddI _ _ h.symm)
                (fun _ ⟨_, h⟩ ↦ evenI_ne_oddI _ _ h.symm),
              stdSymp_eq_zero_of_other (fun _ ⟨h, _⟩ ↦ evenI_ne_oddI _ _ h.symm)
                (fun _ ⟨_, h⟩ ↦ evenI_ne_oddI _ _ h.symm)]
        refine (Finset.sum_bij (fun σ _ ↦ π * σ)
          (fun σ hσ ↦ by
            obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [Equiv.Perm.mul_apply, he, hπ_e0],
              by simp [Equiv.Perm.mul_apply, ho, hπ_o0]⟩)
          (fun _ _ _ _ h ↦ mul_left_cancel h)
          (fun σ hσ ↦ by
            obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
            refine ⟨π * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [Equiv.Perm.mul_apply, he, ← hπ_e0, hπ_inv],
              by simp [Equiv.Perm.mul_apply, ho, ← hπ_o0, hπ_inv]⟩,
              Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply, hπ_inv]⟩)
          (fun σ _ ↦ ?_)).symm
        dsimp only [term]
        rw [map_mul, hπ_sign, one_mul]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ (hπ_symp _ _).symm
      have hod_eq : ∀ r : Fin (m + 1), (∑ σ ∈ Sod r, term σ) = ∑ σ ∈ Sev r, term σ := by
        intro r
        refine Finset.sum_bij (fun σ _ ↦ σ * Equiv.swap e0 o0)
          (fun σ hσ ↦ by
            obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [Equiv.Perm.mul_apply, ho],
              by simp [Equiv.Perm.mul_apply, he]⟩)
          (fun _ _ _ _ h ↦ mul_right_cancel h)
          (fun σ hσ ↦ by
            obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
            refine ⟨σ * Equiv.swap e0 o0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [Equiv.Perm.mul_apply, ho],
              by simp [Equiv.Perm.mul_apply, he]⟩,
              Equiv.ext fun x ↦ by simp⟩)
          (fun σ hσ ↦ ?_)
        obtain ⟨_, he, ho⟩ := Finset.mem_filter.mp hσ
        dsimp only [term]
        have hsgn : ((Equiv.Perm.sign (σ * Equiv.swap e0 o0) : ℤ) : ℝ) =
            -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap (evenI_ne_oddI i0 i0)]; push_cast; ring
        rw [hsgn, Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hA : stdSymp (m + 1) (σ (evenI 0)) (σ (oddI 0)) = -1 := by
          change stdSymp (m + 1) (σ e0) (σ o0) = -1; rw [he, ho]; exact stdSymp_odd_even r
        have hB : stdSymp (m + 1) ((σ * Equiv.swap e0 o0) (evenI 0))
            ((σ * Equiv.swap e0 o0) (oddI 0)) = 1 := by
          change stdSymp (m + 1) (σ (Equiv.swap e0 o0 e0)) (σ (Equiv.swap e0 o0 o0)) = 1
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ho, he]; exact stdSymp_even_odd r
        have hrest : (∏ i : Fin m, stdSymp (m + 1) ((σ * Equiv.swap e0 o0) (evenI i.succ))
            ((σ * Equiv.swap e0 o0) (oddI i.succ))) =
            ∏ i : Fin m, stdSymp (m + 1) (σ (evenI i.succ)) (σ (oddI i.succ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : evenI i.succ ≠ e0 := fun h ↦ Fin.succ_ne_zero i (evenI_inj h)
          have h2 : evenI i.succ ≠ o0 := evenI_ne_oddI _ _
          have h3 : oddI i.succ ≠ e0 := (evenI_ne_oddI _ _).symm
          have h4 : oddI i.succ ≠ o0 := fun h ↦ Fin.succ_ne_zero i (oddI_inj h)
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h3 h4]
        rw [hA, hB, hrest]; ring
      have htot : pfSum (m + 1) (stdSymp (m + 1)) =
          (∑ r : Fin (m + 1), ∑ σ ∈ Sev r, term σ) +
            (∑ r : Fin (m + 1), ∑ σ ∈ Sod r, term σ) := by
        rw [← Finset.sum_biUnion, ← Finset.sum_biUnion, ← Finset.sum_union]
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Sev, Sod, Finset.mem_filter, not_or, not_exists] at hnot
          refine mul_eq_zero_of_right _ ?_
          rw [Fin.prod_univ_succ]
          exact mul_eq_zero_of_left
            (stdSymp_eq_zero_of_other (fun r h ↦ hnot.1 r h) (fun r h ↦ hnot.2 r h)) _
        · refine Finset.disjoint_left.mpr fun σ h1 h2 ↦ ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sev, Sod,
            Finset.mem_filter] at h1 h2
          obtain ⟨r₁, he1, _⟩ := h1; obtain ⟨r₂, he2, _⟩ := h2
          exact evenI_ne_oddI r₁ r₂ (he1.symm.trans he2)
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
            hne (oddI_inj ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
            hne (evenI_inj ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
      change 0 < pfSum (m + 1) (stdSymp (m + 1))
      rw [htot]
      simp_rw [hod_eq, hev_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      nlinarith

private lemma exists_congr_stdSymp :
    ∀ (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
      (∀ a b, M b a = -M a b) →
      (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → M.mulVec v ≠ 0) →
      ∃ Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ, Q.transpose * M * Q = stdSymp m
  | 0, _, _, _ => ⟨1, Matrix.ext fun i ↦ Fin.elim0 i⟩
  | m + 1, M, hskew, hnd => by
      let B : (Fin (2 * (m + 1)) → ℝ) → (Fin (2 * (m + 1)) → ℝ) → ℝ :=
        fun u w ↦ ∑ a, ∑ b, u a * M a b * w b
      have hB_skew : ∀ u w, B w u = -B u w := fun u w ↦ by
        simp only [B, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hskew a b]; ring
      have hB_self : ∀ u, B u u = 0 := fun u ↦ by linarith [hB_skew u u]
      have hB_add_l : ∀ u₁ u₂ w, B (u₁ + u₂) w = B u₁ w + B u₂ w := fun u₁ u₂ w ↦ by
        simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hB_add_r : ∀ u w₁ w₂, B u (w₁ + w₂) = B u w₁ + B u w₂ := fun u w₁ w₂ ↦ by
        linarith [hB_skew u (w₁ + w₂), hB_add_l w₁ w₂ u, hB_skew u w₁, hB_skew u w₂]
      have hB_smul_l : ∀ (c : ℝ) u w, B (c • u) w = c * B u w := fun c u w ↦ by
        simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hB_smul_r : ∀ (c : ℝ) u w, B u (c • w) = c * B u w := fun c u w ↦ by
        rw [hB_skew (c • w) u, hB_smul_l, hB_skew w u]; ring
      have hB_sub_l : ∀ u₁ u₂ w, B (u₁ - u₂) w = B u₁ w - B u₂ w := fun u₁ u₂ w ↦ by
        rw [sub_eq_add_neg, hB_add_l, show (-u₂) = (-1 : ℝ) • u₂ by ext; simp, hB_smul_l]; ring
      have hB_sub_r : ∀ u w₁ w₂, B u (w₁ - w₂) = B u w₁ - B u w₂ := fun u w₁ w₂ ↦ by
        rw [sub_eq_add_neg, hB_add_r, show (-w₂) = (-1 : ℝ) • w₂ by ext; simp, hB_smul_r]; ring
      have hB_sum_l : ∀ {ι : Type} (S : Finset ι) (f : ι → Fin (2 * (m + 1)) → ℝ) w,
          B (∑ i ∈ S, f i) w = ∑ i ∈ S, B (f i) w := by
        intro ι S f w; classical
        refine Finset.induction_on S (by simp [B]) fun i S hi ih ↦ by
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hB_add_l, ih]
      have hB_sum_r : ∀ {ι : Type} (S : Finset ι) u (f : ι → Fin (2 * (m + 1)) → ℝ),
          B u (∑ i ∈ S, f i) = ∑ i ∈ S, B u (f i) := by
        intro ι S u f; classical
        refine Finset.induction_on S (by simp [B]) fun i S hi ih ↦ by
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hB_add_r, ih]
      have hB_single : ∀ j w, B (Pi.single j 1) w = (M.mulVec w) j := fun j w ↦ by
        simp [B, Pi.single_apply, Matrix.mulVec, dotProduct]
      let a0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
      let a1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
      have ha01 : a0 ≠ a1 := fun h ↦ by
        have h01 : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      let e0 : Fin (2 * (m + 1)) → ℝ := Pi.single a0 1
      have he0_ne : e0 ≠ 0 := fun h ↦ by have := congrFun h a0; simp [e0] at this
      have hmve0 := hnd e0 he0_ne
      obtain ⟨j0, hj0⟩ : ∃ j : Fin (2 * (m + 1)), M.mulVec e0 j ≠ 0 := by
        by_contra hall; push Not at hall; exact hmve0 (funext hall)
      have hBe0 : B e0 (Pi.single j0 1) ≠ 0 := by
        rw [hB_skew, hB_single]; exact neg_ne_zero.mpr hj0
      have hj0_ne : j0 ≠ a0 := fun h ↦ by subst h; exact hBe0 (hB_self e0)
      let c0 := B e0 (Pi.single j0 1)
      let f0 : Fin (2 * (m + 1)) → ℝ := c0⁻¹ • Pi.single j0 1
      have hBef : B e0 f0 = 1 := by dsimp only [f0]; rw [hB_smul_r]; exact inv_mul_cancel₀ hBe0
      have hBfe : B f0 e0 = -1 := by rw [hB_skew, hBef]
      let idx : Fin (2 * m) → Fin (2 * (m + 1)) := fun k ↦
        Equiv.swap a1 j0 ⟨k.1 + 2, by omega⟩
      have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦ by
        have := congrArg Fin.val ((Equiv.swap a1 j0).injective h); dsimp at this
        exact Fin.ext (by omega)
      have hidx_ne0 : ∀ k, idx k ≠ a0 := fun k h ↦ by
        have hk : (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1))) = Equiv.swap a1 j0 a0 := by
          simpa [idx] using congrArg (Equiv.swap a1 j0) h
        rw [Equiv.swap_apply_of_ne_of_ne ha01 hj0_ne.symm] at hk
        have := congrArg Fin.val hk; dsimp [a0] at this; omega
      have hidx_nej0 : ∀ k, idx k ≠ j0 := fun k h ↦ by
        have hk : (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1))) = a1 := by
          simpa [idx] using congrArg (Equiv.swap a1 j0) h
        have h01 : k.1 + 2 = 1 := congrArg Fin.val hk; omega
      let w : Fin (2 * m) → Fin (2 * (m + 1)) → ℝ := fun k ↦
        let pk : Fin (2 * (m + 1)) → ℝ := Pi.single (idx k) 1
        pk - B pk f0 • e0 - B e0 pk • f0
      have hw_e0 : ∀ k, B e0 (w k) = 0 := fun k ↦ by
        let pk : Fin (2 * (m + 1)) → ℝ := Pi.single (idx k) 1
        change B e0 (pk - B pk f0 • e0 - B e0 pk • f0) = 0
        rw [hB_sub_r, hB_sub_r, hB_smul_r (B pk f0), hB_smul_r (B e0 pk), hB_self e0, hBef]; ring
      have hw_f0 : ∀ k, B f0 (w k) = 0 := fun k ↦ by
        let pk : Fin (2 * (m + 1)) → ℝ := Pi.single (idx k) 1
        change B f0 (pk - B pk f0 • e0 - B e0 pk • f0) = 0
        rw [hB_sub_r, hB_sub_r, hB_smul_r (B pk f0), hB_smul_r (B e0 pk), hBfe,
          hB_self f0, hB_skew pk f0]
        ring
      let M' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun k l ↦ B (w k) (w l)
      have hM'_skew : ∀ k l, M' l k = -M' k l := fun k l ↦ hB_skew (w k) (w l)
      have hM'_nd : ∀ u : Fin (2 * m) → ℝ, u ≠ 0 → M'.mulVec u ≠ 0 := by
        intro u hu hmv
        obtain ⟨k0, hk0⟩ : ∃ k, u k ≠ 0 := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        let z : Fin (2 * (m + 1)) → ℝ := ∑ k, u k • w k
        have hz_ne : z ≠ 0 := fun hz ↦ by
          have hval : z (idx k0) = u k0 := by
            simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, Pi.sub_apply,
              e0, f0, Pi.single_eq_of_ne (hidx_ne0 k0), Pi.single_eq_of_ne (hidx_nej0 k0),
              mul_zero, sub_zero]
            rw [Finset.sum_eq_single k0
              (fun k _ hne ↦ by
                rw [Pi.single_eq_of_ne (fun h ↦ hne (hidx_inj h.symm)), mul_zero])
              (fun h ↦ (h (Finset.mem_univ k0)).elim),
              Pi.single_eq_same, mul_one]
          rw [hz] at hval; exact hk0 hval.symm
        have hmvz := hnd z hz_ne
        obtain ⟨y, hy⟩ : ∃ y : Fin (2 * (m + 1)), M.mulVec z y ≠ 0 := by
          by_contra hall; push Not at hall; exact hmvz (funext hall)
        have hBzy : B (Pi.single y 1) z ≠ 0 := by rwa [hB_single]
        have hze0 : B e0 z = 0 := by
          simp only [z, hB_sum_r, hB_smul_r, hw_e0, mul_zero, Finset.sum_const_zero]
        have hzf0 : B f0 z = 0 := by
          simp only [z, hB_sum_r, hB_smul_r, hw_f0, mul_zero, Finset.sum_const_zero]
        by_cases hy0 : y = a0
        · subst hy0; exact hBzy hze0
        · by_cases hyj : y = j0
          · rw [hyj] at hBzy
            have : B (Pi.single j0 1) z = c0 * B f0 z := by
              dsimp only [f0]; rw [hB_smul_l]; exact (mul_inv_cancel_left₀ hBe0 _).symm
            rw [this, hzf0, mul_zero] at hBzy; exact hBzy rfl
          · have hsw : 2 ≤ (Equiv.swap a1 j0 y).1 := by
              have hne0 : Equiv.swap a1 j0 y ≠ a0 := fun h ↦ by
                have := congrArg (Equiv.swap a1 j0) h
                rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne ha01 hj0_ne.symm] at this
                exact hy0 this
              have hne1 : Equiv.swap a1 j0 y ≠ a1 := fun h ↦ by
                refine hyj ?_; simpa using congrArg (Equiv.swap a1 j0) h
              have hv0 : (Equiv.swap a1 j0 y).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
              have hv1 : (Equiv.swap a1 j0 y).1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
              omega
            let ky : Fin (2 * m) := ⟨(Equiv.swap a1 j0 y).1 - 2, by omega⟩
            have hiky : idx ky = y := by
              dsimp only [idx, ky]
              have : (⟨(Equiv.swap a1 j0 y).1 - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) =
                  Equiv.swap a1 j0 y := Fin.ext (by dsimp; omega)
              rw [this, Equiv.swap_apply_self]
            have hwy : B (w ky) z = B (Pi.single y 1) z := by
              dsimp only [w]
              rw [hiky, hB_sub_l, hB_sub_l, hB_smul_l, hB_smul_l, hze0, hzf0]; ring
            have hmvk : (M'.mulVec u) ky = B (w ky) z := by
              simp only [Matrix.mulVec, dotProduct, M', z, hB_sum_r, hB_smul_r, mul_comm]
            rw [← hwy, ← hmvk, hmv] at hBzy; exact hBzy rfl
      obtain ⟨Q', hQ'⟩ := exists_congr_stdSymp m M' hM'_skew hM'_nd
      let col : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) → ℝ := fun b ↦
        if hb0 : b.1 = 0 then e0
        else if hb1 : b.1 = 1 then f0
        else ∑ k : Fin (2 * m), Q' k ⟨b.1 - 2, by have := b.2; omega⟩ • w k
      let Q : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := fun i b ↦ col b i
      refine ⟨Q, Matrix.ext fun a b ↦ ?_⟩
      have hmul : (Q.transpose * M * Q) a b = B (col a) (col b) := by
        change ∑ j, (∑ i, col a i * M i j) * col b j = ∑ i, ∑ j, col a i * M i j * col b j
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [hmul]
      have hcol0 : ∀ x : Fin (2 * (m + 1)), x.1 = 0 → col x = e0 := fun x hx ↦ by
        dsimp only [col]; rw [dif_pos hx]
      have hcol1 : ∀ x : Fin (2 * (m + 1)), x.1 = 1 → col x = f0 := fun x hx ↦ by
        dsimp only [col]; rw [dif_neg (by omega), dif_pos hx]
      have hcol2 : ∀ (x : Fin (2 * (m + 1))) (h0 : x.1 ≠ 0) (h1 : x.1 ≠ 1),
          col x = ∑ k, Q' k ⟨x.1 - 2, by omega⟩ • w k := fun x h0 h1 ↦ by
        dsimp only [col]; rw [dif_neg h0, dif_neg h1]
      by_cases ha0 : a.1 = 0
      · rw [hcol0 a ha0]
        by_cases hb0 : b.1 = 0
        · rw [hcol0 b hb0, hB_self]; dsimp only [stdSymp]
          rw [if_neg (by omega), if_neg (by omega)]
        · by_cases hb1 : b.1 = 1
          · rw [hcol1 b hb1, hBef]; dsimp only [stdSymp]; rw [if_pos (by omega)]
          · rw [hcol2 b hb0 hb1, hB_sum_r]
            simp only [hB_smul_r, hw_e0, mul_zero, Finset.sum_const_zero]
            dsimp only [stdSymp]; rw [if_neg (by omega), if_neg (by omega)]
      · by_cases ha1 : a.1 = 1
        · rw [hcol1 a ha1]
          by_cases hb0 : b.1 = 0
          · rw [hcol0 b hb0, hBfe]; dsimp only [stdSymp]
            rw [if_neg (by omega), if_pos (by omega)]
          · by_cases hb1 : b.1 = 1
            · rw [hcol1 b hb1, hB_self]; dsimp only [stdSymp]
              rw [if_neg (by omega), if_neg (by omega)]
            · rw [hcol2 b hb0 hb1, hB_sum_r]
              simp only [hB_smul_r, hw_f0, mul_zero, Finset.sum_const_zero]
              dsimp only [stdSymp]; rw [if_neg (by omega), if_neg (by omega)]
        · let a' : Fin (2 * m) := ⟨a.1 - 2, by omega⟩
          rw [hcol2 a ha0 ha1]
          by_cases hb0 : b.1 = 0
          · rw [hcol0 b hb0, hB_sum_l]
            have hz : ∀ k, B (w k) e0 = 0 := fun k ↦ by rw [hB_skew, hw_e0, neg_zero]
            simp only [hB_smul_l, hz, mul_zero, Finset.sum_const_zero]
            dsimp only [stdSymp]; rw [if_neg (by omega), if_neg (by omega)]
          · by_cases hb1 : b.1 = 1
            · rw [hcol1 b hb1, hB_sum_l]
              have hz : ∀ k, B (w k) f0 = 0 := fun k ↦ by rw [hB_skew, hw_f0, neg_zero]
              simp only [hB_smul_l, hz, mul_zero, Finset.sum_const_zero]
              dsimp only [stdSymp]; rw [if_neg (by omega), if_neg (by omega)]
            · let b' : Fin (2 * m) := ⟨b.1 - 2, by omega⟩
              rw [hcol2 b hb0 hb1, hB_sum_l]
              have hlhs : (∑ k, B (Q' k a' • w k) (∑ l, Q' l b' • w l)) =
                  (Q'.transpose * M' * Q') a' b' := by
                change _ = ∑ l, (∑ k, Q' k a' * M' k l) * Q' l b'
                simp only [hB_smul_l, hB_sum_r, hB_smul_r, M', Finset.mul_sum]
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hlhs, hQ']
              dsimp only [stdSymp, a', b']
              have hm1 : (a.1 - 2) % 2 = a.1 % 2 := by omega
              have hm2 : (b.1 - 2) % 2 = b.1 % 2 := by omega
              have he1 : (b.1 - 2 = a.1 - 2 + 1) ↔ (b.1 = a.1 + 1) := by omega
              have he2 : (a.1 - 2 = b.1 - 2 + 1) ↔ (a.1 = b.1 + 1) := by omega
              simp only [hm1, hm2, he1, he2]

private lemma pfSum_ne_zero_of_skew_nondeg {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hskew : ∀ a b, M b a = -M a b)
    (hnd : ∀ v : Fin (2 * m) → ℝ, v ≠ 0 → M.mulVec v ≠ 0) :
    pfSum m M ≠ 0 := by
  obtain ⟨Q, hQ⟩ := exists_congr_stdSymp m M hskew hnd
  have hpos := pfSum_stdSymp_pos m
  rw [← hQ, pfSum_congr] at hpos
  exact right_ne_zero_of_mul hpos.ne'

/-! #### Coordinate directional derivatives and Pfaffian divergence identity -/

private noncomputable def pderiv {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  deriv (fun s ↦ f (Function.update y a s)) (y a)

private lemma hasDerivAt_update_coord {d : ℕ} (y : Fin d → ℝ) (a : Fin d) (s : ℝ) :
    HasDerivAt (fun τ ↦ Function.update y a τ) (Pi.single a 1) s := by
  have hlin : (fun τ : ℝ ↦ Function.update y a τ) =
      fun τ ↦ Function.update y a 0 + τ • (Pi.single a 1 : Fin d → ℝ) := funext fun τ ↦ by
    ext j
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja]
  rw [hlin]
  simpa using ((hasDerivAt_id' s).smul_const (Pi.single a 1 : Fin d → ℝ)).const_add
    (Function.update y a 0)

private lemma hasDerivAt_pderiv {d : ℕ} (a : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (y : Fin d → ℝ) :
    HasDerivAt (fun s ↦ f (Function.update y a s)) (pderiv a f y) (y a) := by
  have hfd : HasFDerivAt f (fderiv ℝ f (Function.update y a (y a)))
      (Function.update y a (y a)) := (hf.differentiable smoothTop_ne_zero _).hasFDerivAt
  exact (hfd.comp_hasDerivAt (y a) (hasDerivAt_update_coord y a (y a))).differentiableAt.hasDerivAt

private lemma pderiv_eq_fderiv {d : ℕ} (a : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (y : Fin d → ℝ) :
    pderiv a f y = fderiv ℝ f y (Pi.single a 1) := by
  have hfd : HasFDerivAt f (fderiv ℝ f y) (Function.update y a (y a)) := by
    rw [Function.update_eq_self]; exact (hf.differentiable smoothTop_ne_zero y).hasFDerivAt
  exact (hfd.comp_hasDerivAt (y a) (hasDerivAt_update_coord y a (y a))).deriv

private lemma contDiff_pderiv {d : ℕ} (a : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) :
    ContDiff ℝ smoothTop (pderiv a f) := by
  have heq : pderiv a f = fun y ↦ fderiv ℝ f y (Pi.single a 1) :=
    funext (pderiv_eq_fderiv a hf)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).contDiff.comp (contDiff_fderiv_top hf)

private lemma pderiv_comm {d : ℕ} (a b : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (y : Fin d → ℝ) :
    pderiv a (pderiv b f) y = pderiv b (pderiv a f) y := by
  by_cases hab : a = b
  · subst hab; rfl
  · let γ : ℝ × ℝ → ℝ := fun p ↦ f (Function.update (Function.update y a p.1) b p.2)
    have hγ : ContDiff ℝ smoothTop γ :=
      hf.comp (contDiff_update_fun b
        (contDiff_update_fun a (contDiff_const (c := y)) contDiff_fst) contDiff_snd)
    have hcomm := second_partials_comm hγ (y a) (y b)
    have h1 : (fun s ↦ deriv (fun t ↦ γ (s, t)) (y b)) =
        fun s ↦ pderiv b f (Function.update y a s) := funext fun s ↦ by
      simp [pderiv, γ, Function.update_of_ne (Ne.symm hab)]
    have h2 : (fun t ↦ deriv (fun s ↦ γ (s, t)) (y a)) =
        fun t ↦ pderiv a f (Function.update y b t) := funext fun t ↦ by
      have : (fun s ↦ γ (s, t)) = fun s ↦ f (Function.update (Function.update y b t) a s) :=
        funext fun s ↦ congrArg f (Function.update_comm hab s t y)
      simp [pderiv, this, Function.update_of_ne hab]
    simpa only [pderiv, h1, h2] using hcomm

private lemma pderiv_const_mul {d : ℕ} (a : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) :
    pderiv a (fun z ↦ c * f z) y = c * pderiv a f y :=
  deriv_const_mul_field c

private lemma pderiv_add {d : ℕ} (a : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ f z + g z) y = pderiv a f y + pderiv a g y :=
  ((hasDerivAt_pderiv a hf y).add (hasDerivAt_pderiv a hg y)).deriv

private lemma pderiv_sub {d : ℕ} (a : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ f z - g z) y = pderiv a f y - pderiv a g y :=
  ((hasDerivAt_pderiv a hf y).sub (hasDerivAt_pderiv a hg y)).deriv

private lemma pderiv_neg {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ -f z) y = -pderiv a f y := by
  simpa using pderiv_const_mul a (-1) f y

private lemma pderiv_mul {d : ℕ} (a : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ smoothTop f) (hg : ContDiff ℝ smoothTop g) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ f z * g z) y = pderiv a f y * g y + f y * pderiv a g y := by
  have h : HasDerivAt (fun s ↦ f (Function.update y a s) * g (Function.update y a s)) _ (y a) :=
    (hasDerivAt_pderiv a hf y).mul (hasDerivAt_pderiv a hg y)
  simpa only [pderiv, Function.update_eq_self] using h.deriv

private lemma contDiff_finset_prod {d : ℕ} {ι : Type} (S : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ smoothTop (f i)) :
    ContDiff ℝ smoothTop (fun y ↦ ∏ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact contDiff_const
  | insert i S hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma pderiv_sum {d : ℕ} {ι : Type} (a : Fin d) (S : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ smoothTop (f i)) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ ∑ i ∈ S, f i z) y = ∑ i ∈ S, pderiv a (f i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pderiv]
  | insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [pderiv_add a (hf i (Finset.mem_insert_self i S))
          (ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) y,
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma pderiv_prod {d : ℕ} {ι : Type} [DecidableEq ι] (a : Fin d) (S : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ smoothTop (f i)) (y : Fin d → ℝ) :
    pderiv a (fun z ↦ ∏ i ∈ S, f i z) y =
      ∑ i ∈ S, pderiv a (f i) y * ∏ j ∈ S.erase i, f j y := by
  induction S using Finset.induction_on with
  | empty => simp [pderiv]
  | insert i S hi ih =>
      have hfi := hf i (Finset.mem_insert_self i S)
      have hfS : ∀ j ∈ S, ContDiff ℝ smoothTop (f j) :=
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.prod_insert hi]
      rw [pderiv_mul a hfi (contDiff_finset_prod S f hfS) y, ih hfS,
        Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [Finset.erase_insert_of_ne hji.symm,
        Finset.prod_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
      ring

private lemma pderiv_periodic {d : ℕ} (a c : Fin d) {f : (Fin d → ℝ) → ℝ} {T : ℝ}
    (hper : ∀ y, f (Function.update y c (y c + T)) = f y) (y : Fin d → ℝ) :
    pderiv a f (Function.update y c (y c + T)) = pderiv a f y := by
  by_cases hac : a = c
  · subst hac
    have hfg : (fun s ↦ f (Function.update (Function.update y a (y a + T)) a s)) =
        fun s ↦ f (Function.update y a (s - T)) := funext fun s ↦ by
      have hp := hper (Function.update y a (s - T))
      simp only [Function.update_idem, Function.update_self, sub_add_cancel] at hp ⊢
      exact hp
    simp only [pderiv, Function.update_self, hfg]
    let g : ℝ → ℝ := fun s ↦ f (Function.update y a s)
    change deriv (fun s ↦ g (s + (-T))) (y a + T) = deriv g (y a)
    rw [deriv_comp_add_const g (-T) (y a + T), add_neg_cancel_right]
  · have hfg : (fun s ↦ f (Function.update (Function.update y c (y c + T)) a s)) =
        fun s ↦ f (Function.update y a s) := funext fun s ↦ by
      rw [Function.update_comm (Ne.symm hac)]
      have hp := hper (Function.update y a s)
      simpa only [Function.update_of_ne (Ne.symm hac)] using hp
    simp only [pderiv, Function.update_of_ne hac, hfg]

private lemma sum_perm_cyclic_zero {d : ℕ}
    {C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hC_cl : ∀ y a b c, pderiv a (fun z ↦ C z b c) y + pderiv b (fun z ↦ C z c a) y +
      pderiv c (fun z ↦ C z a b) y = 0)
    (y : Fin d → ℝ) {u v w : Fin d} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (rest : Equiv.Perm (Fin d) → ℝ)
    (hrest : ∀ (σ τ : Equiv.Perm (Fin d)),
      (∀ x, x ≠ u → x ≠ v → x ≠ w → τ x = x) → rest (σ * τ) = rest σ) :
    (∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        pderiv (σ u) (fun z ↦ C z (σ v) (σ w)) y * rest σ) = 0 := by
  let τ : Equiv.Perm (Fin d) := Equiv.swap u v * Equiv.swap v w
  have hτu : τ u = v := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw]
  have hτv : τ v = w := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
  have hτw : τ w = u := by simp [τ, Equiv.Perm.mul_apply]
  have hτ_fix : ∀ x, x ≠ u → x ≠ v → x ≠ w → τ x = x := fun x h1 h2 h3 ↦ by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ2_fix : ∀ x, x ≠ u → x ≠ v → x ≠ w → (τ * τ) x = x := fun x h1 h2 h3 ↦ by
    simp [Equiv.Perm.mul_apply, hτ_fix x h1 h2 h3]
  have hτ_sgn : Equiv.Perm.sign τ = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap huv, Equiv.Perm.sign_swap hvw]; norm_num
  have hτ2_sgn : Equiv.Perm.sign (τ * τ) = 1 := by rw [map_mul, hτ_sgn, one_mul]
  set S := ∑ σ : Equiv.Perm (Fin d),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ u) (fun z ↦ C z (σ v) (σ w)) y * rest σ
  have hS1 : S = ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ v) (fun z ↦ C z (σ w) (σ u)) y * rest σ := by
    conv_lhs => dsimp only [S]; rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight]
    rw [map_mul, hτ_sgn, mul_one, hrest σ τ hτ_fix]
    simp only [Equiv.Perm.mul_apply, hτu, hτv, hτw]
  have hS2 : S = ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ w) (fun z ↦ C z (σ u) (σ v)) y * rest σ := by
    conv_lhs => dsimp only [S]; rw [← Equiv.sum_comp (Equiv.mulRight (τ * τ))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight]
    rw [map_mul, hτ2_sgn, mul_one, hrest σ (τ * τ) hτ2_fix]
    simp only [Equiv.Perm.mul_apply, hτu, hτv, hτw]
  have h3 : S + S + S = 0 := by
    have hsum3 : S + S + S =
        (∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ u) (fun z ↦ C z (σ v) (σ w)) y * rest σ) +
        (∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ v) (fun z ↦ C z (σ w) (σ u)) y * rest σ) +
        (∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ w) (fun z ↦ C z (σ u) (σ v)) y * rest σ) :=
      congrArg₂ (· + ·) (congrArg (S + ·) hS1) hS2
    rw [hsum3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hc := hC_cl y (σ u) (σ v) (σ w)
    calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ u) (fun z ↦ C z (σ v) (σ w)) y * rest σ +
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ v) (fun z ↦ C z (σ w) (σ u)) y * rest σ +
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * pderiv (σ w) (fun z ↦ C z (σ u) (σ v)) y * rest σ
        = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (pderiv (σ u) (fun z ↦ C z (σ v) (σ w)) y +
              pderiv (σ v) (fun z ↦ C z (σ w) (σ u)) y +
              pderiv (σ w) (fun z ↦ C z (σ u) (σ v)) y) * rest σ := by ring
      _ = 0 := by rw [hc]; ring
  linarith

private noncomputable def pfDivField (n : ℕ)
    (Ω B : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ)
    (a : Fin (2 * n)) (y : Fin (2 * n) → ℝ) : ℝ :=
  2 * ∑ r : Fin n,
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ σ (evenI r) = a),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (μ (σ (oddI r)) y *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r.1),
              B y (σ (evenI i)) (σ (oddI i))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ r.1 < i.1),
              Ω y (σ (evenI i)) (σ (oddI i)))))

private lemma contDiff_pfDivField {n : ℕ}
    {Ω B : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ}
    (hΩ : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ Ω y a b))
    (hB : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ B y a b))
    (hμ : ∀ a, ContDiff ℝ smoothTop (μ a)) (a : Fin (2 * n)) :
    ContDiff ℝ smoothTop (pfDivField n Ω B μ a) :=
  contDiff_const.mul <| ContDiff.sum fun _ _ ↦ ContDiff.sum fun σ _ ↦
    contDiff_const.mul <| (hμ (σ (oddI _))).mul <|
      (contDiff_finset_prod _ _ fun i _ ↦ hB (σ (evenI i)) (σ (oddI i))).mul
        (contDiff_finset_prod _ _ fun i _ ↦ hΩ (σ (evenI i)) (σ (oddI i)))

private lemma sum_pderiv_pfDivField {n : ℕ} (hn : 1 ≤ n)
    {Ω B : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ}
    (hΩ_s : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ Ω y a b))
    (hμ_s : ∀ a, ContDiff ℝ smoothTop (μ a))
    (hB_def : ∀ y a b, B y a b = Ω y a b - (pderiv a (μ b) y - pderiv b (μ a) y))
    (hΩ_cl : ∀ y a b c, pderiv a (fun z ↦ Ω z b c) y + pderiv b (fun z ↦ Ω z c a) y +
      pderiv c (fun z ↦ Ω z a b) y = 0)
    (hB_zero : ∀ y c, B y ⟨0, by omega⟩ c = 0 ∧ B y c ⟨0, by omega⟩ = 0)
    (y : Fin (2 * n) → ℝ) :
    (∑ a : Fin (2 * n), pderiv a (pfDivField n Ω B μ a) y) = pfSum n (Ω y) := by
  have hB_s : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ B y a b) := fun a b ↦ by
    have : (fun z ↦ B z a b) = fun z ↦ Ω z a b - (pderiv a (μ b) z - pderiv b (μ a) z) :=
      funext fun z ↦ hB_def z a b
    rw [this]
    exact (hΩ_s a b).sub ((contDiff_pderiv a (hμ_s b)).sub (contDiff_pderiv b (hμ_s a)))
  have hB_cl : ∀ z a b c, pderiv a (fun w ↦ B w b c) z + pderiv b (fun w ↦ B w c a) z +
      pderiv c (fun w ↦ B w a b) z = 0 := by
    intro z a b c
    have hrw : ∀ p q, (fun w ↦ B w p q) =
        fun w ↦ Ω w p q - (pderiv p (μ q) w - pderiv q (μ p) w) :=
      fun p q ↦ funext fun w ↦ hB_def w p q
    rw [hrw b c, hrw c a, hrw a b,
      pderiv_sub a (hΩ_s b c) ((contDiff_pderiv b (hμ_s c)).sub (contDiff_pderiv c (hμ_s b))) z,
      pderiv_sub b (hΩ_s c a) ((contDiff_pderiv c (hμ_s a)).sub (contDiff_pderiv a (hμ_s c))) z,
      pderiv_sub c (hΩ_s a b) ((contDiff_pderiv a (hμ_s b)).sub (contDiff_pderiv b (hμ_s a))) z,
      pderiv_sub a (contDiff_pderiv b (hμ_s c)) (contDiff_pderiv c (hμ_s b)) z,
      pderiv_sub b (contDiff_pderiv c (hμ_s a)) (contDiff_pderiv a (hμ_s c)) z,
      pderiv_sub c (contDiff_pderiv a (hμ_s b)) (contDiff_pderiv b (hμ_s a)) z,
      pderiv_comm a b (hμ_s c) z, pderiv_comm a c (hμ_s b) z, pderiv_comm b c (hμ_s a) z]
    linarith [hΩ_cl z a b c]
  let Slt (r : Fin n) : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < r.1
  let Sgt (r : Fin n) : Finset (Fin n) := Finset.univ.filter fun i ↦ r.1 < i.1
  let PB (r : Fin n) (σ : Equiv.Perm (Fin (2 * n))) (z : Fin (2 * n) → ℝ) : ℝ :=
    ∏ i ∈ Slt r, B z (σ (evenI i)) (σ (oddI i))
  let PΩ (r : Fin n) (σ : Equiv.Perm (Fin (2 * n))) (z : Fin (2 * n) → ℝ) : ℝ :=
    ∏ i ∈ Sgt r, Ω z (σ (evenI i)) (σ (oddI i))
  have hPB_s : ∀ r σ, ContDiff ℝ smoothTop (PB r σ) := fun r σ ↦
    contDiff_finset_prod _ _ fun i _ ↦ hB_s (σ (evenI i)) (σ (oddI i))
  have hPΩ_s : ∀ r σ, ContDiff ℝ smoothTop (PΩ r σ) := fun r σ ↦
    contDiff_finset_prod _ _ fun i _ ↦ hΩ_s (σ (evenI i)) (σ (oddI i))
  have hexp : ∀ a : Fin (2 * n), pderiv a (pfDivField n Ω B μ a) y =
      ∑ r : Fin n, 2 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ σ (evenI r) = a),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            pderiv (σ (evenI r)) (fun z ↦ μ (σ (oddI r)) z * (PB r σ z * PΩ r σ z)) y := by
    intro a
    unfold pfDivField
    rw [pderiv_const_mul, pderiv_sum a _ _ (fun r _ ↦ ContDiff.sum fun σ _ ↦
      contDiff_const.mul ((hμ_s _).mul ((hPB_s r σ).mul (hPΩ_s r σ)))) y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [pderiv_sum a _ _ (fun σ _ ↦
      contDiff_const.mul ((hμ_s _).mul ((hPB_s r σ).mul (hPΩ_s r σ)))) y]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [pderiv_const_mul, (Finset.mem_filter.mp hσ).2]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hcollapse : ∀ r : Fin n,
      (∑ a : Fin (2 * n), 2 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ σ (evenI r) = a),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            pderiv (σ (evenI r)) (fun z ↦ μ (σ (oddI r)) z * (PB r σ z * PΩ r σ z)) y) =
        2 * ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            pderiv (σ (evenI r)) (fun z ↦ μ (σ (oddI r)) z * (PB r σ z * PΩ r σ z)) y := by
    intro r; rw [← Finset.mul_sum]; congr 1
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  simp_rw [hcollapse]
  have hrow : ∀ r : Fin n,
      2 * (∑ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          pderiv (σ (evenI r)) (fun z ↦ μ (σ (oddI r)) z * (PB r σ z * PΩ r σ z)) y) =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((Ω y (σ (evenI r)) (σ (oddI r)) - B y (σ (evenI r)) (σ (oddI r))) *
              (PB r σ y * PΩ r σ y)) := by
    intro r
    have hleib : ∀ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          pderiv (σ (evenI r)) (fun z ↦ μ (σ (oddI r)) z * (PB r σ z * PΩ r σ z)) y =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            pderiv (σ (evenI r)) (μ (σ (oddI r))) y * (PB r σ y * PΩ r σ y) +
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (μ (σ (oddI r)) y * (pderiv (σ (evenI r)) (PB r σ) y * PΩ r σ y))) +
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (μ (σ (oddI r)) y * (PB r σ y * pderiv (σ (evenI r)) (PΩ r σ) y)) := fun σ ↦ by
      rw [pderiv_mul _ (hμ_s _) ((hPB_s r σ).mul (hPΩ_s r σ)) y,
        pderiv_mul _ (hPB_s r σ) (hPΩ_s r σ) y]; ring
    simp_rw [hleib, Finset.sum_add_distrib]
    have hkillB : (∑ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (μ (σ (oddI r)) y * (pderiv (σ (evenI r)) (PB r σ) y * PΩ r σ y))) = 0 := by
      have hpr : ∀ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (μ (σ (oddI r)) y * (pderiv (σ (evenI r)) (PB r σ) y * PΩ r σ y)) =
          ∑ i ∈ Slt r,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              pderiv (σ (evenI r)) (fun z ↦ B z (σ (evenI i)) (σ (oddI i))) y *
              (μ (σ (oddI r)) y *
                (∏ j ∈ (Slt r).erase i, B y (σ (evenI j)) (σ (oddI j))) * PΩ r σ y) := fun σ ↦ by
        rw [pderiv_prod (σ (evenI r)) (Slt r)
          (fun i z ↦ B z (σ (evenI i)) (σ (oddI i)))
          (fun i _ ↦ hB_s _ _) y, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hpr]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hir : r ≠ i := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hi).2)
      refine sum_perm_cyclic_zero hB_cl y (fun h ↦ hir (evenI_inj h))
        (evenI_ne_oddI i i) (evenI_ne_oddI r i) _ fun σ τ hfix ↦ ?_
      have hor : τ (oddI r) = oddI r := hfix _ (evenI_ne_oddI r r).symm
        (evenI_ne_oddI i r).symm (fun h ↦ hir (oddI_inj h))
      have h1 : (∏ j ∈ (Slt r).erase i, B y ((σ * τ) (evenI j)) ((σ * τ) (oddI j))) =
          ∏ j ∈ (Slt r).erase i, B y (σ (evenI j)) (σ (oddI j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjr : j ≠ r := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp
          (Finset.mem_erase.mp hj).2).2)
        simp only [Equiv.Perm.mul_apply,
          hfix (evenI j) (fun h ↦ hjr (evenI_inj h)) (fun h ↦ hji (evenI_inj h))
            (evenI_ne_oddI j i),
          hfix (oddI j) (evenI_ne_oddI r j).symm (evenI_ne_oddI i j).symm
            (fun h ↦ hji (oddI_inj h))]
      have h2 : PΩ r (σ * τ) y = PΩ r σ y := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt := (Finset.mem_filter.mp hj).2
        have hilt := (Finset.mem_filter.mp hi).2
        have hjr : j ≠ r := fun h ↦ by subst h; omega
        have hji : j ≠ i := fun h ↦ by subst h; omega
        simp only [Equiv.Perm.mul_apply,
          hfix (evenI j) (fun h ↦ hjr (evenI_inj h)) (fun h ↦ hji (evenI_inj h))
            (evenI_ne_oddI j i),
          hfix (oddI j) (evenI_ne_oddI r j).symm (evenI_ne_oddI i j).symm
            (fun h ↦ hji (oddI_inj h))]
      rw [h1, h2]; simp only [Equiv.Perm.mul_apply, hor]
    have hkillΩ : (∑ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (μ (σ (oddI r)) y * (PB r σ y * pderiv (σ (evenI r)) (PΩ r σ) y))) = 0 := by
      have hpr : ∀ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (μ (σ (oddI r)) y * (PB r σ y * pderiv (σ (evenI r)) (PΩ r σ) y)) =
          ∑ i ∈ Sgt r,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              pderiv (σ (evenI r)) (fun z ↦ Ω z (σ (evenI i)) (σ (oddI i))) y *
              (μ (σ (oddI r)) y * PB r σ y *
                (∏ j ∈ (Sgt r).erase i, Ω y (σ (evenI j)) (σ (oddI j)))) := fun σ ↦ by
        rw [pderiv_prod (σ (evenI r)) (Sgt r)
          (fun i z ↦ Ω z (σ (evenI i)) (σ (oddI i)))
          (fun i _ ↦ hΩ_s _ _) y, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hpr]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hir : r ≠ i := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hi).2)
      refine sum_perm_cyclic_zero hΩ_cl y (fun h ↦ hir (evenI_inj h))
        (evenI_ne_oddI i i) (evenI_ne_oddI r i) _ fun σ τ hfix ↦ ?_
      have hor : τ (oddI r) = oddI r := hfix _ (evenI_ne_oddI r r).symm
        (evenI_ne_oddI i r).symm (fun h ↦ hir (oddI_inj h))
      have h1 : PB r (σ * τ) y = PB r σ y := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt := (Finset.mem_filter.mp hj).2
        have hilt := (Finset.mem_filter.mp hi).2
        have hjr : j ≠ r := fun h ↦ by subst h; omega
        have hji : j ≠ i := fun h ↦ by subst h; omega
        simp only [Equiv.Perm.mul_apply,
          hfix (evenI j) (fun h ↦ hjr (evenI_inj h)) (fun h ↦ hji (evenI_inj h))
            (evenI_ne_oddI j i),
          hfix (oddI j) (evenI_ne_oddI r j).symm (evenI_ne_oddI i j).symm
            (fun h ↦ hji (oddI_inj h))]
      have h2 : (∏ j ∈ (Sgt r).erase i, Ω y ((σ * τ) (evenI j)) ((σ * τ) (oddI j))) =
          ∏ j ∈ (Sgt r).erase i, Ω y (σ (evenI j)) (σ (oddI j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjr : j ≠ r := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp
          (Finset.mem_erase.mp hj).2).2)
        simp only [Equiv.Perm.mul_apply,
          hfix (evenI j) (fun h ↦ hjr (evenI_inj h)) (fun h ↦ hji (evenI_inj h))
            (evenI_ne_oddI j i),
          hfix (oddI j) (evenI_ne_oddI r j).symm (evenI_ne_oddI i j).symm
            (fun h ↦ hji (oddI_inj h))]
      rw [h1, h2]; simp only [Equiv.Perm.mul_apply, hor]
    rw [hkillB, hkillΩ, add_zero, add_zero]
    set Sμ := ∑ σ : Equiv.Perm (Fin (2 * n)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        pderiv (σ (evenI r)) (μ (σ (oddI r))) y * (PB r σ y * PΩ r σ y)
    have hswap : Sμ = ∑ σ : Equiv.Perm (Fin (2 * n)),
        -((Equiv.Perm.sign σ : ℤ) : ℝ) *
          pderiv (σ (oddI r)) (μ (σ (evenI r))) y * (PB r σ y * PΩ r σ y) := by
      conv_lhs =>
        dsimp only [Sμ]
        rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (evenI r) (oddI r)))]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight]
      have hsgn : ((Equiv.Perm.sign (σ * Equiv.swap (evenI r) (oddI r)) : ℤ) : ℝ) =
          -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap (evenI_ne_oddI r r)]; push_cast; ring
      have hPB_eq : PB r (σ * Equiv.swap (evenI r) (oddI r)) y = PB r σ y := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hir : i ≠ r := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hi).2)
        simp only [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hir (evenI_inj h)) (evenI_ne_oddI i r),
          Equiv.swap_apply_of_ne_of_ne (evenI_ne_oddI r i).symm (fun h ↦ hir (oddI_inj h))]
      have hPΩ_eq : PΩ r (σ * Equiv.swap (evenI r) (oddI r)) y = PΩ r σ y := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hir : i ≠ r := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hi).2)
        simp only [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hir (evenI_inj h)) (evenI_ne_oddI i r),
          Equiv.swap_apply_of_ne_of_ne (evenI_ne_oddI r i).symm (fun h ↦ hir (oddI_inj h))]
      rw [hsgn, hPB_eq, hPΩ_eq]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdiff : pderiv (σ (evenI r)) (μ (σ (oddI r))) y -
        pderiv (σ (oddI r)) (μ (σ (evenI r))) y =
        Ω y (σ (evenI r)) (σ (oddI r)) - B y (σ (evenI r)) (σ (oddI r)) := by
      linarith [hB_def y (σ (evenI r)) (σ (oddI r))]
    linarith [congrArg (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * t * (PB r σ y * PΩ r σ y)) hdiff]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have htel : ∀ σ : Equiv.Perm (Fin (2 * n)),
      (∑ r : Fin n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((Ω y (σ (evenI r)) (σ (oddI r)) - B y (σ (evenI r)) (σ (oddI r))) *
          (PB r σ y * PΩ r σ y))) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i : Fin n, Ω y (σ (evenI i)) (σ (oddI i))) -
          (∏ i : Fin n, B y (σ (evenI i)) (σ (oddI i)))) := by
    intro σ
    rw [← Finset.mul_sum]; congr 1
    let stage : ℕ → ℝ := fun k ↦
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), B y (σ (evenI i)) (σ (oddI i))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), Ω y (σ (evenI i)) (σ (oddI i)))
    have hstep : ∀ r : Fin n,
        (Ω y (σ (evenI r)) (σ (oddI r)) - B y (σ (evenI r)) (σ (oddI r))) *
          (PB r σ y * PΩ r σ y) = stage r.1 - stage (r.1 + 1) := by
      intro r
      have hf1 : Finset.univ.filter (fun i : Fin n ↦ i.1 < r.1 + 1) = insert r (Slt r) := by
        ext i; simp only [Slt, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
          Fin.ext_iff]; omega
      have hf2 : Finset.univ.filter (fun i : Fin n ↦ r.1 ≤ i.1) = insert r (Sgt r) := by
        ext i; simp only [Sgt, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
          Fin.ext_iff]; omega
      have hf3 : Finset.univ.filter (fun i : Fin n ↦ r.1 + 1 ≤ i.1) = Sgt r := by
        ext i; simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hnr1 : r ∉ Slt r := by simp [Slt]
      have hnr2 : r ∉ Sgt r := by simp [Sgt]
      dsimp only [stage, PB, PΩ]
      rw [hf1, hf2, hf3, Finset.prod_insert hnr1, Finset.prod_insert hnr2]; ring
    simp_rw [hstep]
    have hsum_rg : (∑ r : Fin n, (stage r.1 - stage (r.1 + 1))) =
        ∑ k ∈ Finset.range n, (stage k - stage (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ stage k - stage (k + 1)) n
    rw [hsum_rg, Finset.sum_range_sub' stage n]
    have hs0 : stage 0 = ∏ i : Fin n, Ω y (σ (evenI i)) (σ (oddI i)) := by simp [stage]
    have hsn : stage n = ∏ i : Fin n, B y (σ (evenI i)) (σ (oddI i)) := by
      have h1 : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ i.2
      have h2 : Finset.univ.filter (fun i : Fin n ↦ n ≤ i.1) = ∅ :=
        Finset.filter_false_of_mem fun i _ ↦ not_le.mpr i.2
      dsimp only [stage]; rw [h1, h2, Finset.prod_empty, mul_one]
    rw [hs0, hsn]
  simp_rw [htel, mul_sub, Finset.sum_sub_distrib]
  change pfSum n (Ω y) - pfSum n (B y) = pfSum n (Ω y)
  rw [pfSum_eq_zero_of_row_col_zero ⟨0, by omega⟩ (hB_zero y), sub_zero]

/-! #### Iterated box integral and Stokes vanishing -/

private noncomputable def boxInt :
    ∀ (d : ℕ), (Fin d → ℝ) → (Fin d → ℝ) → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | d + 1, lo, hi, f =>
      ∫ t in lo 0..hi 0, boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ f (Fin.cons t z))

private lemma contDiff_fin_cons {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {z : E → Fin d → ℝ}
    (ht : ContDiff ℝ smoothTop t) (hz : ContDiff ℝ smoothTop z) :
    ContDiff ℝ smoothTop (fun x ↦ (Fin.cons (t x) (z x) : Fin (d + 1) → ℝ)) := by
  refine contDiff_pi.mpr fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
  · exact ht
  · exact (contDiff_apply ℝ ℝ i).comp hz

private lemma continuous_fin_cons {d : ℕ} {E : Type} [TopologicalSpace E]
    {t : E → ℝ} {z : E → Fin d → ℝ} (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x ↦ (Fin.cons (t x) (z x) : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
  · exact ht
  · exact (continuous_apply i).comp hz

private lemma contDiff_boxInt_param :
    ∀ (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
      (lo hi : Fin d → ℝ) {f : E → (Fin d → ℝ) → ℝ},
      ContDiff ℝ smoothTop (fun p : E × (Fin d → ℝ) ↦ f p.1 p.2) →
      ContDiff ℝ smoothTop (fun x : E ↦ boxInt d lo hi (f x))
  | 0, _, _, _, _, _, _, _, hf =>
      hf.comp (contDiff_id.prodMk (contDiff_const (c := (Fin.elim0 : Fin 0 → ℝ))))
  | d + 1, E, _, _, _, lo, hi, f, hf => by
      have hcons : ContDiff ℝ smoothTop
          (fun p : (E × ℝ) × (Fin d → ℝ) ↦ f p.1.1 (Fin.cons p.1.2 p.2)) :=
        hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_fin_cons (contDiff_snd.comp contDiff_fst) contDiff_snd))
      exact contDiff_param_intervalIntegral
        (contDiff_boxInt_param d (Fin.tail lo) (Fin.tail hi)
          (f := fun (q : E × ℝ) z ↦ f q.1 (Fin.cons q.2 z)) hcons) (lo 0) (hi 0)

private lemma continuous_boxInt_param :
    ∀ (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
      (lo hi : Fin d → ℝ) {f : E → (Fin d → ℝ) → ℝ},
      Continuous (fun p : E × (Fin d → ℝ) ↦ f p.1 p.2) →
      Continuous (fun x : E ↦ boxInt d lo hi (f x))
  | 0, _, _, _, _, _, _, _, hf =>
      hf.comp (continuous_id.prodMk
        (continuous_const : Continuous fun _ ↦ (Fin.elim0 : Fin 0 → ℝ)))
  | d + 1, E, _, _, _, lo, hi, f, hf => by
      have hcons : Continuous
          (fun p : (E × ℝ) × (Fin d → ℝ) ↦ f p.1.1 (Fin.cons p.1.2 p.2)) :=
        hf.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fin_cons (continuous_snd.comp continuous_fst) continuous_snd))
      have hinner := continuous_boxInt_param d (Fin.tail lo) (Fin.tail hi)
        (f := fun (q : E × ℝ) z ↦ f q.1 (Fin.cons q.2 z)) hcons
      rw [continuous_iff_continuousAt]; intro x₀
      exact (continuousOn_param_intervalIntegral (s := Metric.ball x₀ 1)
        Metric.isOpen_ball hinner.continuousOn (lo 0) (hi 0)).continuousAt
        (Metric.ball_mem_nhds x₀ one_pos)

private lemma boxInt_zero : ∀ (d : ℕ) (lo hi : Fin d → ℝ), boxInt d lo hi (fun _ ↦ 0) = 0
  | 0, _, _ => rfl
  | d + 1, lo, hi => by simp [boxInt, boxInt_zero d]

private lemma boxInt_neg :
    ∀ (d : ℕ) (lo hi : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ),
      boxInt d lo hi (fun y ↦ -f y) = -boxInt d lo hi f
  | 0, _, _, _ => rfl
  | d + 1, lo, hi, f => by simp only [boxInt, boxInt_neg d, intervalIntegral.integral_neg]

private lemma boxInt_add :
    ∀ (d : ℕ) (lo hi : Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ},
      Continuous f → Continuous g →
      boxInt d lo hi (fun y ↦ f y + g y) = boxInt d lo hi f + boxInt d lo hi g
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, lo, hi, f, g, hf, hg => by
      simp only [boxInt]
      have hstep : ∀ t, boxInt d (Fin.tail lo) (Fin.tail hi)
          (fun z ↦ f (Fin.cons t z) + g (Fin.cons t z)) =
          boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ f (Fin.cons t z)) +
            boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ g (Fin.cons t z)) := fun t ↦
        boxInt_add d _ _ (hf.comp (continuous_fin_cons continuous_const continuous_id))
          (hg.comp (continuous_fin_cons continuous_const continuous_id))
      simp_rw [hstep]
      have hcf : Continuous (fun t ↦
          boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ f (Fin.cons t z))) :=
        continuous_boxInt_param d _ _ (hf.comp (continuous_fin_cons continuous_fst continuous_snd))
      have hcg : Continuous (fun t ↦
          boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ g (Fin.cons t z))) :=
        continuous_boxInt_param d _ _ (hg.comp (continuous_fin_cons continuous_fst continuous_snd))
      exact intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

private lemma boxInt_sum {d : ℕ} {ι : Type} (lo hi : Fin d → ℝ) (S : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    boxInt d lo hi (fun y ↦ ∑ i ∈ S, f i y) = ∑ i ∈ S, boxInt d lo hi (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using boxInt_zero d lo hi
  | insert i S hiS ih =>
      simp_rw [Finset.sum_insert hiS]
      rw [boxInt_add d lo hi (hf i (Finset.mem_insert_self i S))
          (continuous_finsetSum S fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma boxInt_swap_integral :
    ∀ (d : ℕ) (lo hi : Fin d → ℝ) (A B : ℝ) {G : ℝ → (Fin d → ℝ) → ℝ},
      ContDiff ℝ smoothTop (fun p : ℝ × (Fin d → ℝ) ↦ G p.1 p.2) →
      (∫ t in A..B, boxInt d lo hi (G t)) =
        boxInt d lo hi (fun z ↦ ∫ t in A..B, G t z)
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, lo, hi, A, B, G, hG => by
      simp only [boxInt]
      have hpair : ContDiff ℝ smoothTop
          (fun p : (ℝ × ℝ) × (Fin d → ℝ) ↦ G p.1.1 (Fin.cons p.1.2 p.2)) :=
        hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_fin_cons (contDiff_snd.comp contDiff_fst) contDiff_snd))
      rw [integral_swap_smooth (contDiff_boxInt_param d (Fin.tail lo) (Fin.tail hi) hpair)
        A B (lo 0) (hi 0)]
      refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in lo 0..hi 0, k s) (funext fun s ↦ ?_)
      exact boxInt_swap_integral d (Fin.tail lo) (Fin.tail hi) A B
        (hG.comp (contDiff_fst.prodMk (contDiff_fin_cons contDiff_const contDiff_snd)))

private lemma boxInt_pderiv_eq_zero :
    ∀ (d : ℕ) (lo hi : Fin d → ℝ) (a : Fin d) {F : (Fin d → ℝ) → ℝ},
      ContDiff ℝ smoothTop F →
      (∀ y, F (Function.update y a (hi a)) = F (Function.update y a (lo a))) →
      boxInt d lo hi (pderiv a F) = 0
  | 0, _, _, a, _, _, _ => Fin.elim0 a
  | d + 1, lo, hi, a, F, hF, hbd => by
      revert hbd
      refine Fin.cases (fun hbd ↦ ?_) (fun i hbd ↦ ?_) a
      · simp only [boxInt]
        have hG : ContDiff ℝ smoothTop
            (fun p : ℝ × (Fin d → ℝ) ↦ pderiv 0 F (Fin.cons p.1 p.2)) :=
          (contDiff_pderiv 0 hF).comp (contDiff_fin_cons contDiff_fst contDiff_snd)
        rw [boxInt_swap_integral d (Fin.tail lo) (Fin.tail hi) (lo 0) (hi 0) hG]
        have hzero : ∀ z : Fin d → ℝ,
            (∫ t in lo 0..hi 0, pderiv 0 F (Fin.cons t z)) = 0 := by
          intro z
          have hupd : ∀ s τ, Function.update (Fin.cons s z : Fin (d + 1) → ℝ) 0 τ =
              Fin.cons τ z := fun s τ ↦ by
            ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
          have hpd : ∀ t, pderiv 0 F (Fin.cons t z) = deriv (fun τ ↦ F (Fin.cons τ z)) t :=
            fun t ↦ by simp [pderiv, hupd t]
          simp_rw [hpd]
          have hFz : ContDiff ℝ smoothTop (fun τ ↦ F (Fin.cons τ z)) :=
            hF.comp (contDiff_fin_cons contDiff_id contDiff_const)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ ↦ (hFz.differentiable smoothTop_ne_zero τ).hasDerivAt)
            ((contDiff_deriv_top hFz).continuous.intervalIntegrable _ _)]
          have hb := hbd (Fin.cons 0 z)
          rw [hupd 0 (hi 0), hupd 0 (lo 0)] at hb
          rw [hb, sub_self]
        simp_rw [hzero]; exact boxInt_zero d _ _
      · simp only [boxInt]
        have hupd : ∀ t (z : Fin d → ℝ) τ,
            Function.update (Fin.cons t z : Fin (d + 1) → ℝ) i.succ τ =
              Fin.cons t (Function.update z i τ) :=
          fun t z τ ↦ by
            ext j; refine Fin.cases rfl (fun k ↦ ?_) j
            by_cases hki : k = i
            · subst hki; simp
            · have hne : k.succ ≠ i.succ := fun h ↦ hki (Fin.succ_inj.mp h)
              simp [hki, hne]
        have hstep : ∀ t, boxInt d (Fin.tail lo) (Fin.tail hi)
            (fun z ↦ pderiv i.succ F (Fin.cons t z)) = 0 := by
          intro t
          have hpd : (fun z ↦ pderiv i.succ F (Fin.cons t z)) =
              pderiv i (fun z ↦ F (Fin.cons t z)) := funext fun z ↦ by
            dsimp only [pderiv]; simp_rw [hupd t z]; rfl
          rw [hpd]
          exact boxInt_pderiv_eq_zero d (Fin.tail lo) (Fin.tail hi) i
            (hF.comp (contDiff_fin_cons contDiff_const contDiff_id))
            fun z ↦ by simpa only [Fin.tail, hupd t z] using hbd (Fin.cons t z)
        simp_rw [hstep, intervalIntegral.integral_zero]

private lemma boxInt_pos :
    ∀ (d : ℕ) {lo hi : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ},
      (∀ a, lo a < hi a) → Continuous f →
      (∀ y, (∀ a, lo a < y a ∧ y a < hi a) → 0 < f y) →
      0 < boxInt d lo hi f
  | 0, _, _, f, _, _, hpos => hpos Fin.elim0 fun a ↦ Fin.elim0 a
  | d + 1, lo, hi, f, hlt, hf, hpos => by
      simp only [boxInt]
      have hcont : Continuous (fun t ↦
          boxInt d (Fin.tail lo) (Fin.tail hi) (fun z ↦ f (Fin.cons t z))) :=
        continuous_boxInt_param d _ _ (hf.comp (continuous_fin_cons continuous_fst continuous_snd))
      refine intervalIntegral_pos_of_pos_on (hlt 0) hcont fun t ht ↦ ?_
      refine boxInt_pos d (fun i ↦ hlt i.succ)
        (hf.comp (continuous_fin_cons continuous_const continuous_id)) fun z hz ↦ ?_
      exact hpos (Fin.cons t z) fun j ↦ Fin.cases ht (fun i ↦ hz i) j

/-! #### Closed-form Kuenneth primitive and nonvanishing of `sphereArea` -/

private noncomputable def unitPhiVec (φ : ℝ) : E3 :=
  vec3 (-Real.sin φ) (Real.cos φ) 0

private lemma sphDφ_eq_sin_smul (ϑ φ : ℝ) :
    sphDφ ϑ φ = Real.sin ϑ • unitPhiVec φ := by
  ext i; fin_cases i <;> simp [sphDφ, unitPhiVec, vec3_0, vec3_1, vec3_2]

private lemma norm_unitPhiVec (φ : ℝ) : ‖unitPhiVec φ‖ = 1 := by
  have h : ‖unitPhiVec φ‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]; simp [unitPhiVec, vec3_0, vec3_1, vec3_2, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (unitPhiVec φ)]

private lemma inner_sphMap_unitPhiVec (ϑ φ : ℝ) :
    inner ℝ (sphMap ϑ φ) (unitPhiVec φ) = 0 := by
  rw [inner_vec3]; simp [sphMap, unitPhiVec, vec3_0, vec3_1, vec3_2]; ring

private lemma inner_sphDϑ_unitPhiVec (ϑ φ : ℝ) :
    inner ℝ (sphDϑ ϑ φ) (unitPhiVec φ) = 0 := by
  rw [inner_vec3]; simp [sphDϑ, unitPhiVec, vec3_0, vec3_1, vec3_2]; ring

private lemma tangent_sph_decomp {ϑ φ : ℝ} {w : E3} (hw : inner ℝ (sphMap ϑ φ) w = 0) :
    w = inner ℝ (sphDϑ ϑ φ) w • sphDϑ ϑ φ + inner ℝ (unitPhiVec φ) w • unitPhiVec φ := by
  rw [inner_vec3] at hw
  simp only [sphMap, vec3_0, vec3_1, vec3_2] at hw
  have hϑ := Real.sin_sq_add_cos_sq ϑ
  have hφ := Real.sin_sq_add_cos_sq φ
  have hd1 : inner ℝ (sphDϑ ϑ φ) w =
      Real.cos ϑ * Real.cos φ * w 0 + Real.cos ϑ * Real.sin φ * w 1 - Real.sin ϑ * w 2 := by
    rw [inner_vec3]; simp [sphDϑ, vec3_0, vec3_1, vec3_2]; ring
  have hd2 : inner ℝ (unitPhiVec φ) w = -Real.sin φ * w 0 + Real.cos φ * w 1 := by
    rw [inner_vec3]; simp [unitPhiVec, vec3_0, vec3_1, vec3_2]
  ext i; fin_cases i
  · change w 0 = inner ℝ (sphDϑ ϑ φ) w * (Real.cos ϑ * Real.cos φ) +
      inner ℝ (unitPhiVec φ) w * (-Real.sin φ)
    rw [hd1, hd2]
    linear_combination -w 0 * hφ - (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.cos φ * hϑ +
      Real.sin ϑ * Real.cos φ * hw
  · change w 1 = inner ℝ (sphDϑ ϑ φ) w * (Real.cos ϑ * Real.sin φ) +
      inner ℝ (unitPhiVec φ) w * Real.cos φ
    rw [hd1, hd2]
    linear_combination -w 1 * hφ - (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.sin φ * hϑ +
      Real.sin ϑ * Real.sin φ * hw
  · change w 2 = inner ℝ (sphDϑ ϑ φ) w * (-Real.sin ϑ) + inner ℝ (unitPhiVec φ) w * 0
    rw [hd1, hd2]
    linear_combination -w 2 * hϑ + Real.cos ϑ * hw

private lemma exists_kunneth_prim {n : ℕ} (hn : 2 ≤ n)
    {Ω : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ_s : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ Ω y a b))
    (hΩ_skew : ∀ y a b, Ω y b a = -Ω y a b)
    (hΩ_per : ∀ a b (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, Ω (Function.update y c (y c + 2 * Real.pi)) a b = Ω y a b)
    (hΩ_pole : ∀ y, (y ⟨0, by omega⟩ = 0 ∨ y ⟨0, by omega⟩ = Real.pi) →
      ∀ c, Ω y ⟨1, by omega⟩ c = 0 ∧ Ω y c ⟨1, by omega⟩ = 0)
    (hΩ_cl : ∀ y a b c, pderiv a (fun z ↦ Ω z b c) y + pderiv b (fun z ↦ Ω z c a) y +
      pderiv c (fun z ↦ Ω z a b) y = 0)
    (hΩ_int : ∀ y, (∫ s in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Ω (Function.update (Function.update y ⟨0, by omega⟩ s) ⟨1, by omega⟩ φ)
        ⟨0, by omega⟩ ⟨1, by omega⟩) = 0) :
    ∃ (μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ),
      (∀ a, ContDiff ℝ smoothTop (μ a)) ∧
      (∀ a (c : Fin (2 * n)), 1 ≤ c.1 →
        ∀ y, μ a (Function.update y c (y c + 2 * Real.pi)) = μ a y) ∧
      (∀ y, (y ⟨0, by omega⟩ = 0 ∨ y ⟨0, by omega⟩ = Real.pi) → μ ⟨1, by omega⟩ y = 0) ∧
      (∀ y, pderiv ⟨0, by omega⟩ (μ ⟨1, by omega⟩) y -
        pderiv ⟨1, by omega⟩ (μ ⟨0, by omega⟩) y = Ω y ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      (∀ (a : Fin (2 * n)), 2 ≤ a.1 →
        ∀ y, pderiv ⟨0, by omega⟩ (μ a) y - pderiv a (μ ⟨0, by omega⟩) y =
          Ω y ⟨0, by omega⟩ a) ∧
      (∀ (a : Fin (2 * n)), 2 ≤ a.1 →
        ∀ y, pderiv ⟨1, by omega⟩ (μ a) y - pderiv a (μ ⟨1, by omega⟩) y =
          Ω y ⟨1, by omega⟩ a) := by
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  let idx1 : Fin (2 * n) := ⟨1, by omega⟩
  have h10 : idx1 ≠ idx0 := fun h ↦ by have h01 : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  let g : (Fin (2 * n) → ℝ) → ℝ :=
    fun y ↦ ∫ s in (0 : ℝ)..(y idx0), Ω (Function.update y idx0 s) idx0 idx1
  have hg_s : ContDiff ℝ smoothTop g :=
    contDiff_var_intervalIntegral
      ((hΩ_s idx0 idx1).comp (contDiff_update_fun idx0 contDiff_fst contDiff_snd))
      (contDiff_apply ℝ ℝ idx0)
  have hg_zero : ∀ y, y idx0 = 0 → g y = 0 := fun y hy ↦ by simp [g, hy]
  have hg_d0 : ∀ y, pderiv idx0 g y = Ω y idx0 idx1 := fun y ↦ by
    have heq : (fun s ↦ g (Function.update y idx0 s)) =
        fun s ↦ ∫ τ in (0 : ℝ)..s, Ω (Function.update y idx0 τ) idx0 idx1 :=
      funext fun s ↦ by simp [g]
    have hcont : Continuous (fun τ ↦ Ω (Function.update y idx0 τ) idx0 idx1) :=
      ((hΩ_s idx0 idx1).comp (contDiff_update_fun idx0 contDiff_const contDiff_id)).continuous
    simpa only [pderiv, heq, Function.update_eq_self] using
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (y idx0))
        (hcont.stronglyMeasurableAtFilter volume (𝓝 (y idx0))) hcont.continuousAt).deriv
  have hg_per : ∀ (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, g (Function.update y c (y c + 2 * Real.pi)) = g y := fun c hc y ↦ by
    have hc0 : c ≠ idx0 := fun h ↦ by subst h; dsimp [idx0] at hc; omega
    simp only [g, Function.update_of_ne hc0.symm]
    refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..(y idx0), k s) (funext fun s ↦ ?_)
    rw [Function.update_comm hc0]
    simpa only [Function.update_of_ne hc0] using hΩ_per idx0 idx1 c hc (Function.update y idx0 s)
  have hg_int : ∀ y,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        g (Function.update (Function.update y idx0 Real.pi) idx1 φ)) = 0 := by
    intro y
    have hfn : ∀ φ, g (Function.update (Function.update y idx0 Real.pi) idx1 φ) =
        ∫ s in (0 : ℝ)..Real.pi,
          Ω (Function.update (Function.update y idx0 s) idx1 φ) idx0 idx1 := fun φ ↦ by
      simp only [g, Function.update_of_ne h10.symm, Function.update_self]
      refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..Real.pi, k s) (funext fun s ↦ ?_)
      rw [Function.update_comm h10, Function.update_idem]
    simp_rw [hfn]
    have hsm : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦
        Ω (Function.update (Function.update y idx0 p.2) idx1 p.1) idx0 idx1) :=
      (hΩ_s idx0 idx1).comp (contDiff_update_fun idx1
        (contDiff_update_fun idx0 contDiff_const contDiff_snd) contDiff_fst)
    rw [integral_swap_smooth (f := fun φ s ↦
      Ω (Function.update (Function.update y idx0 s) idx1 φ) idx0 idx1) hsm
      0 (2 * Real.pi) 0 Real.pi]
    exact hΩ_int y
  let gPi : (Fin (2 * n) → ℝ) → ℝ := fun y ↦ g (Function.update y idx0 Real.pi)
  have hgPi_s : ContDiff ℝ smoothTop gPi :=
    hg_s.comp (contDiff_update_fun idx0 contDiff_id contDiff_const)
  let h : (Fin (2 * n) → ℝ) → ℝ :=
    fun y ↦ ∫ τ in (0 : ℝ)..(y idx1), g (Function.update (Function.update y idx0 Real.pi) idx1 τ)
  have hh_s : ContDiff ℝ smoothTop h :=
    contDiff_var_intervalIntegral
      (hg_s.comp (contDiff_update_fun idx1
        (contDiff_update_fun idx0 contDiff_fst contDiff_const) contDiff_snd))
      (contDiff_apply ℝ ℝ idx1)
  have hh_d1 : ∀ y, pderiv idx1 h y = gPi y := fun y ↦ by
    have heq : (fun s ↦ h (Function.update y idx1 s)) =
        fun s ↦ ∫ τ in (0 : ℝ)..s,
          g (Function.update (Function.update y idx0 Real.pi) idx1 τ) := funext fun s ↦ by
      simp only [h, Function.update_self, Function.update_comm h10 s Real.pi y,
        Function.update_idem]
    have hcont : Continuous (fun τ ↦
        g (Function.update (Function.update y idx0 Real.pi) idx1 τ)) :=
      (hg_s.comp (contDiff_update_fun idx1 contDiff_const contDiff_id)).continuous
    have hd := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (y idx1))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (y idx1))) hcont.continuousAt).deriv
    have hval : g (Function.update (Function.update y idx0 Real.pi) idx1 (y idx1)) = gPi y := by
      dsimp only [gPi]; rw [Function.update_comm h10.symm, Function.update_eq_self]
    simpa only [pderiv, heq, hval] using hd
  have hh_per : ∀ (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, h (Function.update y c (y c + 2 * Real.pi)) = h y := by
    intro c hc y
    by_cases hc1 : c.1 = 1
    · have hce : c = idx1 := Fin.ext hc1; subst hce
      let F : ℝ → ℝ := fun τ ↦ g (Function.update (Function.update y idx0 Real.pi) idx1 τ)
      have hFc : Continuous F :=
        (hg_s.comp (contDiff_update_fun idx1 contDiff_const contDiff_id)).continuous
      have hFp : ∀ τ, F (τ + 2 * Real.pi) = F τ := fun τ ↦ by
        simpa [F] using hg_per idx1 (by dsimp [idx1]; omega)
          (Function.update (Function.update y idx0 Real.pi) idx1 τ)
      have hlhs : h (Function.update y idx1 (y idx1 + 2 * Real.pi)) =
          ∫ τ in (0 : ℝ)..(y idx1 + 2 * Real.pi), F τ := by
        simp only [h, F, Function.update_self, Function.update_comm h10 _ Real.pi y,
          Function.update_idem]
      rw [hlhs, ← intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable 0 (y idx1))
        (hFc.intervalIntegrable (y idx1) (y idx1 + 2 * Real.pi))]
      have hshift : (∫ τ in y idx1..(y idx1 + 2 * Real.pi), F τ) = 0 := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hFc.intervalIntegrable (μ := volume) (y idx1) (2 * Real.pi))
          (hFc.intervalIntegrable (μ := volume) (2 * Real.pi) (y idx1 + 2 * Real.pi))
        have h2 : (∫ τ in (2 * Real.pi)..(y idx1 + 2 * Real.pi), F τ) =
            ∫ τ in (0 : ℝ)..(y idx1), F τ := by
          have hc : (∫ τ in (0 : ℝ)..(y idx1), F (τ + 2 * Real.pi)) =
              ∫ τ in (0 + 2 * Real.pi)..(y idx1 + 2 * Real.pi), F τ :=
            intervalIntegral.integral_comp_add_right F (2 * Real.pi)
          simp only [zero_add, hFp] at hc; exact hc.symm
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (hFc.intervalIntegrable (μ := volume) 0 (y idx1))
          (hFc.intervalIntegrable (μ := volume) (y idx1) (2 * Real.pi))
        have h4 : (∫ τ in (0 : ℝ)..(2 * Real.pi), F τ) = 0 := hg_int y
        linarith
      rw [hshift, add_zero]
    · have hc0 : c ≠ idx0 := fun h ↦ by subst h; dsimp [idx0] at hc; omega
      have hc1' : c ≠ idx1 := fun h ↦ hc1 (congrArg Fin.val h)
      simp only [h, Function.update_of_ne hc1'.symm]
      refine congrArg (fun k : ℝ → ℝ ↦ ∫ τ in (0 : ℝ)..(y idx1), k τ) (funext fun τ ↦ ?_)
      rw [Function.update_comm hc0, Function.update_comm hc1']
      simpa only [Function.update_of_ne hc0, Function.update_of_ne hc1'] using
        hg_per c hc (Function.update (Function.update y idx0 Real.pi) idx1 τ)
  let aCut : ℝ → ℝ := fun ϑ ↦ (1 - Real.cos ϑ) / 2
  have haCut_s : ContDiff ℝ smoothTop aCut :=
    (contDiff_const.sub Real.contDiff_cos).div_const 2
  have haCut_d : ∀ ϑ, HasDerivAt aCut (Real.sin ϑ / 2) ϑ := fun ϑ ↦ by
    have hd := ((Real.hasDerivAt_cos ϑ).const_sub 1).div_const 2
    rwa [neg_neg] at hd
  let μ0 : (Fin (2 * n) → ℝ) → ℝ := fun y ↦ -(Real.sin (y idx0) / 2) * h y
  let μ1 : (Fin (2 * n) → ℝ) → ℝ := fun y ↦ g y - aCut (y idx0) * gPi y
  have hμ0_s : ContDiff ℝ smoothTop μ0 :=
    ((Real.contDiff_sin.comp (contDiff_apply ℝ ℝ idx0)).div_const 2).neg.mul hh_s
  have hμ1_s : ContDiff ℝ smoothTop μ1 :=
    hg_s.sub ((haCut_s.comp (contDiff_apply ℝ ℝ idx0)).mul hgPi_s)
  have hμ0_per : ∀ (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, μ0 (Function.update y c (y c + 2 * Real.pi)) = μ0 y := fun c hc y ↦ by
    have hc0 : idx0 ≠ c := fun h ↦ by subst h; dsimp [idx0] at hc; omega
    simp [μ0, Function.update_of_ne hc0, hh_per c hc y]
  have hμ1_per : ∀ (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, μ1 (Function.update y c (y c + 2 * Real.pi)) = μ1 y := fun c hc y ↦ by
    have hc0 : idx0 ≠ c := fun h ↦ by subst h; dsimp [idx0] at hc; omega
    have hgPi_p : gPi (Function.update y c (y c + 2 * Real.pi)) = gPi y := by
      dsimp only [gPi]; rw [Function.update_comm hc0.symm]
      simpa only [Function.update_of_ne hc0.symm] using hg_per c hc (Function.update y idx0 Real.pi)
    simp [μ1, Function.update_of_ne hc0, hg_per c hc y, hgPi_p]
  have hμ1_pole : ∀ y, (y idx0 = 0 ∨ y idx0 = Real.pi) → μ1 y = 0 := by
    intro y hy; rcases hy with h0 | hpi
    · simp [μ1, aCut, h0, hg_zero y h0]
    · have hge : gPi y = g y := by dsimp only [gPi]; rw [← hpi, Function.update_eq_self]
      simp [μ1, aCut, hpi, hge]
  have hd_01 : ∀ y, pderiv idx0 μ1 y - pderiv idx1 μ0 y = Ω y idx0 idx1 := by
    intro y
    have hd1 : pderiv idx0 μ1 y = Ω y idx0 idx1 - (Real.sin (y idx0) / 2) * gPi y := by
      have hgPi_0 : pderiv idx0 gPi y = 0 := by
        have : (fun s ↦ gPi (Function.update y idx0 s)) = fun _ ↦ gPi y :=
          funext fun _ ↦ by simp [gPi]
        simp [pderiv, this]
      have ha_0 : pderiv idx0 (fun z ↦ aCut (z idx0)) y = Real.sin (y idx0) / 2 := by
        have : (fun s ↦ aCut (Function.update y idx0 s idx0)) = aCut := funext fun _ ↦ by simp
        simpa [pderiv, this] using (haCut_d (y idx0)).deriv
      dsimp only [μ1]
      have haC0 : ContDiff ℝ smoothTop (fun z : Fin (2 * n) → ℝ ↦ aCut (z idx0)) :=
        haCut_s.comp (contDiff_apply ℝ ℝ idx0)
      rw [pderiv_sub idx0 hg_s (haC0.mul hgPi_s) y, pderiv_mul idx0 haC0 hgPi_s y,
        hg_d0 y, ha_0, hgPi_0]; ring
    have hd0 : pderiv idx1 μ0 y = -(Real.sin (y idx0) / 2) * gPi y := by
      have heq : (fun s ↦ μ0 (Function.update y idx1 s)) =
          fun s ↦ -(Real.sin (y idx0) / 2) * h (Function.update y idx1 s) :=
        funext fun _ ↦ by simp [μ0, Function.update_of_ne h10.symm]
      simp only [pderiv, heq]; rw [deriv_const_mul_field, ← hh_d1 y]; rfl
    linarith
  let μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ := fun a y ↦
    if a.1 = 0 then μ0 y
    else if a.1 = 1 then μ1 y
    else ∫ s in (0 : ℝ)..(y idx0),
      (Ω (Function.update y idx0 s) idx0 a + pderiv a μ0 (Function.update y idx0 s))
  have hμ_0 : μ idx0 = μ0 := funext fun _ ↦ by simp [μ, idx0]
  have hμ_1 : μ idx1 = μ1 := funext fun _ ↦ by simp [μ, idx1]
  have hμ_s : ∀ a, ContDiff ℝ smoothTop (μ a) := by
    intro a
    by_cases ha0 : a.1 = 0
    · have : a = idx0 := Fin.ext ha0; subst this; rw [hμ_0]; exact hμ0_s
    · by_cases ha1 : a.1 = 1
      · have : a = idx1 := Fin.ext ha1; subst this; rw [hμ_1]; exact hμ1_s
      · have : μ a = fun y ↦ ∫ s in (0 : ℝ)..(y idx0),
            (Ω (Function.update y idx0 s) idx0 a + pderiv a μ0 (Function.update y idx0 s)) :=
          funext fun _ ↦ by dsimp only [μ]; rw [if_neg ha0, if_neg ha1]
        rw [this]
        exact contDiff_var_intervalIntegral
          (((hΩ_s idx0 a).add (contDiff_pderiv a hμ0_s)).comp
            (contDiff_update_fun idx0 contDiff_fst contDiff_snd))
          (contDiff_apply ℝ ℝ idx0)
  have hμ_per : ∀ a (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, μ a (Function.update y c (y c + 2 * Real.pi)) = μ a y := by
    intro a c hc y
    by_cases ha0 : a.1 = 0
    · simp [μ, ha0, hμ0_per c hc y]
    · by_cases ha1 : a.1 = 1
      · simp [μ, ha1, hμ1_per c hc y]
      · have hc0 : c ≠ idx0 := fun h ↦ by subst h; dsimp [idx0] at hc; omega
        simp only [μ, ha0, ha1, ↓reduceIte, Function.update_of_ne hc0.symm]
        refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..(y idx0), k s) (funext fun s ↦ ?_)
        rw [Function.update_comm hc0]
        have h1 := hΩ_per idx0 a c hc (Function.update y idx0 s)
        have h2 := pderiv_periodic a c (hμ0_per c hc) (Function.update y idx0 s)
        simp only [Function.update_of_ne hc0] at h1 h2; rw [h1, h2]
  have hd_0a : ∀ (a : Fin (2 * n)), 2 ≤ a.1 →
      ∀ y, pderiv idx0 (μ a) y - pderiv a (μ idx0) y = Ω y idx0 a := by
    intro a ha y
    have ha0 : a.1 ≠ 0 := by omega
    have ha1 : a.1 ≠ 1 := by omega
    have heq : (fun s ↦ μ a (Function.update y idx0 s)) = fun s ↦ ∫ τ in (0 : ℝ)..s,
        (Ω (Function.update y idx0 τ) idx0 a + pderiv a μ0 (Function.update y idx0 τ)) :=
      funext fun _ ↦ by dsimp only [μ]; rw [if_neg ha0, if_neg ha1]; simp
    have hcont : Continuous (fun τ ↦
        Ω (Function.update y idx0 τ) idx0 a + pderiv a μ0 (Function.update y idx0 τ)) :=
      (((hΩ_s idx0 a).add (contDiff_pderiv a hμ0_s)).comp
        (contDiff_update_fun idx0 contDiff_const contDiff_id)).continuous
    have hd : pderiv idx0 (μ a) y = Ω y idx0 a + pderiv a μ0 y := by
      simpa only [pderiv, heq, Function.update_eq_self] using
        (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (y idx0))
          (hcont.stronglyMeasurableAtFilter volume (𝓝 (y idx0))) hcont.continuousAt).deriv
    rw [hd, hμ_0]; ring
  have hd_1a : ∀ (a : Fin (2 * n)), 2 ≤ a.1 →
      ∀ y, pderiv idx1 (μ a) y - pderiv a (μ idx1) y = Ω y idx1 a := by
    intro a ha y
    have ha0 : a.1 ≠ 0 := by omega
    have ha1 : a.1 ≠ 1 := by omega
    have han0 : a ≠ idx0 := fun h ↦ ha0 (congrArg Fin.val h)
    let K : (Fin (2 * n) → ℝ) → ℝ := fun z ↦ Ω z idx0 a + pderiv a μ0 z
    have hK_s : ContDiff ℝ smoothTop K := (hΩ_s idx0 a).add (contDiff_pderiv a hμ0_s)
    have heq : (fun r ↦ μ a (Function.update y idx1 r)) =
        fun r ↦ ∫ s in (0 : ℝ)..(y idx0), K (Function.update (Function.update y idx0 s) idx1 r) :=
      funext fun r ↦ by
        simp only [μ, ha0, ha1, ↓reduceIte, Function.update_of_ne h10.symm]
        refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..(y idx0), k s) (funext fun s ↦ ?_)
        rw [Function.update_comm h10]
    have hKs2 : ContDiff ℝ smoothTop (fun p : ℝ × ℝ ↦
        K (Function.update (Function.update y idx0 p.2) idx1 p.1)) :=
      hK_s.comp (contDiff_update_fun idx1
        (contDiff_update_fun idx0 contDiff_const contDiff_snd) contDiff_fst)
    have hdiff : pderiv idx1 (μ a) y =
        ∫ s in (0 : ℝ)..(y idx0), pderiv idx1 K (Function.update y idx0 s) := by
      have hd := (hasDerivAt_param_intervalIntegral (f := fun r s ↦
        K (Function.update (Function.update y idx0 s) idx1 r)) hKs2 0 (y idx0) (y idx1)).deriv
      simp only [pderiv, heq]; rw [hd]
      refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..(y idx0), k s) (funext fun s ↦ ?_)
      simp [Function.update_of_ne h10]
    let G : (Fin (2 * n) → ℝ) → ℝ := fun z ↦ Ω z idx1 a + pderiv a μ1 z
    have hG_s : ContDiff ℝ smoothTop G := (hΩ_s idx1 a).add (contDiff_pderiv a hμ1_s)
    have hK_eq_G : ∀ z, pderiv idx1 K z = pderiv idx0 G z := by
      intro z
      have hcl_z := hΩ_cl z idx0 idx1 a
      have hsk : (fun w ↦ Ω w a idx0) = fun w ↦ -Ω w idx0 a := funext fun w ↦ hΩ_skew w idx0 a
      rw [hsk, pderiv_neg] at hcl_z
      have h01_fn : (fun w ↦ Ω w idx0 idx1) = fun w ↦ pderiv idx0 μ1 w - pderiv idx1 μ0 w :=
        funext fun w ↦ (hd_01 w).symm
      have hd01_a : pderiv a (fun w ↦ Ω w idx0 idx1) z =
          pderiv idx0 (pderiv a μ1) z - pderiv idx1 (pderiv a μ0) z := by
        rw [h01_fn, pderiv_sub a (contDiff_pderiv idx0 hμ1_s) (contDiff_pderiv idx1 hμ0_s) z,
          pderiv_comm a idx0 hμ1_s z, pderiv_comm a idx1 hμ0_s z]
      dsimp only [K, G]
      rw [pderiv_add idx1 (hΩ_s idx0 a) (contDiff_pderiv a hμ0_s) z,
        pderiv_add idx0 (hΩ_s idx1 a) (contDiff_pderiv a hμ1_s) z]
      linarith
    have hGs1 : ContDiff ℝ smoothTop (fun s ↦ G (Function.update y idx0 s)) :=
      hG_s.comp (contDiff_update_fun idx0 contDiff_const contDiff_id)
    have hgd : ∀ s, pderiv idx0 G (Function.update y idx0 s) =
        deriv (fun τ ↦ G (Function.update y idx0 τ)) s := fun _ ↦ by simp [pderiv]
    simp_rw [hK_eq_G, hgd] at hdiff
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hGs1.differentiable smoothTop_ne_zero s).hasDerivAt)
      ((contDiff_deriv_top hGs1).continuous.intervalIntegrable _ _),
      Function.update_eq_self] at hdiff
    have hG0 : G (Function.update y idx0 0) = 0 := by
      have h1 : Ω (Function.update y idx0 0) idx1 a = 0 :=
        (hΩ_pole _ (Or.inl (Function.update_self idx0 0 y)) a).1
      have h2 : pderiv a μ1 (Function.update y idx0 0) = 0 := by
        have hzero : (fun s ↦ μ1 (Function.update (Function.update y idx0 0) a s)) =
            fun _ ↦ 0 := funext fun _ ↦
          hμ1_pole _ (Or.inl (by simp [Function.update_of_ne han0.symm]))
        simp [pderiv, hzero]
      simp [G, h1, h2]
    rw [hG0, sub_zero] at hdiff
    rw [hdiff, hμ_1]; dsimp only [G]; ring
  exact ⟨μ, hμ_s, hμ_per, fun y hy ↦ by rw [hμ_1]; exact hμ1_pole y hy,
    fun y ↦ by rw [hμ_0, hμ_1]; exact hd_01 y, hd_0a, hd_1a⟩

private lemma sphereArea_ne_zero_of_periods_zero {n : ℕ} (hn : 2 ≤ n)
    {ω : DiffForm n 2} {α : DiffForm n 1}
    (hlcs : IsLCSPair ω α) (hper : ∀ k : Fin (2 * n - 2), leePeriod α k = 0) :
    sphereArea ω α 0 ≠ 0 := by
  intro harea0
  have harea : ∀ u : Fin (2 * n - 2) → ℝ, sphereArea ω α u = 0 := fun u ↦
    (sphereArea_const_of_periods_zero hlcs hper u).trans harea0
  obtain ⟨hω, hα, hnd, hcl, hdω⟩ := hlcs
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  let idx1 : Fin (2 * n) := ⟨1, by omega⟩
  have h10 : idx1 ≠ idx0 := fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  let tailV : (Fin (2 * n) → ℝ) → Fin (2 * n - 2) → ℝ :=
    fun y k ↦ y ⟨k.1 + 2, by omega⟩
  have htail_s : ContDiff ℝ smoothTop tailV :=
    contDiff_pi.mpr fun k ↦ contDiff_apply ℝ ℝ (⟨k.1 + 2, by omega⟩ : Fin (2 * n))
  let Φ : (Fin (2 * n) → ℝ) → AmbientSpace n :=
    fun y ↦ coverMap n (sphMap (y idx0) (y idx1)) (tailV y)
  have hΦ_s : ContDiff ℝ smoothTop Φ :=
    (contDiff_coverMap n).comp
      ((contDiff_sphMap.comp
        ((contDiff_apply ℝ ℝ idx0).prodMk (contDiff_apply ℝ ℝ idx1))).prodMk htail_s)
  let cvec : (Fin (2 * n) → ℝ) → Fin (2 * n) → AmbientSpace n := fun y a ↦
    if a.1 = 0 then sphVec n (sphDϑ (y idx0) (y idx1))
    else if h : a.1 = 1 then sphVec n (sphDφ (y idx0) (y idx1))
    else torVec n (tailV y) ⟨a.1 - 2, by omega⟩
  have hcvec_s : ∀ a, ContDiff ℝ smoothTop (fun y ↦ cvec y a) := by
    intro a
    by_cases ha0 : a.1 = 0
    · have : (fun y ↦ cvec y a) = fun y ↦ sphVec n (sphDϑ (y idx0) (y idx1)) :=
        funext fun y ↦ by dsimp only [cvec]; rw [if_pos ha0]
      rw [this]
      exact contDiff_sphVec_Dϑ n (contDiff_apply ℝ ℝ idx0) (contDiff_apply ℝ ℝ idx1)
    · by_cases ha1 : a.1 = 1
      · have : (fun y ↦ cvec y a) = fun y ↦ sphVec n (sphDφ (y idx0) (y idx1)) :=
          funext fun y ↦ by dsimp only [cvec]; rw [if_neg ha0, dif_pos ha1]
        rw [this]
        exact contDiff_sphVec_Dφ n (contDiff_apply ℝ ℝ idx0) (contDiff_apply ℝ ℝ idx1)
      · let k : Fin (2 * n - 2) := ⟨a.1 - 2, by omega⟩
        have : (fun y ↦ cvec y a) = fun y ↦ torVec n (tailV y) k :=
          funext fun y ↦ by dsimp only [cvec]; rw [if_neg ha0, dif_neg ha1]
        rw [this]
        refine (contDiff_const (c := (0 : E3))).prodMk (contDiff_pi.mpr fun j ↦ ?_)
        by_cases hjk : j = k
        · rw [hjk]
          change ContDiff ℝ smoothTop
            (fun y : Fin (2 * n) → ℝ ↦
              (Pi.single k (unitCircD (tailV y k)) : Fin (2 * n - 2) → E2) k)
          simp_rw [Pi.single_eq_same]
          exact (contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos).comp
            (contDiff_apply ℝ ℝ (⟨k.1 + 2, by omega⟩ : Fin (2 * n)))
        · change ContDiff ℝ smoothTop
            (fun y : Fin (2 * n) → ℝ ↦
              (Pi.single k (unitCircD (tailV y k)) : Fin (2 * n - 2) → E2) j)
          simp_rw [Pi.single_eq_of_ne hjk]
          exact contDiff_const
  have hcvec_tan : ∀ y a, IsTangent n (Φ y) (cvec y a) := fun y a ↦ by
    by_cases ha0 : a.1 = 0
    · simpa [cvec, ha0, Φ] using isTangent_sphVec (inner_sphMap_Dϑ _ _) (tailV y)
    · by_cases ha1 : a.1 = 1
      · simpa [cvec, ha1, Φ] using isTangent_sphVec (inner_sphMap_Dφ _ _) (tailV y)
      · simpa [cvec, ha0, ha1, Φ] using isTangent_torVec _ (tailV y) ⟨a.1 - 2, by omega⟩
  have htail_upd : ∀ y (a : Fin (2 * n)) (ha : 2 ≤ a.1) s,
      tailV (Function.update y a s) = Function.update (tailV y) ⟨a.1 - 2, by omega⟩ s := by
    intro y a ha s; ext k; dsimp only [tailV]
    by_cases hk : (⟨k.1 + 2, by omega⟩ : Fin (2 * n)) = a
    · have hk' : k = ⟨a.1 - 2, by omega⟩ := by
        have := congrArg Fin.val hk; dsimp at this; exact Fin.ext (by dsimp; omega)
      rw [hk, hk', Function.update_self, Function.update_self]
    · have hk' : k ≠ ⟨a.1 - 2, by omega⟩ := fun h ↦ hk (by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by dsimp; omega))
      rw [Function.update_of_ne hk, Function.update_of_ne hk']
  have hΦ_deriv : ∀ y a, HasDerivAt (fun s ↦ Φ (Function.update y a s)) (cvec y a) (y a) := by
    intro y a
    by_cases ha0 : a.1 = 0
    · have ha : a = idx0 := Fin.ext ha0; subst ha
      have htl : ∀ s, tailV (Function.update y idx0 s) = tailV y := fun s ↦
        funext fun k ↦ Function.update_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega) s y
      have heq : (fun s ↦ Φ (Function.update y idx0 s)) =
          fun s ↦ coverMap n (sphMap s (y idx1)) (tailV y) := funext fun s ↦ by
        simp [Φ, htl s, Function.update_of_ne h10]
      rw [heq]; simpa [cvec, idx0] using
        hasDerivAt_coverMap_sph n (hasDerivAt_sphMap_ϑ (y idx0) (y idx1)) (tailV y)
    · by_cases ha1 : a.1 = 1
      · have ha : a = idx1 := Fin.ext ha1; subst ha
        have htl : ∀ s, tailV (Function.update y idx1 s) = tailV y := fun s ↦
          funext fun k ↦ Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx1] at this; omega) s y
        have heq : (fun s ↦ Φ (Function.update y idx1 s)) =
            fun s ↦ coverMap n (sphMap (y idx0) s) (tailV y) := funext fun s ↦ by
          simp [Φ, htl s, Function.update_of_ne h10.symm]
        rw [heq]; simpa [cvec, idx1] using
          hasDerivAt_coverMap_sph n (hasDerivAt_sphMap_φ (y idx0) (y idx1)) (tailV y)
      · have ha2 : 2 ≤ a.1 := by omega
        let k : Fin (2 * n - 2) := ⟨a.1 - 2, by omega⟩
        have h0a : idx0 ≠ a := fun h ↦ ha0 (congrArg Fin.val h).symm
        have h1a : idx1 ≠ a := fun h ↦ ha1 (congrArg Fin.val h).symm
        have heq : (fun s ↦ Φ (Function.update y a s)) =
            fun s ↦ coverMap n (sphMap (y idx0) (y idx1)) (Function.update (tailV y) k s) :=
          funext fun s ↦ by simp [Φ, Function.update_of_ne h0a, Function.update_of_ne h1a,
            htail_upd y a ha2 s, k]
        have hyk : tailV y k = y a := congrArg y (Fin.ext (by dsimp [k]; omega))
        have hcv : cvec y a = torVec n (tailV y) k := by
          dsimp only [cvec]; rw [if_neg ha0, dif_neg ha1]
        rw [heq, ← hyk, hcv]
        have hd := hasDerivAt_coverMap_tor n (sphMap (y idx0) (y idx1)) (tailV y) k (tailV y k)
        rwa [Function.update_eq_self] at hd
  let Wf : (Fin (2 * n) → ℝ) → ℝ :=
    fun y ↦ Real.exp (-fullPrim α (sphMap (y idx0) (y idx1)) (tailV y))
  have hWf_s : ContDiff ℝ smoothTop Wf :=
    contDiff_exp_neg_fullPrim hα hcl (contDiff_apply ℝ ℝ idx0) (contDiff_apply ℝ ℝ idx1) htail_s
  have hWf_deriv : ∀ y a, pderiv a Wf y = -(α (Φ y) ![cvec y a]) * Wf y := by
    intro y a
    have hfp : HasDerivAt (fun s ↦ fullPrim α
        (sphMap (Function.update y a s idx0) (Function.update y a s idx1))
        (tailV (Function.update y a s))) (α (Φ y) ![cvec y a]) (y a) := by
      by_cases ha0 : a.1 = 0
      · have ha : a = idx0 := Fin.ext ha0; subst ha
        have heq : (fun s ↦ fullPrim α
            (sphMap (Function.update y idx0 s idx0) (Function.update y idx0 s idx1))
            (tailV (Function.update y idx0 s))) =
            fun s ↦ fullPrim α (sphMap s (y idx1)) (tailV y) := funext fun s ↦ by
          have htl : tailV (Function.update y idx0 s) = tailV y := funext fun k ↦
            Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega) s y
          simp [htl, Function.update_of_ne h10]
        rw [heq]; simpa [cvec, idx0, Φ] using hasDerivAt_fullPrim_ϑ hα hcl (y idx0) (y idx1) _
      · by_cases ha1 : a.1 = 1
        · have ha : a = idx1 := Fin.ext ha1; subst ha
          have heq : (fun s ↦ fullPrim α
              (sphMap (Function.update y idx1 s idx0) (Function.update y idx1 s idx1))
              (tailV (Function.update y idx1 s))) =
              fun s ↦ fullPrim α (sphMap (y idx0) s) (tailV y) := funext fun s ↦ by
            have htl : tailV (Function.update y idx1 s) = tailV y := funext fun k ↦
              Function.update_of_ne
                (fun h ↦ by have := congrArg Fin.val h; dsimp [idx1] at this; omega) s y
            simp [htl, Function.update_of_ne h10.symm]
          rw [heq]; simpa [cvec, idx1, Φ] using hasDerivAt_fullPrim_φ hα hcl (y idx0) (y idx1) _
        · have ha2 : 2 ≤ a.1 := by omega
          let k : Fin (2 * n - 2) := ⟨a.1 - 2, by omega⟩
          have h0a : idx0 ≠ a := fun h ↦ ha0 (congrArg Fin.val h).symm
          have h1a : idx1 ≠ a := fun h ↦ ha1 (congrArg Fin.val h).symm
          have heq : (fun s ↦ fullPrim α
              (sphMap (Function.update y a s idx0) (Function.update y a s idx1))
              (tailV (Function.update y a s))) =
              fun s ↦ fullPrim α (sphMap (y idx0) (y idx1)) (Function.update (tailV y) k s) :=
            funext fun s ↦ by simp [Function.update_of_ne h0a, Function.update_of_ne h1a,
              htail_upd y a ha2 s, k]
          have hyk : tailV y k = y a := congrArg y (Fin.ext (by dsimp [k]; omega))
          have hd := hasDerivAt_fullPrim_tor hα hcl (norm_sphMap (y idx0) (y idx1)) (tailV y) k
          rw [hper k, sub_zero, hyk] at hd
          rw [heq]; simpa [cvec, ha0, ha1, k, Φ] using hd
    have he : HasDerivAt (fun s ↦ Wf (Function.update y a s))
        (Wf (Function.update y a (y a)) * -(α (Φ y) ![cvec y a])) (y a) := hfp.neg.exp
    have hd : pderiv a Wf y = Wf (Function.update y a (y a)) * -(α (Φ y) ![cvec y a]) := he.deriv
    rw [hd, Function.update_eq_self, mul_comm]
  let Ω : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun y a b ↦ Wf y * ω (Φ y) ![cvec y a, cvec y b]
  have hΩ_s : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ Ω y a b) := fun a b ↦
    hWf_s.mul (contDiff_form2_eval hω hΦ_s (hcvec_s a) (hcvec_s b))
  have hΩ_skew : ∀ y a b, Ω y b a = -Ω y a b := fun y a b ↦ by
    dsimp only [Ω]; rw [alt2_swap]; ring
  have hΩ_diag : ∀ y a, Ω y a a = 0 := fun y a ↦ by linarith [hΩ_skew y a a]
  have hΩ_per : ∀ a b (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, Ω (Function.update y c (y c + 2 * Real.pi)) a b = Ω y a b := by
    intro a b c hc y
    have hWf_p : Wf (Function.update y c (y c + 2 * Real.pi)) = Wf y := by
      by_cases hc1 : c.1 = 1
      · have hce : c = idx1 := Fin.ext hc1; subst hce
        have htl : tailV (Function.update y idx1 (y idx1 + 2 * Real.pi)) = tailV y :=
          funext fun k ↦ Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx1] at this; omega) _ y
        simp [Wf, htl, Function.update_of_ne h10.symm, sphMap_add_two_pi]
      · have hc2 : 2 ≤ c.1 := by omega
        let k : Fin (2 * n - 2) := ⟨c.1 - 2, by omega⟩
        have h0c : idx0 ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have h1c : idx1 ≠ c := fun h ↦ hc1 (congrArg Fin.val h).symm
        have hyk : y c = tailV y k := congrArg y (Fin.ext (by dsimp [k]; omega))
        simp only [Wf, Function.update_of_ne h0c, Function.update_of_ne h1c,
          htail_upd y c hc2, k, hyk, fullPrim_periodic hα hcl]
    have hΦ_p : Φ (Function.update y c (y c + 2 * Real.pi)) = Φ y := by
      by_cases hc1 : c.1 = 1
      · have hce : c = idx1 := Fin.ext hc1; subst hce
        have htl : tailV (Function.update y idx1 (y idx1 + 2 * Real.pi)) = tailV y :=
          funext fun k ↦ Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx1] at this; omega) _ y
        simp [Φ, htl, Function.update_of_ne h10.symm, sphMap_add_two_pi]
      · have hc2 : 2 ≤ c.1 := by omega
        have h0c : idx0 ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have h1c : idx1 ≠ c := fun h ↦ hc1 (congrArg Fin.val h).symm
        simp only [Φ, Function.update_of_ne h0c, Function.update_of_ne h1c,
          htail_upd y c hc2, coverMap, Prod.mk.injEq, true_and]
        ext j
        by_cases hj : j = ⟨c.1 - 2, by omega⟩
        · subst hj
          have hyk : y c = tailV y ⟨c.1 - 2, by omega⟩ := congrArg y (Fin.ext (by dsimp; omega))
          simp [hyk, unitCirc_add_two_pi]
        · simp [hj]
    have hcv_p : ∀ d, cvec (Function.update y c (y c + 2 * Real.pi)) d = cvec y d := by
      intro d
      by_cases hc1 : c.1 = 1
      · have hce : c = idx1 := Fin.ext hc1; subst hce
        have htl : tailV (Function.update y idx1 (y idx1 + 2 * Real.pi)) = tailV y :=
          funext fun k ↦ Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx1] at this; omega) _ y
        by_cases hd0 : d.1 = 0
        · simp [cvec, hd0, Function.update_of_ne h10.symm, sphDϑ_add_two_pi]
        · by_cases hd1 : d.1 = 1
          · simp [cvec, hd1, Function.update_of_ne h10.symm, sphDφ_add_two_pi]
          · simp [cvec, hd0, hd1, htl]
      · have hc2 : 2 ≤ c.1 := by omega
        have h0c : idx0 ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have h1c : idx1 ≠ c := fun h ↦ hc1 (congrArg Fin.val h).symm
        by_cases hd0 : d.1 = 0
        · simp [cvec, hd0, Function.update_of_ne h0c, Function.update_of_ne h1c]
        · by_cases hd1 : d.1 = 1
          · simp [cvec, hd1, Function.update_of_ne h0c, Function.update_of_ne h1c]
          · simp only [cvec, hd0, hd1, ↓reduceIte, ↓reduceDIte, htail_upd y c hc2, torVec]
            by_cases hdc : (⟨d.1 - 2, by omega⟩ : Fin (2 * n - 2)) = ⟨c.1 - 2, by omega⟩
            · have hyk : y c = tailV y ⟨c.1 - 2, by omega⟩ :=
                congrArg y (Fin.ext (by dsimp; omega))
              rw [hdc]; simp [hyk, unitCircD_add_two_pi]
            · simp [hdc]
    simp only [Ω, hWf_p, hΦ_p, hcv_p]
  have hΩ_pole : ∀ y, (y idx0 = 0 ∨ y idx0 = Real.pi) →
      ∀ c, Ω y idx1 c = 0 ∧ Ω y c idx1 = 0 := by
    intro y hy c
    have hcv1 : cvec y idx1 = 0 := by
      rcases hy with h0 | hpi
      · simp [cvec, idx1, h0, sphDφ_zero, sphVec]
      · simp [cvec, idx1, hpi, sphDφ_pi, sphVec]
    exact ⟨by simp [Ω, hcv1, form2_zero_left], by simp [Ω, hcv1, form2_zero_right]⟩
  have hΩ_cl : ∀ y a b c, pderiv a (fun z ↦ Ω z b c) y + pderiv b (fun z ↦ Ω z c a) y +
      pderiv c (fun z ↦ Ω z a b) y = 0 := by
    intro y a b c
    by_cases hab : a = b
    · subst hab
      have h1 : (fun z ↦ Ω z c a) = fun z ↦ -Ω z a c := funext fun z ↦ hΩ_skew z a c
      have h2 : (fun z ↦ Ω z a a) = fun _ ↦ 0 := funext fun z ↦ hΩ_diag z a
      rw [h1, h2, pderiv_neg]; simp [pderiv]
    · by_cases hbc : b = c
      · subst hbc
        have h1 : (fun z ↦ Ω z a b) = fun z ↦ -Ω z b a := funext fun z ↦ hΩ_skew z b a
        have h2 : (fun z ↦ Ω z b b) = fun _ ↦ 0 := funext fun z ↦ hΩ_diag z b
        rw [h1, h2, pderiv_neg]; simp [pderiv]
      · by_cases hca : c = a
        · subst hca
          have h1 : (fun z ↦ Ω z b c) = fun z ↦ -Ω z c b := funext fun z ↦ hΩ_skew z c b
          have h2 : (fun z ↦ Ω z c c) = fun _ ↦ 0 := funext fun z ↦ hΩ_diag z c
          rw [h1, h2, pderiv_neg]; simp [pderiv]
        · let emb : (Fin 3 → ℝ) → Fin (2 * n) → ℝ := fun t ↦
            Function.update (Function.update (Function.update y a (t 0)) b (t 1)) c (t 2)
          let t0 : Fin 3 → ℝ := ![y a, y b, y c]
          have hemb0 : emb t0 = y := by
            dsimp only [emb, t0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Function.update_eq_self]
          have hemb_0 : ∀ s, emb (Function.update t0 0 s) = Function.update y a s := fun s ↦ by
            ext j; dsimp only [emb, t0]
            by_cases hjc : j = c
            · subst hjc; simp [hca]
            · by_cases hjb : j = b
              · subst hjb; simp [hjc, Ne.symm hab]
              · simp [hjc, hjb]
          have hemb_1 : ∀ s, emb (Function.update t0 1 s) = Function.update y b s := fun s ↦ by
            ext j; dsimp only [emb, t0]
            by_cases hjc : j = c
            · subst hjc; simp [Ne.symm hbc]
            · by_cases hjb : j = b
              · subst hjb; simp [hjc]
              · simp [hjc, hjb]
          have hemb_2 : ∀ s, emb (Function.update t0 2 s) = Function.update y c s := fun s ↦ by
            ext j; dsimp only [emb, t0]
            by_cases hjc : j = c
            · subst hjc; simp
            · simp [hjc]
          have hγ : ContDiff ℝ smoothTop (Φ ∘ emb) :=
            hΦ_s.comp (contDiff_update_fun c (contDiff_update_fun b
              (contDiff_update_fun a (contDiff_const (c := y)) (contDiff_apply ℝ ℝ 0))
              (contDiff_apply ℝ ℝ 1)) (contDiff_apply ℝ ℝ 2))
          have hpb := pullback_extDeriv_two hω hγ t0
          have hd0 : ∀ z, deriv (fun s ↦ (Φ ∘ emb) (Function.update z 0 s)) (z 0) =
              cvec (emb z) a := fun z ↦ by
            have he : (fun s ↦ (Φ ∘ emb) (Function.update z 0 s)) =
                fun s ↦ Φ (Function.update (emb z) a s) := funext fun s ↦ congrArg Φ (by
              ext j; dsimp only [emb]
              by_cases hjc : j = c
              · subst hjc; simp [hca]
              · by_cases hjb : j = b
                · subst hjb; simp [hjc, Ne.symm hab]
                · by_cases hja : j = a
                  · subst hja; simp [hjc, hjb]
                  · simp [hjc, hjb, hja])
            have hza : emb z a = z 0 := by simp [emb, Ne.symm hca, hab]
            rw [he, ← hza]; exact (hΦ_deriv (emb z) a).deriv
          have hd1 : ∀ z, deriv (fun s ↦ (Φ ∘ emb) (Function.update z 1 s)) (z 1) =
              cvec (emb z) b := fun z ↦ by
            have he : (fun s ↦ (Φ ∘ emb) (Function.update z 1 s)) =
                fun s ↦ Φ (Function.update (emb z) b s) := funext fun s ↦ congrArg Φ (by
              ext j; dsimp only [emb]
              by_cases hjc : j = c
              · subst hjc; simp [Ne.symm hbc]
              · by_cases hjb : j = b
                · subst hjb; simp [hjc]
                · simp [hjc, hjb])
            have hzb : emb z b = z 1 := by simp [emb, hbc]
            rw [he, ← hzb]; exact (hΦ_deriv (emb z) b).deriv
          have hd2 : ∀ z, deriv (fun s ↦ (Φ ∘ emb) (Function.update z 2 s)) (z 2) =
              cvec (emb z) c := fun z ↦ by
            have he : (fun s ↦ (Φ ∘ emb) (Function.update z 2 s)) =
                fun s ↦ Φ (Function.update (emb z) c s) := funext fun s ↦ congrArg Φ (by
              ext j; dsimp only [emb]
              by_cases hjc : j = c
              · subst hjc; simp
              · simp [hjc])
            have hzc : emb z c = z 2 := by simp [emb]
            rw [he, ← hzc]; exact (hΦ_deriv (emb z) c).deriv
          simp only [hd0, hd1, hd2] at hpb
          simp only [Function.comp_apply, hemb_0, hemb_1, hemb_2, hemb0] at hpb
          change pderiv a (fun z ↦ ω (Φ z) ![cvec z b, cvec z c]) y -
            pderiv b (fun z ↦ ω (Φ z) ![cvec z a, cvec z c]) y +
            pderiv c (fun z ↦ ω (Φ z) ![cvec z a, cvec z b]) y =
            extDeriv ω (Φ y) ![cvec y a, cvec y b, cvec y c] at hpb
          have hswap_ac : (fun z ↦ ω (Φ z) ![cvec z c, cvec z a]) =
              fun z ↦ -ω (Φ z) ![cvec z a, cvec z c] := funext fun z ↦ alt2_swap _ _ _
          have hlcs_y := hdω (Φ y) (coverMap_mem (norm_sphMap _ _) (tailV y))
            ![cvec y a, cvec y b, cvec y c] fun i ↦ by
              fin_cases i
              · exact hcvec_tan y a
              · exact hcvec_tan y b
              · exact hcvec_tan y c
          simp only [wedgeOneTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hlcs_y
          have hf_s : ∀ p q, ContDiff ℝ smoothTop (fun z ↦ ω (Φ z) ![cvec z p, cvec z q]) :=
            fun p q ↦ contDiff_form2_eval hω hΦ_s (hcvec_s p) (hcvec_s q)
          dsimp only [Ω]
          rw [pderiv_mul a hWf_s (hf_s b c) y, pderiv_mul b hWf_s (hf_s c a) y,
            pderiv_mul c hWf_s (hf_s a b) y, hWf_deriv y a, hWf_deriv y b, hWf_deriv y c,
            hswap_ac, pderiv_neg, alt2_swap (ω (Φ y)) (cvec y a) (cvec y c)]
          linarith [congrArg (fun t ↦ Wf y * t) (hpb.trans hlcs_y)]
  have hex_μ : ∃ (μ : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℝ),
      (∀ a, ContDiff ℝ smoothTop (μ a)) ∧
      (∀ a (c : Fin (2 * n)), 1 ≤ c.1 →
        ∀ y, μ a (Function.update y c (y c + 2 * Real.pi)) = μ a y) ∧
      (∀ y, (y idx0 = 0 ∨ y idx0 = Real.pi) → μ idx1 y = 0) ∧
      (∀ y, pderiv idx0 (μ idx1) y - pderiv idx1 (μ idx0) y = Ω y idx0 idx1) ∧
      (∀ (a : Fin (2 * n)), 2 ≤ a.1 →
        ∀ y, pderiv idx0 (μ a) y - pderiv a (μ idx0) y = Ω y idx0 a) ∧
      (∀ (a : Fin (2 * n)), 2 ≤ a.1 →
        ∀ y, pderiv idx1 (μ a) y - pderiv a (μ idx1) y = Ω y idx1 a) :=
    exists_kunneth_prim hn hΩ_s hΩ_skew hΩ_per hΩ_pole hΩ_cl fun y ↦ by
      have heq_sa : (∫ s in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Ω (Function.update (Function.update y idx0 s) idx1 φ) idx0 idx1) =
          sphereArea ω α (tailV y) := by
        refine congrArg (fun k : ℝ → ℝ ↦ ∫ s in (0 : ℝ)..Real.pi, k s) (funext fun s ↦
          congrArg (fun k : ℝ → ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), k φ) (funext fun φ ↦ ?_))
        have htl : tailV (Function.update (Function.update y idx0 s) idx1 φ) = tailV y :=
          funext fun k ↦ by
            dsimp only [tailV]
            rw [Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp [idx1] at this; omega),
              Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp [idx0] at this; omega)]
        simp [Ω, Wf, Φ, cvec, idx0, idx1, htl]
      rw [heq_sa, harea (tailV y)]
  obtain ⟨μ, hμ_s, hμ_per, hμ1_pole_μ, hd_01_μ, hd_0a, hd_1a⟩ := hex_μ
  let B : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun y a b ↦ Ω y a b - (pderiv a (μ b) y - pderiv b (μ a) y)
  have hB_s : ∀ a b, ContDiff ℝ smoothTop (fun y ↦ B y a b) := fun a b ↦
    (hΩ_s a b).sub ((contDiff_pderiv a (hμ_s b)).sub (contDiff_pderiv b (hμ_s a)))
  have hB_skew : ∀ y a b, B y b a = -B y a b := fun y a b ↦ by
    dsimp only [B]; rw [hΩ_skew y a b]; ring
  have hB_0 : ∀ y c, B y idx0 c = 0 ∧ B y c idx0 = 0 := by
    intro y c
    suffices h0 : B y idx0 c = 0 by exact ⟨h0, by rw [hB_skew, h0, neg_zero]⟩
    by_cases hc0 : c.1 = 0
    · have : c = idx0 := Fin.ext hc0; subst this; simp [B, hΩ_diag]
    · by_cases hc1 : c.1 = 1
      · have : c = idx1 := Fin.ext hc1; subst this; simp [B, hd_01_μ y]
      · simp [B, hd_0a c (by omega) y]
  have hB_1 : ∀ y c, B y idx1 c = 0 ∧ B y c idx1 = 0 := by
    intro y c
    suffices h1 : B y idx1 c = 0 by exact ⟨h1, by rw [hB_skew, h1, neg_zero]⟩
    by_cases hc0 : c.1 = 0
    · have : c = idx0 := Fin.ext hc0; subst this; exact (hB_0 y idx1).2
    · by_cases hc1 : c.1 = 1
      · have : c = idx1 := Fin.ext hc1; subst this; simp [B, hΩ_diag]
      · simp [B, hd_1a c (by omega) y]
  have hB_per : ∀ a b (c : Fin (2 * n)), 1 ≤ c.1 →
      ∀ y, B (Function.update y c (y c + 2 * Real.pi)) a b = B y a b := fun a b c hc y ↦ by
    simp only [B, hΩ_per a b c hc y, pderiv_periodic a c (hμ_per b c hc) y,
      pderiv_periodic b c (hμ_per a c hc) y]
  let lo : Fin (2 * n) → ℝ := fun _ ↦ 0
  let hi : Fin (2 * n) → ℝ := fun a ↦ if a.1 = 0 then Real.pi else 2 * Real.pi
  let H := pfDivField n Ω B μ
  have hH_s : ∀ a, ContDiff ℝ smoothTop (H a) := contDiff_pfDivField hΩ_s hB_s hμ_s
  have hH_pole : ∀ y, (y idx0 = 0 ∨ y idx0 = Real.pi) → H idx0 y = 0 := by
    intro y hy
    dsimp only [H, pfDivField]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_)
    have hσr : σ (evenI r) = idx0 := (Finset.mem_filter.mp hσ).2
    refine mul_eq_zero_of_right _ ?_
    rcases eq_evenI_or_oddI (σ.symm idx1) with ⟨i, hi_eq⟩ | ⟨i, hi_eq⟩
    · have hσi : σ (evenI i) = idx1 := by rw [← hi_eq, Equiv.apply_symm_apply]
      have hir : i ≠ r := fun h ↦ h10 (hσi.symm.trans (h ▸ hσr))
      rcases lt_or_gt_of_ne (fun h ↦ hir (Fin.ext h)) with hlt | hgt
      · refine mul_eq_zero_of_right _ (mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) ?_) _)
        rw [hσi]; exact (hB_1 y _).1
      · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) ?_))
        rw [hσi]; exact (hΩ_pole y hy _).1
    · have hσi : σ (oddI i) = idx1 := by rw [← hi_eq, Equiv.apply_symm_apply]
      by_cases hir : i = r
      · subst hir; refine mul_eq_zero_of_left ?_ _
        rw [hσi]; exact hμ1_pole_μ y hy
      · rcases lt_or_gt_of_ne (fun h ↦ hir (Fin.ext h)) with hlt | hgt
        · refine mul_eq_zero_of_right _ (mul_eq_zero_of_left
            (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) ?_) _)
          rw [hσi]; exact (hB_1 y _).2
        · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) ?_))
          rw [hσi]; exact (hΩ_pole y hy _).2
  have hH_bd : ∀ a y, H a (Function.update y a (hi a)) = H a (Function.update y a (lo a)) := by
    intro a y
    by_cases ha0 : a.1 = 0
    · have ha : a = idx0 := Fin.ext ha0; subst ha
      rw [hH_pole _ (Or.inr (by simp [hi, idx0])), hH_pole _ (Or.inl (by simp [lo]))]
    · have ha1 : 1 ≤ a.1 := by omega
      have hhi : hi a = 2 * Real.pi := by simp [hi, ha0]
      have hlo : lo a = 0 := rfl
      rw [hhi, hlo]
      let y0 := Function.update y a 0
      have hper_H : H a (Function.update y0 a (y0 a + 2 * Real.pi)) = H a y0 := by
        simp only [H, pfDivField, hμ_per _ a ha1 y0, hB_per _ _ a ha1 y0, hΩ_per _ _ a ha1 y0]
      simpa [y0] using hper_H
  have hdiv : (fun y ↦ pfSum n (Ω y)) = fun y ↦ ∑ a : Fin (2 * n), pderiv a (H a) y :=
    funext fun y ↦ (sum_pderiv_pfDivField (by omega) hΩ_s hμ_s (fun _ _ _ ↦ rfl) hΩ_cl hB_0 y).symm
  have hbox_zero : boxInt (2 * n) lo hi (fun y ↦ pfSum n (Ω y)) = 0 := by
    rw [hdiv, boxInt_sum lo hi Finset.univ (fun a ↦ pderiv a (H a))
      (fun a _ ↦ (contDiff_pderiv a (hH_s a)).continuous)]
    exact Finset.sum_eq_zero fun a _ ↦ boxInt_pderiv_eq_zero (2 * n) lo hi a (hH_s a) (hH_bd a)
  let uvec : (Fin (2 * n) → ℝ) → Fin (2 * n) → AmbientSpace n := fun y a ↦
    if a.1 = 1 then sphVec n (unitPhiVec (y idx1)) else cvec y a
  have huvec_c : ∀ a, Continuous (fun y ↦ uvec y a) := fun a ↦ by
    by_cases ha1 : a.1 = 1
    · have : (fun y ↦ uvec y a) = fun y ↦ sphVec n (unitPhiVec (y idx1)) :=
        funext fun y ↦ by simp [uvec, ha1]
      rw [this]
      have hus : ContDiff ℝ smoothTop (fun y : Fin (2 * n) → ℝ ↦ sphVec n (unitPhiVec (y idx1))) :=
        (contDiff_sphVec n).comp (contDiff_vec3
          (Real.contDiff_sin.neg.comp (contDiff_apply ℝ ℝ idx1))
          (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ idx1)) contDiff_const)
      exact hus.continuous
    · have : (fun y ↦ uvec y a) = fun y ↦ cvec y a := funext fun y ↦ by simp [uvec, ha1]
      rw [this]; exact (hcvec_s a).continuous
  let Ωhat : (Fin (2 * n) → ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun y a b ↦ Wf y * ω (Φ y) ![uvec y a, uvec y b]
  have hΩhat_skew : ∀ y a b, Ωhat y b a = -Ωhat y a b := fun y a b ↦ by
    dsimp only [Ωhat]; rw [alt2_swap]; ring
  have hpf_fac : ∀ y, pfSum n (Ω y) = Real.sin (y idx0) * pfSum n (Ωhat y) := by
    intro y
    refine pfSum_scale_row_col idx1 (Real.sin (y idx0)) (fun b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hb1 : b.1 ≠ 1 := fun h ↦ hb (Fin.ext h)
      have hsv : cvec y idx1 = Real.sin (y idx0) • uvec y idx1 := by
        simp [cvec, uvec, idx1, sphDφ_eq_sin_smul, sphVec]
      have hbv : cvec y b = uvec y b := by simp [uvec, hb1]
      have hlin1 : ω (Φ y) ![Real.sin (y idx0) • uvec y idx1, uvec y b] =
          Real.sin (y idx0) * ω (Φ y) ![uvec y idx1, uvec y b] :=
        congrArg (fun L : AmbientSpace n →L[ℝ] ℝ ↦ L (uvec y b))
          (map_smul (form2ToBilin n (ω (Φ y))) (Real.sin (y idx0)) (uvec y idx1))
      have hlin2 : ω (Φ y) ![uvec y b, Real.sin (y idx0) • uvec y idx1] =
          Real.sin (y idx0) * ω (Φ y) ![uvec y b, uvec y idx1] :=
        map_smul (form2ToBilin n (ω (Φ y)) (uvec y b)) (Real.sin (y idx0)) (uvec y idx1)
      exact ⟨by dsimp only [Ω, Ωhat]; rw [hsv, hbv, hlin1]; ring,
        by dsimp only [Ω, Ωhat]; rw [hsv, hbv, hlin2]; ring⟩
    · have ha1 : a.1 ≠ 1 := fun h ↦ ha (Fin.ext h)
      have hb1 : b.1 ≠ 1 := fun h ↦ hb (Fin.ext h)
      simp [Ω, Ωhat, uvec, ha1, hb1]
  have huvec_tan : ∀ y a, IsTangent n (Φ y) (uvec y a) := fun y a ↦ by
    by_cases ha1 : a.1 = 1
    · simpa [uvec, ha1, Φ] using isTangent_sphVec (inner_sphMap_unitPhiVec _ _) (tailV y)
    · simpa [uvec, ha1] using hcvec_tan y a
  let ambIn : AmbientSpace n → AmbientSpace n → ℝ := fun x z ↦
    inner ℝ x.1 z.1 + ∑ k : Fin (2 * n - 2), inner ℝ (x.2 k) (z.2 k)
  have huvec_orthonorm : ∀ y a b, ambIn (uvec y a) (uvec y b) = if a = b then 1 else 0 := by
    intro y a b
    dsimp only [ambIn]
    by_cases ha0 : a.1 = 0
    · have ha : a = idx0 := Fin.ext ha0; subst ha
      have hua : uvec y idx0 = sphVec n (sphDϑ (y idx0) (y idx1)) := by simp [uvec, cvec, idx0]
      rw [hua]
      by_cases hb0 : b.1 = 0
      · have hb : b = idx0 := Fin.ext hb0; subst hb; rw [hua]
        simp [sphVec, norm_sphDϑ]
      · have hne : idx0 ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
        by_cases hb1 : b.1 = 1
        · rw [if_neg hne]; simp [uvec, hb1, sphVec, inner_sphDϑ_unitPhiVec]
        · simp [uvec, cvec, hb0, hb1, hne, sphVec, torVec]
    · by_cases ha1 : a.1 = 1
      · have ha : a = idx1 := Fin.ext ha1; subst ha
        have hua : uvec y idx1 = sphVec n (unitPhiVec (y idx1)) := by simp [uvec, idx1]
        rw [hua]
        by_cases hb1 : b.1 = 1
        · have hb : b = idx1 := Fin.ext hb1; subst hb; rw [hua]
          simp [sphVec, norm_unitPhiVec]
        · have hne : idx1 ≠ b := fun h ↦ hb1 (congrArg Fin.val h).symm
          by_cases hb0 : b.1 = 0
          · rw [if_neg hne]; simp [uvec, cvec, hb0, sphVec, real_inner_comm, inner_sphDϑ_unitPhiVec]
          · simp [uvec, cvec, hb0, hb1, hne, sphVec, torVec]
      · let ka : Fin (2 * n - 2) := ⟨a.1 - 2, by omega⟩
        have hua : uvec y a = torVec n (tailV y) ka := by simp [uvec, cvec, ha0, ha1, ka]
        rw [hua]
        by_cases hb0 : b.1 = 0
        · have hne : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
          simp [uvec, cvec, hb0, hne, sphVec, torVec]
        · by_cases hb1 : b.1 = 1
          · have hne : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
            simp [uvec, hb1, hne, sphVec, torVec]
          · let kb : Fin (2 * n - 2) := ⟨b.1 - 2, by omega⟩
            have hub : uvec y b = torVec n (tailV y) kb := by simp [uvec, cvec, hb0, hb1, kb]
            rw [hub]; simp only [torVec, inner_zero_left, zero_add]
            by_cases hab : a = b
            · subst hab
              rw [if_pos rfl, Finset.sum_eq_single ka
                (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
                (fun h ↦ (h (Finset.mem_univ ka)).elim),
                Pi.single_eq_same, real_inner_self_eq_norm_sq, norm_unitCircD, one_pow]
            · have hkab : ka ≠ kb := fun h ↦ hab (by
                have := congrArg Fin.val h; dsimp [ka, kb] at this; exact Fin.ext (by omega))
              simp only [hab, ↓reduceIte]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              by_cases hka : k = ka
              · subst hka; simp [Pi.single_eq_of_ne hkab]
              · simp [Pi.single_eq_of_ne hka]
  have hΩhat_nd : ∀ y (v : Fin (2 * n) → ℝ), v ≠ 0 → (Ωhat y).mulVec v ≠ 0 := by
    intro y v hv hmv
    obtain ⟨a0, ha0⟩ : ∃ a, v a ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    let V : AmbientSpace n := ∑ a, v a • uvec y a
    have hV_tan : IsTangent n (Φ y) V := by
      have hsum_tan : ∀ S : Finset (Fin (2 * n)),
          IsTangent n (Φ y) (∑ a ∈ S, v a • uvec y a) := fun S ↦
        Finset.induction_on S ⟨by simp, fun _ ↦ by simp⟩ fun a S ha ih ↦ by
          rw [Finset.sum_insert ha]
          refine ⟨?_, fun k ↦ ?_⟩
          · rw [Prod.fst_add, Prod.smul_fst, inner_add_right, inner_smul_right,
              (huvec_tan y a).1, ih.1]; ring
          · rw [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, inner_add_right,
              inner_smul_right, (huvec_tan y a).2 k, ih.2 k]; ring
      exact hsum_tan Finset.univ
    have hV_ne : V ≠ 0 := fun h0 ↦ by
      have hamb_sum : ∀ S : Finset (Fin (2 * n)),
          ambIn (uvec y a0) (∑ a ∈ S, v a • uvec y a) =
            ∑ a ∈ S, v a * ambIn (uvec y a0) (uvec y a) := fun S ↦
        Finset.induction_on S (by simp [ambIn]) fun a S ha ih ↦ by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp only [ambIn, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
            Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hin : ambIn (uvec y a0) V = v a0 := by
        dsimp only [V]; rw [hamb_sum Finset.univ]; simp [huvec_orthonorm]
      have hz0 : ambIn (uvec y a0) 0 = 0 := by simp [ambIn]
      rw [h0, hz0] at hin; exact ha0 hin.symm
    obtain ⟨W, hW_tan, hωVW⟩ := hnd (Φ y) (coverMap_mem (norm_sphMap _ _) (tailV y)) V hV_tan hV_ne
    let c : Fin (2 * n) → ℝ := fun b ↦ ambIn (uvec y b) W
    have hW_eq : W = ∑ b : Fin (2 * n), c b • uvec y b := by
      have hfst_sum : ∀ S : Finset (Fin (2 * n)),
          (∑ b ∈ S, c b • uvec y b).1 = ∑ b ∈ S, c b • (uvec y b).1 := fun S ↦
        Finset.induction_on S rfl fun b S hb ih ↦ by
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Prod.fst_add, ih]; rfl
      have hsnd_sum : ∀ (k : Fin (2 * n - 2)) (S : Finset (Fin (2 * n))),
          (∑ b ∈ S, c b • uvec y b).2 k = ∑ b ∈ S, c b • (uvec y b).2 k := fun k S ↦
        Finset.induction_on S rfl fun b S hb ih ↦ by
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Prod.snd_add, Pi.add_apply, ih]; rfl
      apply Prod.ext
      · rw [hfst_sum Finset.univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ idx1⟩)]
        have hrest : (∑ b ∈ (Finset.univ.erase idx0).erase idx1, c b • (uvec y b).1) = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            have hb1 : b.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have hb0 : b.1 ≠ 0 := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
            simp [uvec, cvec, hb0, hb1, torVec]
        rw [hrest, add_zero]
        have hc0 : c idx0 = inner ℝ (sphDϑ (y idx0) (y idx1)) W.1 := by
          simp [c, ambIn, uvec, cvec, idx0, sphVec]
        have hc1 : c idx1 = inner ℝ (unitPhiVec (y idx1)) W.1 := by
          simp [c, ambIn, uvec, idx1, sphVec]
        have hu0 : (uvec y idx0).1 = sphDϑ (y idx0) (y idx1) := by simp [uvec, cvec, idx0, sphVec]
        have hu1 : (uvec y idx1).1 = unitPhiVec (y idx1) := by simp [uvec, idx1, sphVec]
        rw [hc0, hc1, hu0, hu1]
        exact tangent_sph_decomp hW_tan.1
      · ext k : 1
        let bk : Fin (2 * n) := ⟨k.1 + 2, by omega⟩
        rw [hsnd_sum k Finset.univ, Finset.sum_eq_single bk
          (fun b _ hne ↦ by
            by_cases hb0 : b.1 = 0
            · simp [uvec, cvec, hb0, sphVec]
            · by_cases hb1 : b.1 = 1
              · simp [uvec, hb1, sphVec]
              · have hkb : k ≠ ⟨b.1 - 2, by omega⟩ := fun h ↦ hne (by
                  have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by dsimp [bk]; omega))
                simp [uvec, cvec, hb0, hb1, torVec, Pi.single_eq_of_ne hkb])
          (fun h ↦ (h (Finset.mem_univ bk)).elim)]
        have hubk : uvec y bk = torVec n (tailV y) k := by
          have h0 : bk.1 ≠ 0 := by dsimp [bk]; omega
          have h1 : bk.1 ≠ 1 := by dsimp [bk]; omega
          have hk : (⟨bk.1 - 2, by omega⟩ : Fin (2 * n - 2)) = k := Fin.ext (by dsimp [bk]; omega)
          simp [uvec, cvec, h0, h1, hk]
        have hcbk : c bk = inner ℝ (unitCircD (tailV y k)) (W.2 k) := by
          dsimp only [c, ambIn]
          rw [hubk]; simp only [torVec, inner_zero_left, zero_add]
          rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
            (fun h ↦ (h (Finset.mem_univ k)).elim), Pi.single_eq_same]
        rw [hcbk, hubk]; simp only [torVec, Pi.single_eq_same]
        have horth : Real.cos (tailV y k) * W.2 k 0 + Real.sin (tailV y k) * W.2 k 1 = 0 := by
          have hk := hW_tan.2 k
          simp only [Φ, coverMap, inner_vec2, unitCirc, vec2_0, vec2_1] at hk; linarith
        have hin : inner ℝ (unitCircD (tailV y k)) (W.2 k) =
            -Real.sin (tailV y k) * W.2 k 0 + Real.cos (tailV y k) * W.2 k 1 := by
          rw [inner_vec2]; simp [unitCircD, vec2_0, vec2_1]
        have hcs := Real.cos_sq_add_sin_sq (tailV y k)
        refine vec2_ext ?_ ?_
        · change W.2 k 0 = inner ℝ (unitCircD (tailV y k)) (W.2 k) * -Real.sin (tailV y k)
          rw [hin]; linear_combination -W.2 k 0 * hcs + Real.cos (tailV y k) * horth
        · change W.2 k 1 = inner ℝ (unitCircD (tailV y k)) (W.2 k) * Real.cos (tailV y k)
          rw [hin]; linear_combination -W.2 k 1 * hcs + Real.sin (tailV y k) * horth
    have hω_zero : ∀ b : Fin (2 * n), ω (Φ y) ![V, uvec y b] = 0 := by
      intro b
      have hmb : (Ωhat y).mulVec v b = 0 := congrFun hmv b
      have hexp_mv : (Ωhat y).mulVec v b = -Wf y * ω (Φ y) ![V, uvec y b] := by
        have hbil : ω (Φ y) ![V, uvec y b] = ∑ a, v a * ω (Φ y) ![uvec y a, uvec y b] := by
          change form2ToBilin n (ω (Φ y)) (∑ a, v a • uvec y a) (uvec y b) = _
          simp [map_sum, map_smul, form2ToBilin_apply]
        rw [hbil, Finset.mul_sum]
        simp only [Matrix.mulVec, dotProduct, Ωhat]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [alt2_swap (ω (Φ y)) (uvec y b)]; ring
      rw [hexp_mv] at hmb
      exact (mul_eq_zero.mp hmb).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
    have hVW0 : ω (Φ y) ![V, W] = 0 := by
      change form2ToBilin n (ω (Φ y)) V W = 0
      rw [hW_eq, map_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [map_smul, smul_eq_mul, form2ToBilin_apply, hω_zero b, mul_zero]
    exact hωVW hVW0
  let P : (Fin (2 * n) → ℝ) → ℝ := fun y ↦ pfSum n (Ωhat y)
  have hP_c : Continuous P := by
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ hWf_s.continuous.mul ?_)
    exact continuous_form2_eval_gen hω.continuous hΦ_s.continuous (huvec_c _) (huvec_c _)
  have hP_ne : ∀ y, P y ≠ 0 := fun y ↦
    pfSum_ne_zero_of_skew_nondeg (hΩhat_skew y) (hΩhat_nd y)
  have hpf_c : Continuous (fun y ↦ pfSum n (Ω y)) :=
    ((Real.continuous_sin.comp (continuous_apply idx0)).mul hP_c).congr fun y ↦ (hpf_fac y).symm
  have hlo_lt_hi : ∀ a, lo a < hi a := fun a ↦ by
    dsimp only [lo, hi]; split_ifs <;> linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne (hP_ne 0) with hneg | hpos
  · have hP_all : ∀ y, P y < 0 := fun y ↦ by
      by_contra hge; push Not at hge
      let q : ℝ → ℝ := fun t ↦ P (t • y)
      have hqc : ContinuousOn q (Icc 0 1) :=
        (hP_c.comp (continuous_id.smul continuous_const)).continuousOn
      have hmem : (0 : ℝ) ∈ Icc (q 0) (q 1) :=
        ⟨by simpa [q] using hneg.le, by simpa [q] using hge⟩
      obtain ⟨t, _, hqt⟩ := intermediate_value_Icc zero_le_one hqc hmem
      exact hP_ne (t • y) hqt
    have hpos_box : 0 < boxInt (2 * n) lo hi (fun y ↦ -pfSum n (Ω y)) := by
      refine boxInt_pos (2 * n) hlo_lt_hi hpf_c.neg fun y hy ↦ ?_
      have h0 := hy idx0; simp only [lo, hi, idx0, ↓reduceIte] at h0
      have hsin := Real.sin_pos_of_pos_of_lt_pi h0.1 h0.2
      rw [hpf_fac y]; nlinarith [hP_all y]
    rw [boxInt_neg, hbox_zero, neg_zero] at hpos_box
    exact lt_irrefl 0 hpos_box
  · have hP_all : ∀ y, 0 < P y := fun y ↦ by
      by_contra hle; push Not at hle
      let q : ℝ → ℝ := fun t ↦ P (t • y)
      have hqc : ContinuousOn q (Icc 0 1) :=
        (hP_c.comp (continuous_id.smul continuous_const)).continuousOn
      have hmem : (0 : ℝ) ∈ Icc (q 1) (q 0) :=
        ⟨by simpa [q] using hle, by simpa [q] using hpos.le⟩
      obtain ⟨t, _, hqt⟩ := intermediate_value_Icc' zero_le_one hqc hmem
      exact hP_ne (t • y) hqt
    have hpos_box : 0 < boxInt (2 * n) lo hi (fun y ↦ pfSum n (Ω y)) := by
      refine boxInt_pos (2 * n) hlo_lt_hi hpf_c fun y hy ↦ ?_
      have h0 := hy idx0; simp only [lo, hi, idx0, ↓reduceIte] at h0
      rw [hpf_fac y]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0.1 h0.2) (hP_all y)
    rw [hbox_zero] at hpos_box
    exact lt_irrefl 0 hpos_box

/-! ### Section 6: Continuity in `t`, clopenness of vanishing periods, and disproof -/

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hbounds := abs_le.mp hx
  by_cases hnn : 0 ≤ x
  · have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hnn
    have hpos : 0 < 1 - x := by linarith
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [Real.exp_neg] at hneg
      have := inv_anti₀ hpos hneg
      rwa [inv_inv] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge), abs_of_nonneg hnn]
    have hfrac : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      have h1 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]; ring
      rw [h1, div_le_iff₀ hpos]; nlinarith
    linarith
  · push Not at hnn
    have hexp_lt : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hnn.le
    have hlow : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_lt), abs_of_neg hnn]
    linarith

private lemma sphereArea_zero_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    {ω : ℝ → DiffForm n 2} {α : ℝ → DiffForm n 1}
    (hdef : IsContinuousLCSDeformation n r ω α) :
    0 < sphereArea (ω 0) (α 0) 0 := by
  have hlcs0 := hdef.1 0 ⟨le_rfl, zero_le_one⟩
  have hval : ∀ ϑ φ,
      ω 0 (coverMap n (sphMap ϑ φ) 0) ![sphVec n (sphDϑ ϑ φ), sphVec n (sphDφ ϑ φ)] =
        (r ^ 2 / 4) * Real.sin ϑ := fun ϑ φ ↦ by
    rw [hdef.2.1 _ (coverMap_mem (norm_sphMap ϑ φ) 0) _ _
      (isTangent_sphVec (inner_sphMap_Dϑ ϑ φ) 0)
      (isTangent_sphVec (inner_sphMap_Dφ ϑ φ) 0)]
    simp [stdProductSymplecticVal, coverMap, sphVec, circleAngleVal, sphereAreaVal_sph]
  dsimp only [sphereArea]
  simp_rw [hval]
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-fullPrim (α 0) (sphMap q.1 q.2) 0) * ((r ^ 2 / 4) * Real.sin q.1)
  have hFs : ContDiff ℝ smoothTop F :=
    ((Real.contDiff_exp.of_le le_top).comp (ContDiff.neg
      ((contDiff_fullPrim_sph hlcs0.2.1 hlcs0.2.2.2.1).comp
        (contDiff_id.prodMk (contDiff_const (c := (0 : Fin (2 * n - 2) → ℝ))))))).mul
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))
  have hinner_c : Continuous (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (ϑ, φ)) :=
    (contDiff_param_intervalIntegral hFs 0 (2 * Real.pi)).continuous
  refine intervalIntegral_pos_of_pos_on Real.pi_pos hinner_c fun ϑ hϑ ↦ ?_
  have hφ_c : Continuous (fun φ ↦ F (ϑ, φ)) :=
    hFs.continuous.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral_pos_of_pos_on Real.two_pi_pos hφ_c fun _ _ ↦ ?_
  exact mul_pos (Real.exp_pos _)
    (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2))

private lemma leePeriod_sub {n : ℕ} {α₁ α₂ : DiffForm n 1}
    (hα₁ : IsSmoothForm α₁) (hα₂ : IsSmoothForm α₂) (k : Fin (2 * n - 2)) :
    leePeriod α₁ k - leePeriod α₂ k = leePeriod (α₁ - α₂) k := by
  have hint : ∀ β : DiffForm n 1, IsSmoothForm β →
      IntervalIntegrable
        (fun s ↦ β (coverMap n northPole (Pi.single k s)) ![torVec n (Pi.single k s) k])
        volume 0 (2 * Real.pi) := fun β hβ ↦ by
    refine (Continuous.clm_apply
      ((form1ToCLM n).continuous.comp (hβ.continuous.comp
        ((contDiff_coverMap n).continuous.comp
          ((continuous_const : Continuous fun _ : ℝ ↦ northPole).prodMk
            (continuous_pi fun l ↦ ?_)))))
      ((continuous_const : Continuous fun _ : ℝ ↦ (0 : E3)).prodMk
        (continuous_pi fun l ↦ ?_))).intervalIntegrable _ _
    · by_cases hlk : l = k
      · subst hlk; exact continuous_id.congr fun s ↦
          (Pi.single_eq_same (M := fun _ : Fin (2 * n - 2) ↦ ℝ) l s).symm
      · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr fun s ↦
          show (0 : ℝ) = (Pi.single k s : Fin (2 * n - 2) → ℝ) l from
            (Pi.single_eq_of_ne (M := fun _ : Fin (2 * n - 2) ↦ ℝ) hlk s).symm
    · by_cases hlk : l = k
      · subst hlk
        exact ((contDiff_vec2 Real.contDiff_sin.neg Real.contDiff_cos :
          ContDiff ℝ smoothTop _).continuous).congr
          fun _ ↦ by simp [unitCircD]
      · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : E2)).congr
          fun _ ↦ by simp [Pi.single_eq_of_ne hlk]
  simp only [leePeriod, ← mul_sub, ← intervalIntegral.integral_sub (hint α₁ hα₁) (hint α₂ hα₂)]
  rfl

private lemma continuousOn_leePeriod {n : ℕ} {r : ℝ}
    {ω : ℝ → DiffForm n 2} {α : ℝ → DiffForm n 1}
    (hdef : IsContinuousLCSDeformation n r ω α) (k : Fin (2 * n - 2)) :
    ContinuousOn (fun t ↦ leePeriod (α t) k) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hbd⟩ := hdef.2.2 t ht (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  rw [leePeriod_sub (hdef.1 s hs).2.1 (hdef.1 t ht).2.1 k]
  have hle : |leePeriod (α s - α t) k| ≤ ε / 2 :=
    abs_leePeriod_le (α s - α t) (fun x hx v hv hvn ↦ ((hbd s hs hst x hx).1 v hv hvn).le) k
  linarith

private lemma continuousOn_sphereArea_zero {n : ℕ} {r : ℝ}
    {ω : ℝ → DiffForm n 2} {α : ℝ → DiffForm n 1}
    (hdef : IsContinuousLCSDeformation n r ω α) :
    ContinuousOn (fun t ↦ sphereArea (ω t) (α t) 0) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hlcst := hdef.1 t ht
  let u0 : Fin (2 * n - 2) → ℝ := 0
  let E : ℝ → ℝ × ℝ → ℝ := fun s q ↦ Real.exp (-fullPrim (α s) (sphMap q.1 q.2) u0)
  let A : ℝ → ℝ × ℝ → ℝ := fun s q ↦
    ω s (coverMap n (sphMap q.1 q.2) u0)
      ![sphVec n (sphDϑ q.1 q.2), sphVec n (sphDφ q.1 q.2)]
  have hEs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ smoothTop (E s) := fun s hs ↦
    contDiff_exp_neg_fullPrim (hdef.1 s hs).2.1 (hdef.1 s hs).2.2.2.1
      contDiff_fst contDiff_snd (contDiff_const (c := u0))
  have hAs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ smoothTop (A s) := fun s hs ↦
    contDiff_form2_eval (hdef.1 s hs).1
      ((contDiff_coverMap n).comp (contDiff_sphMap.prodMk (contDiff_const (c := u0))))
      (contDiff_sphVec_Dϑ n contDiff_fst contDiff_snd)
      (contDiff_sphVec_Dφ n contDiff_fst contDiff_snd)
  let K : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)
  have hK_cp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := hK_cp.exists_bound_of_continuousOn (hEs t ht).continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK_cp.exists_bound_of_continuousOn (hAs t ht).continuous.continuousOn
  let M₁ : ℝ := max C₁ 1
  let M₂ : ℝ := max C₂ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hE_le : ∀ q ∈ K, E t q ≤ M₁ := fun q hq ↦ by
    have h1 := hC₁ q hq; rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  have hA_le : ∀ q ∈ K, |A t q| ≤ M₂ := fun q hq ↦ by
    have h1 := hC₂ q hq; rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let L : ℝ := 2 * Real.pi ^ 2 * (2 * M₁ + 16 * M₁ * M₂)
  have hL_pos : 0 < L := by
    have : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.pi_pos; positivity
  let η : ℝ := min (1 / 16) (ε / (2 * L))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  obtain ⟨δ, hδ, hbd⟩ := hdef.2.2 t ht η hη_pos
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hpt : ∀ ϑ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |E s (ϑ, φ) * A s (ϑ, φ) - E t (ϑ, φ) * A t (ϑ, φ)| ≤
        (2 * M₁ + 16 * M₁ * M₂) * η := by
    intro ϑ hϑ φ hφ
    have hqK : (ϑ, φ) ∈ K := ⟨hϑ, hφ⟩
    have hfp_diff : |fullPrim (α t) (sphMap ϑ φ) u0 - fullPrim (α s) (sphMap ϑ φ) u0| ≤
        8 * η := by
      have hsub := fullPrim_sub (α s) (α t) (sphMap ϑ φ) u0 (hdef.1 s hs).2.1 hlcst.2.1
      have htp0 : torusPrim (α s - α t) u0 = 0 := by simp [torusPrim, u0]
      have heq : fullPrim (α s) (sphMap ϑ φ) u0 - fullPrim (α t) (sphMap ϑ φ) u0 =
          spherePrim (α s - α t) (sphMap ϑ φ) u0 := by rw [hsub]; simp [fullPrim, htp0]
      rw [abs_sub_comm, heq]
      exact abs_spherePrim_le (α s - α t) hη_pos.le
        (fun x hx v hv hvn ↦ ((hbd s hs hst x hx).1 v hv hvn).le) (norm_sphMap ϑ φ) u0
    have hη16 : η ≤ 1 / 16 := min_le_left _ _
    let Δ := fullPrim (α t) (sphMap ϑ φ) u0 - fullPrim (α s) (sphMap ϑ φ) u0
    have hΔ_half : |Δ| ≤ 1 / 2 := by linarith
    have hE_diff : |E s (ϑ, φ) - E t (ϑ, φ)| ≤ 16 * M₁ * η := by
      have hfac : E s (ϑ, φ) - E t (ϑ, φ) = E t (ϑ, φ) * (Real.exp Δ - 1) := by
        dsimp only [E, Δ]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc E t (ϑ, φ) * |Real.exp Δ - 1|
          ≤ E t (ϑ, φ) * (2 * |Δ|) :=
            mul_le_mul_of_nonneg_left (abs_exp_sub_one_le hΔ_half) (Real.exp_pos _).le
        _ ≤ M₁ * (2 * (8 * η)) :=
            mul_le_mul (hE_le (ϑ, φ) hqK) (by linarith) (by positivity) hM₁_pos.le
        _ = 16 * M₁ * η := by ring
    have hEs_le : |E s (ϑ, φ)| ≤ 2 * M₁ := by
      have h1 : E s (ϑ, φ) ≤ E t (ϑ, φ) + |E s (ϑ, φ) - E t (ϑ, φ)| := by
        linarith [le_abs_self (E s (ϑ, φ) - E t (ϑ, φ))]
      rw [abs_of_pos (Real.exp_pos _)]
      have hEt := hE_le (ϑ, φ) hqK
      nlinarith
    have hA_diff : |A s (ϑ, φ) - A t (ϑ, φ)| ≤ η :=
      ((hbd s hs hst _ (coverMap_mem (norm_sphMap ϑ φ) u0)).2 _ _
        (isTangent_sphVec (inner_sphMap_Dϑ ϑ φ) u0)
        (isTangent_sphVec (inner_sphMap_Dφ ϑ φ) u0)
        (by rw [norm_sphVec, norm_sphDϑ])
        (by rw [norm_sphVec]; exact norm_sphDφ_le_one ϑ φ)).le
    have hsplit : E s (ϑ, φ) * A s (ϑ, φ) - E t (ϑ, φ) * A t (ϑ, φ) =
        E s (ϑ, φ) * (A s (ϑ, φ) - A t (ϑ, φ)) +
          (E s (ϑ, φ) - E t (ϑ, φ)) * A t (ϑ, φ) := by ring
    rw [hsplit]
    calc |E s (ϑ, φ) * (A s (ϑ, φ) - A t (ϑ, φ)) +
            (E s (ϑ, φ) - E t (ϑ, φ)) * A t (ϑ, φ)|
        ≤ |E s (ϑ, φ)| * |A s (ϑ, φ) - A t (ϑ, φ)| +
            |E s (ϑ, φ) - E t (ϑ, φ)| * |A t (ϑ, φ)| := by
          simpa only [abs_mul] using abs_add_le
            (E s (ϑ, φ) * (A s (ϑ, φ) - A t (ϑ, φ)))
            ((E s (ϑ, φ) - E t (ϑ, φ)) * A t (ϑ, φ))
      _ ≤ (2 * M₁) * η + (16 * M₁ * η) * M₂ :=
          add_le_add
            (mul_le_mul hEs_le hA_diff (abs_nonneg _) (by positivity))
            (mul_le_mul hE_diff (hA_le (ϑ, φ) hqK) (abs_nonneg _) (by positivity))
      _ = (2 * M₁ + 16 * M₁ * M₂) * η := by ring
  let C : ℝ := (2 * M₁ + 16 * M₁ * M₂) * η
  have hfs_c : ContDiff ℝ smoothTop (fun q : ℝ × ℝ ↦ E s q * A s q) := (hEs s hs).mul (hAs s hs)
  have hft_c : ContDiff ℝ smoothTop (fun q : ℝ × ℝ ↦ E t q * A t q) := (hEs t ht).mul (hAs t ht)
  have houter_s : IntervalIntegrable
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), E s (ϑ, φ) * A s (ϑ, φ)) volume 0 Real.pi :=
    (contDiff_param_intervalIntegral hfs_c 0 (2 * Real.pi)).continuous.intervalIntegrable _ _
  have houter_t : IntervalIntegrable
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), E t (ϑ, φ) * A t (ϑ, φ)) volume 0 Real.pi :=
    (contDiff_param_intervalIntegral hft_c 0 (2 * Real.pi)).continuous.intervalIntegrable _ _
  have hdiff_sa : sphereArea (ω s) (α s) 0 - sphereArea (ω t) (α t) 0 =
      ∫ ϑ in (0 : ℝ)..Real.pi,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), E s (ϑ, φ) * A s (ϑ, φ)) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), E t (ϑ, φ) * A t (ϑ, φ))) :=
    (intervalIntegral.integral_sub houter_s houter_t).symm
  have hinner_bd : ∀ ϑ ∈ uIoc (0 : ℝ) Real.pi,
      ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), E s (ϑ, φ) * A s (ϑ, φ)) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi), E t (ϑ, φ) * A t (ϑ, φ))‖ ≤ C * (2 * Real.pi) := by
    intro ϑ hϑ
    have hϑ' : ϑ ∈ Icc (0 : ℝ) Real.pi := by
      rw [uIoc_of_le Real.pi_pos.le] at hϑ; exact Ioc_subset_Icc_self hϑ
    have his : IntervalIntegrable (fun φ ↦ E s (ϑ, φ) * A s (ϑ, φ)) volume 0 (2 * Real.pi) :=
      (hfs_c.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hit : IntervalIntegrable (fun φ ↦ E t (ϑ, φ) * A t (ϑ, φ)) volume 0 (2 * Real.pi) :=
      (hft_c.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub his hit]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := C) fun φ hφ ↦ by
        rw [uIoc_of_le Real.two_pi_pos.le] at hφ
        rw [Real.norm_eq_abs]; exact hpt ϑ hϑ' φ (Ioc_subset_Icc_self hφ)
    simpa [abs_of_pos Real.two_pi_pos] using hb
  have htot := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := Real.pi) (C := C * (2 * Real.pi)) hinner_bd
  rw [← hdiff_sa, Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at htot
  have hCL : C * (2 * Real.pi) * Real.pi = L * η := by dsimp only [C, L]; ring
  have hηL : L * η ≤ ε / 2 := by
    have : η ≤ ε / (2 * L) := min_le_right _ _
    calc L * η ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left this hL_pos.le
      _ = ε / 2 := by field_simp [hL_pos.ne']
  linarith

private lemma all_periods_zero {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {ω : ℝ → DiffForm n 2} {α : ℝ → DiffForm n 1}
    (hdef : IsContinuousLCSDeformation n r ω α) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin (2 * n - 2), leePeriod (α t) k = 0 := by
  let S : Set ℝ := Icc 0 1
  have harea_c := continuousOn_sphereArea_zero hdef
  have hper_c : ∀ k, ContinuousOn (fun t ↦ leePeriod (α t) k) S := continuousOn_leePeriod hdef
  obtain ⟨V₁, hV₁_open, hV₁_eq⟩ := continuousOn_iff'.mp harea_c {y : ℝ | y ≠ 0} isOpen_ne
  have hper_open : ∀ k, ∃ W : Set ℝ, IsOpen W ∧
      (fun t ↦ leePeriod (α t) k) ⁻¹' {y : ℝ | y ≠ 0} ∩ S = W ∩ S :=
    fun k ↦ continuousOn_iff'.mp (hper_c k) {y : ℝ | y ≠ 0} isOpen_ne
  choose W hW_open hW_eq using hper_open
  let V₂ : Set ℝ := ⋃ k : Fin (2 * n - 2), W k
  have hV₂_open : IsOpen V₂ := isOpen_iUnion hW_open
  have hiff : ∀ t ∈ S, (sphereArea (ω t) (α t) 0 ≠ 0) ↔
      (∀ k : Fin (2 * n - 2), leePeriod (α t) k = 0) := fun t ht ↦
    ⟨periods_zero_of_sphereArea_ne_zero (hdef.1 t ht),
     sphereArea_ne_zero_of_periods_zero hn (hdef.1 t ht)⟩
  have hmem1 : ∀ t ∈ S, t ∈ V₁ ↔ ∀ k, leePeriod (α t) k = 0 := fun t ht ↦ by
    have : t ∈ V₁ ↔ sphereArea (ω t) (α t) 0 ≠ 0 := by
      have h := Set.ext_iff.mp hV₁_eq t
      exact ⟨fun hv ↦ (h.mpr ⟨hv, ht⟩).1, fun ha ↦ (h.mp ⟨ha, ht⟩).1⟩
    exact this.trans (hiff t ht)
  have hmem2 : ∀ t ∈ S, t ∈ V₂ ↔ ∃ k, leePeriod (α t) k ≠ 0 := fun t ht ↦ by
    simp only [V₂, Set.mem_iUnion]
    refine exists_congr fun k ↦ ?_
    have h := Set.ext_iff.mp (hW_eq k) t
    exact ⟨fun hv ↦ (h.mpr ⟨hv, ht⟩).1, fun ha ↦ (h.mp ⟨ha, ht⟩).1⟩
  have hcov : S ⊆ V₁ ∪ V₂ := fun t ht ↦ by
    by_cases hall : ∀ k, leePeriod (α t) k = 0
    · exact Or.inl ((hmem1 t ht).mpr hall)
    · push Not at hall; exact Or.inr ((hmem2 t ht).mpr hall)
  have hne1 : (S ∩ V₁).Nonempty := by
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
    exact ⟨0, h0S, (hmem1 0 h0S).mpr
      (periods_zero_of_sphereArea_ne_zero (hdef.1 0 h0S) (sphereArea_zero_pos hr hdef).ne')⟩
  intro t ht k
  by_contra hne
  have hne2 : (S ∩ V₂).Nonempty := ⟨t, ht, (hmem2 t ht).mpr ⟨k, hne⟩⟩
  obtain ⟨x, hxS, hx1, hx2⟩ :=
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) V₁ V₂ hV₁_open hV₂_open hcov hne1 hne2
  obtain ⟨j, hj⟩ := (hmem2 x hxS).mp hx2
  exact hj ((hmem1 x hxS).mp hx1 j)

end Arxiv220809404Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09404.main) := by
  rintro ⟨n, hn, r, hr, ω, α, hdef, t, ht, hnot⟩
  have hlcs := hdef.1 t ht
  exact hnot (Arxiv220809404Proof.isDeRhamExact_of_periods_zero hlcs.2.1 hlcs.2.2.2.1
    (Arxiv220809404Proof.all_periods_zero hn hr hdef t ht))
