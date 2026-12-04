import OMAStatements.S_mo_73019

/-! Kernel, spectral isolation and reconstruction certificate for Tom LaGatta's
spatial covariance question. Proof by @thomasharvey94. -/
open scoped InnerProductSpace ENNReal
open MeasureTheory Real OMA.S_mo_73019
noncomputable section
namespace MercerProof
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem cell_residual {A B : Op E} {q : E} {theta eta : ℝ}
    (unitq : ‖q‖ = 1) (mode : B q = theta • q) (error : ‖A-B‖ ≤ eta) :
    ‖A q - theta • q‖ ≤ eta := by
  rw [← mode]
  calc
    ‖A q-B q‖ = ‖(A-B) q‖ := rfl
    _ ≤ ‖A-B‖*‖q‖ := (A-B).le_opNorm q
    _ ≤ eta := by simpa [unitq] using error

theorem oriented_distance {q f : E} (uq : ‖q‖=1) (uf : ‖f‖=1)
    (pos : 0 ≤ ⟪q,f⟫_ℝ) :
    ‖q-f‖ ≤ 2 * ‖q-⟪q,f⟫_ℝ • f‖ := by
  have habs := abs_real_inner_le_norm q f
  rw [uq,uf,one_mul,abs_of_nonneg pos] at habs
  have h1 := norm_sub_sq_real q f
  have h2 := norm_sub_sq_real q (⟪q,f⟫_ℝ • f)
  rw [uq,uf] at h1
  rw [uq,norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,uf,mul_one,real_inner_smul_right] at h2
  have hprod := mul_nonneg (sub_nonneg.mpr habs) pos
  nlinarith [norm_nonneg (q-f),norm_nonneg (q-⟪q,f⟫_ℝ • f),
    sq_nonneg (‖q-f‖+2*‖q-⟪q,f⟫_ℝ • f‖)]

theorem isolated_mode {A B : Op E} {q f : E} {theta lam eta sep : ℝ}
    (uq : ‖q‖=1) (uf : ‖f‖=1) (orient : 0 ≤ ⟪q,f⟫_ℝ)
    (mode : B q = theta • q) (truth : A f = lam • f)
    (selfAdjoint : ∀ u v, ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ)
    (error : ‖A-B‖ ≤ eta) (hs : 0 < sep)
    (gap : ∀ w, ⟪w,f⟫_ℝ=0 → sep*‖w‖ ≤ ‖A w-theta • w‖) :
    ‖q-f‖ ≤ 2*eta/sep := by
  let c : ℝ := ⟪q,f⟫_ℝ
  let w := q-c • f
  have hf : ⟪f,f⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,uf]; norm_num
  have orth : ⟪w,f⟫_ℝ=0 := by simp [w,c,inner_sub_left,real_inner_smul_left,uf]
  have orthr : ⟪A w-theta • w,f⟫_ℝ=0 := by
    rw [inner_sub_left,selfAdjoint,truth,real_inner_smul_right,real_inner_smul_left,orth]
    ring
  have decomposition : A q-theta • q = (A w-theta • w)+(c*(lam-theta)) • f := by
    dsimp [w]
    rw [map_sub,map_smul,truth,smul_sub,smul_smul,smul_smul]
    module
  have disj : ⟪A w-theta • w,(c*(lam-theta)) • f⟫_ℝ=0 := by
    rw [real_inner_smul_right,orthr,mul_zero]
  have normle : ‖A w-theta • w‖ ≤ ‖A q-theta • q‖ := by
    rw [decomposition]
    have hh := norm_add_sq_real (A w-theta • w) ((c*(lam-theta)) • f)
    rw [disj] at hh
    nlinarith [norm_nonneg (A w-theta • w), norm_nonneg ((A w-theta • w)+(c*(lam-theta)) • f),
      sq_nonneg ‖(c*(lam-theta)) • f‖]
  have bound := (gap w orth).trans (normle.trans (cell_residual uq mode error))
  have dist := oriented_distance uq uf orient
  change ‖q-f‖ ≤ 2*‖w‖ at dist
  apply (le_div_iff₀ hs).2
  nlinarith [mul_le_mul_of_nonneg_right dist hs.le]

theorem smooth_reconstruction {q f : E} (L Lh : E →L[ℝ] ℝ)
    {theta lam eta delta M e : ℝ} (uq : ‖q‖=1) (uf : ‖f‖=1)
    (ht : 0<theta) (hl : 0<lam) (dist : ‖q-f‖ ≤ delta)
    (herr : |lam-theta| ≤ eta) (hM : ‖L‖ ≤ M) (he : ‖Lh-L‖ ≤ e) :
    |Lh q / theta - L f / lam| ≤ (e+M*delta)/theta + M*eta/(theta*lam) := by
  have M0 := (norm_nonneg L).trans hM
  have he1 : |Lh q-L q| ≤ e := by
    have h := (Lh-L).le_opNorm q
    simpa [uq,Real.norm_eq_abs] using h.trans (by simpa [uq] using he)
  have he2 : |L q-L f| ≤ M*delta := by
    have h := L.le_opNorm (q-f)
    rw [map_sub,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul hM dist (norm_nonneg _) M0)
  have he3 : |L f| ≤ M := by
    have h := L.le_opNorm f
    simpa [uf,Real.norm_eq_abs] using h.trans (by simpa [uf] using hM)
  have eqn : Lh q / theta - L f / lam =
      ((Lh q-L q)+(L q-L f))/theta+(L f*(lam-theta))/(theta*lam) := by
    field_simp; ring
  rw [eqn]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_of_pos ht,abs_of_pos (mul_pos ht hl)]
  exact add_le_add (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add he1 he2)) ht.le)
    (div_le_div_of_nonneg_right (mul_le_mul he3 herr (abs_nonneg _) M0) (mul_pos ht hl).le)



/-- Simultaneous bounds on every reconstructed derivative, with a denominator
using only the approximate eigenvalue and the operator error. -/
theorem certificate {I : Type*} (A B : Op E) (L Lh : I → E →L[ℝ] ℝ)
    (q f : E) (theta lam eta sep : ℝ) (M e : I → ℝ)
    (uq : ‖q‖=1) (uf : ‖f‖=1) (orient : 0 ≤ ⟪q,f⟫_ℝ)
    (mode : B q=theta • q) (truth : A f=lam • f)
    (sa : ∀ u v, ⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)
    (opErr : ‖A-B‖ ≤ eta) (hs : 0<sep)
    (gap : ∀ w, ⟪w,f⟫_ℝ=0 → sep*‖w‖ ≤ ‖A w-theta • w‖)
    (evalErr : |lam-theta| ≤ eta) (ht : eta<theta)
    (bounds : ∀ i, ‖L i‖ ≤ M i ∧ ‖Lh i-L i‖ ≤ e i) :
    ‖q-f‖ ≤ 2*eta/sep ∧ ∀ i,
    |Lh i q/theta - L i f/lam| ≤
       (e i+M i*(2*eta/sep))/theta + M i*eta/(theta*(theta-eta)) := by
  have hη := (norm_nonneg (A-B)).trans opErr
  have hθ := lt_of_le_of_lt hη ht
  have hlow : theta-eta ≤ lam := by
    have := (abs_le.mp evalErr).1
    linarith
  have d := isolated_mode uq uf orient mode truth sa opErr hs gap
  refine ⟨d, fun i => ?_⟩
  have basic := smooth_reconstruction (L i) (Lh i) uq uf hθ
    ((sub_pos.mpr ht).trans_le hlow) d evalErr (bounds i).1 (bounds i).2
  apply basic.trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (mul_nonneg ((norm_nonneg _).trans (bounds i).1) hη)
    (mul_pos hθ (sub_pos.mpr ht))
  exact mul_le_mul_of_nonneg_left hlow hθ.le



theorem inner_observe {X : Type*} [MeasurableSpace X] {μ : Measure X} (k v : State μ) :
    ⟪k,v⟫_ℝ = observe k v := by
  simp only [L2.inner_def,observe,Real.inner_apply]

theorem sup_lp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : State μ} {c : ℝ} (hc : 0≤c) (h : ∀ᵐ y ∂μ, |v y|≤c) : ‖v‖≤c := by
  have b := Lp.norm_le_of_ae_bound (f:=v) hc h
  simpa [measureUnivNNReal] using b

theorem row_difference {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (r s : State μ) {c : ℝ} (hc : 0≤c) (h : ∀ᵐ y ∂μ, |r y-s y|≤c) : ‖r-s‖≤c := by
  apply sup_lp hc
  filter_upwards [Lp.coeFn_sub r s,h] with y hsub hy
  simpa only [hsub,Pi.sub_apply] using hy

theorem kernel_distance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (A B : Op (State μ)) (k kh : X → State μ)
    {eta : ℝ} (nonneg : 0≤eta) (bound : ∀ x, ∀ᵐ y ∂μ, |k x y-kh x y|≤eta)
    (hA : ∀ v, ∀ᵐ x ∂μ, A v x = observe (k x) v)
    (hB : ∀ v, ∀ᵐ x ∂μ, B v x = observe (kh x) v) : ‖A-B‖≤eta := by
  apply ContinuousLinearMap.opNorm_le_bound _ nonneg
  intro v
  apply sup_lp (mul_nonneg nonneg (norm_nonneg _))
  change ∀ᵐ x ∂μ, |(A v-B v) x|≤eta*‖v‖
  filter_upwards [Lp.coeFn_sub (A v) (B v),hA v,hB v] with x hab ha hb
  rw [hab,Pi.sub_apply,ha,hb,←inner_observe,←inner_observe,←inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (row_difference _ _ nonneg (bound x)) (norm_nonneg _))


end MercerProof

open MercerProof in
theorem OMA.solution : type_of% @OMA.S_mo_73019.main := by
  intro X inst μ prob A B k kh rows approx q f theta lam eta sep M e nonneg bound hA hB unitq unitf sign mode truth sa hs gap evalErr ht hM he size modulus

  let L (i : Fin 10 × X) := innerSL ℝ (rows i.1 i.2)
  let Lh (i : Fin 10 × X) := innerSL ℝ (approx i.1 i.2)
  have hb (i : Fin 10 × X) : ‖L i‖ ≤ M i.1 ∧ ‖Lh i-L i‖ ≤ e i.1 := by
    dsimp [L,Lh]
    rw [←map_sub,innerSL_apply_norm,innerSL_apply_norm]
    exact ⟨sup_lp (hM _) (size _ _),row_difference _ _ (he _) (modulus _ _)⟩
  obtain ⟨d, cert⟩ := certificate A B L Lh q f theta lam eta sep
    (fun i=>M i.1) (fun i=>e i.1) unitq unitf sign mode truth sa
    (kernel_distance A B k kh nonneg bound hA hB) hs gap evalErr ht hb
  refine ⟨d, fun a x => ?_⟩
  simpa only [L,Lh,innerSL_apply_apply,inner_observe] using cert (a,x)


