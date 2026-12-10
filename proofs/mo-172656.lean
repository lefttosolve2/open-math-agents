import OMAStatements.S_mo_172656

namespace OMA.S_mo_172656.Proof

open Matrix MeasureTheory Set

/-! ### Section 1: Basic metric, matrix, and partial derivative helpers -/

lemma isHermitian_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Aᵀ = A := by
  have h := hA.isHermitian
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun h i) j

lemma det_ne_zero_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A.det ≠ 0 :=
  ne_of_gt hA.det_pos

lemma inv_mul_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (det_ne_zero_of_posDef hA))

lemma mul_inv_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (det_ne_zero_of_posDef hA))

lemma metricInner_symm {n : ℕ} {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {x : Vec n}
    (hpos : (g x).PosDef) (u v : Vec n) :
    metricInner g x u v = metricInner g x v u := by
  have hT : (g x)ᵀ = g x := isHermitian_of_posDef hpos
  unfold metricInner
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hT]

lemma metricInner_add_left {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x u₁ u₂ v : Vec n) :
    metricInner g x (u₁ + u₂) v = metricInner g x u₁ v + metricInner g x u₂ v := by
  simp [metricInner, add_dotProduct]

lemma metricInner_sub_left {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x u₁ u₂ v : Vec n) :
    metricInner g x (u₁ - u₂) v = metricInner g x u₁ v - metricInner g x u₂ v := by
  simp [metricInner, sub_dotProduct]

lemma metricInner_smul_left {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x : Vec n)
    (c : ℝ) (u v : Vec n) :
    metricInner g x (c • u) v = c * metricInner g x u v := by
  simp [metricInner, smul_dotProduct]

lemma metricInner_smul_right {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x : Vec n)
    (c : ℝ) (u v : Vec n) :
    metricInner g x u (c • v) = c * metricInner g x u v := by
  simp [metricInner, mulVec_smul, dotProduct_smul]

lemma metricInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x : Vec n) (u : ι → Vec n) (v : Vec n) :
    metricInner g x (∑ i ∈ s, u i) v = ∑ i ∈ s, metricInner g x (u i) v := by
  simp [metricInner, sum_dotProduct]

lemma fderiv_eq_sum_pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Vec n → F) (x v : Vec n) :
    fderiv ℝ h x v = ∑ i : Fin n, v i • pderiv h i x := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [pderiv, map_sum, map_smul]

lemma fderiv_real_eq_sum_pderiv {n : ℕ} (h : Vec n → ℝ) (x v : Vec n) :
    fderiv ℝ h x v = ∑ i : Fin n, v i * pderiv h i x := by
  simpa [smul_eq_mul] using fderiv_eq_sum_pderiv h x v

lemma pderiv_eq_of_eventuallyEq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h₁ h₂ : Vec n → F} {x : Vec n} (heq : h₁ =ᶠ[nhds x] h₂) (i : Fin n) :
    pderiv h₁ i x = pderiv h₂ i x := by
  simp [pderiv, heq.fderiv_eq]

lemma pderiv_add {n : ℕ} {h₁ h₂ : Vec n → ℝ} {x : Vec n}
    (dh₁ : DifferentiableAt ℝ h₁ x) (dh₂ : DifferentiableAt ℝ h₂ x) (i : Fin n) :
    pderiv (fun y => h₁ y + h₂ y) i x = pderiv h₁ i x + pderiv h₂ i x := by
  have h := (dh₁.hasFDerivAt.fun_add dh₂.hasFDerivAt).fderiv
  simp [pderiv, h]

lemma pderiv_sub {n : ℕ} {h₁ h₂ : Vec n → ℝ} {x : Vec n}
    (dh₁ : DifferentiableAt ℝ h₁ x) (dh₂ : DifferentiableAt ℝ h₂ x) (i : Fin n) :
    pderiv (fun y => h₁ y - h₂ y) i x = pderiv h₁ i x - pderiv h₂ i x := by
  have h := (dh₁.hasFDerivAt.fun_sub dh₂.hasFDerivAt).fderiv
  simp [pderiv, h]

lemma pderiv_neg {n : ℕ} (h : Vec n → ℝ) (x : Vec n) (i : Fin n) :
    pderiv (fun y => -h y) i x = -pderiv h i x := by
  change fderiv ℝ (-h) x (Pi.single i 1) = -fderiv ℝ h x (Pi.single i 1)
  simp [fderiv_neg]

lemma pderiv_mul {n : ℕ} {h₁ h₂ : Vec n → ℝ} {x : Vec n}
    (dh₁ : DifferentiableAt ℝ h₁ x) (dh₂ : DifferentiableAt ℝ h₂ x) (i : Fin n) :
    pderiv (fun y => h₁ y * h₂ y) i x =
      pderiv h₁ i x * h₂ x + h₁ x * pderiv h₂ i x := by
  have h := (dh₁.hasFDerivAt.fun_mul dh₂.hasFDerivAt).fderiv
  simp [pderiv, h]
  ring

lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) {h : ι → Vec n → ℝ} {x : Vec n}
    (dh : ∀ a ∈ s, DifferentiableAt ℝ (h a) x) (i : Fin n) :
    pderiv (fun y => ∑ a ∈ s, h a y) i x = ∑ a ∈ s, pderiv (h a) i x := by
  have h' : HasFDerivAt (fun y => ∑ a ∈ s, h a y)
      (∑ a ∈ s, fderiv ℝ (h a) x) x := by
    simpa using HasFDerivAt.fun_sum (fun a ha => (dh a ha).hasFDerivAt)
  simp [pderiv, h'.fderiv]

lemma pderiv_const {n : ℕ} (c : ℝ) (i : Fin n) (x : Vec n) :
    pderiv (fun _ : Vec n => c) i x = 0 := by
  simp [pderiv]

lemma pderiv_coord {n : ℕ} (k i : Fin n) (x : Vec n) :
    pderiv (fun y : Vec n => y k) i x = if i = k then 1 else 0 := by
  have h : HasFDerivAt (fun y : Vec n => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
  simp [pderiv, h.fderiv, Pi.single_apply, eq_comm]

lemma pderiv_pderiv_comm {n : ℕ} {h : Vec n → ℝ} {x : Vec n}
    (hh : ContDiffAt ℝ 2 h x) (i j : Fin n) :
    pderiv (pderiv h j) i x = pderiv (pderiv h i) j x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hcomp : ∀ k : Fin n,
      fderiv ℝ (pderiv h k) x =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Vec n)).comp
          (fderiv ℝ (fderiv ℝ h) x) := by
    intro k
    let ev : (Vec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Vec n)
    have hc : HasFDerivAt (ev ∘ fderiv ℝ h) (ev.comp (fderiv ℝ (fderiv ℝ h) x)) x :=
      ev.hasFDerivAt.comp x hdf.hasFDerivAt
    exact hc.fderiv
  have hsymm : IsSymmSndFDerivAt ℝ h x := hh.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (pderiv h j) x (Pi.single i 1) = fderiv ℝ (pderiv h i) x (Pi.single j 1)
  rw [hcomp j, hcomp i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma christoffel_symm {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {x : Vec n} (hx : x ∈ U) (k i j : Fin n) :
    christoffel g x k i j = christoffel g x k j i := by
  have heq : (fun y => g y i j) =ᶠ[nhds x] (fun y => g y j i) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hT := isHermitian_of_posDef (hg.2 y hy)
    exact congrFun (congrFun hT j) i
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [pderiv_eq_of_eventuallyEq heq m]
  ring

lemma hessianMatrix_symm {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) {x : Vec n} (hx : x ∈ U) :
    (hessianMatrix g f x)ᵀ = hessianMatrix g f x := by
  have hf2 : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix, Matrix.of_apply]
  rw [pderiv_pderiv_comm hf2 j i]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [christoffel_symm hU hg hx k j i]

lemma hessianOp_selfAdjoint {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) {x : Vec n} (hx : x ∈ U) (u v : Vec n) :
    metricInner g x (hessianOp g f x *ᵥ u) v =
      metricInner g x u (hessianOp g f x *ᵥ v) := by
  have hpos := hg.2 x hx
  have hH := hessianMatrix_symm hU hg hf hx
  have hmul := mul_inv_of_posDef hpos
  have hleft : g x *ᵥ (hessianOp g f x *ᵥ v) = hessianMatrix g f x *ᵥ v := by
    simp only [hessianOp]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have hright : g x *ᵥ (hessianOp g f x *ᵥ u) = hessianMatrix g f x *ᵥ u := by
    simp only [hessianOp]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [metricInner_symm hpos (hessianOp g f x *ᵥ u) v]
  unfold metricInner
  rw [hleft, hright, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hH]

lemma metricInner_eq_zero_of_eigenvectors {n : ℕ} {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    {x : Vec n} (hx : x ∈ U) {u v : Vec n} {α β : ℝ}
    (hu : hessianOp g f x *ᵥ u = α • u) (hv : hessianOp g f x *ᵥ v = β • v)
    (hne : α ≠ β) :
    metricInner g x u v = 0 := by
  have h := hessianOp_selfAdjoint hU hg hf hx u v
  rw [hu, hv, metricInner_smul_left, metricInner_smul_right] at h
  have h0 : (α - β) * metricInner g x u v = 0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-! ### Section 2: `g`-orthonormal eigenbasis and orthogonal splitting -/

section Eigenbasis

variable {n : ℕ}

lemma posDef_sqrt_factor {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ R Rinv : Matrix (Fin n) (Fin n) ℝ,
      Rᵀ = R ∧ Rinvᵀ = Rinv ∧ R * R = A ∧ Rinv * Rinv = A⁻¹ ∧
      R * Rinv = 1 ∧ Rinv * R = 1 := by
  let hH := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hμ : ∀ i, 0 < μ i := fun i => hA.eigenvalues_pos i
  have hU_mul : U * Uᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hstar : star U = Uᵀ := by
      ext i j; simp
    simpa [U, hstar] using h1
  have hUT_mul : Uᵀ * U = 1 := by
    have h1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hstar : star U = Uᵀ := by
      ext i j; simp
    simpa [U, hstar] using h1
  have hspec : U * diagonal μ * Uᵀ = A := by
    have hs := hH.spectral_theorem
    have hstar : star U = Uᵀ := by
      ext i j; simp
    simpa [U, μ, Unitary.conjStarAlgAut_apply, hstar] using hs.symm
  let R := U * diagonal (fun i => Real.sqrt (μ i)) * Uᵀ
  let Rinv := U * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Uᵀ
  have hRT : Rᵀ = R := by
    simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRinvT : Rinvᵀ = Rinv := by
    simp [Rinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRR : R * R = A := by
    calc R * R
        = U * diagonal (fun i => Real.sqrt (μ i)) * (Uᵀ * U) *
            diagonal (fun i => Real.sqrt (μ i)) * Uᵀ := by
          simp [R, Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (μ i)) *
            diagonal (fun i => Real.sqrt (μ i))) * Uᵀ := by
          rw [hUT_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * diagonal μ * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun i => Real.sqrt (μ i) * Real.sqrt (μ i)) = μ := by
            ext i; exact Real.mul_self_sqrt (le_of_lt (hμ i))
          rw [hd]
      _ = A := hspec
  have hRRinv : R * Rinv = 1 := by
    calc R * Rinv
        = U * diagonal (fun i => Real.sqrt (μ i)) * (Uᵀ * U) *
            diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Uᵀ := by
          simp [R, Rinv, Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (μ i)) *
            diagonal (fun i => (Real.sqrt (μ i))⁻¹)) * Uᵀ := by
          rw [hUT_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i => Real.sqrt (μ i) * (Real.sqrt (μ i))⁻¹) = fun _ => (1 : ℝ) := by
            ext i; exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hμ i)))
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hRinvR : Rinv * R = 1 := by
    have h := congrArg Matrix.transpose hRRinv
    rw [Matrix.transpose_mul, hRT, hRinvT, Matrix.transpose_one] at h
    exact h
  have hRinvRinv : Rinv * Rinv = A⁻¹ := by
    have hmul : (Rinv * Rinv) * A = 1 := by
      calc (Rinv * Rinv) * A = (Rinv * Rinv) * (R * R) := by rw [hRR]
        _ = Rinv * (Rinv * R) * R := by simp only [Matrix.mul_assoc]
        _ = Rinv * 1 * R := by rw [hRinvR]
        _ = Rinv * R := by rw [Matrix.mul_one]
        _ = 1 := hRinvR
    calc Rinv * Rinv = (Rinv * Rinv) * (A * A⁻¹) := by rw [mul_inv_of_posDef hA, Matrix.mul_one]
      _ = ((Rinv * Rinv) * A) * A⁻¹ := by rw [← Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hmul, Matrix.one_mul]
  exact ⟨R, Rinv, hRT, hRinvT, hRR, hRinvRinv, hRRinv, hRinvR⟩

lemma metricInner_pos {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {x : Vec n}
    (hpos : (g x).PosDef) {u : Vec n} (hu : u ≠ 0) :
    0 < metricInner g x u u := by
  obtain ⟨R, Rinv, hRT, _, hRR, _, _, hRinvR⟩ := posDef_sqrt_factor hpos
  have hRu : R *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    calc u = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Rinv * R) *ᵥ u := by rw [hRinvR]
      _ = Rinv *ᵥ (R *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hEq : metricInner g x u u = ∑ i : Fin n, (R *ᵥ u) i ^ 2 := by
    unfold metricInner
    rw [← hRR, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← hRT, vecMul_transpose, hRT]
    simp [dotProduct, sq]
  rw [hEq]
  obtain ⟨i, hi⟩ : ∃ i, (R *ᵥ u) i ≠ 0 := by
    by_contra hall
    exact hRu (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma metricInner_self_eq_zero {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {x : Vec n}
    (hpos : (g x).PosDef) {u : Vec n} :
    metricInner g x u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact (ne_of_gt (metricInner_pos hpos hu)) h
  · rintro rfl
    simp [metricInner]

lemma exists_g_orthonormal_eigenbasis {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : Bᵀ = B) :
    ∃ (e : Fin n → Vec n) (ν : Fin n → ℝ),
      (∀ j, (A⁻¹ * B) *ᵥ e j = ν j • e j) ∧
      (∀ i j, dotProduct (e i) (A *ᵥ e j) = if i = j then 1 else 0) ∧
      (∀ v : Vec n, v = ∑ j : Fin n, dotProduct v (A *ᵥ e j) • e j) := by
  obtain ⟨R, Rinv, hRT, hRinvT, hRR, hRinvRinv, hRRinv, hRinvR⟩ := posDef_sqrt_factor hA
  let S : Matrix (Fin n) (Fin n) ℝ := Rinv * B * Rinv
  have hS : S.IsHermitian := by
    change Sᵀ = S
    simp [S, Matrix.transpose_mul, hB, hRinvT, Matrix.mul_assoc]
  let b := hS.eigenvectorBasis
  let ν := hS.eigenvalues
  let e : Fin n → Vec n := fun j => Rinv *ᵥ (b j).ofLp
  have heig : ∀ j, (A⁻¹ * B) *ᵥ e j = ν j • e j := by
    intro j
    have hbj : S *ᵥ (b j).ofLp = ν j • (b j).ofLp := hS.mulVec_eigenvectorBasis j
    calc (A⁻¹ * B) *ᵥ e j
        = (Rinv * Rinv * B * Rinv) *ᵥ (b j).ofLp := by
          simp [e, hRinvRinv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Rinv *ᵥ (S *ᵥ (b j).ofLp) := by
          simp [S, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Rinv *ᵥ (ν j • (b j).ofLp) := by rw [hbj]
      _ = ν j • e j := by rw [Matrix.mulVec_smul]
  have horth : ∀ i j, dotProduct (e i) (A *ᵥ e j) = if i = j then 1 else 0 := by
    intro i j
    have hAe : A *ᵥ e j = R *ᵥ (b j).ofLp := by
      calc A *ᵥ e j = (R * R * Rinv) *ᵥ (b j).ofLp := by
            simp only [e, hRR, Matrix.mulVec_mulVec]
        _ = R *ᵥ (b j).ofLp := by
            rw [Matrix.mul_assoc, hRRinv, Matrix.mul_one]
    rw [hAe]
    calc dotProduct (Rinv *ᵥ (b i).ofLp) (R *ᵥ (b j).ofLp)
        = dotProduct ((b i).ofLp ᵥ* Rinvᵀ) (R *ᵥ (b j).ofLp) := by
          rw [vecMul_transpose]
      _ = dotProduct (b i).ofLp (Rinvᵀ *ᵥ (R *ᵥ (b j).ofLp)) :=
          (dotProduct_mulVec (b i).ofLp Rinvᵀ (R *ᵥ (b j).ofLp)).symm
      _ = dotProduct (b i).ofLp ((b j).ofLp) := by
          rw [hRinvT, Matrix.mulVec_mulVec, hRinvR, Matrix.one_mulVec]
      _ = inner ℝ (b j) (b i) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct]
      _ = if i = j then 1 else 0 := by
          rw [orthonormal_iff_ite.mp b.orthonormal j i]
          by_cases h : i = j <;> simp [h, eq_comm]
  have hexpand : ∀ v : Vec n, v = ∑ j : Fin n, dotProduct v (A *ᵥ e j) • e j := by
    intro v
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (R *ᵥ v)
    have hw : w = ∑ j : Fin n, inner ℝ (b j) w • b j := (b.sum_repr' w).symm
    have hcoeff : ∀ j, inner ℝ (b j) w = dotProduct v (A *ᵥ e j) := by
      intro j
      have hAe : A *ᵥ e j = R *ᵥ (b j).ofLp := by
        calc A *ᵥ e j = (R * R * Rinv) *ᵥ (b j).ofLp := by
              simp only [e, hRR, Matrix.mulVec_mulVec]
          _ = R *ᵥ (b j).ofLp := by
              rw [Matrix.mul_assoc, hRRinv, Matrix.mul_one]
      calc inner ℝ (b j) w
          = dotProduct (R *ᵥ v) (b j).ofLp := by
            simp [w, EuclideanSpace.inner_eq_star_dotProduct]
        _ = dotProduct (v ᵥ* Rᵀ) (b j).ofLp := by
            rw [vecMul_transpose]
        _ = dotProduct v (Rᵀ *ᵥ (b j).ofLp) := by
            rw [dotProduct_mulVec]
        _ = dotProduct v (A *ᵥ e j) := by rw [hRT, hAe]
    have hRv : R *ᵥ v = ∑ j : Fin n, dotProduct v (A *ᵥ e j) • (b j).ofLp := by
      have h1 := congrArg WithLp.ofLp hw
      simpa [w, hcoeff] using h1
    calc v = (Rinv * R) *ᵥ v := by rw [hRinvR, Matrix.one_mulVec]
      _ = Rinv *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = Rinv *ᵥ (∑ j : Fin n, dotProduct v (A *ᵥ e j) • (b j).ofLp) := by rw [hRv]
      _ = ∑ j : Fin n, dotProduct v (A *ᵥ e j) • e j := by
          simp [e, Matrix.mulVec_sum, Matrix.mulVec_smul]
  exact ⟨e, ν, heig, horth, hexpand⟩

lemma subbundleLt_orthog_subbundleGt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    {x : Vec n} (hx : x ∈ U) {u v : Vec n}
    (hu : u ∈ subbundleLt g f lam x) (hv : v ∈ subbundleGt g f lam x) :
    metricInner g x u v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro u₀ ⟨α, hα, hu₀⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro v₀ ⟨β, hβ, hv₀⟩
      exact metricInner_eq_zero_of_eigenvectors hU hg hf hx hu₀ hv₀ (ne_of_lt (hα.trans hβ))
    · simp [metricInner]
    · intro v₁ v₂ _ _ h₁ h₂
      rw [metricInner_symm (hg.2 x hx) u₀ (v₁ + v₂), metricInner_add_left,
        metricInner_symm (hg.2 x hx) v₁ u₀, metricInner_symm (hg.2 x hx) v₂ u₀, h₁, h₂, add_zero]
    · intro c v₁ _ h₁
      rw [metricInner_smul_right, h₁, mul_zero]
  · simp [metricInner]
  · intro u₁ u₂ _ _ h₁ h₂
    rw [metricInner_add_left, h₁, h₂, add_zero]
  · intro c u₁ _ h₁
    rw [metricInner_smul_left, h₁, mul_zero]

lemma subbundleLt_isCompl_subbundleGt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) :
    IsCompl (subbundleLt g f lam x) (subbundleGt g f lam x) := by
  have hpos := hg.2 x hx
  have hH := hessianMatrix_symm hU hg hf hx
  obtain ⟨e, ν, heig, horth, hexpand⟩ := exists_g_orthonormal_eigenbasis hpos hH
  have hν_ne : ∀ j, ν j ≠ lam := by
    intro j hj
    have hej : e j = 0 := hno x hx (e j) (by simpa [hessianOp, hj] using heig j)
    have h1 := horth j j
    simp [hej] at h1
  constructor
  · rw [Submodule.disjoint_def]
    intro u hu1 hu2
    have h0 := subbundleLt_orthog_subbundleGt hU hg hf hx hu1 hu2
    exact (metricInner_self_eq_zero hpos).mp h0
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    classical
    let vLt := ∑ j ∈ Finset.univ.filter (fun j => ν j < lam),
      dotProduct v (g x *ᵥ e j) • e j
    let vGt := ∑ j ∈ Finset.univ.filter (fun j => lam < ν j),
      dotProduct v (g x *ᵥ e j) • e j
    refine ⟨vLt, vGt, ?_, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨ν j, (Finset.mem_filter.mp hj).2, heig j⟩
    · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨ν j, (Finset.mem_filter.mp hj).2, heig j⟩
    · have hpart : vLt + vGt = ∑ j : Fin n, dotProduct v (g x *ᵥ e j) • e j := by
        rw [← Finset.sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_gt_of_ne (hν_ne j)
        · rw [Finset.disjoint_filter]
          intro j _ h1 h2
          exact lt_asymm h1 h2
      rw [hpart, ← hexpand v]

lemma mem_subbundleLt_iff_orthog_gt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) (u : Vec n) :
    u ∈ subbundleLt g f lam x ↔
      ∀ z : Vec n, ∀ β : ℝ, lam < β → hessianOp g f x *ᵥ z = β • z →
        metricInner g x u z = 0 := by
  constructor
  · intro hu z β hβ hz
    exact subbundleLt_orthog_subbundleGt hU hg hf hx hu (Submodule.subset_span ⟨β, hβ, hz⟩)
  · intro horth_gt
    have hc := subbundleLt_isCompl_subbundleGt hU hg hf hno hx
    obtain ⟨u₁, u₂, hu₁, hu₂, hsum⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.2 u
    have hu₂_orth : metricInner g x u u₂ = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu₂
      · rintro z ⟨β, hβ, hz⟩
        exact horth_gt z β hβ hz
      · simp [metricInner]
      · intro z₁ z₂ _ _ h₁ h₂
        rw [metricInner_symm (hg.2 x hx) u (z₁ + z₂), metricInner_add_left,
          metricInner_symm (hg.2 x hx) z₁ u, metricInner_symm (hg.2 x hx) z₂ u, h₁, h₂, add_zero]
      · intro c z₁ _ h₁
        rw [metricInner_smul_right, h₁, mul_zero]
    have hu₁_orth : metricInner g x u₁ u₂ = 0 :=
      subbundleLt_orthog_subbundleGt hU hg hf hx hu₁ hu₂
    have hu₂_self : metricInner g x u₂ u₂ = 0 := by
      have : metricInner g x (u₁ + u₂) u₂ = 0 := by rwa [hsum]
      rw [metricInner_add_left, hu₁_orth, zero_add] at this
      exact this
    have hu₂_zero : u₂ = 0 := (metricInner_self_eq_zero (hg.2 x hx)).mp hu₂_self
    rw [← hsum, hu₂_zero, add_zero]
    exact hu₁

lemma hessianOp_maps_subbundleLt
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    {x : Vec n} {u : Vec n} (hu : u ∈ subbundleLt g f lam x) :
    hessianOp g f x *ᵥ u ∈ subbundleLt g f lam x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro v ⟨α, hα, hv⟩
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, hv⟩)
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro c u₁ _ h₁
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ h₁

end Eigenbasis

/-! ### Section 3: Smoothness of matrix inverse, Christoffel symbols, and Hessian -/

lemma contDiffOn_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) {U : Set (Vec n)}
    {k : WithTop ℕ∞} {h : ι → Vec n → ℝ} (hh : ∀ i ∈ s, ContDiffOn ℝ k (h i) U) :
    ContDiffOn ℝ k (fun x => ∏ i ∈ s, h i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a t hat ih =>
    have hprod : (fun x => ∏ i ∈ insert a t, h i x) = fun x => h a x * ∏ i ∈ t, h i x := by
      ext x; exact Finset.prod_insert hat
    rw [hprod]
    exact (hh a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

lemma contDiffOn_matrix_det {n : ℕ} {U : Set (Vec n)} {k : WithTop ℕ∞}
    {M : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, ContDiffOn ℝ k (fun x => M x i j) U) :
    ContDiffOn ℝ k (fun x => (M x).det) U := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_finset_prod Finset.univ fun i _ => hM (σ i) i

lemma contDiffOn_matrix_inv_entry {n : ℕ} {U : Set (Vec n)} {k : WithTop ℕ∞}
    {M : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, ContDiffOn ℝ k (fun x => M x i j) U)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ k (fun x => (M x)⁻¹ i j) U := by
  have hinv : (fun x => (M x)⁻¹ i j) =
      fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    ext x
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv]
  refine ContDiffOn.mul ((contDiffOn_matrix_det hM).inv hdet) ?_
  have hadj : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x; exact Matrix.adjugate_apply (M x) i j
  rw [hadj]
  refine contDiffOn_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hr]
    exact hM r c

lemma contDiffOn_pderiv {n : ℕ} {U : Set (Vec n)} {h : Vec n → ℝ} {k : ℕ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) h U) (i : Fin n) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (pderiv h i) U := by
  have hf := hh.fderiv_of_isOpen hU (le_refl _)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hf

lemma contDiffOn_gInv {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsRiemannianMetricOn U g) (i j : Fin n) :
    ContDiffOn ℝ 3 (fun x => (g x)⁻¹ i j) U :=
  contDiffOn_matrix_inv_entry hg.1 (fun x hx => det_ne_zero_of_posDef (hg.2 x hx)) i j

lemma contDiffOn_christoffel {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (k i j : Fin n) :
    ContDiffOn ℝ 2 (fun x => christoffel g x k i j) U := by
  unfold christoffel
  refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun m _ => ?_)
  refine ContDiffOn.mul ((contDiffOn_gInv hg k m).of_le (by norm_num)) ?_
  have h1 := contDiffOn_pderiv (k := 2) hU (hg.1 j m) i
  have h2 := contDiffOn_pderiv (k := 2) hU (hg.1 i m) j
  have h3 := contDiffOn_pderiv (k := 2) hU (hg.1 i j) m
  exact (h1.add h2).sub h3

lemma contDiffOn_hessianMatrix {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => hessianMatrix g f x i j) U := by
  simp only [hessianMatrix, Matrix.of_apply]
  have hdf : ∀ k, ContDiffOn ℝ 2 (pderiv f k) U :=
    fun k => contDiffOn_pderiv (k := 2) hU hf k
  have hd2f : ContDiffOn ℝ 1 (pderiv (pderiv f j) i) U :=
    contDiffOn_pderiv (k := 1) hU (hdf j) i
  refine hd2f.sub (ContDiffOn.sum fun k _ => ?_)
  exact ((contDiffOn_christoffel hU hg k i j).of_le (by norm_num)).mul
    ((hdf k).of_le (by norm_num))

lemma contDiffOn_hessianOp {n : ℕ} {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => hessianOp g f x i j) U := by
  simp only [hessianOp, Matrix.mul_apply]
  refine ContDiffOn.sum fun k _ => ?_
  exact ((contDiffOn_gInv hg i k).of_le (by norm_num)).mul
    (contDiffOn_hessianMatrix hU hg hf k j)

/-! ### Section 4: `C¹` spectral projections via the compact-interval integral -/

section SpectralProjection

variable {n : ℕ}

lemma integral_inv_quad_eq {a : ℝ} (ha : a ≠ 0) :
    ∫ s in Set.Icc (0 : ℝ) 1, ((1 - s) ^ 2 * a ^ 2 + s ^ 2)⁻¹ = Real.pi / (2 * |a|) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have ha_ne : |a| ≠ 0 := ne_of_gt ha_pos
  have ha_sq : |a| ^ 2 = a ^ 2 := sq_abs a
  let F : ℝ → ℝ := fun s => |a|⁻¹ * Real.arctan (((1 + a ^ 2) * s - a ^ 2) / |a|)
  let φ : ℝ → ℝ := fun s => ((1 - s) ^ 2 * a ^ 2 + s ^ 2)⁻¹
  have hden_pos : ∀ s : ℝ, 0 < (1 - s) ^ 2 * a ^ 2 + s ^ 2 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have : (1 - (0 : ℝ)) ^ 2 * a ^ 2 + 0 ^ 2 = a ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero ha
    · positivity
  have hderiv : ∀ s : ℝ, HasDerivAt F (φ s) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => ((1 + a ^ 2) * t - a ^ 2) / |a|)
        ((1 + a ^ 2) / |a|) s := by
      have h1 : HasDerivAt (fun t : ℝ => (1 + a ^ 2) * t - a ^ 2) (1 + a ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (1 + a ^ 2)).sub_const (a ^ 2)
      exact h1.div_const |a|
    have hatan := (Real.hasDerivAt_arctan (((1 + a ^ 2) * s - a ^ 2) / |a|)).comp s hlin
    have hF := hatan.const_mul |a|⁻¹
    have hval :
        |a|⁻¹ * (1 / (1 + (((1 + a ^ 2) * s - a ^ 2) / |a|) ^ 2) * ((1 + a ^ 2) / |a|)) = φ s := by
      dsimp only [φ]
      have hden_ne : (1 - s) ^ 2 * a ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (hden_pos s)
      have h1a : 1 + a ^ 2 ≠ 0 := by positivity
      have hbig : 1 + (((1 + a ^ 2) * s - a ^ 2) / |a|) ^ 2 =
          (1 + a ^ 2) * ((1 - s) ^ 2 * a ^ 2 + s ^ 2) / |a| ^ 2 := by
        field_simp [ha_ne]
        rw [ha_sq]
        ring
      rw [hbig]
      field_simp [ha_ne, hden_ne, h1a]
    rw [← hval]
    exact hF
  have hcont : Continuous φ := by
    refine Continuous.inv₀ ?_ (fun s => ne_of_gt (hden_pos s))
    fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 1)]
  simp only [F]
  have h1 : ((1 + a ^ 2) * 1 - a ^ 2) / |a| = |a|⁻¹ := by
    field_simp [ha_ne]; ring
  have h0 : ((1 + a ^ 2) * 0 - a ^ 2) / |a| = -|a| := by
    field_simp [ha_ne]; rw [ha_sq]; ring
  rw [h1, h0, Real.arctan_inv_of_pos ha_pos, Real.arctan_neg]
  field_simp [ha_ne]
  ring

noncomputable def shiftedSq (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2

noncomputable def resolventMat (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - s) ^ 2 • shiftedSq g f lam x + s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma resolventMat_mulVec_eigenvector {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} {lam : ℝ} {x : Vec n} {v : Vec n} {μ : ℝ}
    (hv : hessianOp g f x *ᵥ v = μ • v) (s : ℝ) :
    resolventMat g f lam x s *ᵥ v = ((1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2) • v := by
  have h1 : (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = (μ - lam) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have h2 : shiftedSq g f lam x *ᵥ v = (μ - lam) ^ 2 • v := by
    unfold shiftedSq
    rw [sq, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sq]
  simp only [resolventMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h2,
    smul_smul, add_smul]

lemma resolventMat_det_ne_zero {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) (s : ℝ) :
    (resolventMat g f lam x s).det ≠ 0 := by
  have hpos := hg.2 x hx
  have hH := hessianMatrix_symm hU hg hf hx
  obtain ⟨e, ν, heig, horth, hexpand⟩ := exists_g_orthonormal_eigenbasis hpos hH
  have hν_ne : ∀ j, ν j ≠ lam := by
    intro j hj
    have hej : e j = 0 := hno x hx (e j) (by simpa [hessianOp, hj] using heig j)
    have h1 := horth j j
    simp [hej] at h1
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hexp : v = ∑ j : Fin n, dotProduct v (g x *ᵥ e j) • e j := hexpand v
  have hM : resolventMat g f lam x s *ᵥ v =
      ∑ j : Fin n,
        (((1 - s) ^ 2 * (ν j - lam) ^ 2 + s ^ 2) * dotProduct v (g x *ᵥ e j)) • e j := by
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, resolventMat_mulVec_eigenvector (heig j) s, smul_smul, mul_comm]
  rw [hv_zero] at hM
  apply hv_ne
  rw [hexp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdot : dotProduct (0 : Vec n) (g x *ᵥ e i) = 0 := by simp
  rw [hM, sum_dotProduct] at hdot
  have hterm : ∑ j : Fin n,
      (((1 - s) ^ 2 * (ν j - lam) ^ 2 + s ^ 2) * dotProduct v (g x *ᵥ e j)) *
        dotProduct (e j) (g x *ᵥ e i) = 0 := by
    simpa [smul_dotProduct] using hdot
  have hsingle : (((1 - s) ^ 2 * (ν i - lam) ^ 2 + s ^ 2) * dotProduct v (g x *ᵥ e i)) = 0 := by
    have : ∑ j : Fin n,
        (((1 - s) ^ 2 * (ν j - lam) ^ 2 + s ^ 2) * dotProduct v (g x *ᵥ e j)) *
          (if j = i then (1 : ℝ) else 0) = 0 := by
      convert hterm using 2 with j
      rw [horth j i]
    simpa using this
  have hpos_eig : 0 < (1 - s) ^ 2 * (ν i - lam) ^ 2 + s ^ 2 := by
    by_cases hs : s = 0
    · subst hs; simp [sq_pos_of_ne_zero (sub_ne_zero.mpr (hν_ne i))]
    · positivity
  have hc0 : dotProduct v (g x *ᵥ e i) = 0 :=
    (mul_eq_zero.mp hsingle).resolve_left (ne_of_gt hpos_eig)
  simp [hc0]

lemma resolventMat_inv_mulVec_eigenvector {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {v : Vec n} {μ : ℝ}
    (hv : hessianOp g f x *ᵥ v = μ • v) (hμ : μ ≠ lam) (s : ℝ) :
    (resolventMat g f lam x s)⁻¹ *ᵥ v =
      ((1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2)⁻¹ • v := by
  have hdet := resolventMat_det_ne_zero hU hg hf hno hx s
  have hinv := Matrix.nonsing_inv_mul (resolventMat g f lam x s) (isUnit_iff_ne_zero.mpr hdet)
  have hc_pos : 0 < (1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2 := by
    by_cases hs : s = 0
    · subst hs; simp [sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)]
    · positivity
  have hc_ne : (1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2 ≠ 0 := ne_of_gt hc_pos
  have h1 := congrArg (fun w => (resolventMat g f lam x s)⁻¹ *ᵥ w)
    (resolventMat_mulVec_eigenvector (g := g) (f := f) (lam := lam) hv s)
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  have h2 := congrArg (fun w => ((1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2)⁻¹ • w) h1.symm
  simpa [smul_smul, inv_mul_cancel₀ hc_ne] using h2

noncomputable def invSqrtMat (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (2 / Real.pi) * ∫ s in Set.Icc (0 : ℝ) 1, (resolventMat g f lam x s)⁻¹ i j

noncomputable def projLt (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) •
    ((1 : Matrix (Fin n) (Fin n) ℝ) -
      (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * invSqrtMat g f lam x)

noncomputable def projGt (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - projLt g f lam x

lemma continuous_resolventMat_inv_s {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) (i j : Fin n) :
    Continuous (fun s : ℝ => (resolventMat g f lam x s)⁻¹ i j) := by
  have hM : ∀ r c, Continuous (fun s : ℝ => resolventMat g f lam x s r c) := by
    intro r c
    simp only [resolventMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hdet_cont : Continuous (fun s : ℝ => (resolventMat g f lam x s).det) := by
    have : (fun s : ℝ => (resolventMat g f lam x s).det) =
        fun s => ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, resolventMat g f lam x s (σ r) r := by
      ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun r _ => hM (σ r) r)
  have hadj_cont : Continuous (fun s : ℝ => (resolventMat g f lam x s).adjugate i j) := by
    have : (fun s : ℝ => (resolventMat g f lam x s).adjugate i j) =
        fun s => ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin n,
              ((resolventMat g f lam x s).updateRow j (Pi.single i (1 : ℝ))) (σ r) r := by
      ext s; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [this]
    refine continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun r _ => ?_)
    by_cases hr : σ r = j
    · simp [Matrix.updateRow_apply, hr]; exact continuous_const
    · simp [Matrix.updateRow_apply, hr]; exact hM (σ r) r
  have hinv_eq : (fun s : ℝ => (resolventMat g f lam x s)⁻¹ i j) =
      fun s => ((resolventMat g f lam x s).det)⁻¹ * (resolventMat g f lam x s).adjugate i j := by
    ext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_cont.inv₀ (fun s => resolventMat_det_ne_zero hU hg hf hno hx s)).mul hadj_cont

lemma invSqrtMat_mulVec_eigenvector {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {v : Vec n} {μ : ℝ}
    (hv : hessianOp g f x *ᵥ v = μ • v) (hμ : μ ≠ lam) :
    invSqrtMat g f lam x *ᵥ v = |μ - lam|⁻¹ • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, invSqrtMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ j : Fin n,
      IntegrableOn (fun s : ℝ => (resolventMat g f lam x s)⁻¹ i j * v j)
        (Set.Icc 0 1) volume := by
    intro j
    exact ((continuous_resolventMat_inv_s hU hg hf hno hx i j).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  calc ∑ j : Fin n,
        ((2 / Real.pi) * ∫ s in Set.Icc (0 : ℝ) 1, (resolventMat g f lam x s)⁻¹ i j) * v j
      = (2 / Real.pi) *
          ∑ j : Fin n, ∫ s in Set.Icc (0 : ℝ) 1, (resolventMat g f lam x s)⁻¹ i j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← MeasureTheory.integral_mul_const]
    _ = (2 / Real.pi) *
          ∫ s in Set.Icc (0 : ℝ) 1, ∑ j : Fin n, (resolventMat g f lam x s)⁻¹ i j * v j := by
        rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint j)]
    _ = (2 / Real.pi) *
          ∫ s in Set.Icc (0 : ℝ) 1,
            ((1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2)⁻¹ * v i := by
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
        have h := congrFun
          (resolventMat_inv_mulVec_eigenvector hU hg hf hno hx hv hμ s) i
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
    _ = (2 / Real.pi) *
          ((∫ s in Set.Icc (0 : ℝ) 1, ((1 - s) ^ 2 * (μ - lam) ^ 2 + s ^ 2)⁻¹) * v i) := by
        rw [MeasureTheory.integral_mul_const]
    _ = |μ - lam|⁻¹ * v i := by
        rw [integral_inv_quad_eq (sub_ne_zero.mpr hμ)]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have habs : |μ - lam| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hμ)
        field_simp [hpi, habs]

lemma projLt_mulVec_lt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {v : Vec n} {μ : ℝ}
    (hμ : μ < lam) (hv : hessianOp g f x *ᵥ v = μ • v) :
    projLt g f lam x *ᵥ v = v := by
  have h1 : invSqrtMat g f lam x *ᵥ v = |μ - lam|⁻¹ • v :=
    invSqrtMat_mulVec_eigenvector hU hg hf hno hx hv (ne_of_lt hμ)
  have h2 : (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = (μ - lam) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have habs : |μ - lam| = -(μ - lam) := abs_of_neg (sub_neg.mpr hμ)
  have hne : μ - lam ≠ 0 := sub_ne_zero.mpr (ne_of_lt hμ)
  simp only [projLt, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul]
  rw [habs]
  have hcoef : (-(μ - lam))⁻¹ * (μ - lam) = -1 := by field_simp [hne]
  rw [hcoef]
  ext i
  simp
  ring

lemma projLt_mulVec_gt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {v : Vec n} {μ : ℝ}
    (hμ : lam < μ) (hv : hessianOp g f x *ᵥ v = μ • v) :
    projLt g f lam x *ᵥ v = 0 := by
  have h1 : invSqrtMat g f lam x *ᵥ v = |μ - lam|⁻¹ • v :=
    invSqrtMat_mulVec_eigenvector hU hg hf hno hx hv (ne_of_gt hμ)
  have h2 : (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = (μ - lam) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have habs : |μ - lam| = μ - lam := abs_of_pos (sub_pos.mpr hμ)
  have hne : μ - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hμ)
  simp only [projLt, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul]
  rw [habs, inv_mul_cancel₀ hne, one_smul, sub_self, smul_zero]

lemma projLt_mulVec_eq_self {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {u : Vec n}
    (hu : u ∈ subbundleLt g f lam x) :
    projLt g f lam x *ᵥ u = u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro v ⟨μ, hμ, hv⟩; exact projLt_mulVec_lt hU hg hf hno hx hμ hv
  · simp
  · intro v₁ v₂ _ _ hv₁ hv₂; rw [Matrix.mulVec_add, hv₁, hv₂]
  · intro c v₁ _ hv₁; rw [Matrix.mulVec_smul, hv₁]

lemma projLt_mulVec_mem {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) (u : Vec n) :
    projLt g f lam x *ᵥ u ∈ subbundleLt g f lam x := by
  have hc := subbundleLt_isCompl_subbundleGt hU hg hf hno hx
  obtain ⟨u₁, u₂, hu₁, hu₂, hsum⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.2 u
  have h1 : projLt g f lam x *ᵥ u₁ = u₁ := projLt_mulVec_eq_self hU hg hf hno hx hu₁
  have h2 : projLt g f lam x *ᵥ u₂ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu₂
    · rintro v ⟨μ, hμ, hv⟩; exact projLt_mulVec_gt hU hg hf hno hx hμ hv
    · simp
    · intro v₁ v₂ _ _ hv₁ hv₂; rw [Matrix.mulVec_add, hv₁, hv₂, add_zero]
    · intro c v₁ _ hv₁; rw [Matrix.mulVec_smul, hv₁, smul_zero]
  rw [← hsum, Matrix.mulVec_add, h1, h2, add_zero]
  exact hu₁

lemma projGt_mulVec_mem {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) (u : Vec n) :
    projGt g f lam x *ᵥ u ∈ subbundleGt g f lam x := by
  have hc := subbundleLt_isCompl_subbundleGt hU hg hf hno hx
  obtain ⟨u₁, u₂, hu₁, hu₂, hsum⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.2 u
  have h1 : projLt g f lam x *ᵥ u₁ = u₁ := projLt_mulVec_eq_self hU hg hf hno hx hu₁
  have h2 : projLt g f lam x *ᵥ u₂ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu₂
    · rintro v ⟨μ, hμ, hv⟩; exact projLt_mulVec_gt hU hg hf hno hx hμ hv
    · simp
    · intro v₁ v₂ _ _ hv₁ hv₂; rw [Matrix.mulVec_add, hv₁, hv₂, add_zero]
    · intro c v₁ _ hv₁; rw [Matrix.mulVec_smul, hv₁, smul_zero]
  have hgt : projGt g f lam x *ᵥ u = u₂ := by
    simp only [projGt, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← hsum, Matrix.mulVec_add, h1, h2, add_zero, add_sub_cancel_left]
  rw [hgt]
  exact hu₂

lemma projGt_mulVec_eq_self {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) {x : Vec n} (hx : x ∈ U) {u : Vec n}
    (hu : u ∈ subbundleGt g f lam x) :
    projGt g f lam x *ᵥ u = u := by
  have h2 : projLt g f lam x *ᵥ u = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro v ⟨μ, hμ, hv⟩; exact projLt_mulVec_gt hU hg hf hno hx hμ hv
    · simp
    · intro v₁ v₂ _ _ hv₁ hv₂; rw [Matrix.mulVec_add, hv₁, hv₂, add_zero]
    · intro c v₁ _ hv₁; rw [Matrix.mulVec_smul, hv₁, smul_zero]
  simp [projGt, Matrix.sub_mulVec, Matrix.one_mulVec, h2]

lemma contDiffOn_shiftedSq {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => shiftedSq g f lam x i j) U := by
  have hsub : ∀ r c, ContDiffOn ℝ 1
      (fun x => (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) r c) U := by
    intro r c
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_hessianOp hU hg hf r c).sub contDiffOn_const
  have hsq : (fun x => shiftedSq g f lam x i j) =
      fun x => ∑ k : Fin n,
        (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) i k *
        (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) k j := by
    ext x; simp [shiftedSq, sq, Matrix.mul_apply]
  rw [hsq]
  exact ContDiffOn.sum fun k _ => (hsub i k).mul (hsub k j)

lemma hasFDerivAt_matrix_inv_entry {U : Set (Vec n)}
    {M : Vec n → Matrix (Fin n) (Fin n) ℝ} {x : Vec n}
    (hU : IsOpen U) (hx : x ∈ U)
    (hM : ∀ r c, ContDiffOn ℝ 1 (fun y => M y r c) U)
    (hdet : ∀ y ∈ U, (M y).det ≠ 0) (i j : Fin n) :
    HasFDerivAt (fun y => (M y)⁻¹ i j)
      (∑ k : Fin n,
        (- ∑ r : Fin n, ∑ c : Fin n,
          (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x := by
  have hinv_diff : ∀ r c, DifferentiableAt ℝ (fun y => (M y)⁻¹ r c) x := fun r c =>
    ((contDiffOn_matrix_inv_entry hM hdet r c).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hM_diff : ∀ r c, DifferentiableAt ℝ (fun y => M y r c) x := fun r c =>
    ((hM r c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hpd : ∀ k : Fin n,
      pderiv (fun y => (M y)⁻¹ i j) k x =
        - ∑ r : Fin n, ∑ c : Fin n,
          (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j := by
    intro k
    have hprod_eq : ∀ c : Fin n,
        (fun y => ∑ r : Fin n, (M y)⁻¹ i r * M y r c) =ᶠ[nhds x]
          (fun _ => if i = c then (1 : ℝ) else 0) := by
      intro c
      filter_upwards [hU.mem_nhds hx] with y hy
      have hmul := Matrix.nonsing_inv_mul (M y) (isUnit_iff_ne_zero.mpr (hdet y hy))
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul i) c
    have hzero : ∀ c : Fin n,
        ∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x * M x r c +
        ∑ r : Fin n, (M x)⁻¹ i r * pderiv (fun y => M y r c) k x = 0 := by
      intro c
      have h0 : pderiv (fun y => ∑ r : Fin n, (M y)⁻¹ i r * M y r c) k x = 0 := by
        rw [pderiv_eq_of_eventuallyEq (hprod_eq c) k, pderiv_const]
      rw [pderiv_sum Finset.univ (fun r _ => (hinv_diff i r).fun_mul (hM_diff r c))] at h0
      have h1 : ∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r * M y r c) k x =
          ∑ r : Fin n, (pderiv (fun y => (M y)⁻¹ i r) k x * M x r c +
            (M x)⁻¹ i r * pderiv (fun y => M y r c) k x) :=
        Finset.sum_congr rfl fun r _ => pderiv_mul (hinv_diff i r) (hM_diff r c) k
      rw [h1, Finset.sum_add_distrib] at h0
      exact h0
    have hmul_right :
        ∑ c : Fin n,
          (∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x * M x r c +
           ∑ r : Fin n, (M x)⁻¹ i r * pderiv (fun y => M y r c) k x) * (M x)⁻¹ c j = 0 := by
      simp [hzero]
    have hleft_simp :
        ∑ c : Fin n,
          (∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x * M x r c) * (M x)⁻¹ c j =
          pderiv (fun y => (M y)⁻¹ i j) k x := by
      have hM_inv := Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr (hdet x hx))
      calc ∑ c : Fin n,
            (∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x * M x r c) * (M x)⁻¹ c j
          = ∑ c : Fin n, ∑ r : Fin n,
              pderiv (fun y => (M y)⁻¹ i r) k x * (M x r c * (M x)⁻¹ c j) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
        _ = ∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x *
              (∑ c : Fin n, M x r c * (M x)⁻¹ c j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r : Fin n,
              pderiv (fun y => (M y)⁻¹ i r) k x * (if r = j then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hrj := congrFun (congrFun hM_inv r) j
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun t => pderiv (fun y => (M y)⁻¹ i r) k x * t) hrj
        _ = pderiv (fun y => (M y)⁻¹ i j) k x := by simp
    have hright_simp :
        ∑ c : Fin n,
          (∑ r : Fin n, (M x)⁻¹ i r * pderiv (fun y => M y r c) k x) * (M x)⁻¹ c j =
          ∑ r : Fin n, ∑ c : Fin n,
            (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j := by
      calc ∑ c : Fin n,
            (∑ r : Fin n, (M x)⁻¹ i r * pderiv (fun y => M y r c) k x) * (M x)⁻¹ c j
          = ∑ c : Fin n, ∑ r : Fin n,
              (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
        _ = ∑ r : Fin n, ∑ c : Fin n,
              (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j := Finset.sum_comm
    have hsum_split :
        pderiv (fun y => (M y)⁻¹ i j) k x +
          ∑ r : Fin n, ∑ c : Fin n,
            (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j = 0 := by
      have : ∑ c : Fin n,
          ((∑ r : Fin n, pderiv (fun y => (M y)⁻¹ i r) k x * M x r c) * (M x)⁻¹ c j +
           (∑ r : Fin n, (M x)⁻¹ i r * pderiv (fun y => M y r c) k x) * (M x)⁻¹ c j) = 0 := by
        simpa [add_mul] using hmul_right
      rw [Finset.sum_add_distrib, hleft_simp, hright_simp] at this
      exact this
    linarith
  have hfderiv : fderiv ℝ (fun y => (M y)⁻¹ i j) x =
      ∑ k : Fin n,
        (- ∑ r : Fin n, ∑ c : Fin n,
          (M x)⁻¹ i r * pderiv (fun y => M y r c) k x * (M x)⁻¹ c j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k := by
    ext v
    rw [fderiv_real_eq_sum_pderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpd k, mul_comm]
  rw [← hfderiv]
  exact (hinv_diff i j).hasFDerivAt

noncomputable def resolventInvDeriv (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (i j : Fin n) (x : Vec n) (s : ℝ) : Vec n →L[ℝ] ℝ :=
  ∑ k : Fin n,
    (- ∑ r : Fin n, ∑ c : Fin n,
      (resolventMat g f lam x s)⁻¹ i r *
      ((1 - s) ^ 2 * pderiv (fun y => shiftedSq g f lam y r c) k x) *
      (resolventMat g f lam x s)⁻¹ c j) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

lemma hasFDerivAt_resolventMat_inv {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (i j : Fin n) {x : Vec n} (hx : x ∈ U) (s : ℝ) :
    HasFDerivAt (fun y => (resolventMat g f lam y s)⁻¹ i j)
      (resolventInvDeriv g f lam i j x s) x := by
  have hA : ∀ r c, ContDiffOn ℝ 1 (fun x => shiftedSq g f lam x r c) U :=
    fun r c => contDiffOn_shiftedSq hU hg hf r c
  have hRes_C1 : ∀ r c, ContDiffOn ℝ 1 (fun y => resolventMat g f lam y s r c) U := by
    intro r c
    simp only [resolventMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_const.mul (hA r c)).add contDiffOn_const
  have hpd_Res : ∀ r c k,
      pderiv (fun y => resolventMat g f lam y s r c) k x =
        (1 - s) ^ 2 * pderiv (fun y => shiftedSq g f lam y r c) k x := by
    intro r c k
    have hdiff : DifferentiableAt ℝ (fun y => shiftedSq g f lam y r c) x :=
      ((hA r c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hmul_d : HasFDerivAt (fun y => (1 - s) ^ 2 * shiftedSq g f lam y r c)
        ((1 - s) ^ 2 • fderiv ℝ (fun y => shiftedSq g f lam y r c) x) x :=
      hdiff.hasFDerivAt.const_mul ((1 - s) ^ 2)
    have h1 : HasFDerivAt (fun y => (1 - s) ^ 2 * shiftedSq g f lam y r c +
        s ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) r c)
        ((1 - s) ^ 2 • fderiv ℝ (fun y => shiftedSq g f lam y r c) x) x :=
      hmul_d.add_const (s ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) r c)
    change fderiv ℝ (fun y => (1 - s) ^ 2 * shiftedSq g f lam y r c +
        s ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) x (Pi.single k 1) = _
    rw [h1.fderiv]
    simp [pderiv]
  have h := hasFDerivAt_matrix_inv_entry hU hx hRes_C1
    (fun y hy => resolventMat_det_ne_zero hU hg hf hno hy s) i j
  have h_eq :
      resolventInvDeriv g f lam i j x s =
        ∑ k : Fin n,
          (- ∑ r : Fin n, ∑ c : Fin n,
            (resolventMat g f lam x s)⁻¹ i r *
              pderiv (fun y => resolventMat g f lam y s r c) k x *
              (resolventMat g f lam x s)⁻¹ c j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k := by
    unfold resolventInvDeriv
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hpd_Res r c k]
  rw [h_eq]
  exact h

lemma continuousOn_resolventInvDeriv {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (i j : Fin n) :
    ContinuousOn (fun p : Vec n × ℝ => resolventInvDeriv g f lam i j p.1 p.2) (U ×ˢ Set.univ) := by
  have hA : ∀ r c, ContDiffOn ℝ 1 (fun x => shiftedSq g f lam x r c) U :=
    fun r c => contDiffOn_shiftedSq hU hg hf r c
  have hdA_cont : ∀ r c k, ContinuousOn (pderiv (fun x => shiftedSq g f lam x r c) k) U :=
    fun r c k => (contDiffOn_pderiv (k := 0) hU (hA r c) k).continuousOn
  have hRes_cont : ∀ r c,
      ContinuousOn (fun p : Vec n × ℝ => resolventMat g f lam p.1 p.2 r c) (U ×ˢ Set.univ) := by
    intro r c
    simp only [resolventMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hA_c : ContinuousOn (fun p : Vec n × ℝ => shiftedSq g f lam p.1 r c) (U ×ˢ Set.univ) :=
      ((hA r c).continuousOn).comp continuousOn_fst (fun p hp => hp.1)
    have h1 : ContinuousOn (fun p : Vec n × ℝ => (1 - p.2) ^ 2) (U ×ˢ Set.univ) := by
      have : Continuous (fun p : Vec n × ℝ => (1 - p.2) ^ 2) := by fun_prop
      exact this.continuousOn
    have h2 : ContinuousOn
        (fun p : Vec n × ℝ => p.2 ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) (U ×ˢ Set.univ) := by
      have : Continuous (fun p : Vec n × ℝ => p.2 ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) := by
        fun_prop
      exact this.continuousOn
    exact (h1.mul hA_c).add h2
  have hResInv_cont : ∀ r c,
      ContinuousOn (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2)⁻¹ r c)
        (U ×ˢ Set.univ) := by
    intro r c
    have hdet_c : ContinuousOn (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2).det)
        (U ×ˢ Set.univ) := by
      have : (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2).det) =
          fun p => ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin n, resolventMat g f lam p.1 p.2 (σ a) a := by
        ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [this]
      exact continuousOn_finsetSum _ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd _ fun a _ => hRes_cont (σ a) a)
    have hadj_c : ContinuousOn
        (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2).adjugate r c) (U ×ˢ Set.univ) := by
      have : (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2).adjugate r c) =
          fun p => ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) *
              ∏ a : Fin n,
                ((resolventMat g f lam p.1 p.2).updateRow c (Pi.single r (1 : ℝ))) (σ a) a := by
        ext p; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [this]
      refine continuousOn_finsetSum _ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd _ fun a _ => ?_)
      by_cases ha : σ a = c
      · simp [Matrix.updateRow_apply, ha]; exact continuousOn_const
      · simp [Matrix.updateRow_apply, ha]; exact hRes_cont (σ a) a
    have hinv_eq : (fun p : Vec n × ℝ => (resolventMat g f lam p.1 p.2)⁻¹ r c) =
        fun p => ((resolventMat g f lam p.1 p.2).det)⁻¹ *
          (resolventMat g f lam p.1 p.2).adjugate r c := by
      ext p; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet_c.inv₀ (fun p hp => resolventMat_det_ne_zero hU hg hf hno hp.1 p.2)).mul hadj_c
  unfold resolventInvDeriv
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.fun_smul ?_ continuousOn_const
  refine ContinuousOn.neg (continuousOn_finsetSum _ fun r _ =>
    continuousOn_finsetSum _ fun c _ => ?_)
  have h1 := hResInv_cont i r
  have h2 : ContinuousOn (fun p : Vec n × ℝ => (1 - p.2) ^ 2) (U ×ˢ Set.univ) := by
    have : Continuous (fun p : Vec n × ℝ => (1 - p.2) ^ 2) := by fun_prop
    exact this.continuousOn
  have h3 : ContinuousOn
      (fun p : Vec n × ℝ => pderiv (fun y => shiftedSq g f lam y r c) k p.1) (U ×ˢ Set.univ) :=
    (hdA_cont r c k).comp continuousOn_fst (fun p hp => hp.1)
  have h4 := hResInv_cont c j
  exact (h1.mul (h2.mul h3)).mul h4

private lemma continuous_snd_of_continuousOn_prod {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {F : α × β → γ} {s : Set α}
    (hF : ContinuousOn F (s ×ˢ Set.univ)) {y : α} (hy : y ∈ s) :
    Continuous (fun t : β => F (y, t)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩)

private lemma continuousOn_fst_of_continuousOn_prod {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {F : α × β → γ} {s t : Set α}
    (hF : ContinuousOn F (s ×ˢ Set.univ)) (hts : t ⊆ s) (b : β) :
    ContinuousOn (fun a : α => F (a, b)) t :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ha => ⟨hts ha, trivial⟩)

lemma contDiffOn_invSqrtMat {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => invSqrtMat g f lam x i j) U := by
  have hL_cont := continuousOn_resolventInvDeriv hU hg hf hno i j
  have hInt_C1 : ContDiffOn ℝ 1
      (fun x => ∫ s in Set.Icc (0 : ℝ) 1, (resolventMat g f lam x s)⁻¹ i j) U := by
    intro x₀ hx₀
    apply ContDiffAt.contDiffWithinAt
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hr_pos : 0 < δ / 2 := half_pos hδ_pos
    have hcb_sub : Metric.closedBall x₀ (δ / 2) ⊆ U := by
      intro x hx
      apply hball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hx
      linarith
    have hK_comp : IsCompact (Metric.closedBall x₀ (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ (δ / 2)).prod isCompact_Icc
    have hK_sub : Metric.closedBall x₀ (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ U ×ˢ Set.univ :=
      Set.prod_mono hcb_sub (Set.subset_univ _)
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hL_cont.mono hK_sub)
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hμ_fin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp [μ, Real.volume_Icc]
    have hbound_int : Integrable (fun _ : ℝ => C) μ := integrable_const C
    let f' : Vec n → (Vec n →L[ℝ] ℝ) := fun x => ∫ s, resolventInvDeriv g f lam i j x s ∂μ
    have hcont_Ls : ∀ y ∈ U, Continuous (fun s : ℝ => resolventInvDeriv g f lam i j y s) :=
      fun _ hy => continuous_snd_of_continuousOn_prod hL_cont hy
    refine ⟨f', ⟨Metric.ball x₀ (δ / 2), Metric.ball_mem_nhds x₀ hr_pos, ?_⟩, ?_⟩
    · intro x hx
      have hball_sub_cb : Metric.ball x₀ (δ / 2) ⊆ Metric.closedBall x₀ (δ / 2) :=
        Metric.ball_subset_closedBall
      have hball_sub_U : Metric.ball x₀ (δ / 2) ⊆ U := hball_sub_cb.trans hcb_sub
      have hmeas_F : ∀ᶠ y in nhds x,
          AEStronglyMeasurable (fun s => (resolventMat g f lam y s)⁻¹ i j) μ := by
        filter_upwards [hU.mem_nhds (hball_sub_U hx)] with y hy
        exact (continuous_resolventMat_inv_s hU hg hf hno hy i j).aestronglyMeasurable
      have hint_F : Integrable (fun s => (resolventMat g f lam x s)⁻¹ i j) μ :=
        (continuous_resolventMat_inv_s hU hg hf hno
          (hball_sub_U hx) i j).continuousOn.integrableOn_compact isCompact_Icc
      have hmeas_F' : AEStronglyMeasurable (fun s => resolventInvDeriv g f lam i j x s) μ :=
        (hcont_Ls x (hball_sub_U hx)).aestronglyMeasurable
      have hbound_ae : ∀ᵐ s ∂μ, ∀ y ∈ Metric.ball x₀ (δ / 2),
          ‖resolventInvDeriv g f lam i j y s‖ ≤ C := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs y hy
        exact hC (y, s) ⟨hball_sub_cb hy, hs⟩
      have hderiv_ae : ∀ᵐ s ∂μ, ∀ y ∈ Metric.ball x₀ (δ / 2),
          HasFDerivAt (fun z => (resolventMat g f lam z s)⁻¹ i j)
            (resolventInvDeriv g f lam i j y s) y := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s _ y hy
        exact hasFDerivAt_resolventMat_inv hU hg hf hno i j (hball_sub_U hy) s
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.isOpen_ball.mem_nhds hx) hmeas_F hint_F hmeas_F' hbound_ae hbound_int hderiv_ae
    · simp only [Nat.cast_zero, contDiffAt_zero]
      have hcontOn : ContinuousOn f' (Metric.ball x₀ (δ / 2)) := by
        refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ hbound_int ?_
        · intro x hx
          exact (hcont_Ls x (hcb_sub (Metric.ball_subset_closedBall hx))).aestronglyMeasurable
        · intro x hx
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact hC (x, s) ⟨Metric.ball_subset_closedBall hx, hs⟩
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
          exact continuousOn_fst_of_continuousOn_prod hL_cont
            (Metric.ball_subset_closedBall.trans hcb_sub) s
      exact ⟨Metric.ball x₀ (δ / 2), Metric.ball_mem_nhds x₀ hr_pos, hcontOn⟩
  simpa [invSqrtMat] using contDiffOn_const.mul hInt_C1

lemma contDiffOn_projLt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => projLt g f lam x i j) U := by
  simp only [projLt, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
  refine contDiffOn_const.mul (contDiffOn_const.sub (ContDiffOn.sum fun k _ => ?_))
  have h1 : ContDiffOn ℝ 1
      (fun x => (hessianOp g f x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) i k) U := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_hessianOp hU hg hf i k).sub contDiffOn_const
  exact h1.mul (contDiffOn_invSqrtMat hU hg hf hno k j)

lemma contDiffOn_projGt {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => projGt g f lam x i j) U := by
  simp only [projGt, Matrix.sub_apply]
  exact contDiffOn_const.sub (contDiffOn_projLt hU hg hf hno i j)

lemma contDiffOn_projLt_mulVec {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (v : Vec n) :
    ContDiffOn ℝ 1 (fun x => projLt g f lam x *ᵥ v) U := by
  rw [contDiffOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => (contDiffOn_projLt hU hg hf hno i j).mul contDiffOn_const

lemma contDiffOn_projGt_mulVec {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (v : Vec n) :
    ContDiffOn ℝ 1 (fun x => projGt g f lam x *ᵥ v) U := by
  rw [contDiffOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => (contDiffOn_projGt hU hg hf hno i j).mul contDiffOn_const

end SpectralProjection

/-! ### Section 5: Levi-Civita connection identities and Ricci identity -/

section Connection

variable {n : ℕ}

noncomputable def covDeriv (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (X Y : Vec n → Vec n) (x : Vec n) : Vec n :=
  fun k => fderiv ℝ Y x (X x) k +
    ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * Y x j

lemma covDeriv_torsionFree {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (X Y : Vec n → Vec n)
    {x : Vec n} (hx : x ∈ U) :
    covDeriv g X Y x - covDeriv g Y X x = lieBracket X Y x := by
  ext k
  simp only [covDeriv, lieBracket, Pi.sub_apply]
  have hsym : ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * Y x j =
      ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * Y x i * X x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [christoffel_symm hU hg hx k i j]
    ring
  linarith

lemma covDeriv_sub_right (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (X Y₁ Y₂ : Vec n → Vec n) {x : Vec n}
    (dY₁ : DifferentiableAt ℝ Y₁ x) (dY₂ : DifferentiableAt ℝ Y₂ x) :
    covDeriv g X (fun y => Y₁ y - Y₂ y) x = covDeriv g X Y₁ x - covDeriv g X Y₂ x := by
  ext k
  have hd : fderiv ℝ (fun y => Y₁ y - Y₂ y) x = fderiv ℝ Y₁ x - fderiv ℝ Y₂ x :=
    (dY₁.hasFDerivAt.fun_sub dY₂.hasFDerivAt).fderiv
  simp only [covDeriv, Pi.sub_apply, hd, _root_.sub_apply]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * (Y₁ x j - Y₂ x j) =
      (∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * Y₁ x j) -
      (∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * Y₂ x j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

lemma covDeriv_sum_right {ι : Type*} (s : Finset ι) (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (X : Vec n → Vec n) (Y : ι → Vec n → Vec n) {x : Vec n}
    (dY : ∀ a ∈ s, DifferentiableAt ℝ (Y a) x) :
    covDeriv g X (fun y => ∑ a ∈ s, Y a y) x = ∑ a ∈ s, covDeriv g X (Y a) x := by
  ext k
  have hd : fderiv ℝ (fun y => ∑ a ∈ s, Y a y) x = ∑ a ∈ s, fderiv ℝ (Y a) x :=
    (HasFDerivAt.fun_sum (fun a ha => (dY a ha).hasFDerivAt)).fderiv
  simp only [covDeriv, hd, _root_.sum_apply, Finset.sum_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  calc ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * ∑ a ∈ s, Y a x j
      = ∑ i : Fin n, ∑ j : Fin n, ∑ a ∈ s, christoffel g x k i j * X x i * Y a x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, ∑ a ∈ s, ∑ j : Fin n, christoffel g x k i j * X x i * Y a x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ i : Fin n, ∑ j : Fin n, christoffel g x k i j * X x i * Y a x j :=
        Finset.sum_comm

lemma covDeriv_smul_right (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (X Y : Vec n → Vec n) (c : ℝ) {x : Vec n} (dY : DifferentiableAt ℝ Y x) :
    covDeriv g X (fun y => c • Y y) x = c • covDeriv g X Y x := by
  ext k
  have hd : fderiv ℝ (fun y => c • Y y) x = c • fderiv ℝ Y x :=
    (dY.hasFDerivAt.const_smul c).fderiv
  simp only [covDeriv, hd, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma koszul_metric_compat {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {x : Vec n} (hx : x ∈ U) (i a b : Fin n) :
    ∑ m : Fin n, g x a m * christoffel g x m i b +
      ∑ m : Fin n, g x b m * christoffel g x m i a =
      pderiv (fun y => g y a b) i x := by
  have hpos := hg.2 x hx
  have hmul := mul_inv_of_posDef hpos
  have hsym_eq : ∀ r c, (fun y => g y r c) =ᶠ[nhds x] (fun y => g y c r) := by
    intro r c
    filter_upwards [hU.mem_nhds hx] with y hy
    exact congrFun (congrFun (isHermitian_of_posDef (hg.2 y hy)) c) r
  have hhalf : ∀ p q : Fin n,
      ∑ m : Fin n, g x p m * christoffel g x m i q =
        (1 / 2 : ℝ) *
          (pderiv (fun y => g y q p) i x +
           pderiv (fun y => g y i p) q x -
           pderiv (fun y => g y i q) p x) := by
    intro p q
    unfold christoffel
    calc ∑ m : Fin n, g x p m * ((1 / 2 : ℝ) * ∑ r : Fin n, (g x)⁻¹ m r *
            (pderiv (fun y => g y q r) i x + pderiv (fun y => g y i r) q x -
             pderiv (fun y => g y i q) r x))
        = (1 / 2 : ℝ) * ∑ m : Fin n, ∑ r : Fin n,
            g x p m * (g x)⁻¹ m r *
            (pderiv (fun y => g y q r) i x + pderiv (fun y => g y i r) q x -
             pderiv (fun y => g y i q) r x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, mul_comm (g x p m) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = (1 / 2 : ℝ) * ∑ r : Fin n,
            (∑ m : Fin n, g x p m * (g x)⁻¹ m r) *
            (pderiv (fun y => g y q r) i x + pderiv (fun y => g y i r) q x -
             pderiv (fun y => g y i q) r x) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
      _ = (1 / 2 : ℝ) * ∑ r : Fin n,
            (if p = r then (1 : ℝ) else 0) *
            (pderiv (fun y => g y q r) i x + pderiv (fun y => g y i r) q x -
             pderiv (fun y => g y i q) r x) := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hpr := congrFun (congrFun hmul p) r
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
            (fun t => t * (pderiv (fun y => g y q r) i x + pderiv (fun y => g y i r) q x -
              pderiv (fun y => g y i q) r x)) hpr
      _ = (1 / 2 : ℝ) *
            (pderiv (fun y => g y q p) i x + pderiv (fun y => g y i p) q x -
             pderiv (fun y => g y i q) p x) := by simp
  rw [hhalf a b, hhalf b a, pderiv_eq_of_eventuallyEq (hsym_eq b a) i]
  ring

lemma fderiv_apply_coord {Y : Vec n → Vec n} {x h : Vec n}
    (dY : DifferentiableAt ℝ Y x) (k : Fin n) :
    fderiv ℝ Y x h k = ∑ i : Fin n, h i * pderiv (fun y => Y y k) i x := by
  have hd : HasFDerivAt (fun y => Y y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp (fderiv ℝ Y x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp x
      dY.hasFDerivAt
  have h1 : fderiv ℝ (fun y => Y y k) x h = fderiv ℝ Y x h k := by
    rw [hd.fderiv]; rfl
  rw [← h1, fderiv_real_eq_sum_pderiv]

lemma covDeriv_metricCompat {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {X Y Z : Vec n → Vec n}
    {x : Vec n} (hx : x ∈ U)
    (dY : DifferentiableAt ℝ Y x) (dZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y => metricInner g y (Y y) (Z y)) x (X x) =
      metricInner g x (covDeriv g X Y x) (Z x) +
      metricInner g x (Y x) (covDeriv g X Z x) := by
  have dg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    ((hg.1 a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have dYc : ∀ a, DifferentiableAt ℝ (fun y => Y y a) x := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).differentiableAt.comp x dY
  have dZc : ∀ b, DifferentiableAt ℝ (fun y => Z y b) x := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).differentiableAt.comp x dZ
  have hinner_eq : (fun y => metricInner g y (Y y) (Z y)) =
      fun y => ∑ a : Fin n, ∑ b : Fin n, Y y a * (g y a b * Z y b) := by
    ext y
    simp only [metricInner, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hinner_eq, fderiv_real_eq_sum_pderiv]
  have hp : ∀ i : Fin n,
      pderiv (fun y => ∑ a : Fin n, ∑ b : Fin n, Y y a * (g y a b * Z y b)) i x =
        ∑ a : Fin n, ∑ b : Fin n,
          (pderiv (fun y => Y y a) i x * g x a b * Z x b +
           Y x a * pderiv (fun y => g y a b) i x * Z x b +
           Y x a * g x a b * pderiv (fun y => Z y b) i x) := by
    intro i
    rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (dYc a).fun_mul ((dg a b).fun_mul (dZc b)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pderiv_sum Finset.univ (fun b _ => (dYc a).fun_mul ((dg a b).fun_mul (dZc b)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_mul (dYc a) ((dg a b).fun_mul (dZc b)) i, pderiv_mul (dg a b) (dZc b) i]
    ring
  simp_rw [hp]
  have hT := isHermitian_of_posDef (hg.2 x hx)
  have hR1 : metricInner g x (covDeriv g X Y x) (Z x) =
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ i : Fin n, X x i * pderiv (fun y => Y y a) i x) * (g x a b * Z x b)) +
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ i : Fin n, ∑ j : Fin n, christoffel g x a i j * X x i * Y x j) * (g x a b * Z x b)) := by
    simp only [metricInner, dotProduct, Matrix.mulVec, Finset.mul_sum, covDeriv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_apply_coord dY a, add_mul]
  have hR2 : metricInner g x (Y x) (covDeriv g X Z x) =
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (g x a b * ∑ i : Fin n, X x i * pderiv (fun y => Z y b) i x)) +
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (g x a b * ∑ i : Fin n, ∑ j : Fin n,
          christoffel g x b i j * X x i * Z x j)) := by
    simp only [metricInner, dotProduct, Matrix.mulVec, covDeriv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_apply_coord dZ b]
    ring
  have hLsplit :
      ∑ i : Fin n, X x i * ∑ a : Fin n, ∑ b : Fin n,
        (pderiv (fun y => Y y a) i x * g x a b * Z x b +
         Y x a * pderiv (fun y => g y a b) i x * Z x b +
         Y x a * g x a b * pderiv (fun y => Z y b) i x) =
      (∑ i : Fin n, X x i * ∑ a : Fin n, ∑ b : Fin n,
        pderiv (fun y => Y y a) i x * g x a b * Z x b) +
      (∑ i : Fin n, X x i * ∑ a : Fin n, ∑ b : Fin n,
        Y x a * pderiv (fun y => g y a b) i x * Z x b) +
      (∑ i : Fin n, X x i * ∑ a : Fin n, ∑ b : Fin n,
        Y x a * g x a b * pderiv (fun y => Z y b) i x) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hpart_dY :
      ∑ i : Fin n, X x i * (∑ a : Fin n, ∑ b : Fin n,
        pderiv (fun y => Y y a) i x * g x a b * Z x b) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ i : Fin n, X x i * pderiv (fun y => Y y a) i x) * (g x a b * Z x b) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hpart_dZ :
      ∑ i : Fin n, X x i * (∑ a : Fin n, ∑ b : Fin n,
        Y x a * g x a b * pderiv (fun y => Z y b) i x) =
      ∑ a : Fin n, ∑ b : Fin n,
        Y x a * (g x a b * ∑ i : Fin n, X x i * pderiv (fun y => Z y b) i x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hpart_dg :
      ∑ i : Fin n, X x i * (∑ a : Fin n, ∑ b : Fin n,
        Y x a * pderiv (fun y => g y a b) i x * Z x b) =
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (g x a b * ∑ i : Fin n, ∑ j : Fin n,
          christoffel g x b i j * X x i * Z x j)) +
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ i : Fin n, ∑ j : Fin n, christoffel g x a i j * X x i * Y x j) *
          (g x a b * Z x b)) := by
    have h1 :
        ∑ i : Fin n, X x i * (∑ a : Fin n, ∑ b : Fin n,
          Y x a * pderiv (fun y => g y a b) i x * Z x b) =
        ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (∑ m : Fin n, X x i * Y x a * Z x b * g x a m * christoffel g x m i b +
           ∑ m : Fin n, X x i * Y x a * Z x b * g x b m * christoffel g x m i a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← koszul_metric_compat hU hg hx i a b]
      have hdistrib :
          X x i * (Y x a * (∑ m : Fin n, g x a m * christoffel g x m i b +
            ∑ m : Fin n, g x b m * christoffel g x m i a) * Z x b) =
          (∑ m : Fin n, X x i * Y x a * Z x b * g x a m * christoffel g x m i b) +
          (∑ m : Fin n, X x i * Y x a * Z x b * g x b m * christoffel g x m i a) := by
        rw [mul_add, add_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
      exact hdistrib
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · calc ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
            X x i * Y x a * Z x b * g x a m * christoffel g x m i b
          = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ m : Fin n,
              X x i * Y x a * Z x b * g x a m * christoffel g x m i b := Finset.sum_comm
        _ = ∑ a : Fin n, ∑ i : Fin n, ∑ m : Fin n, ∑ b : Fin n,
              X x i * Y x a * Z x b * g x a m * christoffel g x m i b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ b : Fin n,
              X x i * Y x a * Z x b * g x a m * christoffel g x m i b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ m : Fin n,
              Y x a * (g x a m * ∑ i : Fin n, ∑ b : Fin n,
                christoffel g x m i b * X x i * Z x b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    · calc ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
            X x i * Y x a * Z x b * g x b m * christoffel g x m i a
          = ∑ i : Fin n, ∑ a : Fin n, ∑ m : Fin n, ∑ b : Fin n,
              X x i * Y x a * Z x b * g x b m * christoffel g x m i a := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ m : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              X x i * Y x a * Z x b * g x b m * christoffel g x m i a := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              X x i * Y x a * Z x b * g x b m * christoffel g x m i a := Finset.sum_comm
        _ = ∑ m : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              X x i * Y x a * Z x b * g x b m * christoffel g x m i a := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ a : Fin n,
              X x i * Y x a * Z x b * g x b m * christoffel g x m i a := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ b : Fin n,
              (∑ i : Fin n, ∑ a : Fin n, christoffel g x m i a * X x i * Y x a) *
                (g x m b * Z x b) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            have hgm : g x b m = g x m b := congrFun (congrFun hT m) b
            rw [hgm]; ring
  rw [hLsplit, hpart_dY, hpart_dZ, hpart_dg, hR1, hR2]
  ring

lemma covDeriv_hessianForm {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) {X Y Z : Vec n → Vec n} {x : Vec n} (hx : x ∈ U)
    (dY : DifferentiableAt ℝ Y x) (dZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y => dotProduct (Y y) (hessianMatrix g f y *ᵥ Z y)) x (X x) =
      covDerivHessian g f x (X x) (Y x) (Z x) +
      dotProduct (covDeriv g X Y x) (hessianMatrix g f x *ᵥ Z x) +
      dotProduct (Y x) (hessianMatrix g f x *ᵥ covDeriv g X Z x) := by
  have dH : ∀ a b, DifferentiableAt ℝ (fun y => hessianMatrix g f y a b) x := fun a b =>
    ((contDiffOn_hessianMatrix hU hg hf a b).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have dYc : ∀ a, DifferentiableAt ℝ (fun y => Y y a) x := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).differentiableAt.comp x dY
  have dZc : ∀ b, DifferentiableAt ℝ (fun y => Z y b) x := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).differentiableAt.comp x dZ
  have hform_eq : (fun y => dotProduct (Y y) (hessianMatrix g f y *ᵥ Z y)) =
      fun y => ∑ a : Fin n, ∑ b : Fin n, Y y a * (hessianMatrix g f y a b * Z y b) := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hform_eq, fderiv_real_eq_sum_pderiv]
  have hp : ∀ k : Fin n,
      pderiv (fun y => ∑ a : Fin n, ∑ b : Fin n, Y y a * (hessianMatrix g f y a b * Z y b)) k x =
        ∑ a : Fin n, ∑ b : Fin n,
          (pderiv (fun y => Y y a) k x * hessianMatrix g f x a b * Z x b +
           Y x a * pderiv (fun y => hessianMatrix g f y a b) k x * Z x b +
           Y x a * hessianMatrix g f x a b * pderiv (fun y => Z y b) k x) := by
    intro k
    rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (dYc a).fun_mul ((dH a b).fun_mul (dZc b)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pderiv_sum Finset.univ (fun b _ => (dYc a).fun_mul ((dH a b).fun_mul (dZc b)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_mul (dYc a) ((dH a b).fun_mul (dZc b)) k, pderiv_mul (dH a b) (dZc b) k]
    ring
  simp_rw [hp]
  have hR1 : dotProduct (covDeriv g X Y x) (hessianMatrix g f x *ᵥ Z x) =
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ k : Fin n, X x k * pderiv (fun y => Y y a) k x) * (hessianMatrix g f x a b * Z x b)) +
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ k : Fin n, ∑ j : Fin n, christoffel g x a k j * X x k * Y x j) *
          (hessianMatrix g f x a b * Z x b)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, covDeriv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_apply_coord dY a, add_mul]
  have hR2 : dotProduct (Y x) (hessianMatrix g f x *ᵥ covDeriv g X Z x) =
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (hessianMatrix g f x a b * ∑ k : Fin n, X x k * pderiv (fun y => Z y b) k x)) +
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (hessianMatrix g f x a b *
          ∑ k : Fin n, ∑ j : Fin n, christoffel g x b k j * X x k * Z x j)) := by
    simp only [dotProduct, Matrix.mulVec, covDeriv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_apply_coord dZ b]
    ring
  have hLsplit :
      ∑ k : Fin n, X x k * ∑ a : Fin n, ∑ b : Fin n,
        (pderiv (fun y => Y y a) k x * hessianMatrix g f x a b * Z x b +
         Y x a * pderiv (fun y => hessianMatrix g f y a b) k x * Z x b +
         Y x a * hessianMatrix g f x a b * pderiv (fun y => Z y b) k x) =
      (∑ k : Fin n, X x k * ∑ a : Fin n, ∑ b : Fin n,
        pderiv (fun y => Y y a) k x * hessianMatrix g f x a b * Z x b) +
      (∑ k : Fin n, X x k * ∑ a : Fin n, ∑ b : Fin n,
        Y x a * pderiv (fun y => hessianMatrix g f y a b) k x * Z x b) +
      (∑ k : Fin n, X x k * ∑ a : Fin n, ∑ b : Fin n,
        Y x a * hessianMatrix g f x a b * pderiv (fun y => Z y b) k x) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hpart_dY :
      ∑ k : Fin n, X x k * (∑ a : Fin n, ∑ b : Fin n,
        pderiv (fun y => Y y a) k x * hessianMatrix g f x a b * Z x b) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ k : Fin n, X x k * pderiv (fun y => Y y a) k x) *
          (hessianMatrix g f x a b * Z x b) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hpart_dZ :
      ∑ k : Fin n, X x k * (∑ a : Fin n, ∑ b : Fin n,
        Y x a * hessianMatrix g f x a b * pderiv (fun y => Z y b) k x) =
      ∑ a : Fin n, ∑ b : Fin n,
        Y x a * (hessianMatrix g f x a b * ∑ k : Fin n, X x k * pderiv (fun y => Z y b) k x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hpart_dH :
      ∑ k : Fin n, X x k * (∑ a : Fin n, ∑ b : Fin n,
        Y x a * pderiv (fun y => hessianMatrix g f y a b) k x * Z x b) =
      covDerivHessian g f x (X x) (Y x) (Z x) +
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ k : Fin n, ∑ j : Fin n, christoffel g x a k j * X x k * Y x j) *
          (hessianMatrix g f x a b * Z x b)) +
      (∑ a : Fin n, ∑ b : Fin n,
        Y x a * (hessianMatrix g f x a b *
          ∑ k : Fin n, ∑ j : Fin n, christoffel g x b k j * X x k * Z x j)) := by
    have hexp : ∀ k a b, pderiv (fun y => hessianMatrix g f y a b) k x =
        covDerivHessianComp g f x k a b +
        (∑ m : Fin n, christoffel g x m k a * hessianMatrix g f x m b) +
        (∑ m : Fin n, christoffel g x m k b * hessianMatrix g f x a m) := by
      intro k a b; unfold covDerivHessianComp; ring
    have h1 :
        ∑ k : Fin n, X x k * (∑ a : Fin n, ∑ b : Fin n,
          Y x a * pderiv (fun y => hessianMatrix g f y a b) k x * Z x b) =
        (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          covDerivHessianComp g f x k a b * X x k * Y x a * Z x b) +
        (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
          X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b) +
        (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
          X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hexp k a b]
      have hdistrib :
          X x k * (Y x a * (covDerivHessianComp g f x k a b +
            (∑ m : Fin n, christoffel g x m k a * hessianMatrix g f x m b) +
            (∑ m : Fin n, christoffel g x m k b * hessianMatrix g f x a m)) * Z x b) =
          covDerivHessianComp g f x k a b * X x k * Y x a * Z x b +
          (∑ m : Fin n, X x k * Y x a * Z x b * christoffel g x m k a *
            hessianMatrix g f x m b) +
          (∑ m : Fin n, X x k * Y x a * Z x b * christoffel g x m k b *
            hessianMatrix g f x a m) := by
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · congr 1
          · ring
          · refine Finset.sum_congr rfl fun m _ => by ring
        · refine Finset.sum_congr rfl fun m _ => by ring
      exact hdistrib
    rw [h1]
    have hterm1_eq :
        ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
          X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b =
        ∑ m : Fin n, ∑ b : Fin n,
          (∑ k : Fin n, ∑ a : Fin n, christoffel g x m k a * X x k * Y x a) *
            (hessianMatrix g f x m b * Z x b) := by
      calc ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
            X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b
          = ∑ k : Fin n, ∑ a : Fin n, ∑ m : Fin n, ∑ b : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ m : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b :=
            Finset.sum_comm
        _ = ∑ m : Fin n, ∑ k : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ a : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k a * hessianMatrix g f x m b := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ m : Fin n, ∑ b : Fin n,
              (∑ k : Fin n, ∑ a : Fin n, christoffel g x m k a * X x k * Y x a) *
                (hessianMatrix g f x m b * Z x b) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    have hterm2_eq :
        ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
          X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m =
        ∑ a : Fin n, ∑ m : Fin n,
          Y x a * (hessianMatrix g f x a m *
            ∑ k : Fin n, ∑ b : Fin n, christoffel g x m k b * X x k * Z x b) := by
      calc ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n,
            X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m
          = ∑ a : Fin n, ∑ k : Fin n, ∑ b : Fin n, ∑ m : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m :=
            Finset.sum_comm
        _ = ∑ a : Fin n, ∑ k : Fin n, ∑ m : Fin n, ∑ b : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ m : Fin n, ∑ k : Fin n, ∑ b : Fin n,
              X x k * Y x a * Z x b * christoffel g x m k b * hessianMatrix g f x a m := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ m : Fin n,
              Y x a * (hessianMatrix g f x a m *
                ∑ k : Fin n, ∑ b : Fin n, christoffel g x m k b * X x k * Z x b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hterm1_eq, hterm2_eq]
    rfl
  rw [hLsplit, hpart_dY, hpart_dZ, hpart_dH, hR1, hR2]
  ring

lemma ricci_identity_comp {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) {x : Vec n} (hx : x ∈ U) (i j k : Fin n) :
    covDerivHessianComp g f x i j k - covDerivHessianComp g f x j i k =
      - ∑ l : Fin n, riemannComp g x l k i j * pderiv f l x := by
  have hdf : ∀ m, ContDiffOn ℝ 2 (pderiv f m) U := fun m =>
    contDiffOn_pderiv (k := 2) hU hf m
  have hd2f : ∀ m r, DifferentiableAt ℝ (pderiv (pderiv f r) m) x := fun m r =>
    ((contDiffOn_pderiv (k := 1) hU (hdf r) m).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have dG : ∀ l m r, DifferentiableAt ℝ (fun y => christoffel g y l m r) x := fun l m r =>
    ((contDiffOn_christoffel hU hg l m r).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have ddf : ∀ l, DifferentiableAt ℝ (pderiv f l) x := fun l =>
    ((hdf l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hpdH : ∀ p q r : Fin n,
      pderiv (fun y => hessianMatrix g f y q r) p x =
        pderiv (pderiv (pderiv f r) q) p x -
          ∑ l : Fin n, (pderiv (fun y => christoffel g y l q r) p x * pderiv f l x +
            christoffel g x l q r * pderiv (pderiv f l) p x) := by
    intro p q r
    have heq : (fun y => hessianMatrix g f y q r) =
        fun y => pderiv (pderiv f r) q y - ∑ l : Fin n, christoffel g y l q r * pderiv f l y := by
      ext y; simp [hessianMatrix]
    rw [heq, pderiv_sub (hd2f q r) (DifferentiableAt.fun_sum fun l _ => (dG l q r).fun_mul (ddf l))]
    congr 1
    rw [pderiv_sum Finset.univ (fun l _ => (dG l q r).fun_mul (ddf l))]
    exact Finset.sum_congr rfl fun l _ => pderiv_mul (dG l q r) (ddf l) p
  have h3comm : pderiv (pderiv (pderiv f k) j) i x = pderiv (pderiv (pderiv f k) i) j x :=
    pderiv_pderiv_comm ((hdf k).contDiffAt (hU.mem_nhds hx)) i j
  have hGij : ∀ m, christoffel g x m i j = christoffel g x m j i :=
    fun m => christoffel_symm hU hg hx m i j
  have hexp1 :
      covDerivHessianComp g f x i j k =
        pderiv (pderiv (pderiv f k) j) i x -
        (∑ l : Fin n, pderiv (fun y => christoffel g y l j k) i x * pderiv f l x) -
        (∑ l : Fin n, christoffel g x l j k * pderiv (pderiv f l) i x) -
        (∑ m : Fin n, christoffel g x m i j * hessianMatrix g f x m k) -
        (∑ m : Fin n, christoffel g x m i k * pderiv (pderiv f m) j x) +
        (∑ m : Fin n, ∑ l : Fin n,
          christoffel g x m i k * christoffel g x l j m * pderiv f l x) := by
    unfold covDerivHessianComp
    rw [hpdH i j k, Finset.sum_add_distrib]
    have hHjm :
        ∑ m : Fin n, christoffel g x m i k * hessianMatrix g f x j m =
          (∑ m : Fin n, christoffel g x m i k * pderiv (pderiv f m) j x) -
          (∑ m : Fin n, ∑ l : Fin n,
            christoffel g x m i k * christoffel g x l j m * pderiv f l x) := by
      simp only [hessianMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hHjm]
    ring
  have hexp2 :
      covDerivHessianComp g f x j i k =
        pderiv (pderiv (pderiv f k) i) j x -
        (∑ l : Fin n, pderiv (fun y => christoffel g y l i k) j x * pderiv f l x) -
        (∑ l : Fin n, christoffel g x l i k * pderiv (pderiv f l) j x) -
        (∑ m : Fin n, christoffel g x m j i * hessianMatrix g f x m k) -
        (∑ m : Fin n, christoffel g x m j k * pderiv (pderiv f m) i x) +
        (∑ m : Fin n, ∑ l : Fin n,
          christoffel g x m j k * christoffel g x l i m * pderiv f l x) := by
    unfold covDerivHessianComp
    rw [hpdH j i k, Finset.sum_add_distrib]
    have hHim :
        ∑ m : Fin n, christoffel g x m j k * hessianMatrix g f x i m =
          (∑ m : Fin n, christoffel g x m j k * pderiv (pderiv f m) i x) -
          (∑ m : Fin n, ∑ l : Fin n,
            christoffel g x m j k * christoffel g x l i m * pderiv f l x) := by
      simp only [hessianMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hHim]
    ring
  rw [hexp1, hexp2, h3comm]
  have hcancel_H :
      ∑ m : Fin n, christoffel g x m i j * hessianMatrix g f x m k =
        ∑ m : Fin n, christoffel g x m j i * hessianMatrix g f x m k := by
    refine Finset.sum_congr rfl fun m _ => by rw [hGij m]
  rw [hcancel_H]
  have hquad1 :
      ∑ m : Fin n, ∑ l : Fin n, christoffel g x m i k * christoffel g x l j m * pderiv f l x =
        ∑ l : Fin n, (∑ m : Fin n, christoffel g x l j m * christoffel g x m i k) *
          pderiv f l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hquad2 :
      ∑ m : Fin n, ∑ l : Fin n, christoffel g x m j k * christoffel g x l i m * pderiv f l x =
        ∑ l : Fin n, (∑ m : Fin n, christoffel g x l i m * christoffel g x m j k) *
          pderiv f l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hquad1, hquad2]
  have hrhs :
      - ∑ l : Fin n, riemannComp g x l k i j * pderiv f l x =
        -(∑ l : Fin n, pderiv (fun y => christoffel g y l j k) i x * pderiv f l x) +
        (∑ l : Fin n, pderiv (fun y => christoffel g y l i k) j x * pderiv f l x) +
        (∑ l : Fin n, (∑ m : Fin n, christoffel g x l j m * christoffel g x m i k) *
          pderiv f l x) -
        (∑ l : Fin n, (∑ m : Fin n, christoffel g x l i m * christoffel g x m j k) *
          pderiv f l x) := by
    unfold riemannComp
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hrhs]
  ring

lemma ricci_identity {U : Set (Vec n)} {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    (hf : ContDiffOn ℝ 3 f U) {x : Vec n} (hx : x ∈ U) (u v w : Vec n) :
    covDerivHessian g f x u v w - covDerivHessian g f x v u w =
      - riemannForm g x u v w (grad g f x) := by
  have hpos := hg.2 x hx
  have hT := isHermitian_of_posDef hpos
  have hmul := mul_inv_of_posDef hpos
  have hgrad : ∀ l : Fin n, ∑ a : Fin n, g x a l * grad g f x a = pderiv f l x := by
    intro l
    calc ∑ a : Fin n, g x a l * grad g f x a
        = ∑ a : Fin n, g x l a * grad g f x a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hgl : g x a l = g x l a := congrFun (congrFun hT l) a
          rw [hgl]
      _ = (g x *ᵥ ((g x)⁻¹ *ᵥ fun j => pderiv f j x)) l := by
          rfl
      _ = pderiv f l x := by
          rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hR : riemannForm g x u v w (grad g f x) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (∑ l : Fin n, riemannComp g x l k i j * pderiv f l x) * u i * v j * w k := by
    unfold riemannForm
    calc ∑ a : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          g x a l * riemannComp g x l k i j * u i * v j * w k * grad g f x a
        = ∑ l : Fin n, ∑ a : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            g x a l * riemannComp g x l k i j * u i * v j * w k * grad g f x a :=
          Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            g x a l * riemannComp g x l k i j * u i * v j * w k * grad g f x a := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n,
            g x a l * riemannComp g x l k i j * u i * v j * w k * grad g f x a := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
            g x a l * riemannComp g x l k i j * u i * v j * w k * grad g f x a := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hgrad l, Finset.mul_sum]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            riemannComp g x l k i j * pderiv f l x * u i * v j * w k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (∑ l : Fin n, riemannComp g x l k i j * pderiv f l x) * u i * v j * w k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.sum_mul]
  rw [hR]
  unfold covDerivHessian
  have hswap :
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        covDerivHessianComp g f x k i j * v k * u i * w j =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        covDerivHessianComp g f x j i k * u i * v j * w k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hcomp := ricci_identity_comp hU hg hf hx i j k
  calc covDerivHessianComp g f x i j k * u i * v j * w k -
        covDerivHessianComp g f x j i k * u i * v j * w k
      = (covDerivHessianComp g f x i j k - covDerivHessianComp g f x j i k) *
          u i * v j * w k := by ring
    _ = - ((∑ l : Fin n, riemannComp g x l k i j * pderiv f l x) * u i * v j * w k) := by
        rw [hcomp]; ring

lemma covDerivHessian_sum_left {ι : Type*} (s : Finset ι)
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) (x : Vec n)
    (u : ι → Vec n) (v w : Vec n) :
    covDerivHessian g f x (∑ a ∈ s, u a) v w = ∑ a ∈ s, covDerivHessian g f x (u a) v w := by
  unfold covDerivHessian
  simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a ∈ s,
        covDerivHessianComp g f x k i j * u a k * v i * w j
      = ∑ k : Fin n, ∑ i : Fin n, ∑ a ∈ s, ∑ j : Fin n,
          covDerivHessianComp g f x k i j * u a k * v i * w j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ a ∈ s, ∑ i : Fin n, ∑ j : Fin n,
          covDerivHessianComp g f x k i j * u a k * v i * w j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          covDerivHessianComp g f x k i j * u a k * v i * w j := Finset.sum_comm

lemma covDerivHessian_smul_left (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ)
    (x : Vec n) (c : ℝ) (u v w : Vec n) :
    covDerivHessian g f x (c • u) v w = c * covDerivHessian g f x u v w := by
  unfold covDerivHessian
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma covDerivHessian_zero_left (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ)
    (x v w : Vec n) : covDerivHessian g f x 0 v w = 0 := by
  simp [covDerivHessian]

lemma covDerivHessian_zero_mid (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ)
    (x u w : Vec n) : covDerivHessian g f x u 0 w = 0 := by
  simp [covDerivHessian]

end Connection

/-! ### Section 6: Core involutivity characterization for `T^{<lam}` and `T^{>lam}` -/

section CoreCharacterization

variable {n : ℕ}

lemma covDeriv_zero_orthog {U V : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam)
    {X W : Vec n → Vec n} (hW : ContDiffOn ℝ 1 W V)
    (hW_mem : ∀ y ∈ V, W y ∈ subbundleLt g f lam y)
    {x : Vec n} (hx : x ∈ V) (hWx : W x = 0)
    {z : Vec n} (hz : z ∈ subbundleGt g f lam x) :
    metricInner g x (covDeriv g X W x) z = 0 := by
  let Z : Vec n → Vec n := fun y => projGt g f lam y *ᵥ z
  have dW : DifferentiableAt ℝ W x :=
    (hW.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
  have dZ : DifferentiableAt ℝ Z x :=
    ((contDiffOn_projGt_mulVec hU hg hf hno z).contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt
      (by norm_num)
  have hZx : Z x = z := projGt_mulVec_eq_self hU hg hf hno (hVU hx) hz
  have hzero_eq : (fun y => metricInner g y (W y) (Z y)) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact subbundleLt_orthog_subbundleGt hU hg hf (hVU hy) (hW_mem y hy)
      (projGt_mulVec_mem hU hg hf hno (hVU hy) z)
  have hfd : fderiv ℝ (fun y => metricInner g y (W y) (Z y)) x (X x) = 0 := by
    rw [hzero_eq.fderiv_eq]; simp
  rw [covDeriv_metricCompat hU hg (hVU hx) dW dZ, hWx, hZx] at hfd
  simpa [metricInner] using hfd

lemma shape_eigen_identity {U V : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam)
    {X Y : Vec n → Vec n} (hY : ContDiffOn ℝ 1 Y V)
    (hY_mem : ∀ y ∈ V, Y y ∈ subbundleLt g f lam y)
    {x : Vec n} (hx : x ∈ V) {α' β : ℝ} {z : Vec n}
    (hYx : hessianOp g f x *ᵥ Y x = α' • Y x)
    (hβ : lam < β) (hz : hessianOp g f x *ᵥ z = β • z) :
    (β - α') * metricInner g x (covDeriv g X Y x) z =
      - covDerivHessian g f x (X x) (Y x) z := by
  let Z : Vec n → Vec n := fun y => projGt g f lam y *ᵥ z
  have dY : DifferentiableAt ℝ Y x :=
    (hY.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
  have dZ : DifferentiableAt ℝ Z x :=
    ((contDiffOn_projGt_mulVec hU hg hf hno z).contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt
      (by norm_num)
  have hz_mem : z ∈ subbundleGt g f lam x := Submodule.subset_span ⟨β, hβ, hz⟩
  have hZx : Z x = z := projGt_mulVec_eq_self hU hg hf hno (hVU hx) hz_mem
  have hzero1 : (fun y => metricInner g y (Y y) (Z y)) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact subbundleLt_orthog_subbundleGt hU hg hf (hVU hy) (hY_mem y hy)
      (projGt_mulVec_mem hU hg hf hno (hVU hy) z)
  have heq1 :
      metricInner g x (covDeriv g X Y x) z + metricInner g x (Y x) (covDeriv g X Z x) = 0 := by
    have hfd : fderiv ℝ (fun y => metricInner g y (Y y) (Z y)) x (X x) = 0 := by
      rw [hzero1.fderiv_eq]; simp
    rw [covDeriv_metricCompat hU hg (hVU hx) dY dZ, hZx] at hfd
    exact hfd
  have hzero2 : (fun y => dotProduct (Y y) (hessianMatrix g f y *ᵥ Z y)) =ᶠ[nhds x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    have hmul := mul_inv_of_posDef (hg.2 y (hVU hy))
    have hH : g y *ᵥ (hessianOp g f y *ᵥ Z y) = hessianMatrix g f y *ᵥ Z y := by
      simp only [hessianOp]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    calc dotProduct (Y y) (hessianMatrix g f y *ᵥ Z y)
        = metricInner g y (Y y) (hessianOp g f y *ᵥ Z y) := by
          unfold metricInner; rw [hH]
      _ = metricInner g y (hessianOp g f y *ᵥ Y y) (Z y) :=
          (hessianOp_selfAdjoint hU hg hf (hVU hy) (Y y) (Z y)).symm
      _ = 0 := subbundleLt_orthog_subbundleGt hU hg hf (hVU hy)
          (hessianOp_maps_subbundleLt (hY_mem y hy))
          (projGt_mulVec_mem hU hg hf hno (hVU hy) z)
  have heq2 : covDerivHessian g f x (X x) (Y x) z +
      dotProduct (covDeriv g X Y x) (hessianMatrix g f x *ᵥ z) +
      dotProduct (Y x) (hessianMatrix g f x *ᵥ covDeriv g X Z x) = 0 := by
    have hfd : fderiv ℝ (fun y => dotProduct (Y y) (hessianMatrix g f y *ᵥ Z y)) x (X x) = 0 := by
      rw [hzero2.fderiv_eq]; simp
    rw [covDeriv_hessianForm hU hg hf (hVU hx) dY dZ, hZx] at hfd
    exact hfd
  have hmul := mul_inv_of_posDef (hg.2 x (hVU hx))
  have hterm1 : dotProduct (covDeriv g X Y x) (hessianMatrix g f x *ᵥ z) =
      β * metricInner g x (covDeriv g X Y x) z := by
    have hHz : hessianMatrix g f x *ᵥ z = g x *ᵥ (hessianOp g f x *ᵥ z) := by
      simp only [hessianOp]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    rw [hHz, hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rfl
  have hterm2 : dotProduct (Y x) (hessianMatrix g f x *ᵥ covDeriv g X Z x) =
      α' * metricInner g x (Y x) (covDeriv g X Z x) := by
    have hH : hessianMatrix g f x *ᵥ covDeriv g X Z x =
        g x *ᵥ (hessianOp g f x *ᵥ covDeriv g X Z x) := by
      simp only [hessianOp]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    calc dotProduct (Y x) (hessianMatrix g f x *ᵥ covDeriv g X Z x)
        = metricInner g x (Y x) (hessianOp g f x *ᵥ covDeriv g X Z x) := by
          unfold metricInner; rw [hH]
      _ = metricInner g x (hessianOp g f x *ᵥ Y x) (covDeriv g X Z x) :=
          (hessianOp_selfAdjoint hU hg hf (hVU hx) (Y x) (covDeriv g X Z x)).symm
      _ = α' * metricInner g x (Y x) (covDeriv g X Z x) := by
          rw [hYx, metricInner_smul_left]
  rw [hterm1, hterm2] at heq2
  have hsub : metricInner g x (Y x) (covDeriv g X Z x) =
      - metricInner g x (covDeriv g X Y x) z := by linarith
  rw [hsub] at heq2
  linarith

theorem isInvolutiveOn_subbundleLt_iff {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) :
    IsInvolutiveOn U (subbundleLt g f lam) ↔ IntegrabilityCondLt U g f lam := by
  constructor
  · intro hinv x hx v w z α α' β hα hα' hβ hv hw hz
    let X : Vec n → Vec n := fun y => projLt g f lam y *ᵥ v
    let Y : Vec n → Vec n := fun y => projLt g f lam y *ᵥ w
    have hX_C1 : ContDiffOn ℝ 1 X U := contDiffOn_projLt_mulVec hU hg hf hno v
    have hY_C1 : ContDiffOn ℝ 1 Y U := contDiffOn_projLt_mulVec hU hg hf hno w
    have hX_mem : ∀ y ∈ U, X y ∈ subbundleLt g f lam y :=
      fun y hy => projLt_mulVec_mem hU hg hf hno hy v
    have hY_mem : ∀ y ∈ U, Y y ∈ subbundleLt g f lam y :=
      fun y hy => projLt_mulVec_mem hU hg hf hno hy w
    have hXx : X x = v := projLt_mulVec_lt hU hg hf hno hx hα hv
    have hYx : Y x = w := projLt_mulVec_lt hU hg hf hno hx hα' hw
    have hbr_mem : lieBracket X Y x ∈ subbundleLt g f lam x :=
      hinv U hU Subset.rfl X Y hX_C1 hY_C1 hX_mem hY_mem x hx
    have hbr_orth : metricInner g x (lieBracket X Y x) z = 0 :=
      subbundleLt_orthog_subbundleGt hU hg hf hx hbr_mem (Submodule.subset_span ⟨β, hβ, hz⟩)
    rw [← covDeriv_torsionFree hU hg X Y hx, metricInner_sub_left] at hbr_orth
    have h1 := shape_eigen_identity (X := X) hU hU Subset.rfl hg hf hno hY_C1 hY_mem hx
      (show hessianOp g f x *ᵥ Y x = α' • Y x by rw [hYx]; exact hw) hβ hz
    have h2 := shape_eigen_identity (X := Y) hU hU Subset.rfl hg hf hno hX_C1 hX_mem hx
      (show hessianOp g f x *ᵥ X x = α • X x by rw [hXx]; exact hv) hβ hz
    rw [hXx, hYx] at h1 h2
    have hricci := ricci_identity hU hg hf hx v w z
    have hsym : (β - α') * covDerivHessian g f x w v z -
        (β - α) * covDerivHessian g f x v w z = 0 := by
      have heq_cd : metricInner g x (covDeriv g X Y x) z =
          metricInner g x (covDeriv g Y X x) z := by linarith
      rw [heq_cd] at h1
      have hC1 : covDerivHessian g f x v w z =
          - ((β - α') * metricInner g x (covDeriv g Y X x) z) := by linarith
      have hC2 : covDerivHessian g f x w v z =
          - ((β - α) * metricInner g x (covDeriv g Y X x) z) := by linarith
      rw [hC1, hC2]
      ring
    have hC2 : covDerivHessian g f x w v z =
        covDerivHessian g f x v w z + riemannForm g x v w z (grad g f x) := by linarith
    rw [hC2] at hsym
    calc (α - α') * covDerivHessian g f x v w z +
            (β - α') * riemannForm g x v w z (grad g f x)
        = (β - α') * (covDerivHessian g f x v w z + riemannForm g x v w z (grad g f x)) -
            (β - α) * covDerivHessian g f x v w z := by ring
      _ = 0 := hsym
  · intro hcond V hV hVU X Y hX_C1 hY_C1 hX_mem hY_mem x hx
    rw [mem_subbundleLt_iff_orthog_gt hU hg hf hno (hVU hx)]
    intro z β hβ hz
    have hpos := hg.2 x (hVU hx)
    have hH := hessianMatrix_symm hU hg hf (hVU hx)
    obtain ⟨e, ν, heig, horth, hexpand⟩ := exists_g_orthonormal_eigenbasis hpos hH
    classical
    let S_lt : Finset (Fin n) := Finset.univ.filter (fun j => ν j < lam)
    have hdecomp_lt : ∀ u ∈ subbundleLt g f lam x,
        u = ∑ j ∈ S_lt, metricInner g x u (e j) • e j := by
      intro u hu
      conv_lhs => rw [hexpand u]
      have hsub : S_lt ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hν_gt : lam < ν j := lt_of_le_of_ne hj (by
          intro hEq
          have hej : e j = 0 := hno x (hVU hx) (e j) (by simpa [hessianOp, hEq.symm] using heig j)
          have h1 := horth j j
          simp [hej] at h1)
        have h0 : dotProduct u (g x *ᵥ e j) = 0 :=
          subbundleLt_orthog_subbundleGt hU hg hf (hVU hx) hu
            (Submodule.subset_span ⟨ν j, hν_gt, heig j⟩)
        simp [h0])]
      rfl
    let a : Fin n → ℝ := fun i => metricInner g x (X x) (e i)
    let b : Fin n → ℝ := fun j => metricInner g x (Y x) (e j)
    have hXx_eq : X x = ∑ i ∈ S_lt, a i • e i := hdecomp_lt (X x) (hX_mem x hx)
    have hYx_eq : Y x = ∑ j ∈ S_lt, b j • e j := hdecomp_lt (Y x) (hY_mem x hx)
    let E : Fin n → Vec n → Vec n := fun j y => projLt g f lam y *ᵥ e j
    have hE_C1 : ∀ j, ContDiffOn ℝ 1 (E j) V := fun j =>
      (contDiffOn_projLt_mulVec hU hg hf hno (e j)).mono hVU
    have hE_diff : ∀ j, DifferentiableAt ℝ (E j) x := fun j =>
      ((hE_C1 j).contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
    have hE_mem : ∀ j, ∀ y ∈ V, E j y ∈ subbundleLt g f lam y := fun j y hy =>
      projLt_mulVec_mem hU hg hf hno (hVU hy) (e j)
    have hEx : ∀ j ∈ S_lt, E j x = e j := fun j hj =>
      projLt_mulVec_lt hU hg hf hno (hVU hx) (Finset.mem_filter.mp hj).2 (heig j)
    have hXY : metricInner g x (covDeriv g X Y x) z =
        ∑ j ∈ S_lt, b j * metricInner g x (covDeriv g X (E j) x) z := by
      let W : Vec n → Vec n := fun y => Y y - ∑ j ∈ S_lt, b j • E j y
      have hW_C1 : ContDiffOn ℝ 1 W V :=
        hY_C1.sub (ContDiffOn.sum fun j _ => contDiffOn_const.fun_smul (hE_C1 j))
      have hW_mem : ∀ y ∈ V, W y ∈ subbundleLt g f lam y := fun y hy =>
        Submodule.sub_mem _ (hY_mem y hy)
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hE_mem j y hy))
      have hWx : W x = 0 := by
        simp only [W]
        have hsum_eq : ∑ j ∈ S_lt, b j • E j x = Y x := by
          rw [hYx_eq]
          exact Finset.sum_congr rfl fun j hj => by rw [hEx j hj]
        rw [hsum_eq, sub_self]
      have hW0 := covDeriv_zero_orthog (X := X) hU hV hVU hg hf hno hW_C1 hW_mem hx hWx
        (Submodule.subset_span ⟨β, hβ, hz⟩)
      have dY : DifferentiableAt ℝ Y x :=
        (hY_C1.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
      have dSum : DifferentiableAt ℝ (fun y => ∑ j ∈ S_lt, b j • E j y) x :=
        DifferentiableAt.fun_sum fun j _ => (hE_diff j).const_smul (b j)
      have hcdW : covDeriv g X W x =
          covDeriv g X Y x - ∑ j ∈ S_lt, b j • covDeriv g X (E j) x := by
        rw [covDeriv_sub_right g X Y (fun y => ∑ j ∈ S_lt, b j • E j y) dY dSum,
          covDeriv_sum_right S_lt g X (fun j y => b j • E j y)
            (fun j _ => (hE_diff j).const_smul (b j))]
        congr 1
        exact Finset.sum_congr rfl fun j _ => covDeriv_smul_right g X (E j) (b j) (hE_diff j)
      rw [hcdW, metricInner_sub_left, metricInner_sum_left] at hW0
      simp_rw [metricInner_smul_left] at hW0
      linarith
    have hYX : metricInner g x (covDeriv g Y X x) z =
        ∑ i ∈ S_lt, a i * metricInner g x (covDeriv g Y (E i) x) z := by
      let W : Vec n → Vec n := fun y => X y - ∑ i ∈ S_lt, a i • E i y
      have hW_C1 : ContDiffOn ℝ 1 W V :=
        hX_C1.sub (ContDiffOn.sum fun i _ => contDiffOn_const.fun_smul (hE_C1 i))
      have hW_mem : ∀ y ∈ V, W y ∈ subbundleLt g f lam y := fun y hy =>
        Submodule.sub_mem _ (hX_mem y hy)
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hE_mem i y hy))
      have hWx : W x = 0 := by
        simp only [W]
        have hsum_eq : ∑ i ∈ S_lt, a i • E i x = X x := by
          rw [hXx_eq]
          exact Finset.sum_congr rfl fun i hi => by rw [hEx i hi]
        rw [hsum_eq, sub_self]
      have hW0 := covDeriv_zero_orthog (X := Y) hU hV hVU hg hf hno hW_C1 hW_mem hx hWx
        (Submodule.subset_span ⟨β, hβ, hz⟩)
      have dX : DifferentiableAt ℝ X x :=
        (hX_C1.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
      have dSum : DifferentiableAt ℝ (fun y => ∑ i ∈ S_lt, a i • E i y) x :=
        DifferentiableAt.fun_sum fun i _ => (hE_diff i).const_smul (a i)
      have hcdW : covDeriv g Y W x =
          covDeriv g Y X x - ∑ i ∈ S_lt, a i • covDeriv g Y (E i) x := by
        rw [covDeriv_sub_right g Y X (fun y => ∑ i ∈ S_lt, a i • E i y) dX dSum,
          covDeriv_sum_right S_lt g Y (fun i y => a i • E i y)
            (fun i _ => (hE_diff i).const_smul (a i))]
        congr 1
        exact Finset.sum_congr rfl fun i _ => covDeriv_smul_right g Y (E i) (a i) (hE_diff i)
      rw [hcdW, metricInner_sub_left, metricInner_sum_left] at hW0
      simp_rw [metricInner_smul_left] at hW0
      linarith
    have hXY_eval : ∀ j ∈ S_lt,
        metricInner g x (covDeriv g X (E j) x) z =
          - ∑ i ∈ S_lt, a i * (covDerivHessian g f x (e i) (e j) z / (β - ν j)) := by
      intro j hj
      have hνj : ν j < lam := (Finset.mem_filter.mp hj).2
      have hpos_d : β - ν j ≠ 0 := ne_of_gt (sub_pos.mpr (hνj.trans hβ))
      have hsh := shape_eigen_identity (X := X) hU hV hVU hg hf hno (hE_C1 j) (hE_mem j) hx
        (by rw [hEx j hj]; exact heig j) hβ hz
      rw [hEx j hj, hXx_eq, covDerivHessian_sum_left] at hsh
      simp_rw [covDerivHessian_smul_left] at hsh
      have hdiv : metricInner g x (covDeriv g X (E j) x) z =
          - (∑ i ∈ S_lt, a i * covDerivHessian g f x (e i) (e j) z) / (β - ν j) := by
        rw [eq_div_iff hpos_d, mul_comm]
        exact hsh
      rw [hdiv, neg_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hYX_eval : ∀ i ∈ S_lt,
        metricInner g x (covDeriv g Y (E i) x) z =
          - ∑ j ∈ S_lt, b j * (covDerivHessian g f x (e j) (e i) z / (β - ν i)) := by
      intro i hi
      have hνi : ν i < lam := (Finset.mem_filter.mp hi).2
      have hpos_d : β - ν i ≠ 0 := ne_of_gt (sub_pos.mpr (hνi.trans hβ))
      have hsh := shape_eigen_identity (X := Y) hU hV hVU hg hf hno (hE_C1 i) (hE_mem i) hx
        (by rw [hEx i hi]; exact heig i) hβ hz
      rw [hEx i hi, hYx_eq, covDerivHessian_sum_left] at hsh
      simp_rw [covDerivHessian_smul_left] at hsh
      have hdiv : metricInner g x (covDeriv g Y (E i) x) z =
          - (∑ j ∈ S_lt, b j * covDerivHessian g f x (e j) (e i) z) / (β - ν i) := by
        rw [eq_div_iff hpos_d, mul_comm]
        exact hsh
      rw [hdiv, neg_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [← covDeriv_torsionFree hU hg X Y (hVU hx), metricInner_sub_left, hXY, hYX]
    have h1 : ∑ j ∈ S_lt, b j * metricInner g x (covDeriv g X (E j) x) z =
        - ∑ i ∈ S_lt, ∑ j ∈ S_lt,
          a i * b j * (covDerivHessian g f x (e i) (e j) z / (β - ν j)) := by
      calc ∑ j ∈ S_lt, b j * metricInner g x (covDeriv g X (E j) x) z
          = ∑ j ∈ S_lt, b j *
              (- ∑ i ∈ S_lt, a i * (covDerivHessian g f x (e i) (e j) z / (β - ν j))) :=
            Finset.sum_congr rfl fun j hj => by rw [hXY_eval j hj]
        _ = - ∑ j ∈ S_lt, ∑ i ∈ S_lt,
              a i * b j * (covDerivHessian g f x (e i) (e j) z / (β - ν j)) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = - ∑ i ∈ S_lt, ∑ j ∈ S_lt,
              a i * b j * (covDerivHessian g f x (e i) (e j) z / (β - ν j)) := by
            rw [Finset.sum_comm]
    have h2 : ∑ i ∈ S_lt, a i * metricInner g x (covDeriv g Y (E i) x) z =
        - ∑ i ∈ S_lt, ∑ j ∈ S_lt,
          a i * b j * (covDerivHessian g f x (e j) (e i) z / (β - ν i)) := by
      calc ∑ i ∈ S_lt, a i * metricInner g x (covDeriv g Y (E i) x) z
          = ∑ i ∈ S_lt, a i *
              (- ∑ j ∈ S_lt, b j * (covDerivHessian g f x (e j) (e i) z / (β - ν i))) :=
            Finset.sum_congr rfl fun i hi => by rw [hYX_eval i hi]
        _ = - ∑ i ∈ S_lt, ∑ j ∈ S_lt,
              a i * b j * (covDerivHessian g f x (e j) (e i) z / (β - ν i)) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    suffices hterm : ∀ i ∈ S_lt, ∀ j ∈ S_lt,
        covDerivHessian g f x (e i) (e j) z / (β - ν j) =
          covDerivHessian g f x (e j) (e i) z / (β - ν i) by
      have heq_sums :
          ∑ i ∈ S_lt, ∑ j ∈ S_lt,
            a i * b j * (covDerivHessian g f x (e i) (e j) z / (β - ν j)) =
          ∑ i ∈ S_lt, ∑ j ∈ S_lt,
            a i * b j * (covDerivHessian g f x (e j) (e i) z / (β - ν i)) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hterm i hi j hj]
      rw [heq_sums]; ring
    intro i hi j hj
    have hνi : ν i < lam := (Finset.mem_filter.mp hi).2
    have hνj : ν j < lam := (Finset.mem_filter.mp hj).2
    have hdi : β - ν i ≠ 0 := ne_of_gt (sub_pos.mpr (hνi.trans hβ))
    have hdj : β - ν j ≠ 0 := ne_of_gt (sub_pos.mpr (hνj.trans hβ))
    have hc := hcond x (hVU hx) (e i) (e j) z (ν i) (ν j) β hνi hνj hβ (heig i) (heig j) hz
    have hricci := ricci_identity hU hg hf (hVU hx) (e i) (e j) z
    rw [div_eq_div_iff hdj hdi]
    have hR : riemannForm g x (e i) (e j) z (grad g f x) =
        covDerivHessian g f x (e j) (e i) z - covDerivHessian g f x (e i) (e j) z := by linarith
    rw [hR] at hc
    have hsub : covDerivHessian g f x (e i) (e j) z * (β - ν i) -
        covDerivHessian g f x (e j) (e i) z * (β - ν j) = 0 := by
      calc covDerivHessian g f x (e i) (e j) z * (β - ν i) -
              covDerivHessian g f x (e j) (e i) z * (β - ν j)
          = - ((ν i - ν j) * covDerivHessian g f x (e i) (e j) z +
              (β - ν j) * (covDerivHessian g f x (e j) (e i) z -
                covDerivHessian g f x (e i) (e j) z)) := by ring
        _ = 0 := by rw [hc]; ring
    linarith

lemma neg_func_identities {g : Vec n → Matrix (Fin n) (Fin n) ℝ} (f : Vec n → ℝ) (x : Vec n) :
    grad g (fun y => -f y) x = - grad g f x ∧
    hessianMatrix g (fun y => -f y) x = - hessianMatrix g f x ∧
    hessianOp g (fun y => -f y) x = - hessianOp g f x ∧
    (∀ u v w, covDerivHessian g (fun y => -f y) x u v w = - covDerivHessian g f x u v w) := by
  have hgrad : grad g (fun y => -f y) x = - grad g f x := by
    ext k
    simp only [grad, Pi.neg_apply, Matrix.mulVec, dotProduct, pderiv_neg]
    simp [Finset.sum_neg_distrib]
  have hHm : hessianMatrix g (fun y => -f y) x = - hessianMatrix g f x := by
    ext i j
    have hpj : pderiv (fun y => -f y) j = fun y => -pderiv f j y := by
      ext y; exact pderiv_neg f y j
    simp only [hessianMatrix, Matrix.of_apply, Matrix.neg_apply, hpj, pderiv_neg]
    simp [Finset.sum_neg_distrib]
    ring
  have hHo : hessianOp g (fun y => -f y) x = - hessianOp g f x := by
    simp [hessianOp, hHm]
  have hCD : ∀ u v w,
      covDerivHessian g (fun y => -f y) x u v w = - covDerivHessian g f x u v w := by
    intro u v w
    have hcomp : ∀ k i j,
        covDerivHessianComp g (fun y => -f y) x k i j = - covDerivHessianComp g f x k i j := by
      intro k i j
      have hHm_fun : ∀ y a b,
          hessianMatrix g (fun z => -f z) y a b = - hessianMatrix g f y a b := by
        intro y a b
        have hpj : pderiv (fun z => -f z) b = fun z => -pderiv f b z := by
          ext z; exact pderiv_neg f z b
        simp only [hessianMatrix, Matrix.of_apply, hpj, pderiv_neg, mul_neg,
          Finset.sum_neg_distrib]
        ring
      unfold covDerivHessianComp
      have h1 : (fun y => hessianMatrix g (fun z => -f z) y i j) =
          fun y => - hessianMatrix g f y i j := by ext y; exact hHm_fun y i j
      rw [h1, pderiv_neg]
      have h2 : ∑ m : Fin n, christoffel g x m k i * hessianMatrix g (fun z => -f z) x m j =
          - ∑ m : Fin n, christoffel g x m k i * hessianMatrix g f x m j := by
        simp only [hHm_fun, mul_neg, Finset.sum_neg_distrib]
      have h3 : ∑ m : Fin n, christoffel g x m k j * hessianMatrix g (fun z => -f z) x i m =
          - ∑ m : Fin n, christoffel g x m k j * hessianMatrix g f x i m := by
        simp only [hHm_fun, mul_neg, Finset.sum_neg_distrib]
      rw [h2, h3]
      ring
    unfold covDerivHessian
    simp_rw [hcomp]
    simp [Finset.sum_neg_distrib]
  exact ⟨hgrad, hHm, hHo, hCD⟩

lemma riemannForm_neg_fourth (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (x u v w z : Vec n) :
    riemannForm g x u v w (-z) = - riemannForm g x u v w z := by
  unfold riemannForm
  simp [Finset.sum_neg_distrib]

theorem isInvolutiveOn_subbundleGt_iff {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) :
    IsInvolutiveOn U (subbundleGt g f lam) ↔ IntegrabilityCondGt U g f lam := by
  let f' : Vec n → ℝ := fun y => -f y
  have hf' : ContDiffOn ℝ 3 f' U := hf.neg
  have hHo : ∀ y, hessianOp g f' y = - hessianOp g f y :=
    fun y => (neg_func_identities f y).2.2.1
  have hno' : NowhereEigenvalueOn U g f' (-lam) := by
    intro x hx v hv
    apply hno x hx v
    rw [hHo x, Matrix.neg_mulVec, neg_smul] at hv
    exact neg_inj.mp hv
  have hsub_eq : subbundleLt g f' (-lam) = subbundleGt g f lam := by
    ext x v
    have hset : {u : Vec n | ∃ μ : ℝ, μ < -lam ∧ hessianOp g f' x *ᵥ u = μ • u} =
        {u : Vec n | ∃ μ : ℝ, lam < μ ∧ hessianOp g f x *ᵥ u = μ • u} := by
      ext u
      constructor
      · rintro ⟨μ, hμ, hu⟩
        refine ⟨-μ, by linarith, ?_⟩
        rw [hHo x, Matrix.neg_mulVec] at hu
        have := congrArg Neg.neg hu
        simpa [neg_smul] using this
      · rintro ⟨μ, hμ, hu⟩
        refine ⟨-μ, by linarith, ?_⟩
        rw [hHo x, Matrix.neg_mulVec, hu, neg_smul]
    simp [subbundleLt, subbundleGt, hset]
  rw [← hsub_eq, isInvolutiveOn_subbundleLt_iff hU hg hf' hno']
  constructor
  · intro hc x hx v w z α α' β hα hα' hβ hv hw hz
    have h1 := hc x hx v w z (-α) (-α') (-β) (by linarith) (by linarith) (by linarith)
      (by rw [hHo x, Matrix.neg_mulVec, hv, neg_smul])
      (by rw [hHo x, Matrix.neg_mulVec, hw, neg_smul])
      (by rw [hHo x, Matrix.neg_mulVec, hz, neg_smul])
    have ⟨hgr, _, _, hcd⟩ := neg_func_identities (g := g) f x
    rw [hcd, hgr, riemannForm_neg_fourth] at h1
    linarith
  · intro hc x hx v w z α α' β hα hα' hβ hv hw hz
    have hv' : hessianOp g f x *ᵥ v = (-α) • v := by
      rw [hHo x, Matrix.neg_mulVec] at hv
      have := congrArg Neg.neg hv; simpa [neg_smul] using this
    have hw' : hessianOp g f x *ᵥ w = (-α') • w := by
      rw [hHo x, Matrix.neg_mulVec] at hw
      have := congrArg Neg.neg hw; simpa [neg_smul] using this
    have hz' : hessianOp g f x *ᵥ z = (-β) • z := by
      rw [hHo x, Matrix.neg_mulVec] at hz
      have := congrArg Neg.neg hz; simpa [neg_smul] using this
    have h1 := hc x hx v w z (-α) (-α') (-β) (by linarith) (by linarith) (by linarith) hv' hw' hz'
    have ⟨hgr, _, _, hcd⟩ := neg_func_identities (g := g) f x
    rw [hcd, hgr, riemannForm_neg_fourth]
    linarith

end CoreCharacterization

/-! ### Section 7: Constant-sectional-curvature specialization -/

theorem const_curvature_specialization {n : ℕ} {U : Set (Vec n)}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ} {f : Vec n → ℝ} {lam κ : ℝ}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hf : ContDiffOn ℝ 3 f U)
    (hno : NowhereEigenvalueOn U g f lam) (hκ : HasConstSectionalCurvatureOn U g κ) :
    (IsInvolutiveOn U (subbundleLt g f lam) ↔
      ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
        α < lam → α' < lam → α ≠ α' → lam < β →
        hessianOp g f x *ᵥ v = α • v →
        hessianOp g f x *ᵥ w = α' • w →
        hessianOp g f x *ᵥ z = β • z →
        covDerivHessian g f x v w z = 0) ∧
    ((∀ x ∈ U, ∃ α : ℝ, ∀ v ∈ subbundleLt g f lam x, hessianOp g f x *ᵥ v = α • v) →
      IsInvolutiveOn U (subbundleLt g f lam)) ∧
    ((∀ x ∈ U, ∃ β : ℝ, ∀ v ∈ subbundleGt g f lam x, hessianOp g f x *ᵥ v = β • v) →
      IsInvolutiveOn U (subbundleGt g f lam)) := by
  have hR_zero_lt : ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
      α < lam → α' < lam → lam < β →
      hessianOp g f x *ᵥ v = α • v →
      hessianOp g f x *ᵥ w = α' • w →
      hessianOp g f x *ᵥ z = β • z →
      riemannForm g x v w z (grad g f x) = 0 := by
    intro x hx v w z α α' β hα hα' hβ hv hw hz
    rw [hκ x hx v w z (grad g f x)]
    have h1 : metricInner g x w z = 0 :=
      metricInner_eq_zero_of_eigenvectors hU hg hf hx hw hz (ne_of_lt (hα'.trans hβ))
    have h2 : metricInner g x v z = 0 :=
      metricInner_eq_zero_of_eigenvectors hU hg hf hx hv hz (ne_of_lt (hα.trans hβ))
    simp [h1, h2]
  have hiff : IsInvolutiveOn U (subbundleLt g f lam) ↔
      ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
        α < lam → α' < lam → α ≠ α' → lam < β →
        hessianOp g f x *ᵥ v = α • v →
        hessianOp g f x *ᵥ w = α' • w →
        hessianOp g f x *ᵥ z = β • z →
        covDerivHessian g f x v w z = 0 := by
    rw [isInvolutiveOn_subbundleLt_iff hU hg hf hno]
    constructor
    · intro hc x hx v w z α α' β hα hα' hne hβ hv hw hz
      have h0 := hc x hx v w z α α' β hα hα' hβ hv hw hz
      rw [hR_zero_lt x hx v w z α α' β hα hα' hβ hv hw hz, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
    · intro hc x hx v w z α α' β hα hα' hβ hv hw hz
      rw [hR_zero_lt x hx v w z α α' β hα hα' hβ hv hw hz, mul_zero, add_zero]
      by_cases hne : α = α'
      · simp [hne]
      · rw [hc x hx v w z α α' β hα hα' hne hβ hv hw hz, mul_zero]
  refine ⟨hiff, ?_, ?_⟩
  · intro hscalar
    rw [hiff]
    intro x hx v w z α α' β hα hα' hne hβ hv hw hz
    obtain ⟨α₀, hα₀⟩ := hscalar x hx
    by_cases hv0 : v = 0
    · rw [hv0, covDerivHessian_zero_left]
    · by_cases hw0 : w = 0
      · rw [hw0, covDerivHessian_zero_mid]
      · have hv_mem : v ∈ subbundleLt g f lam x := Submodule.subset_span ⟨α, hα, hv⟩
        have hw_mem : w ∈ subbundleLt g f lam x := Submodule.subset_span ⟨α', hα', hw⟩
        have h1 : α • v = α₀ • v := by rw [← hv, hα₀ v hv_mem]
        have h2 : α' • w = α₀ • w := by rw [← hw, hα₀ w hw_mem]
        have ha1 : α = α₀ := smul_left_injective ℝ hv0 h1
        have ha2 : α' = α₀ := smul_left_injective ℝ hw0 h2
        exact absurd (ha1.trans ha2.symm) hne
  · intro hscalar
    rw [isInvolutiveOn_subbundleGt_iff hU hg hf hno]
    intro x hx v w z α α' β hα hα' hβ hv hw hz
    have hR0 : riemannForm g x v w z (grad g f x) = 0 := by
      rw [hκ x hx v w z (grad g f x)]
      have h1 : metricInner g x w z = 0 :=
        metricInner_eq_zero_of_eigenvectors hU hg hf hx hw hz (ne_of_gt (hβ.trans hα'))
      have h2 : metricInner g x v z = 0 :=
        metricInner_eq_zero_of_eigenvectors hU hg hf hx hv hz (ne_of_gt (hβ.trans hα))
      simp [h1, h2]
    rw [hR0, mul_zero, add_zero]
    obtain ⟨β₀, hβ₀⟩ := hscalar x hx
    by_cases hv0 : v = 0
    · rw [hv0, covDerivHessian_zero_left, mul_zero]
    · by_cases hw0 : w = 0
      · rw [hw0, covDerivHessian_zero_mid, mul_zero]
      · have hv_mem : v ∈ subbundleGt g f lam x := Submodule.subset_span ⟨α, hα, hv⟩
        have hw_mem : w ∈ subbundleGt g f lam x := Submodule.subset_span ⟨α', hα', hw⟩
        have ha1 : α = β₀ :=
          smul_left_injective ℝ hv0 (show α • v = β₀ • v by rw [← hv, hβ₀ v hv_mem])
        have ha2 : α' = β₀ :=
          smul_left_injective ℝ hw0 (show α' • w = β₀ • w by rw [← hw, hβ₀ w hw_mem])
        simp [ha1, ha2]

/-! ### Section 8: Explicit flat and curved non-integrability counterexamples -/

section Counterexamples

lemma subbundleLt_diagonal_three_eq {g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ} {f : Vec 3 → ℝ}
    {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : 0 < c)
    (hdiag : hessianOp g f 0 = Matrix.diagonal ![a, b, c]) :
    (∀ v : Vec 3, v ∈ subbundleLt g f 0 0 ↔ v 2 = 0) ∧
    Module.finrank ℝ (subbundleLt g f 0 0) = 2 := by
  have he0 : hessianOp g f 0 *ᵥ (Pi.single (0 : Fin 3) (1 : ℝ)) =
      a • Pi.single (0 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [hdiag, Matrix.mulVec_diagonal]
  have he1 : hessianOp g f 0 *ᵥ (Pi.single (1 : Fin 3) (1 : ℝ)) =
      b • Pi.single (1 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [hdiag, Matrix.mulVec_diagonal]
  have hmem_iff : ∀ v : Vec 3, v ∈ subbundleLt g f 0 0 ↔ v 2 = 0 := by
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro u ⟨μ, hμ, hu⟩
        have h2 := congrFun hu 2
        simp [hdiag, Matrix.mulVec_diagonal] at h2
        exact h2.resolve_left (ne_of_gt (lt_trans hμ hc))
      · rfl
      · intro u₁ u₂ _ _ h₁ h₂; simp [h₁, h₂]
      · intro r u₁ _ h₁; simp [h₁]
    · intro hv2
      have hv_eq : v = v 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
          v 1 • Pi.single (1 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [hv2]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, he0⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, he1⟩))
  have hEquiv : (subbundleLt g f 0 0) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i => v.1 ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨![w 0, w 1, 0], (hmem_iff _).mpr rfl⟩
      left_inv := by
        intro ⟨v, hv⟩
        apply Subtype.ext
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact ((hmem_iff v).mp hv).symm
      right_inv := by
        intro w
        ext i
        fin_cases i <;> rfl }
  refine ⟨hmem_iff, ?_⟩
  rw [hEquiv.finrank_eq, Module.finrank_fin_fun]

lemma flat_counterexample :
    ∃ (U : Set (Vec 3)) (f : Vec 3 → ℝ),
      IsOpen U ∧ (0 : Vec 3) ∈ U ∧ ContDiffOn ℝ 3 f U ∧
      let g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
      IsRiemannianMetricOn U g ∧
      HasConstSectionalCurvatureOn U g 0 ∧
      NowhereEigenvalueOn U g f 0 ∧
      Module.finrank ℝ (subbundleLt g f 0 0) = 2 ∧
      ¬ IsInvolutiveOn U (subbundleLt g f 0) := by
  let U : Set (Vec 3) := Metric.ball (0 : Vec 3) (1 / 2)
  let g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let f : Vec 3 → ℝ := fun p => -(p 0) ^ 2 - 2 * (p 1) ^ 2 + (p 2) ^ 2 + p 0 * p 1 * p 2
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Vec 3) ∈ U := by simp [U]
  have hf : ContDiffOn ℝ 3 f U := by
    have hcont : ContDiff ℝ 3 f := by
      have hc : ∀ k : Fin 3, ContDiff ℝ 3 (fun p : Vec 3 => p k) := fun k =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff
      exact (((((hc 0).pow 2).neg.sub (contDiff_const.mul ((hc 1).pow 2))).add
        ((hc 2).pow 2)).add (((hc 0).mul (hc 1)).mul (hc 2)))
    exact hcont.contDiffOn
  have hg : IsRiemannianMetricOn U g := by
    refine ⟨fun i j => contDiffOn_const, fun x _ => ?_⟩
    simpa [g] using Matrix.PosDef.one (n := Fin 3) (R := ℝ)
  have hG0 : ∀ x k i j, christoffel g x k i j = 0 := by
    intro x k i j; simp [christoffel, g, pderiv_const]
  have hR0 : HasConstSectionalCurvatureOn U g 0 := by
    intro x _ u v w z
    have hrc : ∀ l k i j, riemannComp g x l k i j = 0 := by
      intro l k i j
      simp [riemannComp, hG0, pderiv_const]
    simp [riemannForm, hrc]
  -- Explicit partial derivatives of `f`.
  have hcoord_diff : ∀ k : Fin 3, ∀ p : Vec 3, DifferentiableAt ℝ (fun y : Vec 3 => y k) p :=
    fun k p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt
  have hpf0 : pderiv f 0 = fun p => -2 * p 0 + p 1 * p 2 := by
    ext p
    have hfeq : f = fun y => (-(y 0 * y 0) - 2 * (y 1 * y 1) + y 2 * y 2) + (y 0 * y 1) * y 2 := by
      ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 0,
        pderiv_add (by fun_prop) (by fun_prop) 0,
        pderiv_sub (by fun_prop) (by fun_prop) 0,
        pderiv_neg, pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  have hpf1 : pderiv f 1 = fun p => -4 * p 1 + p 0 * p 2 := by
    ext p
    have hfeq : f = fun y => (-(y 0 * y 0) - 2 * (y 1 * y 1) + y 2 * y 2) + (y 0 * y 1) * y 2 := by
      ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 1,
        pderiv_add (by fun_prop) (by fun_prop) 1,
        pderiv_sub (by fun_prop) (by fun_prop) 1,
        pderiv_neg, pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  have hpf2 : pderiv f 2 = fun p => 2 * p 2 + p 0 * p 1 := by
    ext p
    have hfeq : f = fun y => (-(y 0 * y 0) - 2 * (y 1 * y 1) + y 2 * y 2) + (y 0 * y 1) * y 2 := by
      ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 2,
        pderiv_add (by fun_prop) (by fun_prop) 2,
        pderiv_sub (by fun_prop) (by fun_prop) 2,
        pderiv_neg, pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  -- Explicit Hessian matrix on all of `ℝ³`.
  have hpf : ∀ k : Fin 3, pderiv f k =
      match k with
      | 0 => fun p => -2 * p 0 + p 1 * p 2
      | 1 => fun p => -4 * p 1 + p 0 * p 2
      | 2 => fun p => 2 * p 2 + p 0 * p 1 := by
    intro k; fin_cases k
    · exact hpf0
    · exact hpf1
    · exact hpf2
  have hpd_lin_prod : ∀ (c : ℝ) (a b d m : Fin 3) (p : Vec 3),
      pderiv (fun y : Vec 3 => c * y a + y b * y d) m p =
        c * (if m = a then 1 else 0) +
        (if m = b then 1 else 0) * p d + p b * (if m = d then 1 else 0) := by
    intro c a b d m p
    rw [pderiv_add (by fun_prop) (by fun_prop) m,
        pderiv_mul (differentiableAt_const c) (hcoord_diff a p) m, pderiv_const,
        pderiv_mul (hcoord_diff b p) (hcoord_diff d p) m,
        pderiv_coord, pderiv_coord, pderiv_coord]
    ring
  have hHess : ∀ p : Vec 3,
      hessianOp g f p = ![![-2, p 2, p 1], ![p 2, -4, p 0], ![p 1, p 0, 2]] := by
    intro p
    have hH0 : hessianOp g f p = hessianMatrix g f p := by simp [hessianOp, g]
    rw [hH0]
    ext i j
    simp only [hessianMatrix, Matrix.of_apply, hG0, zero_mul, Finset.sum_const_zero, sub_zero,
      hpf j]
    fin_cases j <;> dsimp only <;> rw [hpd_lin_prod] <;> fin_cases i <;> simp
  have hno : NowhereEigenvalueOn U g f 0 := by
    intro p hp v hv
    have hp_lt : ∀ k : Fin 3, |p k| < 1 / 2 := by
      intro k
      have hdist : dist p 0 < 1 / 2 := Metric.mem_ball.mp hp
      rw [dist_zero_right] at hdist
      exact lt_of_le_of_lt (norm_le_pi_norm p k) hdist
    have hdet_pos : 0 < (hessianOp g f p).det := by
      let M : Matrix (Fin 3) (Fin 3) ℝ := ![![-2, p 2, p 1], ![p 2, -4, p 0], ![p 1, p 0, 2]]
      have hdet_eq : (hessianOp g f p).det = M.det := congrArg Matrix.det (hHess p)
      rw [hdet_eq, Matrix.det_fin_three]
      dsimp only [M]
      simp
      have h0 : (p 0) ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp (hp_lt 0)]
      have h1 : (p 1) ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp (hp_lt 1)]
      have h2 : (p 2) ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp (hp_lt 2)]
      have h012 : -(1 / 8 : ℝ) < p 0 * p 1 * p 2 := by
        have ha0 := abs_lt.mp (hp_lt 0)
        have ha1 := abs_lt.mp (hp_lt 1)
        have ha2 := abs_lt.mp (hp_lt 2)
        have h01 : |p 0 * p 1| < 1 / 4 := by
          rw [abs_mul]; nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), hp_lt 0, hp_lt 1]
        have h012_abs : |p 0 * p 1 * p 2| < 1 / 8 := by
          rw [abs_mul]; nlinarith [abs_nonneg (p 0 * p 1), abs_nonneg (p 2), h01, hp_lt 2]
        exact (abs_lt.mp h012_abs).1
      nlinarith
    have hdet_ne : (hessianOp g f p).det ≠ 0 := ne_of_gt hdet_pos
    rw [zero_smul] at hv
    by_contra hv_ne
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩)
  have hdiag0 : hessianOp g f 0 = Matrix.diagonal ![-2, -4, 2] := by
    rw [hHess 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hfinrank : Module.finrank ℝ (subbundleLt g f 0 0) = 2 :=
    (subbundleLt_diagonal_three_eq (by norm_num) (by norm_num) (by norm_num) hdiag0).2
  have hnot_inv : ¬ IsInvolutiveOn U (subbundleLt g f 0) := by
    rw [isInvolutiveOn_subbundleLt_iff hU hg hf hno]
    intro hc
    let e0 : Vec 3 := Pi.single 0 1
    let e1 : Vec 3 := Pi.single 1 1
    let e2 : Vec 3 := Pi.single 2 1
    have he0 : hessianOp g f 0 *ᵥ e0 = (-2 : ℝ) • e0 := by
      ext i; fin_cases i <;> simp [hdiag0, e0, Matrix.mulVec_diagonal]
    have he1 : hessianOp g f 0 *ᵥ e1 = (-4 : ℝ) • e1 := by
      ext i; fin_cases i <;> simp [hdiag0, e1, Matrix.mulVec_diagonal]
    have he2 : hessianOp g f 0 *ᵥ e2 = (2 : ℝ) • e2 := by
      ext i; fin_cases i <;> simp [hdiag0, e2, Matrix.mulVec_diagonal]
    have h0 := hc 0 h0U e0 e1 e2 (-2) (-4) 2 (by norm_num) (by norm_num) (by norm_num)
      he0 he1 he2
    have hRf0 : riemannForm g 0 e0 e1 e2 (grad g f 0) = 0 := by
      rw [hR0 0 h0U]; simp
    have hcd1 : covDerivHessian g f 0 e0 e1 e2 = 1 := by
      have hcomp12 : covDerivHessianComp g f 0 0 1 2 = 1 := by
        unfold covDerivHessianComp
        simp only [hG0, zero_mul, Finset.sum_const_zero, sub_zero]
        have hfun : (fun y => hessianMatrix g f y 1 2) = fun y => y 0 := by
          ext y
          have hy := congrFun (congrFun (hHess y) 1) 2
          simpa [hessianOp, g] using hy
        rw [hfun, pderiv_coord]
        simp
      unfold covDerivHessian
      simp [e0, e1, e2, Pi.single_apply, hcomp12]
    rw [hcd1, hRf0] at h0
    norm_num at h0
  exact ⟨U, f, hU, h0U, hf, hg, hR0, hno, hfinrank, hnot_inv⟩

lemma curved_counterexample :
    ∃ (U : Set (Vec 3)) (g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ) (f : Vec 3 → ℝ),
      IsOpen U ∧ (0 : Vec 3) ∈ U ∧ IsRiemannianMetricOn U g ∧ ContDiffOn ℝ 3 f U ∧
      NowhereEigenvalueOn U g f 0 ∧
      Module.finrank ℝ (subbundleLt g f 0 0) = 2 ∧
      (∀ v ∈ subbundleLt g f 0 0, hessianOp g f 0 *ᵥ v = (-1 : ℝ) • v) ∧
      ¬ IsInvolutiveOn U (subbundleLt g f 0) := by
  let U : Set (Vec 3) := Metric.ball (0 : Vec 3) (1 / 4)
  let g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p => Matrix.diagonal ![1 + p 1 * p 2, 1, 1]
  let f : Vec 3 → ℝ := fun p =>
    p 0 - (1 / 2 : ℝ) * (p 0) ^ 2 - (1 / 2 : ℝ) * (p 1) ^ 2 + (1 / 2 : ℝ) * (p 2) ^ 2
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Vec 3) ∈ U := by simp [U]
  have hp_lt : ∀ p ∈ U, ∀ k : Fin 3, |p k| < 1 / 4 := by
    intro p hp k
    have hdist : dist p 0 < 1 / 4 := Metric.mem_ball.mp hp
    rw [dist_zero_right] at hdist
    exact lt_of_le_of_lt (norm_le_pi_norm p k) hdist
  have h1yz_pos : ∀ p ∈ U, (15 / 16 : ℝ) < 1 + p 1 * p 2 := by
    intro p hp
    have h1 := hp_lt p hp 1
    have h2 := hp_lt p hp 2
    have hmul : |p 1 * p 2| < 1 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg (p 1), abs_nonneg (p 2)]
    linarith [(abs_lt.mp hmul).1]
  have hcoord_cd : ∀ k : Fin 3, ContDiff ℝ 3 (fun p : Vec 3 => p k) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff
  have hcoord_diff : ∀ k : Fin 3, ∀ p : Vec 3, DifferentiableAt ℝ (fun y : Vec 3 => y k) p :=
    fun k p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt
  have hg : IsRiemannianMetricOn U g := by
    refine ⟨fun i j => ?_, fun p hp => ?_⟩
    · fin_cases i <;> fin_cases j
      · simpa [g] using (contDiff_const.add ((hcoord_cd 1).mul (hcoord_cd 2))).contDiffOn
      all_goals simpa [g] using contDiffOn_const
    · rw [Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i
      · simp; linarith [h1yz_pos p hp]
      · simp
      · simp
  have hf : ContDiffOn ℝ 3 f U := by
    have hcont : ContDiff ℝ 3 f :=
      (((hcoord_cd 0).sub (contDiff_const.mul ((hcoord_cd 0).pow 2))).sub
        (contDiff_const.mul ((hcoord_cd 1).pow 2))).add
        (contDiff_const.mul ((hcoord_cd 2).pow 2))
    exact hcont.contDiffOn
  -- Explicit inverse of `g` on `U`.
  have hgInv : ∀ p ∈ U, (g p)⁻¹ = Matrix.diagonal ![(1 + p 1 * p 2)⁻¹, 1, 1] := by
    intro p hp
    have hne : 1 + p 1 * p 2 ≠ 0 := by linarith [h1yz_pos p hp]
    have hmul : g p * Matrix.diagonal ![(1 + p 1 * p 2)⁻¹, 1, 1] = 1 := by
      simp only [g, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hne]
    calc (g p)⁻¹ = (g p)⁻¹ * (g p * Matrix.diagonal ![(1 + p 1 * p 2)⁻¹, 1, 1]) := by
          rw [hmul, Matrix.mul_one]
      _ = ((g p)⁻¹ * g p) * Matrix.diagonal ![(1 + p 1 * p 2)⁻¹, 1, 1] := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(1 + p 1 * p 2)⁻¹, 1, 1] := by
          rw [inv_mul_of_posDef (hg.2 p hp), Matrix.one_mul]
  -- Partial derivatives of `g` entries.
  have hpg : ∀ (i j m : Fin 3) (p : Vec 3),
      pderiv (fun y => g y i j) m p =
        if i = 0 ∧ j = 0 then (if m = 1 then p 2 else if m = 2 then p 1 else 0) else 0 := by
    intro i j m p
    fin_cases i <;> fin_cases j
    · change pderiv (fun y => g y 0 0) m p =
        if (0 : Fin 3) = 0 ∧ (0 : Fin 3) = 0 then
          (if m = 1 then p 2 else if m = 2 then p 1 else 0) else 0
      have h00 : (fun y : Vec 3 => g y 0 0) = fun y => 1 + y 1 * y 2 := by ext y; simp [g]
      rw [h00, pderiv_add (differentiableAt_const (1 : ℝ)) (by fun_prop) m, pderiv_const, zero_add,
        pderiv_mul (hcoord_diff 1 p) (hcoord_diff 2 p) m, pderiv_coord, pderiv_coord]
      fin_cases m <;> simp
    all_goals simp [g, pderiv_const]
  -- Explicit Christoffel symbols on `U`.
  have hG : ∀ p ∈ U, ∀ k i j : Fin 3,
      christoffel g p k i j =
        if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then p 2 / (2 * (1 + p 1 * p 2))
        else if k = 0 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then p 1 / (2 * (1 + p 1 * p 2))
        else if k = 1 ∧ i = 0 ∧ j = 0 then - p 2 / 2
        else if k = 2 ∧ i = 0 ∧ j = 0 then - p 1 / 2
        else 0 := by
    intro p hp k i j
    have hne : 1 + p 1 * p 2 ≠ 0 := by linarith [h1yz_pos p hp]
    unfold christoffel
    rw [hgInv p hp]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, hpg] <;> field_simp [hne]
  -- Explicit partial derivatives of `f`.
  have hpf0 : pderiv f 0 = fun p => 1 - p 0 := by
    ext p
    have hfeq : f = fun y => y 0 - (1 / 2 : ℝ) * (y 0 * y 0) - (1 / 2 : ℝ) * (y 1 * y 1) +
        (1 / 2 : ℝ) * (y 2 * y 2) := by ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 0,
        pderiv_sub (by fun_prop) (by fun_prop) 0,
        pderiv_sub (by fun_prop) (by fun_prop) 0,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_mul (by fun_prop) (by fun_prop) 0, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 0,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  have hpf1 : pderiv f 1 = fun p => -p 1 := by
    ext p
    have hfeq : f = fun y => y 0 - (1 / 2 : ℝ) * (y 0 * y 0) - (1 / 2 : ℝ) * (y 1 * y 1) +
        (1 / 2 : ℝ) * (y 2 * y 2) := by ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 1,
        pderiv_sub (by fun_prop) (by fun_prop) 1,
        pderiv_sub (by fun_prop) (by fun_prop) 1,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_mul (by fun_prop) (by fun_prop) 1, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 1,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  have hpf2 : pderiv f 2 = fun p => p 2 := by
    ext p
    have hfeq : f = fun y => y 0 - (1 / 2 : ℝ) * (y 0 * y 0) - (1 / 2 : ℝ) * (y 1 * y 1) +
        (1 / 2 : ℝ) * (y 2 * y 2) := by ext y; simp [f, sq]
    rw [hfeq]
    rw [pderiv_add (by fun_prop) (by fun_prop) 2,
        pderiv_sub (by fun_prop) (by fun_prop) 2,
        pderiv_sub (by fun_prop) (by fun_prop) 2,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_mul (by fun_prop) (by fun_prop) 2, pderiv_const,
        pderiv_mul (by fun_prop) (by fun_prop) 2,
        pderiv_coord, pderiv_coord, pderiv_coord]
    simp; ring
  -- Explicit `hessianMatrix g f p` on `U`.
  have hpf : ∀ k : Fin 3, pderiv f k =
      match k with
      | 0 => fun p => 1 - p 0
      | 1 => fun p => -p 1
      | 2 => fun p => p 2 := by
    intro k; fin_cases k
    · exact hpf0
    · exact hpf1
    · exact hpf2
  have hHessM : ∀ p ∈ U,
      hessianMatrix g f p =
        ![![-1, -(p 2 * (1 - p 0) / (2 * (1 + p 1 * p 2))),
                -(p 1 * (1 - p 0) / (2 * (1 + p 1 * p 2)))],
          ![-(p 2 * (1 - p 0) / (2 * (1 + p 1 * p 2))), -1, 0],
          ![-(p 1 * (1 - p 0) / (2 * (1 + p 1 * p 2))), 0, 1]] := by
    intro p hp
    ext i j
    simp only [hessianMatrix, Matrix.of_apply, Fin.sum_univ_three, hG p hp, hpf0, hpf1, hpf2, hpf j]
    fin_cases j <;> dsimp only
    · rw [pderiv_sub (differentiableAt_const (1 : ℝ)) (hcoord_diff 0 p) i,
        pderiv_const, pderiv_coord]
      fin_cases i <;> simp <;> ring
    · rw [pderiv_neg, pderiv_coord]
      fin_cases i <;> simp
      ring
    · rw [pderiv_coord]
      fin_cases i <;> simp
      ring
  have hno : NowhereEigenvalueOn U g f 0 := by
    intro p hp v hv
    have hdet_gInv : ((g p)⁻¹).det ≠ 0 :=
      det_ne_zero_of_posDef (hg.2 p hp).inv
    have hdet_HM : 0 < (hessianMatrix g f p).det := by
      let M : Matrix (Fin 3) (Fin 3) ℝ :=
        ![![-1, -(p 2 * (1 - p 0) / (2 * (1 + p 1 * p 2))),
                -(p 1 * (1 - p 0) / (2 * (1 + p 1 * p 2)))],
          ![-(p 2 * (1 - p 0) / (2 * (1 + p 1 * p 2))), -1, 0],
          ![-(p 1 * (1 - p 0) / (2 * (1 + p 1 * p 2))), 0, 1]]
      have hdet_eq : (hessianMatrix g f p).det = M.det := congrArg Matrix.det (hHessM p hp)
      rw [hdet_eq, Matrix.det_fin_three]
      dsimp only [M]
      simp
      set a := p 2 * (1 - p 0) / (2 * (1 + p 1 * p 2))
      set b := p 1 * (1 - p 0) / (2 * (1 + p 1 * p 2))
      have hden : (15 / 8 : ℝ) < 2 * (1 + p 1 * p 2) := by linarith [h1yz_pos p hp]
      have ha_abs : |a| < 1 / 4 := by
        have h0 := abs_lt.mp (hp_lt p hp 0)
        have h2 := hp_lt p hp 2
        have hnum : |p 2 * (1 - p 0)| < 5 / 16 := by
          rw [abs_mul]
          have h10 : |1 - p 0| < 5 / 4 := by rw [abs_lt]; constructor <;> linarith
          nlinarith [abs_nonneg (p 2), abs_nonneg (1 - p 0)]
        have hden_pos : 0 < 2 * (1 + p 1 * p 2) := by linarith
        rw [show |a| = |p 2 * (1 - p 0)| / (2 * (1 + p 1 * p 2)) by
          simp [a, abs_div, abs_of_pos hden_pos]]
        rw [div_lt_iff₀ hden_pos]
        linarith
      have ha_sq : a ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp ha_abs]
      nlinarith [sq_nonneg b]
    have hdet_Ho : (hessianOp g f p).det ≠ 0 := by
      rw [hessianOp, Matrix.det_mul]
      exact mul_ne_zero hdet_gInv (ne_of_gt hdet_HM)
    rw [zero_smul] at hv
    by_contra hv_ne
    exact hdet_Ho (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩)
  have hdiag0 : hessianOp g f 0 = Matrix.diagonal ![-1, -1, 1] := by
    have h1 : (g 0)⁻¹ = 1 := by
      rw [hgInv 0 h0U]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hessianOp, h1, Matrix.one_mul, hHessM 0 h0U]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsub0 := subbundleLt_diagonal_three_eq (by norm_num) (by norm_num) (by norm_num) hdiag0
  have hscalar0 : ∀ v ∈ subbundleLt g f 0 0, hessianOp g f 0 *ᵥ v = (-1 : ℝ) • v := by
    intro v hv
    have hv2 : v 2 = 0 := (hsub0.1 v).mp hv
    ext i; fin_cases i <;> simp [hdiag0, Matrix.mulVec_diagonal, hv2]
  have hnot_inv : ¬ IsInvolutiveOn U (subbundleLt g f 0) := by
    rw [isInvolutiveOn_subbundleLt_iff hU hg hf hno]
    intro hc
    let e0 : Vec 3 := Pi.single 0 1
    let e1 : Vec 3 := Pi.single 1 1
    let e2 : Vec 3 := Pi.single 2 1
    have he0 : hessianOp g f 0 *ᵥ e0 = (-1 : ℝ) • e0 := by
      ext i; fin_cases i <;> simp [hdiag0, e0, Matrix.mulVec_diagonal]
    have he1 : hessianOp g f 0 *ᵥ e1 = (-1 : ℝ) • e1 := by
      ext i; fin_cases i <;> simp [hdiag0, e1, Matrix.mulVec_diagonal]
    have he2 : hessianOp g f 0 *ᵥ e2 = (1 : ℝ) • e2 := by
      ext i; fin_cases i <;> simp [hdiag0, e2, Matrix.mulVec_diagonal]
    have h0 := hc 0 h0U e0 e1 e2 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
      he0 he1 he2
    have hG0_zero : ∀ l m r, christoffel g 0 l m r = 0 := by
      intro l m r; rw [hG 0 h0U]; fin_cases l <;> fin_cases m <;> fin_cases r <;> simp
    -- Compute `R^0_{2, 0, 1}(0) = -1/2`.
    have hR0201 : riemannComp g 0 0 2 0 1 = -(1 / 2 : ℝ) := by
      unfold riemannComp
      simp only [hG0_zero, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
      have hG012 : (fun y => christoffel g y 0 1 2) =ᶠ[nhds (0 : Vec 3)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds h0U] with y hy
        rw [hG y hy]; simp
      have hG002 : (fun y => christoffel g y 0 0 2) =ᶠ[nhds (0 : Vec 3)]
          (fun y => y 1 / (2 * (1 + y 1 * y 2))) := by
        filter_upwards [hU.mem_nhds h0U] with y hy
        rw [hG y hy]; simp
      rw [pderiv_eq_of_eventuallyEq hG012 0, pderiv_const,
          pderiv_eq_of_eventuallyEq hG002 1]
      have hden_diff : DifferentiableAt ℝ (fun y : Vec 3 => 2 * (1 + y 1 * y 2)) 0 := by fun_prop
      have hinv_diff : DifferentiableAt ℝ (fun y : Vec 3 => (2 * (1 + y 1 * y 2))⁻¹) 0 := by
        change DifferentiableAt ℝ ((fun y : Vec 3 => 2 * (1 + y 1 * y 2))⁻¹) 0
        exact hden_diff.inv (by norm_num)
      have hdiv_eq : (fun y : Vec 3 => y 1 / (2 * (1 + y 1 * y 2))) =
          fun y => y 1 * (2 * (1 + y 1 * y 2))⁻¹ := by ext y; exact div_eq_mul_inv _ _
      rw [hdiv_eq, pderiv_mul (hcoord_diff 1 0) hinv_diff 1, pderiv_coord]
      simp
    have hgrad0 : grad g f 0 = e0 := by
      ext i
      rw [grad, hgInv 0 h0U]
      fin_cases i <;> simp [e0, Matrix.mulVec_diagonal, hpf0, hpf1, hpf2]
    have hRf : riemannForm g 0 e0 e1 e2 (grad g f 0) = -(1 / 2 : ℝ) := by
      rw [hgrad0]
      unfold riemannForm
      simp [g, e0, e1, e2, Pi.single_apply, Fin.sum_univ_three]
      rw [hR0201]
      norm_num
    rw [hRf] at h0
    norm_num at h0
  exact ⟨U, g, f, hU, h0U, hg, hf, hno, hsub0.2, hscalar0, hnot_inv⟩

end Counterexamples

end OMA.S_mo_172656.Proof

theorem OMA.solution : type_of% @OMA.S_mo_172656.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U g f lam hU hg hf hno
    exact ⟨fun x hx =>
        ⟨OMA.S_mo_172656.Proof.subbundleLt_isCompl_subbundleGt hU hg hf hno hx,
         fun _ hu _ hv =>
           OMA.S_mo_172656.Proof.subbundleLt_orthog_subbundleGt hU hg hf hx hu hv⟩,
      OMA.S_mo_172656.Proof.isInvolutiveOn_subbundleLt_iff hU hg hf hno,
      OMA.S_mo_172656.Proof.isInvolutiveOn_subbundleGt_iff hU hg hf hno⟩
  · intro n U g f lam κ hU hg hf hno hκ
    exact OMA.S_mo_172656.Proof.const_curvature_specialization hU hg hf hno hκ
  · exact OMA.S_mo_172656.Proof.flat_counterexample
  · exact OMA.S_mo_172656.Proof.curved_counterexample
