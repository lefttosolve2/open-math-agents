import OMAStatements.S_mo_492460
import Mathlib

/-!
# Disproof of MO 492460: A non-warped 4-dimensional gradient almost Ricci soliton

We construct an explicit global smooth non-trivial gradient almost Ricci soliton on `ℝ⁴`:
`g₄(s, t, z₁, z₂) = diag(e^{-t}, e^{t - 2s}, e^{-2s}, e^{-2s})`, `f₄ = -t`, `λ₄ = -3 e^t`,
and prove it is not locally isometric to any multiply warped product over a 1-dimensional
base with Einstein fibers around any point `p ∈ ℝ⁴`.

Proof outline:
1. Curvature naturality: for any smooth local isometry `φ` pulling back `g'` to `g`, the
   coordinate `(1, 3)` Riemann tensor and Ricci tensor transform tensorially, so the
   `(1, 1)` Ricci operator `g⁻¹ Ric` is conjugate to `(g')⁻¹ Ric'`, preserving both the
   scalar curvature `R = tr(g⁻¹ Ric)` and `|Ric|² = tr((g⁻¹ Ric)²)`.
2. Multiply warped products with Einstein fibers: the Ricci operator of
   `ds² + ∑_r h_r(s)² g_r` is diagonal with eigenvalues depending smoothly on the single
   base coordinate `s`, so `R = Φ ∘ σ` and `|Ric|² = Ψ ∘ σ` for `σ = baseCoord ∘ φ`.
   By the chain rule, `∂_i R · ∂_j |Ric|² - ∂_j R · ∂_i |Ric|² = 0` everywhere.
3. Explicit soliton `g₄`: direct computation gives `Ric(g₄) + Hess_{g₄}(f₄) = (-3 e^t) g₄`,
   `R(x) = -12 e^t - e^{2s - t}`, `|Ric|²(x) = 36 e^{2t} + 8 e^{2s} + (1/2) e^{4s - 2t}`,
   and `∂_s R · ∂_t |Ric|² - ∂_t R · ∂_s |Ric|² = 48 e^{2s + t} + 8 e^{4s - t} > 0`.
-/

namespace OMA.P_mo_492460

open OMA.S_mo_492460

/-! ### Part 1: Partial derivative calculus and smooth positive-definite matrices -/

lemma contDiffAt_differentiableAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) φ x) : DifferentiableAt ℝ φ x :=
  h.differentiableAt (by simp)

lemma pderiv_congr_eventuallyEq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ ψ : (Fin n → ℝ) → F} {x : Fin n → ℝ} (h : φ =ᶠ[nhds x] ψ) (i : Fin n) :
    pderiv φ i x = pderiv ψ i x := by
  simp only [pderiv, h.fderiv_eq]

lemma pderiv_const {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (i : Fin n) (x : Fin n → ℝ) :
    pderiv (fun _ => c) i x = 0 := by
  simp [pderiv]

lemma pderiv_coord {n : ℕ} (a i : Fin n) (x : Fin n → ℝ) :
    pderiv (fun y : Fin n → ℝ => y a) i x = if i = a then 1 else 0 := by
  have h : HasFDerivAt (fun y : Fin n → ℝ => y a) (ContinuousLinearMap.proj a) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt
  simp only [pderiv, h.fderiv, ContinuousLinearMap.proj_apply]
  by_cases hia : i = a
  · subst hia; simp
  · simp [hia]

lemma differentiableAt_coord {n : ℕ} (a : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ => y a) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).differentiableAt

lemma diff_mul {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => φ y * ψ y) x :=
  hφ.mul hψ

lemma diff_add {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => φ y + ψ y) x :=
  hφ.add hψ

lemma pderiv_add {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin n) :
    pderiv (fun y => φ y + ψ y) i x = pderiv φ i x + pderiv ψ i x := by
  change fderiv ℝ (φ + ψ) x (Pi.single i 1) = _
  rw [fderiv_add hφ hψ]
  rfl

lemma pderiv_sub {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin n) :
    pderiv (fun y => φ y - ψ y) i x = pderiv φ i x - pderiv ψ i x := by
  change fderiv ℝ (φ - ψ) x (Pi.single i 1) = _
  rw [fderiv_sub hφ hψ]
  rfl

lemma pderiv_neg {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    pderiv (fun y => -φ y) i x = -pderiv φ i x := by
  change fderiv ℝ (-φ) x (Pi.single i 1) = _
  rw [fderiv_neg]
  rfl

lemma pderiv_mul {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin n) :
    pderiv (fun y => φ y * ψ y) i x = pderiv φ i x * ψ x + φ x * pderiv ψ i x := by
  have h := (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
  change fderiv ℝ (φ * ψ) x (Pi.single i 1) = _
  rw [h]
  simp only [pderiv, add_apply, smul_apply, smul_eq_mul]
  ring

lemma pderiv_const_mul {n : ℕ} (c : ℝ) {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    pderiv (fun y => c * φ y) i x = c * pderiv φ i x := by
  have h := (hφ.hasFDerivAt.const_mul c).fderiv
  simp only [pderiv, h, smul_apply, smul_eq_mul]

lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) {φ : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : ∀ a ∈ s, DifferentiableAt ℝ (φ a) x) (i : Fin n) :
    pderiv (fun y => ∑ a ∈ s, φ a y) i x = ∑ a ∈ s, pderiv (φ a) i x := by
  have h : HasFDerivAt (fun y => ∑ a ∈ s, φ a y) (∑ a ∈ s, fderiv ℝ (φ a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hφ a ha).hasFDerivAt
  simp only [pderiv, h.fderiv, sum_apply]

lemma contDiffAt_deriv {h : ℝ → ℝ} {s : ℝ} (hh : ContDiffAt ℝ (⊤ : ℕ∞) h s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv h) s := by
  have heq : deriv h = fun t => fderiv ℝ h t 1 := funext fun _ => rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s
    (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma pderiv_contDiffAt {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin n → ℝ) → F} {x : Fin n → ℝ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (i : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pderiv φ i) x := by
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ φ) x :=
    hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ F (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x hf

lemma pderiv_comm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin n → ℝ) → F} {x : Fin n → ℝ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (i j : Fin n) :
    pderiv (pderiv φ i) j x = pderiv (pderiv φ j) i x := by
  have hf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have h1 : ∀ a b : Fin n,
      pderiv (pderiv φ a) b x = fderiv ℝ (fderiv ℝ φ) x (Pi.single b 1) (Pi.single a 1) := by
    intro a b
    let L := ContinuousLinearMap.apply ℝ F (Pi.single a (1 : ℝ) : Fin n → ℝ)
    have hcomp : HasFDerivAt (L ∘ fderiv ℝ φ) (L.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      L.hasFDerivAt.comp x hf.hasFDerivAt
    change fderiv ℝ (L ∘ fderiv ℝ φ) x (Pi.single b 1) = _
    simp only [hcomp.fderiv, ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.apply_apply]
  rw [h1 i j, h1 j i]
  exact hφ.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (Pi.single j 1) (Pi.single i 1)

lemma pderiv_comp_real {n : ℕ} {ψ : ℝ → ℝ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    pderiv (fun y => ψ (φ y)) i x = deriv ψ (φ x) * pderiv φ i x := by
  have h := (hψ.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv
  change fderiv ℝ (ψ ∘ φ) x (Pi.single i 1) = _
  rw [h]
  simp only [pderiv, smul_apply, smul_eq_mul]

lemma pi_eq_sum_single {m : ℕ} (v : Fin m → ℝ) :
    v = ∑ a : Fin m, v a • Pi.single a (1 : ℝ) := by
  ext b
  simp [Finset.sum_apply, Pi.single_apply]

lemma pderiv_comp_vec {n m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    pderiv (fun y => ψ (φ y)) i x =
      ∑ a : Fin m, pderiv ψ a (φ x) * pderiv (fun y => φ y a) i x := by
  have hcomp : HasFDerivAt (fun y => ψ (φ y)) ((fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) x :=
    hψ.hasFDerivAt.comp x hφ.hasFDerivAt
  have hval : ∀ a : Fin m, fderiv ℝ φ x (Pi.single i (1 : ℝ)) a =
      pderiv (fun y => φ y a) i x := by
    intro a
    have hproj : HasFDerivAt (fun y => φ y a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).comp
          (fderiv ℝ φ x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).hasFDerivAt.comp x
        hφ.hasFDerivAt
    simp only [pderiv, hproj.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  simp only [pderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [pi_eq_sum_single (fderiv ℝ φ x (Pi.single i (1 : ℝ)))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, hval a, mul_comm]
  rfl

lemma pderiv_exp {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    pderiv (fun y => Real.exp (φ y)) i x = Real.exp (φ x) * pderiv φ i x := by
  rw [pderiv_comp_real (Real.differentiableAt_exp) hφ i, Real.deriv_exp]

lemma isUnit_det_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hker : ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rcases hker with ⟨v, hv, hAv⟩
  have hlt := hpos v hv
  rw [hAv, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

lemma inv_isSymm_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsym : A.IsSymm) (hdet : IsUnit A.det) : A⁻¹.IsSymm := by
  rw [Matrix.IsSymm]
  have h1 : A⁻¹.transpose * A = 1 := by
    calc A⁻¹.transpose * A = A⁻¹.transpose * A.transpose := by rw [hsym.eq]
      _ = (A * A⁻¹).transpose := (Matrix.transpose_mul A A⁻¹).symm
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).transpose := by rw [Matrix.mul_nonsing_inv A hdet]
      _ = 1 := Matrix.transpose_one
  exact Matrix.inv_eq_left_inv h1 |>.symm

lemma metric_contDiffAt {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsSmoothRiemannianMetric U g) {x : Fin n → ℝ} (hx : x ∈ U) (i j : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y i j) x :=
  (hg.2.1 i j x hx).contDiffAt (hg.1.mem_nhds hx)

lemma det_contDiffAt {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg : ∀ i j : Fin n, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y i j) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (g y).det) x := by
  have heq : (fun y => (g y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, g y (σ i) i := by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  have hfinprod : ∀ s : Finset (Fin n),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∏ i ∈ s, g y (σ i) i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | insert a s ha ih =>
      have hins : (fun y => ∏ i ∈ insert a s, g y (σ i) i) =
          fun y => g y (σ a) a * ∏ i ∈ s, g y (σ i) i := by
        ext y; exact Finset.prod_insert ha
      rw [hins]
      exact (hg (σ a) a).mul ih
  exact hfinprod Finset.univ

lemma adjugate_contDiffAt {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg : ∀ i j : Fin n, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y i j) x) (i j : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (g y).adjugate i j) x := by
  have heq : (fun y => (g y).adjugate i j) =
      fun y => (Matrix.updateRow (g y) j (Pi.single i (1 : ℝ))).det := by
    ext y; exact Matrix.adjugate_apply (g y) i j
  rw [heq]
  refine det_contDiffAt fun a b => ?_
  by_cases h : a = j
  · subst h
    have : (fun y => Matrix.updateRow (g y) a (Pi.single i (1 : ℝ)) a b) =
        fun _ : Fin n → ℝ => (Pi.single i (1 : ℝ) : Fin n → ℝ) b := by
      ext y; simp [Matrix.updateRow_self]
    rw [this]; exact contDiffAt_const
  · have : (fun y => Matrix.updateRow (g y) j (Pi.single i (1 : ℝ)) a b) =
        fun y => g y a b := by
      ext y; simp [Matrix.updateRow_ne h]
    rw [this]; exact hg a b

lemma inv_contDiffAt {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsSmoothRiemannianMetric U g) {x : Fin n → ℝ} (hx : x ∈ U) (i j : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (g y)⁻¹ i j) x := by
  have hdet_ne : (g x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (isUnit_det_of_posDef (hg.2.2 x hx).2)
  have heq : (fun y => (g y)⁻¹ i j) = fun y => (g y).det⁻¹ * (g y).adjugate i j := by
    ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((det_contDiffAt (metric_contDiffAt hg hx)).inv hdet_ne).mul
    (adjugate_contDiffAt (metric_contDiffAt hg hx) i j)

lemma christoffel_contDiffAt {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsSmoothRiemannianMetric U g) {x : Fin n → ℝ} (hx : x ∈ U) (k i j : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => christoffel g y k i j) x := by
  unfold christoffel
  refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun l _ => ?_)
  refine (inv_contDiffAt hg hx k l).mul ?_
  exact (((pderiv_contDiffAt (metric_contDiffAt hg hx l i) j).add
    (pderiv_contDiffAt (metric_contDiffAt hg hx l j) i)).sub
    (pderiv_contDiffAt (metric_contDiffAt hg hx i j) l))

lemma christoffel_symm {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsSmoothRiemannianMetric U g) {x : Fin n → ℝ} (hx : x ∈ U) (k i j : Fin n) :
    christoffel g x k i j = christoffel g x k j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : (fun y => g y i j) =ᶠ[nhds x] (fun y => g y j i) := by
    filter_upwards [hg.1.mem_nhds hx] with y hy
    exact (hg.2.2 y hy).1.apply j i
  rw [pderiv_congr_eventuallyEq hsym l]
  ring

/-! ### Part 2: Riemann & Ricci curvature naturality under smooth local isometries -/

/-- The coordinate `(1, 3)` Riemann curvature tensor `R^m_{ijk}` contracting to `Ric_{ij}`
via `∑ k, R^k_{ijk}`. -/
noncomputable def riemannTensor {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (m i j k : Fin n) : ℝ :=
  pderiv (fun y => christoffel g y m i j) k x -
  pderiv (fun y => christoffel g y m i k) j x +
  ∑ l : Fin n,
    (christoffel g x m k l * christoffel g x l i j -
     christoffel g x m j l * christoffel g x l i k)

lemma ricciTensor_eq_sum_riemann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    ricciTensor g x i j = ∑ k : Fin n, riemannTensor g x k i j k := by
  simp only [ricciTensor, riemannTensor, Matrix.of_apply, Finset.sum_add_distrib]

/-- Scalar curvature `R(x) = tr(g(x)⁻¹ · Ric(x))`. -/
noncomputable def scalarCurv {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Matrix.trace ((g x)⁻¹ * ricciTensor g x)

/-- Squared norm of the Ricci tensor `|Ric(x)|² = tr((g(x)⁻¹ · Ric(x))²)`. -/
noncomputable def ricciNormSq {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Matrix.trace (((g x)⁻¹ * ricciTensor g x) * ((g x)⁻¹ * ricciTensor g x))

lemma jacobian_isUnit_det {n : ℕ} {g g' : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (g.mulVec v))
    (hiso : J.transpose * g' * J = g) : IsUnit J.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hJv⟩
  have hlt := hpos v hv
  have h0 : dotProduct v (g.mulVec v) = 0 := by
    rw [← hiso, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJv,
      Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  linarith

lemma pullback_entry_eq {n : ℕ} {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hiso : (jacobian φ x).transpose * g' (φ x) * jacobian φ x = g x) (i j : Fin n) :
    g x i j = ∑ a : Fin n, ∑ b : Fin n, g' (φ x) a b * jacobian φ x a i * jacobian φ x b j := by
  have h := congrFun (congrFun hiso.symm i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [h]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma jacobian_contDiffAt {n : ℕ} {U : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a i : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => jacobian φ y a i) x := by
  have hφa : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => φ y a) x :=
    (contDiffAt_pi.mp ((hφ x hx).contDiffAt (hU.mem_nhds hx))) a
  exact pderiv_contDiffAt hφa i

lemma pderiv_jacobian_symm {n : ℕ} {U : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a i j : Fin n) :
    pderiv (fun y => jacobian φ y a i) j x = pderiv (fun y => jacobian φ y a j) i x := by
  have hφa : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => φ y a) x :=
    (contDiffAt_pi.mp ((hφ x hx).contDiffAt (hU.mem_nhds hx))) a
  exact pderiv_comm hφa i j

lemma christoffel_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) (d i j : Fin n) :
    ∑ m : Fin n, jacobian φ x d m * christoffel g x m i j =
      (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b * jacobian φ x a i * jacobian φ x b j) +
      pderiv (fun y => jacobian φ y d i) j x := by
  have hφx : ContDiffAt ℝ (⊤ : ℕ∞) φ x := (hφ x hx).contDiffAt (hg.1.mem_nhds hx)
  have hVx : φ x ∈ V := hmaps hx
  have hJ : ∀ a p, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => jacobian φ y a p) x :=
    jacobian_contDiffAt hg.1 hφ hx
  have hdg : ∀ p q r : Fin n,
      pderiv (fun y => g y p q) r x =
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          pderiv (fun z => g' z a b) c (φ x) *
            jacobian φ x c r * jacobian φ x a p * jacobian φ x b q) +
        (∑ a : Fin n, ∑ b : Fin n,
          g' (φ x) a b *
            (pderiv (fun y => jacobian φ y a p) r x * jacobian φ x b q +
             jacobian φ x a p * pderiv (fun y => jacobian φ y b q) r x)) := by
    intro p q r
    have hev : (fun y => g y p q) =ᶠ[nhds x]
        (fun y => ∑ a : Fin n, ∑ b : Fin n,
          g' (φ y) a b * jacobian φ y a p * jacobian φ y b q) := by
      filter_upwards [hg.1.mem_nhds hx] with y hy
      exact pullback_entry_eq (hiso y hy) p q
    rw [pderiv_congr_eventuallyEq hev r]
    have hd_g'φ : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => g' (φ y) a b) x := fun a b =>
      (contDiffAt_differentiableAt (metric_contDiffAt hg' hVx a b)).comp x
        (contDiffAt_differentiableAt hφx)
    rw [pderiv_sum _ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      diff_mul (diff_mul (hd_g'φ a b) (contDiffAt_differentiableAt (hJ a p)))
        (contDiffAt_differentiableAt (hJ b q)))]
    simp_rw [pderiv_sum _ (fun b _ =>
      diff_mul (diff_mul (hd_g'φ _ b) (contDiffAt_differentiableAt (hJ _ p)))
        (contDiffAt_differentiableAt (hJ b q)))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_mul (diff_mul (hd_g'φ a b) (contDiffAt_differentiableAt (hJ a p)))
        (contDiffAt_differentiableAt (hJ b q)),
      pderiv_mul (hd_g'φ a b) (contDiffAt_differentiableAt (hJ a p)),
      pderiv_comp_vec (contDiffAt_differentiableAt (metric_contDiffAt hg' hVx a b))
        (contDiffAt_differentiableAt hφx) r]
    simp only [jacobian, Matrix.of_apply, add_mul, Finset.sum_mul]
    rw [add_assoc]
    congr 1
    ring
  -- Now compute the Koszul combination K(l, i, j) = (1/2)(∂_j g_{li} + ∂_i g_{lj} - ∂_l g_{ij}).
  have hkoszul : ∀ l : Fin n,
      (1 / 2 : ℝ) * (pderiv (fun y => g y l i) j x + pderiv (fun y => g y l j) i x -
        pderiv (fun y => g y i j) l x) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (1 / 2 : ℝ) * (pderiv (fun z => g' z c a) b (φ x) +
          pderiv (fun z => g' z c b) a (φ x) - pderiv (fun z => g' z a b) c (φ x)) *
          jacobian φ x c l * jacobian φ x a i * jacobian φ x b j) +
      (∑ c : Fin n, ∑ a : Fin n,
        g' (φ x) c a * jacobian φ x c l * pderiv (fun y => jacobian φ y a i) j x) := by
    intro l
    rw [hdg l i j, hdg l j i, hdg i j l]
    have hsym_g' : ∀ a b : Fin n, g' (φ x) a b = g' (φ x) b a := fun a b =>
      (hg'.2.2 (φ x) hVx).1.apply b a
    have hH : ∀ a p q : Fin n,
        pderiv (fun y => jacobian φ y a p) q x = pderiv (fun y => jacobian φ y a q) p x :=
      pderiv_jacobian_symm hg.1 hφ hx
    -- Split the derivative part and Hessian part cleanly.
    have hpart1 :
        (1 / 2 : ℝ) *
          ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              pderiv (fun z => g' z a b) c (φ x) *
                jacobian φ x c j * jacobian φ x a l * jacobian φ x b i) +
           (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              pderiv (fun z => g' z a b) c (φ x) *
                jacobian φ x c i * jacobian φ x a l * jacobian φ x b j) -
           (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              pderiv (fun z => g' z a b) c (φ x) *
                jacobian φ x c l * jacobian φ x a i * jacobian φ x b j)) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (1 / 2 : ℝ) * (pderiv (fun z => g' z c a) b (φ x) +
            pderiv (fun z => g' z c b) a (φ x) - pderiv (fun z => g' z a b) c (φ x)) *
            jacobian φ x c l * jacobian φ x a i * jacobian φ x b j := by
      have s1 :
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              pderiv (fun z => g' z a b) c (φ x) *
                jacobian φ x c j * jacobian φ x a l * jacobian φ x b i) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            pderiv (fun z => g' z c a) b (φ x) *
              jacobian φ x c l * jacobian φ x a i * jacobian φ x b j := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_rhs => arg 2; ext b; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      have s2 :
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              pderiv (fun z => g' z a b) c (φ x) *
                jacobian φ x c i * jacobian φ x a l * jacobian φ x b j) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            pderiv (fun z => g' z c b) a (φ x) *
              jacobian φ x c l * jacobian φ x a i * jacobian φ x b j := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      rw [s1, s2]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    have hpart2 :
        (1 / 2 : ℝ) *
          ((∑ a : Fin n, ∑ b : Fin n,
              g' (φ x) a b *
                (pderiv (fun y => jacobian φ y a l) j x * jacobian φ x b i +
                 jacobian φ x a l * pderiv (fun y => jacobian φ y b i) j x)) +
           (∑ a : Fin n, ∑ b : Fin n,
              g' (φ x) a b *
                (pderiv (fun y => jacobian φ y a l) i x * jacobian φ x b j +
                 jacobian φ x a l * pderiv (fun y => jacobian φ y b j) i x)) -
           (∑ a : Fin n, ∑ b : Fin n,
              g' (φ x) a b *
                (pderiv (fun y => jacobian φ y a i) l x * jacobian φ x b j +
                 jacobian φ x a i * pderiv (fun y => jacobian φ y b j) l x))) =
        ∑ c : Fin n, ∑ a : Fin n,
          g' (φ x) c a * jacobian φ x c l * pderiv (fun y => jacobian φ y a i) j x := by
      have hswap :
          (∑ a : Fin n, ∑ b : Fin n,
              g' (φ x) a b *
                (pderiv (fun y => jacobian φ y a i) l x * jacobian φ x b j +
                 jacobian φ x a i * pderiv (fun y => jacobian φ y b j) l x)) =
          ∑ a : Fin n, ∑ b : Fin n,
            g' (φ x) a b *
              (pderiv (fun y => jacobian φ y a l) i x * jacobian φ x b j +
               pderiv (fun y => jacobian φ y a l) j x * jacobian φ x b i) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [hH a i l]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [hsym_g' b a, hH a j l]; ring
      rw [hswap]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hH a j i]
      ring
    linarith
  -- Multiply by `J_{d,m} (g x)⁻¹_{m,l}` and use `J (g x)⁻¹ = (g' (φ x))⁻¹ (Jᵀ)⁻¹`.
  have hdet_g : IsUnit (g x).det := isUnit_det_of_posDef (hg.2.2 x hx).2
  have hdet_g' : IsUnit (g' (φ x)).det := isUnit_det_of_posDef (hg'.2.2 (φ x) hVx).2
  have hdet_J : IsUnit (jacobian φ x).det :=
    jacobian_isUnit_det (hg.2.2 x hx).2 (hiso x hx)
  have hJginv : ∀ c : Fin n,
      ∑ m : Fin n, ∑ l : Fin n, jacobian φ x d m * (g x)⁻¹ m l * jacobian φ x c l =
        (g' (φ x))⁻¹ d c := by
    intro c
    have hmat : jacobian φ x * (g x)⁻¹ * (jacobian φ x).transpose = (g' (φ x))⁻¹ := by
      have hmul : (jacobian φ x * (g x)⁻¹ * (jacobian φ x).transpose) * g' (φ x) = 1 := by
        have hstep : (jacobian φ x).transpose * g' (φ x) * jacobian φ x = g x := hiso x hx
        have h2 : (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) * jacobian φ x = 1 := by
          calc (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) * jacobian φ x
              = (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x) * jacobian φ x) := by
                simp [Matrix.mul_assoc]
            _ = (g x)⁻¹ * g x := by rw [hstep]
            _ = 1 := Matrix.nonsing_inv_mul (g x) hdet_g
        have h3 : (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) = (jacobian φ x)⁻¹ :=
          Matrix.inv_eq_left_inv h2 |>.symm
        calc jacobian φ x * (g x)⁻¹ * (jacobian φ x).transpose * g' (φ x)
            = jacobian φ x * ((g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x))) := by
              simp [Matrix.mul_assoc]
          _ = jacobian φ x * (jacobian φ x)⁻¹ := by rw [h3]
          _ = 1 := Matrix.mul_nonsing_inv (jacobian φ x) hdet_J
      exact Matrix.inv_eq_left_inv hmul |>.symm
    have hentry := congrFun (congrFun hmat d) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hentry
    rw [← hentry]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hLHS :
      ∑ m : Fin n, jacobian φ x d m * christoffel g x m i j =
      ∑ m : Fin n, ∑ l : Fin n, jacobian φ x d m * (g x)⁻¹ m l *
        ((1 / 2 : ℝ) * (pderiv (fun y => g y l i) j x + pderiv (fun y => g y l j) i x -
          pderiv (fun y => g y i j) l x)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [christoffel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hLHS]
  simp_rw [hkoszul, mul_add, Finset.sum_add_distrib]
  congr 1
  · -- First term: Γ' J J
    have h1 :
        (∑ m : Fin n, ∑ l : Fin n,
          jacobian φ x d m * (g x)⁻¹ m l *
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              (1 / 2 : ℝ) * (pderiv (fun z => g' z c a) b (φ x) +
                pderiv (fun z => g' z c b) a (φ x) - pderiv (fun z => g' z a b) c (φ x)) *
                jacobian φ x c l * jacobian φ x a i * jacobian φ x b j) =
        ∑ a : Fin n, ∑ b : Fin n,
          (∑ c : Fin n,
            (∑ m : Fin n, ∑ l : Fin n, jacobian φ x d m * (g x)⁻¹ m l * jacobian φ x c l) *
            ((1 / 2 : ℝ) * (pderiv (fun z => g' z c a) b (φ x) +
              pderiv (fun z => g' z c b) a (φ x) - pderiv (fun z => g' z a b) c (φ x)))) *
            jacobian φ x a i * jacobian φ x b j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [hJginv, christoffel, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  · -- Second term: ∂_j J_{d,i}
    have h2 :
        (∑ m : Fin n, ∑ l : Fin n,
          jacobian φ x d m * (g x)⁻¹ m l *
            ∑ c : Fin n, ∑ a : Fin n,
              g' (φ x) c a * jacobian φ x c l * pderiv (fun y => jacobian φ y a i) j x) =
        ∑ a : Fin n,
          (∑ c : Fin n,
            (∑ m : Fin n, ∑ l : Fin n, jacobian φ x d m * (g x)⁻¹ m l * jacobian φ x c l) *
            g' (φ x) c a) * pderiv (fun y => jacobian φ y a i) j x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h2]
    simp_rw [hJginv]
    have hinv_id : ∀ a : Fin n, ∑ c : Fin n, (g' (φ x))⁻¹ d c * g' (φ x) c a =
        if d = a then 1 else 0 := by
      intro a
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul (g' (φ x)) hdet_g') d) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hinv_id]
    simp

lemma pderiv_christoffel_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) (d i p r : Fin n) :
    (∑ m : Fin n, pderiv (fun y => jacobian φ y d m) r x * christoffel g x m i p +
      ∑ m : Fin n, jacobian φ x d m * pderiv (fun y => christoffel g y m i p) r x) =
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        pderiv (fun z => christoffel g' z d a b) c (φ x) *
          jacobian φ x c r * jacobian φ x a i * jacobian φ x b p) +
    (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          pderiv (fun y => jacobian φ y a i) r x * jacobian φ x b p) +
    (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          jacobian φ x a i * pderiv (fun y => jacobian φ y b p) r x) +
    pderiv (pderiv (fun y => jacobian φ y d i) p) r x := by
  have hφx : ContDiffAt ℝ (⊤ : ℕ∞) φ x := (hφ x hx).contDiffAt (hg.1.mem_nhds hx)
  have hVx : φ x ∈ V := hmaps hx
  have hJ : ∀ a q, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => jacobian φ y a q) x :=
    jacobian_contDiffAt hg.1 hφ hx
  have hΓ : ∀ m q s, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => christoffel g y m q s) x :=
    christoffel_contDiffAt hg hx
  have hΓ' : ∀ m q s, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => christoffel g' z m q s) (φ x) :=
    christoffel_contDiffAt hg' hVx
  have hΓ'φ : ∀ m q s, DifferentiableAt ℝ (fun y => christoffel g' (φ y) m q s) x := fun m q s =>
    (contDiffAt_differentiableAt (hΓ' m q s)).comp x (contDiffAt_differentiableAt hφx)
  have hev :
      (fun y => ∑ m : Fin n, jacobian φ y d m * christoffel g y m i p) =ᶠ[nhds x]
      (fun y => (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ y) d a b * jacobian φ y a i * jacobian φ y b p) +
        pderiv (fun w => jacobian φ w d i) p y) := by
    filter_upwards [hg.1.mem_nhds hx] with y hy
    exact christoffel_pullback hg hg' hφ hmaps hiso hy d i p
  have hpd := pderiv_congr_eventuallyEq hev r
  have hlhs :
      pderiv (fun y => ∑ m : Fin n, jacobian φ y d m * christoffel g y m i p) r x =
      (∑ m : Fin n, pderiv (fun y => jacobian φ y d m) r x * christoffel g x m i p +
        ∑ m : Fin n, jacobian φ x d m * pderiv (fun y => christoffel g y m i p) r x) := by
    rw [pderiv_sum _ (fun m _ => diff_mul (contDiffAt_differentiableAt (hJ d m))
      (contDiffAt_differentiableAt (hΓ m i p)))]
    simp_rw [pderiv_mul (contDiffAt_differentiableAt (hJ d _))
      (contDiffAt_differentiableAt (hΓ _ i p)), Finset.sum_add_distrib]
  have hrhs :
      pderiv (fun y => (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ y) d a b * jacobian φ y a i * jacobian φ y b p) +
        pderiv (fun w => jacobian φ w d i) p y) r x =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          pderiv (fun z => christoffel g' z d a b) c (φ x) *
            jacobian φ x c r * jacobian φ x a i * jacobian φ x b p) +
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            pderiv (fun y => jacobian φ y a i) r x * jacobian φ x b p) +
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            jacobian φ x a i * pderiv (fun y => jacobian φ y b p) r x) +
      pderiv (pderiv (fun y => jacobian φ y d i) p) r x := by
    have hs : DifferentiableAt ℝ (fun y => ∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ y) d a b * jacobian φ y a i * jacobian φ y b p) x :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        diff_mul (diff_mul (hΓ'φ d a b) (contDiffAt_differentiableAt (hJ a i)))
          (contDiffAt_differentiableAt (hJ b p))
    rw [pderiv_add hs (contDiffAt_differentiableAt (pderiv_contDiffAt (hJ d i) p))]
    congr 1
    rw [pderiv_sum _ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      diff_mul (diff_mul (hΓ'φ d a b) (contDiffAt_differentiableAt (hJ a i)))
        (contDiffAt_differentiableAt (hJ b p)))]
    simp_rw [pderiv_sum _ (fun b _ =>
      diff_mul (diff_mul (hΓ'φ d _ b) (contDiffAt_differentiableAt (hJ _ i)))
        (contDiffAt_differentiableAt (hJ b p)))]
    simp_rw [pderiv_mul (diff_mul (hΓ'φ d _ _) (contDiffAt_differentiableAt (hJ _ i)))
      (contDiffAt_differentiableAt (hJ _ p)),
      pderiv_mul (hΓ'φ d _ _) (contDiffAt_differentiableAt (hJ _ i)),
      pderiv_comp_vec (contDiffAt_differentiableAt (hΓ' d _ _))
        (contDiffAt_differentiableAt hφx) r]
    simp only [jacobian, Matrix.of_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  linarith

lemma riemann_pullback_Lterm {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) (d i p r : Fin n) :
    ∑ m : Fin n, pderiv (fun y => jacobian φ y d m) r x * christoffel g x m i p =
      (∑ l : Fin n, jacobian φ x d l *
        ∑ m : Fin n, christoffel g x l r m * christoffel g x m i p) -
      (∑ u : Fin n, ∑ v : Fin n,
        christoffel g' (φ x) d u v *
          (∑ m : Fin n, jacobian φ x u m * christoffel g x m i p) * jacobian φ x v r) := by
  have hH : ∀ m : Fin n,
      pderiv (fun y => jacobian φ y d m) r x =
        ∑ l : Fin n, jacobian φ x d l * christoffel g x l m r -
        ∑ u : Fin n, ∑ v : Fin n,
          christoffel g' (φ x) d u v * jacobian φ x u m * jacobian φ x v r := fun m => by
    have h := christoffel_pullback hg hg' hφ hmaps hiso hx d m r
    linarith
  have hrew :
      (∑ m : Fin n, pderiv (fun y => jacobian φ y d m) r x * christoffel g x m i p) =
      ∑ m : Fin n,
        ((∑ l : Fin n, jacobian φ x d l * christoffel g x l m r) * christoffel g x m i p -
         (∑ u : Fin n, ∑ v : Fin n,
            christoffel g' (φ x) d u v * jacobian φ x u m * jacobian φ x v r) *
            christoffel g x m i p) :=
    Finset.sum_congr rfl fun m _ => by rw [hH m, sub_mul]
  rw [hrew, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
      rw [christoffel_symm hg hx l m r]; ring
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => by ring

lemma riemann_pullback_Rterm {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) (d i p r : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          pderiv (fun y => jacobian φ y a i) r x * jacobian φ x b p) +
    (∑ u : Fin n, ∑ v : Fin n,
        christoffel g' (φ x) d u v *
          (∑ m : Fin n, jacobian φ x u m * christoffel g x m i p) * jacobian φ x v r) =
    (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          (∑ m : Fin n, jacobian φ x a m * christoffel g x m i r) * jacobian φ x b p) +
    (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          (∑ m : Fin n, jacobian φ x a m * christoffel g x m i p) * jacobian φ x b r) -
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (∑ l : Fin n, christoffel g' (φ x) d b l * christoffel g' (φ x) l a c) *
          jacobian φ x a i * jacobian φ x b p * jacobian φ x c r) := by
  have hVx : φ x ∈ V := hmaps hx
  have hH : ∀ a : Fin n,
      pderiv (fun y => jacobian φ y a i) r x =
        ∑ m : Fin n, jacobian φ x a m * christoffel g x m i r -
        ∑ u : Fin n, ∑ v : Fin n,
          christoffel g' (φ x) a u v * jacobian φ x u i * jacobian φ x v r := fun a => by
    have h := christoffel_pullback hg hg' hφ hmaps hiso hx a i r
    linarith
  have hrew :
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            pderiv (fun y => jacobian φ y a i) r x * jacobian φ x b p) =
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            (∑ m : Fin n, jacobian φ x a m * christoffel g x m i r) * jacobian φ x b p) -
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            (∑ u : Fin n, ∑ v : Fin n,
              christoffel g' (φ x) a u v * jacobian φ x u i * jacobian φ x v r) *
            jacobian φ x b p) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hH a]; ring
  have hquad :
      (∑ a : Fin n, ∑ b : Fin n,
        christoffel g' (φ x) d a b *
          (∑ u : Fin n, ∑ v : Fin n,
            christoffel g' (φ x) a u v * jacobian φ x u i * jacobian φ x v r) *
          jacobian φ x b p) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (∑ l : Fin n, christoffel g' (φ x) d b l * christoffel g' (φ x) l a c) *
          jacobian φ x a i * jacobian φ x b p * jacobian φ x c r := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext l; arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    rw [christoffel_symm hg' hVx d l b]; ring
  rw [hrew, hquad]
  ring

lemma riemann_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) (d i j k : Fin n) :
    ∑ m : Fin n, jacobian φ x d m * riemannTensor g x m i j k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        riemannTensor g' (φ x) d a b c *
          jacobian φ x a i * jacobian φ x b j * jacobian φ x c k := by
  have hdiff_jk := pderiv_christoffel_pullback hg hg' hφ hmaps hiso hx d i j k
  have hdiff_kj := pderiv_christoffel_pullback hg hg' hφ hmaps hiso hx d i k j
  have hLjk := riemann_pullback_Lterm hg hg' hφ hmaps hiso hx d i j k
  have hLkj := riemann_pullback_Lterm hg hg' hφ hmaps hiso hx d i k j
  have hRjk := riemann_pullback_Rterm hg hg' hφ hmaps hiso hx d i j k
  have hRkj := riemann_pullback_Rterm hg hg' hφ hmaps hiso hx d i k j
  have hcomm3 : pderiv (pderiv (fun y => jacobian φ y d i) j) k x =
      pderiv (pderiv (fun y => jacobian φ y d i) k) j x :=
    pderiv_comm (jacobian_contDiffAt hg.1 hφ hx d i) j k
  have hcancel_b :
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            jacobian φ x a i * pderiv (fun y => jacobian φ y b j) k x) =
      (∑ a : Fin n, ∑ b : Fin n,
          christoffel g' (φ x) d a b *
            jacobian φ x a i * pderiv (fun y => jacobian φ y b k) j x) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [pderiv_jacobian_symm hg.1 hφ hx b j k]
  have hLHS_final :
      ∑ m : Fin n, jacobian φ x d m * riemannTensor g x m i j k =
      ((∑ m : Fin n, jacobian φ x d m * pderiv (fun y => christoffel g y m i j) k x) -
       (∑ m : Fin n, jacobian φ x d m * pderiv (fun y => christoffel g y m i k) j x)) +
      ((∑ l : Fin n, jacobian φ x d l *
          ∑ m : Fin n, christoffel g x l k m * christoffel g x m i j) -
       (∑ l : Fin n, jacobian φ x d l *
          ∑ m : Fin n, christoffel g x l j m * christoffel g x m i k)) := by
    simp only [riemannTensor, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have hRHS_final :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        riemannTensor g' (φ x) d a b c *
          jacobian φ x a i * jacobian φ x b j * jacobian φ x c k =
      ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          pderiv (fun z => christoffel g' z d a b) c (φ x) *
            jacobian φ x c k * jacobian φ x a i * jacobian φ x b j) -
       (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          pderiv (fun z => christoffel g' z d a b) c (φ x) *
            jacobian φ x c j * jacobian φ x a i * jacobian φ x b k)) +
      ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (∑ l : Fin n, christoffel g' (φ x) d b l * christoffel g' (φ x) l a c) *
            jacobian φ x a i * jacobian φ x b k * jacobian φ x c j) -
       (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (∑ l : Fin n, christoffel g' (φ x) d b l * christoffel g' (φ x) l a c) *
            jacobian φ x a i * jacobian φ x b j * jacobian φ x c k)) := by
    have hsplit :
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          riemannTensor g' (φ x) d a b c *
            jacobian φ x a i * jacobian φ x b j * jacobian φ x c k) =
        ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            pderiv (fun z => christoffel g' z d a b) c (φ x) *
              jacobian φ x a i * jacobian φ x b j * jacobian φ x c k) -
         (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            pderiv (fun z => christoffel g' z d a c) b (φ x) *
              jacobian φ x a i * jacobian φ x b j * jacobian φ x c k)) +
        ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ l : Fin n, christoffel g' (φ x) d c l * christoffel g' (φ x) l a b) *
              jacobian φ x a i * jacobian φ x b j * jacobian φ x c k) -
         (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ l : Fin n, christoffel g' (φ x) d b l * christoffel g' (φ x) l a c) *
              jacobian φ x a i * jacobian φ x b j * jacobian φ x c k)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [riemannTensor, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hLHS_final, hRHS_final]
  linarith

lemma ricciTensor_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ricciTensor g x = (jacobian φ x).transpose * ricciTensor g' (φ x) * jacobian φ x := by
  have hdet_J : IsUnit (jacobian φ x).det :=
    jacobian_isUnit_det (hg.2.2 x hx).2 (hiso x hx)
  ext i j
  rw [ricciTensor_eq_sum_riemann]
  have hmul :
      ∑ k : Fin n, riemannTensor g x k i j k =
      ∑ k : Fin n, ∑ d : Fin n, (jacobian φ x)⁻¹ k d *
        (∑ m : Fin n, jacobian φ x d m * riemannTensor g x m i j k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hid : ∀ m : Fin n, ∑ d : Fin n, (jacobian φ x)⁻¹ k d * jacobian φ x d m =
        if k = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul (jacobian φ x) hdet_J) k) m
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    calc riemannTensor g x k i j k
        = ∑ m : Fin n, (if k = m then 1 else 0) * riemannTensor g x m i j k := by simp
      _ = ∑ m : Fin n, (∑ d : Fin n, (jacobian φ x)⁻¹ k d * jacobian φ x d m) *
            riemannTensor g x m i j k := by
          refine Finset.sum_congr rfl fun m _ => by rw [hid m]
      _ = ∑ m : Fin n, ∑ d : Fin n,
            (jacobian φ x)⁻¹ k d * (jacobian φ x d m * riemannTensor g x m i j k) := by
          simp_rw [Finset.sum_mul, mul_assoc]
  rw [hmul]
  simp_rw [riemann_pullback hg hg' hφ hmaps hiso hx]
  have hcontract :
      (∑ k : Fin n, ∑ d : Fin n, (jacobian φ x)⁻¹ k d *
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          riemannTensor g' (φ x) d a b c *
            jacobian φ x a i * jacobian φ x b j * jacobian φ x c k) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n,
          (∑ k : Fin n, jacobian φ x c k * (jacobian φ x)⁻¹ k d) *
          riemannTensor g' (φ x) d a b c) * jacobian φ x a i * jacobian φ x b j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hcontract]
  have hJinv : ∀ c d : Fin n,
      ∑ k : Fin n, jacobian φ x c k * (jacobian φ x)⁻¹ k d = if c = d then 1 else 0 := by
    intro c d
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv (jacobian φ x) hdet_J) c) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hJinv]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [← ricciTensor_eq_sum_riemann]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma shapeOp_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    (g x)⁻¹ * ricciTensor g x =
      (jacobian φ x)⁻¹ * ((g' (φ x))⁻¹ * ricciTensor g' (φ x)) * jacobian φ x := by
  have hdet_g : IsUnit (g x).det := isUnit_det_of_posDef (hg.2.2 x hx).2
  have hdet_g' : IsUnit (g' (φ x)).det := isUnit_det_of_posDef (hg'.2.2 (φ x) (hmaps hx)).2
  have hdet_J : IsUnit (jacobian φ x).det :=
    jacobian_isUnit_det (hg.2.2 x hx).2 (hiso x hx)
  have hginv : (g x)⁻¹ * (jacobian φ x).transpose = (jacobian φ x)⁻¹ * (g' (φ x))⁻¹ := by
    have h1 : (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) * jacobian φ x = 1 := by
      calc (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) * jacobian φ x
          = (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x) * jacobian φ x) := by
            simp [Matrix.mul_assoc]
        _ = (g x)⁻¹ * g x := by rw [hiso x hx]
        _ = 1 := Matrix.nonsing_inv_mul (g x) hdet_g
    have h2 : (g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x)) = (jacobian φ x)⁻¹ :=
      Matrix.inv_eq_left_inv h1 |>.symm
    calc (g x)⁻¹ * (jacobian φ x).transpose
        = (g x)⁻¹ * (jacobian φ x).transpose * (g' (φ x) * (g' (φ x))⁻¹) := by
          rw [Matrix.mul_nonsing_inv (g' (φ x)) hdet_g', Matrix.mul_one]
      _ = ((g x)⁻¹ * ((jacobian φ x).transpose * g' (φ x))) * (g' (φ x))⁻¹ := by
          simp [Matrix.mul_assoc]
      _ = (jacobian φ x)⁻¹ * (g' (φ x))⁻¹ := by rw [h2]
  rw [ricciTensor_pullback hg hg' hφ hmaps hiso hx]
  calc (g x)⁻¹ * ((jacobian φ x).transpose * ricciTensor g' (φ x) * jacobian φ x)
      = ((g x)⁻¹ * (jacobian φ x).transpose) * ricciTensor g' (φ x) * jacobian φ x := by
        simp [Matrix.mul_assoc]
    _ = (jacobian φ x)⁻¹ * ((g' (φ x))⁻¹ * ricciTensor g' (φ x)) * jacobian φ x := by
        rw [hginv]; simp [Matrix.mul_assoc]

lemma scalarCurv_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    scalarCurv g x = scalarCurv g' (φ x) := by
  have hdet_J : IsUnit (jacobian φ x).det :=
    jacobian_isUnit_det (hg.2.2 x hx).2 (hiso x hx)
  unfold scalarCurv
  rw [shapeOp_pullback hg hg' hφ hmaps hiso hx, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv (jacobian φ x) hdet_J, Matrix.one_mul]

lemma ricciNormSq_pullback {n : ℕ} {U V : Set (Fin n → ℝ)}
    {g g' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : IsSmoothRiemannianMetric U g) (hg' : IsSmoothRiemannianMetric V g')
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hmaps : Set.MapsTo φ U V)
    (hiso : ∀ y ∈ U, (jacobian φ y).transpose * g' (φ y) * jacobian φ y = g y)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ricciNormSq g x = ricciNormSq g' (φ x) := by
  have hdet_J : IsUnit (jacobian φ x).det :=
    jacobian_isUnit_det (hg.2.2 x hx).2 (hiso x hx)
  unfold ricciNormSq
  rw [shapeOp_pullback hg hg' hφ hmaps hiso hx]
  set A := (g' (φ x))⁻¹ * ricciTensor g' (φ x)
  set J := jacobian φ x
  have hsq : (J⁻¹ * A * J) * (J⁻¹ * A * J) = J⁻¹ * (A * A) * J := by
    calc (J⁻¹ * A * J) * (J⁻¹ * A * J)
        = J⁻¹ * A * (J * J⁻¹) * A * J := by simp [Matrix.mul_assoc]
      _ = J⁻¹ * (A * A) * J := by
          rw [Matrix.mul_nonsing_inv J hdet_J, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv J hdet_J, Matrix.one_mul]

/-! ### Part 3: Curvature invariants of a multiply warped product with Einstein fibers -/

lemma warpedDomain_isOpen {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)} (hW : ∀ r, IsOpen (W r)) :
    IsOpen (warpedDomain e I W) := by
  have h1 : IsOpen {y : Fin n → ℝ | baseCoord e y ∈ I} :=
    hI.preimage (continuous_apply (e.symm (Sum.inl ())))
  have h2 : IsOpen (⋂ r : Fin k, {y : Fin n → ℝ | fiberCoord e r y ∈ W r}) :=
    isOpen_iInter_of_finite fun r =>
      (hW r).preimage (continuous_pi fun a => continuous_apply (e.symm (Sum.inr ⟨r, a⟩)))
  have heq : warpedDomain e I W =
      {y | baseCoord e y ∈ I} ∩ (⋂ r : Fin k, {y | fiberCoord e r y ∈ W r}) := by
    ext y; simp [warpedDomain]
  rw [heq]
  exact h1.inter h2

lemma warpedMetric_isMetric {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r)) :
    IsSmoothRiemannianMetric (warpedDomain e I W) (warpedMetric e h gF) := by
  refine ⟨warpedDomain_isOpen e hI fun r => (hgF r).1, ?_, ?_⟩
  · intro i j
    unfold warpedMetric
    simp only [Matrix.of_apply]
    cases hi : e i with
    | inl u =>
      cases hj : e j with
      | inl v => exact contDiffOn_const
      | inr p => exact contDiffOn_const
    | inr p₁ =>
      cases hj : e j with
      | inl v => exact contDiffOn_const
      | inr p₂ =>
        rcases p₁ with ⟨r₁, a₁⟩
        rcases p₂ with ⟨r₂, a₂⟩
        by_cases hr : r₁ = r₂
        · subst hr
          simp only [↓reduceDIte]
          have hbase : ContDiffOn ℝ (⊤ : ℕ∞) (baseCoord e) (warpedDomain e I W) :=
            (contDiff_apply ℝ ℝ (e.symm (Sum.inl ()))).contDiffOn
          have hfib : ContDiffOn ℝ (⊤ : ℕ∞) (fiberCoord e r₁) (warpedDomain e I W) :=
            (contDiff_pi.mpr fun a => contDiff_apply ℝ ℝ (e.symm (Sum.inr ⟨r₁, a⟩))).contDiffOn
          have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h r₁ (baseCoord e y)) (warpedDomain e I W) :=
            (hh r₁).1.comp hbase (fun y hy => hy.1)
          have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => gF r₁ (fiberCoord e r₁ y) a₁ a₂) (warpedDomain e I W) :=
            ((hgF r₁).2.1 a₁ a₂).comp hfib (fun y hy => hy.2 r₁)
          exact (h1.pow 2).mul h2
        · simp only [hr, ↓reduceDIte]
          exact contDiffOn_const
  · intro y hy
    constructor
    · ext i j
      simp only [Matrix.transpose_apply, warpedMetric, Matrix.of_apply]
      cases hi : e i with
      | inl u =>
        cases hj : e j with
        | inl v => rfl
        | inr p => rfl
      | inr p₁ =>
        cases hj : e j with
        | inl v => rfl
        | inr p₂ =>
          rcases p₁ with ⟨r₁, a₁⟩
          rcases p₂ with ⟨r₂, a₂⟩
          by_cases hr : r₁ = r₂
          · subst hr
            simp only [↓reduceDIte]
            rw [((hgF r₁).2.2 (fiberCoord e r₁ y) (hy.2 r₁)).1.apply a₁ a₂]
          · simp [hr, Ne.symm hr]
    · intro v hv
      have hquad :
          dotProduct v ((warpedMetric e h gF y).mulVec v) =
          (v (e.symm (Sum.inl ()))) ^ 2 +
          ∑ r : Fin k, (h r (baseCoord e y)) ^ 2 *
            dotProduct (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))
              ((gF r (fiberCoord e r y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        congr 1
        · rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique]
          simp [warpedMetric, sq]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
            Fintype.sum_sigma]
          simp only [warpedMetric, Matrix.of_apply, Equiv.apply_symm_apply, zero_mul, zero_add]
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceDIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          · intro r' _ hr'
            simp [Ne.symm hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hquad]
      have hnn : ∀ r : Fin k, 0 ≤ (h r (baseCoord e y)) ^ 2 *
          dotProduct (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))
            ((gF r (fiberCoord e r y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))) := by
        intro r
        by_cases hvr : (fun a => v (e.symm (Sum.inr ⟨r, a⟩))) = 0
        · simp [hvr]
        · exact mul_nonneg (sq_nonneg _)
            (le_of_lt (((hgF r).2.2 (fiberCoord e r y) (hy.2 r)).2 _ hvr))
      by_cases hv0 : v (e.symm (Sum.inl ())) ≠ 0
      · have hpos0 : 0 < (v (e.symm (Sum.inl ()))) ^ 2 := sq_pos_of_ne_zero hv0
        have hsum_nn : 0 ≤ ∑ r : Fin k, (h r (baseCoord e y)) ^ 2 *
            dotProduct (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))
              ((gF r (fiberCoord e r y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))) :=
          Finset.sum_nonneg fun r _ => hnn r
        linarith
      · push Not at hv0
        have hex : ∃ r : Fin k, (fun a => v (e.symm (Sum.inr ⟨r, a⟩))) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hv
          ext i
          cases hi : e i with
          | inl u =>
            have hiu : i = e.symm (Sum.inl ()) := by
              apply e.injective; rw [hi, Equiv.apply_symm_apply]
            rw [hiu, hv0]; rfl
          | inr p =>
            rcases p with ⟨r, a⟩
            have hip : i = e.symm (Sum.inr ⟨r, a⟩) := by
              apply e.injective; rw [hi, Equiv.apply_symm_apply]
            rw [hip]
            exact congrFun (hall r) a
        rcases hex with ⟨r₀, hr₀⟩
        have hposr : 0 < (h r₀ (baseCoord e y)) ^ 2 *
            dotProduct (fun a => v (e.symm (Sum.inr ⟨r₀, a⟩)))
              ((gF r₀ (fiberCoord e r₀ y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r₀, a⟩)))) :=
          mul_pos (sq_pos_of_pos ((hh r₀).2 _ hy.1))
            (((hgF r₀).2.2 (fiberCoord e r₀ y) (hy.2 r₀)).2 _ hr₀)
        have hle : (h r₀ (baseCoord e y)) ^ 2 *
            dotProduct (fun a => v (e.symm (Sum.inr ⟨r₀, a⟩)))
              ((gF r₀ (fiberCoord e r₀ y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r₀, a⟩)))) ≤
            ∑ r : Fin k, (h r (baseCoord e y)) ^ 2 *
              dotProduct (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))
                ((gF r (fiberCoord e r y)).mulVec (fun a => v (e.symm (Sum.inr ⟨r, a⟩)))) :=
          Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r₀)
        rw [hv0] at *
        linarith

lemma warpedMetric_inv {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) :
    (warpedMetric e h gF y)⁻¹ = Matrix.of fun i j =>
      match e i, e j with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩ =>
        if hr : r₁ = r₂ then
          ((h r₁ (baseCoord e y)) ^ 2)⁻¹ * (gF r₁ (fiberCoord e r₁ y))⁻¹ a₁ (hr ▸ a₂)
        else 0
      | _, _ => 0 := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, warpedMetric, Matrix.of_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  cases hi : e i with
  | inl u =>
    cases hj : e j with
    | inl v =>
      have hij : i = j := e.injective (hi.trans hj.symm)
      simp [hij, Equiv.apply_symm_apply]
    | inr p =>
      have hij : i ≠ j := fun h' => by rw [h', hj] at hi; cases hi
      simp [hij, Equiv.apply_symm_apply]
  | inr p₁ =>
    rcases p₁ with ⟨r₁, a₁⟩
    cases hj : e j with
    | inl v =>
      have hij : i ≠ j := fun h' => by rw [h', hj] at hi; cases hi
      simp [hij, Equiv.apply_symm_apply]
    | inr p₂ =>
      rcases p₂ with ⟨r₂, a₂⟩
      simp only [Equiv.apply_symm_apply, zero_mul, zero_add]
      by_cases hr : r₁ = r₂
      · subst hr
        rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceDIte]
          have hne : (h r₁ (baseCoord e y)) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hh r₁ _ hy.1))
          have hdet : IsUnit (gF r₁ (fiberCoord e r₁ y)).det :=
            isUnit_det_of_posDef ((hgF r₁).2.2 _ (hy.2 r₁)).2
          have hmul : ∑ c : Fin (d r₁),
              gF r₁ (fiberCoord e r₁ y) a₁ c * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂ =
              if a₁ = a₂ then 1 else 0 := by
            have := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) a₁) a₂
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          have hcalc :
              ∑ c : Fin (d r₁),
                ((h r₁ (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ c) *
                (((h r₁ (baseCoord e y)) ^ 2)⁻¹ * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂) =
              ∑ c : Fin (d r₁),
                gF r₁ (fiberCoord e r₁ y) a₁ c * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂ := by
            refine Finset.sum_congr rfl fun c _ => ?_
            calc ((h r₁ (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ c) *
                  (((h r₁ (baseCoord e y)) ^ 2)⁻¹ * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂)
                = ((h r₁ (baseCoord e y)) ^ 2 * ((h r₁ (baseCoord e y)) ^ 2)⁻¹) *
                  (gF r₁ (fiberCoord e r₁ y) a₁ c * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂) := by ring
              _ = gF r₁ (fiberCoord e r₁ y) a₁ c * (gF r₁ (fiberCoord e r₁ y))⁻¹ c a₂ := by
                  rw [mul_inv_cancel₀ hne, one_mul]
          rw [hcalc, hmul]
          by_cases ha : a₁ = a₂
          · subst ha
            have hij : i = j := e.injective (hi.trans hj.symm)
            simp [hij]
          · have hij : i ≠ j := fun h' => by
              rw [h', hj] at hi
              exact ha (by simpa using hi.symm)
            simp [ha, hij]
        · intro r' _ hr'
          simp [Ne.symm hr']
        · intro hr'; exact absurd (Finset.mem_univ r₁) hr'
      · have hij : i ≠ j := fun h' => by
          rw [h', hj] at hi
          exact hr ((by simpa using hi.symm : r₁ = r₂ ∧ _).1)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : r₁ = r'
        · subst h1; simp [hr]
        · simp [h1]

lemma differentiableAt_fiberCoord {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r))) (r : Fin k) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (fiberCoord e r) y :=
  differentiableAt_pi.mpr fun a => differentiableAt_coord (e.symm (Sum.inr ⟨r, a⟩)) y

lemma pderiv_baseCoord {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {ψ : ℝ → ℝ} {y : Fin n → ℝ} (hψ : DifferentiableAt ℝ ψ (baseCoord e y)) (j : Fin n) :
    pderiv (fun z => ψ (baseCoord e z)) j y =
      match e j with
      | Sum.inl _ => deriv ψ (baseCoord e y)
      | Sum.inr _ => 0 := by
  have hb : DifferentiableAt ℝ (baseCoord e) y :=
    differentiableAt_coord (e.symm (Sum.inl ())) y
  rw [pderiv_comp_real hψ hb j]
  change deriv ψ (baseCoord e y) *
    pderiv (fun z : Fin n → ℝ => z (e.symm (Sum.inl ()))) j y = _
  rw [pderiv_coord]
  cases hj : e j with
  | inl u =>
    have hjeq : j = e.symm (Sum.inl ()) := by
      apply e.injective; rw [hj, Equiv.apply_symm_apply]
    simp [hjeq]
  | inr p =>
    have hjne : j ≠ e.symm (Sum.inl ()) := fun h' => by
      have := congrArg e h'; rw [hj, Equiv.apply_symm_apply] at this; cases this
    simp [hjne]

lemma pderiv_fiberCoord {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r))) (r : Fin k)
    {ψ : (Fin (d r) → ℝ) → ℝ} {y : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ (fiberCoord e r y)) (j : Fin n) :
    pderiv (fun z => ψ (fiberCoord e r z)) j y =
      match e j with
      | Sum.inl _ => 0
      | Sum.inr ⟨r', c⟩ => if hr : r = r' then pderiv ψ (hr ▸ c) (fiberCoord e r y) else 0 := by
  have hf : DifferentiableAt ℝ (fiberCoord e r) y :=
    differentiableAt_fiberCoord e r y
  rw [pderiv_comp_vec hψ hf j]
  simp_rw [fiberCoord, pderiv_coord]
  cases hj : e j with
  | inl u =>
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : j ≠ e.symm (Sum.inr ⟨r, a⟩) := fun h' => by
      have := congrArg e h'; rw [hj, Equiv.apply_symm_apply] at this; cases this
    simp [hne]
  | inr p =>
    rcases p with ⟨r', c⟩
    by_cases hr : r = r'
    · subst hr
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single c]
      · have hjeq : j = e.symm (Sum.inr ⟨r, c⟩) := by
          apply e.injective; rw [hj, Equiv.apply_symm_apply]
        simp [hjeq]
      · intro a _ hac
        have hne : j ≠ e.symm (Sum.inr ⟨r, a⟩) := fun h' => by
          have := congrArg e h'; rw [hj, Equiv.apply_symm_apply] at this
          exact hac (by simpa using this.symm)
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : j ≠ e.symm (Sum.inr ⟨r, a⟩) := fun h' => by
        have := congrArg e h'; rw [hj, Equiv.apply_symm_apply] at this
        exact hr ((by simpa using this.symm : r = r' ∧ _).1)
      simp [hne]

/-- Logarithmic derivative `q_r(s) = h_r'(s) / h_r(s)` of the `r`-th warping function. -/
noncomputable def warpLogDeriv (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv h s / h s

lemma warpedMetric_christoffel {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) (m i j : Fin n) :
    christoffel (warpedMetric e h gF) y m i j =
      match e m, e i, e j with
      | Sum.inl _, Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩ =>
        if hr : r₁ = r₂ then
          -(h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) *
            gF r₁ (fiberCoord e r₁ y) a₁ (hr ▸ a₂))
        else 0
      | Sum.inr ⟨r, a⟩, Sum.inl _, Sum.inr ⟨r₂, b⟩ =>
        if hr : r = r₂ then
          warpLogDeriv (h r) (baseCoord e y) * (if a = (hr ▸ b) then 1 else 0)
        else 0
      | Sum.inr ⟨r, a⟩, Sum.inr ⟨r₁, b⟩, Sum.inl _ =>
        if hr : r = r₁ then
          warpLogDeriv (h r) (baseCoord e y) * (if a = (hr ▸ b) then 1 else 0)
        else 0
      | Sum.inr ⟨r, a⟩, Sum.inr ⟨r₁, b⟩, Sum.inr ⟨r₂, c⟩ =>
        if h1 : r = r₁ then
          if h2 : r = r₂ then
            christoffel (gF r) (fiberCoord e r y) a (h1 ▸ b) (h2 ▸ c)
          else 0
        else 0
      | _, _, _ => 0 := by
  -- Helper for partial derivative of a single entry of `warpedMetric`
  have hpd_w : ∀ p q t : Fin n,
      pderiv (fun z => warpedMetric e h gF z p q) t y =
        match e p, e q, e t with
        | Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩, Sum.inl _ =>
          if hr : r₁ = r₂ then
            2 * h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) *
              gF r₁ (fiberCoord e r₁ y) a₁ (hr ▸ a₂)
          else 0
        | Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩, Sum.inr ⟨r₃, c⟩ =>
          if h12 : r₁ = r₂ then
            if h13 : r₁ = r₃ then
              (h r₁ (baseCoord e y)) ^ 2 *
                pderiv (fun w => gF r₁ w a₁ (h12 ▸ a₂)) (h13 ▸ c) (fiberCoord e r₁ y)
            else 0
          else 0
        | _, _, _ => 0 := by
    intro p q t
    unfold warpedMetric
    simp only [Matrix.of_apply]
    cases hp : e p with
    | inl u =>
      cases hq : e q with
      | inl v => simp [pderiv_const]
      | inr p₂ => simp [pderiv_const]
    | inr p₁ =>
      rcases p₁ with ⟨r₁, a₁⟩
      cases hq : e q with
      | inl v => simp [pderiv_const]
      | inr p₂ =>
        rcases p₂ with ⟨r₂, a₂⟩
        by_cases h12 : r₁ = r₂
        · subst h12
          simp only [↓reduceDIte]
          have hhr : DifferentiableAt ℝ (h r₁) (baseCoord e y) :=
            contDiffAt_differentiableAt (((hh r₁).1 _ hy.1).contDiffAt (hI.mem_nhds hy.1))
          have hsq : DifferentiableAt ℝ (fun s => (h r₁ s) ^ 2) (baseCoord e y) := hhr.pow 2
          have hbase : DifferentiableAt ℝ (baseCoord e) y :=
            differentiableAt_coord (e.symm (Sum.inl ())) y
          have hfib : DifferentiableAt ℝ (fiberCoord e r₁) y :=
            differentiableAt_fiberCoord e r₁ y
          have hg1 : DifferentiableAt ℝ (fun w => gF r₁ w a₁ a₂) (fiberCoord e r₁ y) :=
            contDiffAt_differentiableAt (metric_contDiffAt (hgF r₁) (hy.2 r₁) a₁ a₂)
          have h1 : DifferentiableAt ℝ (fun z => (h r₁ (baseCoord e z)) ^ 2) y :=
            hsq.comp y hbase
          have h2 : DifferentiableAt ℝ (fun z => gF r₁ (fiberCoord e r₁ z) a₁ a₂) y :=
            hg1.comp y hfib
          rw [pderiv_mul h1 h2 t, pderiv_baseCoord e hsq t, pderiv_fiberCoord e r₁ hg1 t]
          cases ht : e t with
          | inl u =>
            have hd2 : deriv (fun s => (h r₁ s) ^ 2) (baseCoord e y) =
                2 * h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) := by
              have := (hhr.hasDerivAt.pow 2).deriv
              change deriv (h r₁ ^ 2) (baseCoord e y) = _
              simpa [pow_one, mul_comm, mul_assoc, mul_left_comm] using this
            rw [hd2]
            simp only [↓reduceDIte]
            ring
          | inr p₃ =>
            rcases p₃ with ⟨r₃, c⟩
            by_cases h13 : r₁ = r₃
            · subst h13; simp
            · simp [h13]
        · simp only [h12, ↓reduceDIte, pderiv_const]
          cases e t <;> simp [h12]
  unfold christoffel
  rw [warpedMetric_inv e (fun r => (hh r).2) hgF hy]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  simp only [Matrix.of_apply, Equiv.apply_symm_apply]
  cases hm : e m with
  | inl u =>
    simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
    simp only [Equiv.apply_symm_apply]
    cases hi : e i with
    | inl v =>
      cases hj : e j with
      | inl w => simp
      | inr p₂ => simp
    | inr p₁ =>
      rcases p₁ with ⟨r₁, a₁⟩
      cases hj : e j with
      | inl w => simp
      | inr p₂ =>
        rcases p₂ with ⟨r₂, a₂⟩
        by_cases hr : r₁ = r₂
        · subst hr; simp only [↓reduceDIte]; ring
        · simp [hr]
  | inr pm =>
    rcases pm with ⟨r, a⟩
    simp only [zero_mul, zero_add]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceDIte]
      have hne : h r (baseCoord e y) ≠ 0 := ne_of_gt ((hh r).2 _ hy.1)
      have hdet : IsUnit (gF r (fiberCoord e r y)).det :=
        isUnit_det_of_posDef ((hgF r).2.2 _ (hy.2 r)).2
      have hinv_mul : ∀ b : Fin (d r),
          ∑ l : Fin (d r), (gF r (fiberCoord e r y))⁻¹ a l * gF r (fiberCoord e r y) l b =
            if a = b then 1 else 0 := by
        intro b
        have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      cases hi : e i with
      | inl v =>
        cases hj : e j with
        | inl w =>
          simp only [hpd_w, Equiv.apply_symm_apply, hi, hj, sub_self, add_zero, mul_zero,
            Finset.sum_const_zero]
        | inr p₂ =>
          rcases p₂ with ⟨r₂, b⟩
          by_cases hr : r = r₂
          · subst hr
            simp only [↓reduceDIte]
            have hsum :
                (1 / 2 : ℝ) * ∑ l : Fin (d r),
                  ((h r (baseCoord e y)) ^ 2)⁻¹ * (gF r (fiberCoord e r y))⁻¹ a l *
                    (pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                     pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                     pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y) =
                warpLogDeriv (h r) (baseCoord e y) *
                  ∑ l : Fin (d r),
                    (gF r (fiberCoord e r y))⁻¹ a l * gF r (fiberCoord e r y) l b := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp only [Equiv.apply_symm_apply, hi, hj, ↓reduceDIte, zero_add, sub_zero,
                warpLogDeriv]
              field_simp [hne]
            rw [hsum, hinv_mul b]
          · simp only [hr, ↓reduceDIte]
            have : ∀ l : Fin (d r),
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y = 0 := by
              intro l
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp [Equiv.apply_symm_apply, hi, hj, hr]
            simp [this]
      | inr p₁ =>
        rcases p₁ with ⟨r₁, b⟩
        cases hj : e j with
        | inl w =>
          by_cases hr : r = r₁
          · subst hr
            simp only [↓reduceDIte]
            have hsum :
                (1 / 2 : ℝ) * ∑ l : Fin (d r),
                  ((h r (baseCoord e y)) ^ 2)⁻¹ * (gF r (fiberCoord e r y))⁻¹ a l *
                    (pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                     pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                     pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y) =
                warpLogDeriv (h r) (baseCoord e y) *
                  ∑ l : Fin (d r),
                    (gF r (fiberCoord e r y))⁻¹ a l * gF r (fiberCoord e r y) l b := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp only [Equiv.apply_symm_apply, hi, hj, ↓reduceDIte, add_zero, sub_zero,
                warpLogDeriv]
              field_simp [hne]
            rw [hsum, hinv_mul b]
          · simp only [hr, ↓reduceDIte]
            have : ∀ l : Fin (d r),
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y = 0 := by
              intro l
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp [Equiv.apply_symm_apply, hi, hj, hr]
            simp [this]
        | inr p₂ =>
          rcases p₂ with ⟨r₂, c⟩
          by_cases h1 : r = r₁
          · subst h1
            by_cases h2 : r = r₂
            · subst h2
              simp only [↓reduceDIte]
              congr 1
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp only [Equiv.apply_symm_apply, hi, hj, ↓reduceDIte]
              field_simp [hne]
            · simp only [↓reduceDIte, h2]
              have : ∀ l : Fin (d r),
                  pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                  pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                  pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y = 0 := by
                intro l
                rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
                simp [Equiv.apply_symm_apply, hi, hj, h2]
              simp [this]
          · simp only [h1, ↓reduceDIte]
            have : ∀ l : Fin (d r),
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) i) j y +
                pderiv (fun z => warpedMetric e h gF z (e.symm (Sum.inr ⟨r, l⟩)) j) i y -
                pderiv (fun z => warpedMetric e h gF z i j) (e.symm (Sum.inr ⟨r, l⟩)) y = 0 := by
              intro l
              rw [hpd_w _ i j, hpd_w _ j i, hpd_w i j _]
              simp only [Equiv.apply_symm_apply, hi, hj, h1, ↓reduceDIte, zero_add]
              by_cases h2 : r = r₂
              · subst h2; simp [Ne.symm h1]
              · simp [h2, Ne.symm h1]
            simp [this]
    · intro r' _ hr'
      simp [Ne.symm hr']
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Base Ricci eigenvalue `μ₀(s)` of a multiply warped product. -/
noncomputable def warpedMu0 {k : ℕ} (d : Fin k → ℕ) (h : Fin k → ℝ → ℝ) (s : ℝ) : ℝ :=
  -∑ r : Fin k, (d r : ℝ) * (deriv (warpLogDeriv (h r)) s + (warpLogDeriv (h r) s) ^ 2)

/-- `r`-th fiber Ricci eigenvalue `μ_r(s)` of a multiply warped product with Einstein constant
`c r`. -/
noncomputable def warpedMuF {k : ℕ} (d : Fin k → ℕ) (h : Fin k → ℝ → ℝ) (c : Fin k → ℝ)
    (r : Fin k) (s : ℝ) : ℝ :=
  c r / (h r s) ^ 2 - deriv (warpLogDeriv (h r)) s -
    warpLogDeriv (h r) s * ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') s

lemma warpLogDeriv_contDiffAt {I : Set ℝ} (hI : IsOpen I) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h I) (hpos : ∀ s ∈ I, 0 < h s) {s : ℝ} (hs : s ∈ I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (warpLogDeriv h) s := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) h s := (hh s hs).contDiffAt (hI.mem_nhds hs)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (deriv h) s := contDiffAt_deriv h1
  exact h2.div h1 (ne_of_gt (hpos s hs))

lemma warpedMu0_differentiableAt {k : ℕ} (d : Fin k → ℕ) {I : Set ℝ} (hI : IsOpen I)
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (warpedMu0 d h) s := by
  unfold warpedMu0
  refine (DifferentiableAt.fun_sum fun r _ => ?_).neg
  have hq := warpLogDeriv_contDiffAt hI (hh r).1 (hh r).2 hs
  have hqd := contDiffAt_deriv hq
  exact differentiableAt_const _ |>.mul
    ((contDiffAt_differentiableAt hqd).add ((contDiffAt_differentiableAt hq).pow 2))

lemma warpedMuF_differentiableAt {k : ℕ} (d : Fin k → ℕ) {I : Set ℝ} (hI : IsOpen I)
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    (c : Fin k → ℝ) (r : Fin k) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (warpedMuF d h c r) s := by
  unfold warpedMuF
  have hhr : ContDiffAt ℝ (⊤ : ℕ∞) (h r) s := ((hh r).1 s hs).contDiffAt (hI.mem_nhds hs)
  have hq := warpLogDeriv_contDiffAt hI (hh r).1 (hh r).2 hs
  have hqd := contDiffAt_deriv hq
  have h1 : DifferentiableAt ℝ (fun t => c r / (h r t) ^ 2) s :=
    (differentiableAt_const _).div ((contDiffAt_differentiableAt hhr).pow 2)
      (ne_of_gt (sq_pos_of_pos ((hh r).2 s hs)))
  have h3 : DifferentiableAt ℝ
      (fun t => warpLogDeriv (h r) t * ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') t) s :=
    (contDiffAt_differentiableAt hq).mul (DifferentiableAt.fun_sum fun r' _ =>
      (differentiableAt_const _).mul
        (contDiffAt_differentiableAt (warpLogDeriv_contDiffAt hI (hh r').1 (hh r').2 hs)))
  exact (h1.sub (contDiffAt_differentiableAt hqd)).sub h3

lemma warpedMetric_ricci {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    (c : Fin k → ℝ) (hE : ∀ r, ∀ x ∈ W r, ricciTensor (gF r) x = c r • gF r x)
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) :
    ricciTensor (warpedMetric e h gF) y = Matrix.of fun i j =>
      match e i, e j with
      | Sum.inl _, Sum.inl _ => warpedMu0 d h (baseCoord e y)
      | Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩ =>
        if hr : r₁ = r₂ then
          warpedMuF d h c r₁ (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2 *
            gF r₁ (fiberCoord e r₁ y) a₁ (hr ▸ a₂)
        else 0
      | _, _ => 0 := by
  have hWopen : IsOpen (warpedDomain e I W) := warpedDomain_isOpen e hI fun r => (hgF r).1
  have hnbhd : warpedDomain e I W ∈ nhds y := hWopen.mem_nhds hy
  -- Cleanly state the 6 Christoffel formulas on `warpedDomain e I W`.
  have hG000 : ∀ z ∈ warpedDomain e I W,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
        (e.symm (Sum.inl ())) (e.symm (Sum.inl ())) = 0 := fun z hz => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hG00r : ∀ z ∈ warpedDomain e I W, ∀ r a,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
        (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩)) = 0 := fun z hz r a => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hG0r0 : ∀ z ∈ warpedDomain e I W, ∀ r a,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
        (e.symm (Sum.inr ⟨r, a⟩)) (e.symm (Sum.inl ())) = 0 := fun z hz r a => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hG0rr : ∀ z ∈ warpedDomain e I W, ∀ r₁ a₁ r₂ a₂,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
        (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₂, a₂⟩)) =
        if hr : r₁ = r₂ then
          -(h r₁ (baseCoord e z) * deriv (h r₁) (baseCoord e z) *
            gF r₁ (fiberCoord e r₁ z) a₁ (hr ▸ a₂))
        else 0 := fun z hz r₁ a₁ r₂ a₂ => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hGr00 : ∀ z ∈ warpedDomain e I W, ∀ r a,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r, a⟩))
        (e.symm (Sum.inl ())) (e.symm (Sum.inl ())) = 0 := fun z hz r a => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hGr0r : ∀ z ∈ warpedDomain e I W, ∀ r a r₂ b,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r, a⟩))
        (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r₂, b⟩)) =
        if hr : r = r₂ then
          warpLogDeriv (h r) (baseCoord e z) * (if a = (hr ▸ b) then 1 else 0)
        else 0 := fun z hz r a r₂ b => by
    rw [warpedMetric_christoffel e hI hh hgF hz]
    by_cases hr : r = r₂
    · subst hr; simp
    · simp [hr]
  have hGrr0 : ∀ z ∈ warpedDomain e I W, ∀ r a r₁ b,
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r, a⟩))
        (e.symm (Sum.inr ⟨r₁, b⟩)) (e.symm (Sum.inl ())) =
        if hr : r = r₁ then
          warpLogDeriv (h r) (baseCoord e z) * (if a = (hr ▸ b) then 1 else 0)
        else 0 := fun z hz r a r₁ b => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  have hGrrr : ∀ z ∈ warpedDomain e I W, ∀ r a r₁ b r₂ c',
      christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r, a⟩))
        (e.symm (Sum.inr ⟨r₁, b⟩)) (e.symm (Sum.inr ⟨r₂, c'⟩)) =
        if h1 : r = r₁ then
          if h2 : r = r₂ then
            christoffel (gF r) (fiberCoord e r z) a (h1 ▸ b) (h2 ▸ c')
          else 0
        else 0 := fun z hz r a r₁ b r₂ c' => by
    rw [warpedMetric_christoffel e hI hh hgF hz]; simp
  -- Precompute `pderiv` of `q_r(baseCoord e z)` and `h_r * h_r' * gF_r`:
  have hq_diff : ∀ r, DifferentiableAt ℝ (warpLogDeriv (h r)) (baseCoord e y) := fun r =>
    contDiffAt_differentiableAt (warpLogDeriv_contDiffAt hI (hh r).1 (hh r).2 hy.1)
  have hh_diff : ∀ r, DifferentiableAt ℝ (h r) (baseCoord e y) := fun r =>
    contDiffAt_differentiableAt (((hh r).1 _ hy.1).contDiffAt (hI.mem_nhds hy.1))
  have hhd_diff : ∀ r, DifferentiableAt ℝ (deriv (h r)) (baseCoord e y) := fun r =>
    contDiffAt_differentiableAt
      (contDiffAt_deriv (((hh r).1 _ hy.1).contDiffAt (hI.mem_nhds hy.1)))
  have hq_deriv_eq : ∀ r,
      deriv (warpLogDeriv (h r)) (baseCoord e y) * (h r (baseCoord e y)) ^ 2 =
        deriv (deriv (h r)) (baseCoord e y) * h r (baseCoord e y) -
          (deriv (h r) (baseCoord e y)) ^ 2 := by
    intro r
    have hne : h r (baseCoord e y) ≠ 0 := ne_of_gt ((hh r).2 _ hy.1)
    have hd : deriv (warpLogDeriv (h r)) (baseCoord e y) =
        (deriv (deriv (h r)) (baseCoord e y) * h r (baseCoord e y) -
          deriv (h r) (baseCoord e y) * deriv (h r) (baseCoord e y)) /
        (h r (baseCoord e y)) ^ 2 :=
      ((hhd_diff r).hasDerivAt.div (hh_diff r).hasDerivAt hne).deriv
    rw [hd]; field_simp [hne]
  ext i j
  simp only [ricciTensor, Matrix.of_apply]
  -- Split into 4 cases on `(e i, e j)`:
  cases hi : e i with
  | inl u =>
    have hieq : i = e.symm (Sum.inl ()) := by apply e.injective; rw [hi, Equiv.apply_symm_apply]
    subst hieq
    cases hj : e j with
    | inl v =>
      have hjeq : j = e.symm (Sum.inl ()) := by apply e.injective; rw [hj, Equiv.apply_symm_apply]
      subst hjeq
      -- Case (base, base)
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
      have hd1 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
          (e.symm (Sum.inl ())) (e.symm (Sum.inl ()))) (e.symm (Sum.inl ())) y = 0 := by
        rw [pderiv_congr_eventuallyEq (Filter.eventually_of_mem hnbhd hG000), pderiv_const]
      have hd2 : ∀ r a, pderiv (fun z => christoffel (warpedMetric e h gF) z
          (e.symm (Sum.inr ⟨r, a⟩)) (e.symm (Sum.inl ())) (e.symm (Sum.inl ())))
          (e.symm (Sum.inr ⟨r, a⟩)) y = 0 := fun r a => by
        rw [pderiv_congr_eventuallyEq (Filter.eventually_of_mem hnbhd fun z hz => hGr00 z hz r a),
          pderiv_const]
      have hd3 : ∀ r a, pderiv (fun z => christoffel (warpedMetric e h gF) z
          (e.symm (Sum.inr ⟨r, a⟩)) (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩)))
          (e.symm (Sum.inl ())) y = deriv (warpLogDeriv (h r)) (baseCoord e y) := fun r a => by
        have hev : (fun z => christoffel (warpedMetric e h gF) z
            (e.symm (Sum.inr ⟨r, a⟩)) (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩))) =ᶠ[nhds y]
            (fun z => warpLogDeriv (h r) (baseCoord e z)) := by
          filter_upwards [hnbhd] with z hz
          rw [hGr0r z hz r a r a]; simp
        rw [pderiv_congr_eventuallyEq hev, pderiv_baseCoord e (hq_diff r)]
        simp
      simp only [hd1, hd2, hd3, sub_self, zero_sub, zero_add, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      -- Quadratic term for (base, base)
      have hquad :
          (∑ m : Fin n, ∑ l : Fin n,
            (christoffel (warpedMetric e h gF) y m m l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ())) (e.symm (Sum.inl ())) -
             christoffel (warpedMetric e h gF) y m (e.symm (Sum.inl ())) l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ())) m)) =
          -∑ r : Fin k, (d r : ℝ) * (warpLogDeriv (h r) (baseCoord e y)) ^ 2 := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
          Fintype.sum_sigma]
        simp only [hG000 y hy, hG00r y hy, hGr00 y hy, hGr0r y hy, mul_zero, sub_self,
          zero_sub, zero_add, Finset.sum_const_zero, Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hinner : ∀ a : Fin (d r),
            (∑ r' : Fin k, ∑ b : Fin (d r'),
              (if hr : r = r' then warpLogDeriv (h r) (baseCoord e y) *
                (if a = (hr ▸ b) then 1 else 0) else 0) *
              (if hr' : r' = r then warpLogDeriv (h r') (baseCoord e y) *
                (if b = (hr' ▸ a) then 1 else 0) else 0)) =
            (warpLogDeriv (h r) (baseCoord e y)) ^ 2 := by
          intro a
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceDIte]
            rw [Finset.sum_eq_single a]
            · simp [sq]
            · intro b _ hba; simp [Ne.symm hba]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        simp_rw [hinner]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hquad]
      simp only [warpedMu0, mul_add, Finset.sum_add_distrib]
      ring
    | inr p =>
      rcases p with ⟨r, a⟩
      have hjeq : j = e.symm (Sum.inr ⟨r, a⟩) := by
        apply e.injective; rw [hj, Equiv.apply_symm_apply]
      subst hjeq
      -- Case (base, (r, a)) -> 0
      have hd_zero :
          (∑ m : Fin n,
            (pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inl ()))
                (e.symm (Sum.inr ⟨r, a⟩))) m y -
             pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inl ())) m)
                (e.symm (Sum.inr ⟨r, a⟩)) y)) = 0 := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        have h0 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
            (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩))) (e.symm (Sum.inl ())) y = 0 := by
          rw [pderiv_congr_eventuallyEq (Filter.eventually_of_mem hnbhd fun z hz => hG00r z hz r a),
            pderiv_const]
        have h0' : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
            (e.symm (Sum.inl ())) (e.symm (Sum.inl ()))) (e.symm (Sum.inr ⟨r, a⟩)) y = 0 := by
          rw [pderiv_congr_eventuallyEq (Filter.eventually_of_mem hnbhd hG000), pderiv_const]
        rw [h0, h0', sub_self, zero_add]
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun b _ => ?_
        have ha1 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
            (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩))) (e.symm (Sum.inr ⟨r', b⟩)) y = 0 := by
          by_cases hr : r' = r
          · subst hr
            by_cases hab : b = a
            · subst hab
              have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y]
                  (fun z => warpLogDeriv (h r') (baseCoord e z)) := by
                filter_upwards [hnbhd] with z hz; rw [hGr0r z hz r' b r' b]; simp
              rw [pderiv_congr_eventuallyEq hev, pderiv_baseCoord e (hq_diff r')]; simp
            · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r', a⟩))) =ᶠ[nhds y] fun _ => 0 := by
                filter_upwards [hnbhd] with z hz; rw [hGr0r z hz r' b r' a]; simp [hab]
              rw [pderiv_congr_eventuallyEq hev, pderiv_const]
          · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r, a⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hGr0r z hz r' b r a]; simp [hr]
            rw [pderiv_congr_eventuallyEq hev, pderiv_const]
        have ha2 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
            (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r', b⟩))) (e.symm (Sum.inr ⟨r, a⟩)) y = 0 := by
          have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
              (e.symm (Sum.inl ())) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y]
              (fun z => warpLogDeriv (h r') (baseCoord e z)) := by
            filter_upwards [hnbhd] with z hz; rw [hGr0r z hz r' b r' b]; simp
          rw [pderiv_congr_eventuallyEq hev, pderiv_baseCoord e (hq_diff r')]; simp
        rw [ha1, ha2, sub_self]
      have hq_zero :
          (∑ m : Fin n, ∑ l : Fin n,
            (christoffel (warpedMetric e h gF) y m m l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ()))
                 (e.symm (Sum.inr ⟨r, a⟩)) -
             christoffel (warpedMetric e h gF) y m (e.symm (Sum.inr ⟨r, a⟩)) l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ())) m)) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        apply sub_eq_zero.mpr
        have h1 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m m l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ()))
                  (e.symm (Sum.inr ⟨r, a⟩))) =
            (∑ b : Fin (d r), christoffel (gF r) (fiberCoord e r y) b b a) *
              warpLogDeriv (h r) (baseCoord e y) := by
          rw [Finset.sum_comm]
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          simp only [hG00r y hy, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single a]
            · rw [hGr0r y hy r a r a]
              simp only [↓reduceDIte, ↓reduceIte, mul_one]
              rw [← Finset.sum_mul]
              congr 1
              rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
                Fintype.sum_sigma]
              simp only [hG00r y hy, zero_add]
              rw [Finset.sum_eq_single r]
              · refine Finset.sum_congr rfl fun b _ => by rw [hGrrr y hy r b r b r a]; simp
              · intro r' _ hr'
                refine Finset.sum_eq_zero fun b _ => by rw [hGrrr y hy r' b r' b r a]; simp [hr']
              · intro hr; exact absurd (Finset.mem_univ r) hr
            · intro b _ hba
              refine Finset.sum_eq_zero fun m _ => by rw [hGr0r y hy r b r a]; simp [hba]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by
              rw [hGr0r y hy r' b r a]; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        have h2 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m (e.symm (Sum.inr ⟨r, a⟩)) l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inl ())) m) =
            (∑ b : Fin (d r), christoffel (gF r) (fiberCoord e r y) b a b) *
              warpLogDeriv (h r) (baseCoord e y) := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
            Fintype.sum_sigma]
          simp only [show (default : Unit) = () from rfl, hG000 y hy, hG00r y hy, hG0r0 y hy,
            hGr00 y hy, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single b]
              · rw [hGrrr y hy r b r a r b, hGr0r y hy r b r b]; simp
              · intro c' _ hcb; rw [hGr0r y hy r c' r b]; simp [hcb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun c' _ => by rw [hGr0r y hy r' c' r b]; simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r'' _ =>
              Finset.sum_eq_zero fun c' _ => by
              rw [hGrrr y hy r' b r a r'' c']; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [h1, h2]
        congr 1
        refine Finset.sum_congr rfl fun b _ =>
          christoffel_symm (hgF r) (hy.2 r) b b a
      rw [hd_zero, hq_zero, add_zero]
  | inr p₁ =>
    rcases p₁ with ⟨r₁, a₁⟩
    have hieq : i = e.symm (Sum.inr ⟨r₁, a₁⟩) := by
      apply e.injective; rw [hi, Equiv.apply_symm_apply]
    subst hieq
    cases hj : e j with
    | inl v =>
      have hjeq : j = e.symm (Sum.inl ()) := by apply e.injective; rw [hj, Equiv.apply_symm_apply]
      subst hjeq
      -- Case ((r₁, a₁), base) -> 0
      have hd_zero :
          (∑ m : Fin n,
            (pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inr ⟨r₁, a₁⟩))
                (e.symm (Sum.inl ()))) m y -
             pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inr ⟨r₁, a₁⟩)) m)
                (e.symm (Sum.inl ())) y)) = 0 := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        have h0 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
            (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ()))) (e.symm (Sum.inl ())) y = 0 := by
          rw [pderiv_congr_eventuallyEq
              (Filter.eventually_of_mem hnbhd fun z hz => hG0r0 z hz r₁ a₁),
            pderiv_const]
        rw [h0, sub_self, zero_add]
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun b _ => ?_
        have ha1 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
            (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ())))
            (e.symm (Sum.inr ⟨r', b⟩)) y = 0 := by
          by_cases hr : r' = r₁
          · subst hr
            by_cases hab : b = a₁
            · subst hab
              have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r', b⟩)) (e.symm (Sum.inl ()))) =ᶠ[nhds y]
                  (fun z => warpLogDeriv (h r') (baseCoord e z)) := by
                filter_upwards [hnbhd] with z hz; rw [hGrr0 z hz r' b r' b]; simp
              rw [pderiv_congr_eventuallyEq hev, pderiv_baseCoord e (hq_diff r')]; simp
            · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r', a₁⟩)) (e.symm (Sum.inl ()))) =ᶠ[nhds y] fun _ => 0 := by
                filter_upwards [hnbhd] with z hz; rw [hGrr0 z hz r' b r' a₁]; simp [hab]
              rw [pderiv_congr_eventuallyEq hev, pderiv_const]
          · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ()))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hGrr0 z hz r' b r₁ a₁]; simp [hr]
            rw [pderiv_congr_eventuallyEq hev, pderiv_const]
        have ha2 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
            (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩)))
            (e.symm (Sum.inl ())) y = 0 := by
          by_cases hr : r' = r₁
          · subst hr
            have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r', a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y]
                (fun z => christoffel (gF r') (fiberCoord e r' z) b a₁ b) := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r' a₁ r' b]; simp
            rw [pderiv_congr_eventuallyEq hev,
              pderiv_fiberCoord e r' (contDiffAt_differentiableAt
                (christoffel_contDiffAt (hgF r') (hy.2 r') b a₁ b))]
            simp
          · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r₁ a₁ r' b]; simp [hr]
            rw [pderiv_congr_eventuallyEq hev, pderiv_const]
        rw [ha1, ha2, sub_self]
      have hq_zero :
          (∑ m : Fin n, ∑ l : Fin n,
            (christoffel (warpedMetric e h gF) y m m l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩))
                 (e.symm (Sum.inl ())) -
             christoffel (warpedMetric e h gF) y m (e.symm (Sum.inl ())) l *
               christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩)) m)) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        apply sub_eq_zero.mpr
        have h1 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m m l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩))
                  (e.symm (Sum.inl ()))) =
            (∑ b : Fin (d r₁), christoffel (gF r₁) (fiberCoord e r₁ y) b b a₁) *
              warpLogDeriv (h r₁) (baseCoord e y) := by
          rw [Finset.sum_comm]
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          simp only [hG0r0 y hy, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single a₁]
            · rw [hGrr0 y hy r₁ a₁ r₁ a₁]
              simp only [↓reduceDIte, ↓reduceIte, mul_one]
              rw [← Finset.sum_mul]
              congr 1
              rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
                Fintype.sum_sigma]
              simp only [hG00r y hy, zero_add]
              rw [Finset.sum_eq_single r₁]
              · refine Finset.sum_congr rfl fun b _ => by rw [hGrrr y hy r₁ b r₁ b r₁ a₁]; simp
              · intro r' _ hr'
                refine Finset.sum_eq_zero fun b _ => by rw [hGrrr y hy r' b r' b r₁ a₁]; simp [hr']
              · intro hr; exact absurd (Finset.mem_univ r₁) hr
            · intro b _ hba
              refine Finset.sum_eq_zero fun m _ => by rw [hGrr0 y hy r₁ b r₁ a₁]; simp [hba]
            · intro ha; exact absurd (Finset.mem_univ a₁) ha
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by
              rw [hGrr0 y hy r' b r₁ a₁]; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r₁) hr
        have h2 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m (e.symm (Sum.inl ())) l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩)) m) =
            (∑ b : Fin (d r₁), christoffel (gF r₁) (fiberCoord e r₁ y) b a₁ b) *
              warpLogDeriv (h r₁) (baseCoord e y) := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
            Fintype.sum_sigma]
          simp only [hG000 y hy, hG00r y hy, hGr00 y hy, zero_mul, Finset.sum_const_zero,
            zero_add]
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single b]
              · rw [hGr0r y hy r₁ b r₁ b, hGrrr y hy r₁ b r₁ a₁ r₁ b]; simp [mul_comm]
              · intro c' _ hcb; rw [hGr0r y hy r₁ b r₁ c']; simp [Ne.symm hcb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun c' _ => by
                rw [hGr0r y hy r₁ b r' c']; simp [Ne.symm hr']
            · intro hr; exact absurd (Finset.mem_univ r₁) hr
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r'' _ =>
              Finset.sum_eq_zero fun c' _ => by
              rw [hGrrr y hy r'' c' r₁ a₁ r' b]
              by_cases h1 : r'' = r₁
              · subst h1; simp [Ne.symm hr']
              · simp [h1]
          · intro hr; exact absurd (Finset.mem_univ r₁) hr
        rw [h1, h2]
        congr 1
        refine Finset.sum_congr rfl fun b _ =>
          christoffel_symm (hgF r₁) (hy.2 r₁) b b a₁
      rw [hd_zero, hq_zero, add_zero]
    | inr p₂ =>
      rcases p₂ with ⟨r₂, a₂⟩
      have hjeq : j = e.symm (Sum.inr ⟨r₂, a₂⟩) := by
        apply e.injective; rw [hj, Equiv.apply_symm_apply]
      subst hjeq
      by_cases hr : r₁ = r₂
      · subst hr
        -- Case ((r₁, a₁), (r₁, a₂))
        simp only [↓reduceDIte]
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        -- Derivative term at m = base:
        have hd_base1 :
            pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, a₂⟩))) (e.symm (Sum.inl ())) y =
            -((deriv (h r₁) (baseCoord e y)) ^ 2 +
              h r₁ (baseCoord e y) * deriv (deriv (h r₁)) (baseCoord e y)) *
              gF r₁ (fiberCoord e r₁ y) a₁ a₂ := by
          have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, a₂⟩))) =ᶠ[nhds y]
              (fun z => -(h r₁ (baseCoord e z) * deriv (h r₁) (baseCoord e z) *
                gF r₁ (fiberCoord e r₁ z) a₁ a₂)) := by
            filter_upwards [hnbhd] with z hz; rw [hG0rr z hz r₁ a₁ r₁ a₂]; simp
          rw [pderiv_congr_eventuallyEq hev, pderiv_neg]
          have hbase : DifferentiableAt ℝ (baseCoord e) y :=
            differentiableAt_coord (e.symm (Sum.inl ())) y
          have hfib : DifferentiableAt ℝ (fiberCoord e r₁) y :=
            differentiableAt_fiberCoord e r₁ y
          have hprod : DifferentiableAt ℝ (fun s => h r₁ s * deriv (h r₁) s) (baseCoord e y) :=
            (hh_diff r₁).mul (hhd_diff r₁)
          have hg1 : DifferentiableAt ℝ (fun w => gF r₁ w a₁ a₂) (fiberCoord e r₁ y) :=
            contDiffAt_differentiableAt (metric_contDiffAt (hgF r₁) (hy.2 r₁) a₁ a₂)
          have h1 : DifferentiableAt ℝ
              (fun z => h r₁ (baseCoord e z) * deriv (h r₁) (baseCoord e z)) y :=
            hprod.comp y hbase
          have h2 : DifferentiableAt ℝ (fun z => gF r₁ (fiberCoord e r₁ z) a₁ a₂) y :=
            hg1.comp y hfib
          rw [pderiv_mul h1 h2, pderiv_baseCoord e hprod, pderiv_fiberCoord e r₁ hg1]
          simp only [Equiv.apply_symm_apply, mul_zero, add_zero]
          have hdp : deriv (fun s => h r₁ s * deriv (h r₁) s) (baseCoord e y) =
              deriv (h r₁) (baseCoord e y) * deriv (h r₁) (baseCoord e y) +
              h r₁ (baseCoord e y) * deriv (deriv (h r₁)) (baseCoord e y) :=
            ((hh_diff r₁).hasDerivAt.mul (hhd_diff r₁).hasDerivAt).deriv
          rw [hdp]; ring
        have hd_base2 :
            pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ())))
              (e.symm (Sum.inr ⟨r₁, a₂⟩)) y = 0 := by
          rw [pderiv_congr_eventuallyEq
              (Filter.eventually_of_mem hnbhd fun z hz => hG0r0 z hz r₁ a₁),
            pderiv_const]
        -- Derivative term at m = (r', b):
        have hd_fib :
            (∑ r' : Fin k, ∑ b : Fin (d r'),
              (pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, a₂⟩)))
                  (e.symm (Sum.inr ⟨r', b⟩)) y -
               pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩)))
                  (e.symm (Sum.inr ⟨r₁, a₂⟩)) y)) =
            ∑ b : Fin (d r₁),
              (pderiv (fun w => christoffel (gF r₁) w b a₁ a₂) b (fiberCoord e r₁ y) -
               pderiv (fun w => christoffel (gF r₁) w b a₁ b) a₂ (fiberCoord e r₁ y)) := by
          rw [Finset.sum_eq_single r₁]
          · refine Finset.sum_congr rfl fun b _ => ?_
            have hev1 : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r₁, b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, a₂⟩))) =ᶠ[nhds y]
                (fun z => christoffel (gF r₁) (fiberCoord e r₁ z) b a₁ a₂) := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r₁ b r₁ a₁ r₁ a₂]; simp
            have hev2 : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r₁, b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, b⟩))) =ᶠ[nhds y]
                (fun z => christoffel (gF r₁) (fiberCoord e r₁ z) b a₁ b) := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r₁ b r₁ a₁ r₁ b]; simp
            rw [pderiv_congr_eventuallyEq hev1, pderiv_congr_eventuallyEq hev2,
              pderiv_fiberCoord e r₁ (contDiffAt_differentiableAt
                (christoffel_contDiffAt (hgF r₁) (hy.2 r₁) b a₁ a₂)),
              pderiv_fiberCoord e r₁ (contDiffAt_differentiableAt
                (christoffel_contDiffAt (hgF r₁) (hy.2 r₁) b a₁ b))]
            simp
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun b _ => ?_
            have hev1 : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₁, a₂⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r₁ a₁ r₁ a₂]; simp [hr']
            have hev2 : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r₁ a₁ r' b]; simp [hr']
            rw [pderiv_congr_eventuallyEq hev1, pderiv_congr_eventuallyEq hev2,
              pderiv_const, pderiv_const, sub_self]
          · intro hr; exact absurd (Finset.mem_univ r₁) hr
        -- Quadratic term 1: ∑ m l, Γ^m_{ml} Γ^l_{(r₁,a₁),(r₁,a₂)}
        have hq1 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m m l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩))
                  (e.symm (Sum.inr ⟨r₁, a₂⟩))) =
            -(h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) *
                (∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') (baseCoord e y)) *
                gF r₁ (fiberCoord e r₁ y) a₁ a₂) +
            ∑ b : Fin (d r₁), ∑ c' : Fin (d r₁),
              christoffel (gF r₁) (fiberCoord e r₁ y) b b c' *
                christoffel (gF r₁) (fiberCoord e r₁ y) c' a₁ a₂ := by
          rw [Finset.sum_comm]
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          congr 1
          · rw [hG0rr y hy r₁ a₁ r₁ a₂]
            simp only [↓reduceDIte]
            rw [← Finset.sum_mul]
            have htr0 : ∑ m : Fin n, christoffel (warpedMetric e h gF) y m m
                (e.symm (Sum.inl ())) =
                ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') (baseCoord e y) := by
              rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
                Fintype.sum_sigma]
              rw [hG000 y hy, zero_add]
              refine Finset.sum_congr rfl fun r' _ => ?_
              have : ∀ b : Fin (d r'), christoffel (warpedMetric e h gF) y
                  (e.symm (Sum.inr ⟨r', b⟩)) (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inl ())) = warpLogDeriv (h r') (baseCoord e y) := fun b => by
                rw [hGrr0 y hy r' b r' b]; simp
              simp [this, Finset.sum_const, nsmul_eq_mul]
            rw [htr0]; ring
          · rw [Finset.sum_eq_single r₁]
            · conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
                Fintype.sum_sigma]
              rw [hG00r y hy r₁ c', zero_mul, zero_add]
              rw [Finset.sum_eq_single r₁]
              · refine Finset.sum_congr rfl fun b _ => by
                  rw [hGrrr y hy r₁ b r₁ b r₁ c', hGrrr y hy r₁ c' r₁ a₁ r₁ a₂]; simp
              · intro r' _ hr'
                refine Finset.sum_eq_zero fun b _ => by
                  rw [hGrrr y hy r' b r' b r₁ c']; simp [hr']
              · intro hr; exact absurd (Finset.mem_univ r₁) hr
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun m _ => by
                rw [hGrrr y hy r' c' r₁ a₁ r₁ a₂]; simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r₁) hr
        -- Quadratic term 2: ∑ m l, Γ^m_{(r₁,a₂),l} Γ^l_{(r₁,a₁),m}
        have hq2 :
            (∑ m : Fin n, ∑ l : Fin n,
              christoffel (warpedMetric e h gF) y m (e.symm (Sum.inr ⟨r₁, a₂⟩)) l *
                christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩)) m) =
            -2 * (deriv (h r₁) (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ a₂ +
            ∑ b : Fin (d r₁), ∑ c' : Fin (d r₁),
              christoffel (gF r₁) (fiberCoord e r₁ y) b a₂ c' *
                christoffel (gF r₁) (fiberCoord e r₁ y) c' a₁ b := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
            Fintype.sum_sigma]
          have hsym_g : gF r₁ (fiberCoord e r₁ y) a₂ a₁ = gF r₁ (fiberCoord e r₁ y) a₁ a₂ :=
            ((hgF r₁).2.2 _ (hy.2 r₁)).1.apply a₁ a₂
          have hne : h r₁ (baseCoord e y) ≠ 0 := ne_of_gt ((hh r₁).2 _ hy.1)
          have hpart_m0 :
              christoffel (warpedMetric e h gF) y (e.symm (Sum.inl ()))
                (e.symm (Sum.inr ⟨r₁, a₂⟩)) (e.symm (Sum.inl ())) *
              christoffel (warpedMetric e h gF) y (e.symm (Sum.inl ()))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ())) +
              ∑ r' : Fin k, ∑ c' : Fin (d r'),
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inl ()))
                  (e.symm (Sum.inr ⟨r₁, a₂⟩)) (e.symm (Sum.inr ⟨r', c'⟩)) *
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inr ⟨r', c'⟩))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ())) =
              -(deriv (h r₁) (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ a₂ := by
            rw [hG0r0 y hy, zero_mul, zero_add]
            rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single a₁]
              · rw [hG0rr y hy r₁ a₂ r₁ a₁, hGrr0 y hy r₁ a₁ r₁ a₁]
                simp only [↓reduceDIte, ↓reduceIte, mul_one, warpLogDeriv, hsym_g]
                field_simp [hne]
              · intro c' _ hca; rw [hGrr0 y hy r₁ c' r₁ a₁]; simp [hca]
              · intro ha; exact absurd (Finset.mem_univ a₁) ha
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun c' _ => by
                rw [hGrr0 y hy r' c' r₁ a₁]; simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r₁) hr
          have hpart_l0 :
              ∑ r' : Fin k, ∑ b : Fin (d r'),
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r₁, a₂⟩)) (e.symm (Sum.inl ())) *
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inl ()))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩)) =
              -(deriv (h r₁) (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ a₂ := by
            rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single a₂]
              · rw [hGrr0 y hy r₁ a₂ r₁ a₂, hG0rr y hy r₁ a₁ r₁ a₂]
                simp only [↓reduceDIte, ↓reduceIte, mul_one, warpLogDeriv]
                field_simp [hne]
              · intro b _ hba; rw [hGrr0 y hy r₁ b r₁ a₂]; simp [hba]
              · intro ha; exact absurd (Finset.mem_univ a₂) ha
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun b _ => by rw [hGrr0 y hy r' b r₁ a₂]; simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r₁) hr
          have hpart_ff :
              ∑ r' : Fin k, ∑ b : Fin (d r'), ∑ r'' : Fin k, ∑ c' : Fin (d r''),
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r₁, a₂⟩)) (e.symm (Sum.inr ⟨r'', c'⟩)) *
                christoffel (warpedMetric e h gF) y (e.symm (Sum.inr ⟨r'', c'⟩))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩)) =
              ∑ b : Fin (d r₁), ∑ c' : Fin (d r₁),
                christoffel (gF r₁) (fiberCoord e r₁ y) b a₂ c' *
                  christoffel (gF r₁) (fiberCoord e r₁ y) c' a₁ b := by
            rw [Finset.sum_eq_single r₁]
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single r₁]
              · refine Finset.sum_congr rfl fun c' _ => by
                  rw [hGrrr y hy r₁ b r₁ a₂ r₁ c', hGrrr y hy r₁ c' r₁ a₁ r₁ b]; simp
              · intro r'' _ hr''
                refine Finset.sum_eq_zero fun c' _ => by
                  rw [hGrrr y hy r₁ b r₁ a₂ r'' c']; simp [Ne.symm hr'']
              · intro hr; exact absurd (Finset.mem_univ r₁) hr
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r'' _ =>
                Finset.sum_eq_zero fun c' _ => by
                rw [hGrrr y hy r' b r₁ a₂ r'' c']; simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r₁) hr
          simp_rw [Finset.sum_add_distrib]
          rw [hpart_m0, hpart_l0, hpart_ff]
          ring
        have hricF : ricciTensor (gF r₁) (fiberCoord e r₁ y) a₁ a₂ =
            c r₁ * gF r₁ (fiberCoord e r₁ y) a₁ a₂ := by
          have := congrFun (congrFun (hE r₁ (fiberCoord e r₁ y) (hy.2 r₁)) a₁) a₂
          simpa using this
        have hricF_expand :
            (∑ b : Fin (d r₁),
              (pderiv (fun w => christoffel (gF r₁) w b a₁ a₂) b (fiberCoord e r₁ y) -
               pderiv (fun w => christoffel (gF r₁) w b a₁ b) a₂ (fiberCoord e r₁ y))) +
            ((∑ b : Fin (d r₁), ∑ c' : Fin (d r₁),
              christoffel (gF r₁) (fiberCoord e r₁ y) b b c' *
                christoffel (gF r₁) (fiberCoord e r₁ y) c' a₁ a₂) -
             (∑ b : Fin (d r₁), ∑ c' : Fin (d r₁),
              christoffel (gF r₁) (fiberCoord e r₁ y) b a₂ c' *
                christoffel (gF r₁) (fiberCoord e r₁ y) c' a₁ b)) =
            c r₁ * gF r₁ (fiberCoord e r₁ y) a₁ a₂ := by
          rw [← hricF]
          simp only [ricciTensor, Matrix.of_apply, Finset.sum_sub_distrib]
        rw [hd_base1, hd_base2, sub_zero, hd_fib]
        simp_rw [Finset.sum_sub_distrib]
        rw [hq1, hq2]
        have hne : h r₁ (baseCoord e y) ≠ 0 := ne_of_gt ((hh r₁).2 _ hy.1)
        have hqd := hq_deriv_eq r₁
        have hmuF :
            warpedMuF d h c r₁ (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2 =
            c r₁ - (deriv (deriv (h r₁)) (baseCoord e y) * h r₁ (baseCoord e y) -
              (deriv (h r₁) (baseCoord e y)) ^ 2) -
              h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) *
                ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') (baseCoord e y) := by
          unfold warpedMuF
          have h1 : c r₁ / (h r₁ (baseCoord e y)) ^ 2 * (h r₁ (baseCoord e y)) ^ 2 = c r₁ :=
            div_mul_cancel₀ _ (pow_ne_zero 2 hne)
          have h2 : warpLogDeriv (h r₁) (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2 =
              h r₁ (baseCoord e y) * deriv (h r₁) (baseCoord e y) := by
            unfold warpLogDeriv; field_simp [hne]
          calc (c r₁ / (h r₁ (baseCoord e y)) ^ 2 -
                  deriv (warpLogDeriv (h r₁)) (baseCoord e y) -
                  warpLogDeriv (h r₁) (baseCoord e y) *
                    ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') (baseCoord e y)) *
                (h r₁ (baseCoord e y)) ^ 2
              = c r₁ / (h r₁ (baseCoord e y)) ^ 2 * (h r₁ (baseCoord e y)) ^ 2 -
                deriv (warpLogDeriv (h r₁)) (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2 -
                (warpLogDeriv (h r₁) (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2) *
                  ∑ r' : Fin k, (d r' : ℝ) * warpLogDeriv (h r') (baseCoord e y) := by ring
            _ = _ := by rw [h1, hqd, h2]
        rw [hmuF]
        simp_rw [Finset.sum_sub_distrib] at hricF_expand
        ring_nf at hricF_expand ⊢
        linarith
      · -- Case ((r₁, a₁), (r₂, a₂)) with r₁ ≠ r₂ -> 0
        simp only [hr, ↓reduceDIte]
        have hd_zero :
            (∑ m : Fin n,
              (pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inr ⟨r₁, a₁⟩))
                  (e.symm (Sum.inr ⟨r₂, a₂⟩))) m y -
               pderiv (fun z => christoffel (warpedMetric e h gF) z m (e.symm (Sum.inr ⟨r₁, a₁⟩)) m)
                  (e.symm (Sum.inr ⟨r₂, a₂⟩)) y)) = 0 := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
          have h01 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₂, a₂⟩)))
              (e.symm (Sum.inl ())) y = 0 := by
            have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₂, a₂⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz; rw [hG0rr z hz r₁ a₁ r₂ a₂]; simp [hr]
            rw [pderiv_congr_eventuallyEq hev, pderiv_const]
          have h02 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inl ()))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inl ())))
              (e.symm (Sum.inr ⟨r₂, a₂⟩)) y = 0 := by
            rw [pderiv_congr_eventuallyEq
                (Filter.eventually_of_mem hnbhd fun z hz => hG0r0 z hz r₁ a₁),
              pderiv_const]
          rw [h01, h02, sub_self, zero_add]
          refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun b _ => ?_
          have h1 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₂, a₂⟩)))
              (e.symm (Sum.inr ⟨r', b⟩)) y = 0 := by
            have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r₂, a₂⟩))) =ᶠ[nhds y] fun _ => 0 := by
              filter_upwards [hnbhd] with z hz
              rw [hGrrr z hz r' b r₁ a₁ r₂ a₂]
              by_cases h' : r' = r₁
              · subst h'; simp [hr]
              · simp [h']
            rw [pderiv_congr_eventuallyEq hev, pderiv_const]
          have h2 : pderiv (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
              (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩)))
              (e.symm (Sum.inr ⟨r₂, a₂⟩)) y = 0 := by
            by_cases h' : r' = r₁
            · subst h'
              have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r', a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y]
                  (fun z => christoffel (gF r') (fiberCoord e r' z) b a₁ b) := by
                filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r' a₁ r' b]; simp
              rw [pderiv_congr_eventuallyEq hev,
                pderiv_fiberCoord e r' (contDiffAt_differentiableAt
                  (christoffel_contDiffAt (hgF r') (hy.2 r') b a₁ b))]
              simp [hr]
            · have hev : (fun z => christoffel (warpedMetric e h gF) z (e.symm (Sum.inr ⟨r', b⟩))
                  (e.symm (Sum.inr ⟨r₁, a₁⟩)) (e.symm (Sum.inr ⟨r', b⟩))) =ᶠ[nhds y]
                  fun _ => 0 := by
                filter_upwards [hnbhd] with z hz; rw [hGrrr z hz r' b r₁ a₁ r' b]; simp [h']
              rw [pderiv_congr_eventuallyEq hev, pderiv_const]
          rw [h1, h2, sub_self]
        have hq_zero :
            (∑ m : Fin n, ∑ l : Fin n,
              (christoffel (warpedMetric e h gF) y m m l *
                 christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩))
                   (e.symm (Sum.inr ⟨r₂, a₂⟩)) -
               christoffel (warpedMetric e h gF) y m (e.symm (Sum.inr ⟨r₂, a₂⟩)) l *
                 christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩)) m)) = 0 := by
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => ?_
          have ht1 : christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩))
              (e.symm (Sum.inr ⟨r₂, a₂⟩)) = 0 := by
            rw [warpedMetric_christoffel e hI hh hgF hy]
            cases e l with
            | inl _ => simp [hr]
            | inr p =>
              rcases p with ⟨r', c'⟩
              by_cases h' : r' = r₁
              · subst h'; simp [hr]
              · simp [h']
          have ht2 : christoffel (warpedMetric e h gF) y m (e.symm (Sum.inr ⟨r₂, a₂⟩)) l *
              christoffel (warpedMetric e h gF) y l (e.symm (Sum.inr ⟨r₁, a₁⟩)) m = 0 := by
            rw [warpedMetric_christoffel e hI hh hgF hy, warpedMetric_christoffel e hI hh hgF hy]
            cases e m with
            | inl _ =>
              cases e l with
              | inl _ => simp
              | inr p =>
                rcases p with ⟨rl, al⟩
                by_cases h2 : r₂ = rl
                · subst h2; simp [Ne.symm hr]
                · simp [h2]
            | inr pm =>
              rcases pm with ⟨rm, am⟩
              cases e l with
              | inl _ =>
                by_cases h2 : rm = r₂
                · subst h2; simp [hr]
                · simp [h2]
              | inr pl =>
                rcases pl with ⟨rl, al⟩
                by_cases h2 : rm = r₂
                · subst h2
                  by_cases h3 : rl = r₁
                  · subst h3; simp [hr, Ne.symm hr]
                  · simp [h3]
                · simp [h2]
          rw [ht1, mul_zero, ht2, sub_self]
        rw [hd_zero, hq_zero, add_zero]

lemma warpedMetric_shapeOp {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    (c : Fin k → ℝ) (hE : ∀ r, ∀ x ∈ W r, ricciTensor (gF r) x = c r • gF r x)
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) :
    (warpedMetric e h gF y)⁻¹ * ricciTensor (warpedMetric e h gF) y =
      Matrix.diagonal fun i =>
        match e i with
        | Sum.inl _ => warpedMu0 d h (baseCoord e y)
        | Sum.inr ⟨r, _⟩ => warpedMuF d h c r (baseCoord e y) := by
  rw [warpedMetric_inv e (fun r => (hh r).2) hgF hy,
    warpedMetric_ricci e hI hh hgF c hE hy]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  simp only [Equiv.apply_symm_apply]
  cases hi : e i with
  | inl u =>
    cases hj : e j with
    | inl v =>
      have hij : i = j := e.injective (hi.trans hj.symm)
      simp [hij]
    | inr p =>
      have hij : i ≠ j := fun h' => by rw [h', hj] at hi; cases hi
      simp [hij]
  | inr p₁ =>
    rcases p₁ with ⟨r₁, a₁⟩
    cases hj : e j with
    | inl v =>
      have hij : i ≠ j := fun h' => by rw [h', hj] at hi; cases hi
      simp [hij]
    | inr p₂ =>
      rcases p₂ with ⟨r₂, a₂⟩
      simp only [zero_mul, zero_add]
      by_cases hr : r₁ = r₂
      · subst hr
        rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceDIte]
          have hne : h r₁ (baseCoord e y) ≠ 0 :=
            ne_of_gt ((hh r₁).2 _ hy.1)
          have hdet : IsUnit (gF r₁ (fiberCoord e r₁ y)).det :=
            isUnit_det_of_posDef ((hgF r₁).2.2 _ (hy.2 r₁)).2
          have hmul : ∑ l : Fin (d r₁),
              (gF r₁ (fiberCoord e r₁ y))⁻¹ a₁ l * gF r₁ (fiberCoord e r₁ y) l a₂ =
              if a₁ = a₂ then 1 else 0 := by
            have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) a₁) a₂
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          have hcalc :
              ∑ l : Fin (d r₁),
                (((h r₁ (baseCoord e y)) ^ 2)⁻¹ * (gF r₁ (fiberCoord e r₁ y))⁻¹ a₁ l) *
                (warpedMuF d h c r₁ (baseCoord e y) * (h r₁ (baseCoord e y)) ^ 2 *
                  gF r₁ (fiberCoord e r₁ y) l a₂) =
              warpedMuF d h c r₁ (baseCoord e y) *
                ∑ l : Fin (d r₁),
                  (gF r₁ (fiberCoord e r₁ y))⁻¹ a₁ l * gF r₁ (fiberCoord e r₁ y) l a₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            field_simp [hne]
          rw [hcalc, hmul]
          by_cases ha : a₁ = a₂
          · subst ha
            have hij : i = j := e.injective (hi.trans hj.symm)
            simp [hij]
          · have hij : i ≠ j := fun h' => by
              rw [h', hj] at hi; exact ha (by simpa using hi.symm)
            simp [ha, hij]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro hr; exact absurd (Finset.mem_univ r₁) hr
      · have hij : i ≠ j := fun h' => by
          rw [h', hj] at hi; exact hr ((by simpa using hi.symm : r₁ = r₂ ∧ _).1)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases h1 : r₁ = r'
        · subst h1; simp [hr]
        · simp [h1]

lemma warpedMetric_scalarCurv_eq {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    (c : Fin k → ℝ) (hE : ∀ r, ∀ x ∈ W r, ricciTensor (gF r) x = c r • gF r x)
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) :
    scalarCurv (warpedMetric e h gF) y =
      warpedMu0 d h (baseCoord e y) +
      ∑ r : Fin k, (d r : ℝ) * warpedMuF d h c r (baseCoord e y) := by
  unfold scalarCurv
  rw [warpedMetric_shapeOp e hI hh hgF c hE hy, Matrix.trace_diagonal]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma warpedMetric_ricciNormSq_eq {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    {I : Set ℝ} (hI : IsOpen I)
    {W : ∀ r : Fin k, Set (Fin (d r) → ℝ)}
    {h : Fin k → ℝ → ℝ} (hh : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s)
    {gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ}
    (hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r))
    (c : Fin k → ℝ) (hE : ∀ r, ∀ x ∈ W r, ricciTensor (gF r) x = c r • gF r x)
    {y : Fin n → ℝ} (hy : y ∈ warpedDomain e I W) :
    ricciNormSq (warpedMetric e h gF) y =
      (warpedMu0 d h (baseCoord e y)) ^ 2 +
      ∑ r : Fin k, (d r : ℝ) * (warpedMuF d h c r (baseCoord e y)) ^ 2 := by
  unfold ricciNormSq
  rw [warpedMetric_shapeOp e hI hh hgF c hE hy, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  simp [Finset.sum_const, nsmul_eq_mul, sq]

lemma jacobian_det_eq_zero_of_locallyWarped {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsSmoothRiemannianMetric Set.univ g) {p : Fin n → ℝ}
    (hw : IsLocallyMultiplyWarpedProduct g p) (i j : Fin n) :
    pderiv (scalarCurv g) i p * pderiv (ricciNormSq g) j p -
    pderiv (scalarCurv g) j p * pderiv (ricciNormSq g) i p = 0 := by
  rcases hw with ⟨U, k, d, e, I, W, h, gF, φ, hU, hpU, _, hI, hh, hE, hφ, hmaps, hiso⟩
  have hgF : ∀ r, IsSmoothRiemannianMetric (W r) (gF r) := fun r => (hE r).1
  choose c hc using fun r => (hE r).2
  have hgU : IsSmoothRiemannianMetric U g :=
    ⟨hU, fun a b => (hg.2.1 a b).mono (Set.subset_univ U), fun x _ => hg.2.2 x trivial⟩
  have hgW : IsSmoothRiemannianMetric (warpedDomain e I W) (warpedMetric e h gF) :=
    warpedMetric_isMetric e hI hh hgF
  let Φ : ℝ → ℝ := fun s => warpedMu0 d h s + ∑ r : Fin k, (d r : ℝ) * warpedMuF d h c r s
  let Ψ : ℝ → ℝ := fun s =>
    (warpedMu0 d h s) ^ 2 + ∑ r : Fin k, (d r : ℝ) * (warpedMuF d h c r s) ^ 2
  let σ : (Fin n → ℝ) → ℝ := fun x => baseCoord e (φ x)
  have hR_ev : scalarCurv g =ᶠ[nhds p] fun x => Φ (σ x) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    rw [scalarCurv_pullback hgU hgW hφ hmaps hiso hx,
      warpedMetric_scalarCurv_eq e hI hh hgF c hc (hmaps hx)]
  have hQ_ev : ricciNormSq g =ᶠ[nhds p] fun x => Ψ (σ x) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    rw [ricciNormSq_pullback hgU hgW hφ hmaps hiso hx,
      warpedMetric_ricciNormSq_eq e hI hh hgF c hc (hmaps hx)]
  have hsI : σ p ∈ I := (hmaps hpU).1
  have hΦ : DifferentiableAt ℝ Φ (σ p) :=
    (warpedMu0_differentiableAt d hI hh hsI).add (DifferentiableAt.fun_sum fun r _ =>
      (differentiableAt_const _).mul (warpedMuF_differentiableAt d hI hh c r hsI))
  have hΨ : DifferentiableAt ℝ Ψ (σ p) :=
    ((warpedMu0_differentiableAt d hI hh hsI).pow 2).add (DifferentiableAt.fun_sum fun r _ =>
      (differentiableAt_const _).mul ((warpedMuF_differentiableAt d hI hh c r hsI).pow 2))
  have hσ : DifferentiableAt ℝ σ p :=
    (differentiableAt_coord (e.symm (Sum.inl ())) (φ p)).comp p
      (contDiffAt_differentiableAt ((hφ p hpU).contDiffAt (hU.mem_nhds hpU)))
  rw [pderiv_congr_eventuallyEq hR_ev i, pderiv_congr_eventuallyEq hR_ev j,
    pderiv_congr_eventuallyEq hQ_ev i, pderiv_congr_eventuallyEq hQ_ev j,
    pderiv_comp_real hΦ hσ i, pderiv_comp_real hΦ hσ j,
    pderiv_comp_real hΨ hσ i, pderiv_comp_real hΨ hσ j]
  ring

/-! ### Part 4: Explicit 4-dimensional non-warped gradient almost Ricci soliton on `ℝ⁴` -/

/-- The 4D metric `g₄ = e^{-t} ds² + e^{t - 2s} dt² + e^{-2s}(dz₁² + dz₂²)` on `ℝ⁴`. -/
noncomputable def g4 (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.exp (-x 1), Real.exp (x 1 - 2 * x 0),
    Real.exp (-2 * x 0), Real.exp (-2 * x 0)]

/-- Potential function `f₄(s, t, z₁, z₂) = -t`. -/
def f4 (x : Fin 4 → ℝ) : ℝ := -x 1

/-- Soliton function `λ₄(s, t, z₁, z₂) = -3 e^t`. -/
noncomputable def lam4 (x : Fin 4 → ℝ) : ℝ := -3 * Real.exp (x 1)

lemma g4_diag_val (x : Fin 4 → ℝ) :
    g4 x 0 0 = Real.exp (-x 1) ∧
    g4 x 1 1 = Real.exp (x 1 - 2 * x 0) ∧
    g4 x 2 2 = Real.exp (-2 * x 0) ∧
    g4 x 3 3 = Real.exp (-2 * x 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma g4_off_diag (x : Fin 4 → ℝ) {i j : Fin 4} (h : i ≠ j) : g4 x i j = 0 :=
  Matrix.diagonal_apply_ne _ h

lemma g4_contDiff (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => g4 x i j) := by
  by_cases h : i = j
  · subst h
    fin_cases i
    · exact ((contDiff_apply ℝ ℝ (1 : Fin 4)).neg).exp
    · exact ((contDiff_apply ℝ ℝ (1 : Fin 4)).sub
        (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4)))).exp
    · exact (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4))).exp
    · exact (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4))).exp
  · have : (fun x => g4 x i j) = fun _ => 0 := by ext x; exact g4_off_diag x h
    rw [this]; exact contDiff_const

lemma g4_isMetric : IsSmoothRiemannianMetric Set.univ g4 := by
  refine ⟨isOpen_univ, fun i j => (g4_contDiff i j).contDiffOn, fun x _ => ⟨?_, ?_⟩⟩
  · exact Matrix.isSymm_diagonal _
  · intro v hv
    have hsum : dotProduct v ((g4 x).mulVec v) =
        v 0 ^ 2 * Real.exp (-x 1) + v 1 ^ 2 * Real.exp (x 1 - 2 * x 0) +
        v 2 ^ 2 * Real.exp (-2 * x 0) + v 3 ^ 2 * Real.exp (-2 * x 0) := by
      simp only [g4, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsum]
    have h0 : 0 ≤ v 0 ^ 2 * Real.exp (-x 1) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have h1 : 0 ≤ v 1 ^ 2 * Real.exp (x 1 - 2 * x 0) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have h2 : 0 ≤ v 2 ^ 2 * Real.exp (-2 * x 0) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have h3 : 0 ≤ v 3 ^ 2 * Real.exp (-2 * x 0) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hex : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    fin_cases i
    · have : 0 < v 0 ^ 2 * Real.exp (-x 1) := mul_pos (sq_pos_of_ne_zero hi) (Real.exp_pos _)
      linarith
    · have : 0 < v 1 ^ 2 * Real.exp (x 1 - 2 * x 0) :=
        mul_pos (sq_pos_of_ne_zero hi) (Real.exp_pos _)
      linarith
    · have : 0 < v 2 ^ 2 * Real.exp (-2 * x 0) := mul_pos (sq_pos_of_ne_zero hi) (Real.exp_pos _)
      linarith
    · have : 0 < v 3 ^ 2 * Real.exp (-2 * x 0) := mul_pos (sq_pos_of_ne_zero hi) (Real.exp_pos _)
      linarith

lemma g4_inv (x : Fin 4 → ℝ) :
    (g4 x)⁻¹ = Matrix.diagonal ![Real.exp (x 1), Real.exp (2 * x 0 - x 1),
      Real.exp (2 * x 0), Real.exp (2 * x 0)] := by
  apply Matrix.inv_eq_right_inv
  rw [g4, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    fin_cases i <;>
      simp [← Real.exp_add]
  · simp [h]

lemma pderiv_exp_lin (a b : ℝ) (j : Fin 4) (x : Fin 4 → ℝ) :
    pderiv (fun y : Fin 4 → ℝ => Real.exp (a * y 0 + b * y 1)) j x =
      (if j = 0 then a else if j = 1 then b else 0) * Real.exp (a * x 0 + b * x 1) := by
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x := differentiableAt_coord 0 x
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x := differentiableAt_coord 1 x
  rw [pderiv_exp (diff_add (diff_mul (differentiableAt_const a) hd0)
        (diff_mul (differentiableAt_const b) hd1)),
    pderiv_add (diff_mul (differentiableAt_const a) hd0) (diff_mul (differentiableAt_const b) hd1),
    pderiv_const_mul a hd0, pderiv_const_mul b hd1, pderiv_coord 0 j, pderiv_coord 1 j]
  fin_cases j <;> simp <;> ring

lemma g4_pderiv (i j k : Fin 4) (x : Fin 4 → ℝ) :
    pderiv (fun y => g4 y i j) k x =
      if i = 0 ∧ j = 0 ∧ k = 1 then -Real.exp (-x 1)
      else if i = 1 ∧ j = 1 ∧ k = 0 then -2 * Real.exp (x 1 - 2 * x 0)
      else if i = 1 ∧ j = 1 ∧ k = 1 then Real.exp (x 1 - 2 * x 0)
      else if i = 2 ∧ j = 2 ∧ k = 0 then -2 * Real.exp (-2 * x 0)
      else if i = 3 ∧ j = 3 ∧ k = 0 then -2 * Real.exp (-2 * x 0)
      else 0 := by
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · change pderiv (fun y : Fin 4 → ℝ => g4 y 0 0) k x = _
      have heq : (fun y : Fin 4 → ℝ => g4 y 0 0) =
          fun y => Real.exp (0 * y 0 + (-1) * y 1) := by ext y; simp [g4]
      rw [heq, pderiv_exp_lin]
      fin_cases k <;> simp
    · change pderiv (fun y : Fin 4 → ℝ => g4 y 1 1) k x = _
      have heq : (fun y : Fin 4 → ℝ => g4 y 1 1) =
          fun y => Real.exp ((-2) * y 0 + 1 * y 1) := by
        ext y; simp [g4]; ring
      rw [heq, pderiv_exp_lin]
      fin_cases k <;> simp <;> ring_nf
    · change pderiv (fun y : Fin 4 → ℝ => g4 y 2 2) k x = _
      have heq : (fun y : Fin 4 → ℝ => g4 y 2 2) =
          fun y => Real.exp ((-2) * y 0 + 0 * y 1) := by ext y; simp [g4]
      rw [heq, pderiv_exp_lin]
      fin_cases k <;> simp
    · change pderiv (fun y : Fin 4 → ℝ => g4 y 3 3) k x = _
      have heq : (fun y : Fin 4 → ℝ => g4 y 3 3) =
          fun y => Real.exp ((-2) * y 0 + 0 * y 1) := by ext y; simp [g4]
      rw [heq, pderiv_exp_lin]
      fin_cases k <;> simp
  · have heq : (fun y : Fin 4 → ℝ => g4 y i j) = fun _ => 0 := by ext y; exact g4_off_diag y hij
    rw [heq, pderiv_const]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

lemma g4_christoffel (x : Fin 4 → ℝ) (k i j : Fin 4) :
    christoffel g4 x k i j =
      if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then -(1 / 2 : ℝ)
      else if k = 0 ∧ i = 1 ∧ j = 1 then Real.exp (2 * x 1 - 2 * x 0)
      else if k = 0 ∧ ((i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3)) then Real.exp (x 1 - 2 * x 0)
      else if k = 1 ∧ i = 0 ∧ j = 0 then (1 / 2 : ℝ) * Real.exp (2 * x 0 - 2 * x 1)
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then -1
      else if k = 1 ∧ i = 1 ∧ j = 1 then (1 / 2 : ℝ)
      else if k = 2 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then -1
      else if k = 3 ∧ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) then -1
      else 0 := by
  have h1 : Real.exp (x 1) * Real.exp (-x 1) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * x 0 - x 1) * Real.exp (x 1 - 2 * x 0) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (2 * x 0) * Real.exp (-2 * x 0) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (x 1) * Real.exp (x 1 - 2 * x 0) = Real.exp (2 * x 1 - 2 * x 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (x 1) * Real.exp (-2 * x 0) = Real.exp (x 1 - 2 * x 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (2 * x 0 - x 1) * Real.exp (-x 1) = Real.exp (2 * x 0 - 2 * x 1) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold christoffel
  rw [g4_inv, Fin.sum_univ_four]
  simp only [g4_pderiv, Matrix.diagonal_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp
  all_goals
    ring_nf at h1 h2 h3 h4 h5 h6 ⊢
    linarith

lemma g4_christoffel_pderiv (k i j r : Fin 4) (x : Fin 4 → ℝ) :
    pderiv (fun y => christoffel g4 y k i j) r x =
      if k = 0 ∧ i = 1 ∧ j = 1 ∧ r = 0 then -2 * Real.exp (2 * x 1 - 2 * x 0)
      else if k = 0 ∧ i = 1 ∧ j = 1 ∧ r = 1 then 2 * Real.exp (2 * x 1 - 2 * x 0)
      else if k = 0 ∧ ((i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3)) ∧ r = 0 then
        -2 * Real.exp (x 1 - 2 * x 0)
      else if k = 0 ∧ ((i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3)) ∧ r = 1 then
        Real.exp (x 1 - 2 * x 0)
      else if k = 1 ∧ i = 0 ∧ j = 0 ∧ r = 0 then Real.exp (2 * x 0 - 2 * x 1)
      else if k = 1 ∧ i = 0 ∧ j = 0 ∧ r = 1 then -Real.exp (2 * x 0 - 2 * x 1)
      else 0 := by
  have heq : (fun y => christoffel g4 y k i j) = _ := funext fun y => g4_christoffel y k i j
  rw [heq]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [pderiv_const]
  · have h1 : (fun y : Fin 4 → ℝ => Real.exp (2 * y 1 - 2 * y 0)) =
        fun y => Real.exp ((-2) * y 0 + 2 * y 1) := by ext y; congr 1; ring
    rw [h1, pderiv_exp_lin]
    fin_cases r <;> simp <;> ring_nf
  · have h1 : (fun y : Fin 4 → ℝ => Real.exp (y 1 - 2 * y 0)) =
        fun y => Real.exp ((-2) * y 0 + 1 * y 1) := by ext y; congr 1; ring
    rw [h1, pderiv_exp_lin]
    fin_cases r <;> simp <;> ring_nf
  · have h1 : (fun y : Fin 4 → ℝ => Real.exp (y 1 - 2 * y 0)) =
        fun y => Real.exp ((-2) * y 0 + 1 * y 1) := by ext y; congr 1; ring
    rw [h1, pderiv_exp_lin]
    fin_cases r <;> simp <;> ring_nf
  · have h1 : (fun y : Fin 4 → ℝ => (2 : ℝ)⁻¹ * Real.exp (2 * y 0 - 2 * y 1)) =
        fun y => (2 : ℝ)⁻¹ * Real.exp (2 * y 0 + (-2) * y 1) := by ext y; congr 2; ring
    rw [h1, pderiv_const_mul]
    · rw [pderiv_exp_lin]
      fin_cases r <;> simp <;> ring_nf
    · exact (diff_add (diff_mul (differentiableAt_const (2 : ℝ)) (differentiableAt_coord 0 x))
        (diff_mul (differentiableAt_const (-2 : ℝ)) (differentiableAt_coord 1 x))).exp

lemma g4_ricci (x : Fin 4 → ℝ) :
    ricciTensor g4 x = Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then -3 - (1 / 2 : ℝ) * Real.exp (2 * x 0 - 2 * x 1)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then -3 * Real.exp (2 * x 1 - 2 * x 0) - (1 / 2 : ℝ)
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -3 * Real.exp (x 1 - 2 * x 0)
      else 0 := by
  ext i j
  simp only [ricciTensor, Matrix.of_apply, Fin.sum_univ_four, g4_christoffel_pderiv]
  simp only [g4_christoffel]
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · have h1 : Real.exp (2 * x 1 - 2 * x 0) * Real.exp (2 * x 0 - 2 * x 1) = 1 := by
      rw [← Real.exp_add]; simp
    ring_nf at h1 ⊢; linarith
  · have h1 : Real.exp (2 * x 0 - 2 * x 1) * Real.exp (2 * x 1 - 2 * x 0) = 1 := by
      rw [← Real.exp_add]; simp
    ring_nf at h1 ⊢; linarith
  · ring
  · ring
  · ring

lemma g4_hessian (x : Fin 4 → ℝ) :
    hessian g4 f4 x = Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then (1 / 2 : ℝ) * Real.exp (2 * x 0 - 2 * x 1)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
      else if i = 1 ∧ j = 1 then (1 / 2 : ℝ)
      else 0 := by
  have hdf : ∀ k : Fin 4, pderiv f4 k = fun _ => if k = 1 then (-1 : ℝ) else 0 := by
    intro k; ext y
    unfold f4
    rw [pderiv_neg, pderiv_coord 1 k]
    by_cases hk : k = 1 <;> simp [hk]
  ext i j
  simp only [hessian, Matrix.of_apply, hdf, pderiv_const, Fin.sum_univ_four, g4_christoffel]
  fin_cases i <;> fin_cases j <;> simp

lemma g4_soliton (x : Fin 4 → ℝ) :
    ricciTensor g4 x + hessian g4 f4 x = lam4 x • g4 x := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g4_ricci, g4_hessian,
    Matrix.of_apply, lam4, g4, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp
  · have : Real.exp (x 1) * Real.exp (-x 1) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · have : Real.exp (x 1) * Real.exp (x 1 - 2 * x 0) = Real.exp (2 * x 1 - 2 * x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  · have : Real.exp (x 1) * Real.exp (-(2 * x 0)) = Real.exp (x 1 - 2 * x 0) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    linarith
  · have : Real.exp (x 1) * Real.exp (-(2 * x 0)) = Real.exp (x 1 - 2 * x 0) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    linarith

lemma g4_shapeOp (x : Fin 4 → ℝ) :
    (g4 x)⁻¹ * ricciTensor g4 x = Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then -3 * Real.exp (x 1) - (1 / 2 : ℝ) * Real.exp (2 * x 0 - x 1)
      else if i = 0 ∧ j = 1 then Real.exp (x 1)
      else if i = 1 ∧ j = 0 then Real.exp (2 * x 0 - x 1)
      else if i = 1 ∧ j = 1 then -3 * Real.exp (x 1) - (1 / 2 : ℝ) * Real.exp (2 * x 0 - x 1)
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -3 * Real.exp (x 1)
      else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, g4_inv, g4_ricci, Matrix.diagonal_apply,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp
  · have : Real.exp (x 1) * Real.exp (2 * x 0 - 2 * x 1) = Real.exp (2 * x 0 - x 1) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  · have : Real.exp (2 * x 0 - x 1) * Real.exp (2 * x 1 - 2 * x 0) = Real.exp (x 1) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  · have : Real.exp (2 * x 0) * Real.exp (x 1 - 2 * x 0) = Real.exp (x 1) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  · have : Real.exp (2 * x 0) * Real.exp (x 1 - 2 * x 0) = Real.exp (x 1) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith

lemma g4_scalarCurv (x : Fin 4 → ℝ) :
    scalarCurv g4 x = -12 * Real.exp (x 1) - Real.exp (2 * x 0 - x 1) := by
  simp only [scalarCurv, g4_shapeOp, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
    Matrix.of_apply]
  simp; ring

lemma g4_ricciNormSq (x : Fin 4 → ℝ) :
    ricciNormSq g4 x =
      36 * Real.exp (2 * x 1) + 8 * Real.exp (2 * x 0) +
        (1 / 2 : ℝ) * Real.exp (4 * x 0 - 2 * x 1) := by
  simp only [ricciNormSq, g4_shapeOp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.of_apply]
  simp
  have h1 : Real.exp (x 1) * Real.exp (x 1) = Real.exp (2 * x 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x 1) * Real.exp (2 * x 0 - x 1) = Real.exp (2 * x 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (2 * x 0 - x 1) * Real.exp (2 * x 0 - x 1) =
      Real.exp (4 * x 0 - 2 * x 1) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

lemma g4_jacobian_det_pos (p : Fin 4 → ℝ) :
    0 < pderiv (scalarCurv g4) 0 p * pderiv (ricciNormSq g4) 1 p -
      pderiv (scalarCurv g4) 1 p * pderiv (ricciNormSq g4) 0 p := by
  have hR : scalarCurv g4 =
      fun y => (-12 : ℝ) * Real.exp (0 * y 0 + 1 * y 1) +
        (-1 : ℝ) * Real.exp (2 * y 0 + (-1) * y 1) := by
    ext y; rw [g4_scalarCurv]; ring_nf
  have hQ : ricciNormSq g4 =
      fun y => (36 : ℝ) * Real.exp (0 * y 0 + 2 * y 1) +
        (8 : ℝ) * Real.exp (2 * y 0 + 0 * y 1) +
        (1 / 2 : ℝ) * Real.exp (4 * y 0 + (-2) * y 1) := by
    ext y; rw [g4_ricciNormSq]; ring_nf
  have hd_lin : ∀ a b : ℝ,
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.exp (a * y 0 + b * y 1)) p :=
    fun a b =>
      (diff_add (diff_mul (differentiableAt_const a) (differentiableAt_coord 0 p))
       (diff_mul (differentiableAt_const b) (differentiableAt_coord 1 p))).exp
  have hR0 : pderiv (scalarCurv g4) 0 p = -2 * Real.exp (2 * p 0 - p 1) := by
    rw [hR, pderiv_add (diff_mul (differentiableAt_const _) (hd_lin 0 1))
        (diff_mul (differentiableAt_const _) (hd_lin 2 (-1))),
      pderiv_const_mul _ (hd_lin 0 1), pderiv_const_mul _ (hd_lin 2 (-1)),
      pderiv_exp_lin, pderiv_exp_lin]
    simp; ring_nf
  have hR1 : pderiv (scalarCurv g4) 1 p = -12 * Real.exp (p 1) + Real.exp (2 * p 0 - p 1) := by
    rw [hR, pderiv_add (diff_mul (differentiableAt_const _) (hd_lin 0 1))
        (diff_mul (differentiableAt_const _) (hd_lin 2 (-1))),
      pderiv_const_mul _ (hd_lin 0 1), pderiv_const_mul _ (hd_lin 2 (-1)),
      pderiv_exp_lin, pderiv_exp_lin]
    simp; ring_nf
  have hQ0 : pderiv (ricciNormSq g4) 0 p =
      16 * Real.exp (2 * p 0) + 2 * Real.exp (4 * p 0 - 2 * p 1) := by
    rw [hQ,
      pderiv_add (diff_add (diff_mul (differentiableAt_const _) (hd_lin 0 2))
        (diff_mul (differentiableAt_const _) (hd_lin 2 0)))
        (diff_mul (differentiableAt_const _) (hd_lin 4 (-2))),
      pderiv_add (diff_mul (differentiableAt_const _) (hd_lin 0 2))
        (diff_mul (differentiableAt_const _) (hd_lin 2 0)),
      pderiv_const_mul _ (hd_lin 0 2), pderiv_const_mul _ (hd_lin 2 0),
      pderiv_const_mul _ (hd_lin 4 (-2)),
      pderiv_exp_lin, pderiv_exp_lin, pderiv_exp_lin]
    simp; ring_nf
  have hQ1 : pderiv (ricciNormSq g4) 1 p =
      72 * Real.exp (2 * p 1) - Real.exp (4 * p 0 - 2 * p 1) := by
    rw [hQ,
      pderiv_add (diff_add (diff_mul (differentiableAt_const _) (hd_lin 0 2))
        (diff_mul (differentiableAt_const _) (hd_lin 2 0)))
        (diff_mul (differentiableAt_const _) (hd_lin 4 (-2))),
      pderiv_add (diff_mul (differentiableAt_const _) (hd_lin 0 2))
        (diff_mul (differentiableAt_const _) (hd_lin 2 0)),
      pderiv_const_mul _ (hd_lin 0 2), pderiv_const_mul _ (hd_lin 2 0),
      pderiv_const_mul _ (hd_lin 4 (-2)),
      pderiv_exp_lin, pderiv_exp_lin, pderiv_exp_lin]
    simp; ring_nf
  rw [hR0, hR1, hQ0, hQ1]
  have e1 : Real.exp (2 * p 0 - p 1) * Real.exp (2 * p 1) = Real.exp (2 * p 0 + p 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (p 1) * Real.exp (2 * p 0) = Real.exp (2 * p 0 + p 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (p 1) * Real.exp (4 * p 0 - 2 * p 1) = Real.exp (4 * p 0 - p 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (2 * p 0 - p 1) * Real.exp (2 * p 0) = Real.exp (4 * p 0 - p 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdet :
      (-2 * Real.exp (2 * p 0 - p 1)) * (72 * Real.exp (2 * p 1) - Real.exp (4 * p 0 - 2 * p 1)) -
      (-12 * Real.exp (p 1) + Real.exp (2 * p 0 - p 1)) *
        (16 * Real.exp (2 * p 0) + 2 * Real.exp (4 * p 0 - 2 * p 1)) =
      48 * Real.exp (2 * p 0 + p 1) + 8 * Real.exp (4 * p 0 - p 1) := by
    nlinarith
  rw [hdet]
  linarith [Real.exp_pos (2 * p 0 + p 1), Real.exp_pos (4 * p 0 - p 1)]

lemma g4_not_locallyWarped (p : Fin 4 → ℝ) : ¬ IsLocallyMultiplyWarpedProduct g4 p := by
  intro hw
  have h0 := jacobian_det_eq_zero_of_locallyWarped g4_isMetric hw 0 1
  linarith [g4_jacobian_det_pos p]

lemma f4_contDiff : ContDiff ℝ (⊤ : ℕ∞) f4 :=
  (contDiff_apply ℝ ℝ (1 : Fin 4)).neg

lemma lam4_contDiff : ContDiff ℝ (⊤ : ℕ∞) lam4 :=
  contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Fin 4)).exp

lemma f4_nonconst : ∃ x y : Fin 4 → ℝ, f4 x ≠ f4 y :=
  ⟨0, Pi.single 1 1, by simp [f4]⟩

lemma lam4_nonconst : ∃ x y : Fin 4 → ℝ, lam4 x ≠ lam4 y :=
  ⟨0, Pi.single 1 1, by
    simp only [lam4, Pi.zero_apply, Pi.single_eq_same, Real.exp_zero, mul_one, ne_eq]
    intro h
    have h1 : Real.exp 1 = 1 := by linarith
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]⟩

end OMA.P_mo_492460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492460.main) := by
  intro h
  exact OMA.P_mo_492460.g4_not_locallyWarped 0
    (h 4 (by decide) OMA.P_mo_492460.g4 OMA.P_mo_492460.f4 OMA.P_mo_492460.lam4
      OMA.P_mo_492460.g4_isMetric
      OMA.P_mo_492460.f4_contDiff
      OMA.P_mo_492460.lam4_contDiff
      OMA.P_mo_492460.f4_nonconst
      OMA.P_mo_492460.lam4_nonconst
      OMA.P_mo_492460.g4_soliton
      0)
