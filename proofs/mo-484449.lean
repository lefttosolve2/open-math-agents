import OMAStatements.S_mo_484449

/-!
Proof of MathOverflow 484449 (Minimum Hessian extension).

For any smooth hypersurface `M ⊆ ℝ^n` with signed-distance tubular neighborhood `(U, ρ, δ)`,
unit normal `ν = ∇ρ`, nearest-point projection `π(x) = x - ρ(x) • ν(x)`, tangential projection
`P_T(v) = v - ⟨ν, v⟩ ν`, shape operator `S`, and second fundamental form `II`:
1. Using the eikonal identity `‖∇ρ‖ = 1` (hence `D²ρ(·, ν) = 0`), we compute `Dπ = P_T` and `D²π`
   along `M`, deduce the tangential-tangential block `H(g)|_{T×T} = Hess_M f - (∂_ν g) II` and the
   tangential-normal block `H(g)(P_T v, ν) = ⟨∇^M(∂_ν g) + S(∇^M f), v⟩`, and apply a basis-free
   standard-basis Frobenius decomposition to prove
   `‖H(g)‖_F² = ‖Hess_M f - (∂_ν g) II‖_F² + 2‖∇^M(∂_ν g) + S(∇^M f)‖² + (∂_ν² g)²`.
2. For any smooth `u` on `M`, the tubular bump extension `g(x) = χ(ρ(x)) (f(π(x)) + ρ(x) u(π(x)))`
   satisfies `g|_M = f`, `∂_ν g|_M = u`, and `∂_ν² g|_M = 0`, establishing exact equality of the
   extension infimum and the intrinsic infimum (plus the `C^1` lower bound for `C^2` extensions).
3. Expanding the quadratic energy along perturbations `u* + t v` characterizes global minimizers
   via the weak Euler-Lagrange equation and yields the closed-form minimum integral.
-/

open scoped ENNReal BigOperators InnerProductSpace
open MeasureTheory

namespace OMA.Proof_mo_484449

open OMA.S_mo_484449

/-! ### Section 0: Smoothness-order helper lemmas -/

private lemma le_top_inf (k : ℕ∞) : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : k ≤ ⊤)

private lemma top_add_one_le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  simp

private lemma two_le_top_inf : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  le_top_inf 2

private lemma one_le_top_inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  le_top_inf 1

private lemma one_add_one_le_two : (1 : WithTop ℕ∞) + 1 ≤ 2 := by
  norm_num

private lemma zero_add_one_le_one : (0 : WithTop ℕ∞) + 1 ≤ 1 := by
  norm_num

private lemma zero_add_one_le_two : (0 : WithTop ℕ∞) + 1 ≤ 2 := by
  norm_num

/-! ### Section 1: Standard-basis Parseval & Frobenius norm decomposition -/

private lemma inner_stdBasis_left {n : ℕ} (i : Fin n) (v : E n) :
    inner ℝ (stdBasis n i) v = v.ofLp i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private lemma inner_stdBasis_right {n : ℕ} (v : E n) (i : Fin n) :
    inner ℝ v (stdBasis n i) = v.ofLp i := by
  rw [real_inner_comm, inner_stdBasis_left]

private lemma sum_inner_smul_stdBasis {n : ℕ} (v : E n) :
    ∑ i : Fin n, inner ℝ v (stdBasis n i) • stdBasis n i = v := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
  simpa [EuclideanSpace.basisFun_apply, stdBasis, real_inner_comm] using h

private lemma sum_inner_sq_stdBasis {n : ℕ} (v : E n) :
    ∑ i : Fin n, (inner ℝ v (stdBasis n i)) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_stdBasis_right, Real.norm_eq_abs, sq_abs]

private lemma sum_linear_mul_inner_stdBasis {n : ℕ} (L : E n →ₗ[ℝ] ℝ) (v : E n) :
    ∑ i : Fin n, L (stdBasis n i) * inner ℝ v (stdBasis n i) = L v := by
  have h1 : (∑ i : Fin n, inner ℝ v (stdBasis n i) • stdBasis n i) = v :=
    sum_inner_smul_stdBasis v
  conv_rhs => rw [← h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Orthogonal Frobenius-norm-squared splitting for any symmetric bilinear form `B` on `ℝ^n`
relative to a unit vector `ν` (`‖ν‖ = 1`) and its orthogonal complement projection
`P v = v - ⟨ν, v⟩ ν`. -/
private lemma frobSq_orthog_decomp {n : ℕ} (B : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ)
    (hB_symm : ∀ v w, B v w = B w v) (ν z : E n) (hν : ‖ν‖ = 1)
    (hz_orth : inner ℝ ν z = 0)
    (hB_tn : ∀ v, B (v - inner ℝ ν v • ν) ν = inner ℝ z v) :
    ∑ i : Fin n, ∑ j : Fin n, (B (stdBasis n i) (stdBasis n j)) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n,
        (B (stdBasis n i - inner ℝ ν (stdBasis n i) • ν)
           (stdBasis n j - inner ℝ ν (stdBasis n j) • ν)) ^ 2) +
        2 * ‖z‖ ^ 2 + (B ν ν) ^ 2 := by
  let P : E n →ₗ[ℝ] E n := LinearMap.id - (innerSL ℝ ν).toLinearMap.smulRight ν
  have hP_apply : ∀ v, P v = v - inner ℝ ν v • ν := fun v => by simp [P]
  have hν_sq : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hP_ν : P ν = 0 := by rw [hP_apply, hν_sq, one_smul, sub_self]
  have hdecomp : ∀ v w, B v w =
      B (P v) (P w) + inner ℝ ν w * inner ℝ z v + inner ℝ ν v * inner ℝ z w +
        inner ℝ ν v * inner ℝ ν w * B ν ν := by
    intro v w
    have hv : v = P v + inner ℝ ν v • ν := by rw [hP_apply]; abel
    have hw : w = P w + inner ℝ ν w • ν := by rw [hP_apply]; abel
    have h1 : B (P v) ν = inner ℝ z v := by rw [hP_apply]; exact hB_tn v
    have h2 : B ν (P w) = inner ℝ z w := by rw [hB_symm, hP_apply]; exact hB_tn w
    conv_lhs => rw [hv, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2]
    ring
  have hsum_ν_sq : ∑ i : Fin n, (inner ℝ ν (stdBasis n i)) ^ 2 = 1 := by
    rw [sum_inner_sq_stdBasis, hν, one_pow]
  have hsum_z_sq : ∑ i : Fin n, (inner ℝ z (stdBasis n i)) ^ 2 = ‖z‖ ^ 2 :=
    sum_inner_sq_stdBasis z
  have hsum_z_ν : ∑ i : Fin n, inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i) = 0 := by
    have h := sum_linear_mul_inner_stdBasis (innerSL ℝ z).toLinearMap ν
    simpa [real_inner_comm, hz_orth] using h
  have hsum_BPP_i : ∀ j,
      ∑ i : Fin n, B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n i) = 0 := by
    intro j
    let L : E n →ₗ[ℝ] ℝ := (LinearMap.flip B (P (stdBasis n j))).comp P
    have h := sum_linear_mul_inner_stdBasis L ν
    simpa [L, hP_ν] using h
  have hsum_BPP_j : ∀ i,
      ∑ j : Fin n, B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j) = 0 := by
    intro i
    let L : E n →ₗ[ℝ] ℝ := (B (P (stdBasis n i))).comp P
    have h := sum_linear_mul_inner_stdBasis L ν
    simpa [L, hP_ν] using h
  have hsq : ∀ i j,
      (B (stdBasis n i) (stdBasis n j)) ^ 2 =
        (B (P (stdBasis n i)) (P (stdBasis n j))) ^ 2 +
        (inner ℝ ν (stdBasis n j)) ^ 2 * (inner ℝ z (stdBasis n i)) ^ 2 +
        (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ z (stdBasis n j)) ^ 2 +
        (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ ν (stdBasis n j)) ^ 2 * (B ν ν) ^ 2 +
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
          inner ℝ z (stdBasis n i) +
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n i)) *
          inner ℝ z (stdBasis n j) +
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
          (inner ℝ ν (stdBasis n i) * B ν ν) +
        2 * (inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) *
          (inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) +
        2 * (inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) *
          ((inner ℝ ν (stdBasis n j)) ^ 2 * B ν ν) +
        2 * (inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) *
          ((inner ℝ ν (stdBasis n i)) ^ 2 * B ν ν) := by
    intro i j
    rw [hdecomp (stdBasis n i) (stdBasis n j)]
    ring
  simp_rw [hsq, Finset.sum_add_distrib]
  have t2 : ∑ i : Fin n, ∑ j : Fin n,
      (inner ℝ ν (stdBasis n j)) ^ 2 * (inner ℝ z (stdBasis n i)) ^ 2 = ‖z‖ ^ 2 := by
    simp_rw [← Finset.sum_mul, hsum_ν_sq, one_mul, hsum_z_sq]
  have t3 : ∑ i : Fin n, ∑ j : Fin n,
      (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ z (stdBasis n j)) ^ 2 = ‖z‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, hsum_z_sq, ← Finset.sum_mul, hsum_ν_sq, one_mul]
  have t4 : ∑ i : Fin n, ∑ j : Fin n,
      (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ ν (stdBasis n j)) ^ 2 * (B ν ν) ^ 2 =
      (B ν ν) ^ 2 := by
    have hinner : ∀ i, ∑ j : Fin n,
        (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ ν (stdBasis n j)) ^ 2 * (B ν ν) ^ 2 =
        (inner ℝ ν (stdBasis n i)) ^ 2 * (B ν ν) ^ 2 := by
      intro i
      have h1 : (∑ j : Fin n, (inner ℝ ν (stdBasis n i)) ^ 2 * (inner ℝ ν (stdBasis n j)) ^ 2 *
          (B ν ν) ^ 2) =
          (inner ℝ ν (stdBasis n i)) ^ 2 * (B ν ν) ^ 2 *
            (∑ j : Fin n, (inner ℝ ν (stdBasis n j)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hsum_ν_sq, mul_one]
    simp_rw [hinner, ← Finset.sum_mul, hsum_ν_sq, one_mul]
  have t5 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
        inner ℝ z (stdBasis n i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin n,
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
          inner ℝ z (stdBasis n i) =
        2 * inner ℝ z (stdBasis n i) *
          (∑ j : Fin n, B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum_BPP_j i, mul_zero]
  have t6 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n i)) *
        inner ℝ z (stdBasis n j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i : Fin n,
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n i)) *
          inner ℝ z (stdBasis n j) =
        2 * inner ℝ z (stdBasis n j) *
          (∑ i : Fin n, B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum_BPP_i j, mul_zero]
  have t7 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
        (inner ℝ ν (stdBasis n i) * B ν ν) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin n,
        2 * (B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) *
          (inner ℝ ν (stdBasis n i) * B ν ν) =
        2 * (inner ℝ ν (stdBasis n i) * B ν ν) *
          (∑ j : Fin n, B (P (stdBasis n i)) (P (stdBasis n j)) * inner ℝ ν (stdBasis n j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum_BPP_j i, mul_zero]
  have t8 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) *
        (inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) = 0 := by
    simp_rw [← Finset.mul_sum, hsum_z_ν, mul_zero, Finset.sum_const_zero]
  have t9 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) *
        ((inner ℝ ν (stdBasis n j)) ^ 2 * B ν ν) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i : Fin n,
        2 * (inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) *
          ((inner ℝ ν (stdBasis n j)) ^ 2 * B ν ν) =
        2 * ((inner ℝ ν (stdBasis n j)) ^ 2 * B ν ν) *
          (∑ i : Fin n, inner ℝ z (stdBasis n i) * inner ℝ ν (stdBasis n i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum_z_ν, mul_zero]
  have t10 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) *
        ((inner ℝ ν (stdBasis n i)) ^ 2 * B ν ν) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin n,
        2 * (inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) *
          ((inner ℝ ν (stdBasis n i)) ^ 2 * B ν ν) =
        2 * ((inner ℝ ν (stdBasis n i)) ^ 2 * B ν ν) *
          (∑ j : Fin n, inner ℝ z (stdBasis n j) * inner ℝ ν (stdBasis n j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum_z_ν, mul_zero]
  rw [t2, t3, t4, t5, t6, t7, t8, t9, t10]
  simp only [hP_apply]
  ring

/-! ### Section 2: Tubular-neighborhood differential identities -/

private lemma ρ_eq_zero_of_mem {n : ℕ} (M : TubularHypersurface n) {p : E n} (hp : p ∈ M.M) :
    M.ρ p = 0 := by
  rw [M.hM_eq] at hp
  exact hp.2

private lemma norm_normalVec {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    ‖normalVec M x‖ = 1 :=
  M.hρ_eikonal x hx

private lemma inner_normalVec_self {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    inner ℝ (normalVec M x) (normalVec M x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_normalVec M hx, one_pow]

private lemma proj_eq_self_of_mem {n : ℕ} (M : TubularHypersurface n) {p : E n} (hp : p ∈ M.M) :
    proj M p = p := by
  simp [proj, ρ_eq_zero_of_mem M hp]

private lemma proj_mem {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    proj M x ∈ M.M :=
  M.hπ_mem x hx

private lemma proj_proj {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    proj M (proj M x) = proj M x :=
  proj_eq_self_of_mem M (proj_mem M hx)

private lemma contDiffOn_normalVec {n : ℕ} (M : TubularHypersurface n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalVec M) M.U := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ M.ρ) M.U :=
    M.hρ_smooth.fderiv_of_isOpen M.hU_open top_add_one_le_top
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap ∘ fderiv ℝ M.ρ) M.U :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  refine hcomp.congr fun x _ => ?_
  simp [normalVec, gradient]

private lemma contDiffOn_proj {n : ℕ} (M : TubularHypersurface n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (proj M) M.U := by
  unfold proj
  exact contDiffOn_id.sub (M.hρ_smooth.smul (contDiffOn_normalVec M))

private lemma contDiffAt_ρ {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    ContDiffAt ℝ (⊤ : ℕ∞) M.ρ x :=
  M.hρ_smooth.contDiffAt (M.hU_open.mem_nhds hx)

private lemma contDiffAt_normalVec {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalVec M) x :=
  (contDiffOn_normalVec M).contDiffAt (M.hU_open.mem_nhds hx)

private lemma contDiffAt_proj {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proj M) x :=
  (contDiffOn_proj M).contDiffAt (M.hU_open.mem_nhds hx)

private lemma fderiv_ρ_eq_inner_normalVec {n : ℕ} (M : TubularHypersurface n) (x v : E n) :
    fderiv ℝ M.ρ x v = inner ℝ (normalVec M x) v :=
  inner_gradient_left.symm

private lemma inner_fderiv_normalVec {n : ℕ} (M : TubularHypersurface n) {x : E n}
    (hx : x ∈ M.U) (v w : E n) :
    inner ℝ (fderiv ℝ (normalVec M) x v) w = fderiv ℝ (fderiv ℝ M.ρ) x v w := by
  have hρ' : DifferentiableAt ℝ (fderiv ℝ M.ρ) x :=
    ((M.hρ_smooth.fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
      (M.hU_open.mem_nhds hx)).differentiableAt (by simp)
  have hfun : normalVec M =
      (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap ∘ fderiv ℝ M.ρ := by
    ext y; simp [normalVec, gradient]
  have hfd : fderiv ℝ (normalVec M) x =
      (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ M.ρ) x) := by
    rw [hfun]
    exact ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.hasFDerivAt.comp
      x hρ'.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  change inner ℝ ((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (fderiv ℝ M.ρ) x v)) w = _
  rw [InnerProductSpace.toDual_symm_apply]

private lemma hess_ρ_symm {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U)
    (v w : E n) :
    fderiv ℝ (fderiv ℝ M.ρ) x v w = fderiv ℝ (fderiv ℝ M.ρ) x w v :=
  ((contDiffAt_ρ M hx).isSymmSndFDerivAt (by simp [two_le_top_inf])).eq v w

private lemma hess_ρ_normal_right {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U)
    (v : E n) :
    fderiv ℝ (fderiv ℝ M.ρ) x v (normalVec M x) = 0 := by
  have hconst : (fun y => inner ℝ (normalVec M y) (normalVec M y)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [M.hU_open.mem_nhds hx] with y hy
    exact inner_normalVec_self M hy
  have hν : HasFDerivAt (normalVec M) (fderiv ℝ (normalVec M) x) x :=
    ((contDiffAt_normalVec M hx).differentiableAt (by simp)).hasFDerivAt
  have hinner := hν.inner ℝ hν
  have hzero : HasFDerivAt (fun y => inner ℝ (normalVec M y) (normalVec M y))
      (0 : E n →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have heq := hinner.unique hzero
  have hv := congrArg (fun L : E n →L[ℝ] ℝ => L v) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at hv
  rw [real_inner_comm, inner_fderiv_normalVec M hx] at hv
  linarith

private lemma hess_ρ_normal_left {n : ℕ} (M : TubularHypersurface n) {x : E n} (hx : x ∈ M.U)
    (v : E n) :
    fderiv ℝ (fderiv ℝ M.ρ) x (normalVec M x) v = 0 := by
  rw [hess_ρ_symm M hx, hess_ρ_normal_right M hx]

private lemma inner_normalVec_shapeOp {n : ℕ} (M : TubularHypersurface n) {p : E n}
    (hp : p ∈ M.U) (v : E n) :
    inner ℝ (normalVec M p) (shapeOp M p v) = 0 := by
  rw [shapeOp, inner_neg_right, real_inner_comm, inner_fderiv_normalVec M hp,
    hess_ρ_normal_right M hp, neg_zero]

private lemma inner_shapeOp_eq_secondFF {n : ℕ} (M : TubularHypersurface n) {p : E n}
    (hp : p ∈ M.U) (v w : E n) :
    inner ℝ (shapeOp M p v) w = secondFF M p v w := by
  rw [shapeOp, inner_neg_left, inner_fderiv_normalVec M hp, tanProj,
    map_sub, map_smul]
  simp only [FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hess_ρ_normal_left M hp, mul_zero, sub_zero]
  rfl

private lemma fderiv_proj_of_mem {n : ℕ} (M : TubularHypersurface n) {p : E n} (hp : p ∈ M.M)
    (v : E n) :
    fderiv ℝ (proj M) p v = tanProj M p v := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hρ : HasFDerivAt M.ρ (fderiv ℝ M.ρ p) p :=
    ((contDiffAt_ρ M hpU).differentiableAt (by simp)).hasFDerivAt
  have hν : HasFDerivAt (normalVec M) (fderiv ℝ (normalVec M) p) p :=
    ((contDiffAt_normalVec M hpU).differentiableAt (by simp)).hasFDerivAt
  have hπ := (hasFDerivAt_id p).sub (hρ.smul hν)
  change fderiv ℝ (id - M.ρ • normalVec M) p v = _
  rw [hπ.fderiv]
  simp [tanProj, ρ_eq_zero_of_mem M hp, fderiv_ρ_eq_inner_normalVec]

private lemma snd_fderiv_proj_of_mem {n : ℕ} (M : TubularHypersurface n) {p : E n} (hp : p ∈ M.M)
    (w v : E n) :
    fderiv ℝ (fderiv ℝ (proj M)) p w v =
      -fderiv ℝ (fderiv ℝ M.ρ) p w v • normalVec M p -
        inner ℝ (normalVec M p) v • fderiv ℝ (normalVec M) p w -
        inner ℝ (normalVec M p) w • fderiv ℝ (normalVec M) p v := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hfd_eq : (fun x => fderiv ℝ (proj M) x v) =ᶠ[nhds p]
      fun x => v - (fderiv ℝ M.ρ x v) • normalVec M x -
        M.ρ x • (fderiv ℝ (normalVec M) x v) := by
    filter_upwards [M.hU_open.mem_nhds hpU] with x hx
    have hρ : HasFDerivAt M.ρ (fderiv ℝ M.ρ x) x :=
      ((contDiffAt_ρ M hx).differentiableAt (by simp)).hasFDerivAt
    have hν : HasFDerivAt (normalVec M) (fderiv ℝ (normalVec M) x) x :=
      ((contDiffAt_normalVec M hx).differentiableAt (by simp)).hasFDerivAt
    have hπ := (hasFDerivAt_id x).sub (hρ.smul hν)
    change fderiv ℝ (id - M.ρ • normalVec M) x v = _
    rw [hπ.fderiv]
    simp [sub_sub, add_comm]
  have h1 : DifferentiableAt ℝ (fderiv ℝ (proj M)) p :=
    (((contDiffOn_proj M).fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
      (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hLHS : fderiv ℝ (fun x => fderiv ℝ (proj M) x v) p w =
      fderiv ℝ (fderiv ℝ (proj M)) p w v := by
    have h := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
    rw [h]
    simp
  rw [← hLHS, hfd_eq.fderiv_eq]
  have hρ1 : DifferentiableAt ℝ M.ρ p :=
    (contDiffAt_ρ M hpU).differentiableAt (by simp)
  have hρ2 : DifferentiableAt ℝ (fderiv ℝ M.ρ) p :=
    ((M.hρ_smooth.fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
      (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hν1 : DifferentiableAt ℝ (normalVec M) p :=
    (contDiffAt_normalVec M hpU).differentiableAt (by simp)
  have hν2 : DifferentiableAt ℝ (fderiv ℝ (normalVec M)) p :=
    (((contDiffOn_normalVec M).fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
      (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hA := hρ2.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hB := hν2.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hfull := ((hasFDerivAt_const v p).sub (hA.smul hν1.hasFDerivAt)).sub
    (hρ1.hasFDerivAt.smul hB)
  change fderiv ℝ ((fun _ => v) - (fun y => fderiv ℝ M.ρ y v) • normalVec M -
      M.ρ • fun y => fderiv ℝ (normalVec M) y v) p w = _
  rw [hfull.fderiv]
  simp [ρ_eq_zero_of_mem M hp, fderiv_ρ_eq_inner_normalVec]
  abel

/-- Any `C^1` function on `U` that factors through `π` has tangential gradient on `M`. -/
private lemma inner_normalVec_gradM {n : ℕ} (M : TubularHypersurface n) (u : E n → ℝ)
    (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U) {p : E n} (hp : p ∈ M.M) :
    inner ℝ (normalVec M p) (gradM M u p) = 0 := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hcomp : (u ∘ proj M) ∘ proj M =ᶠ[nhds p] (u ∘ proj M) := by
    filter_upwards [M.hU_open.mem_nhds hpU] with x hx
    simp [Function.comp_apply, proj_proj M hx]
  have hd1 : DifferentiableAt ℝ (u ∘ proj M) p :=
    (hu.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hdπ : DifferentiableAt ℝ (proj M) p :=
    (contDiffAt_proj M hpU).differentiableAt (by simp)
  have hchain : fderiv ℝ ((u ∘ proj M) ∘ proj M) p =
      (fderiv ℝ (u ∘ proj M) p).comp (fderiv ℝ (proj M) p) := by
    rw [fderiv_comp p (by rw [proj_eq_self_of_mem M hp]; exact hd1) hdπ,
      proj_eq_self_of_mem M hp]
  rw [hcomp.fderiv_eq] at hchain
  have h0 : fderiv ℝ (u ∘ proj M) p (normalVec M p) = 0 := by
    have hv := congrArg (fun L : E n →L[ℝ] ℝ => L (normalVec M p)) hchain
    simp only [ContinuousLinearMap.comp_apply, fderiv_proj_of_mem M hp, tanProj,
      inner_normalVec_self M hpU, one_smul, sub_self, map_zero] at hv
    exact hv
  rw [real_inner_comm, gradM, inner_gradient_left, h0]

/-- Second derivative of a composite `F ∘ π` at `p ∈ M`. -/
private lemma snd_fderiv_comp_proj {n : ℕ} (M : TubularHypersurface n) (F : E n → ℝ)
    {p : E n} (hF : ContDiffAt ℝ 2 F p) (hp : p ∈ M.M) (w v : E n) :
    fderiv ℝ (fderiv ℝ (F ∘ proj M)) p w v =
      fderiv ℝ (fderiv ℝ F) p (tanProj M p w) (tanProj M p v) +
        fderiv ℝ F p (fderiv ℝ (fderiv ℝ (proj M)) p w v) := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hF_ev : ∀ᶠ x in nhds p, DifferentiableAt ℝ F (proj M x) := by
    have hcont : ContinuousAt (proj M) p := (contDiffAt_proj M hpU).continuousAt
    have hF' : ∀ᶠ y in nhds p, DifferentiableAt ℝ F y := by
      filter_upwards [hF.eventually (by simp)] with y hy
      exact hy.differentiableAt (by simp)
    rw [← proj_eq_self_of_mem M hp] at hF'
    exact hcont.eventually hF'
  have hfd_eq : (fun x => fderiv ℝ (F ∘ proj M) x v) =ᶠ[nhds p]
      fun x => fderiv ℝ F (proj M x) (fderiv ℝ (proj M) x v) := by
    filter_upwards [M.hU_open.mem_nhds hpU, hF_ev] with x hx hFx
    have hdπ : DifferentiableAt ℝ (proj M) x := (contDiffAt_proj M hx).differentiableAt (by simp)
    rw [fderiv_comp x hFx hdπ, ContinuousLinearMap.comp_apply]
  have hcomp_c2 : ContDiffAt ℝ 2 (F ∘ proj M) p := by
    have hF' : ContDiffAt ℝ 2 F (proj M p) := by rw [proj_eq_self_of_mem M hp]; exact hF
    exact hF'.comp p ((contDiffAt_proj M hpU).of_le two_le_top_inf)
  have hcomp_d2 : DifferentiableAt ℝ (fderiv ℝ (F ∘ proj M)) p :=
    (hcomp_c2.fderiv_right one_add_one_le_two).differentiableAt (by simp)
  have hLHS : fderiv ℝ (fun x => fderiv ℝ (F ∘ proj M) x v) p w =
      fderiv ℝ (fderiv ℝ (F ∘ proj M)) p w v := by
    have h := (hcomp_d2.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
    rw [h]; simp
  rw [← hLHS, hfd_eq.fderiv_eq]
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right one_add_one_le_two).differentiableAt (by simp)
  have hdπ : DifferentiableAt ℝ (proj M) p :=
    (contDiffAt_proj M hpU).differentiableAt (by simp)
  have hπ2 : DifferentiableAt ℝ (fderiv ℝ (proj M)) p :=
    (((contDiffOn_proj M).fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
      (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun x => fderiv ℝ F (proj M x))
      ((fderiv ℝ (fderiv ℝ F) p).comp (fderiv ℝ (proj M) p)) p := by
    have hF'' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (proj M p) := by
      rw [proj_eq_self_of_mem M hp]
      exact hF'.hasFDerivAt
    exact hF''.comp p hdπ.hasFDerivAt
  have hR := hπ2.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hclm := hL.clm_apply hR
  rw [hclm.fderiv]
  simp [proj_eq_self_of_mem M hp, fderiv_proj_of_mem M hp, add_comm]

/-- Normal-normal entry of `H(f ∘ π)` vanishes on `M`. -/
private lemma hess_comp_proj_normal_normal {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ 2 (f ∘ proj M) M.U) {p : E n} (hp : p ∈ M.M) :
    fderiv ℝ (fderiv ℝ (f ∘ proj M)) p (normalVec M p) (normalVec M p) = 0 := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hF : ContDiffAt ℝ 2 (f ∘ proj M) p := hf.contDiffAt (M.hU_open.mem_nhds hpU)
  have heq : (f ∘ proj M) ∘ proj M =ᶠ[nhds p] f ∘ proj M := by
    filter_upwards [M.hU_open.mem_nhds hpU] with x hx
    simp [Function.comp_apply, proj_proj M hx]
  have h2 : fderiv ℝ (fderiv ℝ ((f ∘ proj M) ∘ proj M)) p =
      fderiv ℝ (fderiv ℝ (f ∘ proj M)) p :=
    (heq.fderiv).fderiv_eq
  have hPν : tanProj M p (normalVec M p) = 0 := by
    rw [tanProj, inner_normalVec_self M hpU, one_smul, sub_self]
  have hstep := snd_fderiv_comp_proj M (f ∘ proj M) hF hp (normalVec M p) (normalVec M p)
  rw [h2, hPν, map_zero, zero_add, snd_fderiv_proj_of_mem M hp] at hstep
  have hν_fderiv : fderiv ℝ (normalVec M) p (normalVec M p) = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_fderiv_normalVec M hpU, hess_ρ_normal_left M hpU, inner_zero_left]
  rw [hess_ρ_normal_right M hpU, hν_fderiv] at hstep
  simpa using hstep

/-! ### Section 3: Part 1 — Pointwise orthogonal decomposition for every `C^2` extension `g` -/

private lemma pointwise_hessFrobSq_decomp {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U)
    (g : E n → ℝ) (hg : ContDiff ℝ 2 g) (hgf : ∀ p ∈ M.M, g p = f p)
    {p : E n} (hp : p ∈ M.M) :
    hessFrobSq g p =
      tangentialEnergyDensity M f (normalDeriv M g) p + (normalSecondDeriv M g p) ^ 2 := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hν_norm : ‖normalVec M p‖ = 1 := norm_normalVec M hpU
  have hν_sq : inner ℝ (normalVec M p) (normalVec M p) = 1 := inner_normalVec_self M hpU
  let f₀ : E n → ℝ := f ∘ proj M
  let h : E n → ℝ := fun x => g x - f₀ x
  have hf₀_at : ContDiffAt ℝ 2 f₀ p :=
    (hf.of_le two_le_top_inf).contDiffAt (M.hU_open.mem_nhds hpU)
  have hg_at : ContDiffAt ℝ 2 g p := hg.contDiffAt
  have hh_at : ContDiffAt ℝ 2 h p := hg_at.sub hf₀_at
  have hh_comp_zero : h ∘ proj M =ᶠ[nhds p] fun _ => (0 : ℝ) := by
    filter_upwards [M.hU_open.mem_nhds hpU] with x hx
    simp only [Function.comp_apply, h, f₀, proj_proj M hx]
    rw [hgf (proj M x) (proj_mem M hx), sub_self]
  have hDf₀_ν : fderiv ℝ f₀ p (normalVec M p) = 0 := by
    have h1 := inner_normalVec_gradM M f (hf.of_le one_le_top_inf) hp
    rw [real_inner_comm, gradM, inner_gradient_left] at h1
    exact h1
  have hDh_tan : ∀ v, fderiv ℝ h p (tanProj M p v) = 0 := by
    intro v
    have hd_h : DifferentiableAt ℝ h p := hh_at.differentiableAt (by simp)
    have hd_π : DifferentiableAt ℝ (proj M) p := (contDiffAt_proj M hpU).differentiableAt (by simp)
    have h0 : fderiv ℝ (h ∘ proj M) p = 0 := by
      rw [hh_comp_zero.fderiv_eq]; simp
    have hch : fderiv ℝ (h ∘ proj M) p = (fderiv ℝ h p).comp (fderiv ℝ (proj M) p) := by
      rw [fderiv_comp p (by rw [proj_eq_self_of_mem M hp]; exact hd_h) hd_π,
        proj_eq_self_of_mem M hp]
    have hv := congrArg (fun L : E n →L[ℝ] ℝ => L v) (hch.symm.trans h0)
    simpa [fderiv_proj_of_mem M hp] using hv
  have hDh_eq : ∀ v, fderiv ℝ h p v = normalDeriv M g p * inner ℝ (normalVec M p) v := by
    intro v
    have hv : v = tanProj M p v + inner ℝ (normalVec M p) v • normalVec M p := by
      simp [tanProj]
    have hDh_ν : fderiv ℝ h p (normalVec M p) = normalDeriv M g p := by
      have hd_g : DifferentiableAt ℝ g p := hg_at.differentiableAt (by simp)
      have hd_f₀ : DifferentiableAt ℝ f₀ p := hf₀_at.differentiableAt (by simp)
      change fderiv ℝ (fun x => g x - f₀ x) p (normalVec M p) = _
      rw [fderiv_fun_sub hd_g hd_f₀, FunLike.coe_sub, Pi.sub_apply,
        hDf₀_ν, sub_zero, normalDeriv]
    conv_lhs => rw [hv]
    rw [map_add, hDh_tan v, zero_add, map_smul, smul_eq_mul, hDh_ν, mul_comm]
  have hHh_tt : ∀ w v,
      fderiv ℝ (fderiv ℝ h) p (tanProj M p w) (tanProj M p v) =
        -(normalDeriv M g p * secondFF M p w v) := by
    intro w v
    have h0 : fderiv ℝ (fderiv ℝ (h ∘ proj M)) p w v = 0 := by
      have hfd0 : fderiv ℝ (h ∘ proj M) =ᶠ[nhds p] fun _ => (0 : E n →L[ℝ] ℝ) := by
        filter_upwards [hh_comp_zero.fderiv (𝕜 := ℝ)] with x hx
        rw [hx]; simp
      rw [hfd0.fderiv_eq]; simp
    have hstep := snd_fderiv_comp_proj M h hh_at hp w v
    rw [h0] at hstep
    have hDh_d2 : fderiv ℝ h p (fderiv ℝ (fderiv ℝ (proj M)) p w v) =
        normalDeriv M g p * secondFF M p w v := by
      rw [hDh_eq, snd_fderiv_proj_of_mem M hp]
      simp only [inner_sub_right, inner_smul_right, hν_sq, mul_one]
      have h1 : inner ℝ (normalVec M p) (fderiv ℝ (normalVec M) p w) = 0 := by
        rw [real_inner_comm, inner_fderiv_normalVec M hpU, hess_ρ_normal_right M hpU]
      have h2 : inner ℝ (normalVec M p) (fderiv ℝ (normalVec M) p v) = 0 := by
        rw [real_inner_comm, inner_fderiv_normalVec M hpU, hess_ρ_normal_right M hpU]
      rw [h1, h2]
      simp [secondFF]
    linarith [hstep, hDh_d2]
  have hHg_tt : ∀ w v,
      fderiv ℝ (fderiv ℝ g) p (tanProj M p w) (tanProj M p v) =
        hessM M f p w v - normalDeriv M g p * secondFF M p w v := by
    intro w v
    have hfd_sub : fderiv ℝ h =ᶠ[nhds p] fun x => fderiv ℝ g x - fderiv ℝ f₀ x := by
      filter_upwards [M.hU_open.mem_nhds hpU] with x hx
      have hgx : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
      have hf₀x : DifferentiableAt ℝ f₀ x :=
        ((hf.of_le one_le_top_inf).contDiffAt (M.hU_open.mem_nhds hx)).differentiableAt (by simp)
      exact fderiv_fun_sub hgx hf₀x
    have hg2 : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg_at.fderiv_right one_add_one_le_two).differentiableAt (by simp)
    have hf₀2 : DifferentiableAt ℝ (fderiv ℝ f₀) p :=
      (hf₀_at.fderiv_right one_add_one_le_two).differentiableAt (by simp)
    have hH : fderiv ℝ (fderiv ℝ h) p = fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ f₀) p := by
      rw [hfd_sub.fderiv_eq, fderiv_fun_sub hg2 hf₀2]
    have hval := congrArg (fun L => L (tanProj M p w) (tanProj M p v)) hH
    simp only [FunLike.coe_sub, Pi.sub_apply] at hval
    have h1 := hHh_tt w v
    have h2 : fderiv ℝ (fderiv ℝ f₀) p (tanProj M p w) (tanProj M p v) = hessM M f p w v := rfl
    linarith
  have hu_c1 : ContDiffOn ℝ 1 (normalDeriv M g) M.U := by
    have hg' : ContDiffOn ℝ 1 (fderiv ℝ g) M.U :=
      hg.contDiffOn.fderiv_of_isOpen M.hU_open one_add_one_le_two
    have hν' : ContDiffOn ℝ 1 (normalVec M) M.U := (contDiffOn_normalVec M).of_le one_le_top_inf
    exact hg'.clm_apply hν'
  have hu_proj_c1 : ContDiffOn ℝ 1 (normalDeriv M g ∘ proj M) M.U :=
    hu_c1.comp ((contDiffOn_proj M).of_le one_le_top_inf) fun x hx => M.hM_sub_U (proj_mem M hx)
  have hHg_tn : ∀ v,
      fderiv ℝ (fderiv ℝ g) p (tanProj M p v) (normalVec M p) =
        inner ℝ (gradM M (normalDeriv M g) p + shapeOp M p (gradM M f p)) v := by
    intro v
    have hdu : DifferentiableAt ℝ (normalDeriv M g) p :=
      (hu_c1.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have hdπ : DifferentiableAt ℝ (proj M) p :=
      (contDiffAt_proj M hpU).differentiableAt (by simp)
    have hgrad_inner : inner ℝ (gradM M (normalDeriv M g) p) v =
        fderiv ℝ (normalDeriv M g) p (tanProj M p v) := by
      rw [gradM, inner_gradient_left,
        fderiv_comp p (by rw [proj_eq_self_of_mem M hp]; exact hdu) hdπ,
        proj_eq_self_of_mem M hp, ContinuousLinearMap.comp_apply, fderiv_proj_of_mem M hp]
    have hg2 : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg_at.fderiv_right one_add_one_le_two).differentiableAt (by simp)
    have hν1 : DifferentiableAt ℝ (normalVec M) p :=
      (contDiffAt_normalVec M hpU).differentiableAt (by simp)
    have hdu_eq : fderiv ℝ (normalDeriv M g) p (tanProj M p v) =
        fderiv ℝ (fderiv ℝ g) p (tanProj M p v) (normalVec M p) +
          fderiv ℝ g p (fderiv ℝ (normalVec M) p (tanProj M p v)) := by
      have hclm := hg2.hasFDerivAt.clm_apply hν1.hasFDerivAt
      change fderiv ℝ (fun x => fderiv ℝ g x (normalVec M x)) p (tanProj M p v) = _
      rw [hclm.fderiv]
      simp [ContinuousLinearMap.flip_apply, add_comm]
    have hsecond : fderiv ℝ g p (fderiv ℝ (normalVec M) p (tanProj M p v)) =
        -inner ℝ (shapeOp M p (gradM M f p)) v := by
      let w := fderiv ℝ (normalVec M) p (tanProj M p v)
      have hw_orth : inner ℝ (normalVec M p) w = 0 := by
        rw [real_inner_comm, inner_fderiv_normalVec M hpU, hess_ρ_normal_right M hpU]
      have hgw : fderiv ℝ g p w = fderiv ℝ f₀ p w := by
        have hdg : DifferentiableAt ℝ g p := hg_at.differentiableAt (by simp)
        have hdf₀ : DifferentiableAt ℝ f₀ p := hf₀_at.differentiableAt (by simp)
        have hsub : fderiv ℝ h p w = fderiv ℝ g p w - fderiv ℝ f₀ p w := by
          change fderiv ℝ (fun x => g x - f₀ x) p w = _
          rw [fderiv_fun_sub hdg hdf₀, FunLike.coe_sub, Pi.sub_apply]
        have h0 : fderiv ℝ h p w = 0 := by rw [hDh_eq w, hw_orth, mul_zero]
        linarith
      rw [hgw, ← inner_gradient_left]
      change inner ℝ (gradM M f p) (fderiv ℝ (normalVec M) p (tanProj M p v)) = _
      rw [real_inner_comm, inner_fderiv_normalVec M hpU, hess_ρ_symm M hpU,
        inner_shapeOp_eq_secondFF M hpU, secondFF, tanProj, map_sub, map_smul]
      simp only [smul_eq_mul, hess_ρ_normal_right M hpU, mul_zero, sub_zero, neg_neg]
    rw [inner_add_left, hgrad_inner, hdu_eq, hsecond]
    ring
  let B : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ :=
    { toFun := fun v => (fderiv ℝ (fderiv ℝ g) p v).toLinearMap
      map_add' := fun v₁ v₂ => by ext w; simp
      map_smul' := fun c v => by ext w; simp }
  have hB_symm : ∀ v w, B v w = B w v := fun v w =>
    (hg_at.isSymmSndFDerivAt (by simp)).eq v w
  have hz_orth : inner ℝ (normalVec M p)
      (gradM M (normalDeriv M g) p + shapeOp M p (gradM M f p)) = 0 := by
    rw [inner_add_right, inner_normalVec_gradM M (normalDeriv M g) hu_proj_c1 hp,
      inner_normalVec_shapeOp M hpU, add_zero]
  have hdecomp := frobSq_orthog_decomp B hB_symm (normalVec M p)
    (gradM M (normalDeriv M g) p + shapeOp M p (gradM M f p)) hν_norm hz_orth hHg_tn
  change hessFrobSq g p = _ at hdecomp
  rw [hdecomp]
  simp only [tangentialEnergyDensity, normalSecondDeriv, B, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_coe]
  have htt_sum : (∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ g) p (stdBasis n i - inner ℝ (normalVec M p) (stdBasis n i) •
          normalVec M p)
        (stdBasis n j - inner ℝ (normalVec M p) (stdBasis n j) • normalVec M p)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          normalDeriv M g p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (fderiv ℝ (fderiv ℝ g) p (tanProj M p (stdBasis n i))
      (tanProj M p (stdBasis n j))) ^ 2 = _
    rw [hHg_tt]
  rw [htt_sum]

/-! ### Section 4: Part 2 — Smooth cutoff extension realizing any `u ∈ C^∞(M)` with `∂_ν² g = 0` -/

private lemma exists_smooth_extension_of_normalDeriv {n : ℕ} (M : TubularHypersurface n)
    (f u : E n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ proj M) M.U) :
    ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ p ∈ M.M, g p = f p) ∧
      (∀ p ∈ M.M, normalDeriv M g p = u p) ∧
      (∀ p ∈ M.M, normalSecondDeriv M g p = 0) := by
  classical
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := M.δ / 4
      rOut := M.δ / 2
      rIn_pos := by linarith [M.hδ]
      rIn_lt_rOut := by linarith [M.hδ] }
  let f₀ : E n → ℝ := f ∘ proj M
  let u₀ : E n → ℝ := u ∘ proj M
  let gLocal : E n → ℝ := fun x => χ (M.ρ x) * (f₀ x + M.ρ x * u₀ x)
  let g : E n → ℝ := fun x => if x ∈ M.U then gLocal x else 0
  have hgLocal_smooth : ContDiffOn ℝ (⊤ : ℕ∞) gLocal M.U :=
    (χ.contDiff.comp_contDiffOn M.hρ_smooth).mul (hf.add (M.hρ_smooth.mul hu))
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ M.U
    · have hev : g =ᶠ[nhds x] gLocal := by
        filter_upwards [M.hU_open.mem_nhds hx] with y hy
        simp [g, hy]
      exact (hgLocal_smooth.contDiffAt (M.hU_open.mem_nhds hx)).congr_of_eventuallyEq hev
    · let K : Set (E n) := closure {y ∈ M.U | |M.ρ y| ≤ M.δ / 2}
      have hxK : x ∈ Kᶜ := fun hmem => hx (M.hTube_closed hmem)
      have hev : g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxK] with y hy
        by_cases hyU : y ∈ M.U
        · have hy_not : ¬(|M.ρ y| ≤ M.δ / 2) := fun hle =>
            hy (subset_closure ⟨hyU, hle⟩)
          have hdist : χ.rOut ≤ dist (M.ρ y) 0 := by
            rw [Real.dist_0_eq_abs]; exact le_of_lt (lt_of_not_ge hy_not)
          simp [g, gLocal, hyU, χ.zero_of_le_dist hdist]
        · simp [g, hyU]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hg_ev_lin : ∀ {p : E n}, p ∈ M.M →
      g =ᶠ[nhds p] fun x => f₀ x + M.ρ x * u₀ x := by
    intro p hp
    have hpU : p ∈ M.U := M.hM_sub_U hp
    have hρ_cont : ContinuousAt M.ρ p := (contDiffAt_ρ M hpU).continuousAt
    have hsmall : ∀ᶠ x in nhds p, |M.ρ x| < M.δ / 4 := by
      have hopen : IsOpen {t : ℝ | |t| < M.δ / 4} :=
        isOpen_lt continuous_abs continuous_const
      have h0 : M.ρ p ∈ {t : ℝ | |t| < M.δ / 4} := by
        simp [ρ_eq_zero_of_mem M hp]; linarith [M.hδ]
      exact hρ_cont.eventually (hopen.mem_nhds h0)
    filter_upwards [M.hU_open.mem_nhds hpU, hsmall] with x hxU hxabs
    have hmem : M.ρ x ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      simp [χ, Metric.mem_closedBall, le_of_lt hxabs]
    simp [g, gLocal, hxU, χ.one_of_mem_closedBall hmem]
  refine ⟨g, hg_smooth, ?_, ?_, ?_⟩
  · intro p hp
    have hev := (hg_ev_lin hp).self_of_nhds
    simp [hev, f₀, proj_eq_self_of_mem M hp, ρ_eq_zero_of_mem M hp]
  · intro p hp
    have hpU : p ∈ M.U := M.hM_sub_U hp
    have hDf₀_ν : fderiv ℝ f₀ p (normalVec M p) = 0 := by
      have h := inner_normalVec_gradM M f (hf.of_le one_le_top_inf) hp
      rw [real_inner_comm, gradM, inner_gradient_left] at h
      exact h
    have hdf₀ : DifferentiableAt ℝ f₀ p :=
      (hf.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have hdρ : DifferentiableAt ℝ M.ρ p := (contDiffAt_ρ M hpU).differentiableAt (by simp)
    have hdu₀ : DifferentiableAt ℝ u₀ p :=
      (hu.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have hfd : fderiv ℝ g p =
        fderiv ℝ f₀ p + (u₀ p • fderiv ℝ M.ρ p + M.ρ p • fderiv ℝ u₀ p) := by
      have hlin := (hdf₀.hasFDerivAt.add (hdρ.hasFDerivAt.mul hdu₀.hasFDerivAt)).fderiv
      rw [(hg_ev_lin hp).fderiv_eq]
      change fderiv ℝ (f₀ + M.ρ * u₀) p = _
      rw [hlin]
      ext v; simp; ring
    rw [normalDeriv, hfd]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hDf₀_ν, ρ_eq_zero_of_mem M hp, zero_mul, add_zero, zero_add,
      fderiv_ρ_eq_inner_normalVec, inner_normalVec_self M hpU, mul_one,
      u₀, Function.comp_apply, proj_eq_self_of_mem M hp]
  · intro p hp
    have hpU : p ∈ M.U := M.hM_sub_U hp
    have hfd_ev : fderiv ℝ g =ᶠ[nhds p]
        fun x => fderiv ℝ f₀ x + u₀ x • fderiv ℝ M.ρ x + M.ρ x • fderiv ℝ u₀ x := by
      filter_upwards [(hg_ev_lin hp).fderiv (𝕜 := ℝ), M.hU_open.mem_nhds hpU] with x hgx hxU
      have hdf₀ : DifferentiableAt ℝ f₀ x :=
        (hf.contDiffAt (M.hU_open.mem_nhds hxU)).differentiableAt (by simp)
      have hdρ : DifferentiableAt ℝ M.ρ x := (contDiffAt_ρ M hxU).differentiableAt (by simp)
      have hdu₀ : DifferentiableAt ℝ u₀ x :=
        (hu.contDiffAt (M.hU_open.mem_nhds hxU)).differentiableAt (by simp)
      have hlin := (hdf₀.hasFDerivAt.add (hdρ.hasFDerivAt.mul hdu₀.hasFDerivAt)).fderiv
      rw [hgx]
      change fderiv ℝ (f₀ + M.ρ * u₀) x = _
      rw [hlin]
      ext v; simp; ring
    have h1 : DifferentiableAt ℝ (fderiv ℝ f₀) p :=
      ((hf.fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
        (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fderiv ℝ M.ρ) p :=
      ((M.hρ_smooth.fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
        (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fderiv ℝ u₀) p :=
      ((hu.fderiv_of_isOpen M.hU_open top_add_one_le_top).contDiffAt
        (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have hdu₀ : DifferentiableAt ℝ u₀ p :=
      (hu.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
    have hdρ : DifferentiableAt ℝ M.ρ p := (contDiffAt_ρ M hpU).differentiableAt (by simp)
    have hDu₀_ν : fderiv ℝ u₀ p (normalVec M p) = 0 := by
      have h := inner_normalVec_gradM M u (hu.of_le one_le_top_inf) hp
      rw [real_inner_comm, gradM, inner_gradient_left] at h
      exact h
    have hfull := (h1.hasFDerivAt.add (hdu₀.hasFDerivAt.smul h2.hasFDerivAt)).add
      (hdρ.hasFDerivAt.smul h3.hasFDerivAt)
    rw [normalSecondDeriv, hfd_ev.fderiv_eq]
    change fderiv ℝ (fderiv ℝ f₀ + u₀ • fderiv ℝ M.ρ + M.ρ • fderiv ℝ u₀) p
      (normalVec M p) (normalVec M p) = 0
    rw [hfull.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, ρ_eq_zero_of_mem M hp, hDu₀_ν, hess_ρ_normal_right M hpU,
      mul_zero, zero_smul, zero_apply, add_zero]
    exact hess_comp_proj_normal_normal M f (hf.of_le two_le_top_inf) hp

private lemma tangentialEnergyDensity_congr_on_M {n : ℕ} (M : TubularHypersurface n)
    (f u₁ u₂ : E n → ℝ) (h : ∀ p ∈ M.M, u₁ p = u₂ p) {p : E n} (hp : p ∈ M.M) :
    tangentialEnergyDensity M f u₁ p = tangentialEnergyDensity M f u₂ p := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hcomp : u₁ ∘ proj M =ᶠ[nhds p] u₂ ∘ proj M := by
    filter_upwards [M.hU_open.mem_nhds hpU] with x hx
    exact h (proj M x) (proj_mem M hx)
  have hgrad : gradM M u₁ p = gradM M u₂ p := hcomp.gradient_eq
  simp [tangentialEnergyDensity, h p hp, hgrad]

/-! ### Section 5: Part 3 — Continuity, measurability, Euler-Lagrange, and closed-form minimum -/

private lemma tangentialEnergyDensity_nonneg {n : ℕ} (M : TubularHypersurface n)
    (f u : E n → ℝ) (p : E n) :
    0 ≤ tangentialEnergyDensity M f u p := by
  unfold tangentialEnergyDensity
  positivity

private lemma homogeneousEnergyDensity_nonneg {n : ℕ} (M : TubularHypersurface n)
    (v : E n → ℝ) (p : E n) :
    0 ≤ homogeneousEnergyDensity M v p := by
  unfold homogeneousEnergyDensity
  positivity

private lemma gradM_add {n : ℕ} (M : TubularHypersurface n) (u v : E n → ℝ)
    (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U) (hv : ContDiffOn ℝ 1 (v ∘ proj M) M.U)
    {p : E n} (hp : p ∈ M.M) :
    gradM M (fun x => u x + v x) p = gradM M u p + gradM M v p := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hdu : DifferentiableAt ℝ (u ∘ proj M) p :=
    (hu.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (v ∘ proj M) p :=
    (hv.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left, gradM, gradM, gradM, inner_gradient_left, inner_gradient_left,
    inner_gradient_left]
  change fderiv ℝ (fun x => (u ∘ proj M) x + (v ∘ proj M) x) p w = _
  rw [fderiv_fun_add hdu hdv, add_apply]

private lemma gradM_smul {n : ℕ} (M : TubularHypersurface n) (t : ℝ) (v : E n → ℝ)
    (hv : ContDiffOn ℝ 1 (v ∘ proj M) M.U) {p : E n} (hp : p ∈ M.M) :
    gradM M (fun x => t * v x) p = t • gradM M v p := by
  have hpU : p ∈ M.U := M.hM_sub_U hp
  have hdv : DifferentiableAt ℝ (v ∘ proj M) p :=
    (hv.contDiffAt (M.hU_open.mem_nhds hpU)).differentiableAt (by simp)
  apply ext_inner_right ℝ
  intro w
  rw [inner_smul_left, gradM, gradM, inner_gradient_left, inner_gradient_left]
  simp only [conj_trivial]
  change fderiv ℝ (fun x => t • (v ∘ proj M) x) p w = _
  rw [fderiv_fun_const_smul hdv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma tangentialEnergyDensity_perturb {n : ℕ} (M : TubularHypersurface n)
    (f u v : E n → ℝ) (t : ℝ)
    (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U) (hv : ContDiffOn ℝ 1 (v ∘ proj M) M.U)
    {p : E n} (hp : p ∈ M.M) :
    tangentialEnergyDensity M f (fun x => u x + t * v x) p =
      tangentialEnergyDensity M f u p +
        2 * t * eulerLagrangeIntegrand M f u v p +
        t ^ 2 * homogeneousEnergyDensity M v p := by
  have hgrad : gradM M (fun x => u x + t * v x) p = gradM M u p + t • gradM M v p := by
    have htv : ContDiffOn ℝ 1 ((fun x => t * v x) ∘ proj M) M.U := contDiffOn_const.mul hv
    rw [gradM_add M u (fun x => t * v x) hu htv hp, gradM_smul M t v hv hp]
  unfold tangentialEnergyDensity eulerLagrangeIntegrand homogeneousEnergyDensity
  rw [hgrad]
  have hnorm : ‖gradM M u p + t • gradM M v p + shapeOp M p (gradM M f p)‖ ^ 2 =
      ‖gradM M u p + shapeOp M p (gradM M f p)‖ ^ 2 +
        2 * t * inner ℝ (gradM M u p + shapeOp M p (gradM M f p)) (gradM M v p) +
        t ^ 2 * ‖gradM M v p‖ ^ 2 := by
    have heq : gradM M u p + t • gradM M v p + shapeOp M p (gradM M f p) =
        (gradM M u p + shapeOp M p (gradM M f p)) + t • gradM M v p := by abel
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          (u p + t * v p) * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) -
        2 * t * ((∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            secondFF M p (stdBasis n i) (stdBasis n j)) * v p) +
        t ^ 2 * ((∑ i : Fin n, ∑ j : Fin n,
          (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (v p) ^ 2) := by
    have hinner : ∀ i j,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          (u p + t * v p) * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2 =
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2 -
        2 * t * ((hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
          secondFF M p (stdBasis n i) (stdBasis n j) * v p) +
        t ^ 2 * ((secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2 * (v p) ^ 2) := by
      intro i j; ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hnorm, hsum]
  ring

private lemma abs_eulerLagrangeIntegrand_le {n : ℕ} (M : TubularHypersurface n)
    (f u v : E n → ℝ) (p : E n) :
    |eulerLagrangeIntegrand M f u v p| ≤
      tangentialEnergyDensity M f u p + homogeneousEnergyDensity M v p := by
  unfold eulerLagrangeIntegrand tangentialEnergyDensity homogeneousEnergyDensity
  have h1 : |2 * inner ℝ (gradM M u p + shapeOp M p (gradM M f p)) (gradM M v p)| ≤
      2 * ‖gradM M u p + shapeOp M p (gradM M f p)‖ ^ 2 + 2 * ‖gradM M v p‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs := abs_real_inner_le_norm (gradM M u p + shapeOp M p (gradM M f p)) (gradM M v p)
    nlinarith [sq_nonneg (‖gradM M u p + shapeOp M p (gradM M f p)‖ - ‖gradM M v p‖)]
  have h2 : |(∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
          secondFF M p (stdBasis n i) (stdBasis n j)) * v p| ≤
      (∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n,
        (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (v p) ^ 2 := by
    have hrew : (∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            secondFF M p (stdBasis n i) (stdBasis n j)) * v p =
        ∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            (secondFF M p (stdBasis n i) (stdBasis n j) * v p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    have hsum_abs : |∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            (secondFF M p (stdBasis n i) (stdBasis n j) * v p)| ≤
        ∑ i : Fin n, ∑ j : Fin n,
          |(hessM M f p (stdBasis n i) (stdBasis n j) -
            u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            (secondFF M p (stdBasis n i) (stdBasis n j) * v p)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    refine le_trans hsum_abs ?_
    have hrew2 : (∑ i : Fin n, ∑ j : Fin n,
          (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (v p) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (secondFF M p (stdBasis n i) (stdBasis n j) * v p) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpair : ∀ a b : ℝ, |a * b| ≤ a ^ 2 + b ^ 2 := fun a b => by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    exact hpair _ _
  have htri := abs_sub
    (2 * inner ℝ (gradM M u p + shapeOp M p (gradM M f p)) (gradM M v p))
    ((∑ i : Fin n, ∑ j : Fin n,
        (hessM M f p (stdBasis n i) (stdBasis n j) -
          u p * secondFF M p (stdBasis n i) (stdBasis n j)) *
          secondFF M p (stdBasis n i) (stdBasis n j)) * v p)
  linarith

private lemma homogeneousEnergyDensity_sub_le {n : ℕ} (M : TubularHypersurface n)
    (f u₁ u₂ : E n → ℝ)
    (hu₁ : ContDiffOn ℝ 1 (u₁ ∘ proj M) M.U) (hu₂ : ContDiffOn ℝ 1 (u₂ ∘ proj M) M.U)
    {p : E n} (hp : p ∈ M.M) :
    homogeneousEnergyDensity M (fun x => u₁ x - u₂ x) p ≤
      2 * (tangentialEnergyDensity M f u₁ p + tangentialEnergyDensity M f u₂ p) := by
  have hgrad : gradM M (fun x => u₁ x - u₂ x) p = gradM M u₁ p - gradM M u₂ p := by
    have hneg : ContDiffOn ℝ 1 ((fun x => (-1 : ℝ) * u₂ x) ∘ proj M) M.U :=
      contDiffOn_const.mul hu₂
    have heq : (fun x => u₁ x - u₂ x) = fun x => u₁ x + (-1 : ℝ) * u₂ x := by ext x; ring
    rw [heq, gradM_add M u₁ _ hu₁ hneg hp, gradM_smul M (-1) u₂ hu₂ hp]
    simp [sub_eq_add_neg]
  unfold homogeneousEnergyDensity tangentialEnergyDensity
  rw [hgrad]
  have hnorm : 2 * ‖gradM M u₁ p - gradM M u₂ p‖ ^ 2 ≤
      2 * (2 * ‖gradM M u₁ p + shapeOp M p (gradM M f p)‖ ^ 2 +
        2 * ‖gradM M u₂ p + shapeOp M p (gradM M f p)‖ ^ 2) := by
    have heq : gradM M u₁ p - gradM M u₂ p =
        (gradM M u₁ p + shapeOp M p (gradM M f p)) -
          (gradM M u₂ p + shapeOp M p (gradM M f p)) := by abel
    rw [heq]
    have htri := norm_sub_le
      (gradM M u₁ p + shapeOp M p (gradM M f p))
      (gradM M u₂ p + shapeOp M p (gradM M f p))
    have hnn : 0 ≤ ‖(gradM M u₁ p + shapeOp M p (gradM M f p)) -
        (gradM M u₂ p + shapeOp M p (gradM M f p))‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖gradM M u₁ p + shapeOp M p (gradM M f p)‖ -
      ‖gradM M u₂ p + shapeOp M p (gradM M f p)‖)]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
        (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (u₁ p - u₂ p) ^ 2 ≤
      2 * ((∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u₁ p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            u₂ p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2)) := by
    have hrew : (∑ i : Fin n, ∑ j : Fin n,
          (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (u₁ p - u₂ p) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((hessM M f p (stdBasis n i) (stdBasis n j) -
              u₂ p * secondFF M p (stdBasis n i) (stdBasis n j)) -
            (hessM M f p (stdBasis n i) (stdBasis n j) -
              u₁ p * secondFF M p (stdBasis n i) (stdBasis n j))) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg ((hessM M f p (stdBasis n i) (stdBasis n j) -
        u₂ p * secondFF M p (stdBasis n i) (stdBasis n j)) +
      (hessM M f p (stdBasis n i) (stdBasis n j) -
        u₁ p * secondFF M p (stdBasis n i) (stdBasis n j)))]
  linarith

private lemma continuousOn_hessM {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ 2 (f ∘ proj M) M.U) (v w : E n) :
    ContinuousOn (fun p => hessM M f p v w) M.U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ (f ∘ proj M)) M.U :=
    hf.fderiv_of_isOpen M.hU_open one_add_one_le_two
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ (f ∘ proj M))) M.U :=
    (h1.fderiv_of_isOpen M.hU_open zero_add_one_le_one).continuousOn
  have hν : ContinuousOn (normalVec M) M.U := (contDiffOn_normalVec M).continuousOn
  have hiv : ContinuousOn (fun p => inner ℝ (normalVec M p) v) M.U := hν.inner continuousOn_const
  have hiw : ContinuousOn (fun p => inner ℝ (normalVec M p) w) M.U := hν.inner continuousOn_const
  have hPv : ContinuousOn (fun p => tanProj M p v) M.U :=
    continuousOn_const.sub (hiv.smul hν)
  have hPw : ContinuousOn (fun p => tanProj M p w) M.U :=
    continuousOn_const.sub (hiw.smul hν)
  exact ((h2.clm_apply hPv).clm_apply hPw)

private lemma continuousOn_secondFF {n : ℕ} (M : TubularHypersurface n) (v w : E n) :
    ContinuousOn (fun p => secondFF M p v w) M.U := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ M.ρ) M.U :=
    M.hρ_smooth.fderiv_of_isOpen M.hU_open top_add_one_le_top
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ M.ρ)) M.U :=
    (h1.fderiv_of_isOpen M.hU_open top_add_one_le_top).continuousOn
  exact (((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).neg)

private lemma continuousOn_gradM {n : ℕ} (M : TubularHypersurface n) (u : E n → ℝ)
    (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U) :
    ContinuousOn (gradM M u) M.U := by
  have hf : ContinuousOn (fderiv ℝ (u ∘ proj M)) M.U :=
    (hu.fderiv_of_isOpen M.hU_open zero_add_one_le_one).continuousOn
  have hc : ContinuousOn
      ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap ∘ fderiv ℝ (u ∘ proj M)) M.U :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.continuous.comp_continuousOn hf
  refine hc.congr fun x _ => ?_
  simp [gradM, gradient]

private lemma continuousOn_shapeOp_gradM {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ 1 (f ∘ proj M) M.U) :
    ContinuousOn (fun p => shapeOp M p (gradM M f p)) M.U := by
  have hν' : ContinuousOn (fderiv ℝ (normalVec M)) M.U :=
    ((contDiffOn_normalVec M).fderiv_of_isOpen M.hU_open top_add_one_le_top).continuousOn
  have hν : ContinuousOn (normalVec M) M.U := (contDiffOn_normalVec M).continuousOn
  have hgf : ContinuousOn (gradM M f) M.U := continuousOn_gradM M f hf
  have hig : ContinuousOn (fun p => inner ℝ (normalVec M p) (gradM M f p)) M.U := hν.inner hgf
  have hP : ContinuousOn (fun p => tanProj M p (gradM M f p)) M.U :=
    hgf.sub (hig.smul hν)
  exact (hν'.clm_apply hP).neg

private lemma continuousOn_tangentialEnergyDensity {n : ℕ} (M : TubularHypersurface n)
    (f u : E n → ℝ)
    (hf : ContDiffOn ℝ 2 (f ∘ proj M) M.U) (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U) :
    ContinuousOn (tangentialEnergyDensity M f u) M.M := by
  have huM : ContinuousOn u M.M := by
    refine (hu.continuousOn.mono M.hM_sub_U).congr fun p hp => ?_
    simp [Function.comp_apply, proj_eq_self_of_mem M hp]
  unfold tangentialEnergyDensity
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((continuousOn_hessM M f hf _ _).mono M.hM_sub_U).sub
      (huM.mul ((continuousOn_secondFF M _ _).mono M.hM_sub_U))).pow 2
  · exact continuousOn_const.mul
      ((((continuousOn_gradM M u hu).mono M.hM_sub_U).add
        ((continuousOn_shapeOp_gradM M f (hf.of_le (by norm_num))).mono M.hM_sub_U)).norm.pow 2)

private lemma continuousOn_homogeneousEnergyDensity {n : ℕ} (M : TubularHypersurface n)
    (v : E n → ℝ) (hv : ContDiffOn ℝ 1 (v ∘ proj M) M.U) :
    ContinuousOn (homogeneousEnergyDensity M v) M.M := by
  have hvM : ContinuousOn v M.M := by
    refine (hv.continuousOn.mono M.hM_sub_U).congr fun p hp => ?_
    simp [Function.comp_apply, proj_eq_self_of_mem M hp]
  unfold homogeneousEnergyDensity
  refine ContinuousOn.add ?_ ?_
  · refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_secondFF M _ _).mono M.hM_sub_U).pow 2).mul (hvM.pow 2)
  · exact continuousOn_const.mul (((continuousOn_gradM M v hv).mono M.hM_sub_U).norm.pow 2)

private lemma continuousOn_eulerLagrangeIntegrand {n : ℕ} (M : TubularHypersurface n)
    (f u v : E n → ℝ)
    (hf : ContDiffOn ℝ 2 (f ∘ proj M) M.U)
    (hu : ContDiffOn ℝ 1 (u ∘ proj M) M.U)
    (hv : ContDiffOn ℝ 1 (v ∘ proj M) M.U) :
    ContinuousOn (eulerLagrangeIntegrand M f u v) M.M := by
  have huM : ContinuousOn u M.M := by
    refine (hu.continuousOn.mono M.hM_sub_U).congr fun p hp => ?_
    simp [Function.comp_apply, proj_eq_self_of_mem M hp]
  have hvM : ContinuousOn v M.M := by
    refine (hv.continuousOn.mono M.hM_sub_U).congr fun p hp => ?_
    simp [Function.comp_apply, proj_eq_self_of_mem M hp]
  unfold eulerLagrangeIntegrand
  refine ContinuousOn.sub ?_ ?_
  · exact continuousOn_const.mul
      ((((continuousOn_gradM M u hu).mono M.hM_sub_U).add
        ((continuousOn_shapeOp_gradM M f (hf.of_le (by norm_num))).mono M.hM_sub_U)).inner
        ((continuousOn_gradM M v hv).mono M.hM_sub_U))
  · refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).mul hvM
    exact (((continuousOn_hessM M f hf _ _).mono M.hM_sub_U).sub
      (huM.mul ((continuousOn_secondFF M _ _).mono M.hM_sub_U))).mul
      ((continuousOn_secondFF M _ _).mono M.hM_sub_U)

private lemma measurableSet_M {n : ℕ} (M : TubularHypersurface n) :
    MeasurableSet M.M := by
  have hopen_ne : IsOpen (M.U ∩ M.ρ ⁻¹' {t : ℝ | t ≠ 0}) :=
    M.hρ_smooth.continuousOn.isOpen_inter_preimage M.hU_open isOpen_ne
  have heq : M.M = M.U \ (M.U ∩ M.ρ ⁻¹' {t : ℝ | t ≠ 0}) := by
    rw [M.hM_eq]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [heq]
  exact M.hU_open.measurableSet.diff hopen_ne.measurableSet

private lemma measurable_on_M_of_continuousOn {n : ℕ} (M : TubularHypersurface n)
    {φ : E n → ℝ} (hφ : ContinuousOn φ M.M) (μ : Measure (E n)) :
    AEStronglyMeasurable φ (μ.restrict M.M) :=
  hφ.aestronglyMeasurable (measurableSet_M M)

private lemma integrableOn_of_lintegral_lt_top {n : ℕ} (M : TubularHypersurface n)
    {φ : E n → ℝ} (hφ_cont : ContinuousOn φ M.M) (hφ_nn : ∀ p ∈ M.M, 0 ≤ φ p)
    {μ : Measure (E n)} (hlt : ∫⁻ p in M.M, ENNReal.ofReal (φ p) ∂μ < ⊤) :
    IntegrableOn φ M.M μ := by
  refine ⟨measurable_on_M_of_continuousOn M hφ_cont μ, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ p in M.M, ‖φ p‖ₑ ∂μ) = ∫⁻ p in M.M, ENNReal.ofReal (φ p) ∂μ := by
    refine setLIntegral_congr_fun (measurableSet_M M) fun p hp => ?_
    rw [Real.enorm_eq_ofReal (hφ_nn p hp)]
  rw [heq]
  exact hlt

private lemma lintegral_ofReal_eq_ofReal_integral {n : ℕ} (M : TubularHypersurface n)
    {φ : E n → ℝ} (hφ_nn : ∀ p ∈ M.M, 0 ≤ φ p) {μ : Measure (E n)}
    (hφ_int : IntegrableOn φ M.M μ) :
    ∫⁻ p in M.M, ENNReal.ofReal (φ p) ∂μ = ENNReal.ofReal (∫ p in M.M, φ p ∂μ) := by
  symm
  refine ofReal_integral_eq_lintegral_ofReal hφ_int ?_
  filter_upwards [ae_restrict_mem (measurableSet_M M)] with p hp
  exact hφ_nn p hp

private lemma infHessEnergy_eq_infIntrinsicEnergy {n : ℕ} (M : TubularHypersurface n)
    (f : E n → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U) (μ : Measure (E n)) :
    infHessEnergy M f μ = infIntrinsicEnergy M f μ := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨g, hg_sm, hgf, hgu, hgw⟩ := exists_smooth_extension_of_normalDeriv M f u hf hu
    refine sInf_le ⟨g, hg_sm, hgf, ?_⟩
    refine setLIntegral_congr_fun (measurableSet_M M) fun p hp => ?_
    rw [pointwise_hessFrobSq_decomp M f hf g (hg_sm.of_le two_le_top_inf) hgf hp,
      hgw p hp, sq, mul_zero, add_zero,
      tangentialEnergyDensity_congr_on_M M f (normalDeriv M g) u hgu hp]
  · refine le_sInf ?_
    rintro _ ⟨g, hg_sm, hgf, rfl⟩
    have hu_c : ContDiffOn ℝ (⊤ : ℕ∞) (normalDeriv M g) M.U :=
      (hg_sm.contDiffOn.fderiv_of_isOpen M.hU_open top_add_one_le_top).clm_apply
        (contDiffOn_normalVec M)
    have hu_proj : ContDiffOn ℝ (⊤ : ℕ∞) (normalDeriv M g ∘ proj M) M.U :=
      hu_c.comp (contDiffOn_proj M) fun x hx => M.hM_sub_U (proj_mem M hx)
    refine le_trans (sInf_le ⟨normalDeriv M g, hu_proj, rfl⟩) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_M M)] with p hp
    rw [pointwise_hessFrobSq_decomp M f hf g (hg_sm.of_le two_le_top_inf) hgf hp]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

private lemma c2_lower_bound {n : ℕ} (M : TubularHypersurface n)
    (f : E n → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U) (μ : Measure (E n)) :
    sInf {v : ℝ≥0∞ | ∃ u : E n → ℝ, ContDiffOn ℝ 1 (u ∘ proj M) M.U ∧
        v = ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f u p) ∂μ} ≤
      sInf {v : ℝ≥0∞ | ∃ g : E n → ℝ, ContDiff ℝ 2 g ∧ (∀ p ∈ M.M, g p = f p) ∧
        v = ∫⁻ p in M.M, ENNReal.ofReal (hessFrobSq g p) ∂μ} := by
  refine le_sInf ?_
  rintro _ ⟨g, hg, hgf, rfl⟩
  have hu_c : ContDiffOn ℝ 1 (normalDeriv M g) M.U :=
    (hg.contDiffOn.fderiv_of_isOpen M.hU_open one_add_one_le_two).clm_apply
      ((contDiffOn_normalVec M).of_le one_le_top_inf)
  have hu_proj : ContDiffOn ℝ 1 (normalDeriv M g ∘ proj M) M.U :=
    hu_c.comp ((contDiffOn_proj M).of_le one_le_top_inf) fun x hx => M.hM_sub_U (proj_mem M hx)
  refine le_trans (sInf_le ⟨normalDeriv M g, hu_proj, rfl⟩) ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_M M)] with p hp
  rw [pointwise_hessFrobSq_decomp M f hf g hg hgf hp]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

private lemma integral_three_terms {n : ℕ} {s : Set (E n)} {μ : Measure (E n)}
    {φ ψ θ : E n → ℝ} (c₁ c₂ : ℝ)
    (hφ : IntegrableOn φ s μ) (hψ : IntegrableOn ψ s μ) (hθ : IntegrableOn θ s μ) :
    ∫ p in s, (φ p + c₁ * ψ p + c₂ * θ p) ∂μ =
      (∫ p in s, φ p ∂μ) + c₁ * (∫ p in s, ψ p ∂μ) + c₂ * (∫ p in s, θ p ∂μ) := by
  have h1 : IntegrableOn (fun p => φ p + c₁ * ψ p) s μ := hφ.add (hψ.const_mul c₁)
  have h2 : IntegrableOn (fun p => c₂ * θ p) s μ := hθ.const_mul c₂
  have h3 : IntegrableOn (fun p => c₁ * ψ p) s μ := hψ.const_mul c₁
  rw [integral_add h1 h2, integral_add hφ h3, integral_const_mul, integral_const_mul]

private lemma euler_lagrange_iff {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U) (μ : Measure (E n))
    (uStar : E n → ℝ) (huStar : ContDiffOn ℝ (⊤ : ℕ∞) (uStar ∘ proj M) M.U)
    (hE_int : IntegrableOn (tangentialEnergyDensity M f uStar) M.M μ) :
    (infHessEnergy M f μ =
        ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f uStar p) ∂μ) ↔
      (∀ v : E n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ proj M) M.U →
        IntegrableOn (homogeneousEnergyDensity M v) M.M μ →
        ∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ = 0) := by
  rw [infHessEnergy_eq_infIntrinsicEnergy M f hf μ]
  have hE_eq : ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f uStar p) ∂μ =
      ENNReal.ofReal (∫ p in M.M, tangentialEnergyDensity M f uStar p ∂μ) :=
    lintegral_ofReal_eq_ofReal_integral M (fun p _ => tangentialEnergyDensity_nonneg M f uStar p)
      hE_int
  constructor
  · intro hmin v hv hQ_int
    have hEL_int : IntegrableOn (eulerLagrangeIntegrand M f uStar v) M.M μ := by
      refine (hE_int.add hQ_int).mono'
        (measurable_on_M_of_continuousOn M
          (continuousOn_eulerLagrangeIntegrand M f uStar v (hf.of_le two_le_top_inf)
            (huStar.of_le one_le_top_inf) (hv.of_le one_le_top_inf)) μ) ?_
      filter_upwards [ae_restrict_mem (measurableSet_M M)] with p _
      rw [Real.norm_eq_abs]
      exact abs_eulerLagrangeIntegrand_le M f uStar v p
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ) +
        t ^ 2 * (∫ p in M.M, homogeneousEnergyDensity M v p ∂μ) := by
      intro t
      let ut : E n → ℝ := fun x => uStar x + t * v x
      have hut : ContDiffOn ℝ (⊤ : ℕ∞) (ut ∘ proj M) M.U :=
        huStar.add (contDiffOn_const.mul hv)
      have hut_int : IntegrableOn (tangentialEnergyDensity M f ut) M.M μ := by
        have hsum_int : IntegrableOn (fun p => tangentialEnergyDensity M f uStar p +
            2 * t * eulerLagrangeIntegrand M f uStar v p +
            t ^ 2 * homogeneousEnergyDensity M v p) M.M μ :=
          (hE_int.add (hEL_int.const_mul (2 * t))).add (hQ_int.const_mul (t ^ 2))
        refine hsum_int.congr_fun (fun p hp => ?_) (measurableSet_M M)
        exact (tangentialEnergyDensity_perturb M f uStar v t
          (huStar.of_le one_le_top_inf) (hv.of_le one_le_top_inf) hp).symm
      have hle_enn : ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f uStar p) ∂μ ≤
          ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f ut p) ∂μ := by
        rw [← hmin]
        exact sInf_le ⟨ut, hut, rfl⟩
      rw [hE_eq, lintegral_ofReal_eq_ofReal_integral M
        (fun p _ => tangentialEnergyDensity_nonneg M f ut p) hut_int] at hle_enn
      have hle : ∫ p in M.M, tangentialEnergyDensity M f uStar p ∂μ ≤
          ∫ p in M.M, tangentialEnergyDensity M f ut p ∂μ := by
        have hnn : 0 ≤ ∫ p in M.M, tangentialEnergyDensity M f ut p ∂μ :=
          setIntegral_nonneg (measurableSet_M M)
            (fun p _ => tangentialEnergyDensity_nonneg M f ut p)
        exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle_enn
      have hexp : ∫ p in M.M, tangentialEnergyDensity M f ut p ∂μ =
          (∫ p in M.M, tangentialEnergyDensity M f uStar p ∂μ) +
            2 * t * (∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ) +
            t ^ 2 * (∫ p in M.M, homogeneousEnergyDensity M v p ∂μ) := by
        have hcongr : ∫ p in M.M, tangentialEnergyDensity M f ut p ∂μ =
            ∫ p in M.M, (tangentialEnergyDensity M f uStar p +
              2 * t * eulerLagrangeIntegrand M f uStar v p +
              t ^ 2 * homogeneousEnergyDensity M v p) ∂μ :=
          setIntegral_congr_fun (measurableSet_M M) fun p hp =>
            tangentialEnergyDensity_perturb M f uStar v t
              (huStar.of_le one_le_top_inf) (hv.of_le one_le_top_inf) hp
        rw [hcongr, integral_three_terms (2 * t) (t ^ 2) hE_int hEL_int hQ_int]
      linarith
    set b := ∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ
    set a := ∫ p in M.M, homogeneousEnergyDensity M v p ∂μ
    have ha : 0 ≤ a := setIntegral_nonneg (measurableSet_M M)
      (fun p _ => homogeneousEnergyDensity_nonneg M v p)
    have ht := hquad (-b / (a + 1))
    have hpos : 0 < a + 1 := by linarith
    have hmul : 0 ≤ (a + 1) ^ 2 * (2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a) :=
      mul_nonneg (sq_nonneg _) ht
    have hsimp : (a + 1) ^ 2 * (2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a) =
        -(a + 2) * b ^ 2 := by
      field_simp [ne_of_gt hpos]; ring
    rw [hsimp] at hmul
    nlinarith [sq_nonneg b]
  · intro hEL
    refine le_antisymm (sInf_le ⟨uStar, huStar, rfl⟩) ?_
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases htop : ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f u p) ∂μ = ⊤
    · rw [htop]; exact le_top
    · have hu_int : IntegrableOn (tangentialEnergyDensity M f u) M.M μ :=
        integrableOn_of_lintegral_lt_top M
          (continuousOn_tangentialEnergyDensity M f u
            (hf.of_le two_le_top_inf) (hu.of_le one_le_top_inf))
          (fun p _ => tangentialEnergyDensity_nonneg M f u p) (lt_top_iff_ne_top.mpr htop)
      let v : E n → ℝ := fun x => u x - uStar x
      have hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ proj M) M.U := hu.sub huStar
      have hQ_int : IntegrableOn (homogeneousEnergyDensity M v) M.M μ := by
        refine ((hu_int.add hE_int).const_mul 2).mono'
          (measurable_on_M_of_continuousOn M
            (continuousOn_homogeneousEnergyDensity M v (hv.of_le one_le_top_inf)) μ) ?_
        filter_upwards [ae_restrict_mem (measurableSet_M M)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (homogeneousEnergyDensity_nonneg M v p)]
        exact homogeneousEnergyDensity_sub_le M f u uStar (hu.of_le one_le_top_inf)
          (huStar.of_le one_le_top_inf) hp
      have hEL_int : IntegrableOn (eulerLagrangeIntegrand M f uStar v) M.M μ := by
        refine (hE_int.add hQ_int).mono'
          (measurable_on_M_of_continuousOn M
            (continuousOn_eulerLagrangeIntegrand M f uStar v (hf.of_le two_le_top_inf)
              (huStar.of_le one_le_top_inf) (hv.of_le one_le_top_inf)) μ) ?_
        filter_upwards [ae_restrict_mem (measurableSet_M M)] with p _
        rw [Real.norm_eq_abs]
        exact abs_eulerLagrangeIntegrand_le M f uStar v p
      have hu_eq : u = fun x => uStar x + 1 * v x := by ext x; simp [v]
      have hexp : ∫ p in M.M, tangentialEnergyDensity M f u p ∂μ =
          (∫ p in M.M, tangentialEnergyDensity M f uStar p ∂μ) +
            2 * 1 * (∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ) +
            (1 : ℝ) ^ 2 * (∫ p in M.M, homogeneousEnergyDensity M v p ∂μ) := by
        have hcongr : ∫ p in M.M, tangentialEnergyDensity M f u p ∂μ =
            ∫ p in M.M, (tangentialEnergyDensity M f uStar p +
              2 * 1 * eulerLagrangeIntegrand M f uStar v p +
              (1 : ℝ) ^ 2 * homogeneousEnergyDensity M v p) ∂μ := by
          refine setIntegral_congr_fun (measurableSet_M M) fun p hp => ?_
          conv_lhs => rw [hu_eq]
          exact tangentialEnergyDensity_perturb M f uStar v 1
            (huStar.of_le one_le_top_inf) (hv.of_le one_le_top_inf) hp
        rw [hcongr, integral_three_terms (2 * 1) ((1 : ℝ) ^ 2) hE_int hEL_int hQ_int]
      rw [hEL v hv hQ_int] at hexp
      have hQ_nn : 0 ≤ ∫ p in M.M, homogeneousEnergyDensity M v p ∂μ :=
        setIntegral_nonneg (measurableSet_M M) (fun p _ => homogeneousEnergyDensity_nonneg M v p)
      rw [hE_eq, lintegral_ofReal_eq_ofReal_integral M
        (fun p _ => tangentialEnergyDensity_nonneg M f u p) hu_int]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma minimum_closed_form {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U) (μ : Measure (E n))
    (uStar : E n → ℝ) (huStar : ContDiffOn ℝ (⊤ : ℕ∞) (uStar ∘ proj M) M.U)
    (hE_int : IntegrableOn (tangentialEnergyDensity M f uStar) M.M μ)
    (hQ_int : IntegrableOn (homogeneousEnergyDensity M uStar) M.M μ)
    (hEL : ∀ v : E n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ proj M) M.U →
      IntegrableOn (homogeneousEnergyDensity M v) M.M μ →
      ∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ = 0) :
    infHessEnergy M f μ =
      ENNReal.ofReal (∫ p in M.M, minimumEnergyDensity M f uStar p ∂μ) := by
  have hmin := (euler_lagrange_iff M f hf μ uStar huStar hE_int).mpr hEL
  rw [hmin, lintegral_ofReal_eq_ofReal_integral M
    (fun p _ => tangentialEnergyDensity_nonneg M f uStar p) hE_int]
  have hEL_int : IntegrableOn (eulerLagrangeIntegrand M f uStar uStar) M.M μ := by
    refine (hE_int.add hQ_int).mono'
      (measurable_on_M_of_continuousOn M
        (continuousOn_eulerLagrangeIntegrand M f uStar uStar (hf.of_le two_le_top_inf)
          (huStar.of_le one_le_top_inf) (huStar.of_le one_le_top_inf)) μ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_M M)] with p _
    rw [Real.norm_eq_abs]
    exact abs_eulerLagrangeIntegrand_le M f uStar uStar p
  have hpt : ∀ p, minimumEnergyDensity M f uStar p =
      tangentialEnergyDensity M f uStar p - eulerLagrangeIntegrand M f uStar uStar p := by
    intro p
    unfold minimumEnergyDensity tangentialEnergyDensity eulerLagrangeIntegrand
    have hnorm : ‖gradM M uStar p + shapeOp M p (gradM M f p)‖ ^ 2 =
        ‖gradM M uStar p‖ ^ 2 + 2 * inner ℝ (gradM M uStar p) (shapeOp M p (gradM M f p)) +
          ‖shapeOp M p (gradM M f p)‖ ^ 2 := norm_add_sq_real _ _
    have hinn : inner ℝ (gradM M uStar p + shapeOp M p (gradM M f p)) (gradM M uStar p) =
        ‖gradM M uStar p‖ ^ 2 + inner ℝ (shapeOp M p (gradM M f p)) (gradM M uStar p) := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ (gradM M uStar p) (shapeOp M p (gradM M f p)) =
        inner ℝ (shapeOp M p (gradM M f p)) (gradM M uStar p) := real_inner_comm _ _
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            uStar p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n,
          (hessM M f p (stdBasis n i) (stdBasis n j) -
            uStar p * secondFF M p (stdBasis n i) (stdBasis n j)) *
            secondFF M p (stdBasis n i) (stdBasis n j)) * uStar p =
        (∑ i : Fin n, ∑ j : Fin n, (hessM M f p (stdBasis n i) (stdBasis n j)) ^ 2) -
          uStar p * (∑ i : Fin n, ∑ j : Fin n,
            hessM M f p (stdBasis n i) (stdBasis n j) *
              secondFF M p (stdBasis n i) (stdBasis n j)) := by
      have hrew : (∑ i : Fin n, ∑ j : Fin n,
            (hessM M f p (stdBasis n i) (stdBasis n j) -
              uStar p * secondFF M p (stdBasis n i) (stdBasis n j)) *
              secondFF M p (stdBasis n i) (stdBasis n j)) * uStar p =
          ∑ i : Fin n, ∑ j : Fin n,
            (hessM M f p (stdBasis n i) (stdBasis n j) -
              uStar p * secondFF M p (stdBasis n i) (stdBasis n j)) *
              secondFF M p (stdBasis n i) (stdBasis n j) * uStar p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
      rw [hrew, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hnorm, hinn, hcomm]
    linarith
  have hint_eq : ∫ p in M.M, minimumEnergyDensity M f uStar p ∂μ =
      (∫ p in M.M, tangentialEnergyDensity M f uStar p ∂μ) -
        (∫ p in M.M, eulerLagrangeIntegrand M f uStar uStar p ∂μ) := by
    rw [← integral_sub hE_int hEL_int]
    exact setIntegral_congr_fun (measurableSet_M M) fun p _ => hpt p
  rw [hint_eq, hEL uStar huStar hQ_int, sub_zero]


end OMA.Proof_mo_484449

theorem OMA.solution : type_of% @OMA.S_mo_484449.main := by
  intro n M f hf
  refine ⟨?_, ?_, ?_⟩
  · intro g hg hgf p hp
    exact OMA.Proof_mo_484449.pointwise_hessFrobSq_decomp M f hf g hg hgf hp
  · intro μ
    exact ⟨OMA.Proof_mo_484449.infHessEnergy_eq_infIntrinsicEnergy M f hf μ,
      OMA.Proof_mo_484449.c2_lower_bound M f hf μ⟩
  · intro μ uStar huStar hE_int
    refine ⟨OMA.Proof_mo_484449.euler_lagrange_iff M f hf μ uStar huStar hE_int, ?_⟩
    intro hQ_int hEL
    exact OMA.Proof_mo_484449.minimum_closed_form M f hf μ uStar huStar hE_int hQ_int hEL
