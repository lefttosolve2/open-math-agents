import OMAStatements.S_mo_258002
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace OMA.P_mo_258002

open OMA.S_mo_258002
open scoped NumberField nonZeroDivisors RealInnerProductSpace

section Part1General

private lemma parallelepiped_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι → E) :
    IsCompact (OMA.S_mo_258002.parallelepiped b) := by
  have hS : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcont : Continuous (fun c : ι → ℝ => ∑ i : ι, c i • b i) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
  have heq : OMA.S_mo_258002.parallelepiped b = (fun c : ι → ℝ => ∑ i : ι, c i • b i) ''
      Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, fun i _ => hc i, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, fun i => hc i (Set.mem_univ i), rfl⟩
  rw [heq]
  exact hS.image hcont

private lemma parallelepiped_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι → E) :
    Bornology.IsBounded (OMA.S_mo_258002.parallelepiped b) :=
  (parallelepiped_isCompact b).isBounded

private lemma sign_vec_norm_le_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι → E) (ε : ι → Bool) :
    ‖∑ i : ι, (if ε i then (1 : ℝ) else (-1 : ℝ)) • b i‖ ≤ Metric.diam (OMA.S_mo_258002.parallelepiped b) := by
  let x : E := ∑ i : ι, (if ε i then (1 : ℝ) else (0 : ℝ)) • b i
  let y : E := ∑ i : ι, (if ε i then (0 : ℝ) else (1 : ℝ)) • b i
  have hx : x ∈ OMA.S_mo_258002.parallelepiped b := by
    refine ⟨fun i => if ε i then 1 else 0, fun i => ?_, rfl⟩
    dsimp only; cases ε i <;> norm_num
  have hy : y ∈ OMA.S_mo_258002.parallelepiped b := by
    refine ⟨fun i => if ε i then 0 else 1, fun i => ?_, rfl⟩
    dsimp only; cases ε i <;> norm_num
  have hdiff : x - y = ∑ i : ι, (if ε i then (1 : ℝ) else (-1 : ℝ)) • b i := by
    dsimp [x, y]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sub_smul]
    cases ε i <;> simp
  rw [← hdiff, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (parallelepiped_isBounded b) hx hy

private lemma sum_sign_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    ∑ ε : ι → Bool,
      (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε k => if k = i then !ε i else ε k
      invFun := fun ε k => if k = i then !ε i else ε k
      left_inv := fun ε => by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ε => by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have hneg : ∑ ε : ι → Bool,
      (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) =
    -(∑ ε : ι → Bool,
      (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) := by
    conv_lhs =>
      rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    have hji : j ≠ i := hij.symm
    dsimp [flip]
    simp only [↓reduceIte, hji]
    cases ε i <;> cases ε j <;> norm_num
  linarith

private lemma sum_norm_sq_le_diam_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → E) :
    ∑ i : ι, ‖b i‖ ^ 2 ≤ (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by
  let s : (ι → Bool) → ι → ℝ := fun ε i => if ε i then 1 else -1
  have havg : ∑ ε : ι → Bool, ‖∑ i : ι, s ε i • b i‖ ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ i : ι, ‖b i‖ ^ 2 := by
    have hexp : ∀ ε : ι → Bool,
        ‖∑ i : ι, s ε i • b i‖ ^ 2 =
          ∑ i : ι, ∑ j : ι, (s ε i * s ε j) * ⟪b i, b j⟫ := by
      intro ε
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hstep : ∀ i : ι,
        ∑ ε : ι → Bool, ∑ j : ι, (s ε i * s ε j) * ⟪b i, b j⟫ =
          (2 : ℝ) ^ Fintype.card ι * ‖b i‖ ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : ι,
          ∑ ε : ι → Bool, (s ε i * s ε j) * ⟪b i, b j⟫ =
            if j = i then (2 : ℝ) ^ Fintype.card ι * ‖b i‖ ^ 2 else 0 := by
        intro j
        rw [← Finset.sum_mul]
        by_cases hji : j = i
        · subst hji
          have h1 : ∀ ε : ι → Bool, s ε j * s ε j = 1 := fun ε => by
            dsimp [s]; cases ε j <;> norm_num
          simp_rw [h1]
          simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
            real_inner_self_eq_norm_sq]
        · have hij : i ≠ j := Ne.symm hji
          rw [if_neg hji, sum_sign_mul_eq_zero hij, zero_mul]
      simp_rw [hterm]
      simp
    simp_rw [hstep]
    rw [← Finset.mul_sum]
  have hle : ∑ ε : ι → Bool, ‖∑ i : ι, s ε i • b i‖ ^ 2 ≤
      (2 : ℝ) ^ Fintype.card ι * (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by
    calc ∑ ε : ι → Bool, ‖∑ i : ι, s ε i • b i‖ ^ 2
        ≤ ∑ _ε : ι → Bool, (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by
          refine Finset.sum_le_sum (fun ε _ => ?_)
          have h0 : 0 ≤ ‖∑ i : ι, s ε i • b i‖ := norm_nonneg _
          exact pow_le_pow_left₀ h0 (sign_vec_norm_le_diam b ε) 2
      _ = (2 : ℝ) ^ Fintype.card ι * (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by
          simp [Fintype.card_bool]
  rw [havg] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  exact le_of_mul_le_mul_left hle hpos

private lemma abs_det_orthonormal_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e1 e2 : OrthonormalBasis ι ℝ E) :
    |e1.toBasis.det e2.toBasis| = 1 := by
  let M : Matrix ι ι ℝ := e1.toBasis.toMatrix e2.toBasis
  have hMTM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcoeff : ∀ k l : ι, M k l = ⟪e1 k, e2 l⟫ := fun k l => by
      dsimp [M]
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        e1.repr_apply_apply]
    simp_rw [Matrix.transpose_apply, hcoeff]
    have hpar := e1.sum_inner_mul_inner (e2 i) (e2 j)
    have hsymm : ∑ k : ι, ⟪e1 k, e2 i⟫ * ⟪e1 k, e2 j⟫ = ⟪e2 i, e2 j⟫ := by
      rw [← hpar]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [real_inner_comm (e2 i) (e1 k)]
    rw [hsymm]
    by_cases hij : i = j
    · subst hij; simp [e2.orthonormal.1]
    · simp [hij, e2.orthonormal.2 hij]
  have hdet2 : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.det * M.det := sq _
      _ = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hMTM, Matrix.det_one]
  have habs2 : |M.det| ^ 2 = 1 := by rw [sq_abs, hdet2]
  have hnn : 0 ≤ |M.det| := abs_nonneg _
  change |M.det| = 1
  nlinarith [sq_nonneg (|M.det| - 1)]

private lemma hadamard_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) (b : Module.Basis ι ℝ E) :
    |e.toBasis.det b| ≤ ∏ i : ι, ‖b i‖ := by
  let n : ℕ := Fintype.card ι
  let σ : ι ≃ Fin n := Fintype.equivFin ι
  let e' : OrthonormalBasis (Fin n) ℝ E := e.reindex σ
  let b' : Module.Basis (Fin n) ℝ E := b.reindex σ
  have hdet_eq : |e.toBasis.det b| = |e'.toBasis.det b'| := by
    dsimp [e', b']
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hM : (e.reindex σ).toBasis.toMatrix (b.reindex σ) =
        Matrix.reindex σ σ (e.toBasis.toMatrix b) := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
        Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_reindex]
      simp
    rw [hM, Matrix.det_reindex_self]
  have hprod_eq : ∏ i : ι, ‖b i‖ = ∏ j : Fin n, ‖b' j‖ := by
    dsimp [b']
    rw [← Equiv.prod_comp σ.symm]
    simp
  rw [hdet_eq, hprod_eq]
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e'.toBasis
  have hrank : Module.finrank ℝ E = Fintype.card (Fin n) :=
    Module.finrank_eq_card_basis e'.toBasis
  let g : OrthonormalBasis (Fin n) ℝ E :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hrank b'
  have hdet_g : |e'.toBasis.det b'| = |g.toBasis.det b'| := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hmul : e'.toBasis.toMatrix b' =
        (e'.toBasis.toMatrix g.toBasis) * (g.toBasis.toMatrix b') := by
      rw [Module.Basis.toMatrix_mul_toMatrix]
    rw [hmul, Matrix.det_mul, abs_mul]
    have h1 : |e'.toBasis.det g.toBasis| = 1 := abs_det_orthonormal_eq_one e' g
    rw [Module.Basis.det_apply] at h1
    rw [h1, one_mul]
  rw [hdet_g, Module.Basis.det_apply]
  have htri : (g.toBasis.toMatrix b').BlockTriangular id := by
    intro i j hij
    dsimp [id] at hij
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      g.repr_apply_apply]
    have hzero := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hrank b' hij
    simpa [g] using hzero
  rw [Matrix.det_of_isUpperTriangular htri, Finset.abs_prod]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    g.repr_apply_apply]
  calc |⟪g i, b' i⟫| ≤ ‖g i‖ * ‖b' i‖ := abs_real_inner_le_norm (g i) (b' i)
    _ = ‖b' i‖ := by rw [g.orthonormal.1 i, one_mul]

private lemma basisDefect_ge_sqrt_div_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℝ E) (b : Module.Basis ι ℝ E) :
    Real.sqrt (Fintype.card ι) / 2 ≤ basisDefect e b := by
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_ne : e.toBasis.det b ≠ 0 := by
    intro h0
    have hunit : IsUnit (e.toBasis.det b) := by
      rw [← Module.Basis.is_basis_iff_det]
      exact ⟨b.linearIndependent, b.span_eq⟩
    exact hunit.ne_zero h0
  have hdet_pos : 0 < |e.toBasis.det b| := abs_pos.mpr hdet_ne
  have hhad : |e.toBasis.det b| ≤ ∏ i : ι, ‖b i‖ := hadamard_ineq e b
  have hamgm : (∏ i : ι, (‖b i‖ ^ 2) ^ ((1 : ℝ) / n)) ≤
      ∑ i : ι, ((1 : ℝ) / n) * (‖b i‖ ^ 2) := by
    refine Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (1 : ℝ) / n) (fun i => ‖b i‖ ^ 2) ?_ ?_ ?_
    · intro i _; positivity
    · simp [n, hn_pos.ne']
    · intro i _; positivity
  have hprod_rpow : ∏ i : ι, (‖b i‖ ^ 2) ^ ((1 : ℝ) / n) =
      (∏ i : ι, ‖b i‖) ^ ((2 : ℝ) / n) := by
    have h1 : ∏ i : ι, (‖b i‖ ^ 2) ^ ((1 : ℝ) / n) = (∏ i : ι, ‖b i‖ ^ 2) ^ ((1 : ℝ) / n) :=
      Real.finsetProd_rpow Finset.univ (fun i => ‖b i‖ ^ 2) (fun i _ => sq_nonneg _) _
    rw [h1, Finset.prod_pow, ← Real.rpow_natCast (∏ i : ι, ‖b i‖) 2,
      ← Real.rpow_mul (Finset.prod_nonneg (fun i _ => norm_nonneg _))]
    ring_nf
  have hdet_rpow : |e.toBasis.det b| ^ ((2 : ℝ) / n) ≤
      (∏ i : ι, ‖b i‖) ^ ((2 : ℝ) / n) :=
    Real.rpow_le_rpow hdet_pos.le hhad (by positivity)
  have hsum_diam : ∑ i : ι, ((1 : ℝ) / n) * (‖b i‖ ^ 2) ≤
      (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 / n := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (sum_norm_sq_le_diam_sq b) hn_pos.le
  have hsq_le : (n : ℝ) * |e.toBasis.det b| ^ ((2 : ℝ) / n) ≤
      (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by
    have h1 : |e.toBasis.det b| ^ ((2 : ℝ) / n) ≤
        (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 / n :=
      le_trans hdet_rpow (le_trans (hprod_rpow ▸ hamgm) hsum_diam)
    rwa [le_div_iff₀ hn_pos, mul_comm] at h1
  have hpow2 : (Real.sqrt n * |e.toBasis.det b| ^ ((1 : ℝ) / n)) ^ 2 =
      (n : ℝ) * |e.toBasis.det b| ^ ((2 : ℝ) / n) := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hdet_pos.le]
    ring_nf
  have hdiam_ge : Real.sqrt n * |e.toBasis.det b| ^ ((1 : ℝ) / n) ≤
      Metric.diam (OMA.S_mo_258002.parallelepiped b) := by
    have h0 : 0 ≤ Metric.diam (OMA.S_mo_258002.parallelepiped b) := Metric.diam_nonneg
    have hsq' : (Real.sqrt n * |e.toBasis.det b| ^ ((1 : ℝ) / n)) ^ 2 ≤
        (Metric.diam (OMA.S_mo_258002.parallelepiped b)) ^ 2 := by rwa [hpow2]
    nlinarith [sq_nonneg (Metric.diam (OMA.S_mo_258002.parallelepiped b) -
      Real.sqrt n * |e.toBasis.det b| ^ ((1 : ℝ) / n)),
      Real.sqrt_nonneg n, Real.rpow_nonneg hdet_pos.le ((1 : ℝ) / n)]
  dsimp [basisDefect]
  have hden_pos : 0 < 2 * |e.toBasis.det b| ^ ((1 : ℝ) / n) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  linarith

private lemma basisDefect_unitsSMul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℝ E) (b : Module.Basis ι ℝ E) {c : ℝ} (hc : 0 < c) :
    basisDefect e (b.unitsSMul (fun _ => Units.mk0 c hc.ne')) = basisDefect e b := by
  let b' := b.unitsSMul (fun _ => Units.mk0 c hc.ne')
  have hP : OMA.S_mo_258002.parallelepiped b' = (c • ·) '' OMA.S_mo_258002.parallelepiped b := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨∑ i, a i • b i, ⟨a, ha, rfl⟩, ?_⟩
      dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [b', Module.Basis.unitsSMul_apply, smul_smul, mul_comm]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [b', Module.Basis.unitsSMul_apply, smul_smul, mul_comm]
  have hdiam : Metric.diam (OMA.S_mo_258002.parallelepiped b') = c * Metric.diam (OMA.S_mo_258002.parallelepiped b) := by
    rw [hP]
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_smul₀, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem (parallelepiped_isBounded b) hx hy) hc.le
    · have hne : (OMA.S_mo_258002.parallelepiped b).Nonempty := ⟨0, ⟨fun _ => 0, fun _ => by norm_num, by simp⟩⟩
      have hdiv : Metric.diam (OMA.S_mo_258002.parallelepiped b) ≤
          Metric.diam ((c • ·) '' OMA.S_mo_258002.parallelepiped b) / c := by
        refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hc.le) ?_
        intro x hx y hy
        rw [le_div_iff₀ hc, mul_comm]
        have hdist : c * dist x y = dist (c • x) (c • y) := by
          rw [dist_smul₀, Real.norm_of_nonneg hc.le]
        rw [hdist]
        exact Metric.dist_le_diam_of_mem
          (by rw [← hP]; exact parallelepiped_isBounded b')
          (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
      rwa [le_div_iff₀ hc, mul_comm] at hdiv
  have hdet : |e.toBasis.det b'| = c ^ Fintype.card ι * |e.toBasis.det b| := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hM : e.toBasis.toMatrix b' = c • e.toBasis.toMatrix b := by
      ext i j
      simp [b', Module.Basis.toMatrix_apply, Module.Basis.unitsSMul_apply, map_smul]
    rw [hM, Matrix.det_smul, abs_mul, abs_pow, abs_of_pos hc]
  dsimp [basisDefect]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [hdiam, hdet, Real.mul_rpow (by positivity) (abs_nonneg _),
    ← Real.rpow_natCast c, ← Real.rpow_mul hc.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hc0 : c ≠ 0 := hc.ne'
  ring_nf
  field_simp [hc0]

private lemma basisDefect_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℝ E) :
    basisDefect e e.toBasis = Real.sqrt (Fintype.card ι) / 2 := by
  apply le_antisymm
  · dsimp [basisDefect]
    have hdet : e.toBasis.det e = 1 := by simpa using e.toBasis.det_self
    rw [hdet, abs_one, Real.one_rpow, mul_one]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    rintro x ⟨a, ha, rfl⟩ y ⟨c, hc, rfl⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    have hdiff : ∑ i : ι, (a i • e i - c i • e i) =
        ∑ i : ι, (a i - c i) • e i :=
      Finset.sum_congr rfl (fun i _ => by rw [← sub_smul])
    rw [hdiff]
    have hsq : ‖∑ i : ι, (a i - c i) • e i‖ ^ 2 ≤ Fintype.card ι := by
      rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
      have hinner : ∀ i : ι, ⟪e i, ∑ j : ι, (a j - c j) • e j⟫ = a i - c i := by
        intro i
        rw [inner_sum]
        have hterm : ∀ j : ι, ⟪e i, (a j - c j) • e j⟫ = if j = i then a i - c i else 0 := by
          intro j
          rw [real_inner_smul_right]
          by_cases hji : j = i
          · subst hji; simp [e.orthonormal.1]
          · have hij : i ≠ j := Ne.symm hji
            simp [hji, e.orthonormal.2 hij]
        simp_rw [hterm]
        simp
      have hsq_eq : ∑ i : ι, ⟪∑ j : ι, (a j - c j) • e j, e i⟫ * ⟪e i, ∑ j : ι, (a j - c j) • e j⟫ =
          ∑ i : ι, (a i - c i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h1 : ⟪∑ j : ι, (a j - c j) • e j, e i⟫ = a i - c i := by
          rw [real_inner_comm]; exact hinner i
        rw [h1, hinner i, sq]
      rw [hsq_eq]
      calc ∑ i : ι, (a i - c i) ^ 2
          ≤ ∑ _i : ι, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have h1 : |a i - c i| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(ha i).1, (ha i).2, (hc i).1, (hc i).2]
            nlinarith [sq_abs (a i - c i), abs_nonneg (a i - c i)]
        _ = Fintype.card ι := by simp
    have h0 : 0 ≤ ‖∑ i : ι, (a i - c i) • e i‖ := norm_nonneg _
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hsq
  · exact basisDefect_ge_sqrt_div_two e e.toBasis

private lemma part1_universal (n : ℕ) (hn : 0 < n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      Real.sqrt n / 2 ≤ basisDefect e b) ∧
    (∀ (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ) (hc : 0 < c),
      basisDefect e (b.unitsSMul (fun _ => Units.mk0 c hc.ne')) = basisDefect e b) ∧
    basisDefect e e.toBasis = Real.sqrt n / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun b => ?_, fun b c hc => ?_, ?_⟩
  · simpa [Fintype.card_fin] using basisDefect_ge_sqrt_div_two (EuclideanSpace.basisFun (Fin n) ℝ) b
  · exact basisDefect_unitsSMul (EuclideanSpace.basisFun (Fin n) ℝ) b hc
  · simpa [Fintype.card_fin] using basisDefect_self (EuclideanSpace.basisFun (Fin n) ℝ)

end Part1General

section Part2Gauss2D

private lemma exists_shortest_nonzero_2d
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ z0 : Fin 2 → ℤ, z0 ≠ 0 ∧
      ∀ z : Fin 2 → ℤ, z ≠ 0 →
        ‖∑ i : Fin 2, (z0 i : ℝ) • b i‖ ≤ ‖∑ i : Fin 2, (z i : ℝ) • b i‖ := by
  let f : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  let C : ℝ := ‖f.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [norm_nonneg f.toContinuousLinearMap]
  have hC : ∀ x, ‖f x‖ ≤ C * ‖x‖ := fun x => le_trans (f.toContinuousLinearMap.le_opNorm x) (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg x))
  let R : ℝ := C * ‖b 0‖ + 1
  let N : ℤ := ⌈R⌉
  let box : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-N) N)
  let S : Finset (Fin 2 → ℤ) := box.filter (fun z => z ≠ 0)
  have h10_mem : (![1, 0] : Fin 2 → ℤ) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), by decide⟩
    rw [Finset.mem_Icc]
    have hN : (1 : ℤ) ≤ N := by
      have hR : (1 : ℝ) ≤ R := by dsimp [R]; nlinarith [norm_nonneg (b 0)]
      exact Int.le_ceil_iff.mpr (by norm_num; linarith)
    fin_cases i <;> simp <;> omega
  have hS_ne : S.Nonempty := ⟨![1, 0], h10_mem⟩
  obtain ⟨z0, hz0_mem, hz0_min⟩ :=
    S.exists_min_image (fun z => ‖∑ i : Fin 2, (z i : ℝ) • b i‖) hS_ne
  refine ⟨z0, (Finset.mem_filter.mp hz0_mem).2, fun z hz => ?_⟩
  by_cases hle : ‖∑ i : Fin 2, (z i : ℝ) • b i‖ ≤ ‖b 0‖
  · have hz_in_S : z ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hz⟩
      rw [Finset.mem_Icc]
      have hfi : f (∑ j : Fin 2, (z j : ℝ) • b j) i = (z i : ℝ) := by
        change (b.repr (∑ j : Fin 2, (z j : ℝ) • b j)) i = (z i : ℝ)
        rw [map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have habs : |(z i : ℝ)| ≤ C * ‖∑ j : Fin 2, (z j : ℝ) • b j‖ := by
        calc |(z i : ℝ)| = ‖f (∑ j : Fin 2, (z j : ℝ) • b j) i‖ := by rw [hfi, Real.norm_eq_abs]
          _ ≤ ‖f (∑ j : Fin 2, (z j : ℝ) • b j)‖ := norm_le_pi_norm _ i
          _ ≤ C * ‖∑ j : Fin 2, (z j : ℝ) • b j‖ := hC _
      have habsR : |(z i : ℝ)| ≤ R := by
        dsimp [R]
        nlinarith
      have hceil : |(z i : ℝ)| ≤ (N : ℝ) := le_trans habsR (Int.le_ceil R)
      rw [abs_le] at hceil
      exact ⟨by exact_mod_cast hceil.1, by exact_mod_cast hceil.2⟩
    exact hz0_min z hz_in_S
  · have hb0_eq : ‖∑ i : Fin 2, ((![1, 0] : Fin 2 → ℤ) i : ℝ) • b i‖ = ‖b 0‖ := by
      simp [Fin.sum_univ_two]
    have h0 : ‖∑ i : Fin 2, (z0 i : ℝ) • b i‖ ≤ ‖b 0‖ := by
      rw [← hb0_eq]
      exact hz0_min ![1, 0] h10_mem
    linarith

private lemma lagrange_det_2d (u v : EuclideanSpace ℝ (Fin 2)) :
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v]) ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  have hM : ∀ (i j : Fin 2),
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix ![u, v] i j =
        (![u, v] j).ofLp i := fun i j => by
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    simp [EuclideanSpace.basisFun_repr]
  simp_rw [hM, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

private lemma gauss_reduced_defect_le
    (b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ)
    (hb'0 : b' 0 = u) (hb'1 : b' 1 = v)
    (hdet_eq : |(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det b'| = Δ)
    (hΔ_pos : 0 < Δ) (hu_pos : 0 < ‖u‖) (huv_le : ‖u‖ ≤ ‖v‖)
    (hinner_bound : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) :
    basisDefect (EuclideanSpace.basisFun (Fin 2) ℝ) b' ≤ Real.sqrt Δ / ‖b' 0‖ := by
  have hΔ_sq : Δ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have hb'_eq : (b' : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ![u, v] := by
      funext i; fin_cases i
      · exact hb'0
      · exact hb'1
    rw [← hdet_eq, sq_abs, hb'_eq]
    exact lagrange_det_2d u v
  have hΔ_lower : (3 / 4 : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2) ≤ Δ ^ 2 := by
    have h1 : ⟪u, v⟫ ^ 2 ≤ (1 / 4 : ℝ) * ‖u‖ ^ 4 := by
      have h2 : (2 * |⟪u, v⟫|) ^ 2 ≤ (‖u‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinner_bound 2
      have h3 : (2 * |⟪u, v⟫|) ^ 2 = 4 * ⟪u, v⟫ ^ 2 := by rw [mul_pow, sq_abs]; ring
      nlinarith
    have h2 : ‖u‖ ^ 4 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hu_pos.le huv_le 2
      nlinarith [sq_nonneg ‖u‖]
    linarith
  have hdiam_le : Metric.diam (OMA.S_mo_258002.parallelepiped b') ≤ Real.sqrt 3 * ‖v‖ := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro x ⟨a, ha, rfl⟩ y ⟨c, hc, rfl⟩
    rw [dist_eq_norm]
    have hdiff : (∑ i : Fin 2, a i • b' i) - (∑ i : Fin 2, c i • b' i) =
        (a 0 - c 0) • u + (a 1 - c 1) • v := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hb'0, hb'1]
      module
    rw [hdiff]
    set α : ℝ := a 0 - c 0
    set β : ℝ := a 1 - c 1
    have hα : |α| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(ha 0).1, (ha 0).2, (hc 0).1, (hc 0).2]
    have hβ : |β| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(ha 1).1, (ha 1).2, (hc 1).1, (hc 1).2]
    have hα2 : α ^ 2 ≤ 1 := by nlinarith [sq_abs α, abs_nonneg α]
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β]
    have hαβ : |α * β| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg β]
    have hsq_norm : ‖α • u + β • v‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      have hcross : α * (β * ⟪u, v⟫) ≤ |⟪u, v⟫| := by
        calc α * (β * ⟪u, v⟫) = (α * β) * ⟪u, v⟫ := by ring
          _ ≤ |(α * β) * ⟪u, v⟫| := le_abs_self _
          _ = |α * β| * |⟪u, v⟫| := abs_mul _ _
          _ ≤ 1 * |⟪u, v⟫| := mul_le_mul_of_nonneg_right hαβ (abs_nonneg _)
          _ = |⟪u, v⟫| := one_mul _
      have hu2_le_v2 : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hu_pos.le huv_le 2
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    have h0 : 0 ≤ ‖α • u + β • v‖ := norm_nonneg _
    have hrhs : (Real.sqrt 3 * ‖v‖) ^ 2 = 3 * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ Real.sqrt 3 * ‖v‖ := mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg v)
    nlinarith [sq_nonneg (Real.sqrt 3 * ‖v‖ - ‖α • u + β • v‖)]
  dsimp [basisDefect]
  rw [Fintype.card_fin, hdet_eq, hb'0]
  have hpow_sqrt : Δ ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt Δ := by
    rw [Nat.cast_ofNat, Real.sqrt_eq_rpow]
  rw [hpow_sqrt]
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  rw [div_le_div_iff₀ (by positivity) hu_pos]
  have hprod_le : Real.sqrt 3 * ‖v‖ * ‖u‖ ≤ 2 * Δ := by
    have hsq : (Real.sqrt 3 * ‖v‖ * ‖u‖) ^ 2 ≤ (2 * Δ) ^ 2 := by
      have hL : (Real.sqrt 3 * ‖v‖ * ‖u‖) ^ 2 = 3 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hL]; nlinarith
    nlinarith [sq_nonneg (2 * Δ - Real.sqrt 3 * ‖v‖ * ‖u‖), Real.sqrt_nonneg 3,
      norm_nonneg v, hu_pos]
  calc Metric.diam (OMA.S_mo_258002.parallelepiped b') * ‖u‖
      ≤ (Real.sqrt 3 * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right hdiam_le hu_pos.le
    _ ≤ 2 * Δ := hprod_le
    _ = Real.sqrt Δ * (2 * Real.sqrt Δ) := by
        have := Real.mul_self_sqrt hΔ_pos.le
        linarith

private lemma gauss_reduced_basis_2d
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b)
    let Δ : ℝ := |e.toBasis.det b|
    ∃ b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b') = L ∧
      (∀ x ∈ L, x ≠ 0 → ‖b' 0‖ ≤ ‖x‖) ∧
      basisDefect e b' ≤ Real.sqrt Δ / ‖b' 0‖ := by
  intro e L Δ
  have hmemL_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ L ↔ ∃ z : Fin 2 → ℤ, x = ∑ i : Fin 2, (z i : ℝ) • b i := by
    intro x
    constructor
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨z, rfl⟩
      exact ⟨z, Finset.sum_congr rfl (fun i _ => (Int.cast_smul_eq_zsmul ℝ (z i) (b i)).symm)⟩
    · rintro ⟨z, rfl⟩
      refine Submodule.sum_mem L (fun i _ => ?_)
      rw [Int.cast_smul_eq_zsmul ℝ (z i) (b i)]
      exact Submodule.smul_mem L (z i) (Submodule.subset_span ⟨i, rfl⟩)
  have hbasis_part :
      ∃ b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        Submodule.span ℤ (Set.range b') = L ∧
        (∀ x ∈ L, x ≠ 0 → ‖b' 0‖ ≤ ‖x‖) ∧
        basisDefect e b' ≤ Real.sqrt Δ / ‖b' 0‖ := by
    obtain ⟨z0, hz0_ne, hz0_min⟩ := exists_shortest_nonzero_2d b
    let u : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 2, (z0 i : ℝ) • b i
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (z0 i : ℝ)) hu0
      apply hz0_ne
      funext i
      exact Int.cast_eq_zero.mp (hlin i)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hgcd_one : Int.gcd (z0 0) (z0 1) = 1 := by
      set d : ℕ := Int.gcd (z0 0) (z0 1)
      have hd_ne : d ≠ 0 := by
        intro hd0
        rw [Int.gcd_eq_zero_iff] at hd0
        apply hz0_ne
        funext i
        fin_cases i
        · exact hd0.1
        · exact hd0.2
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
      by_contra hd_not1
      have hd_ge2 : 2 ≤ d := by omega
      have hd0 : (d : ℤ) ∣ z0 0 := Int.gcd_dvd_left (z0 0) (z0 1)
      have hd1 : (d : ℤ) ∣ z0 1 := Int.gcd_dvd_right (z0 0) (z0 1)
      rcases hd0 with ⟨q0, hq0⟩
      rcases hd1 with ⟨q1, hq1⟩
      let q : Fin 2 → ℤ := ![q0, q1]
      have hq_ne : q ≠ 0 := by
        intro hq_zero
        apply hz0_ne
        funext i
        fin_cases i
        · have : q 0 = 0 := congrFun hq_zero 0
          simp [q] at this
          change z0 0 = 0
          rw [hq0, this, mul_zero]
        · have : q 1 = 0 := congrFun hq_zero 1
          simp [q] at this
          change z0 1 = 0
          rw [hq1, this, mul_zero]
      have hq_vec : ∑ i : Fin 2, (q i : ℝ) • b i = ((d : ℝ)⁻¹) • u := by
        dsimp [u, q]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, hq0, hq1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast,
          smul_add, smul_smul]
        have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
        simp [inv_mul_cancel_left₀ hd_real]
      have hle := hz0_min q hq_ne
      rw [hq_vec, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      have hd_real_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hlt : (d : ℝ)⁻¹ * ‖u‖ < ‖u‖ := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hbez : (Int.gcd (z0 0) (z0 1) : ℤ) = z0 0 * Int.gcdA (z0 0) (z0 1) +
        z0 1 * Int.gcdB (z0 0) (z0 1) := Int.gcd_eq_gcd_ab (z0 0) (z0 1)
    rw [hgcd_one, Nat.cast_one] at hbez
    let r0 : ℤ := -Int.gcdB (z0 0) (z0 1)
    let s0 : ℤ := Int.gcdA (z0 0) (z0 1)
    have hdet0 : z0 0 * s0 - z0 1 * r0 = 1 := by
      dsimp [r0, s0]; linarith
    let v0 : EuclideanSpace ℝ (Fin 2) := (r0 : ℝ) • b 0 + (s0 : ℝ) • b 1
    let m : ℤ := round (⟪u, v0⟫ / ‖u‖ ^ 2)
    let v : EuclideanSpace ℝ (Fin 2) := v0 - (m : ℝ) • u
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![z0 0, r0 - m * z0 0; z0 1, s0 - m * z0 1]
    have hdetA : A.det = 1 := by
      dsimp [A]
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    let AR : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.castRingHom ℝ)
    have hdetAR : AR.det = 1 := by
      have h1 : AR = (Int.castRingHom ℝ).mapMatrix A := rfl
      rw [h1, ← RingHom.map_det, hdetA, map_one]
    let Ainv : Matrix (Fin 2) (Fin 2) ℤ := !![s0 - m * z0 1, -(r0 - m * z0 0); -z0 1, z0 0]
    have hAAinv : A * Ainv = 1 := by
      ext j k; dsimp [A, Ainv]
      fin_cases j <;> fin_cases k <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; linarith)
    have hAinvA : Ainv * A = 1 := by
      ext j k; dsimp [A, Ainv]
      fin_cases j <;> fin_cases k <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; linarith)
    let ARinv : Matrix (Fin 2) (Fin 2) ℝ := Ainv.map (Int.castRingHom ℝ)
    have hAR_mul : AR * ARinv = 1 := by
      change (Int.castRingHom ℝ).mapMatrix A * (Int.castRingHom ℝ).mapMatrix Ainv = 1
      rw [← map_mul, hAAinv, map_one]
    have hARinv_mul : ARinv * AR = 1 := by
      change (Int.castRingHom ℝ).mapMatrix Ainv * (Int.castRingHom ℝ).mapMatrix A = 1
      rw [← map_mul, hAinvA, map_one]
    let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap (Matrix.toLin b b AR) (Matrix.toLin b b ARinv)
        (by rw [← Matrix.toLin_mul, hAR_mul, Matrix.toLin_one])
        (by rw [← Matrix.toLin_mul, hARinv_mul, Matrix.toLin_one])
    let b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b.map T
    have hb'0 : b' 0 = u := by
      dsimp [b', T, u, AR, A]
      rw [Matrix.toLin_apply, Module.Basis.repr_self]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finsupp.single_apply]
    have hb'1 : b' 1 = v := by
      dsimp [b', T, v, v0, u, AR, A]
      rw [Matrix.toLin_apply, Module.Basis.repr_self]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finsupp.single_apply,
        Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul,
        Fin.isValue, one_ne_zero, ite_true, ite_false,
        mul_one, mul_zero, zero_add, sub_smul, smul_add, smul_smul]
      module
    have hspan : Submodule.span ℤ (Set.range b') = L := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        change b' i ∈ L
        rw [hmemL_iff]
        fin_cases i
        · exact ⟨z0, hb'0⟩
        · refine ⟨![r0 - m * z0 0, s0 - m * z0 1], ?_⟩
          change b' 1 = _
          rw [hb'1]
          dsimp [v, v0, u]
          simp [Fin.sum_univ_two, sub_smul, smul_add, smul_smul]
          abel
      · rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩

        have hbx : b i = (Ainv 0 i : ℤ) • b' 0 + (Ainv 1 i : ℤ) • b' 1 := by
          rw [hb'0, hb'1, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
          dsimp [v, v0, u, Ainv]
          fin_cases i <;> simp [Fin.sum_univ_two]
          · have h00 : ((s0 - m * z0 1 : ℤ) : ℝ) * (z0 0 : ℝ) +
                ((-z0 1 : ℤ) : ℝ) * ((r0 - m * z0 0 : ℤ) : ℝ) = 1 := by
              exact_mod_cast (show (s0 - m * z0 1) * z0 0 + (-z0 1) * (r0 - m * z0 0) = 1 by linarith)
            have h01 : ((s0 - m * z0 1 : ℤ) : ℝ) * (z0 1 : ℝ) +
                ((-z0 1 : ℤ) : ℝ) * ((s0 - m * z0 1 : ℤ) : ℝ) = 0 := by
              exact_mod_cast (show (s0 - m * z0 1) * z0 1 + (-z0 1) * (s0 - m * z0 1) = 0 by ring)
            calc b 0 = (1 : ℝ) • b 0 + (0 : ℝ) • b 1 := by simp
              _ = (((s0 - m * z0 1 : ℤ) : ℝ) * (z0 0 : ℝ) +
                    ((-z0 1 : ℤ) : ℝ) * ((r0 - m * z0 0 : ℤ) : ℝ)) • b 0 +
                  (((s0 - m * z0 1 : ℤ) : ℝ) * (z0 1 : ℝ) +
                    ((-z0 1 : ℤ) : ℝ) * ((s0 - m * z0 1 : ℤ) : ℝ)) • b 1 := by rw [h00, h01]
              _ = _ := by
                simp only [add_smul, smul_smul]
                module
          · have h10 : ((-(r0 - m * z0 0) : ℤ) : ℝ) * (z0 0 : ℝ) +
                ((z0 0 : ℤ) : ℝ) * ((r0 - m * z0 0 : ℤ) : ℝ) = 0 := by
              exact_mod_cast (show -(r0 - m * z0 0) * z0 0 + z0 0 * (r0 - m * z0 0) = 0 by ring)
            have h11 : ((-(r0 - m * z0 0) : ℤ) : ℝ) * (z0 1 : ℝ) +
                ((z0 0 : ℤ) : ℝ) * ((s0 - m * z0 1 : ℤ) : ℝ) = 1 := by
              exact_mod_cast (show -(r0 - m * z0 0) * z0 1 + z0 0 * (s0 - m * z0 1) = 1 by linarith)
            calc b 1 = (0 : ℝ) • b 0 + (1 : ℝ) • b 1 := by simp
              _ = (((-(r0 - m * z0 0) : ℤ) : ℝ) * (z0 0 : ℝ) +
                    ((z0 0 : ℤ) : ℝ) * ((r0 - m * z0 0 : ℤ) : ℝ)) • b 0 +
                  (((-(r0 - m * z0 0) : ℤ) : ℝ) * (z0 1 : ℝ) +
                    ((z0 0 : ℤ) : ℝ) * ((s0 - m * z0 1 : ℤ) : ℝ)) • b 1 := by rw [h10, h11]
              _ = _ := by
                simp only [add_smul, smul_smul]
                module
        rw [hbx]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hmin_b' : ∀ x ∈ L, x ≠ 0 → ‖b' 0‖ ≤ ‖x‖ := by
      intro x hx hxne
      rw [hb'0]
      rcases (hmemL_iff x).mp hx with ⟨z, rfl⟩
      have hz_ne : z ≠ 0 := by
        intro hz0; apply hxne; simp [hz0]
      exact hz0_min z hz_ne
    have hdet_eq : |e.toBasis.det b'| = Δ := by
      dsimp [Δ]
      rw [Module.Basis.det_apply, Module.Basis.det_apply]
      have hM : e.toBasis.toMatrix b' = e.toBasis.toMatrix b * AR := by
        have h1 : b.toMatrix b' = AR := by
          ext i j
          rw [Module.Basis.toMatrix_apply]
          fin_cases j
          · change (b.repr (b' 0)) i = AR i 0
            rw [hb'0]
            dsimp [u, AR, A]
            rw [Fin.sum_univ_two, map_add, map_smul, map_smul,
              Module.Basis.repr_self, Module.Basis.repr_self]
            fin_cases i <;> simp
          · change (b.repr (b' 1)) i = AR i 1
            rw [hb'1]
            dsimp [v, v0, u, AR, A]
            rw [Fin.sum_univ_two, map_sub, map_add, map_smul, map_smul, map_smul, map_add,
              map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
            fin_cases i <;> simp
        rw [← h1, Module.Basis.toMatrix_mul_toMatrix]
      rw [hM, Matrix.det_mul, hdetAR, mul_one]
    have hΔ_pos : 0 < Δ := by
      dsimp [Δ]
      refine abs_pos.mpr ?_
      intro h0
      have hunit : IsUnit (e.toBasis.det b) := by
        rw [← Module.Basis.is_basis_iff_det]
        exact ⟨b.linearIndependent, b.span_eq⟩
      exact hunit.ne_zero h0
    have huv_le : ‖u‖ ≤ ‖v‖ := by
      have hvL : v ∈ L := by
        rw [← hspan, ← hb'1]
        exact Submodule.subset_span ⟨1, rfl⟩
      have hv_ne : v ≠ 0 := by
        rw [← hb'1]
        exact b'.ne_zero 1
      simpa [hb'0] using hmin_b' v hvL hv_ne
    have hinner_bound : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2 := by
      have hround : |⟪u, v0⟫ / ‖u‖ ^ 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have huv_eq : ⟪u, v⟫ = (⟪u, v0⟫ / ‖u‖ ^ 2 - (m : ℝ)) * ‖u‖ ^ 2 := by
        dsimp [v]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
        field_simp [hu2]
      rw [huv_eq, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
      nlinarith [sq_nonneg ‖u‖]
    have hdefect_le : basisDefect e b' ≤ Real.sqrt Δ / ‖b' 0‖ :=
      gauss_reduced_defect_le b' u v Δ hb'0 hb'1 hdet_eq hΔ_pos hu_pos huv_le hinner_bound
    exact ⟨b', hspan, hmin_b', hdefect_le⟩
  exact hbasis_part

private lemma part2_gauss_2d
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b)
    let Δ : ℝ := |e.toBasis.det b|
    (∃ b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b') = L ∧
      (∀ x ∈ L, x ≠ 0 → ‖b' 0‖ ≤ ‖x‖) ∧
      basisDefect e b' ≤ Real.sqrt Δ / ‖b' 0‖) ∧
    (∀ m : ℝ, 0 < m → (∀ x ∈ L, x ≠ 0 → m ≤ ‖x‖) →
      latticeDefect e L ≤ Real.sqrt Δ / m) := by
  intro e L Δ
  have hbasis_part := gauss_reduced_basis_2d b
  refine ⟨hbasis_part, fun m hm hmin => ?_⟩
  rcases hbasis_part with ⟨b', hspan, _, hdef⟩
  have hbdd : BddBelow {r : ℝ | ∃ b₁ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b₁) = L ∧ r = basisDefect e b₁} := by
    refine ⟨Real.sqrt 2 / 2, ?_⟩
    rintro r ⟨b₁, _, rfl⟩
    simpa [Fintype.card_fin] using basisDefect_ge_sqrt_div_two e b₁
  have hmem : basisDefect e b' ∈ {r : ℝ | ∃ b₁ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b₁) = L ∧ r = basisDefect e b₁} :=
    ⟨b', hspan, rfl⟩
  have hle1 : latticeDefect e L ≤ basisDefect e b' := csInf_le hbdd hmem
  have hb'0_L : b' 0 ∈ L := by
    change b' 0 ∈ Submodule.span ℤ (Set.range b)
    rw [← hspan]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hm_le : m ≤ ‖b' 0‖ := hmin (b' 0) hb'0_L (b'.ne_zero 0)
  have hle2 : Real.sqrt Δ / ‖b' 0‖ ≤ Real.sqrt Δ / m :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm hm_le
  exact le_trans hle1 (le_trans hdef hle2)

end Part2Gauss2D

section Part3NumberField

private lemma absNorm_le_abs_norm_of_mem {K : Type} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K} (hx : x ∈ (I : Set K)) (hxne : x ≠ 0) :
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      |(Algebra.norm ℚ x : ℝ)| := by
  have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ I.1 := by
    rw [FractionalIdeal.spanSingleton_le_iff_mem]
    exact hx
  let J : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹).1
  have hJ_le_one : J ≤ 1 := by
    dsimp [J]
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹).1
        ≤ I.1 * (I⁻¹).1 := mul_le_mul_of_nonneg_right hspan_le (bot_le : 0 ≤ (I⁻¹).1)
      _ = 1 := by exact_mod_cast Units.mul_inv I
  have hJ_ne : J ≠ 0 := by
    dsimp [J]
    exact mul_ne_zero (mt FractionalIdeal.spanSingleton_eq_zero_iff.mp hxne) (Units.ne_zero I⁻¹)
  let I0 : Ideal (𝓞 K) :=
    (J : Submodule (𝓞 K) K).comap (Algebra.linearMap (𝓞 K) K)
  have hI0_coe : (I0 : FractionalIdeal (𝓞 K)⁰ K) = J := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hy
      have hy1 : y ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := hJ_le_one hy
      rw [FractionalIdeal.mem_one_iff] at hy1
      rcases hy1 with ⟨a, rfl⟩
      exact ⟨a, hy, rfl⟩
  have hI0_ne : I0 ≠ ⊥ := by
    intro hbot
    apply hJ_ne
    rw [← hI0_coe, hbot]
    exact FractionalIdeal.coeIdeal_bot
  have h1_le_I0 : (1 : ℚ) ≤ FractionalIdeal.absNorm J := by
    rw [← hI0_coe, FractionalIdeal.coeIdeal_absNorm]
    have hnat : 1 ≤ Ideal.absNorm I0 :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI0_ne)
    exact_mod_cast hnat
  have hmul_norm : FractionalIdeal.absNorm J *
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) =
      |(Algebra.norm ℚ x)| := by
    dsimp [J]
    rw [← map_mul, mul_assoc, show (I⁻¹).1 * I.1 = 1 from by exact_mod_cast Units.inv_mul I,
      mul_one, FractionalIdeal.absNorm_span_singleton]
  have hI_nonneg : (0 : ℚ) ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.absNorm_nonneg I.1
  have hq_le : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≤ |(Algebra.norm ℚ x)| := by
    rw [← hmul_norm]
    exact le_mul_of_one_le_left hI_nonneg h1_le_I0
  have hreal : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ≤
      ((|(Algebra.norm ℚ x)| : ℚ) : ℝ) := by exact_mod_cast hq_le
  simpa [Rat.cast_abs] using hreal

open Classical in
private lemma euc_norm_sq_mixedEmbedding {K : Type} [Field K] [NumberField K] (x : K) :
    ‖(NumberField.mixedEmbedding.euclidean.toMixed K).symm (NumberField.mixedEmbedding K x)‖ ^ 2 =
      ∑ w : {w : NumberField.InfinitePlace K // w.IsReal},
        (NumberField.mixedEmbedding.normAtPlace w.1 (NumberField.mixedEmbedding K x)) ^ 2 +
      ∑ w : {w : NumberField.InfinitePlace K // w.IsComplex},
        (NumberField.mixedEmbedding.normAtPlace w.1 (NumberField.mixedEmbedding K x)) ^ 2 := by
  classical
  let y := (NumberField.mixedEmbedding.euclidean.toMixed K).symm (NumberField.mixedEmbedding K x)
  have hsq : ‖y‖ ^ 2 = ‖y.ofLp.1‖ ^ 2 + ‖y.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [hsq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  congr 1
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    have hy1 : y.ofLp.1.ofLp w = (NumberField.mixedEmbedding K x).1 w := rfl
    rw [hy1, NumberField.mixedEmbedding.normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    have hy2 : y.ofLp.2.ofLp w = (NumberField.mixedEmbedding K x).2 w := rfl
    rw [hy2, NumberField.mixedEmbedding.normAtPlace_apply_of_isComplex w.2]

open Classical in
private lemma euc_norm_ge_amgm {K : Type} [Field K] [NumberField K] (x : K) :
    let n : ℕ := Module.finrank ℚ K
    Real.sqrt n * ((2 : ℝ)⁻¹) ^ ((NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / n) *
      |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / n) ≤
      ‖(NumberField.mixedEmbedding.euclidean.toMixed K).symm (NumberField.mixedEmbedding K x)‖ := by
  classical
  intro n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  let y := (NumberField.mixedEmbedding.euclidean.toMixed K).symm (NumberField.mixedEmbedding K x)
  let r1 := NumberField.InfinitePlace.nrRealPlaces K
  let r2 := NumberField.InfinitePlace.nrComplexPlaces K
  let wt : NumberField.InfinitePlace K → ℝ := fun w => (w.mult : ℝ) / n
  let zv : NumberField.InfinitePlace K → ℝ := fun w =>
    (NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x)) ^ 2 / (w.mult : ℝ)
  have hmult_pos : ∀ w : NumberField.InfinitePlace K, (0 : ℝ) < (w.mult : ℝ) := fun w =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero NumberField.InfinitePlace.mult_ne_zero)
  have hwt_nonneg : ∀ w ∈ (Finset.univ : Finset (NumberField.InfinitePlace K)), 0 ≤ wt w := by
    intro w _; dsimp [wt]; positivity
  have hzv_nonneg : ∀ w ∈ (Finset.univ : Finset (NumberField.InfinitePlace K)), 0 ≤ zv w := by
    intro w _; dsimp [zv]; exact div_nonneg (sq_nonneg _) (hmult_pos w).le
  have hwt_sum : ∑ w : NumberField.InfinitePlace K, wt w = 1 := by
    dsimp [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    exact div_self hn_pos.ne'
  have hsum_norm : ∑ w : NumberField.InfinitePlace K,
      (NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x)) ^ 2 = ‖y‖ ^ 2 := by
    rw [euc_norm_sq_mixedEmbedding x]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : NumberField.InfinitePlace K => w.IsReal)]
    congr 1
    · refine Finset.sum_subtype (Finset.univ.filter (fun w : NumberField.InfinitePlace K => w.IsReal))
        (fun w => by simp)
        (fun w => (NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x)) ^ 2)
    · refine Finset.sum_subtype (Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal))
        (fun w => by simp [NumberField.InfinitePlace.not_isReal_iff_isComplex])
        (fun w => (NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x)) ^ 2)
  have ham : ∑ w : NumberField.InfinitePlace K, wt w * zv w = ‖y‖ ^ 2 / n := by
    have hterm : ∀ w : NumberField.InfinitePlace K,
        wt w * zv w = (NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x)) ^ 2 / n := by
      intro w
      dsimp [wt, zv]
      have hm : (w.mult : ℝ) ≠ 0 := (hmult_pos w).ne'
      field_simp [hm]
    simp_rw [hterm, ← Finset.sum_div, hsum_norm]
  have hprod_mult : ∏ w : NumberField.InfinitePlace K, ((w.mult : ℝ)⁻¹) ^ wt w =
      ((2 : ℝ)⁻¹) ^ ((2 * (r2 : ℝ)) / n) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun w : NumberField.InfinitePlace K => w.IsReal)]
    have hP1 : ∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => w.IsReal),
        ((w.mult : ℝ)⁻¹) ^ wt w = 1 := by
      refine Finset.prod_eq_one (fun w hw => ?_)
      have hr : w.IsReal := (Finset.mem_filter.mp hw).2
      simp [NumberField.InfinitePlace.mult, hr]
    have hP2 : ∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal),
        ((w.mult : ℝ)⁻¹) ^ wt w = ((2 : ℝ)⁻¹) ^ ((2 * (r2 : ℝ)) / n) := by
      have hterm : ∀ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal),
          ((w.mult : ℝ)⁻¹) ^ wt w = ((2 : ℝ)⁻¹) ^ ((2 : ℝ) / n) := by
        intro w hw
        have hnr : ¬w.IsReal := (Finset.mem_filter.mp hw).2
        simp [wt, NumberField.InfinitePlace.mult, hnr]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      have hcard_c : (Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal)).card = r2 := by
        dsimp [r2, NumberField.InfinitePlace.nrComplexPlaces]
        rw [Fintype.card_subtype]
        congr 1
        ext w
        simp [NumberField.InfinitePlace.not_isReal_iff_isComplex]
      rw [hcard_c, ← Real.rpow_natCast (((2 : ℝ)⁻¹) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hP1, one_mul, hP2]
  have hgm : ∏ w : NumberField.InfinitePlace K, zv w ^ wt w =
      ((2 : ℝ)⁻¹) ^ ((2 * (r2 : ℝ)) / n) * |(Algebra.norm ℚ x : ℝ)| ^ ((2 : ℝ) / n) := by
    have hsplit_term : ∀ w : NumberField.InfinitePlace K,
        zv w ^ wt w = ((w.mult : ℝ)⁻¹) ^ wt w *
          ((NumberField.mixedEmbedding.normAtPlace w (NumberField.mixedEmbedding K x) ^ w.mult) ^ ((2 : ℝ) / n)) := by
      intro w
      dsimp [zv, wt]
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr (hmult_pos w).le), mul_comm]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (NumberField.mixedEmbedding.normAtPlace_nonneg w _),
        ← Real.rpow_natCast _ w.mult, ← Real.rpow_mul (NumberField.mixedEmbedding.normAtPlace_nonneg w _)]
      congr 1; ring
    simp_rw [hsplit_term, Finset.prod_mul_distrib, hprod_mult]
    congr 1
    rw [Real.finsetProd_rpow Finset.univ _ (fun w _ => pow_nonneg (NumberField.mixedEmbedding.normAtPlace_nonneg w _) _)]
    have hnm := NumberField.mixedEmbedding.norm_eq_norm x
    rw [NumberField.mixedEmbedding.norm_apply] at hnm
    rw [hnm, Rat.cast_abs]
  have hineq := Real.geom_mean_le_arith_mean_weighted Finset.univ wt zv hwt_nonneg hwt_sum hzv_nonneg
  rw [hgm, ham] at hineq
  have hsq_le : (Real.sqrt n * ((2 : ℝ)⁻¹) ^ ((r2 : ℝ) / n) *
      |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / n)) ^ 2 ≤ ‖y‖ ^ 2 := by
    have hL : (Real.sqrt n * ((2 : ℝ)⁻¹) ^ ((r2 : ℝ) / n) *
        |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / n)) ^ 2 =
        (n : ℝ) * (((2 : ℝ)⁻¹) ^ ((2 * (r2 : ℝ)) / n) *
          |(Algebra.norm ℚ x : ℝ)| ^ ((2 : ℝ) / n)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (abs_nonneg _)]
      have h1 : (r2 : ℝ) / (n : ℝ) * ((2 : ℕ) : ℝ) = 2 * (r2 : ℝ) / (n : ℝ) := by push_cast; ring
      have h2 : (1 : ℝ) / (n : ℝ) * ((2 : ℕ) : ℝ) = 2 / (n : ℝ) := by push_cast; ring
      rw [h1, h2, mul_assoc]
    rw [hL]
    rwa [le_div_iff₀ hn_pos, mul_comm] at hineq
  nlinarith [sq_nonneg (‖y‖ - Real.sqrt n * ((2 : ℝ)⁻¹) ^ ((r2 : ℝ) / n) *
      |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / n)),
    norm_nonneg y, Real.sqrt_nonneg n,
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) ((r2 : ℝ) / n),
    Real.rpow_nonneg (abs_nonneg (Algebra.norm ℚ x : ℝ)) ((1 : ℝ) / n)]

open Classical in
private lemma idealLatticeEuc_has_basis {K : Type} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Module.Basis (NumberField.mixedEmbedding.index K) ℝ
        (NumberField.mixedEmbedding.euclidean.mixedSpace K),
      Submodule.span ℤ (Set.range b) = idealLatticeEuc K I := by
  classical
  let eIdx : Module.Free.ChooseBasisIndex ℤ I ≃ NumberField.mixedEmbedding.index K := by
    refine Fintype.equivOfCardEq ?_
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank,
      NumberField.RingOfIntegers.rank K]
    have hcard : Fintype.card (NumberField.mixedEmbedding.index K) = Module.finrank ℚ K := by
      rw [Fintype.card_congr (NumberField.mixedEmbedding.indexEquiv K),
        NumberField.Embeddings.card K ℂ]
    exact hcard.symm
  let bM := (NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I).reindex eIdx
  let bE := bM.map (NumberField.mixedEmbedding.euclidean.toMixed K).toLinearEquiv.symm
  refine ⟨bE, ?_⟩
  dsimp [idealLatticeEuc, bE, bM]
  rw [← NumberField.mixedEmbedding.span_idealLatticeBasis K I]
  have hrange : Set.range bE =
      ((NumberField.mixedEmbedding.euclidean.toMixed K).toLinearEquiv.symm.toLinearMap.restrictScalars ℤ) ''
        Set.range (NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨eIdx.symm i, rfl⟩, by simp [bE, bM]⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨eIdx j, by simp [bE, bM]⟩
  change Submodule.span ℤ (Set.range bE) = _
  rw [hrange, Submodule.map_span]

open Classical in
private lemma card_index_eq_finrank (K : Type) [Field K] [NumberField K] :
    Fintype.card (NumberField.mixedEmbedding.index K) = Module.finrank ℚ K := by
  classical
  rw [Fintype.card_congr (NumberField.mixedEmbedding.indexEquiv K),
    NumberField.Embeddings.card K ℂ]

open Classical in
private lemma part3_number_field (K : Type) [Field K] [NumberField K] :
    let n : ℕ := Module.finrank ℚ K
    (∀ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K),
      x ∈ (I : Set K) → x ≠ 0 →
      Real.sqrt n / (|(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * n))) *
        (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ^ ((1 : ℝ) / n) ≤
        ‖(NumberField.mixedEmbedding.euclidean.toMixed K).symm
          (NumberField.mixedEmbedding K x)‖) ∧
    (∀ C : ClassGroup (𝓞 K), Real.sqrt n / 2 ≤ idealClassRadius K C) := by
  classical
  intro n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  constructor
  · intro I x hx hxne
    have hnorm_le : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
        |(Algebra.norm ℚ x : ℝ)| := absNorm_le_abs_norm_of_mem I hx hxne
    have hI_pos : (0 : ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
      have hne : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        (FractionalIdeal.absNorm_eq_zero_iff).not.mpr (Units.ne_zero I)
      have hnn : 0 ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
        FractionalIdeal.absNorm_nonneg I.1
      exact_mod_cast lt_of_le_of_ne hnn hne.symm
    have hdiscr_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
      exact abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hcov : ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I) =
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ((2 : ℝ)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)| :=
      NumberField.mixedEmbedding.covolume_idealLattice K I
    have hcov_rpow :
        (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ^ ((1 : ℝ) / n) =
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ ((1 : ℝ) / n) *
          ((2 : ℝ)⁻¹) ^ ((NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / n) *
          |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * n)) := by
      rw [hcov, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow hI_pos.le (by positivity),
        ← Real.rpow_natCast ((2 : ℝ)⁻¹), ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hdiscr_pos.le]
      have h1 : (NumberField.InfinitePlace.nrComplexPlaces K : ℝ) * ((1 : ℝ) / n) =
          (NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / n := by ring
      have h2 : (1 : ℝ) / 2 * ((1 : ℝ) / n) = (1 : ℝ) / (2 * n) := by ring
      rw [h1, h2]
    have hcancel :
        Real.sqrt n / (|(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * n))) *
          (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ^ ((1 : ℝ) / n) =
        Real.sqrt n * ((2 : ℝ)⁻¹) ^ ((NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / n) *
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ ((1 : ℝ) / n) := by
      rw [hcov_rpow]
      have hdp : |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * n)) ≠ 0 := by positivity
      field_simp [hdp]
    rw [hcancel]
    have hrpow_le :
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ ((1 : ℝ) / n) ≤
          |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow hI_pos.le hnorm_le (by positivity)
    exact le_trans
      (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      (euc_norm_ge_amgm x)
  · intro C
    have : Nonempty (NumberField.mixedEmbedding.index K) := by
      rw [← Fintype.card_pos_iff, card_index_eq_finrank K]
      exact Module.finrank_pos
    have hne_C : {r : ℝ | ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
        ClassGroup.mk (R := 𝓞 K) (K := K) I = C ∧
          r = latticeDefect (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K)
            (idealLatticeEuc K I)}.Nonempty := by
      obtain ⟨I0, hI0⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) C
      exact ⟨_, FractionalIdeal.mk0 K I0, by simpa [ClassGroup.mk_mk0] using hI0, rfl⟩
    refine le_csInf hne_C ?_
    rintro r ⟨I, _, rfl⟩
    obtain ⟨b0, hb0⟩ := idealLatticeEuc_has_basis I
    have hne_I : {s : ℝ | ∃ b : Module.Basis (NumberField.mixedEmbedding.index K) ℝ
        (NumberField.mixedEmbedding.euclidean.mixedSpace K),
        Submodule.span ℤ (Set.range b) = idealLatticeEuc K I ∧
          s = basisDefect (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K) b}.Nonempty :=
      ⟨_, b0, hb0, rfl⟩
    refine le_csInf hne_I ?_
    rintro s ⟨b, _, rfl⟩
    simpa [card_index_eq_finrank K] using
      basisDefect_ge_sqrt_div_two (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K) b

end Part3NumberField

section Part4Quadratic

private lemma basisDefect_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eE : OrthonormalBasis ι ℝ E) (eF : OrthonormalBasis κ ℝ F)
    (U : E ≃ₗᵢ[ℝ] F) (σ : ι ≃ κ)
    (hU : ∀ i : ι, U (eE i) = eF (σ i))
    (b : Module.Basis ι ℝ E) :
    basisDefect eF ((b.map U.toLinearEquiv).reindex σ) = basisDefect eE b := by
  let bF := (b.map U.toLinearEquiv).reindex σ
  have hP : OMA.S_mo_258002.parallelepiped bF = U '' OMA.S_mo_258002.parallelepiped b := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨∑ i : ι, c (σ i) • b i, ⟨fun i => c (σ i), fun i => hc (σ i), rfl⟩, ?_⟩
      rw [map_sum, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [bF, map_smul]
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨fun j => c (σ.symm j), fun j => hc (σ.symm j), ?_⟩
      rw [map_sum, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [bF, map_smul]
  have hdiam : Metric.diam (OMA.S_mo_258002.parallelepiped bF) = Metric.diam (OMA.S_mo_258002.parallelepiped b) := by
    rw [hP]
    exact U.isometry.diam_image (OMA.S_mo_258002.parallelepiped b)
  have hdet : |eF.toBasis.det bF| = |eE.toBasis.det b| := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hM : eF.toBasis.toMatrix bF = Matrix.reindex σ σ (eE.toBasis.toMatrix b) := by
      ext j k
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
        Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, eF.repr_apply_apply, eE.repr_apply_apply]
      dsimp [bF]
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
      change ⟪eF j, U (b (σ.symm k))⟫ = ⟪eE (σ.symm j), b (σ.symm k)⟫
      have hj : eF j = U (eE (σ.symm j)) := by rw [hU (σ.symm j), Equiv.apply_symm_apply]
      rw [hj, U.inner_map_map]
    rw [hM, Matrix.det_reindex_self]
  dsimp [basisDefect]
  rw [hdiam, hdet, Fintype.card_congr σ]

private lemma latticeDefect_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eE : OrthonormalBasis ι ℝ E) (eF : OrthonormalBasis κ ℝ F)
    (U : E ≃ₗᵢ[ℝ] F) (σ : ι ≃ κ)
    (hU : ∀ i : ι, U (eE i) = eF (σ i))
    (L : Submodule ℤ E) :
    latticeDefect eE L =
      latticeDefect eF (Submodule.map (U.toLinearMap.restrictScalars ℤ) L) := by
  dsimp [latticeDefect]
  congr 1
  ext r
  constructor
  · rintro ⟨b, hspan, rfl⟩
    refine ⟨(b.map U.toLinearEquiv).reindex σ, ?_, (basisDefect_linearIsometryEquiv eE eF U σ hU b).symm⟩
    rw [← hspan, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨b (σ.symm j), ⟨σ.symm j, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, by simp⟩
  · rintro ⟨bF, hspan, rfl⟩
    let bE := (bF.map U.symm.toLinearEquiv).reindex σ.symm
    have hbF_eq : (bE.map U.toLinearEquiv).reindex σ = bF := by
      ext j
      simp [bE]
    refine ⟨bE, ?_, ?_⟩
    · have hmap : Submodule.map (U.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range bE)) =
          Submodule.map (U.toLinearMap.restrictScalars ℤ) L := by
        rw [← hspan, Submodule.map_span]
        congr 1
        ext y
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨σ i, by simp [bE]⟩
        · rintro ⟨j, rfl⟩
          exact ⟨bE (σ.symm j), ⟨σ.symm j, rfl⟩, by simp [bE]⟩
      exact Submodule.map_injective_of_injective (f := U.toLinearMap.restrictScalars ℤ) U.injective hmap
    · rw [← basisDefect_linearIsometryEquiv eE eF U σ hU bE, hbF_eq]

open Classical in
private lemma abs_det_basis_eq_covolume {K : Type} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : Module.Basis (NumberField.mixedEmbedding.index K) ℝ
      (NumberField.mixedEmbedding.euclidean.mixedSpace K))
    (hspan : Submodule.span ℤ (Set.range b) = idealLatticeEuc K I) :
    |(NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K).toBasis.det b| =
      ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I) := by
  classical
  let eE := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K
  let f := NumberField.mixedEmbedding.euclidean.toMixed K
  let bM := b.map f.toLinearEquiv
  have hspanM : Submodule.span ℤ (Set.range bM) = NumberField.mixedEmbedding.idealLattice K I := by
    have h1 : Submodule.map (f.toLinearMap.restrictScalars ℤ) (idealLatticeEuc K I) =
        NumberField.mixedEmbedding.idealLattice K I := by
      ext y
      simp only [idealLatticeEuc, Submodule.mem_map, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, f]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨(NumberField.mixedEmbedding.euclidean.toMixed K).symm y, ⟨y, hy, rfl⟩, by simp⟩
    rw [← h1, ← hspan, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨b i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hfd : MeasureTheory.IsAddFundamentalDomain
      (NumberField.mixedEmbedding.idealLattice K I) (ZSpan.fundamentalDomain bM) := by
    rw [← hspanM]
    exact ZSpan.isAddFundamentalDomain bM MeasureTheory.volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd, MeasureTheory.measureReal_def]
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain bM) =
      ENNReal.ofReal |eE.toBasis.det b| := by
    have hstd := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq K
    have hdetM : (NumberField.mixedEmbedding.stdBasis K).det bM = eE.toBasis.det b := by
      rw [← hstd, Module.Basis.det_apply, Module.Basis.det_apply]
      congr 1
    rw [ZSpan.measure_fundamentalDomain bM (μ := MeasureTheory.volume) (NumberField.mixedEmbedding.stdBasis K),
      NumberField.mixedEmbedding.volume_fundamentalDomain_stdBasis K, mul_one, hdetM]
  rw [hvol, ENNReal.toReal_ofReal (abs_nonneg _)]

open Classical in
private lemma part4_quadratic (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (C : ClassGroup (𝓞 K)) :
    Real.sqrt 2 / 2 ≤ idealClassRadius K C ∧
    idealClassRadius K C ≤ |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 4) / Real.sqrt 2 := by
  classical
  have h3 := part3_number_field K
  refine ⟨by simpa [hdeg] using h3.2 C, ?_⟩
  obtain ⟨I0, hI0⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) C
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K I0
  have hI : ClassGroup.mk (R := 𝓞 K) (K := K) I = C := by simpa [I, ClassGroup.mk_mk0] using hI0
  let eE := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K
  let e2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcard : Fintype.card (NumberField.mixedEmbedding.index K) = 2 := by
    rw [card_index_eq_finrank K, hdeg]
  let σ : NumberField.mixedEmbedding.index K ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hcard])
  let U : NumberField.mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (eE.repr).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)
  have hU : ∀ i : NumberField.mixedEmbedding.index K, U (eE i) = e2 (σ i) := by
    intro i
    ext j
    dsimp [U, e2]
    rw [eE.repr_self]
    simp only [Equiv.piCongrLeft'_apply, PiLp.single_apply, EuclideanSpace.basisFun_apply]
    by_cases hji : j = σ i
    · subst hji; simp
    · have hij : σ.symm j ≠ i := fun h => hji (by rw [← h, Equiv.apply_symm_apply])
      simp [hji, hij]
  obtain ⟨bE, hbE_span⟩ := idealLatticeEuc_has_basis I
  let b2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (bE.map U.toLinearEquiv).reindex σ
  let L2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b2)
  have hL2_eq : L2 = Submodule.map (U.toLinearMap.restrictScalars ℤ) (idealLatticeEuc K I) := by
    dsimp [L2]
    rw [← hbE_span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨bE (σ.symm j), ⟨σ.symm j, rfl⟩, by simp [b2]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, by simp [b2]⟩
  have hΔ_eq : |e2.toBasis.det b2| =
      ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I) := by
    have h1 : |e2.toBasis.det b2| = |eE.toBasis.det bE| := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply]
      have hM : e2.toBasis.toMatrix b2 = Matrix.reindex σ σ (eE.toBasis.toMatrix bE) := by
        ext j k
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
          Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, e2.repr_apply_apply, eE.repr_apply_apply]
        dsimp [b2]
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        change ⟪e2 j, U (bE (σ.symm k))⟫ = ⟪eE (σ.symm j), bE (σ.symm k)⟫
        have hj : e2 j = U (eE (σ.symm j)) := by rw [hU (σ.symm j), Equiv.apply_symm_apply]
        rw [hj, U.inner_map_map]
      rw [hM, Matrix.det_reindex_self]
    rw [h1]
    exact abs_det_basis_eq_covolume I bE hbE_span
  have hcov_pos : 0 < ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I) := by
    rw [NumberField.mixedEmbedding.covolume_idealLattice K I]
    have hI_pos : (0 : ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
      have hne : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        (FractionalIdeal.absNorm_eq_zero_iff).not.mpr (Units.ne_zero I)
      have hnn : 0 ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
        FractionalIdeal.absNorm_nonneg I.1
      exact_mod_cast lt_of_le_of_ne hnn hne.symm
    have hdiscr_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    positivity
  have hdiscr_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  let m : ℝ := Real.sqrt 2 / (|(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 4)) *
    Real.sqrt (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I))
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_min : ∀ y ∈ L2, y ≠ 0 → m ≤ ‖y‖ := by
    intro y hy hyne
    rw [hL2_eq] at hy
    rcases hy with ⟨z, hz, rfl⟩
    dsimp [idealLatticeEuc] at hz
    rcases hz with ⟨w, hw, rfl⟩
    change w ∈ NumberField.mixedEmbedding.idealLattice K I at hw
    rw [NumberField.mixedEmbedding.mem_idealLattice] at hw
    rcases hw with ⟨x, hxI, rfl⟩
    have hxne : x ≠ 0 := by
      intro hx0
      apply hyne
      simp [hx0]
    have hbound := h3.1 I x hxI hxne
    rw [hdeg] at hbound
    have h1 : ((1 : ℝ) / (2 * (2 : ℕ))) = (1 : ℝ) / 4 := by norm_num
    have h2 : (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ^ ((1 : ℝ) / (2 : ℕ)) =
        Real.sqrt (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) := by
      rw [Nat.cast_ofNat, Real.sqrt_eq_rpow]
    rw [h1, h2] at hbound
    simpa [m, LinearMap.restrictScalars_apply] using hbound
  have hgauss := (part2_gauss_2d b2).2 m hm_pos hm_min
  rw [hΔ_eq] at hgauss
  have hsimp : Real.sqrt (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) / m =
      |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 4) / Real.sqrt 2 := by
    dsimp [m]
    have hsq_pos : Real.sqrt (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ≠ 0 :=
      (Real.sqrt_pos.mpr hcov_pos).ne'
    have h2_pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hd_pos : |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
    field_simp [hsq_pos, h2_pos, hd_pos]
  rw [hsimp] at hgauss
  have hlat_eq : latticeDefect eE (idealLatticeEuc K I) = latticeDefect e2 L2 := by
    rw [hL2_eq]
    exact latticeDefect_linearIsometryEquiv eE e2 U σ hU (idealLatticeEuc K I)
  have hbdd : BddBelow {r : ℝ | ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ClassGroup.mk (R := 𝓞 K) (K := K) J = C ∧
        r = latticeDefect eE (idealLatticeEuc K J)} := by
    refine ⟨Real.sqrt 2 / 2, ?_⟩
    rintro r ⟨J, _, rfl⟩
    obtain ⟨b0, hb0⟩ := idealLatticeEuc_has_basis J
    have hne_J : {s : ℝ | ∃ b : Module.Basis (NumberField.mixedEmbedding.index K) ℝ
        (NumberField.mixedEmbedding.euclidean.mixedSpace K),
        Submodule.span ℤ (Set.range b) = idealLatticeEuc K J ∧
          s = basisDefect eE b}.Nonempty := ⟨_, b0, hb0, rfl⟩
    refine le_csInf hne_J ?_
    rintro s ⟨b, _, rfl⟩
    have : Nonempty (NumberField.mixedEmbedding.index K) := by rw [← Fintype.card_pos_iff, hcard]; norm_num
    simpa [hcard] using basisDefect_ge_sqrt_div_two eE b
  have hle_rad : idealClassRadius K C ≤ latticeDefect eE (idealLatticeEuc K I) :=
    csInf_le hbdd ⟨I, hI, rfl⟩
  exact le_trans hle_rad (hlat_eq ▸ hgauss)

end Part4Quadratic

end OMA.P_mo_258002

theorem OMA.solution : type_of% @OMA.S_mo_258002.main :=
  ⟨OMA.P_mo_258002.part1_universal,
   OMA.P_mo_258002.part2_gauss_2d,
   OMA.P_mo_258002.part3_number_field,
   OMA.P_mo_258002.part4_quadratic⟩
