import OMAStatements.S_mo_351946

-- Problem: Baker–Campbell–Hausdorff formula for exponential of general Hermitian operators
-- Upstream: formal-conjectures statements/mo-351946.lean:0 (declaration OMA.S_mo_351946.main)
-- Credit: @hooplajoop

open scoped ComplexInnerProductSpace BigOperators
open Filter Topology

namespace OMA.P_mo_351946

section Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-! ### Part 1: Skew-Hermitian operators, unitarity, and Frobenius inner product -/

private abbrev IsSkew (X : E →L[ℂ] E) : Prop := X.adjoint = -X

private abbrev IsUnitary (u : E →L[ℂ] E) : Prop :=
  u.adjoint * u = 1 ∧ u * u.adjoint = 1

private lemma adj_mul (X Y : E →L[ℂ] E) : (X * Y).adjoint = Y.adjoint * X.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_mul X Y

private lemma isSkew_zero : IsSkew (0 : E →L[ℂ] E) := by
  rw [IsSkew, map_zero, neg_zero]

private lemma isSkew_add {X Y : E →L[ℂ] E} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (X + Y) := by
  rw [IsSkew, map_add, hX, hY]; abel

private lemma isSkew_neg {X : E →L[ℂ] E} (hX : IsSkew X) : IsSkew (-X) := by
  rw [IsSkew, map_neg, hX]

private lemma isSkew_sub {X Y : E →L[ℂ] E} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (X - Y) := by
  simpa [sub_eq_add_neg] using isSkew_add hX (isSkew_neg hY)

private lemma isSkew_smul (r : ℝ) {X : E →L[ℂ] E} (hX : IsSkew X) :
    IsSkew (r • X) := by
  have h1 : (r • X : E →L[ℂ] E) = (r : ℂ) • X := rfl
  rw [IsSkew, h1, map_smulₛₗ, Complex.conj_ofReal]
  change r • X.adjoint = -(r • X)
  rw [hX, smul_neg]

private lemma isSkew_commutator {X Y : E →L[ℂ] E} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (X * Y - Y * X) := by
  rw [IsSkew, map_sub, adj_mul, adj_mul, hX, hY]
  noncomm_ring

private lemma mem_lieSpan_isSkew {A B : E →L[ℂ] E} (hA : IsSkew A) (hB : IsSkew B) :
    letI : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
    ∀ X ∈ LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)), IsSkew X := by
  let _ : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  let uLie : LieSubalgebra ℝ (E →L[ℂ] E) :=
    { carrier := {Y | IsSkew Y}
      add_mem' := fun ha hb => isSkew_add ha hb
      zero_mem' := isSkew_zero
      smul_mem' := fun r _ ha => isSkew_smul r ha
      lie_mem' := fun ha hb => isSkew_commutator ha hb }
  have hle : LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)) ≤ uLie := by
    rw [LieSubalgebra.lieSpan_le]
    rintro y (rfl | rfl)
    · exact hA
    · exact hB
  exact fun X hX => hle hX

private lemma exp_add_comm {X Y : E →L[ℂ] E} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)

private lemma exp_cont : Continuous (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : E →L[ℂ] E),
    ← NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)]
  exact NormedSpace.continuousOn_exp

private lemma exp_adjoint (X : E →L[ℂ] E) :
    (NormedSpace.exp X).adjoint = NormedSpace.exp X.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
  exact NormedSpace.star_exp X

private lemma exp_isUnitary {X : E →L[ℂ] E} (hX : IsSkew X) :
    IsUnitary (NormedSpace.exp X) := by
  have hc1 : Commute (-X) X := Commute.neg_left (Commute.refl X)
  have hc2 : Commute X (-X) := Commute.neg_right (Commute.refl X)
  constructor
  · rw [exp_adjoint, hX, ← exp_add_comm hc1, neg_add_cancel, NormedSpace.exp_zero]
  · rw [exp_adjoint, hX, ← exp_add_comm hc2, add_neg_cancel, NormedSpace.exp_zero]

private lemma isUnitary_one : IsUnitary (1 : E →L[ℂ] E) := by
  constructor <;> rw [ContinuousLinearMap.adjoint_one, one_mul]

private lemma isUnitary_mul {u v : E →L[ℂ] E} (hu : IsUnitary u) (hv : IsUnitary v) :
    IsUnitary (u * v) := by
  constructor
  · calc (u * v).adjoint * (u * v) = v.adjoint * (u.adjoint * u) * v := by
          simp [adj_mul, mul_assoc]
      _ = 1 := by rw [hu.1, mul_one, hv.1]
  · calc (u * v) * (u * v).adjoint = u * (v * v.adjoint) * u.adjoint := by
          simp [adj_mul, mul_assoc]
      _ = 1 := by rw [hv.2, mul_one, hu.2]

private lemma isUnitary_adjoint {u : E →L[ℂ] E} (hu : IsUnitary u) :
    IsUnitary u.adjoint := by
  simpa [IsUnitary] using And.intro hu.2 hu.1

private lemma isUnitary_norm_apply {u : E →L[ℂ] E} (hu : IsUnitary u) (v : E) :
    ‖u v‖ = ‖v‖ := by
  have h1 : ‖u v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h2 : @inner ℂ E _ (u v) (u v) = @inner ℂ E _ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply, hu.1]
      simp
    have h3 := congrArg Complex.re h2
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h3
    exact h3
  nlinarith [norm_nonneg (u v), norm_nonneg v]

private lemma isUnitary_norm_le_one {u : E →L[ℂ] E} (hu : IsUnitary u) :
    ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul, isUnitary_norm_apply hu]

private lemma isCompact_unitary : IsCompact {u : E →L[ℂ] E | IsUnitary u} := by
  have hclosed : IsClosed {u : E →L[ℂ] E | IsUnitary u} := by
    have h1 : IsClosed {u : E →L[ℂ] E | u.adjoint * u = 1} :=
      isClosed_eq (ContinuousLinearMap.adjoint.continuous.mul continuous_id) continuous_const
    have h2 : IsClosed {u : E →L[ℂ] E | u * u.adjoint = 1} :=
      isClosed_eq (continuous_id.mul ContinuousLinearMap.adjoint.continuous) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded {u : E →L[ℂ] E | IsUnitary u} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, fun u hu => by simpa using isUnitary_norm_le_one hu⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma exp_nat_smul (n : ℕ) (X : E →L[ℂ] E) :
    NormedSpace.exp ((n : ℝ) • X) = (NormedSpace.exp X) ^ n := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← ih]
    exact exp_add_comm (Commute.smul_left (Commute.refl X) (n : ℝ))

private lemma exp_int_smul (k : ℤ) (X : E →L[ℂ] E) :
    NormedSpace.exp ((k : ℝ) • X) =
      if 0 ≤ k then (NormedSpace.exp X) ^ k.toNat
      else (NormedSpace.exp (-X)) ^ (-k).toNat := by
  split_ifs with hk
  · have h1 : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [h1, exp_nat_smul]
  · push_neg at hk
    have h1 : (k : ℝ) • X = ((-k).toNat : ℝ) • (-X) := by
      rw [smul_neg, ← neg_smul]
      congr 1
      have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h3 : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast h2
      linarith
    rw [h1, exp_nat_smul]

-- Frobenius embedding into real EuclideanSpace ℝ (Fin n × Fin n × Bool)
private abbrev FrobIdx (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] :=
  Fin (Module.finrank ℂ E) × Fin (Module.finrank ℂ E) × Bool

private noncomputable def evalBasis (X : E →L[ℂ] E) : EuclideanSpace ℝ (FrobIdx E) :=
  (EuclideanSpace.equiv (FrobIdx E) ℝ).symm fun ⟨i, j, b⟩ =>
    if b then (@inner ℂ E _ (stdOrthonormalBasis ℂ E i) (X (stdOrthonormalBasis ℂ E j))).im
    else (@inner ℂ E _ (stdOrthonormalBasis ℂ E i) (X (stdOrthonormalBasis ℂ E j))).re

private noncomputable def evalBasisLM : (E →L[ℂ] E) →ₗ[ℝ] EuclideanSpace ℝ (FrobIdx E) where
  toFun := evalBasis
  map_add' X Y := by
    apply (EuclideanSpace.equiv (FrobIdx E) ℝ).injective
    ext ⟨i, j, b⟩
    simp only [evalBasis, map_add, ContinuousLinearMap.add_apply, inner_add_right,
      ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r X := by
    apply (EuclideanSpace.equiv (FrobIdx E) ℝ).injective
    ext ⟨i, j, b⟩
    simp only [evalBasis, map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply]
    have hsm : (r • X (stdOrthonormalBasis ℂ E j) : E) = (r : ℂ) • X (stdOrthonormalBasis ℂ E j) := rfl
    rw [hsm, inner_smul_right]
    split_ifs <;> simp

private lemma evalBasis_add (X Y : E →L[ℂ] E) : evalBasis (X + Y) = evalBasis X + evalBasis Y :=
  evalBasisLM.map_add X Y

private lemma evalBasis_sub (X Y : E →L[ℂ] E) : evalBasis (X - Y) = evalBasis X - evalBasis Y :=
  evalBasisLM.map_sub X Y

private lemma evalBasis_smul (r : ℝ) (X : E →L[ℂ] E) : evalBasis (r • X) = r • evalBasis X :=
  evalBasisLM.map_smul r X

private lemma evalBasis_zero : evalBasis (0 : E →L[ℂ] E) = 0 :=
  evalBasisLM.map_zero

private lemma evalBasis_continuous : Continuous (evalBasis (E := E)) := by
  unfold evalBasis
  refine (EuclideanSpace.equiv (FrobIdx E) ℝ).symm.continuous.comp (continuous_pi fun ⟨i, j, b⟩ => ?_)
  have hc : Continuous (fun X : E →L[ℂ] E =>
      @inner ℂ E _ (stdOrthonormalBasis ℂ E i) (X (stdOrthonormalBasis ℂ E j))) :=
    continuous_const.inner (ContinuousLinearMap.apply ℂ E (stdOrthonormalBasis ℂ E j)).continuous
  cases b
  · exact Complex.continuous_re.comp hc
  · exact Complex.continuous_im.comp hc

private lemma evalBasis_injective : Function.Injective (evalBasis (E := E)) := by
  intro X Y hXY
  let hb := stdOrthonormalBasis ℂ E
  have hcoord : ∀ i j, @inner ℂ E _ (hb i) (X (hb j)) = @inner ℂ E _ (hb i) (Y (hb j)) := by
    intro i j
    have hfun := congrArg (EuclideanSpace.equiv (FrobIdx E) ℝ) hXY
    have hre : (@inner ℂ E _ (hb i) (X (hb j))).re = (@inner ℂ E _ (hb i) (Y (hb j))).re := by
      have := congrFun hfun (i, j, false)
      simpa [evalBasis, hb] using this
    have him : (@inner ℂ E _ (hb i) (X (hb j))).im = (@inner ℂ E _ (hb i) (Y (hb j))).im := by
      have := congrFun hfun (i, j, true)
      simpa [evalBasis, hb] using this
    exact Complex.ext hre him
  apply ContinuousLinearMap.coe_injective
  apply hb.toBasis.ext
  intro j
  apply ext_inner_left ℂ
  intro v
  rw [← hb.sum_repr' v, sum_inner, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_left]
  change (starRingEnd ℂ) (@inner ℂ E _ (hb i) v) * @inner ℂ E _ (hb i) (X (hb j)) =
    (starRingEnd ℂ) (@inner ℂ E _ (hb i) v) * @inner ℂ E _ (hb i) (Y (hb j))
  rw [hcoord i j]

private noncomputable def frob (X Y : E →L[ℂ] E) : ℝ :=
  @inner ℝ _ _ (evalBasis X) (evalBasis Y)

private lemma frob_eq_sum (X Y : E →L[ℂ] E) :
    frob X Y = ∑ j, (@inner ℂ E _ (X (stdOrthonormalBasis ℂ E j))
      (Y (stdOrthonormalBasis ℂ E j))).re := by
  let hb := stdOrthonormalBasis ℂ E
  rw [frob, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hpair : ∑ i : Fin (Module.finrank ℂ E),
      ∑ b : Bool, (evalBasis Y (i, j, b)) * (evalBasis X (i, j, b)) =
      ∑ i : Fin (Module.finrank ℂ E),
        (starRingEnd ℂ (@inner ℂ E _ (hb i) (X (hb j))) * @inner ℂ E _ (hb i) (Y (hb j))).re := by
    apply Finset.sum_congr rfl
    intro i _
    have hfalse : ∀ Z : E →L[ℂ] E, evalBasis Z (i, j, false) = (@inner ℂ E _ (hb i) (Z (hb j))).re :=
      fun _ => rfl
    have htrue : ∀ Z : E →L[ℂ] E, evalBasis Z (i, j, true) = (@inner ℂ E _ (hb i) (Z (hb j))).im :=
      fun _ => rfl
    simp only [Fintype.sum_bool, hfalse, htrue, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hpair, ← Complex.re_sum]
  congr 1
  have hX : X (hb j) = ∑ i, (@inner ℂ E _ (hb i) (X (hb j))) • hb i := (hb.sum_repr' _).symm
  conv_rhs => rw [hX]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left]

private lemma trace_eq_sum_inner (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E T.toLinearMap =
      ∑ i, @inner ℂ E _ (stdOrthonormalBasis ℂ E i) (T (stdOrthonormalBasis ℂ E i)) := by
  let hb := stdOrthonormalBasis ℂ E
  rw [LinearMap.trace_eq_matrix_trace ℂ hb.toBasis T.toLinearMap, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb.coe_toBasis, hb.coe_toBasis_repr_apply,
    hb.repr_apply_apply]
  rfl

private lemma frob_eq_trace_re (X Y : E →L[ℂ] E) :
    frob X Y = (LinearMap.trace ℂ E (X.adjoint * Y).toLinearMap).re := by
  rw [frob_eq_sum, trace_eq_sum_inner]
  change ∑ j, (@inner ℂ E _ (X (stdOrthonormalBasis ℂ E j)) (Y (stdOrthonormalBasis ℂ E j))).re =
    (∑ i, @inner ℂ E _ (stdOrthonormalBasis ℂ E i) ((X.adjoint * Y) (stdOrthonormalBasis ℂ E i))).re
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [ContinuousLinearMap.adjoint_inner_right]

private lemma frob_comm (X Y : E →L[ℂ] E) : frob X Y = frob Y X :=
  real_inner_comm _ _

private lemma frob_add_left (X Y Z : E →L[ℂ] E) :
    frob (X + Y) Z = frob X Z + frob Y Z := by
  simp only [frob, show evalBasis (X + Y) = evalBasis X + evalBasis Y from evalBasisLM.map_add X Y,
    inner_add_left]

private lemma frob_add_right (X Y Z : E →L[ℂ] E) :
    frob X (Y + Z) = frob X Y + frob X Z := by
  simp only [frob, show evalBasis (Y + Z) = evalBasis Y + evalBasis Z from evalBasisLM.map_add Y Z,
    inner_add_right]

private lemma frob_sub_left (X Y Z : E →L[ℂ] E) :
    frob (X - Y) Z = frob X Z - frob Y Z := by
  simp only [frob, show evalBasis (X - Y) = evalBasis X - evalBasis Y from evalBasisLM.map_sub X Y,
    inner_sub_left]

private lemma frob_sub_right (X Y Z : E →L[ℂ] E) :
    frob X (Y - Z) = frob X Y - frob X Z := by
  simp only [frob, show evalBasis (Y - Z) = evalBasis Y - evalBasis Z from evalBasisLM.map_sub Y Z,
    inner_sub_right]

private lemma frob_smul_left (r : ℝ) (X Y : E →L[ℂ] E) :
    frob (r • X) Y = r * frob X Y := by
  simp only [frob, show evalBasis (r • X) = r • evalBasis X from evalBasisLM.map_smul r X,
    real_inner_smul_left]

private lemma frob_smul_right (r : ℝ) (X Y : E →L[ℂ] E) :
    frob X (r • Y) = r * frob X Y := by
  simp only [frob, show evalBasis (r • Y) = r • evalBasis Y from evalBasisLM.map_smul r Y,
    real_inner_smul_right]

private lemma frob_neg_left (X Y : E →L[ℂ] E) : frob (-X) Y = -frob X Y := by
  simpa using frob_smul_left (-1) X Y

private lemma frob_self_nonneg (X : E →L[ℂ] E) : 0 ≤ frob X X :=
  real_inner_self_nonneg

private lemma frob_self_eq_zero {X : E →L[ℂ] E} : frob X X = 0 ↔ X = 0 := by
  rw [frob, inner_self_eq_zero]
  constructor
  · intro h
    apply evalBasis_injective
    rw [h]
    exact evalBasisLM.map_zero.symm
  · rintro rfl; exact evalBasisLM.map_zero

private lemma frob_norm_sq (X : E →L[ℂ] E) : frob X X = ‖evalBasis X‖ ^ 2 := by
  rw [frob, real_inner_self_eq_norm_sq]

private lemma frob_cauchy_schwarz (X Y : E →L[ℂ] E) :
    |frob X Y| ≤ ‖evalBasis X‖ * ‖evalBasis Y‖ :=
  abs_real_inner_le_norm (evalBasis X) (evalBasis Y)

private lemma inner_self_re_eq_norm_sq (v : E) : (@inner ℂ E _ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

private lemma opNorm_sq_le_frob (X : E →L[ℂ] E) : ‖X‖ ^ 2 ≤ frob X X := by
  have hle : ‖X‖ ≤ Real.sqrt (frob X X) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
    let hb := stdOrthonormalBasis ℂ E
    have hv : v = ∑ i, (@inner ℂ E _ (hb i) v) • hb i := (hb.sum_repr' v).symm
    have hXv : X v = ∑ i, (@inner ℂ E _ (hb i) v) • X (hb i) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    calc ‖X v‖ ≤ ∑ i, ‖(@inner ℂ E _ (hb i) v) • X (hb i)‖ := by rw [hXv]; exact norm_sum_le _ _
      _ = ∑ i, ‖X (hb i)‖ * ‖@inner ℂ E _ (hb i) v‖ := by
          apply Finset.sum_congr rfl; intro i _; rw [norm_smul, mul_comm]
      _ ≤ Real.sqrt (∑ i, ‖X (hb i)‖ ^ 2) * Real.sqrt (∑ i, ‖@inner ℂ E _ (hb i) v‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (frob X X) * ‖v‖ := by
          congr 1
          · congr 1
            rw [frob_eq_sum]
            apply Finset.sum_congr rfl
            intro i _
            exact (inner_self_re_eq_norm_sq (X (hb i))).symm
          · rw [hb.sum_sq_norm_inner_right v, Real.sqrt_sq (norm_nonneg v)]
  have hsq := mul_self_le_mul_self (norm_nonneg X) hle
  rwa [← sq, Real.mul_self_sqrt (frob_self_nonneg X)] at hsq

private lemma frob_le_finrank_mul_opNorm_sq (X : E →L[ℂ] E) :
    frob X X ≤ (Module.finrank ℂ E : ℝ) * ‖X‖ ^ 2 := by
  rw [frob_eq_sum]
  calc ∑ i : Fin (Module.finrank ℂ E), (@inner ℂ E _ (X (stdOrthonormalBasis ℂ E i))
        (X (stdOrthonormalBasis ℂ E i))).re
      = ∑ i : Fin (Module.finrank ℂ E), ‖X (stdOrthonormalBasis ℂ E i)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        exact inner_self_re_eq_norm_sq _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), ‖X‖ ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        have h1 := X.le_opNorm (stdOrthonormalBasis ℂ E i)
        have h2 : ‖stdOrthonormalBasis ℂ E i‖ = 1 := (stdOrthonormalBasis ℂ E).orthonormal.1 i
        rw [h2, mul_one] at h1
        nlinarith [norm_nonneg (X (stdOrthonormalBasis ℂ E i)), norm_nonneg X]
    _ = (Module.finrank ℂ E : ℝ) * ‖X‖ ^ 2 := by simp

private lemma frob_ad_invariant {X Y Z : E →L[ℂ] E}
    (hX : IsSkew X) (hY : IsSkew Y) :
    frob (X * Y - Y * X) Z = frob X (Y * Z - Z * Y) := by
  rw [frob_eq_trace_re, frob_eq_trace_re]
  have h1 : (X * Y - Y * X).adjoint * Z = Y * X * Z - X * Y * Z := by
    rw [map_sub, adj_mul, adj_mul, hX, hY]; noncomm_ring
  have h2 : X.adjoint * (Y * Z - Z * Y) = X * Z * Y - X * Y * Z := by
    rw [hX]; noncomm_ring
  rw [h1, h2]
  have htr : LinearMap.trace ℂ E (Y * X * Z).toLinearMap =
      LinearMap.trace ℂ E (X * Z * Y).toLinearMap := by
    have := LinearMap.trace_mul_comm (R := ℂ) (M := E) Y.toLinearMap (X * Z).toLinearMap
    simpa [mul_assoc] using this
  have hsub1 : (Y * X * Z - X * Y * Z).toLinearMap =
      (Y * X * Z).toLinearMap - (X * Y * Z).toLinearMap := rfl
  have hsub2 : (X * Z * Y - X * Y * Z).toLinearMap =
      (X * Z * Y).toLinearMap - (X * Y * Z).toLinearMap := rfl
  rw [hsub1, hsub2, map_sub, map_sub, htr]

private lemma frob_mul_le (X Y : E →L[ℂ] E) :
    frob (X * Y) (X * Y) ≤ ‖X‖ ^ 2 * frob Y Y := by
  rw [frob_eq_sum, frob_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq]
  have hle := X.le_opNorm (Y (stdOrthonormalBasis ℂ E i))
  change ‖X (Y (stdOrthonormalBasis ℂ E i))‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y (stdOrthonormalBasis ℂ E i)‖ ^ 2
  nlinarith [norm_nonneg (X (Y (stdOrthonormalBasis ℂ E i))), norm_nonneg X,
    norm_nonneg (Y (stdOrthonormalBasis ℂ E i))]

private lemma evalBasis_mul_le (X Y : E →L[ℂ] E) :
    ‖evalBasis (X * Y)‖ ≤ ‖X‖ * ‖evalBasis Y‖ := by
  have h := frob_mul_le X Y
  rw [frob_norm_sq, frob_norm_sq] at h
  have h' : ‖evalBasis (X * Y)‖ ^ 2 ≤ (‖X‖ * ‖evalBasis Y‖) ^ 2 := by
    rw [mul_pow]; exact h
  nlinarith [norm_nonneg (evalBasis (X * Y)), mul_nonneg (norm_nonneg X) (norm_nonneg (evalBasis Y))]

private lemma evalBasis_mul_right_le (X Y : E →L[ℂ] E) :
    ‖evalBasis (X * Y)‖ ≤ ‖evalBasis X‖ * ‖Y‖ := by
  have h1 : frob (X * Y) (X * Y) = frob (Y.adjoint * X.adjoint) (Y.adjoint * X.adjoint) := by
    rw [frob_eq_trace_re, frob_eq_trace_re]
    have ha : (X * Y).adjoint * (X * Y) = Y.adjoint * (X.adjoint * X * Y) := by
      simp [adj_mul, mul_assoc]
    have hb : (Y.adjoint * X.adjoint).adjoint * (Y.adjoint * X.adjoint) =
        X * Y * Y.adjoint * X.adjoint := by
      simp [adj_mul, mul_assoc]
    rw [ha, hb]
    have ht1 : LinearMap.trace ℂ E (Y.adjoint * (X.adjoint * X * Y)).toLinearMap =
        LinearMap.trace ℂ E ((X.adjoint * X * Y) * Y.adjoint).toLinearMap :=
      LinearMap.trace_mul_comm (R := ℂ) (M := E) Y.adjoint.toLinearMap (X.adjoint * X * Y).toLinearMap
    have ht2 : LinearMap.trace ℂ E ((X * Y * Y.adjoint) * X.adjoint).toLinearMap =
        LinearMap.trace ℂ E (X.adjoint * (X * Y * Y.adjoint)).toLinearMap :=
      LinearMap.trace_mul_comm (R := ℂ) (M := E) (X * Y * Y.adjoint).toLinearMap X.adjoint.toLinearMap
    rw [ht1, ht2]
    rfl
  have h2 : frob X.adjoint X.adjoint = frob X X := by
    rw [frob_eq_trace_re, frob_eq_trace_re]
    simp only [ContinuousLinearMap.adjoint_adjoint]
    exact congrArg Complex.re (LinearMap.trace_mul_comm (R := ℂ) (M := E)
      X.toLinearMap X.adjoint.toLinearMap)
  have h3 := frob_mul_le Y.adjoint X.adjoint
  rw [← h1, h2, ContinuousLinearMap.adjoint.norm_map, frob_norm_sq, frob_norm_sq] at h3
  have h4 : ‖evalBasis (X * Y)‖ ^ 2 ≤ (‖evalBasis X‖ * ‖Y‖) ^ 2 := by
    rw [mul_pow, mul_comm]; exact h3
  nlinarith [norm_nonneg (evalBasis (X * Y)), mul_nonneg (norm_nonneg (evalBasis X)) (norm_nonneg Y)]

private lemma frob_unitary_left {u : E →L[ℂ] E} (hu : IsUnitary u) (X Y : E →L[ℂ] E) :
    frob (u * X) (u * Y) = frob X Y := by
  rw [frob_eq_trace_re, frob_eq_trace_re]
  have h : (u * X).adjoint * (u * Y) = X.adjoint * Y := by
    calc (u * X).adjoint * (u * Y) = X.adjoint * (u.adjoint * u) * Y := by
          simp [adj_mul, mul_assoc]
      _ = X.adjoint * Y := by rw [hu.1, mul_one]
  rw [h]

private lemma frob_unitary_right {u : E →L[ℂ] E} (hu : IsUnitary u) (X Y : E →L[ℂ] E) :
    frob (X * u) (Y * u) = frob X Y := by
  rw [frob_eq_trace_re, frob_eq_trace_re]
  have h1 : (X * u).adjoint * (Y * u) = u.adjoint * (X.adjoint * Y * u) := by
    simp [adj_mul, mul_assoc]
  rw [h1]
  have htr : LinearMap.trace ℂ E (u.adjoint * (X.adjoint * Y * u)).toLinearMap =
      LinearMap.trace ℂ E ((X.adjoint * Y * u) * u.adjoint).toLinearMap :=
    LinearMap.trace_mul_comm (R := ℂ) (M := E) u.adjoint.toLinearMap (X.adjoint * Y * u).toLinearMap
  rw [htr]
  have h2 : X.adjoint * Y * u * u.adjoint = X.adjoint * Y := by
    rw [mul_assoc, hu.2, mul_one]
  rw [h2]

private lemma frob_continuous : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => frob p.1 p.2) :=
  (evalBasis_continuous.comp continuous_fst).inner (evalBasis_continuous.comp continuous_snd)

private lemma frob_self_continuous : Continuous (fun X : E →L[ℂ] E => frob X X) :=
  evalBasis_continuous.inner evalBasis_continuous

private lemma frob_continuous_right (M : E →L[ℂ] E) : Continuous (fun Z => frob M Z) :=
  continuous_const.inner evalBasis_continuous

private lemma frob_continuous_left (M : E →L[ℂ] E) : Continuous (fun Z => frob Z M) :=
  evalBasis_continuous.inner continuous_const

-- Orthogonal projection onto any ℝ-submodule inside a larger ℝ-submodule
private lemma orthogonal_split (W U : Submodule ℝ (E →L[ℂ] E)) (hWU : W ≤ U) :
    ∀ X ∈ U, ∃ w ∈ W, ∃ y ∈ U, X = w + y ∧ ∀ z ∈ W, frob y z = 0 := by
  intro X hX
  let Wm := W.map (evalBasisLM (E := E))
  have : CompleteSpace Wm := FiniteDimensional.complete ℝ Wm
  let p := Wm.starProjection (evalBasis X)
  have hp_mem : p ∈ Wm := Submodule.starProjection_apply_mem Wm (evalBasis X)
  obtain ⟨w, hwW, hwp⟩ := hp_mem
  refine ⟨w, hwW, X - w, U.sub_mem hX (hWU hwW), by abel, ?_⟩
  intro z hz
  have hz_mem : evalBasis z ∈ Wm := ⟨z, hz, rfl⟩
  have horth : evalBasis X - p ∈ Wmᗮ := Submodule.sub_starProjection_mem_orthogonal (evalBasis X)
  have h1 : @inner ℝ _ _ (evalBasis z) (evalBasis X - p) = 0 := horth (evalBasis z) hz_mem
  have h2 : evalBasis (X - w) = evalBasis X - p := by
    rw [← hwp]
    exact evalBasisLM.map_sub X w
  rw [frob, h2, real_inner_comm]
  exact h1

/-! ### Part 2: Reductive decomposition g = z + s and s = [s, s] -/

private lemma reductive_decomp (g : Submodule ℝ (E →L[ℂ] E))
    (hg_skew : ∀ X ∈ g, IsSkew X)
    (hg_lie : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g) :
    ∃ z s : Submodule ℝ (E →L[ℂ] E),
      (∀ Z ∈ z, Z ∈ g ∧ ∀ X ∈ g, Z * X - X * Z = 0) ∧
      (∀ X ∈ s, X ∈ g) ∧
      (∀ X ∈ g, ∃ Z ∈ z, ∃ S ∈ s, X = Z + S) ∧
      (∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s) ∧
      (s ≤ Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X}) := by
  let z : Submodule ℝ (E →L[ℂ] E) :=
    { carrier := {Z ∈ g | ∀ X ∈ g, Z * X - X * Z = 0}
      add_mem' := fun {a b} ha hb => ⟨g.add_mem ha.1 hb.1, fun X hX => by
        have h1 := ha.2 X hX; have h2 := hb.2 X hX
        calc (a + b) * X - X * (a + b) = (a * X - X * a) + (b * X - X * b) := by noncomm_ring
          _ = 0 := by rw [h1, h2, add_zero]⟩
      zero_mem' := ⟨g.zero_mem, fun _ _ => by simp⟩
      smul_mem' := fun r {a} ha => ⟨g.smul_mem r ha.1, fun X hX => by
        have h := ha.2 X hX
        calc (r • a) * X - X * (r • a) = r • (a * X - X * a) := by
              simp [smul_mul_assoc, mul_smul_comm, smul_sub]
          _ = 0 := by rw [h, smul_zero]⟩ }
  let s : Submodule ℝ (E →L[ℂ] E) :=
    { carrier := {X ∈ g | ∀ Z ∈ z, frob X Z = 0}
      add_mem' := fun {a b} ha hb => ⟨g.add_mem ha.1 hb.1, fun Z hZ => by
        rw [frob_add_left, ha.2 Z hZ, hb.2 Z hZ, add_zero]⟩
      zero_mem' := ⟨g.zero_mem, fun Z _ => by
        have : evalBasis (0 : E →L[ℂ] E) = 0 := evalBasisLM.map_zero
        simp [frob, this]⟩
      smul_mem' := fun r {a} ha => ⟨g.smul_mem r ha.1, fun Z hZ => by
        rw [frob_smul_left, ha.2 Z hZ, mul_zero]⟩ }
  have hz_le : z ≤ g := fun _ h => h.1
  have hs_le : s ≤ g := fun _ h => h.1
  have hsplit : ∀ X ∈ g, ∃ Z ∈ z, ∃ S ∈ s, X = Z + S := by
    intro X hX
    obtain ⟨Z, hZ, S, hSg, hXZS, horth⟩ := orthogonal_split z g hz_le X hX
    exact ⟨Z, hZ, S, ⟨hSg, horth⟩, hXZS⟩
  have hs_lie : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s := by
    intro X hX Y hY
    refine ⟨hg_lie X hX.1 Y hY.1, fun Z hZ => ?_⟩
    rw [frob_ad_invariant (hg_skew X hX.1) (hg_skew Y hY.1)]
    have hYZ : Y * Z - Z * Y = 0 := by
      have hZY := hZ.2 Y hY.1
      calc Y * Z - Z * Y = -(Z * Y - Y * Z) := by abel
        _ = 0 := by rw [hZY, neg_zero]
    rw [hYZ]
    have : evalBasis (0 : E →L[ℂ] E) = 0 := evalBasisLM.map_zero
    simp [frob, this]
  refine ⟨z, s, fun _ h => h, hs_le, hsplit, hs_lie, ?_⟩
  let c : Submodule ℝ (E →L[ℂ] E) :=
    Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X}
  have hc_le : c ≤ s := by
    rw [Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact hs_lie X hX Y hY
  intro X hX
  obtain ⟨C, hC, W, hWs, hXCW, horth⟩ := orthogonal_split c s hc_le X hX
  have hWz : W ∈ z := by
    refine ⟨hWs.1, fun Y hY => ?_⟩
    obtain ⟨Yz, hYz, Ys, hYs, rfl⟩ := hsplit Y hY
    have h1 : W * Yz - Yz * W = 0 := by
      have := hYz.2 W hWs.1
      calc W * Yz - Yz * W = -(Yz * W - W * Yz) := by abel
        _ = 0 := by rw [this, neg_zero]
    have h2 : W * Ys - Ys * W = 0 := by
      rw [← frob_self_eq_zero]
      rw [frob_ad_invariant (hg_skew W hWs.1) (hg_skew Ys hYs.1)]
      exact horth _ (Submodule.subset_span ⟨Ys, hYs, W * Ys - Ys * W, hs_lie W hWs Ys hYs, rfl⟩)
    calc W * (Yz + Ys) - (Yz + Ys) * W
        = (W * Yz - Yz * W) + (W * Ys - Ys * W) := by noncomm_ring
      _ = 0 := by rw [h1, h2, add_zero]
  have hW0 : W = 0 := frob_self_eq_zero.mp (hWs.2 W hWz)
  rw [hXCW, hW0, add_zero]
  exact hC

/-! ### Part 3: Determinant on invariant subspaces, Trotter formula, and Schur's lemma -/

private lemma restrict_trace_zero_of_comm_span
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_comm : s ≤ Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X})
    (V : Submodule ℂ E) (hV : ∀ X ∈ s, ∀ v ∈ V, X v ∈ V)
    (X : E →L[ℂ] E) (hX : X ∈ s) :
    LinearMap.trace ℂ V (X.toLinearMap.restrict (fun v hv => hV X hX v hv)) = 0 := by
  have hX' := hs_comm hX
  have hres : ∃ hT : ∀ v ∈ V, X v ∈ V, LinearMap.trace ℂ V (X.toLinearMap.restrict hT) = 0 := by
    refine Submodule.span_induction (p := fun T _ =>
      ∃ hT : ∀ v ∈ V, T v ∈ V, LinearMap.trace ℂ V (T.toLinearMap.restrict hT) = 0)
      (mem := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        have hAB : ∀ v ∈ V, (A * B - B * A) v ∈ V := fun v hv =>
          V.sub_mem (hV A hA _ (hV B hB v hv)) (hV B hB _ (hV A hA v hv))
        refine ⟨hAB, ?_⟩
        let fA := A.toLinearMap.restrict (fun v hv => hV A hA v hv)
        let fB := B.toLinearMap.restrict (fun v hv => hV B hB v hv)
        have heq : (A * B - B * A).toLinearMap.restrict hAB = fA * fB - fB * fA := by
          ext ⟨v, hv⟩; simp [fA, fB]
        rw [heq, map_sub, LinearMap.trace_mul_comm, sub_self])
      (zero := by
        refine ⟨fun _ _ => V.zero_mem, ?_⟩
        have heq : (0 : E →L[ℂ] E).toLinearMap.restrict (p := V) (fun _ _ => V.zero_mem) = 0 := by
          ext ⟨v, hv⟩; simp
        rw [heq, map_zero])
      (add := by
        rintro A B _ _ ⟨hA, trA⟩ ⟨hB, trB⟩
        have hAB : ∀ v ∈ V, (A + B) v ∈ V := fun v hv => V.add_mem (hA v hv) (hB v hv)
        refine ⟨hAB, ?_⟩
        have heq : (A + B).toLinearMap.restrict hAB =
            A.toLinearMap.restrict hA + B.toLinearMap.restrict hB := by
          ext ⟨v, hv⟩; simp
        rw [heq, map_add, trA, trB, add_zero])
      (smul := by
        rintro r A _ ⟨hA, trA⟩
        have hrA : ∀ v ∈ V, (r • A) v ∈ V := fun v hv => by
          change (r : ℂ) • A v ∈ V; exact V.smul_mem (r : ℂ) (hA v hv)
        refine ⟨hrA, ?_⟩
        have heq : (r • A).toLinearMap.restrict hrA = (r : ℂ) • A.toLinearMap.restrict hA := by
          ext ⟨v, hv⟩; rfl
        rw [heq, map_smul, trA, smul_zero])
      hX'
  obtain ⟨_, htr⟩ := hres
  exact htr

private lemma exp_mapsTo_invariant {X : E →L[ℂ] E} {V : Submodule ℂ E}
    (hV : ∀ v ∈ V, X v ∈ V) : ∀ v ∈ V, NormedSpace.exp X v ∈ V := by
  intro v hv
  have hpow : ∀ n : ℕ, (X ^ n) v ∈ V := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ']
      exact hV _ ih
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (X ^ n) v)) (NormedSpace.exp X v) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map
      (ContinuousLinearMap.apply ℂ E v) (ContinuousLinearMap.apply ℂ E v).continuous
    exact h1.congr_fun fun n => by simp [ContinuousLinearMap.apply_apply]
  have hclosed : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  refine hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun s => ?_)
  exact V.sum_mem fun n _ => V.smul_mem _ (hpow n)

private lemma exp_apply_eigenvector {X : E →L[ℂ] E} {v : E} {μ : ℂ} (h : X v = μ • v) :
    NormedSpace.exp X v = Complex.exp μ • v := by
  have hpow : ∀ n : ℕ, (X ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * μ ^ n) • v) (NormedSpace.exp X v) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map
      (ContinuousLinearMap.apply ℂ E v) (ContinuousLinearMap.apply ℂ E v).continuous
    refine h0.congr_fun fun n => ?_
    simp [hpow n, smul_smul]
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * μ ^ n) • v) (Complex.exp μ • v) := by
    have h0 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * μ ^ n) (Complex.exp μ) := by
      simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
    exact h0.smul_const v
  exact h1.unique h2

private noncomputable def detOn (V : Submodule ℂ E) (g : E →L[ℂ] E) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin (Module.finrank ℂ V) =>
    @inner ℂ E _ (stdOrthonormalBasis ℂ V i : E) (g (stdOrthonormalBasis ℂ V j : E)))

private lemma detOn_continuous (V : Submodule ℂ E) :
    Continuous (detOn V) := by
  have hfn : detOn V = fun g => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (Module.finrank ℂ V),
        @inner ℂ E _ (stdOrthonormalBasis ℂ V (σ i) : E) (g (stdOrthonormalBasis ℂ V i : E)) := by
    ext g
    unfold detOn
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  exact continuous_const.inner ((ContinuousLinearMap.apply ℂ E _).continuous)

private lemma detOn_eq_det (V : Submodule ℂ E) (g : E →L[ℂ] E) (hg : ∀ v ∈ V, g v ∈ V) :
    detOn V g = LinearMap.det (g.toLinearMap.restrict hg) := by
  let hb := stdOrthonormalBasis ℂ V
  rw [← LinearMap.det_toMatrix hb.toBasis]
  unfold detOn
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, hb.coe_toBasis, hb.coe_toBasis_repr_apply,
    hb.repr_apply_apply]
  rfl

private lemma detOn_exp_eq_one_of_trace_zero {X : E →L[ℂ] E} (hX : IsSkew X)
    (V : Submodule ℂ E) (hV : ∀ v ∈ V, X v ∈ V)
    (htr : LinearMap.trace ℂ V (X.toLinearMap.restrict hV) = 0) :
    detOn V (NormedSpace.exp X) = 1 := by
  have hExpV := exp_mapsTo_invariant hV
  rw [detOn_eq_det V (NormedSpace.exp X) hExpV]
  let T : V →ₗ[ℂ] V := Complex.I • (X.toLinearMap.restrict hV)
  have hTsym : T.IsSymmetric := by
    intro u v
    change @inner ℂ E _ (Complex.I • X u) v = @inner ℂ E _ u (Complex.I • X v)
    rw [inner_smul_left, inner_smul_right, Complex.conj_I,
      ← ContinuousLinearMap.adjoint_inner_right, hX]
    simp [inner_neg_right]
  let d := Module.finrank ℂ V
  let e := hTsym.eigenvectorBasis (rfl : Module.finrank ℂ V = d)
  let lam := hTsym.eigenvalues (rfl : Module.finrank ℂ V = d)
  have heig : ∀ i : Fin d, X (e i : E) = (-Complex.I * (lam i : ℂ)) • (e i : E) := by
    intro i
    have h1 : T (e i) = (lam i : ℂ) • e i := hTsym.apply_eigenvectorBasis rfl i
    have h2 : Complex.I • X (e i : E) = (lam i : ℂ) • (e i : E) := congrArg Subtype.val h1
    calc X (e i : E) = (-Complex.I) • (Complex.I • X (e i : E)) := by
          rw [smul_smul]; simp
      _ = (-Complex.I) • ((lam i : ℂ) • (e i : E)) := by rw [h2]
      _ = (-Complex.I * (lam i : ℂ)) • (e i : E) := by rw [smul_smul]
  have hmat_X : LinearMap.toMatrix e.toBasis e.toBasis (X.toLinearMap.restrict hV) =
      Matrix.diagonal (fun i => -Complex.I * (lam i : ℂ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e.coe_toBasis,
      e.coe_toBasis_repr_apply, e.repr_apply_apply]
    have hinner : @inner ℂ V _ (e i) ((X.toLinearMap.restrict hV) (e j)) =
        @inner ℂ E _ (e i : E) (X (e j : E)) := rfl
    rw [hinner, heig j, inner_smul_right]
    have h0 : @inner ℂ E _ (e i : E) (e j : E) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp e.orthonormal i j
    rw [h0]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hmat_exp : LinearMap.toMatrix e.toBasis e.toBasis ((NormedSpace.exp X).toLinearMap.restrict hExpV) =
      Matrix.diagonal (fun i => Complex.exp (-Complex.I * (lam i : ℂ))) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e.coe_toBasis,
      e.coe_toBasis_repr_apply, e.repr_apply_apply]
    have hinner : @inner ℂ V _ (e i) (((NormedSpace.exp X).toLinearMap.restrict hExpV) (e j)) =
        @inner ℂ E _ (e i : E) (NormedSpace.exp X (e j : E)) := rfl
    rw [hinner, exp_apply_eigenvector (heig j), inner_smul_right]
    have h0 : @inner ℂ E _ (e i : E) (e j : E) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp e.orthonormal i j
    rw [h0]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hsum_lam : (∑ i : Fin d, -Complex.I * (lam i : ℂ)) = 0 := by
    have h1 := LinearMap.trace_eq_matrix_trace ℂ e.toBasis (X.toLinearMap.restrict hV)
    rw [hmat_X, Matrix.trace_diagonal] at h1
    rw [← h1, htr]
  rw [← LinearMap.det_toMatrix e.toBasis, hmat_exp, Matrix.det_diagonal,
    ← Complex.exp_sum, hsum_lam, Complex.exp_zero]

private lemma norm_exp_sub_one_add_le {x : E →L[ℂ] E} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • x ^ n)) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hshift : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2)))
      (NormedSpace.exp x - (1 + x)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using h2
  have hgeom : HasSum (fun k : ℕ => (‖x‖ ^ 2) * ((1 / 2 : ℝ) ^ (k + 1))) (‖x‖ ^ 2) := by
    have h0 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hg' := hg.mul_left (1 / 2 : ℝ)
      have hfun : (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) := by
        ext k; ring
      rw [hfun] at hg'
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 by norm_num] at hg'
      exact hg'
    simpa using h0.mul_left (‖x‖ ^ 2)
  have hfac_nat : ∀ k : ℕ, 2 ^ (k + 1) ≤ (k + 2).factorial := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      calc 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
        _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih
        _ = (k + 1 + 2).factorial := rfl
  rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm hshift.summable.norm) ?_
  refine Summable.tsum_le_tsum (fun k => ?_) hshift.summable.norm hgeom.summable
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ 2 := by
    calc ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
      _ = ‖x‖ ^ 2 * ‖x‖ ^ k := by ring
      _ ≤ ‖x‖ ^ 2 * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg x) hx
      _ = ‖x‖ ^ 2 := mul_one _
  have hfac : (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast hfac_nat k
  have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) hfac
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖x ^ (k + 2)‖
      ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖x‖ ^ 2 :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := mul_comm _ _

private lemma norm_pow_sub_pow_le {u v : E →L[ℂ] E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m : ℕ) :
    ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : u ^ (m + 1) - v ^ (m + 1) = u * (u ^ m - v ^ m) + (u - v) * v ^ m := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    calc ‖u * (u ^ m - v ^ m) + (u - v) * v ^ m‖
        ≤ ‖u * (u ^ m - v ^ m)‖ + ‖(u - v) * v ^ m‖ := norm_add_le _ _
      _ ≤ ‖u‖ * ‖u ^ m - v ^ m‖ + ‖u - v‖ * ‖v ^ m‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ((m : ℝ) * ‖u - v‖) + ‖u - v‖ * 1 := by
          gcongr
          exact norm_pow_le_one_of_norm_le_one hv m
      _ = (m : ℝ) * ‖u - v‖ + ‖u - v‖ := by ring
where
  norm_pow_le_one_of_norm_le_one {a : E →L[ℂ] E} (ha : ‖a‖ ≤ 1) : ∀ k : ℕ, ‖a ^ k‖ ≤ 1
    | 0 => by
        by_cases hE : Nontrivial E
        · simp [ContinuousLinearMap.norm_id]
        · rw [not_nontrivial_iff_subsingleton] at hE
          have : (1 : E →L[ℂ] E) = 0 := Subsingleton.elim _ _
          simp [this]
    | k + 1 => le_trans (norm_pow_le' a (Nat.succ_pos k)) (pow_le_one₀ (norm_nonneg a) ha)

private lemma trotter_tendsto (X Y : E →L[ℂ] E) (hX : IsSkew X) (hY : IsSkew Y) (t : ℝ) :
    Tendsto (fun m : ℕ =>
      (NormedSpace.exp ((t / (m : ℝ)) • X) * NormedSpace.exp ((t / (m : ℝ)) • Y)) ^ m)
      atTop (𝓝 (NormedSpace.exp (t • (X + Y)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := |t| * (‖X‖ + ‖Y‖)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * M) (6 * M ^ 2 / ε))
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hm
  let a : E →L[ℂ] E := (t / (m : ℝ)) • X
  let b : E →L[ℂ] E := (t / (m : ℝ)) • Y
  have ha_skew : IsSkew a := isSkew_smul _ hX
  have hb_skew : IsSkew b := isSkew_smul _ hY
  have ha_le : ‖a‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmpos]
    have hM : 2 * M < (m : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) hmN
    have : |t| * ‖X‖ ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, norm_nonneg Y]
    rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]; linarith
  have hb_le : ‖b‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmpos]
    have hM : 2 * M < (m : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) hmN
    have : |t| * ‖Y‖ ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, norm_nonneg X]
    rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]; linarith
  have hab_le : ‖a + b‖ ≤ 1 := by
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ 1 / 2 + 1 / 2 := add_le_add ha_le hb_le
      _ = 1 := by norm_num
  have h1 : ‖NormedSpace.exp a - (1 + a)‖ ≤ ‖a‖ ^ 2 := norm_exp_sub_one_add_le (by linarith)
  have h2 : ‖NormedSpace.exp b - (1 + b)‖ ≤ ‖b‖ ^ 2 := norm_exp_sub_one_add_le (by linarith)
  have h3 : ‖NormedSpace.exp (a + b) - (1 + (a + b))‖ ≤ ‖a + b‖ ^ 2 := norm_exp_sub_one_add_le hab_le
  have hub : ‖NormedSpace.exp b‖ ≤ 1 := isUnitary_norm_le_one (exp_isUnitary hb_skew)
  have h1a : ‖(1 : E →L[ℂ] E) + a‖ ≤ 3 / 2 := by
    calc ‖(1 : E →L[ℂ] E) + a‖ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := add_le_add (isUnitary_norm_le_one isUnitary_one) ha_le
      _ = 3 / 2 := by norm_num
  have hstep : ‖NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b)‖ ≤
      6 * (‖a‖ + ‖b‖) ^ 2 := by
    have hdecomp : NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b) =
        (NormedSpace.exp a - (1 + a)) * NormedSpace.exp b +
        (1 + a) * (NormedSpace.exp b - (1 + b)) +
        a * b - (NormedSpace.exp (a + b) - (1 + (a + b))) := by noncomm_ring
    rw [hdecomp]
    have ht1 : ‖(NormedSpace.exp a - (1 + a)) * NormedSpace.exp b‖ ≤ ‖a‖ ^ 2 := by
      calc _ ≤ ‖NormedSpace.exp a - (1 + a)‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
        _ ≤ ‖a‖ ^ 2 * 1 := mul_le_mul h1 hub (norm_nonneg _) (by positivity)
        _ = ‖a‖ ^ 2 := mul_one _
    have ht2 : ‖(1 + a) * (NormedSpace.exp b - (1 + b))‖ ≤ (3 / 2) * ‖b‖ ^ 2 := by
      calc _ ≤ ‖(1 : E →L[ℂ] E) + a‖ * ‖NormedSpace.exp b - (1 + b)‖ := norm_mul_le _ _
        _ ≤ (3 / 2) * ‖b‖ ^ 2 := mul_le_mul h1a h2 (norm_nonneg _) (by positivity)
    have ht3 : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
    have ht4 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      have := norm_add_le a b
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    calc ‖(NormedSpace.exp a - (1 + a)) * NormedSpace.exp b +
            (1 + a) * (NormedSpace.exp b - (1 + b)) +
            a * b - (NormedSpace.exp (a + b) - (1 + (a + b)))‖
        ≤ ‖(NormedSpace.exp a - (1 + a)) * NormedSpace.exp b +
            (1 + a) * (NormedSpace.exp b - (1 + b)) + a * b‖ +
          ‖NormedSpace.exp (a + b) - (1 + (a + b))‖ := norm_sub_le _ _
      _ ≤ ‖(NormedSpace.exp a - (1 + a)) * NormedSpace.exp b +
            (1 + a) * (NormedSpace.exp b - (1 + b))‖ + ‖a * b‖ +
          ‖NormedSpace.exp (a + b) - (1 + (a + b))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(NormedSpace.exp a - (1 + a)) * NormedSpace.exp b‖ +
          ‖(1 + a) * (NormedSpace.exp b - (1 + b))‖ + ‖a * b‖ +
          ‖NormedSpace.exp (a + b) - (1 + (a + b))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ ^ 2 + (3 / 2) * ‖b‖ ^ 2 + ‖a‖ * ‖b‖ + (‖a‖ + ‖b‖) ^ 2 := by linarith
      _ ≤ 6 * (‖a‖ + ‖b‖) ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hv_pow : (NormedSpace.exp (a + b)) ^ m = NormedSpace.exp (t • (X + Y)) := by
    rw [← exp_nat_smul]
    congr 1
    dsimp [a, b]
    rw [← smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt hmpos)]
  rw [dist_eq_norm, ← hv_pow]
  have hu_le : ‖NormedSpace.exp a * NormedSpace.exp b‖ ≤ 1 :=
    isUnitary_norm_le_one (isUnitary_mul (exp_isUnitary ha_skew) (exp_isUnitary hb_skew))
  have hv_le : ‖NormedSpace.exp (a + b)‖ ≤ 1 :=
    isUnitary_norm_le_one (exp_isUnitary (isSkew_add ha_skew hb_skew))
  have hsum_ab : ‖a‖ + ‖b‖ = M / (m : ℝ) := by
    dsimp [a, b, M]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmpos]
    ring
  calc ‖(NormedSpace.exp a * NormedSpace.exp b) ^ m - (NormedSpace.exp (a + b)) ^ m‖
      ≤ (m : ℝ) * ‖NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b)‖ :=
        norm_pow_sub_pow_le hu_le hv_le m
    _ ≤ (m : ℝ) * (6 * (M / (m : ℝ)) ^ 2) := by rw [← hsum_ab]; gcongr
    _ = 6 * M ^ 2 / (m : ℝ) := by field_simp
    _ < ε := by
        have hM2 : 6 * M ^ 2 / ε < (m : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) hmN
        rw [div_lt_iff₀ hmpos]
        rw [div_lt_iff₀ hε] at hM2
        linarith

private lemma ad_exp_mem_subspace (s : Submodule ℝ (E →L[ℂ] E))
    (hs_lie : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    {Y X : E →L[ℂ] E} (hY : Y ∈ s) (hX : X ∈ s) :
    NormedSpace.exp Y * X * NormedSpace.exp (-Y) ∈ s := by
  let adY : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    ContinuousLinearMap.mk
      { toFun := fun Z => Y * Z - Z * Y
        map_add' := fun a b => by noncomm_ring
        map_smul' := fun r a => by simp [smul_mul_assoc, mul_smul_comm, smul_sub] }
      ((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const))
  have had_mem : ∀ n : ℕ, (adY ^ n) X ∈ s := by
    intro n
    induction n with
    | zero => simpa using hX
    | succ n ih =>
      rw [pow_succ']
      exact hs_lie Y hY _ ih
  have hexp_ad_mem : NormedSpace.exp adY X ∈ s := by
    have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (adY ^ n) X)) (NormedSpace.exp adY X) := by
      have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) adY).map
        (ContinuousLinearMap.apply ℝ (E →L[ℂ] E) X)
        (ContinuousLinearMap.apply ℝ (E →L[ℂ] E) X).continuous
      exact h0.congr_fun fun n => by simp [ContinuousLinearMap.apply_apply]
    have hclosed : IsClosed (s : Set (E →L[ℂ] E)) := s.closed_of_finiteDimensional
    refine hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun F => ?_)
    exact s.sum_mem fun n _ => s.smul_mem _ (had_mem n)
  -- Show exp (-tY) * (exp (t • adY) X) * exp (tY) is constant in t!
  let φ : ℝ → E →L[ℂ] E := fun t =>
    NormedSpace.exp ((-t) • Y) * (NormedSpace.exp (t • adY) X) * NormedSpace.exp (t • Y)
  have hderiv : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • Y))
        (NormedSpace.exp ((-t) • Y) * (-Y)) t := by
      have hneg := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) t
      have hfun : (fun r : ℝ => NormedSpace.exp (r • (-Y))) = fun r : ℝ => NormedSpace.exp ((-r) • Y) := by
        ext r; simp [neg_smul, smul_neg]
      rw [hfun, smul_neg, ← neg_smul] at hneg
      exact hneg
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • adY) X)
        (adY (NormedSpace.exp (t • adY) X)) t := by
      have h0 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) adY t).clm_apply (hasDerivAt_const t X)
      simpa using h0
    have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y))
        (NormedSpace.exp (t • Y) * Y) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) Y t
    have h123 := (h1.mul h2).mul h3
    refine h123.congr_deriv ?_
    set A := NormedSpace.exp ((-t) • Y)
    set B := NormedSpace.exp (t • adY) X
    set C := NormedSpace.exp (t • Y)
    have hCY : C * Y = Y * C := (Commute.smul_left (Commute.refl Y) t).exp_left.eq
    change (A * (-Y) * B + A * (Y * B - B * Y)) * C + A * B * (C * Y) = 0
    rw [hCY]
    noncomm_ring
  have hconst : φ 1 = φ 0 := is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) 1 0
  have hφ0 : φ 0 = X := by
    dsimp [φ]
    rw [neg_zero, zero_smul ℝ Y, zero_smul ℝ adY, NormedSpace.exp_zero, NormedSpace.exp_zero,
      one_mul, mul_one]
    rfl
  have hφ1 : φ 1 = NormedSpace.exp (-Y) * (NormedSpace.exp adY X) * NormedSpace.exp Y := by
    simp [φ]
  have hEq : NormedSpace.exp Y * X * NormedSpace.exp (-Y) = NormedSpace.exp adY X := by
    have h := hφ1.symm.trans (hconst.trans hφ0)
    have hl : NormedSpace.exp Y * NormedSpace.exp (-Y) = 1 := by
      rw [← exp_add_comm (Commute.neg_right (Commute.refl Y))]; simp [NormedSpace.exp_zero]
    have hr : NormedSpace.exp (-Y) * NormedSpace.exp Y = 1 := by
      rw [← exp_add_comm (Commute.neg_left (Commute.refl Y))]; simp [NormedSpace.exp_zero]
    calc NormedSpace.exp Y * X * NormedSpace.exp (-Y)
        = NormedSpace.exp Y * (NormedSpace.exp (-Y) * (NormedSpace.exp adY X) * NormedSpace.exp Y) *
            NormedSpace.exp (-Y) := by rw [h]
      _ = (NormedSpace.exp Y * NormedSpace.exp (-Y)) * (NormedSpace.exp adY X) *
            (NormedSpace.exp Y * NormedSpace.exp (-Y)) := by simp [mul_assoc]
      _ = NormedSpace.exp adY X := by rw [hl, one_mul, mul_one]
  rw [hEq]
  exact hexp_ad_mem

-- Inductive Schur's lemma: any W commuting with s whose 1-parameter group lies in K vanishes on E!
private lemma schur_vanish
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (hs_comm : s ≤ Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X})
    (K : Set (E →L[ℂ] E))
    (hK_det : ∀ (V : Submodule ℂ E), (∀ X ∈ s, ∀ v ∈ V, X v ∈ V) →
      ∀ g ∈ K, (∀ v ∈ V, g v ∈ V) ∧ detOn V g = 1)
    (W : E →L[ℂ] E) (hWK : ∀ t : ℝ, NormedSpace.exp (t • W) ∈ K)
    (hWcomm : ∀ X ∈ s, W * X - X * W = 0) :
    W = 0 := by
  have hmain : ∀ n : ℕ, ∀ (V : Submodule ℂ E), Module.finrank ℂ V ≤ n →
      (∀ X ∈ s, ∀ v ∈ V, X v ∈ V) → ∀ v ∈ V, W v = 0 := by
    intro n
    induction n with
    | zero =>
      intro V hdim _ v hv
      have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
      rw [hbot, Submodule.mem_bot] at hv
      rw [hv, map_zero]
    | succ n ih =>
      intro V hdim hV
      by_cases hbot : V = ⊥
      · intro v hv; rw [hbot, Submodule.mem_bot] at hv; rw [hv, map_zero]
      by_cases hred : ∃ U : Submodule ℂ E, U ≠ ⊥ ∧ U < V ∧ ∀ X ∈ s, ∀ u ∈ U, X u ∈ U
      · obtain ⟨U, hUbot, hUV, hUs⟩ := hred
        let U' : Submodule ℂ E := V ⊓ Uᗮ
        have hU's : ∀ X ∈ s, ∀ u ∈ U', X u ∈ U' := by
          intro X hX u ⟨huV, huO⟩
          refine ⟨hV X hX u huV, fun y hy => ?_⟩
          rw [← ContinuousLinearMap.adjoint_inner_left, hs_skew X hX, ContinuousLinearMap.neg_apply,
            inner_neg_left]
          have := huO (X y) (hUs X hX y hy)
          rw [this, neg_zero]
        have hdimU : Module.finrank ℂ U ≤ n := by
          have := Submodule.finrank_lt_finrank_of_lt hUV
          omega
        have hdimU' : Module.finrank ℂ U' ≤ n := by
          have hlt : U' < V := lt_of_le_of_ne inf_le_left (fun heq => by
            have hle : V ≤ Uᗮ := heq ▸ inf_le_right
            have hUU : U ≤ Uᗮ := le_trans hUV.le hle
            have hbot' : U = ⊥ := by
              rw [Submodule.eq_bot_iff]
              intro u hu
              have : @inner ℂ E _ u u = 0 := hUU hu u hu
              exact inner_self_eq_zero.mp this
            exact hUbot hbot')
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        have hsup : U ⊔ U' = V := by
          apply le_antisymm (sup_le hUV.le inf_le_left)
          intro v hv
          have : CompleteSpace U := FiniteDimensional.complete ℂ U
          let u1 : E := U.starProjection v
          have hu1U : u1 ∈ U := Submodule.starProjection_apply_mem U v
          have hu1V : u1 ∈ V := hUV.le hu1U
          have hu2 : v - u1 ∈ U' :=
            ⟨V.sub_mem hv hu1V, Submodule.sub_starProjection_mem_orthogonal v⟩
          have heq : v = u1 + (v - u1) := by abel
          rw [heq]
          exact Submodule.add_mem_sup hu1U hu2
        intro v hv
        rw [← hsup] at hv
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add, ih U hdimU hUs u1 hu1, ih U' hdimU' hU's u2 hu2, add_zero]
      · -- V is s-irreducible and V ≠ ⊥!
        push Not at hred
        have hWV : ∀ v ∈ V, W v ∈ V := by
          intro v hv
          have hcurve : ∀ t : ℝ, NormedSpace.exp (t • W) v ∈ V :=
            fun t => (hK_det V hV _ (hWK t)).1 v hv
          have hder_op : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • W)) W 0 := by
            have h0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) W (0 : ℝ)
            simpa [zero_smul, NormedSpace.exp_zero] using h0
          have hlim_op : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • W) - 1)) (𝓝[≠] 0) (𝓝 W) := by
            simpa [zero_smul, NormedSpace.exp_zero] using hder_op.tendsto_slope_zero
          have hlim : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • W) v - v)) (𝓝[≠] 0) (𝓝 (W v)) := by
            have h1 := ((ContinuousLinearMap.apply ℂ E v).continuous.continuousAt.tendsto).comp hlim_op
            refine h1.congr fun t => ?_
            simp [ContinuousLinearMap.apply_apply]
          have hclosed : IsClosed (V : Set E) := V.closed_of_finiteDimensional
          refine hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t => ?_)
          have hsm : t⁻¹ • (NormedSpace.exp (t • W) v - v) =
              ((t⁻¹ : ℝ) : ℂ) • (NormedSpace.exp (t • W) v - v) := rfl
          rw [hsm]
          exact V.smul_mem _ (V.sub_mem (hcurve t) hv)
        haveI : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hbot
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (W.toLinearMap.restrict hWV)
        let U : Submodule ℂ E := (Module.End.eigenspace (W.toLinearMap.restrict hWV) μ).map V.subtype
        have hU_le : U ≤ V := by
          rintro _ ⟨⟨u, hu⟩, _, rfl⟩; exact hu
        have hU_ne : U ≠ ⊥ := by
          intro hbotU
          apply hμ
          rw [Submodule.eq_bot_iff]
          intro u hu
          have : (u : E) ∈ U := ⟨u, hu, rfl⟩
          rw [hbotU] at this
          exact Subtype.ext (by simpa using this)
        have hUs : ∀ X ∈ s, ∀ u ∈ U, X u ∈ U := by
          rintro X hX _ ⟨⟨u, huV⟩, huEig, rfl⟩
          refine ⟨⟨X u, hV X hX u huV⟩, ?_, rfl⟩
          change ⟨X u, hV X hX u huV⟩ ∈ Module.End.eigenspace (W.toLinearMap.restrict hWV) μ
          rw [Module.End.mem_eigenspace_iff]
          have huEig' : (W.toLinearMap.restrict hWV) ⟨u, huV⟩ = μ • ⟨u, huV⟩ :=
            Module.End.mem_eigenspace_iff.mp huEig
          apply Subtype.ext
          change W (X u) = μ • X u
          have hWXu : W (X u) = X (W u) := by
            have h0 := congrArg (fun T : E →L[ℂ] E => T u) (hWcomm X hX)
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
              ContinuousLinearMap.zero_apply] at h0
            exact sub_eq_zero.mp h0
          have hWu : W u = μ • u := congrArg Subtype.val huEig'
          rw [hWXu, hWu, map_smul]
        have hUV : U = V := by
          by_contra hne
          obtain ⟨X, hX, u, hu, hnot⟩ := hred U hU_ne (lt_of_le_of_ne hU_le hne)
          exact hnot (hUs X hX u hu)
        have hWscalar : ∀ v ∈ V, W v = μ • v := by
          intro v hv
          rw [← hUV] at hv
          obtain ⟨⟨u, huV⟩, huEig, rfl⟩ := hv
          exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp huEig)
        have hdet_eq : ∀ t : ℝ, Complex.exp ((t : ℂ) * (Module.finrank ℂ V : ℂ) * μ) = 1 := by
          intro t
          have h1 := (hK_det V hV _ (hWK t)).2
          rw [detOn_eq_det V _ (hK_det V hV _ (hWK t)).1] at h1
          have hres : (NormedSpace.exp (t • W)).toLinearMap.restrict (hK_det V hV _ (hWK t)).1 =
              Complex.exp ((t : ℂ) * μ) • LinearMap.id := by
            ext ⟨v, hv⟩
            change NormedSpace.exp (t • W) v = Complex.exp ((t : ℂ) * μ) • v
            have htW : (t • W) v = ((t : ℂ) * μ) • v := by
              change (t : ℂ) • W v = _
              rw [hWscalar v hv, smul_smul]
            exact exp_apply_eigenvector htW
          rw [hres, LinearMap.det_smul, LinearMap.det_id, mul_one, ← Complex.exp_nat_mul] at h1
          convert h1 using 2; ring
        have hder0 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (Module.finrank ℂ V : ℂ) * μ))
            ((Module.finrank ℂ V : ℂ) * μ) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * ((Module.finrank ℂ V : ℂ) * μ))
              ((Module.finrank ℂ V : ℂ) * μ) 0 := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const ((Module.finrank ℂ V : ℂ) * μ)
          have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * ((Module.finrank ℂ V : ℂ) * μ)))
              (Complex.exp ((0 : ℝ) * ((Module.finrank ℂ V : ℂ) * μ)) * ((Module.finrank ℂ V : ℂ) * μ)) 0 :=
            (Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin
          convert hexp using 1
          · ext t; congr 1; ring
          · simp
        have hder_zero : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (Module.finrank ℂ V : ℂ) * μ))
            0 0 := by
          have := hasDerivAt_const (0 : ℝ) (1 : ℂ)
          exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hdet_eq)
        have hprod0 : (Module.finrank ℂ V : ℂ) * μ = 0 := hder0.unique hder_zero
        have hdim_pos : (Module.finrank ℂ V : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Module.finrank_pos_iff.mpr inferInstance))
        have hμ0 : μ = 0 := (mul_eq_zero.mp hprod0).resolve_left hdim_pos
        intro v hv
        rw [hWscalar v hv, hμ0, zero_smul]
  apply ContinuousLinearMap.ext
  intro v
  exact hmain (Module.finrank ℂ E) ⊤ (le_of_eq (finrank_top ℂ E)) (fun _ _ _ _ => trivial) v trivial

/-! ### Part 4: Local exponential surjectivity (no matrix logarithm needed) -/

private lemma unitary_eq_of_sub_adjoint_eq {u g : E →L[ℂ] E}
    (hu : IsUnitary u) (hg : IsUnitary g)
    (hu1 : ‖u - 1‖ < 1 / 2) (hg1 : ‖g - 1‖ < 1 / 2)
    (heq : u - u.adjoint = g - g.adjoint) : u = g := by
  set A := u - 1
  set B := g - 1
  have hA : A + A.adjoint = -(A.adjoint * A) := by
    have h1 : (1 + A).adjoint * (1 + A) = 1 := by
      simpa [A] using hu.1
    simp only [map_add, ContinuousLinearMap.adjoint_one] at h1
    have h2 : 1 + A + A.adjoint + A.adjoint * A = 1 := by
      calc 1 + A + A.adjoint + A.adjoint * A = (1 + A.adjoint) * (1 + A) := by noncomm_ring
        _ = 1 := h1
    calc A + A.adjoint = (1 + A + A.adjoint + A.adjoint * A) - 1 - A.adjoint * A := by abel
      _ = -(A.adjoint * A) := by rw [h2]; abel
  have hB : B + B.adjoint = -(B.adjoint * B) := by
    have h1 : (1 + B).adjoint * (1 + B) = 1 := by
      simpa [B] using hg.1
    simp only [map_add, ContinuousLinearMap.adjoint_one] at h1
    have h2 : 1 + B + B.adjoint + B.adjoint * B = 1 := by
      calc 1 + B + B.adjoint + B.adjoint * B = (1 + B.adjoint) * (1 + B) := by noncomm_ring
        _ = 1 := h1
    calc B + B.adjoint = (1 + B + B.adjoint + B.adjoint * B) - 1 - B.adjoint * B := by abel
      _ = -(B.adjoint * B) := by rw [h2]; abel
  have hsub : A - A.adjoint = B - B.adjoint := by
    have h1 : A - A.adjoint = u - u.adjoint := by
      dsimp [A]; rw [map_sub, ContinuousLinearMap.adjoint_one]; abel
    have h2 : B - B.adjoint = g - g.adjoint := by
      dsimp [B]; rw [map_sub, ContinuousLinearMap.adjoint_one]; abel
    rw [h1, h2, heq]
  have h2AB : (2 : ℝ) • (A - B) = B.adjoint * (B - A) + (B - A).adjoint * A := by
    have h1 : (A + A.adjoint) - (B + B.adjoint) + (A - A.adjoint) - (B - B.adjoint) =
        (2 : ℝ) • (A - B) := by
      rw [two_smul]; abel
    rw [← h1, hsub, add_sub_cancel_right, hA, hB]
    simp only [map_sub]
    noncomm_ring
  have hnorm : 2 * ‖A - B‖ ≤ (‖B‖ + ‖A‖) * ‖A - B‖ := by
    have h1 : ‖(2 : ℝ) • (A - B)‖ = 2 * ‖A - B‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [← h1, h2AB]
    calc ‖B.adjoint * (B - A) + (B - A).adjoint * A‖
        ≤ ‖B.adjoint * (B - A)‖ + ‖(B - A).adjoint * A‖ := norm_add_le _ _
      _ ≤ ‖B.adjoint‖ * ‖B - A‖ + ‖(B - A).adjoint‖ * ‖A‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖B‖ * ‖A - B‖ + ‖A - B‖ * ‖A‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map,
            norm_sub_rev B A]
      _ = (‖B‖ + ‖A‖) * ‖A - B‖ := by ring
  have hAB0 : ‖A - B‖ = 0 := by nlinarith [norm_nonneg (A - B)]
  have hAB : A = B := sub_eq_zero.mp (norm_eq_zero.mp hAB0)
  dsimp [A, B] at hAB
  exact sub_left_inj.mp hAB

private lemma norm_pow_sub_pow_bound {x y : E →L[ℂ] E} {r : ℝ} (hr : 0 ≤ r)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖x - y‖ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hsplit : x ^ (m + 2) - y ^ (m + 2) =
          x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by
        have hx2 : x ^ (m + 2) = x * x ^ (m + 1) := pow_succ' x (m + 1)
        have hy2 : y ^ (m + 2) = y * y ^ (m + 1) := pow_succ' y (m + 1)
        rw [hx2, hy2]
        generalize x ^ (m + 1) = xp; generalize y ^ (m + 1) = yp
        noncomm_ring
      rw [hsplit]
      have h1 : ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ ≤ r * ((m + 1 : ℝ) * r ^ m * ‖x - y‖) := by
        calc ‖x * (x ^ (m + 1) - y ^ (m + 1))‖
            ≤ ‖x‖ * ‖x ^ (m + 1) - y ^ (m + 1)‖ := norm_mul_le _ _
          _ ≤ r * ((m + 1 : ℝ) * r ^ m * ‖x - y‖) := by
              have := ih (by omega)
              exact mul_le_mul hx (by simpa using this) (norm_nonneg _) hr
      have h2 : ‖(x - y) * y ^ (m + 1)‖ ≤ ‖x - y‖ * r ^ (m + 1) := by
        calc ‖(x - y) * y ^ (m + 1)‖ ≤ ‖x - y‖ * ‖y ^ (m + 1)‖ := norm_mul_le _ _
          _ ≤ ‖x - y‖ * r ^ (m + 1) := by
              gcongr
              exact le_trans (norm_pow_le' y (by omega)) (pow_le_pow_left₀ (norm_nonneg y) hy _)
      calc ‖x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1)‖
          ≤ ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ + ‖(x - y) * y ^ (m + 1)‖ := norm_add_le _ _
        _ ≤ r * ((m + 1 : ℝ) * r ^ m * ‖x - y‖) + ‖x - y‖ * r ^ (m + 1) := add_le_add h1 h2
        _ = ((m + 2 : ℕ) : ℝ) * r ^ (m + 2 - 1) * ‖x - y‖ := by push_cast; ring

private lemma norm_exp_sub_exp_sub_sub_le {x y : E →L[ℂ] E} (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
    ‖NormedSpace.exp x - NormedSpace.exp y - (x - y)‖ ≤ 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  set r := max ‖x‖ ‖y‖
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr_half : r ≤ 1 / 2 := max_le hx hy
  have hr_sum : r ≤ ‖x‖ + ‖y‖ := max_le (by linarith [norm_nonneg y]) (by linarith [norm_nonneg x])
  have h1 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have h2 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) y)
  have hdiff : HasSum (fun k : ℕ => ((k + 2).factorial : ℝ)⁻¹ • (x ^ (k + 2) - y ^ (k + 2)))
      (NormedSpace.exp x - NormedSpace.exp y - (x - y)) := by
    have h3 := (h1.sub h2).congr_fun fun k => smul_sub _ _ _
    have hlim : (NormedSpace.exp x - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • x ^ i)) -
        (NormedSpace.exp y - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • y ^ i)) =
        NormedSpace.exp x - NormedSpace.exp y - (x - y) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add]
      abel
    rwa [hlim] at h3
  have hgeom : HasSum (fun k : ℕ => r * (1 / 2 : ℝ) ^ k * ‖x - y‖) (2 * r * ‖x - y‖) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg' := (hg.mul_left r).mul_right ‖x - y‖
    rw [show r * (1 - 1 / 2 : ℝ)⁻¹ * ‖x - y‖ = 2 * r * ‖x - y‖ by ring] at hg'
    exact hg'
  have hle : ‖NormedSpace.exp x - NormedSpace.exp y - (x - y)‖ ≤ 2 * r * ‖x - y‖ := by
    rw [← hdiff.tsum_eq, ← hgeom.tsum_eq]
    refine le_trans (norm_tsum_le_tsum_norm hdiff.summable.norm) ?_
    refine Summable.tsum_le_tsum (fun k => ?_) hdiff.summable.norm hgeom.summable
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow := norm_pow_sub_pow_bound hr_nn (le_max_left _ _) (le_max_right _ _) (k + 2) (by omega)
    have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hfac_ge1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    have hpow_r : r ^ (k + 1) ≤ r * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_half k) hr_nn
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖x ^ (k + 2) - y ^ (k + 2)‖
        ≤ ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * ‖x - y‖) := by
          gcongr; simpa using hpow
      _ = (1 / ((k + 1).factorial : ℝ)) * r ^ (k + 1) * ‖x - y‖ := by
          rw [hfac]; field_simp
      _ ≤ 1 * (r * (1 / 2 : ℝ) ^ k) * ‖x - y‖ := by
          have hinv : 1 / ((k + 1).factorial : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hfac_ge1
          gcongr
      _ = r * (1 / 2 : ℝ) ^ k * ‖x - y‖ := by ring
  calc ‖NormedSpace.exp x - NormedSpace.exp y - (x - y)‖
      ≤ 2 * r * ‖x - y‖ := hle
    _ ≤ 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by gcongr

private lemma norm_exp_mul_strict_bound {x1 y1 x2 y2 : E →L[ℂ] E}
    (hx1 : ‖x1‖ ≤ 1 / 4) (hy1 : ‖y1‖ ≤ 1 / 4) (hx2 : ‖x2‖ ≤ 1 / 4) (hy2 : ‖y2‖ ≤ 1 / 4) :
    ‖(NormedSpace.exp x1 * NormedSpace.exp y1 - NormedSpace.exp x2 * NormedSpace.exp y2) -
      ((x1 - x2) + (y1 - y2))‖ ≤
      12 * (max ‖x1‖ ‖y1‖ + max ‖x2‖ ‖y2‖) * max ‖x1 - x2‖ ‖y1 - y2‖ := by
  have hexp_sub1 : ∀ z : E →L[ℂ] E, ‖z‖ ≤ 1 / 4 → ‖NormedSpace.exp z - 1‖ ≤ 2 * ‖z‖ := by
    intro z hz
    have h1 := norm_exp_sub_one_add_le (by linarith : ‖z‖ ≤ 1)
    have h2 : NormedSpace.exp z - 1 = (NormedSpace.exp z - (1 + z)) + z := by abel
    rw [h2]
    calc ‖(NormedSpace.exp z - (1 + z)) + z‖ ≤ ‖NormedSpace.exp z - (1 + z)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ ^ 2 + ‖z‖ := by gcongr
      _ ≤ 2 * ‖z‖ := by nlinarith [norm_nonneg z]
  have hexp_le2 : ∀ z : E →L[ℂ] E, ‖z‖ ≤ 1 / 4 → ‖NormedSpace.exp z‖ ≤ 2 := by
    intro z hz
    have h1 : NormedSpace.exp z = (NormedSpace.exp z - 1) + 1 := by abel
    rw [h1]
    calc ‖(NormedSpace.exp z - 1) + 1‖ ≤ ‖NormedSpace.exp z - 1‖ + ‖(1 : E →L[ℂ] E)‖ := norm_add_le _ _
      _ ≤ 2 * ‖z‖ + 1 := add_le_add (hexp_sub1 z hz) (isUnitary_norm_le_one isUnitary_one)
      _ ≤ 2 := by linarith
  have hid : (NormedSpace.exp x1 * NormedSpace.exp y1 - NormedSpace.exp x2 * NormedSpace.exp y2) -
      ((x1 - x2) + (y1 - y2)) =
      (NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1 +
      (x1 - x2) * (NormedSpace.exp y1 - 1) +
      NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2)) +
      (NormedSpace.exp x2 - 1) * (y1 - y2) := by noncomm_ring
  rw [hid]
  set M := max ‖x1‖ ‖y1‖ + max ‖x2‖ ‖y2‖
  set D := max ‖x1 - x2‖ ‖y1 - y2‖
  have hM_nn : 0 ≤ M := add_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))
    (le_trans (norm_nonneg _) (le_max_left _ _))
  have hD_nn : 0 ≤ D := le_trans (norm_nonneg _) (le_max_left _ _)
  have h1 : ‖(NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1‖ ≤ 4 * M * D := by
    calc _ ≤ ‖NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)‖ * ‖NormedSpace.exp y1‖ := norm_mul_le _ _
      _ ≤ (2 * (‖x1‖ + ‖x2‖) * ‖x1 - x2‖) * 2 :=
          mul_le_mul (norm_exp_sub_exp_sub_sub_le (by linarith) (by linarith)) (hexp_le2 y1 hy1)
            (norm_nonneg _) (by positivity)
      _ ≤ 4 * M * D := by
          have : ‖x1‖ + ‖x2‖ ≤ M := add_le_add (le_max_left _ _) (le_max_left _ _)
          have : ‖x1 - x2‖ ≤ D := le_max_left _ _
          nlinarith [norm_nonneg x1, norm_nonneg x2, norm_nonneg (x1 - x2)]
  have h2 : ‖(x1 - x2) * (NormedSpace.exp y1 - 1)‖ ≤ 2 * M * D := by
    calc _ ≤ ‖x1 - x2‖ * ‖NormedSpace.exp y1 - 1‖ := norm_mul_le _ _
      _ ≤ ‖x1 - x2‖ * (2 * ‖y1‖) := mul_le_mul_of_nonneg_left (hexp_sub1 y1 hy1) (norm_nonneg _)
      _ ≤ 2 * M * D := by
          have : ‖y1‖ ≤ M := le_trans (le_max_right _ _) (le_add_of_nonneg_right (le_trans (norm_nonneg _) (le_max_left _ _)))
          have : ‖x1 - x2‖ ≤ D := le_max_left _ _
          nlinarith [norm_nonneg y1, norm_nonneg (x1 - x2)]
  have h3 : ‖NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2))‖ ≤ 4 * M * D := by
    calc _ ≤ ‖NormedSpace.exp x2‖ * ‖NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2)‖ := norm_mul_le _ _
      _ ≤ 2 * (2 * (‖y1‖ + ‖y2‖) * ‖y1 - y2‖) :=
          mul_le_mul (hexp_le2 x2 hx2) (norm_exp_sub_exp_sub_sub_le (by linarith) (by linarith))
            (norm_nonneg _) (by positivity)
      _ ≤ 4 * M * D := by
          have : ‖y1‖ + ‖y2‖ ≤ M := add_le_add (le_max_right _ _) (le_max_right _ _)
          have : ‖y1 - y2‖ ≤ D := le_max_right _ _
          nlinarith [norm_nonneg y1, norm_nonneg y2, norm_nonneg (y1 - y2)]
  have h4 : ‖(NormedSpace.exp x2 - 1) * (y1 - y2)‖ ≤ 2 * M * D := by
    calc _ ≤ ‖NormedSpace.exp x2 - 1‖ * ‖y1 - y2‖ := norm_mul_le _ _
      _ ≤ (2 * ‖x2‖) * ‖y1 - y2‖ := mul_le_mul_of_nonneg_right (hexp_sub1 x2 hx2) (norm_nonneg _)
      _ ≤ 2 * M * D := by
          have : ‖x2‖ ≤ M := le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_trans (norm_nonneg _) (le_max_left _ _)))
          have : ‖y1 - y2‖ ≤ D := le_max_right _ _
          nlinarith [norm_nonneg x2, norm_nonneg (y1 - y2)]
  calc ‖(NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1 +
        (x1 - x2) * (NormedSpace.exp y1 - 1) +
        NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2)) +
        (NormedSpace.exp x2 - 1) * (y1 - y2)‖
      ≤ ‖(NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1 +
          (x1 - x2) * (NormedSpace.exp y1 - 1) +
          NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2))‖ +
        ‖(NormedSpace.exp x2 - 1) * (y1 - y2)‖ := norm_add_le _ _
    _ ≤ ‖(NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1 +
          (x1 - x2) * (NormedSpace.exp y1 - 1)‖ +
        ‖NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2))‖ +
        ‖(NormedSpace.exp x2 - 1) * (y1 - y2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(NormedSpace.exp x1 - NormedSpace.exp x2 - (x1 - x2)) * NormedSpace.exp y1‖ +
        ‖(x1 - x2) * (NormedSpace.exp y1 - 1)‖ +
        ‖NormedSpace.exp x2 * (NormedSpace.exp y1 - NormedSpace.exp y2 - (y1 - y2))‖ +
        ‖(NormedSpace.exp x2 - 1) * (y1 - y2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 4 * M * D + 2 * M * D + 4 * M * D + 2 * M * D := by linarith
    _ = 12 * M * D := by ring

private def uSub (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] : Submodule ℝ (E →L[ℂ] E) where
  carrier := {X | IsSkew X}
  add_mem' ha hb := isSkew_add ha hb
  zero_mem' := isSkew_zero
  smul_mem' r _ ha := isSkew_smul r ha

private noncomputable def sPerp (s : Submodule ℝ (E →L[ℂ] E)) : Submodule ℝ (E →L[ℂ] E) where
  carrier := {Y ∈ uSub E | ∀ X ∈ s, frob Y X = 0}
  add_mem' {a b} ha hb := ⟨(uSub E).add_mem ha.1 hb.1, fun X hX => by
    rw [frob_add_left, ha.2 X hX, hb.2 X hX, add_zero]⟩
  zero_mem' := ⟨(uSub E).zero_mem, fun _ _ => by
    rw [frob, evalBasis_zero, inner_zero_left]⟩
  smul_mem' r {a} ha := ⟨(uSub E).smul_mem r ha.1, fun X hX => by
    rw [frob_smul_left, ha.2 X hX, mul_zero]⟩

private noncomputable def splitEquiv (s : Submodule ℝ (E →L[ℂ] E)) (hs_skew : ∀ X ∈ s, IsSkew X) :
    (s × sPerp s) ≃L[ℝ] uSub E :=
  (LinearEquiv.ofBijective
    { toFun := fun p => ⟨p.1.1 + p.2.1, (uSub E).add_mem (hs_skew p.1.1 p.1.2) p.2.2.1⟩
      map_add' := fun p q => by ext; simp; abel
      map_smul' := fun r p => by ext; simp [smul_add] }
    (by
      constructor
      · intro p q hpq
        have h1 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
        have h2 : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
          calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - q.1.1 - p.2.1 := by abel
            _ = (q.1.1 + q.2.1) - q.1.1 - p.2.1 := by rw [h1]
            _ = q.2.1 - p.2.1 := by abel
        have hf0 : frob (p.1.1 - q.1.1) (p.1.1 - q.1.1) = 0 := by
          have h3 : frob (q.2.1 - p.2.1) (p.1.1 - q.1.1) = 0 := by
            rw [frob_sub_left, q.2.2.2 _ (s.sub_mem p.1.2 q.1.2),
              p.2.2.2 _ (s.sub_mem p.1.2 q.1.2), sub_self]
          rwa [← h2] at h3
        have h1eq : p.1.1 = q.1.1 := sub_eq_zero.mp (frob_self_eq_zero.mp hf0)
        have h2eq : p.2.1 = q.2.1 := by rw [h1eq] at h1; exact add_left_cancel h1
        exact Prod.ext (Subtype.ext h1eq) (Subtype.ext h2eq)
      · rintro ⟨Z, hZ⟩
        obtain ⟨X, hXs, Y, hYu, hZXY, horth⟩ := orthogonal_split s (uSub E) hs_skew Z hZ
        exact ⟨(⟨X, hXs⟩, ⟨Y, hYu, horth⟩), Subtype.ext hZXY.symm⟩)).toContinuousLinearEquiv

private noncomputable def splitExpMap (s : Submodule ℝ (E →L[ℂ] E)) (hs_skew : ∀ X ∈ s, IsSkew X) :
    (s × sPerp s) → uSub E := fun p =>
  ⟨(1 / 2 : ℝ) • (NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 -
    NormedSpace.exp (-p.2.1) * NormedSpace.exp (-p.1.1)), by
    refine isSkew_smul _ ?_
    rw [IsSkew, map_sub, adj_mul, adj_mul, exp_adjoint, exp_adjoint, exp_adjoint, exp_adjoint,
      map_neg, map_neg, hs_skew p.1.1 p.1.2, p.2.2.1, neg_neg, neg_neg]
    abel⟩

private lemma splitExpMap_hasStrictFDerivAt (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X) :
    HasStrictFDerivAt (splitExpMap s hs_skew) ((splitEquiv s hs_skew : (s × sPerp s) →L[ℝ] uSub E)) (0, 0) := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ_pos : 0 < min (1 / 4 : ℝ) (c / 24) := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds ((0, 0), (0, 0)) hδ_pos] with pq hpq
  rcases pq with ⟨p, q⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hpq
  dsimp only at hpq
  have h0pair : ((0 : s), (0 : sPerp s)) = (0 : s × sPerp s) := rfl
  rw [h0pair, dist_zero_right, dist_zero_right, max_lt_iff] at hpq
  have hp_lt : ‖p‖ < min (1 / 4 : ℝ) (c / 24) := hpq.1
  have hq_lt : ‖q‖ < min (1 / 4 : ℝ) (c / 24) := hpq.2
  have hx1 : ‖p.1.1‖ ≤ 1 / 4 := le_trans (le_max_left _ _) (le_of_lt (lt_of_lt_of_le hp_lt (min_le_left _ _)))
  have hy1 : ‖p.2.1‖ ≤ 1 / 4 := le_trans (le_max_right _ _) (le_of_lt (lt_of_lt_of_le hp_lt (min_le_left _ _)))
  have hx2 : ‖q.1.1‖ ≤ 1 / 4 := le_trans (le_max_left _ _) (le_of_lt (lt_of_lt_of_le hq_lt (min_le_left _ _)))
  have hy2 : ‖q.2.1‖ ≤ 1 / 4 := le_trans (le_max_right _ _) (le_of_lt (lt_of_lt_of_le hq_lt (min_le_left _ _)))
  have hb1 := norm_exp_mul_strict_bound hx1 hy1 hx2 hy2
  have hb2 := norm_exp_mul_strict_bound (x1 := -p.2.1) (y1 := -p.1.1) (x2 := -q.2.1) (y2 := -q.1.1)
    (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [norm_neg])
  have hval : ((splitExpMap s hs_skew p - splitExpMap s hs_skew q -
      (splitEquiv s hs_skew : (s × sPerp s) →L[ℝ] uSub E) (p - q) : uSub E) : E →L[ℂ] E) =
      (1 / 2 : ℝ) • ((NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 -
          NormedSpace.exp q.1.1 * NormedSpace.exp q.2.1) - ((p.1.1 - q.1.1) + (p.2.1 - q.2.1))) -
      (1 / 2 : ℝ) • ((NormedSpace.exp (-p.2.1) * NormedSpace.exp (-p.1.1) -
          NormedSpace.exp (-q.2.1) * NormedSpace.exp (-q.1.1)) -
          ((-p.2.1 - -q.2.1) + (-p.1.1 - -q.1.1))) := by
    have he_val : ((splitEquiv s hs_skew (p - q) : uSub E) : E →L[ℂ] E) =
        (p.1.1 - q.1.1) + (p.2.1 - q.2.1) := rfl
    change (1 / 2 : ℝ) • (NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 -
        NormedSpace.exp (-p.2.1) * NormedSpace.exp (-p.1.1)) -
      (1 / 2 : ℝ) • (NormedSpace.exp q.1.1 * NormedSpace.exp q.2.1 -
        NormedSpace.exp (-q.2.1) * NormedSpace.exp (-q.1.1)) -
      ((splitEquiv s hs_skew (p - q) : uSub E) : E →L[ℂ] E) = _
    rw [he_val]
    module
  have hnorm_eq : ‖splitExpMap s hs_skew p - splitExpMap s hs_skew q -
      (splitEquiv s hs_skew : (s × sPerp s) →L[ℝ] uSub E) (p - q)‖ =
      ‖((splitExpMap s hs_skew p - splitExpMap s hs_skew q -
        (splitEquiv s hs_skew : (s × sPerp s) →L[ℝ] uSub E) (p - q) : uSub E) : E →L[ℂ] E)‖ := rfl
  rw [hnorm_eq, hval]
  have hsum_norm : max ‖p.1.1‖ ‖p.2.1‖ + max ‖q.1.1‖ ‖q.2.1‖ = ‖p‖ + ‖q‖ := rfl
  have hdiff_norm : max ‖p.1.1 - q.1.1‖ ‖p.2.1 - q.2.1‖ = ‖p - q‖ := rfl
  have hsum_neg : max ‖-p.2.1‖ ‖-p.1.1‖ + max ‖-q.2.1‖ ‖-q.1.1‖ = ‖p‖ + ‖q‖ := by
    simp only [norm_neg, max_comm]; rfl
  have hdiff_neg : max ‖-p.2.1 - -q.2.1‖ ‖-p.1.1 - -q.1.1‖ = ‖p - q‖ := by
    have h1 : -p.2.1 - -q.2.1 = -(p.2.1 - q.2.1) := by abel
    have h2 : -p.1.1 - -q.1.1 = -(p.1.1 - q.1.1) := by abel
    rw [h1, h2, norm_neg, norm_neg, max_comm]; rfl
  rw [hsum_norm, hdiff_norm] at hb1
  rw [hsum_neg, hdiff_neg] at hb2
  calc ‖(1 / 2 : ℝ) • ((NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 -
          NormedSpace.exp q.1.1 * NormedSpace.exp q.2.1) - ((p.1.1 - q.1.1) + (p.2.1 - q.2.1))) -
        (1 / 2 : ℝ) • ((NormedSpace.exp (-p.2.1) * NormedSpace.exp (-p.1.1) -
          NormedSpace.exp (-q.2.1) * NormedSpace.exp (-q.1.1)) -
          ((-p.2.1 - -q.2.1) + (-p.1.1 - -q.1.1)))‖
      ≤ ‖(1 / 2 : ℝ) • ((NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 -
          NormedSpace.exp q.1.1 * NormedSpace.exp q.2.1) - ((p.1.1 - q.1.1) + (p.2.1 - q.2.1)))‖ +
        ‖(1 / 2 : ℝ) • ((NormedSpace.exp (-p.2.1) * NormedSpace.exp (-p.1.1) -
          NormedSpace.exp (-q.2.1) * NormedSpace.exp (-q.1.1)) -
          ((-p.2.1 - -q.2.1) + (-p.1.1 - -q.1.1)))‖ := norm_sub_le _ _
    _ ≤ (1 / 2) * (12 * (‖p‖ + ‖q‖) * ‖p - q‖) + (1 / 2) * (12 * (‖p‖ + ‖q‖) * ‖p - q‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
          (mul_le_mul_of_nonneg_left hb2 (by norm_num))
    _ = 12 * (‖p‖ + ‖q‖) * ‖p - q‖ := by ring
    _ ≤ c * ‖p - q‖ := by
        have hp2 : ‖p‖ < c / 24 := lt_of_lt_of_le hp_lt (min_le_right _ _)
        have hq2 : ‖q‖ < c / 24 := lt_of_lt_of_le hq_lt (min_le_right _ _)
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (p - q))

private lemma local_exp_chart
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X) :
    ∃ (η : ℝ) (f : (E →L[ℂ] E) → (E →L[ℂ] E) × (E →L[ℂ] E)),
      0 < η ∧ ContinuousAt f 1 ∧ f 1 = (0, 0) ∧
      ∀ g : E →L[ℂ] E, IsUnitary g → ‖g - 1‖ < min (1 / 2) η →
        (f g).1 ∈ s ∧ IsSkew (f g).2 ∧ (∀ Z ∈ s, frob (f g).2 Z = 0) ∧
        ‖(f g).1‖ < 1 / 4 ∧ g = NormedSpace.exp (f g).1 * NormedSpace.exp (f g).2 := by
  have hH_deriv := splitExpMap_hasStrictFDerivAt s hs_skew
  let φ := hH_deriv.toOpenPartialHomeomorph (splitExpMap s hs_skew)
  have h0_src : (0 : s × sPerp s) ∈ φ.source := hH_deriv.mem_toOpenPartialHomeomorph_source
  have hH0 : splitExpMap s hs_skew (0, 0) = 0 := Subtype.ext (by
    change (1 / 2 : ℝ) • (NormedSpace.exp (0 : E →L[ℂ] E) * NormedSpace.exp (0 : E →L[ℂ] E) -
      NormedSpace.exp (-(0 : E →L[ℂ] E)) * NormedSpace.exp (-(0 : E →L[ℂ] E))) = 0
    simp [NormedSpace.exp_zero])
  have h0_tgt : (0 : uSub E) ∈ φ.target := by
    have hφ0 : φ (0, 0) = (0 : uSub E) := hH0
    rw [← hφ0]
    exact φ.map_source h0_src
  have hcont_symm : ContinuousAt φ.symm (0 : uSub E) := φ.continuousOn_symm.continuousAt
    (φ.open_target.mem_nhds h0_tgt)
  have hsymm0 : φ.symm (0 : uSub E) = (0, 0) := by
    have hφ0 : φ (0, 0) = (0 : uSub E) := hH0
    rw [← hφ0]
    exact φ.left_inv h0_src
  have hcont_prod : Continuous (fun p : s × sPerp s => NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 - 1) :=
    ((exp_cont.comp (continuous_subtype_val.comp continuous_fst)).mul
      (exp_cont.comp (continuous_subtype_val.comp continuous_snd))).sub continuous_const
  have hopen_small : IsOpen {p : s × sPerp s | ‖p.1.1‖ < 1 / 4 ∧
      ‖NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 - 1‖ < 1 / 2} :=
    (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp hcont_prod) continuous_const)
  have h0_small : (0 : s × sPerp s) ∈ {p : s × sPerp s | ‖p.1.1‖ < 1 / 4 ∧
      ‖NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 - 1‖ < 1 / 2} := by
    simp [NormedSpace.exp_zero]
  have hV_nhd : φ.symm ⁻¹' {p : s × sPerp s | ‖p.1.1‖ < 1 / 4 ∧
      ‖NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1 - 1‖ < 1 / 2} ∩ φ.target ∈ 𝓝 (0 : uSub E) :=
    Filter.inter_mem (hcont_symm.preimage_mem_nhds (by rw [hsymm0]; exact hopen_small.mem_nhds h0_small))
      (φ.open_target.mem_nhds h0_tgt)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp hV_nhd
  let S : (E →L[ℂ] E) → uSub E := fun g =>
    ⟨(1 / 2 : ℝ) • (g - g.adjoint), isSkew_smul _ (by simp [IsSkew, map_sub])⟩
  have hS_cont : Continuous S := Continuous.subtype_mk
    ((continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.sub ContinuousLinearMap.adjoint.continuous)) _
  have hS_one : S 1 = 0 := Subtype.ext (by
    change (1 / 2 : ℝ) • ((1 : E →L[ℂ] E) - (1 : E →L[ℂ] E).adjoint) = 0
    rw [ContinuousLinearMap.adjoint_one, sub_self, smul_zero])
  let f : (E →L[ℂ] E) → (E →L[ℂ] E) × (E →L[ℂ] E) := fun g =>
    ((φ.symm (S g)).1.1, (φ.symm (S g)).2.1)
  have hf_cont : ContinuousAt f 1 := by
    have h1 : ContinuousAt (fun g => φ.symm (S g)) 1 := by
      refine ContinuousAt.comp ?_ hS_cont.continuousAt
      rw [hS_one]; exact hcont_symm
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt.comp h1
  have hf_one : f 1 = (0, 0) := by
    dsimp [f]; rw [hS_one, hsymm0]; rfl
  refine ⟨η, f, hη_pos, hf_cont, hf_one, fun g hgU hgnorm => ?_⟩
  have hS_norm : ‖S g‖ ≤ ‖g - 1‖ := by
    change ‖(1 / 2 : ℝ) • (g - g.adjoint)‖ ≤ ‖g - 1‖
    have hsub : g - g.adjoint = (g - 1) - (g - 1).adjoint := by
      rw [map_sub, ContinuousLinearMap.adjoint_one]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(g - 1) - (g - 1).adjoint‖
        ≤ (1 / 2 : ℝ) * (‖g - 1‖ + ‖(g - 1).adjoint‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = ‖g - 1‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
  have hS_ball : S g ∈ Metric.ball (0 : uSub E) η := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hS_norm (lt_of_lt_of_le hgnorm (min_le_right _ _))
  have hmem := hη_ball hS_ball
  let X := (φ.symm (S g)).1
  let Y := (φ.symm (S g)).2
  have hHt : splitExpMap s hs_skew (X, Y) = S g := φ.right_inv hmem.2
  have hsub_eq : NormedSpace.exp X.1 * NormedSpace.exp Y.1 -
      (NormedSpace.exp X.1 * NormedSpace.exp Y.1).adjoint = g - g.adjoint := by
    have hv := congrArg Subtype.val hHt
    change (1 / 2 : ℝ) • (NormedSpace.exp X.1 * NormedSpace.exp Y.1 -
      NormedSpace.exp (-Y.1) * NormedSpace.exp (-X.1)) =
      (1 / 2 : ℝ) • (g - g.adjoint) at hv
    have h2 := smul_right_injective (E →L[ℂ] E) (by norm_num : (1 / 2 : ℝ) ≠ 0) hv
    rw [adj_mul, exp_adjoint, exp_adjoint, hs_skew X.1 X.2, Y.2.1]
    exact h2
  have hg_eq : g = NormedSpace.exp X.1 * NormedSpace.exp Y.1 :=
    (unitary_eq_of_sub_adjoint_eq
      (isUnitary_mul (exp_isUnitary (hs_skew _ X.2)) (exp_isUnitary Y.2.1))
      hgU hmem.1.2 (lt_of_lt_of_le hgnorm (min_le_left _ _)) hsub_eq).symm
  exact ⟨X.2, Y.2.1, Y.2.2, hmem.1.1, hg_eq⟩

private lemma local_exp_surj
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (K : Set (E →L[ℂ] E))
    (hK_closed : IsClosed K)
    (hK_unitary : ∀ g ∈ K, IsUnitary g)
    (hK_mul : ∀ g ∈ K, ∀ h ∈ K, g * h ∈ K)
    (hK_adj : ∀ g ∈ K, g.adjoint ∈ K)
    (hK_exp_s : ∀ X ∈ s, NormedSpace.exp X ∈ K)
    (hK_lie : ∀ W : E →L[ℂ] E, IsSkew W → (∀ t : ℝ, NormedSpace.exp (t • W) ∈ K) → W ∈ s) :
    ∃ ε > 0, ∀ g ∈ K, ‖g - 1‖ < ε → ∃ X ∈ s, ‖X‖ < 1 / 4 ∧ NormedSpace.exp X = g := by
  obtain ⟨η, f, hη_pos, hf_cont, hf_one, hf_spec⟩ := local_exp_chart s hs_skew
  by_contra hno
  push Not at hno
  have hex : ∀ m : ℕ, ∃ g ∈ K, ‖g - 1‖ < min (min (1 / 2) η) (1 / ((m : ℝ) + 1)) ∧
      ∀ X ∈ s, ‖X‖ < 1 / 4 → NormedSpace.exp X ≠ g := fun m =>
    hno (min (min (1 / 2) η) (1 / ((m : ℝ) + 1))) (by positivity)
  choose g hgK hg_norm hg_no using hex
  have hspec : ∀ m : ℕ, (f (g m)).1 ∈ s ∧ IsSkew (f (g m)).2 ∧ (∀ Z ∈ s, frob (f (g m)).2 Z = 0) ∧
      ‖(f (g m)).1‖ < 1 / 4 ∧ g m = NormedSpace.exp (f (g m)).1 * NormedSpace.exp (f (g m)).2 :=
    fun m => hf_spec (g m) (hK_unitary _ (hgK m)) (lt_of_lt_of_le (hg_norm m) (min_le_left _ _))
  let Ym : ℕ → sPerp s := fun m => ⟨(f (g m)).2, (hspec m).2.1, (hspec m).2.2.1⟩
  have hYm_ne : ∀ m : ℕ, (Ym m).1 ≠ 0 := by
    intro m h0
    have hge := (hspec m).2.2.2.2
    change g m = NormedSpace.exp (f (g m)).1 * NormedSpace.exp (Ym m).1 at hge
    rw [h0, NormedSpace.exp_zero, mul_one] at hge
    exact hg_no m (f (g m)).1 (hspec m).1 (hspec m).2.2.2.1 hge.symm
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖g m - 1‖ < 1 / ((m : ℝ) + 1) := lt_of_lt_of_le (hg_norm m) (min_le_right _ _)
    have h2 : 1 / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 / δ < (m : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
      rw [div_lt_iff₀ hδ] at hN'
      linarith
    exact lt_trans h1 h2
  have hYm_tendsto : Tendsto (fun m => (Ym m).1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => f (g m)) atTop (𝓝 (0, 0)) := by
      rw [← hf_one]; exact hf_cont.tendsto.comp hg_tendsto
    exact continuous_snd.continuousAt.tendsto.comp h1
  let Wm : ℕ → sPerp s := fun m => ‖(Ym m).1‖⁻¹ • Ym m
  have hWm_sphere : ∀ m, Wm m ∈ Metric.sphere (0 : sPerp s) 1 := by
    intro m
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖(Ym m).1‖⁻¹ • (Ym m).1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYm_ne m))]
  have hcomp : IsCompact (Metric.sphere (0 : sPerp s) 1) := isCompact_sphere 0 1
  obtain ⟨W, hW_sphere, ψ, hψ_mono, hW_lim⟩ := hcomp.tendsto_subseq hWm_sphere
  have hW_norm : ‖W.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hW_sphere
  have hexp_Ym_K : ∀ m, NormedSpace.exp (Ym m).1 ∈ K := by
    intro m
    have h1 : NormedSpace.exp (-(f (g m)).1) ∈ K := hK_exp_s _ (s.neg_mem (hspec m).1)
    have h2 : NormedSpace.exp (-(f (g m)).1) * g m = NormedSpace.exp (Ym m).1 := by
      have hge := (hspec m).2.2.2.2
      calc NormedSpace.exp (-(f (g m)).1) * g m
          = NormedSpace.exp (-(f (g m)).1) * (NormedSpace.exp (f (g m)).1 * NormedSpace.exp (f (g m)).2) :=
            congrArg (NormedSpace.exp (-(f (g m)).1) * ·) hge
        _ = (NormedSpace.exp (-(f (g m)).1) * NormedSpace.exp (f (g m)).1) * NormedSpace.exp (f (g m)).2 := by
            rw [mul_assoc]
        _ = NormedSpace.exp (Ym m).1 := by
            rw [← exp_add_comm (Commute.neg_left (Commute.refl (f (g m)).1)), neg_add_cancel,
              NormedSpace.exp_zero, one_mul]
    rw [← h2]
    exact hK_mul _ h1 _ (hgK m)
  have hW_in_K : ∀ t : ℝ, NormedSpace.exp (t • W.1) ∈ K := by
    intro t
    let kj : ℕ → ℤ := fun j => ⌊t / ‖(Ym (ψ j)).1‖⌋
    have hpow_K : ∀ j : ℕ, NormedSpace.exp ((kj j : ℝ) • (Ym (ψ j)).1) ∈ K := by
      intro j
      rw [exp_int_smul]
      have hK_pow : ∀ u ∈ K, ∀ n : ℕ, u ^ n ∈ K := by
        intro u hu n
        induction n with
        | zero =>
          have : (1 : E →L[ℂ] E) = NormedSpace.exp 0 := NormedSpace.exp_zero.symm
          rw [pow_zero, this]; exact hK_exp_s 0 s.zero_mem
        | succ n ih => rw [pow_succ]; exact hK_mul _ ih _ hu
      split_ifs
      · exact hK_pow _ (hexp_Ym_K (ψ j)) _
      · have hadj : NormedSpace.exp (-(Ym (ψ j)).1) = (NormedSpace.exp (Ym (ψ j)).1).adjoint := by
          rw [exp_adjoint, (Ym (ψ j)).2.1]
        rw [hadj]
        exact hK_pow _ (hK_adj _ (hexp_Ym_K (ψ j))) _
    have hnorm_lim : Tendsto (fun j => ‖(Ym (ψ j)).1‖) atTop (𝓝 0) :=
      (continuous_norm.continuousAt.tendsto.comp (hYm_tendsto.comp hψ_mono.tendsto_atTop)).trans (by simp)
    have hscale_lim : Tendsto (fun j => (kj j : ℝ) * ‖(Ym (ψ j)).1‖) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hnorm_lim) δ hδ
      refine ⟨J, fun j hj => ?_⟩
      have hpos : 0 < ‖(Ym (ψ j)).1‖ := norm_pos_iff.mpr (hYm_ne (ψ j))
      have hlt : ‖(Ym (ψ j)).1‖ < δ := by simpa [Real.dist_eq, abs_of_pos hpos] using hJ j hj
      have hfl1 : (kj j : ℝ) ≤ t / ‖(Ym (ψ j)).1‖ := Int.floor_le _
      have hfl2 : t / ‖(Ym (ψ j)).1‖ - 1 < (kj j : ℝ) := Int.sub_one_lt_floor _
      have hm1 : (kj j : ℝ) * ‖(Ym (ψ j)).1‖ ≤ t := (le_div_iff₀ hpos).mp hfl1
      have hm2 : t - ‖(Ym (ψ j)).1‖ < (kj j : ℝ) * ‖(Ym (ψ j)).1‖ := by
        have hdiv : (t - ‖(Ym (ψ j)).1‖) / ‖(Ym (ψ j)).1‖ < (kj j : ℝ) := by
          rw [sub_div, div_self (ne_of_gt hpos)]
          exact hfl2
        exact (div_lt_iff₀ hpos).mp hdiv
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have harg_lim : Tendsto (fun j => (kj j : ℝ) • (Ym (ψ j)).1) atTop (𝓝 (t • W.1)) := by
      have heq : ∀ j, (kj j : ℝ) • (Ym (ψ j)).1 =
          ((kj j : ℝ) * ‖(Ym (ψ j)).1‖) • (Wm (ψ j)).1 := by
        intro j
        change (kj j : ℝ) • (Ym (ψ j)).1 =
          ((kj j : ℝ) * ‖(Ym (ψ j)).1‖) • (‖(Ym (ψ j)).1‖⁻¹ • (Ym (ψ j)).1)
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hYm_ne (ψ j))), mul_one]
      simp_rw [heq]
      exact hscale_lim.smul (continuous_subtype_val.continuousAt.tendsto.comp hW_lim)
    exact hK_closed.mem_of_tendsto (exp_cont.continuousAt.tendsto.comp harg_lim)
      (Filter.Eventually.of_forall hpow_K)
  have hW_in_s : W.1 ∈ s := hK_lie W.1 W.2.1 hW_in_K
  have hW0 : W.1 = 0 := frob_self_eq_zero.mp (W.2.2 W.1 hW_in_s)
  rw [hW0, norm_zero] at hW_norm
  norm_num at hW_norm

/-! ### Part 5: Power-series Lipschitz bound for sinh and discrete energy minimization -/

private lemma frob_sinh_remainder_le {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1 / 4) (hY : ‖Y‖ ≤ 1 / 4) :
    ‖evalBasis ((NormedSpace.exp X - NormedSpace.exp (-X) - (2 : ℝ) • X) -
      (NormedSpace.exp Y - NormedSpace.exp (-Y) - (2 : ℝ) • Y))‖ ≤
      (1 / 2 : ℝ) * ‖evalBasis (X - Y)‖ := by
  have hpow_diff : ∀ n : ℕ, 1 ≤ n →
      ‖evalBasis (X ^ n - Y ^ n)‖ ≤ (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1) * ‖evalBasis (X - Y)‖ := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp
      · have hsplit : X ^ (m + 2) - Y ^ (m + 2) =
            X * (X ^ (m + 1) - Y ^ (m + 1)) + (X - Y) * Y ^ (m + 1) := by
          have hX2 : X ^ (m + 2) = X * X ^ (m + 1) := pow_succ' X (m + 1)
          have hY2 : Y ^ (m + 2) = Y * Y ^ (m + 1) := pow_succ' Y (m + 1)
          rw [hX2, hY2]
          generalize X ^ (m + 1) = Xp; generalize Y ^ (m + 1) = Yp
          noncomm_ring
        rw [hsplit]
        have h1 : ‖evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1)))‖ ≤
            (1 / 4) * ((m + 1 : ℝ) * (1 / 4 : ℝ) ^ m * ‖evalBasis (X - Y)‖) := by
          calc ‖evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1)))‖
              ≤ ‖X‖ * ‖evalBasis (X ^ (m + 1) - Y ^ (m + 1))‖ := evalBasis_mul_le _ _
            _ ≤ (1 / 4) * ((m + 1 : ℝ) * (1 / 4 : ℝ) ^ m * ‖evalBasis (X - Y)‖) := by
                have := ih (by omega)
                exact mul_le_mul hX (by simpa using this) (norm_nonneg _) (by positivity)
        have h2 : ‖evalBasis ((X - Y) * Y ^ (m + 1))‖ ≤
            ‖evalBasis (X - Y)‖ * (1 / 4 : ℝ) ^ (m + 1) := by
          calc ‖evalBasis ((X - Y) * Y ^ (m + 1))‖
              ≤ ‖evalBasis (X - Y)‖ * ‖Y ^ (m + 1)‖ := evalBasis_mul_right_le _ _
            _ ≤ ‖evalBasis (X - Y)‖ * (1 / 4 : ℝ) ^ (m + 1) := by
                gcongr
                exact le_trans (norm_pow_le' Y (by omega)) (pow_le_pow_left₀ (norm_nonneg Y) hY _)
        have hadd : evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1)) + (X - Y) * Y ^ (m + 1)) =
            evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1))) + evalBasis ((X - Y) * Y ^ (m + 1)) :=
          evalBasisLM.map_add _ _
        rw [hadd]
        calc ‖evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1))) + evalBasis ((X - Y) * Y ^ (m + 1))‖
            ≤ ‖evalBasis (X * (X ^ (m + 1) - Y ^ (m + 1)))‖ + ‖evalBasis ((X - Y) * Y ^ (m + 1))‖ :=
              norm_add_le _ _
          _ ≤ (1 / 4) * ((m + 1 : ℝ) * (1 / 4 : ℝ) ^ m * ‖evalBasis (X - Y)‖) +
              ‖evalBasis (X - Y)‖ * (1 / 4 : ℝ) ^ (m + 1) := add_le_add h1 h2
          _ = ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2 - 1) * ‖evalBasis (X - Y)‖ := by
              push_cast; ring
  have hsum_X : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹ •
      (X ^ (k + 2) - (-X) ^ (k + 2)))) (NormedSpace.exp X - NormedSpace.exp (-X) - (2 : ℝ) • X) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X)
    have h2 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-X))
    have h3 := (h1.sub h2).congr_fun fun k => smul_sub _ _ _
    have hlim : (NormedSpace.exp X - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • X ^ i)) -
        (NormedSpace.exp (-X) - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • (-X) ^ i)) =
        NormedSpace.exp X - NormedSpace.exp (-X) - (2 : ℝ) • X := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add, two_smul]
      abel
    rwa [hlim] at h3
  have hsum_Y : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹ •
      (Y ^ (k + 2) - (-Y) ^ (k + 2)))) (NormedSpace.exp Y - NormedSpace.exp (-Y) - (2 : ℝ) • Y) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Y)
    have h2 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-Y))
    have h3 := (h1.sub h2).congr_fun fun k => smul_sub _ _ _
    have hlim : (NormedSpace.exp Y - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • Y ^ i)) -
        (NormedSpace.exp (-Y) - ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • (-Y) ^ i)) =
        NormedSpace.exp Y - NormedSpace.exp (-Y) - (2 : ℝ) • Y := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add, two_smul]
      abel
    rwa [hlim] at h3
  have hsum_diff : HasSum (fun k : ℕ => ((k + 2).factorial : ℝ)⁻¹ •
      evalBasis ((X ^ (k + 2) - Y ^ (k + 2)) - ((-X) ^ (k + 2) - (-Y) ^ (k + 2))))
      (evalBasis ((NormedSpace.exp X - NormedSpace.exp (-X) - (2 : ℝ) • X) -
        (NormedSpace.exp Y - NormedSpace.exp (-Y) - (2 : ℝ) • Y))) := by
    have h0 := (hsum_X.sub hsum_Y).map evalBasisLM evalBasis_continuous
    refine h0.congr_fun fun k => ?_
    dsimp only [Function.comp_def]
    change _ = evalBasis (((k + 2).factorial : ℝ)⁻¹ • (X ^ (k + 2) - (-X) ^ (k + 2)) -
      ((k + 2).factorial : ℝ)⁻¹ • (Y ^ (k + 2) - (-Y) ^ (k + 2)))
    rw [← smul_sub, evalBasis_smul]
    congr 2
    abel
  have hgeom : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖evalBasis (X - Y)‖)
      ((1 / 2 : ℝ) * ‖evalBasis (X - Y)‖) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg' := (hg.mul_left (1 / 4 : ℝ)).mul_right ‖evalBasis (X - Y)‖
    rw [show (1 / 4 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ * ‖evalBasis (X - Y)‖ =
      (1 / 2 : ℝ) * ‖evalBasis (X - Y)‖ by ring] at hg'
    exact hg'
  rw [← hsum_diff.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm hsum_diff.summable.norm) ?_
  rw [← hgeom.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_) hsum_diff.summable.norm hgeom.summable
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖evalBasis (X ^ (k + 2) - Y ^ (k + 2))‖ ≤
      ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * ‖evalBasis (X - Y)‖ := by
    simpa using hpow_diff (k + 2) (by omega)
  have hneg_pow : ∀ (Z : E →L[ℂ] E) (n : ℕ), (-Z) ^ n = (-1 : ℝ) ^ n • Z ^ n := by
    intro Z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul]
      congr 1; ring
  have h2 : ‖evalBasis ((-X) ^ (k + 2) - (-Y) ^ (k + 2))‖ ≤
      ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * ‖evalBasis (X - Y)‖ := by
    have hneg : (-X) ^ (k + 2) - (-Y) ^ (k + 2) = (-1 : ℝ) ^ (k + 2) • (X ^ (k + 2) - Y ^ (k + 2)) := by
      rw [hneg_pow X, hneg_pow Y, smul_sub]
    rw [hneg, evalBasis_smul, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact h1
  have htri : ‖evalBasis ((X ^ (k + 2) - Y ^ (k + 2)) - ((-X) ^ (k + 2) - (-Y) ^ (k + 2)))‖ ≤
      2 * ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * ‖evalBasis (X - Y)‖ := by
    rw [evalBasis_sub]
    calc ‖evalBasis (X ^ (k + 2) - Y ^ (k + 2)) - evalBasis ((-X) ^ (k + 2) - (-Y) ^ (k + 2))‖
        ≤ ‖evalBasis (X ^ (k + 2) - Y ^ (k + 2))‖ + ‖evalBasis ((-X) ^ (k + 2) - (-Y) ^ (k + 2))‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  have hfac_bound : ∀ k : ℕ, 1 ≤ k →
      2 * ((k + 2 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * (1 / 4 : ℝ) ^ (k + 1) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hfac1 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    rw [hfac1]
    have hpos_k : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hfac_ge2 : (2 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      have : 2 ≤ (k + 1).factorial := by
        cases k with
        | zero => omega
        | succ m =>
          have : 2 ≤ (m + 2).factorial := by
            calc 2 = 2 * 1 := by norm_num
              _ ≤ (m + 2) * (m + 1).factorial := Nat.mul_le_mul (by omega) (Nat.factorial_pos _)
              _ = (m + 2).factorial := rfl
          exact this
      exact_mod_cast this
    have hsimp : 2 * ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) =
        2 / ((k + 1).factorial : ℝ) := by field_simp
    rw [hsimp]
    have hdiv_le : 2 / ((k + 1).factorial : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hfac_ge2
    have hpow_le : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) k)
        (by norm_num)
    calc 2 / ((k + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ (k + 1)
        ≤ 1 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul hdiv_le hpow_le (by positivity) zero_le_one
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := one_mul _
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : (X ^ 2 - Y ^ 2) - ((-X) ^ 2 - (-Y) ^ 2) = 0 := by simp [sq]
    rw [show (0 + 2 : ℕ) = 2 from rfl, hzero]
    have : evalBasis (0 : E →L[ℂ] E) = 0 := by ext i; simp [evalBasis]
    rw [this, norm_zero, mul_zero]
    positivity
  · calc ((k + 2).factorial : ℝ)⁻¹ *
          ‖evalBasis ((X ^ (k + 2) - Y ^ (k + 2)) - ((-X) ^ (k + 2) - (-Y) ^ (k + 2)))‖
        ≤ ((k + 2).factorial : ℝ)⁻¹ *
          (2 * ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * ‖evalBasis (X - Y)‖) := by gcongr
      _ = (2 * ((k + 2 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) *
          ‖evalBasis (X - Y)‖ := by ring
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖evalBasis (X - Y)‖ :=
          mul_le_mul_of_nonneg_right (hfac_bound k (Nat.pos_of_ne_zero hk0)) (norm_nonneg _)

private lemma sinh_eq_zero_of_inner_zero {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1 / 4) (hY : ‖Y‖ ≤ 1 / 4)
    (h0 : frob ((NormedSpace.exp X - NormedSpace.exp (-X)) -
      (NormedSpace.exp Y - NormedSpace.exp (-Y))) (X - Y) = 0) : X = Y := by
  set R := (NormedSpace.exp X - NormedSpace.exp (-X) - (2 : ℝ) • X) -
    (NormedSpace.exp Y - NormedSpace.exp (-Y) - (2 : ℝ) • Y)
  have hsplit : (NormedSpace.exp X - NormedSpace.exp (-X)) -
      (NormedSpace.exp Y - NormedSpace.exp (-Y)) = (2 : ℝ) • (X - Y) + R := by
    dsimp [R]; rw [smul_sub]; abel
  rw [hsplit, frob_add_left, frob_smul_left] at h0
  have hcs := frob_cauchy_schwarz R (X - Y)
  have hR := frob_sinh_remainder_le hX hY
  have hge : -(1 / 2 : ℝ) * ‖evalBasis (X - Y)‖ ^ 2 ≤ frob R (X - Y) := by
    have h1 := neg_abs_le (frob R (X - Y))
    nlinarith [norm_nonneg (evalBasis (X - Y)), norm_nonneg (evalBasis R)]
  rw [frob_norm_sq] at h0
  have hsq0 : ‖evalBasis (X - Y)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖evalBasis (X - Y)‖]
  have hf0 : frob (X - Y) (X - Y) = 0 := by rw [frob_norm_sq]; exact hsq0
  exact sub_eq_zero.mp (frob_self_eq_zero.mp hf0)

private lemma semisimple_K_props
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (hs_lie : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    (hs_comm : s ≤ Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X}) :
    let K : Set (E →L[ℂ] E) := closure ((Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E))) : Submonoid (E →L[ℂ] E)) : Set (E →L[ℂ] E))
    IsClosed K ∧ IsCompact K ∧ (∀ g ∈ K, IsUnitary g) ∧
    (∀ g ∈ K, ∀ h ∈ K, g * h ∈ K) ∧ (∀ g ∈ K, g.adjoint ∈ K) ∧
    (∀ X ∈ s, NormedSpace.exp X ∈ K) ∧
    (∀ W : E →L[ℂ] E, IsSkew W → (∀ t : ℝ, NormedSpace.exp (t • W) ∈ K) → W ∈ s) := by
  intro K
  let G : Submonoid (E →L[ℂ] E) := Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E)))
  have hG_unitary : ∀ g ∈ G, IsUnitary g := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem _ h => rcases h with ⟨X, hX, rfl⟩; exact exp_isUnitary (hs_skew X hX)
    | one => exact isUnitary_one
    | mul _ _ _ _ hu hv => exact isUnitary_mul hu hv
  have hG_adj : ∀ g ∈ G, g.adjoint ∈ G := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨X, hX, rfl⟩
      rw [exp_adjoint, hs_skew X hX]
      exact Submonoid.subset_closure ⟨-X, s.neg_mem hX, rfl⟩
    | one => rw [ContinuousLinearMap.adjoint_one]; exact G.one_mem
    | mul u v _ _ hu hv => rw [adj_mul]; exact G.mul_mem hv hu
  have hK_closed : IsClosed K := isClosed_closure
  have hK_unitary : ∀ g ∈ K, IsUnitary g := by
    have hsub : (G : Set (E →L[ℂ] E)) ⊆ {u | IsUnitary u} := hG_unitary
    exact closure_minimal hsub isCompact_unitary.isClosed
  have hK_compact : IsCompact K := isCompact_unitary.of_isClosed_subset hK_closed hK_unitary
  have hK_mul : ∀ g ∈ K, ∀ h ∈ K, g * h ∈ K := by
    intro g hg h hh
    have hmap := image_closure_subset_closure_image (f := fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => p.1 * p.2)
      continuous_mul (s := (G : Set (E →L[ℂ] E)) ×ˢ (G : Set (E →L[ℂ] E)))
    have hmem : (g, h) ∈ closure ((G : Set (E →L[ℂ] E)) ×ˢ (G : Set (E →L[ℂ] E))) := by
      rw [closure_prod_eq]; exact ⟨hg, hh⟩
    have h1 := hmap ⟨(g, h), hmem, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact G.mul_mem hu hv
  have hK_adj : ∀ g ∈ K, g.adjoint ∈ K := by
    intro g hg
    have h1 := image_closure_subset_closure_image ContinuousLinearMap.adjoint.continuous ⟨g, hg, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨u, hu, rfl⟩
    exact hG_adj u hu
  have hK_exp_s : ∀ X ∈ s, NormedSpace.exp X ∈ K :=
    fun X hX => subset_closure (Submonoid.subset_closure ⟨X, hX, rfl⟩)
  have hK_det : ∀ (V : Submodule ℂ E), (∀ X ∈ s, ∀ v ∈ V, X v ∈ V) →
      ∀ g ∈ K, (∀ v ∈ V, g v ∈ V) ∧ detOn V g = 1 := by
    intro V hV
    have hclosed : IsClosed {g : E →L[ℂ] E | (∀ v ∈ V, g v ∈ V) ∧ detOn V g = 1} := by
      have h1 : IsClosed {g : E →L[ℂ] E | ∀ v ∈ V, g v ∈ V} := by
        have : {g : E →L[ℂ] E | ∀ v ∈ V, g v ∈ V} =
            ⋂ v : V, {g : E →L[ℂ] E | g (v : E) ∈ (V : Set E)} := by
          ext g; simp
        rw [this]
        exact isClosed_iInter fun v =>
          V.closed_of_finiteDimensional.preimage (ContinuousLinearMap.apply ℂ E (v : E)).continuous
      exact h1.inter (isClosed_eq (detOn_continuous V) continuous_const)
    refine closure_minimal ?_ hclosed
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨X, hX, rfl⟩
      refine ⟨exp_mapsTo_invariant (hV X hX),
        detOn_exp_eq_one_of_trace_zero (hs_skew X hX) V (hV X hX)
          (restrict_trace_zero_of_comm_span s hs_comm V hV X hX)⟩
    | one =>
      refine ⟨fun v hv => by simpa using hv, ?_⟩
      rw [detOn_eq_det V 1 (fun v hv => by simpa using hv)]
      have : (1 : E →L[ℂ] E).toLinearMap.restrict (p := V) (fun v hv => by simpa using hv) = LinearMap.id := by
        ext ⟨v, hv⟩; simp
      rw [this, LinearMap.det_id]
    | mul u v _ _ hu hv =>
      rcases hu with ⟨huV, huDet⟩
      rcases hv with ⟨hvV, hvDet⟩
      have huvV : ∀ w ∈ V, (u * v) w ∈ V := fun w hw => huV _ (hvV w hw)
      refine ⟨huvV, ?_⟩
      rw [detOn_eq_det V (u * v) huvV]
      have hcomp : (u * v).toLinearMap.restrict huvV =
          (u.toLinearMap.restrict huV) * (v.toLinearMap.restrict hvV) := by
        ext ⟨w, hw⟩; simp
      rw [hcomp, map_mul LinearMap.det, ← detOn_eq_det V u huV, ← detOn_eq_det V v hvV, huDet, hvDet, mul_one]
  -- Prove Ad(K)(s) ⊆ s
  have hK_ad_s : ∀ g ∈ K, ∀ X ∈ s, g * X * g.adjoint ∈ s := by
    have hclosed : IsClosed {g : E →L[ℂ] E | ∀ X ∈ s, g * X * g.adjoint ∈ s} := by
      have : {g : E →L[ℂ] E | ∀ X ∈ s, g * X * g.adjoint ∈ s} =
          ⋂ X : s, {g : E →L[ℂ] E | g * X.1 * g.adjoint ∈ (s : Set (E →L[ℂ] E))} := by
        ext g; simp
      rw [this]
      exact isClosed_iInter fun X =>
        s.closed_of_finiteDimensional.preimage
          ((continuous_id.mul continuous_const).mul ContinuousLinearMap.adjoint.continuous)
    refine closure_minimal ?_ hclosed
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨Y, hY, rfl⟩
      intro X hX
      rw [exp_adjoint, hs_skew Y hY]
      exact ad_exp_mem_subspace s hs_lie hY hX
    | one => intro X hX; rw [ContinuousLinearMap.adjoint_one]; simpa using hX
    | mul u v _ _ hu hv =>
      intro X hX
      have : (u * v) * X * (u * v).adjoint = u * (v * X * v.adjoint) * u.adjoint := by
        simp [adj_mul, mul_assoc]
      rw [this]
      exact hu _ (hv X hX)
  -- Prove Lie(K) = s
  have hK_lie : ∀ W : E →L[ℂ] E, IsSkew W → (∀ t : ℝ, NormedSpace.exp (t • W) ∈ K) → W ∈ s := by
    intro W hWskew hWK
    let uSub : Submodule ℝ (E →L[ℂ] E) :=
      { carrier := {X | IsSkew X}
        add_mem' := fun ha hb => isSkew_add ha hb
        zero_mem' := isSkew_zero
        smul_mem' := fun r _ ha => isSkew_smul r ha }
    obtain ⟨Ws, hWs, Wc, hWcu, hWW, horth⟩ := orthogonal_split s uSub hs_skew W hWskew
    have hWcK : ∀ t : ℝ, NormedSpace.exp (t • Wc) ∈ K := by
      intro t
      have h1 : Wc = W + (-Ws) := by rw [hWW]; abel
      rw [h1]
      have htrot := trotter_tendsto W (-Ws) hWskew (isSkew_neg (hs_skew Ws hWs)) t
      refine hK_closed.mem_of_tendsto htrot (Filter.Eventually.of_forall fun m => ?_)
      have hK_pow : ∀ u ∈ K, ∀ n : ℕ, u ^ n ∈ K := by
        intro u hu n
        induction n with
        | zero =>
          have : (1 : E →L[ℂ] E) = NormedSpace.exp 0 := NormedSpace.exp_zero.symm
          rw [pow_zero, this]; exact hK_exp_s 0 s.zero_mem
        | succ n ih => rw [pow_succ]; exact hK_mul _ ih _ hu
      exact hK_pow _ (hK_mul _ (hWK _) _ (hK_exp_s _ (s.smul_mem _ (s.neg_mem hWs)))) m
    have hWc_comm : ∀ X ∈ s, Wc * X - X * Wc = 0 := by
      intro X hX
      have hcomm_in_s : Wc * X - X * Wc ∈ s := by
        have hcurve : ∀ t : ℝ, NormedSpace.exp (t • Wc) * X * NormedSpace.exp (-(t • Wc)) ∈ s := by
          intro t
          have hadj : NormedSpace.exp (-(t • Wc)) = (NormedSpace.exp (t • Wc)).adjoint := by
            rw [exp_adjoint, isSkew_smul t hWcu]
          rw [hadj]
          exact hK_ad_s _ (hWcK t) X hX
        have hder : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Wc) * X * NormedSpace.exp (-(t • Wc)))
            (Wc * X - X * Wc) 0 := by
          have hd1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Wc (0 : ℝ)
          have hd2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (-(t • Wc))) (-Wc) 0 := by
            have h0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Wc) (0 : ℝ)
            have heq : (fun t : ℝ => NormedSpace.exp (-(t • Wc))) = fun t : ℝ => NormedSpace.exp (t • (-Wc)) := by
              ext t; rw [smul_neg]
            rw [heq]
            refine h0.congr_deriv ?_
            rw [zero_smul, NormedSpace.exp_zero, one_mul]
          have h12 := (hd1.mul_const X).mul hd2
          refine h12.congr_deriv ?_
          rw [zero_smul, NormedSpace.exp_zero, one_mul, neg_zero, NormedSpace.exp_zero, mul_one, mul_neg]
          abel
        have hlim : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • Wc) * X *
            NormedSpace.exp (-(t • Wc)) - X)) (𝓝[≠] 0) (𝓝 (Wc * X - X * Wc)) := by
          have := hder.tendsto_slope_zero
          simpa [NormedSpace.exp_zero] using this
        refine s.closed_of_finiteDimensional.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t => ?_)
        exact s.smul_mem _ (s.sub_mem (hcurve t) hX)
      rw [← frob_self_eq_zero]
      rw [frob_ad_invariant hWcu (hs_skew X hX)]
      exact horth _ (hs_lie X hX _ hcomm_in_s)
    have hWc0 : Wc = 0 := schur_vanish s hs_skew hs_comm K hK_det Wc hWcK hWc_comm
    rw [hWW, hWc0, add_zero]
    exact hWs
  exact ⟨hK_closed, hK_compact, hK_unitary, hK_mul, hK_adj, hK_exp_s, hK_lie⟩

private lemma hasDerivAt_frob_exp_right (M D : E →L[ℂ] E) :
    HasDerivAt (fun t : ℝ => frob M (NormedSpace.exp (t • D))) (frob M D) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hder_op : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D)) D 0 := by
    simpa [zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
  have hlim_op : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • D) - 1)) (𝓝[≠] 0) (𝓝 D) := by
    simpa [zero_smul, NormedSpace.exp_zero] using hder_op.tendsto_slope_zero
  have hlim := ((frob_continuous_right M).continuousAt.tendsto).comp hlim_op
  refine hlim.congr fun t => ?_
  dsimp [Function.comp_def]
  rw [frob_smul_right, frob_sub_right, zero_smul, NormedSpace.exp_zero, zero_add]

private lemma hasDerivAt_frob_exp_left (M D : E →L[ℂ] E) :
    HasDerivAt (fun t : ℝ => frob (M * NormedSpace.exp (t • D)) 1) (frob (M * D) 1) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hder_op : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D)) D 0 := by
    simpa [zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
  have hlim_op : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • D) - 1)) (𝓝[≠] 0) (𝓝 D) := by
    simpa [zero_smul, NormedSpace.exp_zero] using hder_op.tendsto_slope_zero
  have hcont : Continuous (fun Z : E →L[ℂ] E => frob (M * Z) 1) :=
    (frob_continuous_left 1).comp (continuous_const.mul continuous_id)
  have hlim := (hcont.continuousAt.tendsto).comp hlim_op
  refine hlim.congr fun t => ?_
  dsimp [Function.comp_def]
  rw [mul_smul_comm, mul_sub, mul_one, frob_smul_left, frob_sub_left, zero_smul, NormedSpace.exp_zero,
    mul_one, zero_add]

private lemma energy_min_step_eq
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (K : Set (E →L[ℂ] E))
    (hK_unitary : ∀ g ∈ K, IsUnitary g)
    (hK_mul : ∀ g ∈ K, ∀ h ∈ K, g * h ∈ K)
    (hK_exp_s : ∀ X ∈ s, NormedSpace.exp X ∈ K)
    {N : ℕ} {g : E →L[ℂ] E}
    (p : Fin (N + 1) → (E →L[ℂ] E))
    (hpK : ∀ i, p i ∈ K) (hp0 : p 0 = 1) (hpN : p (Fin.last N) = g)
    (hp_min : ∀ q : Fin (N + 1) → (E →L[ℂ] E), (∀ i, q i ∈ K) → q 0 = 1 → q (Fin.last N) = g →
      ∑ i : Fin N, frob (p i.succ - p i.castSucc) (p i.succ - p i.castSucc) ≤
      ∑ i : Fin N, frob (q i.succ - q i.castSucc) (q i.succ - q i.castSucc))
    (X : Fin N → (E →L[ℂ] E))
    (hXs : ∀ i, X i ∈ s) (hX_norm : ∀ i, ‖X i‖ < 1 / 4)
    (hX_exp : ∀ i, NormedSpace.exp (X i) = (p i.castSucc).adjoint * p i.succ)
    (j : ℕ) (hj : j + 1 < N) :
    X ⟨j + 1, hj⟩ = X ⟨j, by omega⟩ := by
  let u : Fin N → (E →L[ℂ] E) := fun i => (p i.castSucc).adjoint * p i.succ
  let j0 : Fin N := ⟨j, by omega⟩
  let j1 : Fin N := ⟨j + 1, hj⟩
  let vIdx : Fin (N + 1) := ⟨j + 1, by omega⟩
  let D : E →L[ℂ] E := X j1 - X j0
  have hDs : D ∈ s := s.sub_mem (hXs j1) (hXs j0)
  have hDskew : IsSkew D := hs_skew D hDs
  let γ : ℝ → Fin (N + 1) → (E →L[ℂ] E) := fun t =>
    Function.update p vIdx (p vIdx * NormedSpace.exp (t • D))
  have hmin0 : IsLocalMin (fun t : ℝ => ∑ i : Fin N,
      frob (γ t i.succ - γ t i.castSucc) (γ t i.succ - γ t i.castSucc)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hγ0 : γ 0 = p := by
      ext i; dsimp [γ]; by_cases hi : i = vIdx
      · subst hi; simp [NormedSpace.exp_zero]
      · rw [Function.update_of_ne hi]
    dsimp only
    rw [hγ0]
    refine hp_min (γ t) (fun i => ?_) ?_ ?_
    · dsimp [γ]; by_cases hi : i = vIdx
      · subst hi; rw [Function.update_self]
        exact hK_mul _ (hpK _) _ (hK_exp_s _ (s.smul_mem t hDs))
      · rw [Function.update_of_ne hi]; exact hpK i
    · dsimp [γ]
      have hne : (0 : Fin (N + 1)) ≠ vIdx := by intro h; have := congrArg Fin.val h; simp [vIdx] at this
      rw [Function.update_of_ne hne]; exact hp0
    · dsimp [γ]
      have hne : Fin.last N ≠ vIdx := by intro h; have := congrArg Fin.val h; simp [vIdx] at this; omega
      rw [Function.update_of_ne hne]; exact hpN
  have htr_adj : ∀ M : E →L[ℂ] E, (LinearMap.trace ℂ E M.adjoint.toLinearMap).re =
      (LinearMap.trace ℂ E M.toLinearMap).re := by
    intro M
    rw [trace_eq_sum_inner, trace_eq_sum_inner, Complex.re_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
  have hfrob_adj_skew : ∀ M : E →L[ℂ] E, frob M.adjoint D = -frob M D := by
    intro M
    rw [frob_eq_trace_re, frob_eq_trace_re, ContinuousLinearMap.adjoint_adjoint, ← htr_adj (M * D)]
    have h1 : (M * D).adjoint = (-D) * M.adjoint := by rw [adj_mul, hDskew]
    rw [h1]
    have h2 : LinearMap.trace ℂ E ((-D) * M.adjoint).toLinearMap =
        -(LinearMap.trace ℂ E (M.adjoint * D).toLinearMap) := by
      have ht := LinearMap.trace_mul_comm (R := ℂ) (M := E) (-D).toLinearMap M.adjoint.toLinearMap
      change LinearMap.trace ℂ E ((-D).toLinearMap * M.adjoint.toLinearMap) = _
      rw [ht]
      have hneg : M.adjoint.toLinearMap * (-D).toLinearMap = -(M.adjoint * D).toLinearMap := by
        ext v; simp
      rw [hneg, map_neg]
    rw [h2, Complex.neg_re]
  have hfrob_mul_one : ∀ M : E →L[ℂ] E, frob (M * D) 1 = -frob M D := by
    intro M
    rw [frob_eq_trace_re, mul_one, htr_adj (M * D), ← hfrob_adj_skew M, frob_eq_trace_re,
      ContinuousLinearMap.adjoint_adjoint]
  have hterm_deriv : ∀ i : Fin N,
      HasDerivAt (fun t : ℝ => frob (γ t i.succ - γ t i.castSucc) (γ t i.succ - γ t i.castSucc))
        (if i = j0 then 2 * frob (u j0) D
         else if i = j1 then -2 * frob (u j1) D
         else 0) 0 := by
    intro i
    by_cases hi0 : i = j0
    · subst hi0
      rw [if_pos rfl]
      have hsucc : j0.succ = vIdx := by ext; rfl
      have hcast_ne : j0.castSucc ≠ vIdx := by intro h; have := congrArg Fin.val h; simp [j0, vIdx] at this
      have heq_fn : ∀ t : ℝ,
          frob (γ t j0.succ - γ t j0.castSucc) (γ t j0.succ - γ t j0.castSucc) =
            frob (1 : E →L[ℂ] E) 1 + frob (1 : E →L[ℂ] E) 1 -
              2 * frob (u j0 * NormedSpace.exp (t • D)) 1 := by
        intro t
        have h1 : γ t j0.succ = p vIdx * NormedSpace.exp (t • D) := by
          dsimp [γ]; rw [hsucc, Function.update_self]
        have h2 : γ t j0.castSucc = p j0.castSucc := by
          dsimp [γ]; rw [Function.update_of_ne hcast_ne]
        rw [h1, h2, frob_sub_left, frob_sub_right, frob_sub_right]
        have hu1 := hK_unitary _ (hpK vIdx)
        have hu2 := hK_unitary _ (hpK j0.castSucc)
        have hue := exp_isUnitary (isSkew_smul t hDskew)
        have hn1 : frob (p vIdx * NormedSpace.exp (t • D)) (p vIdx * NormedSpace.exp (t • D)) =
            frob (1 : E →L[ℂ] E) 1 := by
          simpa using frob_unitary_left (isUnitary_mul hu1 hue) (1 : E →L[ℂ] E) 1
        have hn2 : frob (p j0.castSucc) (p j0.castSucc) = frob (1 : E →L[ℂ] E) 1 := by
          simpa using frob_unitary_left hu2 (1 : E →L[ℂ] E) 1
        have hcross : frob (p vIdx * NormedSpace.exp (t • D)) (p j0.castSucc) =
            frob (u j0 * NormedSpace.exp (t • D)) 1 := by
          have h3 := frob_unitary_left (isUnitary_adjoint hu2)
            (p vIdx * NormedSpace.exp (t • D)) (p j0.castSucc)
          rw [← h3, ← mul_assoc, hu2.1]
          have h4 : (p j0.castSucc).adjoint * p vIdx = u j0 := by dsimp [u]; rw [hsucc]
          rw [h4]
        rw [hn1, hn2, frob_comm (p j0.castSucc), hcross]; ring
      have hd := (hasDerivAt_const (0 : ℝ) (frob (1 : E →L[ℂ] E) 1 + frob (1 : E →L[ℂ] E) 1)).sub
        ((hasDerivAt_frob_exp_left (u j0) D).const_mul 2)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_fn)).congr_deriv ?_
      rw [hfrob_mul_one]; ring
    · rw [if_neg hi0]
      by_cases hi1 : i = j1
      · subst hi1
        rw [if_pos rfl]
        have hcast : j1.castSucc = vIdx := by ext; rfl
        have hsucc_ne : j1.succ ≠ vIdx := by intro h; have := congrArg Fin.val h; simp [j1, vIdx] at this
        have heq_fn : ∀ t : ℝ,
            frob (γ t j1.succ - γ t j1.castSucc) (γ t j1.succ - γ t j1.castSucc) =
              frob (1 : E →L[ℂ] E) 1 + frob (1 : E →L[ℂ] E) 1 -
                2 * frob (u j1) (NormedSpace.exp (t • D)) := by
          intro t
          have h1 : γ t j1.succ = p j1.succ := by
            dsimp [γ]; rw [Function.update_of_ne hsucc_ne]
          have h2 : γ t j1.castSucc = p vIdx * NormedSpace.exp (t • D) := by
            dsimp [γ]; rw [hcast, Function.update_self]
          rw [h1, h2, frob_sub_left, frob_sub_right, frob_sub_right]
          have hu1 := hK_unitary _ (hpK j1.succ)
          have hu2 := hK_unitary _ (hpK vIdx)
          have hue := exp_isUnitary (isSkew_smul t hDskew)
          have hn1 : frob (p j1.succ) (p j1.succ) = frob (1 : E →L[ℂ] E) 1 := by
            simpa using frob_unitary_left hu1 (1 : E →L[ℂ] E) 1
          have hn2 : frob (p vIdx * NormedSpace.exp (t • D)) (p vIdx * NormedSpace.exp (t • D)) =
              frob (1 : E →L[ℂ] E) 1 := by
            simpa using frob_unitary_left (isUnitary_mul hu2 hue) (1 : E →L[ℂ] E) 1
          have hcross : frob (p j1.succ) (p vIdx * NormedSpace.exp (t • D)) =
              frob (u j1) (NormedSpace.exp (t • D)) := by
            have h3 := frob_unitary_left (isUnitary_adjoint hu2)
              (p j1.succ) (p vIdx * NormedSpace.exp (t • D))
            rw [← h3, ← mul_assoc, hu2.1, one_mul]
            have h4 : (p vIdx).adjoint * p j1.succ = u j1 := by dsimp [u]; rw [hcast]
            rw [h4]
          rw [hn1, hn2, frob_comm (p vIdx * NormedSpace.exp (t • D)), hcross]; ring
        have hd := (hasDerivAt_const (0 : ℝ) (frob (1 : E →L[ℂ] E) 1 + frob (1 : E →L[ℂ] E) 1)).sub
          ((hasDerivAt_frob_exp_right (u j1) D).const_mul 2)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_fn)).congr_deriv ?_
        ring
      · rw [if_neg hi1]
        have hsucc_ne : i.succ ≠ vIdx := by
          intro h; apply hi0; ext; have := congrArg Fin.val h; simp [j0, vIdx] at this ⊢; omega
        have hcast_ne : i.castSucc ≠ vIdx := by
          intro h; apply hi1; ext; have := congrArg Fin.val h; simp [j1, vIdx] at this ⊢; omega
        have hconst : ∀ t : ℝ,
            frob (γ t i.succ - γ t i.castSucc) (γ t i.succ - γ t i.castSucc) =
              frob (p i.succ - p i.castSucc) (p i.succ - p i.castSucc) := by
          intro t; dsimp [γ]; rw [Function.update_of_ne hsucc_ne, Function.update_of_ne hcast_ne]
        exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
  have hE_deriv : HasDerivAt (fun t : ℝ => ∑ i : Fin N,
      frob (γ t i.succ - γ t i.castSucc) (γ t i.succ - γ t i.castSucc))
      (2 * frob (u j0) D - 2 * frob (u j1) D) 0 := by
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hterm_deriv i
    refine hsum.congr_deriv ?_
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    have hsum2 : ∑ x ∈ Finset.univ.erase j0, (if x = j1 then -2 * frob (u j1) D else 0) =
        -2 * frob (u j1) D := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have hsplit : ∑ i : Fin N,
        (if i = j0 then 2 * frob (u j0) D else if i = j1 then -2 * frob (u j1) D else 0) =
        2 * frob (u j0) D + ∑ i ∈ Finset.univ.erase j0,
          (if i = j1 then -2 * frob (u j1) D else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    linarith
  have hderiv0 : 2 * frob (u j0) D - 2 * frob (u j1) D = 0 := hmin0.hasDerivAt_eq_zero hE_deriv
  have hdiff0 : frob (u j1 - u j0) D = 0 := by
    rw [frob_sub_left]; linarith
  have hsinh0 : frob ((NormedSpace.exp (X j1) - NormedSpace.exp (-X j1)) -
      (NormedSpace.exp (X j0) - NormedSpace.exp (-X j0))) (X j1 - X j0) = 0 := by
    have hX_exp' : ∀ i : Fin N, NormedSpace.exp (X i) = u i := hX_exp
    have hu1_adj : NormedSpace.exp (-X j1) = (u j1).adjoint := by
      rw [← hX_exp' j1, exp_adjoint, hs_skew _ (hXs j1)]
    have hu0_adj : NormedSpace.exp (-X j0) = (u j0).adjoint := by
      rw [← hX_exp' j0, exp_adjoint, hs_skew _ (hXs j0)]
    rw [hX_exp' j1, hX_exp' j0, hu1_adj, hu0_adj]
    have hre : (u j1 - (u j1).adjoint) - (u j0 - (u j0).adjoint) =
        (u j1 - u j0) - (u j1 - u j0).adjoint := by
      simp only [map_sub]; abel
    rw [hre, frob_sub_left, hfrob_adj_skew (u j1 - u j0)]
    change frob (u j1 - u j0) D - -frob (u j1 - u j0) D = 0
    linarith
  exact sinh_eq_zero_of_inner_zero (le_of_lt (hX_norm j1)) (le_of_lt (hX_norm j0)) hsinh0

private lemma semisimple_energy_min
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (K : Set (E →L[ℂ] E))
    (hK_closed : IsClosed K)
    (hK_compact : IsCompact K)
    (hK_unitary : ∀ g ∈ K, IsUnitary g)
    (hK_mul : ∀ g ∈ K, ∀ h ∈ K, g * h ∈ K)
    (hK_adj : ∀ g ∈ K, g.adjoint ∈ K)
    (hK_exp_s : ∀ X ∈ s, NormedSpace.exp X ∈ K)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hlocal : ∀ g ∈ K, ‖g - 1‖ < ε → ∃ X ∈ s, ‖X‖ < 1 / 4 ∧ NormedSpace.exp X = g)
    {A B : E →L[ℂ] E} (hA : A ∈ s) (hB : B ∈ s) :
    ∃ C ∈ s, NormedSpace.exp C = NormedSpace.exp A * NormedSpace.exp B := by
  -- Discrete energy minimization on K^{N+1}!
  set g := NormedSpace.exp A * NormedSpace.exp B
  have hgK : g ∈ K := hK_mul _ (hK_exp_s A hA) _ (hK_exp_s B hB)
  -- Upper bound on Frobenius energy of explicit 2M-step path
  let R : ℝ := (Module.finrank ℂ E : ℝ) * (2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (2 * ‖A‖) (2 * ‖B‖)) (4 * R / ε ^ 2))
  let M' : ℕ := max M 1
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  have hM'_ge : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast le_max_left M 1
  let N : ℕ := 2 * M'
  let Paths : Set (Fin (N + 1) → (E →L[ℂ] E)) :=
    {p | (∀ j, p j ∈ K) ∧ p 0 = 1 ∧ p (Fin.last N) = g}
  have hPaths_compact : IsCompact Paths := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin (N + 1) => K) := isCompact_univ_pi fun _ => hK_compact
    have hclosed : IsClosed Paths := by
      have h1 : IsClosed {p : Fin (N + 1) → (E →L[ℂ] E) | ∀ j, p j ∈ K} := by
        have : {p : Fin (N + 1) → (E →L[ℂ] E) | ∀ j, p j ∈ K} = ⋂ j, {p | p j ∈ K} := by ext p; simp
        rw [this]; exact isClosed_iInter fun j => hK_closed.preimage (continuous_apply j)
      have h2 : IsClosed {p : Fin (N + 1) → (E →L[ℂ] E) | p 0 = 1} :=
        isClosed_eq (continuous_apply 0) continuous_const
      have h3 : IsClosed {p : Fin (N + 1) → (E →L[ℂ] E) | p (Fin.last N) = g} :=
        isClosed_eq (continuous_apply (Fin.last N)) continuous_const
      exact h1.inter (h2.inter h3)
    exact hbox.of_isClosed_subset hclosed (fun p hp j _ => hp.1 j)
  -- Explicit trial path p0 in Paths
  let p0 : Fin (N + 1) → (E →L[ℂ] E) := fun j =>
    if j.1 ≤ M' then NormedSpace.exp (((j.1 : ℝ) / (M' : ℝ)) • A)
    else NormedSpace.exp A * NormedSpace.exp ((((j.1 - M' : ℕ) : ℝ) / (M' : ℝ)) • B)
  have hp0_mem : p0 ∈ Paths := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · dsimp [p0]
      split_ifs
      · exact hK_exp_s _ (s.smul_mem _ hA)
      · exact hK_mul _ (hK_exp_s A hA) _ (hK_exp_s _ (s.smul_mem _ hB))
    · dsimp [p0]; simp [NormedSpace.exp_zero]
    · dsimp [p0]
      have hnot : ¬ (N ≤ M') := by dsimp [N]; omega
      rw [if_neg hnot]
      have hsub : N - M' = M' := by dsimp [N]; omega
      rw [hsub, div_self (ne_of_gt hM'_pos), one_smul]
  let Energy : (Fin (N + 1) → (E →L[ℂ] E)) → ℝ := fun p =>
    ∑ j : Fin N, frob (p j.succ - p j.castSucc) (p j.succ - p j.castSucc)
  have hEnergy_cont : Continuous Energy := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact frob_self_continuous.comp ((continuous_apply j.succ).sub (continuous_apply j.castSucc))
  obtain ⟨p, hp_mem, hp_min⟩ := hPaths_compact.exists_isMinOn ⟨p0, hp0_mem⟩ hEnergy_cont.continuousOn
  -- Bound Energy p <= Energy p0 < ε^2
  have hstep_norm_exp : ∀ X : E →L[ℂ] E, ‖X‖ ≤ 1 / 2 → ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
    intro X hX
    have h1 := norm_exp_sub_one_add_le (by linarith : ‖X‖ ≤ 1)
    have h2 : NormedSpace.exp X - 1 = (NormedSpace.exp X - (1 + X)) + X := by abel
    rw [h2]
    calc ‖(NormedSpace.exp X - (1 + X)) + X‖ ≤ ‖NormedSpace.exp X - (1 + X)‖ + ‖X‖ := norm_add_le _ _
      _ ≤ ‖X‖ ^ 2 + ‖X‖ := by gcongr
      _ ≤ 2 * ‖X‖ := by nlinarith [norm_nonneg X]
  have hp0_energy : Energy p0 < ε ^ 2 := by
    have hstep_le : ∀ j : Fin N,
        frob (p0 j.succ - p0 j.castSucc) (p0 j.succ - p0 j.castSucc) ≤
          4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2 := by
      intro j
      by_cases hj : j.1 < M'
      · have h1 : j.1 ≤ M' := le_of_lt hj
        have h2 : j.1 + 1 ≤ M' := hj
        have hp1 : p0 j.castSucc = NormedSpace.exp (((j.1 : ℝ) / (M' : ℝ)) • A) := by
          dsimp [p0]; exact if_pos h1
        have hp2 : p0 j.succ = NormedSpace.exp ((((j.1 + 1 : ℕ) : ℝ) / (M' : ℝ)) • A) := by
          dsimp [p0]; exact if_pos h2
        have hfactor : p0 j.succ - p0 j.castSucc =
            p0 j.castSucc * (NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • A) - 1) := by
          rw [hp1, hp2, mul_sub, mul_one, ← exp_add_comm (Commute.smul_left (Commute.smul_right (Commute.refl A) _) _)]
          congr 2; push_cast; rw [← add_smul]; congr 1; ring
        rw [hfactor, frob_unitary_left (hK_unitary _ (hp0_mem.1 j.castSucc))]
        have hsm : ‖((1 : ℝ) / (M' : ℝ)) • A‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div]
          have hA2 : 2 * ‖A‖ < (M' : ℝ) :=
            lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM) hM'_ge
          rw [inv_mul_eq_div, div_le_iff₀ hM'_pos]; linarith
        have hn1 := hstep_norm_exp _ hsm
        calc frob (NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • A) - 1) _
            ≤ (Module.finrank ℂ E : ℝ) * ‖NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • A) - 1‖ ^ 2 :=
              frob_le_finrank_mul_opNorm_sq _
          _ ≤ (Module.finrank ℂ E : ℝ) * (2 * ‖((1 : ℝ) / (M' : ℝ)) • A‖) ^ 2 := by
              gcongr
          _ = 4 * (Module.finrank ℂ E : ℝ) * ‖A‖ ^ 2 / (M' : ℝ) ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
          _ ≤ 4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2 := by
              gcongr; nlinarith [norm_nonneg B]
      · push_neg at hj
        have hnot2 : ¬ (j.1 + 1 ≤ M') := by omega
        have hp1 : p0 j.castSucc =
            NormedSpace.exp A * NormedSpace.exp ((((j.1 - M' : ℕ) : ℝ) / (M' : ℝ)) • B) := by
          dsimp [p0]
          split_ifs with hle
          · have heq : j.1 = M' := le_antisymm hle hj
            rw [heq, Nat.sub_self, div_self (ne_of_gt hM'_pos), one_smul]
            simp [NormedSpace.exp_zero]
          · rfl
        have hp2 : p0 j.succ =
            NormedSpace.exp A * NormedSpace.exp ((((j.1 + 1 - M' : ℕ) : ℝ) / (M' : ℝ)) • B) := by
          dsimp [p0]; exact if_neg hnot2
        have hfactor : p0 j.succ - p0 j.castSucc =
            p0 j.castSucc * (NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • B) - 1) := by
          rw [hp1, hp2, mul_sub, mul_one, mul_assoc,
            ← exp_add_comm (Commute.smul_left (Commute.smul_right (Commute.refl B) _) _)]
          congr 3
          have hsub : j.1 + 1 - M' = (j.1 - M') + 1 := by omega
          rw [hsub]; push_cast; rw [← add_smul]; congr 1; ring
        rw [hfactor, frob_unitary_left (hK_unitary _ (hp0_mem.1 j.castSucc))]
        have hsm : ‖((1 : ℝ) / (M' : ℝ)) • B‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div]
          have hB2 : 2 * ‖B‖ < (M' : ℝ) :=
            lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM) hM'_ge
          rw [inv_mul_eq_div, div_le_iff₀ hM'_pos]; linarith
        have hn1 := hstep_norm_exp _ hsm
        calc frob (NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • B) - 1) _
            ≤ (Module.finrank ℂ E : ℝ) * ‖NormedSpace.exp (((1 : ℝ) / (M' : ℝ)) • B) - 1‖ ^ 2 :=
              frob_le_finrank_mul_opNorm_sq _
          _ ≤ (Module.finrank ℂ E : ℝ) * (2 * ‖((1 : ℝ) / (M' : ℝ)) • B‖) ^ 2 := by gcongr
          _ = 4 * (Module.finrank ℂ E : ℝ) * ‖B‖ ^ 2 / (M' : ℝ) ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
          _ ≤ 4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2 := by
              gcongr; nlinarith [norm_nonneg A]
    have hsum_le : Energy p0 ≤
        (N : ℝ) * (4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2) := by
      calc Energy p0 ≤ ∑ _j : Fin N, (4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2) :=
            Finset.sum_le_sum fun j _ => hstep_le j
        _ = _ := by simp
    have hR_le : (N : ℝ) * (4 * (Module.finrank ℂ E : ℝ) * (‖A‖ ^ 2 + ‖B‖ ^ 2) / (M' : ℝ) ^ 2) ≤
        4 * R / (M' : ℝ) := by
      have hN' : (N : ℝ) = 2 * (M' : ℝ) := by dsimp [N]; push_cast; ring
      rw [hN']
      dsimp [R]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hM'_pos]
      have : (0 : ℝ) ≤ (Module.finrank ℂ E : ℝ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg (M' : ℝ)]
    have hlt : 4 * R / (M' : ℝ) < ε ^ 2 := by
      have hM_R : 4 * R / ε ^ 2 < (M' : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM) hM'_ge
      rw [div_lt_iff₀ hM'_pos]
      rw [div_lt_iff₀ (sq_pos_of_pos hε_pos)] at hM_R
      linarith
    linarith
  have hp_energy : Energy p < ε ^ 2 := lt_of_le_of_lt (hp_min hp0_mem) hp0_energy
  -- Each increment u_j = (p j)* * p (j+1) lies in K and has ‖u_j - 1‖ < ε, so u_j = exp X_j!
  let u : Fin N → (E →L[ℂ] E) := fun j => (p j.castSucc).adjoint * p j.succ
  have hu_K : ∀ j : Fin N, u j ∈ K :=
    fun j => hK_mul _ (hK_adj _ (hp_mem.1 j.castSucc)) _ (hp_mem.1 j.succ)
  have hu_norm : ∀ j : Fin N, ‖u j - 1‖ < ε := by
    intro j
    have hsq : ‖u j - 1‖ ^ 2 < ε ^ 2 := by
      have h1 : frob (u j - 1) (u j - 1) =
          frob (p j.succ - p j.castSucc) (p j.succ - p j.castSucc) := by
        have hu' : u j - 1 = (p j.castSucc).adjoint * (p j.succ - p j.castSucc) := by
          dsimp [u]; rw [mul_sub, (hK_unitary _ (hp_mem.1 j.castSucc)).1]
        rw [hu', frob_unitary_left (isUnitary_adjoint (hK_unitary _ (hp_mem.1 j.castSucc)))]
      have h2 : frob (p j.succ - p j.castSucc) (p j.succ - p j.castSucc) ≤ Energy p :=
        Finset.single_le_sum (f := fun i : Fin N => frob (p i.succ - p i.castSucc) (p i.succ - p i.castSucc))
          (fun i _ => frob_self_nonneg _) (Finset.mem_univ j)
      exact lt_of_le_of_lt (le_trans (opNorm_sq_le_frob _) (h1 ▸ h2)) hp_energy
    nlinarith [norm_nonneg (u j - 1)]
  have hX_ex : ∀ j : Fin N, ∃ X ∈ s, ‖X‖ < 1 / 4 ∧ NormedSpace.exp X = u j :=
    fun j => hlocal (u j) (hu_K j) (hu_norm j)
  choose X hXs hX_norm hX_exp using hX_ex
  have hX_step : ∀ j : ℕ, (hj : j + 1 < N) → X ⟨j + 1, hj⟩ = X ⟨j, by omega⟩ := fun j hj =>
    energy_min_step_eq s hs_skew K hK_unitary hK_mul hK_exp_s p hp_mem.1 hp_mem.2.1 hp_mem.2.2
      (fun q hqK hq0 hqN => hp_min ⟨hqK, hq0, hqN⟩) X hXs hX_norm hX_exp j hj
  -- All X j equal X 0!
  have hN_pos : 0 < N := by dsimp [N]; have : 1 ≤ M' := le_max_right M 1; omega
  let jStart : Fin N := ⟨0, hN_pos⟩
  have hX_const : ∀ j : Fin N, X j = X jStart := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hX_step k hk, ih (by omega)]
  -- Telescope p k = (exp (X jStart)) ^ k
  have hp_pow : ∀ k : ℕ, (hk : k ≤ N) → p ⟨k, Nat.lt_succ_of_le hk⟩ = (NormedSpace.exp (X jStart)) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _; simpa [pow_zero] using hp_mem.2.1
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hu_eq : p ⟨k + 1, Nat.lt_succ_of_le hk⟩ = p ⟨k, Nat.lt_succ_of_le (le_of_lt hkN)⟩ * u ⟨k, hkN⟩ := by
        dsimp [u]
        rw [← mul_assoc, (hK_unitary _ (hp_mem.1 _)).2, one_mul]
      rw [hu_eq, ih (le_of_lt hkN), ← hX_exp ⟨k, hkN⟩, hX_const ⟨k, hkN⟩, pow_succ]
  refine ⟨(N : ℝ) • X jStart, s.smul_mem (N : ℝ) (hXs jStart), ?_⟩
  rw [exp_nat_smul, ← hp_pow N le_rfl]
  exact hp_mem.2.2

private lemma semisimple_exp_prod
    (s : Submodule ℝ (E →L[ℂ] E))
    (hs_skew : ∀ X ∈ s, IsSkew X)
    (hs_lie : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    (hs_comm : s ≤ Submodule.span ℝ {C : E →L[ℂ] E | ∃ X ∈ s, ∃ Y ∈ s, C = X * Y - Y * X})
    {A B : E →L[ℂ] E} (hA : A ∈ s) (hB : B ∈ s) :
    ∃ C ∈ s, NormedSpace.exp C = NormedSpace.exp A * NormedSpace.exp B := by
  obtain ⟨hK_closed, hK_compact, hK_unitary, hK_mul, hK_adj, hK_exp_s, hK_lie⟩ :=
    semisimple_K_props s hs_skew hs_lie hs_comm
  obtain ⟨ε, hε_pos, hlocal⟩ :=
    local_exp_surj s hs_skew _ hK_closed hK_unitary hK_mul hK_adj hK_exp_s hK_lie
  exact semisimple_energy_min s hs_skew _ hK_closed hK_compact hK_unitary hK_mul hK_adj hK_exp_s
    hε_pos hlocal hA hB

end Proof

end OMA.P_mo_351946

theorem OMA.solution : type_of% @OMA.S_mo_351946.main := by
  intro E _ _ _ _ A B
  let : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  rintro ⟨hA, hB⟩
  let gLie := LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E))
  let g : Submodule ℝ (E →L[ℂ] E) := gLie.toSubmodule
  have hAg : A ∈ g := LieSubalgebra.subset_lieSpan (by simp)
  have hBg : B ∈ g := LieSubalgebra.subset_lieSpan (by simp)
  have hg_skew : ∀ X ∈ g, OMA.P_mo_351946.IsSkew X :=
    OMA.P_mo_351946.mem_lieSpan_isSkew hA hB
  have hg_lie : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g :=
    fun X hX Y hY => gLie.lie_mem hX hY
  obtain ⟨z, s, hz_prop, hs_le, hsplit, hs_lie, hs_comm⟩ :=
    OMA.P_mo_351946.reductive_decomp g hg_skew hg_lie
  obtain ⟨Az, hAz, As, hAs, hAeq⟩ := hsplit A hAg
  obtain ⟨Bz, hBz, Bs, hBs, hBeq⟩ := hsplit B hBg
  obtain ⟨Cs, hCs, hCexp⟩ := OMA.P_mo_351946.semisimple_exp_prod s (fun X hX => hg_skew X (hs_le X hX))
    hs_lie hs_comm hAs hBs
  refine ⟨Az + Bz + Cs, g.add_mem (g.add_mem (hz_prop Az hAz).1 (hz_prop Bz hBz).1) (hs_le Cs hCs), ?_⟩
  have hcomm_AzAs : Commute Az As := sub_eq_zero.mp ((hz_prop Az hAz).2 As (hs_le As hAs))
  have hcomm_BzBs : Commute Bz Bs := sub_eq_zero.mp ((hz_prop Bz hBz).2 Bs (hs_le Bs hBs))
  have hcomm_AzBz : Commute Az Bz := sub_eq_zero.mp ((hz_prop Az hAz).2 Bz (hz_prop Bz hBz).1)
  have hcomm_AzCs : Commute Az Cs := sub_eq_zero.mp ((hz_prop Az hAz).2 Cs (hs_le Cs hCs))
  have hcomm_BzCs : Commute Bz Cs := sub_eq_zero.mp ((hz_prop Bz hBz).2 Cs (hs_le Cs hCs))
  have hcomm_AsBz : Commute As Bz := (sub_eq_zero.mp ((hz_prop Bz hBz).2 As (hs_le As hAs))).symm
  have hcomm_zCs : Commute (Az + Bz) Cs := hcomm_AzCs.add_left hcomm_BzCs
  rw [OMA.P_mo_351946.exp_add_comm hcomm_zCs, OMA.P_mo_351946.exp_add_comm hcomm_AzBz,
    hCexp, hAeq, hBeq, OMA.P_mo_351946.exp_add_comm hcomm_AzAs,
    OMA.P_mo_351946.exp_add_comm hcomm_BzBs]
  have hcomm_exp : Commute (NormedSpace.exp As) (NormedSpace.exp Bz) :=
    hcomm_AsBz.exp_left.exp_right
  calc NormedSpace.exp Az * NormedSpace.exp Bz * (NormedSpace.exp As * NormedSpace.exp Bs)
      = NormedSpace.exp Az * (NormedSpace.exp Bz * NormedSpace.exp As) * NormedSpace.exp Bs := by
        simp [mul_assoc]
    _ = NormedSpace.exp Az * (NormedSpace.exp As * NormedSpace.exp Bz) * NormedSpace.exp Bs := by
        rw [hcomm_exp.eq]
    _ = NormedSpace.exp Az * NormedSpace.exp As * (NormedSpace.exp Bz * NormedSpace.exp Bs) := by
        simp [mul_assoc]

