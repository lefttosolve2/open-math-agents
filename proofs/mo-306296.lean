import OMAStatements.S_mo_306296


open MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianCaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def capCone (q : E) (b : ℝ) : Set E :=
  {x | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}

private def forwardCone (q : E) (c : ℝ) : Set E :=
  {x | c * ‖x‖ < ⟪x, q⟫}

private def squaredCone (q : E) (c : ℝ) : Set E :=
  {x | c^2 * ‖x‖^2 < ⟪x, q⟫^2}

private theorem cap_eq_forward (q : E) {b : ℝ} (hq : ‖q‖ = 1) (hb : 0 < b) :
    capCone q b = forwardCone q (1 - b^2/2) := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [capCone, forwardCone]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  change (x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b) ↔ (1-b^2/2)*‖x‖ < ⟪x,q⟫
  rw [and_iff_right hx]
  rw [← sq_lt_sq₀ (norm_nonneg _) hb.le, norm_sub_sq_real, hnorm, hq,
    real_inner_smul_left, ← div_eq_inv_mul, ← lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith only [h]

private theorem forward_union_reflection (q : E) {c : ℝ} (hc : 0 ≤ c) :
    squaredCone q c = forwardCone q c ∪ (fun x : E => -x) ⁻¹' forwardCone q c := by
  ext x
  simp only [squaredCone, forwardCone, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
    norm_neg, inner_neg_left, ← mul_pow]
  have hnorm : 0 ≤ c * ‖x‖ := mul_nonneg hc (norm_nonneg _)
  rcases le_or_gt (0 : ℝ) ⟪x,q⟫ with h | h
  · rw [sq_lt_sq₀ hnorm h]
    exact (or_iff_left (by linarith)).symm
  · rw [← neg_sq ⟪x,q⟫, sq_lt_sq₀ hnorm (by linarith)]
    exact (or_iff_right (by linarith)).symm

private theorem forward_disjoint (q : E) {c : ℝ} (hc : 0 ≤ c) :
    Disjoint (forwardCone q c) ((fun x : E => -x) ⁻¹' forwardCone q c) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [forwardCone, Set.mem_ofPred_eq, Set.mem_preimage, norm_neg, inner_neg_left] at hx hy
  linarith only [hx,hy,mul_nonneg hc (norm_nonneg x)]

private theorem forward_measurable [MeasurableSpace E] [BorelSpace E] (q : E) (c : ℝ) :
    MeasurableSet (forwardCone q c) := by
  apply measurableSet_lt <;> fun_prop

/-- By symmetry, the two-sided quadratic event has twice the cap probability. -/
theorem measure_squared_cap [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (hsym : μ.map (fun x : E => -x) = μ) (q : E) (hq : ‖q‖ = 1)
    {b : ℝ} (hb : 0 < b) (hc : 0 ≤ 1-b^2/2) :
    μ (squaredCone q (1-b^2/2)) = μ (capCone q b) + μ (capCone q b) := by
  let c := 1-b^2/2
  let A := forwardCone q c
  have hm : MeasurableSet A := forward_measurable q c
  have hneg : Measurable (fun x : E => -x) := by fun_prop
  have he : μ ((fun x : E => -x) ⁻¹' A) = μ A := by
    rw [← Measure.map_apply hneg hm, hsym]
  rw [cap_eq_forward q hq hb, forward_union_reflection q hc,
    measure_union (forward_disjoint q hc) (hm.preimage hneg), he]

open ProbabilityTheory Matrix
open scoped MatrixOrder

private theorem sqrt_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal d) = diagonal (fun i => Real.sqrt (d i)) := by
  apply CFC.sqrt_unique
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hd i)
  · exact (Matrix.posSemidef_diagonal_iff.mpr fun i => Real.sqrt_nonneg (d i)).nonneg

private theorem gaussian_reflection {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℝ) :
    (multivariateGaussian 0 D).map (fun x => -x) = multivariateGaussian 0 D := by
  let V := EuclideanSpace ℝ n
  let S := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D)
  have hN : (stdGaussian V).map (fun x : V => -x) = stdGaussian V :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := V))
  have hs : Measurable S := S.continuous.measurable
  have hn : Measurable (fun x : V => -x) := by fun_prop
  change ((stdGaussian V).map (fun x => 0 + S x)).map (fun x => -x) =
    (stdGaussian V).map (fun x => 0 + S x)
  simp only [zero_add]
  rw [Measure.map_map hn hs]
  have he : ((fun x : V => -x) ∘ S) = (S ∘ fun x : V => -x) := by funext x; simp
  rw [he, ← Measure.map_map hs hn, hN]

private noncomputable def quadratic {n : Type*} [Fintype n] (d : n → ℝ)
    (q : EuclideanSpace ℝ n) (c : ℝ) (z : EuclideanSpace ℝ n) : ℝ :=
  (∑ i, (Real.sqrt (d i)*q i)*z i)^2 - c^2*(∑ i, d i*z i^2)

theorem gaussian_cone_as_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) (q : EuclideanSpace ℝ n) (c : ℝ) :
    multivariateGaussian 0 (diagonal d) (squaredCone q c) =
      stdGaussian (EuclideanSpace ℝ n) {z | 0 < quadratic d q c z} := by
  let S := toEuclideanCLM (𝕜 := ℝ) (diagonal fun i => Real.sqrt (d i))
  unfold multivariateGaussian
  rw [sqrt_diagonal d hd]
  have hs : Measurable S := S.continuous.measurable
  simp only [zero_add]
  have hm : MeasurableSet (squaredCone q c) := by
    apply measurableSet_lt <;> fun_prop
  rw [Measure.map_apply hs hm]
  congr 1
  ext z
  have hSz (i : n) : S z i = Real.sqrt (d i)*z i := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have hnorm : ‖S z‖^2 = ∑ i, d i*z i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hSz, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd _)]
  have hinner : ⟪S z,q⟫ = ∑ i, (Real.sqrt (d i)*q i)*z i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change q i * S z i = _
    rw [hSz]
    ring
  change c^2*‖S z‖^2 < ⟪S z,q⟫^2 ↔ 0 < quadratic d q c z
  rw [hnorm,hinner,quadratic,sub_pos]

end GaussianCaps



open scoped BigOperators

namespace GaussianCapEigenvalues

private def embed {n m : ℕ} : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => if h : i.val < m then LinearMap.proj ⟨i.val,h⟩ else 0

private theorem embed_apply {n m : ℕ} (y : Fin m → ℝ) (i : Fin n) :
    embed y i = if h : i.val < m then y ⟨i.val,h⟩ else 0 := by
  by_cases h : i.val < m <;> simp [embed,h]

private theorem embed_inj {n m : ℕ} (h : m ≤ n) :
    Function.Injective (embed (n := n) (m := m)) := by
  intro x y he
  funext i
  have hh := congrArg (fun z => z (Fin.castLE h i)) he
  simpa [embed_apply, i.isLt] using hh

private def constraints {n j : ℕ} (a : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
  LinearMap.pi fun i =>
    if i.val = 0 then dotProductBilin ℝ ℝ a
    else if h : n-j+i.val < n then LinearMap.proj ⟨n-j+i.val,h⟩ else 0

private theorem constraints_first {n j : ℕ} {a : Fin n → ℝ} (hj : 0 < j)
    (x : Fin n → ℝ) :
    constraints (j := j) a x ⟨0,hj⟩ = a ⬝ᵥ x := by
  simp [constraints, dotProductBilin]

private theorem constraints_other {n j : ℕ} {a : Fin n → ℝ} {i : Fin j}
    (hi : i.val ≠ 0) (h : n-j+i.val<n) (x : Fin n → ℝ) :
    constraints a x i = x ⟨n-j+i.val,h⟩ := by
  simp [constraints,hi,h]

private theorem sum_square_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i^2 := by
  have he : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

/-- Rank-one interlacing against the ordered diagonal of the unperturbed form. -/
theorem negative_eigenvalue_bound {n : ℕ} (d a eig : Fin n → ℝ) (c : ℝ)
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hd : Antitone d) (heig : Antitone eig)
    (hB : ∀ x : Fin n → ℝ, ∑ i, (B x i)^2 = ∑ i, x i^2)
    (hdiag : ∀ x : Fin n → ℝ,
      (a ⬝ᵥ x)^2 - c^2 * (∑ i, d i * x i^2) = ∑ i, eig i * (B x i)^2)
    (j : Fin n) (hj : 0 < j.val) :
    eig j ≤ -c^2 * d ⟨n-j.val, by omega⟩ := by
  let S := embed (n := n) (m := j.val+1)
  let C := constraints (j := j.val) a
  let L := C.comp (B.symm.toLinearMap.comp S)
  have hnoninj : ¬Function.Injective L := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simp at h
  have hker : ∃ y, L y = 0 ∧ y ≠ 0 := by
    by_contra! h
    exact hnoninj ((injective_iff_map_eq_zero L).mpr h)
  obtain ⟨y, hy₁, hy₂⟩ := hker
  let x := B.symm (S y)
  have hBx : B x = S y := B.apply_symm_apply _
  have hx : x ≠ 0 := by
    intro hz
    have he : S y = S 0 := by simpa [hBx, hz, S] using hBx.symm
    exact hy₂ (embed_inj (by omega : j.val+1 ≤ n) he)
  have hC : C x = 0 := hy₁
  have hdot : a ⬝ᵥ x = 0 := by
    have he := congrFun hC ⟨0,hj⟩
    simpa [C, constraints_first hj] using he
  have hcoord (i : Fin n) (hi : n-j.val < i.val) : x i = 0 := by
    let l : Fin j.val := ⟨i.val-(n-j.val), by omega⟩
    have hl : n-j.val+l.val=i.val := by dsimp [l]; omega
    have hnz : l.val ≠ 0 := by dsimp [l]; omega
    have hlt : n-j.val+l.val<n := hl ▸ i.isLt
    have he := congrFun hC l
    change constraints a x l = 0 at he
    rw [constraints_other hnz hlt] at he
    exact (congrArg x (Fin.ext hl)).symm.trans he
  have hBx0 (i : Fin n) (hi : j.val < i.val) : B x i = 0 := by
    rw [hBx]
    simp [S, embed_apply, show ¬i.val<j.val+1 by omega]
  let edge : Fin n := ⟨n-j.val, by omega⟩
  have hD : d edge * (∑ i : Fin n, x i^2) ≤ ∑ i : Fin n, d i * x i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : n-j.val < i.val
    · simp [hcoord i hi]
    · exact mul_le_mul_of_nonneg_right (hd (show i ≤ edge by exact le_of_not_gt hi)) (sq_nonneg _)
  have hTop : eig j * (∑ i : Fin n, (B x i)^2) ≤ ∑ i : Fin n, eig i * (B x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : j.val < i.val
    · simp [hBx0 i hi]
    · exact mul_le_mul_of_nonneg_right (heig (show i ≤ j by exact le_of_not_gt hi)) (sq_nonneg _)
  rw [hB, ← hdiag, hdot, zero_pow (by decide), zero_sub] at hTop
  apply (mul_le_mul_iff_left₀ (sum_square_pos hx)).mp
  have hbound := mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr (sq_nonneg c))
  exact hTop.trans (by simpa only [neg_mul, mul_assoc] using hbound)

/-- The largest eigenvalue is bounded by the largest variance times
the squared-sine factor of the cap. -/
theorem first_eigenvalue_bound {n : ℕ} (d q eig : Fin (n+1) → ℝ) (c : ℝ)
    (B : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ))
    (hd : Antitone d) (hpos : ∀ i, 0 ≤ d i) (hc : c^2 ≤ 1)
    (hq : ∑ i, q i^2 = 1)
    (hB : ∀ x : Fin (n+1) → ℝ, ∑ i, (B x i)^2 = ∑ i, x i^2)
    (hdiag : ∀ x : Fin (n+1) → ℝ,
      (∑ i, q i * (Real.sqrt (d i)*x i))^2 - c^2 * (∑ i, d i * x i^2) =
        ∑ i, eig i * (B x i)^2) :
    eig 0 ≤ (1-c^2)*d 0 := by
  let y : Fin (n+1) → ℝ := Pi.single 0 1
  let x := B.symm y
  have hBx : B x = y := B.apply_symm_apply _
  have hsum : (∑ i, x i^2) = 1 := by
    rw [← hB x, hBx, Finset.sum_eq_single (0 : Fin (n+1))]
    · simp [y]
    · intro i _ hi
      simp [y, Pi.single_eq_of_ne hi]
    · simp
  have hp (i : Fin (n+1)) : (Real.sqrt (d i)*x i)^2 = d i*x i^2 := by
    rw [mul_pow, Real.sq_sqrt (hpos i)]
  have hdot := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (fun i => Real.sqrt (d i)*x i)
  simp only [hq, one_mul, hp] at hdot
  have hEig : (∑ i, eig i * (B x i)^2) = eig 0 := by
    rw [hBx, Finset.sum_eq_single (0 : Fin (n+1))]
    · simp [y]
    · intro i _ hi
      simp [y, Pi.single_eq_of_ne hi]
    · simp
  have hform := (hdiag x).trans hEig
  have hD : (∑ i, d i * x i^2) ≤ d 0 := by
    calc
      _ ≤ ∑ i, d 0 * x i^2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hd (Fin.zero_le i)) (sq_nonneg _)
      _ = d 0 := by rw [← Finset.mul_sum, hsum, mul_one]
  calc
    eig 0 ≤ (1-c^2)*(∑ i, d i*x i^2) := by linarith only [hform, hdot]
    _ ≤ (1-c^2)*d 0 := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hc)

end GaussianCapEigenvalues


namespace GaussianCaps

open Matrix ProbabilityTheory MeasureTheory WithLp
open scoped RealInnerProductSpace

private theorem norm_sq_coordinates {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖z‖^2 = ∑ i, z i^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

private theorem spectral_coordinates {N : ℕ} (d : Fin N → ℝ)
    (q : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ∃ eig : Fin N → ℝ, Antitone eig ∧
      ∃ U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
        ∀ z, quadratic d q c z = ∑ i, eig i * (U z i)^2 := by
  let a : Fin N → ℝ := fun i => Real.sqrt (d i)*q i
  let M : Matrix (Fin N) (Fin N) ℝ := vecMulVec a a - c^2 • diagonal d
  have hM : M.IsHermitian := by
    apply IsHermitian.sub
    · rw [isHermitian_iff_isSymm]
      ext i j
      simp [vecMulVec_apply, mul_comm]
    · apply IsHermitian.smul
      · simp
      · exact IsSelfAdjoint.all _
  let T := toLpLin 2 2 M
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  let U := (hT.eigenvectorBasis hN).repr
  let eig := hT.eigenvalues hN
  refine ⟨eig, hT.eigenvalues_antitone hN, U, ?_⟩
  intro z
  have hForm : quadratic d q c z = ⟪z, T z⟫ := by
    change _ = ⟪z, toEuclideanCLM (𝕜 := ℝ) M z⟫
    rw [inner_toEuclideanCLM]
    dsimp only [M]
    have hdvec : diagonal d *ᵥ ⇑z = fun i => d i*z i := by
      funext i
      rw [mulVec_diagonal]
    rw [sub_mulVec, smul_mulVec (c^2) (diagonal d) (⇑z), vecMulVec_mulVec,
      hdvec, dotProduct_sub, op_smul_eq_smul, dotProduct_smul, dotProduct_smul]
    have hD : (⇑z ⬝ᵥ fun i => d i*z i) = ∑ i, d i*z i^2 := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hD, dotProduct_comm (⇑z) a]
    change (a ⬝ᵥ ⇑z)^2 - _ = (a ⬝ᵥ ⇑z)*(a ⬝ᵥ ⇑z) - _
    ring
  rw [hForm, ← U.inner_map_map z (T z), PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hEi : U (T z) i = eig i * U z i :=
    hT.eigenvectorBasis_apply_self_apply hN z i
  change U (T z) i * U z i = _
  rw [hEi]
  ring

end GaussianCaps

namespace GaussianCaps

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace ENNReal

private noncomputable def weightedSum {N : ℕ} (a : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, a i * z i^2

private theorem weighted_measurable {N : ℕ} (a : Fin N → ℝ) :
    MeasurableSet {z | 0 < weightedSum a z} := by
  apply measurableSet_lt
  · fun_prop
  · unfold weightedSum
    fun_prop

private theorem weighted_rotation {N : ℕ} (a : Fin N → ℝ)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    stdGaussian (EuclideanSpace ℝ (Fin N)) {z | 0 < weightedSum a (U z)} =
      stdGaussian (EuclideanSpace ℝ (Fin N)) {z | 0 < weightedSum a z} := by
  have he := stdGaussian_map U
  change stdGaussian (EuclideanSpace ℝ (Fin N)) (U ⁻¹' {z | 0 < weightedSum a z}) = _
  rw [← Measure.map_apply U.continuous.measurable (weighted_measurable a), he]

private def reverseAfterFirst (n : ℕ) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.cases 0 (fun i => i.rev.succ)
  invFun := Fin.cases 0 (fun i => i.rev.succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem reverse_first (n : ℕ) : reverseAfterFirst n 0 = 0 := rfl

private theorem reverse_other (n : ℕ) (i : Fin (n+1)) (hi : i ≠ 0) :
    reverseAfterFirst n i = ⟨n+1-i.val, Nat.sub_lt (Nat.succ_pos n) (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))⟩ := by
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · intro _
    apply Fin.ext
    simp [reverseAfterFirst, Fin.val_rev]
    have hj := j.isLt
    omega

private def axisCoefficients {n : ℕ} (d : Fin (n+1) → ℝ) (c : ℝ)
    (i : Fin (n+1)) : ℝ :=
  if i = 0 then (1-c^2)*d 0 else -c^2*d i

private theorem axis_quadratic {n : ℕ} (d : Fin (n+1) → ℝ) (h₀ : 0 ≤ d 0)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) :
    quadratic d (EuclideanSpace.single 0 1) c z = weightedSum (axisCoefficients d c) z := by
  unfold quadratic weightedSum
  have hsum :
      (∑ i : Fin (n+1), (Real.sqrt (d i) * (EuclideanSpace.single 0 (1 : ℝ)) i)*z i) =
        Real.sqrt (d 0)*z 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hsum, mul_pow, Real.sq_sqrt h₀, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [axisCoefficients, Fin.succ_ne_zero, ↓reduceIte]
  rw [mul_add, Finset.mul_sum]
  have hS : (∑ i : Fin n, (-c^2*d i.succ) * z i.succ^2) =
      -(∑ i : Fin n, c^2*(d i.succ * z i.succ^2)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hS]
  ring

private theorem weighted_reorder {N : ℕ} (a : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    stdGaussian (EuclideanSpace ℝ (Fin N)) {z | 0 < weightedSum (a ∘ e) z} =
      stdGaussian (EuclideanSpace ℝ (Fin N)) {z | 0 < weightedSum a z} := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have h (z : EuclideanSpace ℝ (Fin N)) : weightedSum (a ∘ e) z = weightedSum a (U z) := by
    unfold weightedSum
    rw [← Equiv.sum_comp e (fun i => a i * (U z i)^2)]
    apply Finset.sum_congr rfl
    intro i _
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  simp_rw [h]
  exact weighted_rotation a U

private theorem positive_quad_le_axis {n : ℕ} (d : Fin (n+1) → ℝ)
    (hd : Antitone d) (hp : ∀ i, 0 ≤ d i) (q : EuclideanSpace ℝ (Fin (n+1)))
    (hq : ‖q‖ = 1) (c : ℝ) (hc : c^2 ≤ 1) :
    stdGaussian (EuclideanSpace ℝ (Fin (n+1))) {z | 0 < quadratic d q c z} ≤
      stdGaussian (EuclideanSpace ℝ (Fin (n+1)))
        {z | 0 < quadratic d (EuclideanSpace.single 0 1) c z} := by
  obtain ⟨eig, heig, U, hdiag⟩ := spectral_coordinates d q c
  let V := EuclideanSpace ℝ (Fin (n+1))
  let e : V ≃ₗ[ℝ] (Fin (n+1) → ℝ) := WithLp.linearEquiv 2 ℝ _
  let B := (e.symm.trans U.toLinearEquiv).trans e
  have hb (x : Fin (n+1)→ℝ) : ∑ i, (B x i)^2 = ∑ i, x i^2 := by
    change (∑ i, (U (e.symm x) i)^2) = ∑ i, (e.symm x i)^2
    rw [← norm_sq_coordinates, ← norm_sq_coordinates, U.norm_map]
  have hsumQ : ∑ i, q i^2 = 1 := by rw [← norm_sq_coordinates, hq, one_pow]
  have hf (z : Fin (n+1) → ℝ) :
      (∑ i, (Real.sqrt (d i)*q i)*z i)^2 - c^2*(∑ i, d i*z i^2) =
        ∑ i, eig i*(B z i)^2 := hdiag (e.symm z)
  have hg (z : Fin (n+1) → ℝ) :
      (∑ i, q i*(Real.sqrt (d i)*z i))^2 - c^2*(∑ i, d i*z i^2) =
        ∑ i, eig i*(B z i)^2 := by
    have hmul (i : Fin (n+1)) : q i * (Real.sqrt (d i)*z i) = (Real.sqrt (d i)*q i)*z i := by ring
    simpa only [hmul] using hf z
  have hfirst := GaussianCapEigenvalues.first_eigenvalue_bound d (fun i => q i) eig c B
    hd hp hc hsumQ hb hg
  let a := axisCoefficients d c
  let rev := reverseAfterFirst n
  have hEvery (j : Fin (n+1)) : eig j ≤ a (rev j) := by
    by_cases hj : j = 0
    · subst j
      simpa [a, rev, axisCoefficients, reverse_first] using hfirst
    · have hjp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hne : rev j ≠ 0 := by
        intro h
        apply hj
        apply rev.injective
        simpa [rev, reverse_first] using h
      have hle := GaussianCapEigenvalues.negative_eigenvalue_bound d
        (fun i => Real.sqrt (d i)*q i) eig c B hd heig hb hf j hjp
      change eig j ≤ if rev j = 0 then (1-c^2)*d 0 else -c^2*d (rev j)
      rw [if_neg hne]
      simpa [rev, reverse_other n j hj] using hle
  have hcompare (z : V) : weightedSum eig z ≤ weightedSum (a ∘ rev) z :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hEvery i) (sq_nonneg _)
  simp_rw [hdiag, axis_quadratic d (hp 0)]
  change stdGaussian V {z | 0 < weightedSum eig (U z)} ≤ stdGaussian V {z | 0 < weightedSum a z}
  rw [weighted_rotation eig U, ← weighted_reorder a rev]
  apply measure_mono
  intro z hz
  exact lt_of_lt_of_le hz (hcompare z)

theorem gaussian_cap_comparison (n : ℕ) (d : Fin (n+1) → ℝ)
    (hd : Antitone d) (hp : ∀ i, 0 < d i)
    (q : EuclideanSpace ℝ (Fin (n+1))) (hq : ‖q‖ = 1)
    (b : ℝ) (hb : 0 < b) (hb' : b < Real.sqrt 2) :
    multivariateGaussian 0 (Matrix.diagonal d) (capCone q b) ≤
      multivariateGaussian 0 (Matrix.diagonal d) (capCone (EuclideanSpace.single 0 1) b) := by
  let c := 1-b^2/2
  have hb₂ : b^2 < 2 := by
    have h := (sq_lt_sq₀ hb.le (Real.sqrt_nonneg 2)).mpr hb'
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc' : c^2 ≤ 1 := by
    have h : c ≤ 1 := by dsimp [c]; nlinarith only [sq_nonneg b]
    simpa only [one_pow] using (sq_le_sq₀ hc (by norm_num)).mpr h
  have haxis : ‖(EuclideanSpace.single 0 (1:ℝ) : EuclideanSpace ℝ (Fin (n+1)))‖ = 1 := by simp
  let μ := multivariateGaussian 0 (Matrix.diagonal d)
  have hsy : μ.map (fun x => -x) = μ := gaussian_reflection _
  have h := positive_quad_le_axis d hd (fun i => (hp i).le) q hq c hc'
  rw [← gaussian_cone_as_quadratic d (fun i => (hp i).le),
    ← gaussian_cone_as_quadratic d (fun i => (hp i).le)] at h
  change μ (squaredCone q c) ≤ μ (squaredCone (EuclideanSpace.single 0 1) c) at h
  rw [measure_squared_cap μ hsy q hq hb hc,
    measure_squared_cap μ hsy _ haxis hb hc, ← two_mul, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp h

end GaussianCaps


theorem OMA.solution : type_of% @OMA.S_mo_306296.main := by
  exact GaussianCaps.gaussian_cap_comparison
