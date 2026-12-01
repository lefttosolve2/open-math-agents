import OMAStatements.S_mo_512372

open Matrix Set Filter
open scoped Topology MatrixOrder

namespace OMA.Mo512372

open OMA.S_mo_512372

noncomputable section

private def quad {n : ℕ} (X : Mat n n) (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (X *ᵥ v)

private theorem quad_transpose {n : ℕ} (X : Mat n n) (v : Fin n → ℝ) :
    quad Xᵀ v = quad X v := by
  unfold quad
  rw [dotProduct_transpose_mulVec]

private theorem quad_sub {n : ℕ} (X Z : Mat n n) (v : Fin n → ℝ) :
    quad (X - Z) v = quad X v - quad Z v := by
  simp [quad, sub_mulVec, dotProduct_sub]

private theorem quad_add {n : ℕ} (X Z : Mat n n) (v : Fin n → ℝ) :
    quad (X + Z) v = quad X v + quad Z v := by
  simp [quad, add_mulVec, dotProduct_add]

private theorem quad_smul {n : ℕ} (a : ℝ) (X : Mat n n) (v : Fin n → ℝ) :
    quad (a • X) v = a * quad X v := by
  simp [quad, smul_mulVec, dotProduct_smul]

private theorem quad_one {n : ℕ} (v : Fin n → ℝ) :
    quad (1 : Mat n n) v = ∑ i, v i ^ 2 := by
  simp [quad, dotProduct, pow_two]

private theorem psd_iff {n : ℕ} {X : Mat n n} :
    X.PosSemidef ↔ X.IsSymm ∧ ∀ v, 0 ≤ quad X v := by
  simp [posSemidef_iff_dotProduct_mulVec, quad]

private theorem quad_pos {n : ℕ} {X : Mat n n} (hX : X.PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < quad X v := by
  simpa [quad] using hX.dotProduct_mulVec_pos hv

private def lyap {n : ℕ} (F X : Mat n n) : Mat n n := F * X + X * Fᵀ

private theorem lyap_sub {n : ℕ} (F X Z : Mat n n) :
    lyap F (X - Z) = lyap F X - lyap F Z := by
  simp only [lyap, mul_sub, sub_mul]
  abel

private theorem lyap_smul {n : ℕ} (F X : Mat n n) (a : ℝ) :
    lyap F (a • X) = a • lyap F X := by
  simp [lyap, smul_add]

/-- A nonzero vector with Z v = λ Y v tests the two Lyapunov forms in the same ratio. -/
private theorem quad_lyap_of_mulVec {n : ℕ} {F X Z : Mat n n}
    (hX : X.IsSymm) (hZ : Z.IsSymm) {v : Fin n → ℝ} {a : ℝ}
    (hv : Z *ᵥ v = a • (X *ᵥ v)) :
    quad (lyap F Z) v = a * quad (lyap F X) v := by
  have q (M : Mat n n) (hM : M.IsSymm) :
      quad (lyap F M) v = 2 * quad (F * M) v := by
    have e : M * Fᵀ = (F * M)ᵀ := by rw [transpose_mul, hM.eq]
    rw [lyap, quad_add, e, quad_transpose]
    ring
  rw [q Z hZ, q X hX]
  simp only [quad, ← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- The inverse Lyapunov operator with a minus sign preserves positive semidefiniteness. -/
private theorem psd_of_lyap {n : ℕ} {F Y Z : Mat n n} (hY : Y.PosDef)
    (hF : (-lyap F Y).PosDef) (hZ : Z.IsSymm) (hQ : (-lyap F Z).PosSemidef) :
    Z.PosSemidef := by
  let S := CFC.sqrt Y
  have hS : S.IsSymm := (isHermitian_iff_isSymm.mp
    (CFC.sqrt_nonneg Y).posSemidef.isHermitian)
  have hSS : S * S = Y := by simpa [S, pow_two] using CFC.sq_sqrt Y hY.posSemidef.nonneg
  have hSu : IsUnit S := by
    apply (Matrix.isUnit_iff_isUnit_det S).mpr
    have hu := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
    rw [← hSS, det_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  let R := S⁻¹
  have hRS : R * S = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hR : R.IsSymm := by
    simpa [R] using (isHermitian_iff_isSymm.mpr hS).inv
  let W := R * Z * R
  have hW : W.IsHermitian := isHermitian_iff_isSymm.mpr (by
    show Wᵀ = W
    simp [W, transpose_mul, hR.eq, hZ.eq, mul_assoc])
  have hWpos : W.PosSemidef := by
    apply hW.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let u : Fin n → ℝ := ⇑(hW.eigenvectorBasis i)
    let v := R *ᵥ u
    have hu : u ≠ 0 := (WithLp.ofLp_eq_zero (p := 2)).ne.2 (hW.eigenvectorBasis.orthonormal.ne_zero i)
    have hSv : S *ᵥ v = u := by simp [v, mulVec_mulVec, hSR]
    have hv : v ≠ 0 := by
      intro hz
      apply hu
      rw [← hSv, hz, mulVec_zero]
    have he : W *ᵥ u = hW.eigenvalues i • u := hW.mulVec_eigenvectorBasis i
    have hRZv : R *ᵥ (Z *ᵥ v) = hW.eigenvalues i • u := by
      simpa only [W, v, ← mulVec_mulVec] using he
    have hZv : Z *ᵥ v = hW.eigenvalues i • (Y *ᵥ v) := by
      calc
        Z *ᵥ v = S *ᵥ (R *ᵥ (Z *ᵥ v)) := by rw [mulVec_mulVec (Z *ᵥ v) S R, hSR, one_mulVec]
        _ = hW.eigenvalues i • (Y *ᵥ v) := by
          rw [hRZv, mulVec_smul, ← hSv, mulVec_mulVec, hSS]
    have heq := quad_lyap_of_mulVec (F := F) (isHermitian_iff_isSymm.mp hY.isHermitian) hZ hZv
    have hneg (M : Mat n n) : quad (-M) v = -quad M v := by
      simp [quad, neg_mulVec, dotProduct_neg]
    have hnn := (psd_iff.mp hQ).2 v
    rw [hneg, heq, ← mul_neg] at hnn
    exact nonneg_of_mul_nonneg_left hnn (by simpa only [hneg] using quad_pos hF hv)
  have hback := hWpos.conjTranspose_mul_mul_same (B := S)
  have hSstar : Sᴴ = S := (isHermitian_iff_isSymm.mpr hS).eq
  rwa [hSstar, show S * W * S = Z by
    calc
      S * W * S = (S * R) * Z * (R * S) := by simp [W, mul_assoc]
      _ = Z := by simp [hSR, hRS]] at hback

private def symmetricMatrices (n : ℕ) : Submodule ℝ (Mat n n) where
  carrier := {X | X.IsSymm}
  zero_mem' := by simp
  add_mem' := by
    intro X Z hX hZ
    show (X + Z).IsSymm
    rw [IsSymm, transpose_add, hX.eq, hZ.eq]
  smul_mem' := by
    intro a X hX
    show (a • X).IsSymm
    rw [IsSymm, transpose_smul, hX.eq]

private theorem lyap_symm {n : ℕ} (F X : Mat n n) (hX : X.IsSymm) :
    (lyap F X).IsSymm := by
  show (lyap F X)ᵀ = lyap F X
  simp [lyap, transpose_add, transpose_mul, hX.eq, add_comm]

private def lyapLinear {n : ℕ} (F : Mat n n) :
    symmetricMatrices n →ₗ[ℝ] symmetricMatrices n where
  toFun X := ⟨lyap F X, lyap_symm F X X.property⟩
  map_add' X Z := Subtype.ext (by
    change lyap F (X.1 + Z.1) = lyap F X.1 + lyap F Z.1
    simp only [lyap, mul_add, add_mul]
    abel)
  map_smul' a X := Subtype.ext (lyap_smul F X a)

private theorem lyap_neg {n : ℕ} (F X : Mat n n) :
    lyap F (-X) = -lyap F X := by simp [lyap, add_comm]

/-- A strictly negative Lyapunov form makes the operator invertible on symmetric matrices. -/
private theorem exists_posDef_lyap {n : ℕ} {F Y : Mat n n}
    (hY : Y.PosDef) (hF : (-lyap F Y).PosDef) :
    ∃ Z : Mat n n, Z.PosDef ∧ lyap F Z = -1 := by
  have hinj : Function.Injective (lyapLinear F) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro X hX
    have hx : lyap F X.1 = 0 := congrArg Subtype.val hX
    have h₁ : X.1.PosSemidef := psd_of_lyap hY hF X.property (by simpa only [hx, neg_zero] using (Matrix.PosSemidef.zero : (0 : Mat n n).PosSemidef))
    have hn : (-X.1).IsSymm := by
      show (-X.1)ᵀ = -X.1
      rw [transpose_neg, (show X.1.IsSymm from X.property).eq]
    have h₂ : (-X.1).PosSemidef := psd_of_lyap hY hF hn (by simpa only [lyap_neg, hx, neg_zero] using
      (Matrix.PosSemidef.zero : (0 : Mat n n).PosSemidef))
    apply Subtype.ext
    exact le_antisymm (Matrix.le_iff.mpr (by simpa using h₂)) h₁.nonneg
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨Z, hZ⟩ := hsurj ⟨-1, by simp [symmetricMatrices, IsSymm]⟩
  have hz : lyap F Z.1 = -1 := congrArg Subtype.val hZ
  have hzps : Z.1.PosSemidef := psd_of_lyap hY hF Z.property (by simpa only [hz, neg_neg] using (Matrix.PosSemidef.one : (1 : Mat n n).PosSemidef))
  refine ⟨Z.1, hzps.posDef_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp ?_), hz⟩
  change Function.Injective Z.1.mulVecLin
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change Z.1 *ᵥ v = 0 at hv
  by_contra hv0
  have hq := quad_lyap_of_mulVec (F := F)
    (X := (1 : Mat n n)) (Z := Z.1) (by simp) Z.property
    (a := 0) (v := v) (by simp [hv])
  have hp := quad_pos (Matrix.PosDef.one : (1 : Mat n n).PosDef) hv0
  have hneg : quad (-1 : Mat n n) v = -quad (1 : Mat n n) v := by
    simp [quad, neg_mulVec, dotProduct_neg]
  rw [hz, hneg, zero_mul] at hq
  linarith

private theorem hurwitz_of_gramian {n : ℕ} {F Y : Mat n n}
    (hY : Y.PosDef) (hF : lyap F Y = -1) : Hurwitz F := by
  let P := Y⁻¹
  have hu := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hPY : P * Y = 1 := Matrix.nonsing_inv_mul _ hu
  have hYP : Y * P = 1 := Matrix.mul_nonsing_inv _ hu
  have hP : P.PosDef := hY.inv
  have hPP : (P * P).PosDef := by
    have hPt : Pᴴ = P := hP.isHermitian.eq
    simpa only [hPt, mul_one] using
      (Matrix.PosDef.one : (1 : Mat n n).PosDef).conjTranspose_mul_mul_same
        (mulVec_injective_iff_isUnit.mpr hP.isUnit)
  have e : lyap Fᵀ P = -(P * P) := by
    calc
      lyap Fᵀ P = P * lyap F Y * P := by
        simp only [lyap, transpose_transpose, mul_add, add_mul]
        rw [← mul_assoc P Y Fᵀ, hPY, one_mul, ← mul_assoc P F Y,
          mul_assoc (P * F) Y P, hYP, mul_one, add_comm]
      _ = -(P * P) := by simp [hF]
  obtain ⟨Z, hZ, hz⟩ := exists_posDef_lyap (F := Fᵀ) hP (by simpa [e] using hPP)
  refine ⟨Z, hZ, ?_⟩
  change Fᵀ * Z + Z * (Fᵀ)ᵀ = -1 at hz
  simpa only [Matrix.transpose_transpose] using hz

/-- At power two the squared speed is the sum of the squares of the entries of UY. -/
private theorem abs_entry_of_speed {n m : ℕ} {Y : Mat n n} {U : Mat m n}
    (hY : Y.PosDef) (h : squaredSpeed 2 Y U ≤ 1) (i : Fin m) (j : Fin n) :
    |(U * Y) i j| ≤ 1 := by
  have hc : cfc (fun x : ℝ => x ^ (2 : ℝ)) Y = Y * Y := by
    simpa only [Real.rpow_two, pow_two] using
      (cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) Y 2 (ha := hY.isHermitian))
  have hs : ∑ a, ∑ b, (U * Y) a b ^ 2 ≤ 1 := by
    change (U * cfc (fun x : ℝ => x ^ (2 : ℝ)) Y * Uᵀ).trace ≤ 1 at h
    have hprod : Y * Uᵀ = (U * Y)ᵀ := by
      rw [transpose_mul, (isHermitian_iff_isSymm.mp hY.isHermitian).eq]
    rw [hc, ← Matrix.mul_assoc U Y Y, Matrix.mul_assoc (U * Y) Y Uᵀ, hprod] at h
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, pow_two] using h
  have hij := Finset.single_le_sum (f := fun b => (U * Y) i b ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have hi := Finset.single_le_sum (f := fun a => ∑ b, (U * Y) a b ^ 2)
    (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
  have habs : |(U * Y) i j| ^ 2 ≤ 1 := by
    rw [sq_abs]
    exact hij.trans (hi.trans hs)
  nlinarith [abs_nonneg ((U * Y) i j)]

private theorem abs_mul_entry {n m r : ℕ} (X : Mat r m) (Z : Mat m n)
    (b : ℝ) (hb : ∀ i j, |Z i j| ≤ b) (i : Fin r) (j : Fin n) :
    |(X * Z) i j| ≤ (∑ k, |X i k|) * b := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb k j) (abs_nonneg _))

private theorem sum_abs_sq_le {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, |v i|) ^ 2 ≤ (n : ℝ) * quad (1 : Mat n n) v := by
  simpa [sq_abs, quad_one, mul_comm] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |v i|)

private theorem abs_quad_le {n : ℕ} (D : Mat n n) (b : ℝ)
    (hb : ∀ i j, |D i j| ≤ b) (hb0 : 0 ≤ b) (v : Fin n → ℝ) :
    |quad D v| ≤ b * n * quad (1 : Mat n n) v := by
  let s := ∑ i, |v i|
  have hv (i : Fin n) : |(D *ᵥ v) i| ≤ b * s := by
    change |∑ j, D i j * v j| ≤ b * s
    rw [show b * s = ∑ j, b * |v j| by simp [s, Finset.mul_sum]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _))
  calc
    |quad D v| ≤ ∑ i, |v i| * (b * s) := by
      change |∑ i, v i * (D *ᵥ v) i| ≤ _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))
    _ = b * s ^ 2 := by rw [← Finset.sum_mul]; change s * (b * s) = _; ring
    _ ≤ b * n * quad (1 : Mat n n) v := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_abs_sq_le v) hb0

private theorem entry_deriv {n m : ℕ} {K : ℝ → Mat m n} (hK : smoothCurve K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s => K s i j) (curveVelocity K t i j) t :=
  ((hK i j).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp) |>.hasDerivAt

private theorem mul_entry_deriv {n m r : ℕ} {X : ℝ → Mat r m} {Z : ℝ → Mat m n}
    {X' : Mat r m} {Z' : Mat m n} {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (Z' i j) t) (i : Fin r) (j : Fin n) :
    HasDerivAt (fun s => (X s * Z s) i j) ((X' * Z t + X t * Z') i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply, add_comm] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hX i k).mul (hZ k j))

private theorem differentiated_lyap {n m : ℕ} (A : Mat n n) (B : Mat n m)
    {K : ℝ → Mat m n} {Y : ℝ → Mat n n} (hK : smoothCurve K) (hY : smoothCurve Y)
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, IsGramian (A - B * K t) (Y t))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let F := A - B * K t
    let V := curveVelocity Y t
    let D := B * (curveVelocity K t * Y t)
    V.IsSymm ∧ lyap F V = D + Dᵀ := by
  let F : ℝ → Mat n n := fun s => A - B * K s
  let H := B * curveVelocity K t
  let V := curveVelocity Y t
  have hFt i j : HasDerivAt (fun s => F s i j) ((-H) i j) t := by
    change HasDerivAt ((fun _ : ℝ => A i j) - fun s => (B * K s) i j) (-(H i j)) t
    simpa [H] using (hasDerivAt_const t (A i j)).sub
      (mul_entry_deriv (X := fun _ => B) (X' := 0)
        (fun a b => hasDerivAt_const t (B a b)) (entry_deriv hK ht) i j)
  have hV : V.IsSymm := by
    show Vᵀ = V
    ext i j
    apply (entry_deriv hY ht j i).unique
    apply (entry_deriv hY ht i j).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (isHermitian_iff_isSymm.mp (hg s hs).1.isHermitian).apply i j
  refine ⟨hV, ?_⟩
  have hz : (-H * Y t + F t * V) + (V * (F t)ᵀ + Y t * (-H)ᵀ) = 0 := by
    ext i j
    apply HasDerivAt.unique (f := fun s => lyap (F s) (Y s) i j)
    · exact (mul_entry_deriv hFt (entry_deriv hY ht) i j).add
        (mul_entry_deriv (entry_deriv hY ht)
          (X := Y) (Z := fun s => (F s)ᵀ) (Z' := (-H)ᵀ) (fun a b => hFt b a) i j)
    · apply (hasDerivAt_const t ((-1 : Mat n n) i j)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact congrFun (congrFun (hg s hs).2 i) j
  have hyt : (Y t)ᵀ = Y t := (isHermitian_iff_isSymm.mp (hg t ht).1.isHermitian).eq
  change lyap (F t) V = B * (curveVelocity K t * Y t) + (B * (curveVelocity K t * Y t))ᵀ
  rw [← Matrix.mul_assoc B (curveVelocity K t) (Y t), ← show H = B * curveVelocity K t from rfl, transpose_mul, hyt]
  simp only [neg_mul, transpose_neg, mul_neg] at hz
  apply eq_of_sub_eq_zero
  simpa only [lyap, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm] using hz

/-- A bounded forcing term gives upper and lower bounds on the Gramian derivative. -/
private theorem rate_comparison {n : ℕ} {F Y V D : Mat n n} (hY : Y.PosDef)
    (hF : lyap F Y = -1) (hV : V.IsSymm) (hD : lyap F V = D + Dᵀ)
    {b : ℝ} (hb : ∀ i j, |D i j| ≤ b) (hb0 : 0 ≤ b) (v : Fin n → ℝ) :
    -(2 * b * n) * quad Y v ≤ quad V v ∧ quad V v ≤ (2 * b * n) * quad Y v := by
  let C := (2 * b * n : ℝ)
  have hc (w : Fin n → ℝ) :
      |quad (D + Dᵀ) w| ≤ C * quad (1 : Mat n n) w := by
    rw [quad_add, quad_transpose, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |quad D w| ≤ 2 * (b * n * quad (1 : Mat n n) w) :=
        mul_le_mul_of_nonneg_left (abs_quad_le D b hb hb0 w) (by norm_num)
      _ = C * quad (1 : Mat n n) w := by dsimp [C]; ring
  have hbase : (-lyap F Y).PosDef := by rw [hF, neg_neg]; exact Matrix.PosDef.one
  have hs (a : ℝ) : (a • Y).IsSymm := by
    show (a • Y)ᵀ = a • Y
    rw [transpose_smul, (isHermitian_iff_isSymm.mp hY.isHermitian).eq]
  have hsub {X Z : Mat n n} (hX : X.IsSymm) (hZ : Z.IsSymm) : (X - Z).IsSymm := by
    show (X - Z)ᵀ = X - Z
    rw [transpose_sub, hX.eq, hZ.eq]
  have hminus : (C • Y - V).PosSemidef := by
    apply psd_of_lyap hY hbase (hsub (hs C) hV)
    apply psd_iff.mpr
    constructor
    · show (-lyap F (C • Y - V))ᵀ = _
      rw [transpose_neg, (lyap_symm F _ (hsub (hs C) hV)).eq]
    · intro w
      rw [lyap_sub, lyap_smul, hF, hD, neg_sub, smul_neg, sub_neg_eq_add, quad_add, quad_smul]
      linarith [(abs_le.mp (hc w)).1]
  have hplus : (V - (-C) • Y).PosSemidef := by
    apply psd_of_lyap hY hbase (hsub hV (hs (-C)))
    apply psd_iff.mpr
    constructor
    · show (-lyap F (V - (-C) • Y))ᵀ = _
      rw [transpose_neg, (lyap_symm F _ (hsub hV (hs (-C)))).eq]
    · intro w
      rw [lyap_sub, lyap_smul, hF, hD, neg_sub, smul_neg, neg_smul, neg_neg,
        quad_sub, quad_smul]
      linarith [(abs_le.mp (hc w)).2]
  have hm := (psd_iff.mp hminus).2 v
  have hp := (psd_iff.mp hplus).2 v
  rw [quad_sub, quad_smul] at hm hp
  exact ⟨sub_nonneg.mp hp, sub_nonneg.mp hm⟩

/-- Exponential rescaling integrates the differential inequalities for each quadratic form. -/
private theorem scalar_comparison {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, -C * f t ≤ f' t ∧ f' t ≤ C * f t)
    (h0 : 0 ≤ f (1 / 2)) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.exp (-C) * f (1 / 2) ≤ f t ∧ f t ≤ Real.exp C * f (1 / 2) := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans ht.1, ht.2⟩
  have hderiv (a x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => Real.exp (a * s) * f s)
        (Real.exp (a * x) * (f' x + a * f x)) x := by
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * x) * a) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_exp (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    have h := hexp.fun_mul (hd x hx)
    rw [show Real.exp (a * x) * (f' x + a * f x) =
        Real.exp (a * x) * a * f x + Real.exp (a * x) * f' x by ring]
    exact h
  have hdiff (a : ℝ) : ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => Real.exp (a * s) * f s) x :=
    fun x hx => (hderiv a x hx).differentiableAt
  have hmono : MonotoneOn (fun s => Real.exp (C * s) * f s) (Ioo (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (hdiff C x hx).continuousAt.continuousWithinAt)
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (hdiff C x hx).differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(hderiv C x hx).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(hr x hx).1])
  have hanti : AntitoneOn (fun s => Real.exp (-C * s) * f s) (Ioo (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun x hx => (hdiff (-C) x hx).continuousAt.continuousWithinAt)
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (hdiff (-C) x hx).differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(hderiv (-C) x hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hr x hx).2])
  have hl := hmono ha ht' ht.1.le
  have hu := hanti ha ht' ht.1.le
  dsimp only at hl hu
  refine ⟨?_, ?_⟩
  · have h := (div_le_iff₀ (Real.exp_pos (C * t))).2 (by simpa only [mul_comm] using hl)
    rw [mul_div_assoc, ← Real.exp_sub] at h
    have harg : -C ≤ C * (1 / 2) - C * t := by
      nlinarith [mul_nonneg hC (sub_nonneg.mpr ht.2.le)]
    rw [mul_comm] at h
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) h0).trans h
  · have h := (le_div_iff₀ (Real.exp_pos (-C * t))).2 (by simpa only [mul_comm] using hu)
    rw [mul_div_assoc, ← Real.exp_sub] at h
    have harg : -C * (1 / 2) - -C * t ≤ C := by
      nlinarith [mul_nonneg hC (sub_nonneg.mpr ht.2.le)]
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) h0)

private theorem quad_deriv {n : ℕ} {Y : ℝ → Mat n n} (hY : smoothCurve Y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : Fin n → ℝ) :
    HasDerivAt (fun s => quad (Y s) v) (quad (curveVelocity Y t) v) t := by
  unfold quad dotProduct mulVec
  exact HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.fun_sum fun j _ => (entry_deriv hY ht i j).mul_const (v j)).const_mul (v i)

private theorem left_limit_of_bounded_deriv {f : ℝ → ℝ} {a M : ℝ} (ha : a < 1)
    (hd : ∀ t ∈ Ioo a 1, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo a 1, |deriv f t| ≤ M) :
    ∃ l, Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 l) := by
  have hL : LipschitzOnWith ⟨max M 0, le_max_right _ _⟩ f (Ioo a 1) := by
    apply (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_deriv_le hd
    intro x hx
    exact (hb x hx).trans (le_max_left _ _)
  apply cauchy_map_iff_exists_tendsto.mp
  have hc : Cauchy (𝓝[<] (1 : ℝ)) :=
    (cauchy_nhds (a := (1 : ℝ))).mono nhdsWithin_le_nhds
  exact hc.map_of_le hL.uniformContinuousOn (le_principal_iff.mpr (Ioo_mem_nhdsLT ha))

private theorem lower_bound_posDef {n : ℕ} [Nonempty (Fin n)]
    {Y : Mat n n} (hY : Y.PosDef) :
    ∃ δ > 0, ∀ v, δ * quad (1 : Mat n n) v ≤ quad Y v := by
  have hp := hY.isStrictlyPositive
  obtain ⟨δ, hδ, hδY⟩ := (CFC.exists_pos_algebraMap_le_iff hp.isSelfAdjoint).mpr
    (fun x hx => hp.spectrum_pos hx)
  rw [Algebra.algebraMap_eq_smul_one] at hδY
  refine ⟨δ, hδ, fun v => ?_⟩
  have hq := (psd_iff.mp (Matrix.le_iff.mp hδY)).2 v
  rwa [quad_sub, quad_smul, sub_nonneg] at hq

private theorem abs_entry_of_lower_bound {n m : ℕ} {Y : Mat n n} {U : Mat m n}
    (hY : Y.IsSymm) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ v, δ * quad (1 : Mat n n) v ≤ quad Y v)
    (hu : ∀ i j, |(U * Y) i j| ≤ 1) (i : Fin m) (j : Fin n) :
    |U i j| ≤ (n : ℝ) / δ ^ 2 + 1 := by
  let v := U i
  let q := quad (1 : Mat n n) v
  have hq : q = ∑ k, v k ^ 2 := quad_one v
  have hj : v j ^ 2 ≤ q := by
    rw [hq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
  have hq0 : 0 ≤ q := (sq_nonneg _).trans hj
  have hv : ∀ k, |(Y *ᵥ v) k| ≤ 1 := by
    intro k
    have he : (Y *ᵥ v) k = (U * Y) i k := by
      change ∑ l, Y k l * U i l = ∑ l, U i l * Y l k
      exact Finset.sum_congr rfl fun l _ => by rw [← hY.apply k l, mul_comm]
    rw [he]
    exact hu i k
  have hvsum : quad Y v ≤ ∑ k, |v k| := by
    change ∑ k, v k * (Y *ᵥ v) k ≤ _
    exact Finset.sum_le_sum fun k _ => calc
      v k * (Y *ᵥ v) k ≤ |v k * (Y *ᵥ v) k| := le_abs_self _
      _ ≤ |v k| := by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hv k) (abs_nonneg (v k))
  have hs : (δ * q) ^ 2 ≤ (n : ℝ) * q :=
    (pow_le_pow_left₀ (mul_nonneg hδ.le hq0) ((hl v).trans hvsum) 2).trans (sum_abs_sq_le v)
  have hqle : q ≤ (n : ℝ) / δ ^ 2 := by
    rcases hq0.eq_or_lt with hzero | hpos
    · rw [← hzero]
      positivity
    · apply (le_div_iff₀ (by positivity : 0 < δ ^ 2)).mpr
      apply le_of_mul_le_mul_right _ hpos
      nlinarith only [hs]
  have hlast : |v j| ≤ v j ^ 2 + 1 := by nlinarith [sq_abs (v j), sq_nonneg (|v j| - 1)]
  exact hlast.trans (add_le_add_left (hj.trans hqle) 1)

private theorem quad_polarization_entry {n : ℕ} {X : Mat n n} (hX : X.IsSymm)
    (i j : Fin n) :
    X i j = (quad X (Pi.single i 1 + Pi.single j 1) -
      quad X (Pi.single i 1) - quad X (Pi.single j 1)) / 2 := by
  classical
  have h (a b : Fin n) : Pi.single a (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single b (1 : ℝ)) = X a b := by
    simp [dotProduct, mulVec, Pi.single_apply]
  simp only [quad, mulVec_add, dotProduct_add, add_dotProduct, h, hX.apply j i]
  ring

private theorem complete_at_two {n m : ℕ} (hn : 0 < n) (A : Mat n n) (B : Mat n m) :
    completeGainMetric A B 2 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro K Y hK hY hstable hspeed
  let b := ∑ i, ∑ j, |B i j|
  let C := (2 * b * n : ℝ)
  let a := (1 / 2 : ℝ)
  have ha : a ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [a]
  have htail : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo a 1 := Ioo_mem_nhdsLT ha.2
  have ht0 {t : ℝ} (ht : t ∈ Ioo a 1) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.1.trans ht.1, ht.2⟩
  have hg t ht := (hstable t ht).2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hb) (Nat.cast_nonneg _)
  have hU {t} (ht : t ∈ Ioo (0 : ℝ) 1) (i j) :
      |(curveVelocity K t * Y t) i j| ≤ 1 :=
    abs_entry_of_speed (hg t ht).1 (hspeed t ht) i j
  have hrate (v : Fin n → ℝ) t (ht : t ∈ Ioo (0 : ℝ) 1) :
      -C * quad (Y t) v ≤ quad (curveVelocity Y t) v ∧
        quad (curveVelocity Y t) v ≤ C * quad (Y t) v := by
    obtain ⟨hs, hd⟩ := differentiated_lyap A B hK hY hg ht
    apply rate_comparison (hg t ht).1 (hg t ht).2 hs hd _ hb v
    intro i j
    calc
      |(B * (curveVelocity K t * Y t)) i j| ≤ (∑ k, |B i k|) * 1 :=
        abs_mul_entry B _ 1 (hU ht) i j
      _ ≤ b := by
        rw [mul_one]
        exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (B k l))
          (Finset.mem_univ i)
  have hqa (v : Fin n → ℝ) : 0 ≤ quad (Y a) v := (psd_iff.mp (hg a ha).1.posSemidef).2 v
  have hcomp (v : Fin n → ℝ) t (ht : t ∈ Ioo a 1) :
      Real.exp (-C) * quad (Y a) v ≤ quad (Y t) v ∧
        quad (Y t) v ≤ Real.exp C * quad (Y a) v :=
    scalar_comparison hC (fun _ hs => quad_deriv hY hs v) (hrate v) (hqa v) ht
  obtain ⟨δ, hδ, hδ0⟩ := lower_bound_posDef (hg a ha).1
  let ε := Real.exp (-C) * δ
  have hε : 0 < ε := mul_pos (Real.exp_pos _) hδ
  have hl t (ht : t ∈ Ioo a 1) (v : Fin n → ℝ) : ε * quad (1 : Mat n n) v ≤ quad (Y t) v := by
    rw [show ε = Real.exp (-C) * δ by rfl, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hδ0 v) (Real.exp_pos _).le).trans (hcomp v t ht).1
  have hKlim (i : Fin m) (j : Fin n) : ∃ l,
      Tendsto (fun t => K t i j) (𝓝[<] (1 : ℝ)) (𝓝 l) := by
    apply left_limit_of_bounded_deriv (M := n / ε ^ 2 + 1) ha.2
      (fun t ht => (entry_deriv hK (ht0 ht) i j).differentiableAt)
    intro t ht
    rw [(entry_deriv hK (ht0 ht) i j).deriv]
    exact abs_entry_of_lower_bound (isHermitian_iff_isSymm.mp (hg t (ht0 ht)).1.isHermitian)
      hε (hl t ht) (hU (ht0 ht)) i j
  choose Klimit hK₁ using hKlim
  let K₁ : Mat m n := Klimit
  have hqlim (v : Fin n → ℝ) : ∃ l,
      Tendsto (fun t => quad (Y t) v) (𝓝[<] (1 : ℝ)) (𝓝 l) := by
    apply left_limit_of_bounded_deriv (M := C * (Real.exp C * quad (Y a) v)) ha.2
      (fun t ht => (quad_deriv hY (ht0 ht) v).differentiableAt)
    intro t ht
    rw [(quad_deriv hY (ht0 ht) v).deriv]
    have h := mul_le_mul_of_nonneg_left (hcomp v t ht).2 hC
    obtain ⟨hlo, hhi⟩ := hrate v t (ht0 ht)
    apply abs_le.mpr
    rw [neg_mul] at hlo
    exact ⟨(neg_le_neg h).trans hlo, hhi.trans h⟩
  choose q₁ hq₁ using hqlim
  let Y₁ : Mat n n := fun i j =>
    (q₁ (Pi.single i 1 + Pi.single j 1) - q₁ (Pi.single i 1) - q₁ (Pi.single j 1)) / 2
  have hY₁ (i j) : Tendsto (fun t => Y t i j) (𝓝[<] (1 : ℝ)) (𝓝 (Y₁ i j)) := by
    apply Tendsto.congr' _ ((((hq₁ (Pi.single i 1 + Pi.single j 1)).sub
      (hq₁ (Pi.single i 1))).sub (hq₁ (Pi.single j 1))).div_const 2)
    filter_upwards [htail] with t ht
    exact (quad_polarization_entry
      (isHermitian_iff_isSymm.mp (hg t (ht0 ht)).1.isHermitian) i j).symm
  have hKlim' : Tendsto K (𝓝[<] (1 : ℝ)) (𝓝 K₁) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hK₁ i)
  have hYlim' : Tendsto Y (𝓝[<] (1 : ℝ)) (𝓝 Y₁) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hY₁ i)
  have hYsym : Y₁.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    show Y₁ᵀ = Y₁
    ext i j
    apply tendsto_nhds_unique_of_eventuallyEq (hY₁ j i) (hY₁ i j)
    filter_upwards [htail] with t ht
    exact (isHermitian_iff_isSymm.mp (hg t (ht0 ht)).1.isHermitian).apply i j
  have hYpos : Y₁.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos hYsym
    intro v hv
    have hc : Continuous (fun X : Mat n n => quad X v) := by
      simp only [quad, dotProduct, mulVec]
      fun_prop
    have hq := (hc.tendsto Y₁).comp hYlim'
    have hlow : ε * quad (1 : Mat n n) v ≤ quad Y₁ v := by
      apply ge_of_tendsto hq
      filter_upwards [htail] with t ht
      exact hl t ht v
    simpa [quad] using (mul_pos hε (quad_pos (Matrix.PosDef.one : (1 : Mat n n).PosDef) hv)).trans_le hlow
  have hF : lyap (A - B * K₁) Y₁ = -1 := by
    let L : Mat m n × Mat n n → Mat n n := fun p => lyap (A - B * p.1) p.2
    have hc : Continuous L := by
      have hf : Continuous (fun p : Mat m n × Mat n n => A - B * p.1) :=
        continuous_const.sub (continuous_const.matrix_mul continuous_fst)
      exact (hf.matrix_mul continuous_snd).add (continuous_snd.matrix_mul hf.matrix_transpose)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hc.tendsto (K₁, Y₁)).comp (hKlim'.prodMk_nhds hYlim')) tendsto_const_nhds
    filter_upwards [htail] with t ht
    exact (hg t (ht0 ht)).2
  exact ⟨K₁, hurwitz_of_gramian hYpos hF, hK₁⟩

end
end OMA.Mo512372

theorem OMA.solution : type_of% @OMA.S_mo_512372.main := by
  intro n m hn _ A B _
  exact ⟨2, by norm_num, OMA.Mo512372.complete_at_two hn A B⟩
