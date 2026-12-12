import OMAStatements.S_mo_125073
import Mathlib

-- Problem: mo-125073
-- Upstream: https://mathoverflow.net/questions/125073
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_125073

open OMA.S_mo_125073

private theorem skew_split (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  let A := (1 / 2 : ℂ) • (X - X.conjTranspose)
  let B := (-Complex.I / 2) • (X + X.conjTranspose)
  refine ⟨(A, B), ⟨?_, ?_, ?_⟩, ?_⟩
  · change A.conjTranspose = -A
    dsimp [A]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have h : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [h]
    module
  · change B.conjTranspose = -B
    dsimp [B]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    change (star (-Complex.I / 2)) • (X.conjTranspose + X) =
      -((-Complex.I / 2) • (X + X.conjTranspose))
    have h : star (-Complex.I / 2) = Complex.I / 2 := by
      rw [star_div₀, star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_ofNat]
    rw [h]
    module
  · change X = A + Complex.I • B
    dsimp [A, B]
    have h : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
    rw [smul_smul, h]
    module
  · rintro ⟨Y, Z⟩ ⟨hY, hZ, hX⟩
    change Y.conjTranspose = -Y at hY
    change Z.conjTranspose = -Z at hZ
    change X = Y + Complex.I • Z at hX
    have hXt : X.conjTranspose = -Y + Complex.I • Z := by
      rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hY, hZ]
      simp [Complex.conj_I]
    apply Prod.ext
    · change Y = A
      dsimp [A]
      rw [hXt, hX]
      module
    · change Z = B
      dsimp [B]
      rw [hXt, hX]
      have h : (-Complex.I / 2) * Complex.I = 1 / 2 := by
        rw [mul_comm, ← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
      simp only [smul_add, smul_neg, smul_smul, h]
      module

private theorem skew_trace (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : isSkewHermitian A) (hB : isSkewHermitian B) :
    (A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0 := by
  change A.conjTranspose = -A at hA
  change B.conjTranspose = -B at hB
  have ha : star A.trace = -A.trace := by
    rw [← Matrix.trace_conjTranspose, hA, Matrix.trace_neg]
  have hb : star B.trace = -B.trace := by
    rw [← Matrix.trace_conjTranspose, hB, Matrix.trace_neg]
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  constructor
  · intro h
    have h' := congrArg (star : ℂ → ℂ) h
    simp only [star_add, star_mul, star_zero, ha, hb, Complex.star_def,
      Complex.conj_I, neg_mul_neg, mul_comm B.trace Complex.I] at h'
    have hz : Complex.I * B.trace = 0 := by linear_combination (h + h') / 2
    have hB0 := (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
    exact ⟨by simpa [hz] using h, hB0⟩
  · rintro ⟨ha', hb'⟩
    simp [ha', hb']

private theorem reductive (n : ℕ) (hn : 1 ≤ n) :
    isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  classical
  let D := derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)
  let C := lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)
  let p : Fin n := ⟨0, hn⟩
  let E (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.single i j 1
  let T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin n) ℂ ℂ
  have hbr (X Y : Matrix (Fin n) (Fin n) ℂ) : X * Y - Y * X ∈ D := by
    apply Submodule.subset_span
    exact ⟨X, Y, rfl⟩
  have htr : D ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, rfl⟩
    change (X * Y - Y * X).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  have hcenter (c : ℂ) : c • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ C := by
    intro X
    change (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * X - X * (c • 1) = 0
    simp
  let P : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.id - T.smulRight (E p p)
  have hp (i j : Fin n) : P (E i j) ∈ D := by
    change E i j - (E i j).trace • E p p ∈ D
    by_cases hij : i = j
    · subst j
      simp only [E, Matrix.trace_single_eq_same, one_smul]
      by_cases hip : i = p
      · subst i
        simp
      · simpa [E] using hbr (E i p) (E p i)
    · rw [show (E i j).trace = 0 from Matrix.trace_single_eq_of_ne i j 1 hij, zero_smul, sub_zero]
      simpa [E, Ne.symm hij] using hbr (E i i) (E i j)
  have hk (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.trace = 0) : X ∈ D := by
    have hPX : P X = X := by
      change X - X.trace • E p p = X
      simp [hX]
    rw [← hPX, Matrix.matrix_eq_sum_single X, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have he : Matrix.single i j (X i j) = X i j • E i j := by
      simp [E, Matrix.smul_single]
    rw [he, map_smul]
    exact D.smul_mem _ (hp i j)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change D ⊔ C = ⊤ ∧ D ⊓ C = ⊥
  constructor
  · refine eq_top_iff.mpr fun X _ => Submodule.mem_sup.mpr ?_
    let c := X.trace / (n : ℂ)
    let Y : Matrix (Fin n) (Fin n) ℂ := c • 1
    have hy : Y.trace = X.trace := by
      simp [Y, c, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hnC]
    exact ⟨X - Y, hk _ (by rw [Matrix.trace_sub, hy, sub_self]), Y, hcenter c,
      sub_add_cancel _ _⟩
  · refine eq_bot_iff.mpr fun X hx => ?_
    have hd : X.trace = 0 := htr hx.1
    have hc (Y : Matrix (Fin n) (Fin n) ℂ) : X * Y - Y * X = 0 := hx.2 Y
    obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
      (fun i j => (sub_eq_zero.mp (hc (E i j))).symm)
    have hscalar : Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    rw [hscalar, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hd
    have hc0 := (mul_eq_zero.mp hd).resolve_right hnC
    simp [hc0]

private theorem unip_mul (x y : ℂ) :
    unipMat x * unipMat y = unipMat (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem unip_br (x y : ℂ) :
    matBr 2 (unipLie x) (unipLie y) = 0 := by
  change unipLie x * unipLie y - unipLie y * unipLie x = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipLie]

private theorem unip_pow (z : ℂ) (m : ℕ) :
    unipMat z ^ m = unipMat ((m : ℂ) * z) := by
  induction m with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipMat]
  | succ m ih =>
    rw [pow_succ, ih, unip_mul, Nat.cast_succ, add_mul, one_mul]

private theorem unip_trivial (z : ℂ)
    (hz : isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) : z = 0 := by
  rcases hz with h | ⟨m, hm, h⟩
  · change (unipMat z).conjTranspose * unipMat z = 1 at h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simpa [unipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h01
  · rw [unip_pow] at h
    have h01 : (m : ℂ) * z = 0 := by
      simpa [unipMat, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    exact (mul_eq_zero.mp h01).resolve_left (by exact_mod_cast hm.ne')

private theorem root_trivial (φ : ℂ → ℂ)
    (hφ : ∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂)
    (w : ℂ) (m : ℕ) (hm : 0 < m) (hw : w ^ m = 1) : φ w = 0 := by
  have h1 : φ 1 = 0 := by
    have h := hφ 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linear_combination -h
  have hw0 : w ≠ 0 := by
    intro he
    simp [he, hm.ne'] at hw
  have hp (k : ℕ) : φ (w ^ k) = (k : ℂ) * φ w := by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, hφ _ _ (pow_ne_zero _ hw0) hw0, ih, Nat.cast_succ, add_mul, one_mul]
  have hz : (m : ℂ) * φ w = 0 := by rw [← hp, hw, h1]
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hm.ne')

private theorem rational_trivial (ψ : ℂ → ℂ)
    (hψ : ∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂)
    (h1 : ψ 1 = 0) (hI : ψ Complex.I = 0) (a b : ℚ) :
    ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  let f : ℂ →+ ℂ :=
    { toFun := ψ
      map_zero' := by
        have h := hψ 0 0
        rw [zero_add] at h
        linear_combination -h
      map_add' := hψ }
  change f ((a : ℂ) + (b : ℂ) * Complex.I) = 0
  rw [map_add]
  have ha : (a : ℂ) = a • (1 : ℂ) := by simp [Rat.smul_def]
  have hb : (b : ℂ) * Complex.I = b • Complex.I := by rw [Rat.smul_def]
  rw [ha, hb, map_rat_smul, map_rat_smul]
  change a • ψ 1 + b • ψ Complex.I = 0
  simp [h1, hI]

private theorem block_mul (k m : ℕ) (v w : Fin k → ℂ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v A * blockExt k m w B = blockExt k m (v + w) (A * B) := by
  classical
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, blockExt, ite_mul, mul_ite, eq_comm, add_comm]

private theorem block_one (k m : ℕ) :
    blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  rcases i with i | (⟨⟩ | i) <;> rcases j with j | (⟨⟩ | j) <;>
    simp [blockExt, Matrix.one_apply]

private theorem block_sq (k m : ℕ) (v : Fin k → ℂ) :
    (blockExt k m v 1 - 1) ^ 2 = 0 := by
  classical
  have he : blockExt k m v 1 * blockExt k m v 1 =
      blockExt k m v 1 + blockExt k m v 1 - 1 := by
    rw [block_mul, one_mul]
    ext i j
    rcases i with i | (⟨⟩ | i) <;> rcases j with j | (⟨⟩ | j) <;>
      simp [blockExt, Matrix.one_apply]
  rw [pow_two, sub_mul, mul_sub, mul_sub, he]
  simp
  abel

private theorem block_inj (k m : ℕ) (v w : Fin k → ℂ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v A = blockExt k m w B ↔ v = w ∧ A = B := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, Matrix.ext fun i j => ?_⟩
    · exact congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inl ()))) h
    · exact congrArg (fun M => M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))) h
  · rintro ⟨rfl, rfl⟩
    rfl

end OMA.Aux_mo_125073

theorem OMA.solution : type_of% @OMA.S_mo_125073.main := by
  open OMA.Aux_mo_125073 in
  refine ⟨skew_split, skew_trace, reductive, ⟨?_, unip_trivial, root_trivial⟩,
    rational_trivial, ?_⟩
  · exact fun x y => ⟨unip_mul x y, unip_br x y⟩
  · intro k m v w A B
    refine ⟨block_mul k m v w A B, block_one k m, ?_, block_sq k m v, block_inj k m v w A B⟩
    rw [block_mul, block_mul, one_mul, mul_one, add_comm v w]
