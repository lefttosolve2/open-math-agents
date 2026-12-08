import OMAStatements.S_mo_387302

open scoped Matrix.Norms.L2Operator BigOperators
open Matrix
namespace OMA.M387

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]

lemma ct_real (A : Matrix ι κ ℝ) : A.conjTranspose = A.transpose := by
  ext i j
  simp
lemma norm_trans (A : Matrix ι κ ℝ) : ‖A.transpose‖ = ‖A‖ := by
  simpa only [ct_real] using Matrix.l2_opNorm_conjTranspose A
lemma norm_gram (A : Matrix ι κ ℝ) : ‖A.transpose * A‖ = ‖A‖ ^ 2 := by
  simpa only [ct_real, pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self A
lemma normvec2 (x : ι → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
lemma norm_iff (A : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : κ → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ j, x j ^ 2 := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hc]
  have he (x : EuclideanSpace ℝ κ) :
      ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x =
       WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := Matrix.toLpLin_apply 2 2 A x
  simp only [he]
  constructor
  · intro h x
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 x)) 2
    simpa only [mul_pow, normvec2, WithLp.ofLp_toLp] using hsq
  · intro h x
    have hh := h (WithLp.ofLp x)
    rw [← normvec2, ← normvec2, WithLp.toLp_ofLp, ← mul_pow] at hh
    nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)), mul_nonneg hc (norm_nonneg x)]

section

def sqsum (X : Matrix ι ι ℝ) : ℝ := ∑ j, ∑ i, X i j ^ 2
lemma sqsum_t (X : Matrix ι ι ℝ) : sqsum X.transpose = sqsum X := Finset.sum_comm
lemma sqsum_mul (A X : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) :
    sqsum (A * X) ≤ c ^ 2 * sqsum X := by
  unfold sqsum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact (norm_iff A hc).mp hA (fun i => X i j)

variable [LinearOrder ι]

def lo : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun X := of fun i j => if j < i then X i j else 0
  map_add' X Y := by ext i j; by_cases h : j < i <;> simp [h]
  map_smul' r X := by ext i j; by_cases h : j < i <;> simp [h]

def sysmap (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (LinearMap.id : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) +
    (LinearMap.mulRight ℝ A).comp lo + (LinearMap.mulLeft ℝ A).comp (LinearMap.id - lo)

lemma sqsum_split (X : Matrix ι ι ℝ) : sqsum (lo X) + sqsum (X - lo X) = sqsum X := by
  simp only [sqsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  change (if j < i then X i j else 0)^2 + (X i j - (if j < i then X i j else 0))^2 = _
  by_cases h : j < i <;> simp [h]

lemma sqsum_ad (X Y : Matrix ι ι ℝ) : sqsum (-(X + Y)) ≤ 2 * (sqsum X + sqsum Y) := by
  simp only [sqsum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro i hi
  change (-(X i j + Y i j))^2 ≤ 2 * (X i j ^ 2 + Y i j ^ 2)
  nlinarith [sq_nonneg (X i j - Y i j)]

lemma fe (A : Matrix ι ι ℝ) (hA : ‖A‖ ≤ 1/2) : ∃ L U : Matrix ι ι ℝ,
    (∀ i j, i ≤ j → L i j = 0) ∧ U.IsUpperTriangular ∧ L * (1+A) + (1+A)*U = 1 := by
  have hs : Function.Surjective (sysmap A) := by
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro X hx
    rw [LinearMap.mem_ker] at hx
    change X + lo X * A + A * (X - lo X) = 0 at hx
    have hX : X = -(lo X * A + A * (X - lo X)) := by
      linear_combination (norm := abel) hx
    have h1 := sqsum_mul A (X - lo X) (by norm_num : (0:ℝ) ≤ 1/2) hA
    have h2 := sqsum_mul A.transpose (lo X).transpose (by norm_num : (0:ℝ) ≤ 1/2) (by rwa [norm_trans])
    rw [← transpose_mul, sqsum_t, sqsum_t] at h2
    have he : sqsum X ≤ 2 * (sqsum (lo X * A) + sqsum (A * (X - lo X))) := by
      conv_lhs => rw [hX]
      exact sqsum_ad _ _
    have hz : sqsum X ≤ 0 := by linarith [sqsum_split X]
    change X = 0
    ext i j
    have hh := Finset.single_le_sum (f := fun j => ∑ i, X i j ^ 2)
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X i j)) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun i => X i j ^ 2)
      (fun i _ => sq_nonneg (X i j)) (Finset.mem_univ i)
    have h0 := le_antisymm (hi.trans (hh.trans hz)) (sq_nonneg (X i j))
    change X i j = 0
    exact (mul_eq_zero.mp (by simpa only [pow_two] using h0 : X i j * X i j = 0)).elim id id
  obtain ⟨X, hX⟩ := hs 1
  change X + lo X * A + A * (X-lo X) = 1 at hX
  refine ⟨lo X, X-lo X, ?_, ?_, ?_⟩
  · intro i j hij
    change (if j < i then X i j else 0) = 0
    rw [if_neg (not_lt_of_ge hij)]
  · intro i j hij
    change j < i at hij
    change X i j - (if j < i then X i j else 0) = 0
    rw [if_pos hij, sub_self]
  · linear_combination (norm := noncomm_ring) hX

end

lemma norm_sub_equiv (A : Matrix ι κ ℝ) (e : μ ≃ ι) (f : ν ≃ κ) :
    ‖A.submatrix e f‖ = ‖A‖ := by
  have hf {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
      (A : Matrix ι κ ℝ) (e : μ ≃ ι) (f : ν ≃ κ) : ‖A.submatrix e f‖ ≤ ‖A‖ := by
    apply (norm_iff _ (norm_nonneg A)).2
    intro x
    have h := (norm_iff A (norm_nonneg A)).1 le_rfl (x ∘ f.symm)
    have hm (i : μ) : ((A.submatrix e f) *ᵥ x) i = (A *ᵥ (x ∘ f.symm)) (e i) := by
      simp only [mulVec, dotProduct, submatrix_apply]
      simpa using f.sum_comp (fun j => A (e i) j * x (f.symm j))
    simp only [hm]
    rw [e.sum_comp (fun i => (A *ᵥ (x ∘ f.symm)) i ^ 2), ← f.symm.sum_comp (fun j => x j ^ 2)]
    exact h
  refine le_antisymm (hf A e f) ?_
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
    hf (A.submatrix e f) e.symm f.symm
lemma norm_blocks_diag (A B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) : ‖fromBlocks A 0 0 B‖ ≤ c := by
  apply (norm_iff _ hc).2
  intro x
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mul_add]
  exact add_le_add ((norm_iff A hc).1 ha _) ((norm_iff B hc).1 hb _)
lemma norm_block12 (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : ‖A.toBlocks₁₂‖ ≤ ‖A‖ := by
  apply (norm_iff _ (norm_nonneg A)).2
  intro x
  have h := (norm_iff A (norm_nonneg A)).1 le_rfl (Sum.elim (fun _ => 0) x)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_add] at h
  have he (i : ι) : (A *ᵥ Sum.elim (fun _ => 0) x) (Sum.inl i) = (A.toBlocks₁₂ *ᵥ x) i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₂]
  simp_rw [he] at h
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h
lemma norm_block22 (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : ‖A.toBlocks₂₂‖ ≤ ‖A‖ := by
  let e : (ι ⊕ ι) ≃ (ι ⊕ ι) := Equiv.sumComm _ _
  have h := norm_block12 (A.submatrix e (Equiv.refl _))
  rw [norm_sub_equiv] at h
  exact h

noncomputable def avg (A : Matrix ι ι ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, A i j
noncomputable def JP (ι : Type) [Fintype ι] : Matrix ι ι ℝ := fun _ _ => (Fintype.card ι : ℝ)⁻¹
@[simp] lemma jt : (JP ι).transpose = JP ι := rfl
lemma sandwich (A : Matrix ι ι ℝ) : JP ι * A * JP ι = avg A • JP ι := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, JP, avg, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
@[simp] lemma avg_one [Nonempty ι] : avg (1 : Matrix ι ι ℝ) = 1 := by
  simp [avg, Matrix.one_apply, Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card ι ≠ 0)]
@[simp] lemma avg_zero : avg (0 : Matrix ι ι ℝ) = 0 := by simp [avg]
@[simp] lemma jj [Nonempty ι] : JP ι * JP ι = JP ι := by
  simpa using sandwich (1 : Matrix ι ι ℝ)
lemma jp_ne [Nonempty ι] : JP ι ≠ 0 := by
  intro h
  let i : ι := Classical.choice inferInstance
  have he := congrArg (fun A : Matrix ι ι ℝ => A i i) h
  exact (inv_ne_zero (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0))) he
@[simp] lemma norm_jp [Nonempty ι] : ‖JP ι‖ = 1 := by
  have h := norm_gram (JP ι)
  rw [jt, jj] at h
  have he : ‖JP ι‖ * (‖JP ι‖ - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h0 | h1
  · exact (jp_ne (norm_eq_zero.mp h0)).elim
  · linarith
lemma avg_norm [Nonempty ι] (A : Matrix ι ι ℝ) : |avg A| ≤ ‖A‖ := by
  have h := norm_mul_le (JP ι * A) (JP ι)
  have h' := norm_mul_le (JP ι) A
  simp only [sandwich, norm_smul, norm_jp, mul_one, one_mul, Real.norm_eq_abs] at h h'
  exact h.trans h'
lemma avg_smul (r : ℝ) (A : Matrix ι ι ℝ) : avg (r • A) = r * avg A := by
  simp [avg, Finset.mul_sum, mul_left_comm]
lemma avg_sub (A B : Matrix ι ι ℝ) : avg (A-B) = avg A - avg B := by
  simp [avg, Finset.sum_sub_distrib, mul_sub]
lemma avg_middle [Nonempty ι] (X Y : Matrix ι ι ℝ) : avg (X * JP ι * Y) = avg X * avg Y := by
  have h := sandwich (X * JP ι * Y)
  have he : JP ι * (X * JP ι * Y) * JP ι = (JP ι * X * JP ι) * Y * JP ι := by noncomm_ring
  rw [he, sandwich, smul_mul_assoc, smul_mul_assoc, sandwich, smul_smul] at h
  let i : ι := Classical.choice inferInstance
  have hh := congrArg (fun A : Matrix ι ι ℝ => A i i) h
  exact (mul_right_cancel₀ (inv_ne_zero (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0))) hh).symm
lemma get_inv [Nonempty ι] (D : Matrix ι ι ℝ) (hD : ‖D - 1‖ ≤ 1/4) :
    ∃ R : Matrix ι ι ℝ, R * D = 1 ∧ 1/2 ≤ avg R ∧ avg R ≤ 2 := by
  have hu : IsUnit D := by
    have h : ‖1 - D‖ < (1 : ℝ) := by rw [norm_sub_rev]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one h
  rcases hu with ⟨u, rfl⟩
  let R : Matrix ι ι ℝ := ↑u⁻¹
  have hr : R * (u : Matrix ι ι ℝ) = 1 := u.inv_mul
  have he : R - 1 = R * (1 - ↑u) := by rw [mul_sub, mul_one, hr]
  have hb : ‖R - 1‖ ≤ ‖R‖ * (1/4) := by
    calc
      _ = ‖R * (1 - ↑u)‖ := congrArg norm he
      _ ≤ ‖R‖ * ‖(1 : Matrix ι ι ℝ) - ↑u‖ := norm_mul_le _ _
      _ ≤ _ := by rw [norm_sub_rev]; gcongr
  have hc : ‖R‖ ≤ ‖R - 1‖ + 1 := by
    simpa using norm_add_le (R - 1) (1 : Matrix ι ι ℝ)
  have hd := avg_norm (R - 1)
  rw [avg_sub, avg_one] at hd
  have ha := abs_le.mp hd
  exact ⟨R, hr, by linarith only [hb,hc,ha.1], by linarith only [hb,hc,ha.2]⟩

lemma sub_mul (A B : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  Matrix.submatrix_mul A B e e e e.bijective
lemma sub_add (A B : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
lemma sub_sub (A B : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := rfl
lemma sub_smul (r : ℝ) (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (r • A).submatrix e e = r • A.submatrix e e := rfl
lemma sub_one (e : κ ≃ ι) : (1 : Matrix ι ι ℝ).submatrix e e = 1 := by
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]
lemma seq_inj (e : κ ≃ ι) : Function.Injective (fun A : Matrix ι ι ℝ => A.submatrix e e) := by
  intro A B h
  ext i j
  simpa only [submatrix_apply, Equiv.apply_symm_apply] using
    congrArg (fun M : Matrix κ κ ℝ => M (e.symm i) (e.symm j)) h
lemma diag_one : fromBlocks (1 : Matrix ι ι ℝ) 0 0 (1 : Matrix ι ι ℝ) = 1 := fromBlocks_one

abbrev IX (k : ℕ) := Fin (2^k)
def split (k : ℕ) : (IX k ⊕ IX k) ≃ IX (k+1) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))
lemma split_order (k : ℕ) (i j : IX k) :
    (split k (Sum.inl i) ≤ split k (Sum.inl j) ↔ i ≤ j) ∧
    (split k (Sum.inr i) ≤ split k (Sum.inr j) ↔ i ≤ j) ∧
    split k (Sum.inl i) < split k (Sum.inr j) := by
  have hi : i.val < 2^k := i.isLt
  change (i.val ≤ j.val ↔ i.val ≤ j.val) ∧
    (2^k + i.val ≤ 2^k + j.val ↔ i.val ≤ j.val) ∧ i.val < 2^k + j.val
  omega
lemma j_split (k : ℕ) : (JP (IX (k+1))).submatrix (split k) (split k) =
    (1/2 : ℝ) • fromBlocks (JP (IX k)) (JP (IX k)) (JP (IX k)) (JP (IX k)) := by
  ext i j
  cases i <;> cases j <;> simp [JP, pow_succ, _root_.mul_inv_rev, div_eq_mul_inv]
lemma avg_split (k : ℕ) (A : Matrix (IX (k+1)) (IX (k+1)) ℝ) :
    avg A = (avg (A.submatrix (split k) (split k)).toBlocks₁₁ +
      avg (A.submatrix (split k) (split k)).toBlocks₁₂ +
      avg (A.submatrix (split k) (split k)).toBlocks₂₁ +
      avg (A.submatrix (split k) (split k)).toBlocks₂₂) / 2 := by
  have he : (∑ i, ∑ j, A (split k i) (split k j)) = ∑ i, ∑ j, A i j := by
    calc
      _ = ∑ i, ∑ j, A (split k i) j := Finset.sum_congr rfl (fun i _ => (split k).sum_comp (fun j => A (split k i) j))
      _ = _ := (split k).sum_comp (fun i => ∑ j, A i j)
  rw [avg, ← he]
  simp only [Fintype.sum_sum_type, avg, Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.submatrix_apply, Matrix.of_apply, Finset.sum_add_distrib, _root_.mul_inv_rev]
  ring
noncomputable def W (ι : Type) [Fintype ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    (1/2 : ℝ) • fromBlocks (-JP ι) (-JP ι) (JP ι) (JP ι)
noncomputable def TT : (k : ℕ) → Matrix (IX k) (IX k) ℝ
  | 0 => 0
  | k+1 => (fromBlocks (TT k) 0 0 (TT k) + W (IX k)).submatrix (split k).symm (split k).symm
lemma tt_split (k : ℕ) : (TT (k+1)).submatrix (split k) (split k) =
    fromBlocks (TT k) 0 0 (TT k) + W (IX k) := by
  simp only [TT, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
lemma w_gram [Nonempty ι] : (W ι).transpose * W ι =
    (1/2 : ℝ) • fromBlocks (JP ι) (JP ι) (JP ι) (JP ι) := by
  simp only [W, transpose_smul, fromBlocks_transpose, transpose_neg, jt,
    smul_mul_assoc, mul_smul_comm, smul_smul, fromBlocks_multiply, neg_mul, mul_neg, neg_neg, jj]
  rw [fromBlocks_smul, fromBlocks_smul]
  have h : (1/2 * (1/2) : ℝ) • (JP ι + JP ι) = (1/2 : ℝ) • JP ι := by module
  rw [h]
lemma tt_mean (k : ℕ) : (TT k).transpose * JP (IX k) = 0 := by
  induction k with
  | zero => simp [TT]
  | succ k ih =>
    apply seq_inj (split k)
    change ((TT (k+1)).transpose * JP (IX (k+1))).submatrix (split k) (split k) = 0
    rw [sub_mul _ _ (split k), ← transpose_submatrix, tt_split, j_split]
    simp [W, add_mul, transpose_add, transpose_smul, fromBlocks_transpose, fromBlocks_multiply, ih]
lemma tt_gram (k : ℕ) :
    ((TT (k+1)).transpose * TT (k+1)).submatrix (split k) (split k) =
    fromBlocks ((TT k).transpose * TT k) 0 0 ((TT k).transpose * TT k) + (W (IX k)).transpose * W (IX k) := by
  rw [sub_mul _ _ (split k), ← transpose_submatrix, tt_split, transpose_add]
  let B : Matrix (IX k ⊕ IX k) (IX k ⊕ IX k) ℝ := fromBlocks (TT k) 0 0 (TT k)
  change (B.transpose + (W _).transpose) * (B + W _) = _
  have hc : B.transpose * W (IX k) = 0 := by
    simp [B, W, fromBlocks_transpose, fromBlocks_multiply, tt_mean k, mul_neg]
  have hd : (W (IX k)).transpose * B = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg Matrix.transpose hc
  rw [add_mul, mul_add, mul_add, hc, hd, add_zero, zero_add]
  simp [B, fromBlocks_transpose, fromBlocks_multiply]
lemma norm_tt (k : ℕ) : ‖TT k‖ ^ 2 ≤ (k : ℝ) := by
  induction k with
  | zero => simp [TT]
  | succ k ih =>
    have hw : ‖(W (IX k)).transpose * W (IX k)‖ = 1 := by
      rw [w_gram, ← j_split, norm_sub_equiv, norm_jp]
    rw [← norm_gram, ← norm_sub_equiv _ (split k) (split k), tt_gram, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [hw]
    exact add_le_add (norm_blocks_diag _ _ (Nat.cast_nonneg _) (by rwa [norm_gram]) (by rwa [norm_gram])) le_rfl
noncomputable def bad (a : ℝ) (k : ℕ) : Matrix (IX k) (IX k) ℝ := a • (TT k - (TT k).transpose)
lemma bad_skew (a : ℝ) (k : ℕ) : (bad a k).transpose = -bad a k := by
  rw [bad, transpose_smul, transpose_sub, transpose_transpose, ← neg_sub, smul_neg]
lemma bad_split (a : ℝ) (k : ℕ) : (bad a (k+1)).submatrix (split k) (split k) =
    fromBlocks (bad a k) ((-a) • JP (IX k)) (a • JP (IX k)) (bad a k) := by
  have h : ((TT (k+1)).transpose).submatrix (split k) (split k) =
      (fromBlocks (TT k) 0 0 (TT k) + W (IX k)).transpose := by rw [← transpose_submatrix, tt_split]
  rw [bad, sub_smul _ _ (split k), sub_sub _ _ (split k), tt_split, h]
  ext i j
  cases i <;> cases j <;> simp [bad, W, transpose_add, transpose_smul, fromBlocks_transpose] <;> ring_nf <;> simp
lemma norm_bad (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : 4*a^2*(k:ℝ) ≤ 1/64) : ‖bad a k‖ ≤ 1/8 := by
  have h := norm_sub_le (TT k) (TT k).transpose
  rw [norm_trans] at h
  have h1 : ‖bad a k‖ ≤ (2*a)*‖TT k‖ := by
    rw [bad, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left h ha]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := mul_le_mul_of_nonneg_left (norm_tt k) (show 0 ≤ 4*a^2 by positivity)
  nlinarith only [h2,h3,hk,norm_nonneg (bad a k)]
noncomputable def Sys (a : ℝ) (k : ℕ) (b : ℝ) : Matrix (IX k) (IX k) ℝ :=
    1 + bad a k + b • JP (IX k)
lemma sys_split (a b : ℝ) (k : ℕ) : (Sys a (k+1) b).submatrix (split k) (split k) =
    fromBlocks (Sys a k (b/2)) ((b/2-a) • JP (IX k)) ((b/2+a) • JP (IX k)) (Sys a k (b/2)) := by
  rw [Sys, sub_add, sub_add, sub_smul, sub_one, bad_split, j_split, smul_smul, fromBlocks_smul,
    ← diag_one (ι := IX k), fromBlocks_add, fromBlocks_add]
  ext i j
  cases i <;> cases j <;> simp [Sys] <;> ring_nf <;> simp
lemma sys_inv (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/16) (k : ℕ) (b : ℝ)
    (hk : 4*a^2*(k:ℝ) ≤ 1/64) (hb : 0 ≤ b) (hb' : b ≤ 4*a^2) :
    ∃ R : Matrix (IX k) (IX k) ℝ, R * Sys a k b = 1 ∧ 1/2 ≤ avg R ∧ avg R ≤ 2 := by
  apply get_inv
  rw [show Sys a k b - 1 = bad a k + b • JP (IX k) by unfold Sys; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_jp, mul_one, Real.norm_eq_abs, abs_of_nonneg hb]
  nlinarith only [norm_bad a ha k hk,hb',mul_nonneg ha (sub_nonneg.mpr ha')]
lemma grow_zero (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/16) (hb : 0 ≤ b) (hb' : b ≤ 4*a^2)
    (X Y : Matrix (IX 0) (IX 0) ℝ) (hx : ∀ i j, i ≤ j → X i j = 0) (h : X + Sys a 0 b * Y = 1) :
    1/2 ≤ avg Y := by
  have hx0 : X 0 0 = 0 := hx _ _ le_rfl
  have he := congrArg (fun A : Matrix (IX 0) (IX 0) ℝ => A 0 0) h
  change X 0 0 + (∑ j : Fin 1, Sys a 0 b 0 j * Y j 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at he
  simp [Sys, bad, TT, JP, hx0] at he
  change (1/2 : ℝ) ≤ (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ∑ j : Fin 1, Y i j
  simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, inv_one, one_mul]
  have hb2 : b ≤ 1 := by nlinarith only [hb',mul_nonneg ha (sub_nonneg.mpr ha')]
  by_contra! hn
  have hn' := mul_lt_mul_of_pos_left hn (show 0 < 1+b by linarith)
  nlinarith only [he, hn', hb2]
set_option maxHeartbeats 800000 in
lemma grow (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/16)
    (k : ℕ) (hk : 4*a^2*(k:ℝ) ≤ 1/64) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 4*a^2)
    (X Y : Matrix (IX k) (IX k) ℝ) (hX : ∀ i j, i ≤ j → X i j = 0)
    (hY : Y.IsUpperTriangular) (h : X + Sys a k b * Y = 1) : (1+a/8)^k / 2 ≤ avg Y := by
  induction k generalizing b with
  | zero => simpa using grow_zero a b ha ha' hb hb' X Y hX h
  | succ k ih =>
    have hk' : 4*a^2*(k:ℝ) ≤ 1/64 := by
      push_cast at hk
      nlinarith only [hk, sq_nonneg a]
    let D := Sys a k (b/2)
    let J := JP (IX k)
    let X' := X.submatrix (split k) (split k)
    let Y' := Y.submatrix (split k) (split k)
    have hxx : X'.toBlocks₁₂ = 0 := by
      ext i j
      exact hX _ _ (split_order k i j).2.2.le
    have hyy : Y'.toBlocks₂₁ = 0 := by
      ext i j
      exact hY (split_order k j i).2.2
    have hh := congrArg (fun A : Matrix (IX (k+1)) (IX (k+1)) ℝ => A.submatrix (split k) (split k)) h
    have heq : X' + fromBlocks D ((b/2-a) • J) ((b/2+a) • J) D * Y' = 1 := by
      simpa only [sub_add, sub_mul, sys_split, sub_one] using hh
    have hxx' : X' = fromBlocks X'.toBlocks₁₁ 0 X'.toBlocks₂₁ X'.toBlocks₂₂ := by
      rw [← hxx, fromBlocks_toBlocks]
    have hyy' : Y' = fromBlocks Y'.toBlocks₁₁ Y'.toBlocks₁₂ 0 Y'.toBlocks₂₂ := by
      rw [← hyy, fromBlocks_toBlocks]
    conv at heq => lhs; rw [hxx', hyy']
    rw [fromBlocks_multiply, fromBlocks_add, ← diag_one (ι := IX k)] at heq
    have h1 := congrArg toBlocks₁₁ heq
    have h2 := congrArg toBlocks₁₂ heq
    have h3 := congrArg toBlocks₂₂ heq
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, mul_zero, add_zero, zero_add] at h1 h2 h3
    rcases sys_inv a ha ha' k (b/2) hk' (by linarith) (by nlinarith only [hb', sq_nonneg a]) with ⟨R,hR,hr,hr'⟩
    change R * D = 1 at hR
    have h12 : Y'.toBlocks₁₂ = (a-b/2) • (R * J * Y'.toBlocks₂₂) := by
      have ht : D * Y'.toBlocks₁₂ = -((b/2-a) • J * Y'.toBlocks₂₂) := by
        linear_combination (norm := noncomm_ring) h2
      calc
        _ = R * (D * Y'.toBlocks₁₂) := by rw [← mul_assoc, hR, one_mul]
        _ = _ := by
          simp only [ht, mul_neg, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
          module
    let b' := b/2 + (a^2-(b/2)^2) * avg R
    have hab : b/2 ≤ a/2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
    have hcoef : 0 ≤ a^2-(b/2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show b/2 ≤ a by linarith)) (show 0 ≤ a+b/2 by linarith)]
    have hb₀ : 0 ≤ b' := by dsimp [b']; positivity
    have hb₁ : b' ≤ 4*a^2 := by
      dsimp [b']
      nlinarith only [hb', mul_le_mul_of_nonneg_left hr' hcoef, sq_nonneg (b/2)]
    have h22 : X'.toBlocks₂₂ + Sys a k b' * Y'.toBlocks₂₂ = 1 := by
      rw [h12] at h3
      have ht : (b/2+a) • J * ((a-b/2) • (R * J * Y'.toBlocks₂₂)) =
            ((a^2-(b/2)^2) * avg R) • (J * Y'.toBlocks₂₂) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
        rw [show J * R * J = avg R • J from sandwich R, smul_mul_assoc]
        module
      rw [ht] at h3
      rw [Sys, add_mul, smul_mul_assoc]
      change X'.toBlocks₂₂ + ((1 + bad a k) * Y'.toBlocks₂₂ + b' • (J * Y'.toBlocks₂₂)) = 1
      have hd : D * Y'.toBlocks₂₂ = (1 + bad a k) * Y'.toBlocks₂₂ + (b/2) • (J * Y'.toBlocks₂₂) := by
        dsimp [D, Sys, J]
        rw [add_mul, smul_mul_assoc]
      rw [hd] at h3
      rw [show b' = b/2 + (a^2-(b/2)^2) * avg R from rfl, add_smul]
      simpa only [add_assoc, add_left_comm, add_comm] using h3
    have hy1 := ih hk' (b/2) (by linarith) (by nlinarith only [hb', sq_nonneg a]) X'.toBlocks₁₁ Y'.toBlocks₁₁
      (fun i j hij => hX _ _ ((split_order k i j).1.mpr hij))
      (fun {i j} hij => hY (lt_of_not_ge (fun he => (not_le_of_gt hij) ((split_order k i j).1.mp he)))) h1
    have hy2 := ih hk' b' hb₀ hb₁ X'.toBlocks₂₂ Y'.toBlocks₂₂
      (fun i j hij => hX _ _ ((split_order k i j).2.1.mpr hij))
      (fun {i j} hij => hY (lt_of_not_ge (fun he => (not_le_of_gt hij) ((split_order k i j).2.1.mp he)))) h22
    rw [pow_succ, avg_split, show (Y.submatrix (split k) (split k)) = Y' from rfl, hyy, h12,
      avg_smul, avg_middle, avg_zero, add_zero]
    have hpos : 0 ≤ (1+a/8)^k / 2 := by positivity
    have hmul : a/4 ≤ (a-b/2)*avg R := by
      nlinarith only [hab, mul_le_mul_of_nonneg_left hr (show 0 ≤ a-b/2 by linarith)]
    have he := mul_le_mul hmul hy2 hpos (show 0 ≤ (a-b/2)*avg R by linarith)
    nlinarith only [he,hy1,hy2]

abbrev P2 (ι : Type) := ι ⊕ ι
def alt (m : ℕ) : P2 (Fin m) ≃ Fin (m*2) :=
  (show P2 (Fin m) ≃ Fin m × Fin 2 from
    { toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
      invFun := fun x => if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
      left_inv := by intro x; cases x <;> simp
      right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp }).trans finProdFinEquiv
def ord (m : ℕ) : P2 (P2 (Fin m)) ≃ Fin (m*2+m*2) :=
  (Equiv.sumCongr (alt m) (alt m)).trans finSumFinEquiv
lemma ord_l_lt_r (m : ℕ) (i j : P2 (Fin m)) : ord m (.inl i) < ord m (.inr j) := by
  have hi := (alt m i).isLt
  change (alt m i).val < m*2+(alt m j).val
  omega
lemma ord_inner (m : ℕ) (i j : Fin m) :
    ord m (.inr (.inl i)) ≤ ord m (.inr (.inr j)) ↔ i ≤ j := by
  change m*2+(0+2*i.val) ≤ m*2+(1+2*j.val) ↔ i.val ≤ j.val
  omega
noncomputable def rot (ι : Type) [DecidableEq ι] : Matrix (P2 ι) (P2 ι) ℝ := fromBlocks 0 1 (-1) 0
noncomputable def D0 (A : Matrix ι ι ℝ) : Matrix (P2 ι) (P2 ι) ℝ := fromBlocks A 0 0 0
noncomputable def lead (ι : Type) [DecidableEq ι] : Matrix (P2 ι) (P2 ι) ℝ := 1+(1/8 : ℝ) • rot ι
noncomputable def rinv (ι : Type) [DecidableEq ι] : Matrix (P2 ι) (P2 ι) ℝ := (64/65 : ℝ) • 1+(- (8/65) : ℝ) • rot ι
noncomputable def coupl (ι : Type) [DecidableEq ι] : Matrix (P2 ι) (P2 ι) ℝ := (1/8 : ℝ) • 1
noncomputable def subsk (A : Matrix ι ι ℝ) : Matrix (P2 ι) (P2 ι) ℝ :=
    (66/65 : ℝ) • D0 A+(1/520 : ℝ) • rot ι
noncomputable def bigsk (A : Matrix ι ι ℝ) : Matrix (P2 (P2 ι)) (P2 (P2 ι)) ℝ :=
    fromBlocks ((1/8 : ℝ) • rot ι) (coupl ι) (-coupl ι) (subsk A)
lemma rot_sq : rot ι * rot ι = (-1 : Matrix (P2 ι) (P2 ι) ℝ) := by
  rw [rot, fromBlocks_multiply, ← diag_one (ι := ι), fromBlocks_neg]
  simp
lemma rot_t : (rot ι).transpose = -rot ι := by
  simp [rot, fromBlocks_transpose, fromBlocks_neg]
lemma rot_norm [Nonempty ι] : ‖rot ι‖ ≤ 1 := by
  have h := norm_gram (rot ι)
  rw [rot_t, neg_mul, rot_sq, neg_neg, norm_one] at h
  nlinarith [norm_nonneg (rot ι)]
lemma bigsk_t (A : Matrix ι ι ℝ) (hA : A.transpose = -A) : (bigsk A).transpose = -bigsk A := by
  have hd : (D0 A).transpose = -D0 A := by simp [D0, fromBlocks_transpose, fromBlocks_neg, hA]
  simp [bigsk, subsk, coupl, fromBlocks_transpose, fromBlocks_neg, rot_t, hd, transpose_smul, smul_neg, add_comm]
lemma bigsk_norm [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ‖A‖ ≤ 1/8) : ‖bigsk A‖ ≤ 1/2 := by
  have hd : ‖D0 A‖ ≤ 1/8 := norm_blocks_diag _ _ (by norm_num) hA (by simp)
  have hs : ‖subsk A‖ ≤ 1/4 := by
    unfold subsk
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    norm_num
    nlinarith [rot_norm (ι := ι)]
  have ht : ‖(1/8 : ℝ) • rot ι‖ ≤ 1/4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/8:ℝ))]
    linarith [rot_norm (ι := ι)]
  have he : bigsk A = fromBlocks ((1/8 : ℝ) • rot ι) 0 0 (subsk A) + (1/8 : ℝ) • rot (P2 ι) := by
    simp [bigsk, rot, coupl, fromBlocks_smul, fromBlocks_add, smul_neg]
  rw [he]
  have h₁ := norm_blocks_diag _ _ (by norm_num) ht hs
  have h₂ := norm_add_le (fromBlocks ((1/8 : ℝ) • rot ι) 0 0 (subsk A)) ((1/8 : ℝ) • rot (P2 ι))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/8:ℝ))] at h₂
  linarith [rot_norm (ι := P2 ι)]
lemma linrot_mul (a b c d : ℝ) :
    (a • (1 : Matrix (P2 ι) (P2 ι) ℝ) + b • rot ι) * (c • (1 : Matrix (P2 ι) (P2 ι) ℝ) + d • rot ι) =
        (a*c-b*d) • (1 : Matrix (P2 ι) (P2 ι) ℝ) + (a*d+b*c) • rot ι := by
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, rot_sq, smul_neg]
  module
lemma rinv_spec : rinv ι * lead ι = 1 ∧ lead ι * rinv ι = 1 := by
  have h : lead ι = (1 : ℝ) • (1 : Matrix (P2 ι) (P2 ι) ℝ) + (1/8 : ℝ) • rot ι := by simp [lead]
  rw [h, rinv, linrot_mul, linrot_mul]
  norm_num
lemma schur (A : Matrix ι ι ℝ) :
    (1+subsk A) + coupl ι * rinv ι * coupl ι =
      fromBlocks ((66/65 : ℝ) • (1+A)) 0 0 ((66/65 : ℝ) • (1 : Matrix ι ι ℝ)) := by
  have h : (1 : Matrix (P2 ι) (P2 ι) ℝ)+D0 A = fromBlocks (1+A) 0 0 1 := by
    rw [← diag_one (ι := ι), D0, fromBlocks_add]
    simp
  have hh : (66/65 : ℝ) • fromBlocks (1+A) 0 0 1 =
      fromBlocks ((66/65 : ℝ) • (1+A)) 0 0 ((66/65 : ℝ) • (1 : Matrix ι ι ℝ)) := by simp [fromBlocks_smul]
  rw [← hh, ← h]
  simp only [subsk, coupl, rinv, smul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  module
lemma rhs : (1-coupl ι * rinv ι * rinv ι * coupl ι).toBlocks₁₂ =
    (16/4225 : ℝ) • (1 : Matrix ι ι ℝ) := by
  have h : (1-coupl ι * rinv ι * rinv ι * coupl ι) =
      (4162/4225 : ℝ) • (1 : Matrix (P2 ι) (P2 ι) ℝ) + (16/4225 : ℝ) • rot ι := by
    rw [mul_assoc (coupl ι), rinv, linrot_mul]
    simp only [coupl, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul, smul_add]
    module
  rw [h, rot, ← diag_one (ι := ι), fromBlocks_smul, fromBlocks_smul, fromBlocks_add, toBlocks_fromBlocks₁₂]
  simp
lemma bigM (A : Matrix ι ι ℝ) : (1 : Matrix (P2 (P2 ι)) (P2 (P2 ι)) ℝ) + bigsk A =
    fromBlocks (lead ι) (coupl ι) (-coupl ι) (1+subsk A) := by
  rw [← diag_one (ι := P2 ι), bigsk, fromBlocks_add]
  simp [lead]
lemma core (T B D R : Matrix ι ι ℝ) (hR : R*T=1) (hR' : T*R=1)
    (L U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hL : L.toBlocks₁₂=0) (hU : U.toBlocks₂₁=0)
    (h : L * fromBlocks T B (-B) D + fromBlocks T B (-B) D * U = 1) :
    L.toBlocks₂₂ * (D+B*R*B) + (D+B*R*B) * U.toBlocks₂₂ = 1-B*R*R*B := by
  let L₁ := L.toBlocks₁₁
  let L₂ := L.toBlocks₂₁
  let L₃ := L.toBlocks₂₂
  let U₁ := U.toBlocks₁₁
  let U₂ := U.toBlocks₁₂
  let U₃ := U.toBlocks₂₂
  have hLL : L = fromBlocks L₁ 0 L₂ L₃ := by conv_lhs => rw [← fromBlocks_toBlocks L, hL]
  have hUU : U = fromBlocks U₁ U₂ 0 U₃ := by conv_lhs => rw [← fromBlocks_toBlocks U, hU]
  rw [hLL, hUU, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← diag_one (ι := ι)] at h
  have h₁ := congrArg toBlocks₁₁ h
  have h₂ := congrArg toBlocks₁₂ h
  have h₃ := congrArg toBlocks₂₁ h
  have h₄ := congrArg toBlocks₂₂ h
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    zero_mul, mul_zero, add_zero, neg_zero, mul_neg, neg_mul] at h₁ h₂ h₃ h₄
  have h₅ : U₁ * R + R * L₁ = R * R := by
    have hh := congrArg (fun X => R * X * R) h₁
    simp only [mul_add, add_mul, mul_one] at hh
    calc
      _ = R * (T * U₁) * R + R * (L₁ * T) * R := by simp only [← mul_assoc, hR, one_mul]; rw [mul_assoc (R*L₁), hR', mul_one]
      _ = _ := by rw [add_comm, hh]
  have h₆ : U₂ = -(R * (L₁ * B + B * U₃)) := by
    have he : T * U₂ = -(L₁ * B + B * U₃) := by linear_combination (norm := noncomm_ring) h₂
    have hh := congrArg (fun X => R * X) he
    simpa only [← mul_assoc, hR, one_mul, mul_neg] using hh
  have h₇ : L₂ = (L₃ * B + B * U₁) * R := by
    have he : L₂ * T = L₃ * B + B * U₁ := by linear_combination (norm := noncomm_ring) h₃
    have hh := congrArg (fun X => X * R) he
    simpa only [mul_assoc, hR', mul_one] using hh
  rw [h₆, h₇] at h₄
  have he : B*U₁*R*B + B*R*L₁*B = B*R*R*B := by
    have hh := congrArg (fun X => B*X*B) h₅
    simpa only [mul_add, add_mul, mul_assoc] using hh
  change L₃ * (D+B*R*B) + (D+B*R*B)*U₃ = _
  linear_combination (norm := noncomm_ring) h₄ - he
lemma extract (S : Matrix ι ι ℝ) (l c : ℝ) (L U E : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (h : L * fromBlocks (l • S) 0 0 (l • (1 : Matrix ι ι ℝ)) +
          fromBlocks (l • S) 0 0 (l • (1 : Matrix ι ι ℝ)) * U = E)
    (he : E.toBlocks₁₂ = c • (1 : Matrix ι ι ℝ)) (hc : c ≠ 0) :
    (l/c) • L.toBlocks₁₂ + S * ((l/c) • U.toBlocks₁₂) = 1 := by
  have hL := fromBlocks_toBlocks L
  have hU := fromBlocks_toBlocks U
  rw [← hL, ← hU, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add] at h
  have hh := congrArg toBlocks₁₂ h
  simp only [toBlocks_fromBlocks₁₂, he, zero_mul, mul_zero, zero_add, add_zero, mul_smul_comm, mul_one,
    smul_mul_assoc] at hh
  rw [← smul_add] at hh
  rw [mul_smul_comm, ← smul_add]
  have hh' := congrArg (fun X : Matrix ι ι ℝ => c⁻¹ • X) hh
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, div_eq_mul_inv, mul_comm (c⁻¹) l] using hh'

set_option maxHeartbeats 800000 in
lemma extract_bound (k : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/16) (hk : 4*a^2*(k:ℝ) ≤ 1/64)
    (B : ℝ)
    (h : ∀ A L U : Matrix (Fin (2^k*2+2^k*2)) (Fin (2^k*2+2^k*2)) ℝ,
      A.transpose = -A → ‖A‖ < 1 →
        (∀ i j, i ≤ j → L i j = 0) → U.IsUpperTriangular → L*(1+A)+(1+A)*U=1 → ‖L‖+‖U‖ ≤ B) :
    (1+a/8)^k / 2 ≤ 600 * B := by
  let e := ord (2^k)
  let Z := bigsk (bad a k)
  let A := Z.submatrix e.symm e.symm
  have hn : ‖A‖ ≤ 1/2 := by
    rw [show A = Z.submatrix e.symm e.symm from rfl, norm_sub_equiv]
    exact bigsk_norm _ (norm_bad a ha k hk)
  have ht : A.transpose = -A := by
    dsimp only [A,Z]
    rw [transpose_submatrix, bigsk_t _ (bad_skew a k)]
    rfl
  rcases fe A hn with ⟨L,U,hL,hU,heq⟩
  have hLU := h A L U ht (hn.trans_lt (by norm_num)) hL hU heq
  let L' := L.submatrix e e
  let U' := U.submatrix e e
  have h1 : (1+A).submatrix e e = 1+Z := by
    rw [sub_add, sub_one]
    simp only [A, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hh := congrArg (fun M : Matrix _ _ ℝ => M.submatrix e e) heq
  have hEq : L' * (1+Z) + (1+Z)*U' = 1 := by
    simpa only [sub_add, sub_mul, sub_one, h1] using hh
  have hL0 : L'.toBlocks₁₂ = 0 := by
    ext i j
    exact hL _ _ (ord_l_lt_r _ i j).le
  have hU0 : U'.toBlocks₂₁ = 0 := by
    ext i j
    exact hU (ord_l_lt_r _ j i)
  rw [show 1+Z = _ from bigM (bad a k)] at hEq
  have hCore := core _ _ _ _ (rinv_spec (ι := IX k)).1 (rinv_spec (ι := IX k)).2 L' U' hL0 hU0 hEq
  rw [schur] at hCore
  let r : ℝ := (66/65)/(16/4225)
  let X := r • (L'.toBlocks₂₂).toBlocks₁₂
  let Y := r • (U'.toBlocks₂₂).toBlocks₁₂
  have hxy : X + Sys a k 0 * Y = 1 := by
    simpa only [Sys, zero_smul, add_zero] using
      extract (1+bad a k) (66/65) (16/4225) _ _ _ hCore (rhs (ι := IX k)) (by norm_num)
  have hx (i j : IX k) (hij : i ≤ j) : X i j = 0 := by
    change r * L (e (.inr (.inl i))) (e (.inr (.inr j))) = 0
    rw [hL _ _ ((ord_inner _ i j).2 hij), mul_zero]
  have hy : Y.IsUpperTriangular := by
    intro i j hij
    change r * U (e (.inr (.inl i))) (e (.inr (.inr j))) = 0
    rw [hU (lt_of_not_ge (fun hj => (not_le_of_gt hij) ((ord_inner _ i j).1 hj))), mul_zero]
  have hg := grow a ha ha' k hk 0 le_rfl (by positivity) X Y hx hy hxy
  have hnorm : ‖(U'.toBlocks₂₂).toBlocks₁₂‖ ≤ B := by
    have he := (norm_block12 U'.toBlocks₂₂).trans (norm_block22 U')
    rw [show U' = U.submatrix e e from rfl, norm_sub_equiv] at he
    exact he.trans (by linarith [norm_nonneg L])
  calc
    _ ≤ avg Y := hg
    _ ≤ ‖Y‖ := (le_abs_self _).trans (avg_norm Y)
    _ ≤ 600 * B := by
      rw [show Y = r • (U'.toBlocks₂₂).toBlocks₁₂ from rfl, norm_smul, Real.norm_eq_abs]
      dsimp [r]
      norm_num
      nlinarith [norm_nonneg ((U'.toBlocks₂₂).toBlocks₁₂)]

lemma bern (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1:ℝ) + (n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by positivity), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
lemma arithEnd (C : ℝ) (hC : 0 < C)
    (h : ∀ (k : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1/16 → 4*a^2*(k:ℝ) ≤ 1/64 →
      (1+a/8)^k / 2 ≤ (600 * C) * Real.log (↑(2^k*2+2^k*2 : ℕ))) : False := by
  rcases exists_nat_gt (7200 * C * 256^4 + 1) with ⟨m,hm⟩
  have hm₁ : (1 : ℝ) ≤ m := by
    have hh : 0 < 7200 * C * 256^4 := by positivity
    linarith
  let k := 4 * m^2
  let a : ℝ := 1 / (32 * m)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h₁ : a ≤ 1/16 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 4*a^2*(k:ℝ) ≤ 1/64 := by
    dsimp [a,k]
    push_cast
    field_simp <;> ring_nf <;> nlinarith
  have hh := h k a ha h₁ h₂
  have hl : Real.log (↑(2^k*2+2^k*2 : ℕ)) ≤ (k:ℝ)+2 := by
    push_cast
    rw [show (2:ℝ)^k*2+2^k*2 = 2^(k+2) by ring, Real.log_pow]
    push_cast
    have ht : Real.log 2 ≤ 1 := by
      have ht' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)+2 by positivity)
  have hbig : (m / 256 : ℝ)^4 ≤ (1+a/8)^k := by
    rw [show k = m^2 * 4 by dsimp [k]; omega, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hb := bern (a/8) (by positivity) (m^2)
    have he : ((m^2 : ℕ) : ℝ) * (a/8) = m/256 := by
      push_cast
      dsimp [a]
      field_simp <;> ring
    linarith
  have hupper := hh.trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 600*C))
  have hku : (k:ℝ)+2 ≤ 6 * (m:ℝ)^2 := by
    dsimp [k]; push_cast; nlinarith
  have hfinal := (div_le_div_of_nonneg_right hbig (by norm_num : (0:ℝ) ≤ 2)).trans
    (hupper.trans (mul_le_mul_of_nonneg_left hku (by positivity)))
  have hp : ((m:ℝ)^2) * (7200 * C * 256^4) < (m:ℝ)^2 * (m:ℝ)^2 := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    nlinarith only [hm, mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sub_nonneg.mpr hm₁)]
  nlinarith only [hfinal,hp]
end OMA.M387

open OMA.M387

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387302.main) := by
  rintro ⟨C, h⟩
  have hC : 0 < C := by
    have hh := h 2 le_rfl 0 0 1 (by simp) (by simp [OMA.S_mo_387302.specNorm])
      (by simp) (by intro i j hij; exact Matrix.one_apply_ne (ne_of_gt hij)) (by simp)
    simp only [OMA.S_mo_387302.specNorm, Matrix.l2_opNorm_toEuclideanCLM, norm_zero, norm_one,
      zero_add, Nat.cast_ofNat] at hh
    exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hh) (Real.log_nonneg (by norm_num))
  apply arithEnd C hC
  intro k a ha ha' hk
  let n := 2^k*2+2^k*2
  have hn : 2 ≤ n := by
    have hp : 0 < (2:ℕ)^k := by positivity
    dsimp [n]
    omega
  rw [mul_assoc]
  apply extract_bound k a ha ha' hk
  intro A L U ht hnA hL hU heq
  simpa only [OMA.S_mo_387302.specNorm, Matrix.l2_opNorm_toEuclideanCLM] using
    h n hn A L U ht (by simpa only [OMA.S_mo_387302.specNorm, Matrix.l2_opNorm_toEuclideanCLM] using hnA)
      hL (fun i j hij => hU hij) heq
