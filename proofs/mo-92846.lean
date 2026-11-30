import OMAStatements.S_mo_92846
import Mathlib

/-!
Proof for MathOverflow 92846 (normal form of real skew-symmetric matrices).

Induction on the dimension, for skew maps `T` of a finite-dimensional real inner product space.
If `T ≠ 0`, the symmetric map `T ∘ T` has an eigenvector `e` with nonzero eigenvalue `-μ^2`;
with `f = T e / μ`, `T e = μ f` and `T f = -μ e`, and the orthogonal complement of `span {e, f}`
is `T`-invariant, so the induction hypothesis applies there. For the matrix, the rows of `O` are
the resulting orthonormal vectors; if `det O = -1`, the first row is negated, which only changes
the sign of the first block.
-/

open OMA.S_mo_92846

open Module

/-- A nonzero skew map has orthonormal `e`, `f` and `μ` with `T e = μ f`, `T f = -μ e`. -/
private theorem exists_pair (n : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : finrank ℝ E = n) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, inner ℝ (T x) y = - inner ℝ x (T y)) (h0 : T ≠ 0) :
    ∃ e f : E, ∃ μ : ℝ, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧ T e = μ • f ∧ T f = -μ • e := by
  have hS : (T ∘ₗ T).IsSymmetric := by
    intro x y
    simp only [LinearMap.comp_apply]
    rw [hT, hT x (T y), neg_neg]
  set v := hS.eigenvectorBasis hn
  have hv : ∀ i, (T ∘ₗ T) (v i) = (hS.eigenvalues hn i : ℝ) • v i := fun i => by
    have := hS.apply_eigenvectorBasis hn i
    rw [RCLike.ofReal_real_eq_id, id] at this
    exact this
  obtain ⟨i, hi⟩ : ∃ i, hS.eigenvalues hn i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h0
    have hTT : T ∘ₗ T = 0 := v.toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis, hv, hall, zero_smul, LinearMap.zero_apply]
    ext x
    have : inner ℝ (T x) (T x) = 0 := by
      rw [hT, ← LinearMap.comp_apply, hTT, LinearMap.zero_apply, inner_zero_right, neg_zero]
    simpa using this
  set e := v i
  set l := hS.eigenvalues hn i
  have he : ‖e‖ = 1 := v.orthonormal.1 i
  have hTe : inner ℝ (T e) (T e) = -l := by
    rw [hT, ← LinearMap.comp_apply, hv, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have hμ : ‖T e‖ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq, h] at hTe
    apply hi; linarith
  set μ := ‖T e‖
  refine ⟨e, μ⁻¹ • T e, μ, he, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hμ]
  · rw [inner_smul_right]
    have : inner ℝ e (T e) = 0 := by
      have h1 := hT e e
      rw [real_inner_comm] at h1
      linarith
    rw [this, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
  · rw [map_smul, ← LinearMap.comp_apply, hv, smul_smul]
    congr 1
    have : μ ^ 2 = -l := by rw [← hTe, real_inner_self_eq_norm_sq]
    field_simp
    linarith

private theorem sbd_shift (m : ℕ) (a' : ℕ → ℝ) (x : ℝ) (k l : Fin m) :
    skewBlockDiagonal (m + 2) (fun t => if t = 0 then x else a' (t - 1)) k.succ.succ l.succ.succ =
      skewBlockDiagonal m a' k l := by
  simp only [skewBlockDiagonal, Matrix.of_apply, Fin.val_succ, Nat.even_iff]
  split_ifs <;> first
    | (exfalso; omega)
    | rfl
    | (congr 1; omega)
    | (congr 2; omega)

private theorem sbd_small (m : ℕ) (a : ℕ → ℝ) (k : Fin m) :
    skewBlockDiagonal (m + 2) a 0 0 = 0 ∧ skewBlockDiagonal (m + 2) a 0 1 = a 0 ∧
    skewBlockDiagonal (m + 2) a 1 0 = -a 0 ∧ skewBlockDiagonal (m + 2) a 1 1 = 0 ∧
    skewBlockDiagonal (m + 2) a 0 k.succ.succ = 0 ∧ skewBlockDiagonal (m + 2) a 1 k.succ.succ = 0 ∧
    skewBlockDiagonal (m + 2) a k.succ.succ 0 = 0 ∧ skewBlockDiagonal (m + 2) a k.succ.succ 1 = 0 := by
  simp only [skewBlockDiagonal, Matrix.of_apply, Fin.val_succ, Fin.val_zero, Fin.val_one,
    Nat.even_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first
    | (exfalso; omega)
    | rfl
    | (exfalso; simp_all)
    | simp_all

private theorem skew_normal : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], finrank ℝ E = n → ∀ T : E →ₗ[ℝ] E,
    (∀ x y, inner ℝ (T x) y = - inner ℝ x (T y)) →
    ∃ v : Fin n → E, Orthonormal ℝ v ∧ ∃ a : ℕ → ℝ, ∀ i j,
      inner ℝ (v i) (T (v j)) = skewBlockDiagonal n a i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hn T hT
  by_cases h0 : T = 0
  · refine ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hn), OrthonormalBasis.orthonormal _, 0, ?_⟩
    intro i j
    subst h0
    simp [skewBlockDiagonal]
  obtain ⟨e, f, μ, he, hf, hef, hTe, hTf⟩ := exists_pair n hn T hT h0
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm]; exact hef
  have hon : Orthonormal ℝ ![e, f] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [real_inner_self_eq_norm_sq, he, hf, hef, hfe]
  set W := (Submodule.span ℝ (Set.range ![e, f]))ᗮ
  have memW : ∀ x : E, x ∈ W ↔ inner ℝ e x = 0 ∧ inner ℝ f x = 0 := by
    intro x
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      exact ⟨h e (Submodule.subset_span ⟨0, rfl⟩), h f (Submodule.subset_span ⟨1, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
      simp [Fin.sum_univ_two, inner_add_left, inner_smul_left, h1, h2]
  have hinv : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    rw [memW] at hx ⊢
    constructor
    · have := hT e x
      rw [hTe, inner_smul_left, hx.2] at this
      simpa using this.symm
    · have := hT f x
      rw [hTf, inner_smul_left, hx.1] at this
      simpa using this.symm
  have hrank : finrank ℝ W + 2 = n := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![e, f]))
    have h2 := finrank_span_eq_card hon.linearIndependent
    rw [Fintype.card_fin] at h2
    rw [← hn, ← h1, h2, add_comm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨finrank ℝ W, hrank.symm⟩
  set T' : W →ₗ[ℝ] W := T.restrict hinv
  have hT' : ∀ x y : W, inner ℝ (T' x) y = - inner ℝ x (T' y) := by
    intro x y
    simp only [T', Submodule.coe_inner, LinearMap.coe_restrict_apply]
    exact hT x y
  obtain ⟨c, hc, a', hca⟩ := ih m (by omega) W (by omega) T' hT'
  have hcW : ∀ k, inner ℝ e (c k : E) = 0 ∧ inner ℝ f (c k : E) = 0 := fun k => (memW _).1 (c k).2
  have hc1 : ∀ k, inner ℝ e (c k : E) = 0 := fun k => (hcW k).1
  have hc2 : ∀ k, inner ℝ f (c k : E) = 0 := fun k => (hcW k).2
  have hc3 : ∀ k, inner ℝ (c k : E) e = 0 := fun k => by rw [real_inner_comm]; exact (hcW k).1
  have hc4 : ∀ k, inner ℝ (c k : E) f = 0 := fun k => by rw [real_inner_comm]; exact (hcW k).2
  have hTcW : ∀ k, inner ℝ e (T (c k : E)) = 0 ∧ inner ℝ f (T (c k : E)) = 0 :=
    fun k => (memW _).1 (hinv _ (c k).2)
  have hcc : ∀ k l, inner ℝ (c k : E) (c l : E) = if k = l then 1 else 0 := by
    intro k l
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 hc k l
  have hcTc : ∀ k l, inner ℝ (c k : E) (T (c l : E)) = skewBlockDiagonal m a' k l := by
    intro k l
    rw [← hca k l, Submodule.coe_inner]
    rfl
  have h0ne : ∀ k : Fin m, (0 : Fin (m + 2)) ≠ k.succ.succ := fun k => (Fin.succ_ne_zero _).symm
  have h1ne : ∀ k : Fin m, (1 : Fin (m + 2)) ≠ k.succ.succ := fun k h => by
    have := congrArg Fin.val h
    simp [Fin.val_one] at this
  have h1ne' : ∀ k : Fin m, k.succ.succ ≠ (1 : Fin (m + 2)) := fun k h => h1ne k h.symm
  let v : Fin (m + 2) → E := Fin.cons e (Fin.cons f (fun k => (c k : E)))
  refine ⟨v, ?_, fun t => if t = 0 then -μ else a' (t - 1), ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [v, real_inner_self_eq_norm_sq, he, hf, hef, hfe, hc1, hc2, hc3, hc4, hcc, h0ne, h1ne,
        h1ne']
  · intro i j
    set aa : ℕ → ℝ := fun t => if t = 0 then -μ else a' (t - 1)
    have s1 : ∀ k : Fin m, skewBlockDiagonal (m + 2) aa 0 k.succ.succ = 0 :=
      fun k => (sbd_small m aa k).2.2.2.2.1
    have s2 : ∀ k : Fin m, skewBlockDiagonal (m + 2) aa 1 k.succ.succ = 0 :=
      fun k => (sbd_small m aa k).2.2.2.2.2.1
    have s3 : ∀ k : Fin m, skewBlockDiagonal (m + 2) aa k.succ.succ 0 = 0 :=
      fun k => (sbd_small m aa k).2.2.2.2.2.2.1
    have s4 : ∀ k : Fin m, skewBlockDiagonal (m + 2) aa k.succ.succ 1 = 0 :=
      fun k => (sbd_small m aa k).2.2.2.2.2.2.2
    have t00 : skewBlockDiagonal (m + 2) aa 0 0 = 0 := by
      simp [skewBlockDiagonal]
    have t01 : skewBlockDiagonal (m + 2) aa 0 1 = -μ := by
      simp [skewBlockDiagonal, aa, Fin.val_one]
    have t10 : skewBlockDiagonal (m + 2) aa 1 0 = μ := by
      simp [skewBlockDiagonal, aa, Fin.val_one]
    have t11 : skewBlockDiagonal (m + 2) aa 1 1 = 0 := by
      simp [skewBlockDiagonal, Fin.val_one]
    have hv1 : (Fin.cons e (Fin.cons f fun k => (c k : E)) : Fin (m + 2) → E) 1 = f := rfl
    have hs : ∀ k l : Fin m, skewBlockDiagonal (m + 2) aa k.succ.succ l.succ.succ =
        skewBlockDiagonal m a' k l := fun k l => sbd_shift m a' (-μ) k l
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp only [v, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, hv1, s1, s2, s3, s4, t00, t01,
        t10, t11, hs, hcTc, hTe, hTf, inner_smul_right, hef, hfe, real_inner_self_eq_norm_sq, he,
        hf, hc3, hc4, (hTcW _).1, (hTcW _).2] <;> ring

private theorem sbd_flip (n : ℕ) (a : ℕ → ℝ) (i j : Fin n) :
    (if (i : ℕ) = 0 then (-1 : ℝ) else 1) * skewBlockDiagonal n a i j *
        (if (j : ℕ) = 0 then (-1 : ℝ) else 1) =
      skewBlockDiagonal n (fun t => if t = 0 then -a 0 else a t) i j := by
  simp only [skewBlockDiagonal, Matrix.of_apply, Nat.even_iff]
  split_ifs <;> first
    | (exfalso; omega)
    | (rw [show (i : ℕ) / 2 = 0 by omega]; ring)
    | (rw [show (j : ℕ) / 2 = 0 by omega]; ring)
    | ring

open Matrix in
private theorem final (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
      O * A * O.transpose = skewBlockDiagonal n a := by
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin A
  have hTx : ∀ x, WithLp.ofLp (T x) = A *ᵥ WithLp.ofLp x := fun x => rfl
  have hT : ∀ x y, inner ℝ (T x) y = - inner ℝ x (T y) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hTx,
      hTx]
    simp only [star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  obtain ⟨v, hv, a, hva⟩ := skew_normal n (EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin T hT
  set O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => WithLp.ofLp (v i) j
  have hinner : ∀ i j, inner ℝ (v i) (v j) = ∑ k, O i k * O j k := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [O, dotProduct, mul_comm]
  have hOO : O * O.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [← hinner, orthonormal_iff_ite.1 hv, Matrix.one_apply]
  have hOAO : O * A * O.transpose = skewBlockDiagonal n a := by
    ext i j
    rw [← hva, EuclideanSpace.inner_eq_star_dotProduct, hTx]
    simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      O, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hdet : O.det * O.det = 1 := by
    have := congrArg Matrix.det hOO
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.1 hdet with h1 | h1
  · exact ⟨O, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 hOO, h1⟩, a, hOAO⟩
  · -- flip the sign of the first row
    set d : Fin n → ℝ := fun i => if (i : ℕ) = 0 then -1 else 1
    have hdd : ∀ i, d i * d i = 1 := fun i => by simp only [d]; split_ifs <;> norm_num
    refine ⟨Matrix.diagonal d * O, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩,
      fun t => if t = 0 then -a 0 else a t, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.mul_assoc, ← Matrix.mul_assoc O, hOO, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      ext i j
      simp [Matrix.diagonal_apply, hdd, Matrix.one_apply]
    · rw [Matrix.det_mul, h1, Matrix.det_diagonal]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
        rcases n with _ | k
        · norm_num at h1
        · exact ⟨k, rfl⟩
      rw [Fin.prod_univ_succ]
      simp [d]
    · rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
        show Matrix.diagonal d * O * A * (O.transpose * Matrix.diagonal d) =
          Matrix.diagonal d * (O * A * O.transpose) * Matrix.diagonal d by
            simp only [Matrix.mul_assoc], hOAO]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact sbd_flip n a i j

theorem OMA.solution : type_of% @OMA.S_mo_92846.main := fun n A hA => final n A hA
