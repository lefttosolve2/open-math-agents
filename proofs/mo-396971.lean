import OMAStatements.S_mo_396971

/-!
# Proof of `mo-396971`: Spectral variation bound `C(n) = √(n(n+1)/2)` for normal matrices

Let `C n = √(n (n + 1) / 2)`. Then `C 1 = 1` and `C n < n` for `n > 1`.
Given normal `A` and arbitrary `B` in `Matrix (Fin n) (Fin n) ℂ`:
1. Schur triangularization gives a unitary `V` with `T = Vᴴ * B * V` upper triangular, whose
   diagonal `d_B` is a permutation of `b`. Set `M = Vᴴ * A * V` (still normal) and
   `F = Vᴴ * (A - B) * V = M - T` (with `‖F‖ = ‖A - B‖`).
2. Since `M * Mᴴ = Mᴴ * M`, equating the top-left `k × k` traces of `M * Mᴴ` and `Mᴴ * M` and
   summing over `k = 0, ..., n - 1` yields
     `∑_{i < j} (j - i) ‖M i j‖² = ∑_{i > j} (i - j) ‖M i j‖²`.
   - When `M` is upper triangular, this implies `M` is diagonal; combined with Schur
     triangularization, any normal matrix `M` is unitarily diagonalizable `M = W * diag(d_A) * Wᴴ`
     where `d_A` is a permutation of `a`.
   - For `M = T + F`, `M i j = F i j` for `i > j` and `M i i - d_B i = F i i`, so
       `‖M - diag(d_B)‖_F² ≤ ∑_i ‖F i i‖² + ∑_{i > j} (i - j + 1) ‖F i j‖²`
       `≤ ∑_j (n - j) ∑_i ‖F i j‖² ≤ (n (n + 1) / 2) ‖F‖² = (C n * ‖A - B‖)²`.
3. By unitary invariance of the Frobenius norm,
     `∑_i ∑_j ‖d_A i - d_B j‖² ‖Wᴴ i j‖² = ‖M - diag(d_B)‖_F² ≤ (C n * ‖A - B‖)²`,
   where `P i j = ‖Wᴴ i j‖²` is doubly stochastic.
4. Hall's marriage theorem applied to the bipartite graph `‖d_A i - d_B j‖ ≤ C n * ‖A - B‖`
   produces a permutation `τ` matching `d_A` to `d_B` within `C n * ‖A - B‖`, hence a
   permutation `σ` matching `a` to `b` within `C n * ‖A - B‖`.
-/

namespace OMA.Mo396971Proof

open scoped BigOperators Matrix Matrix.Norms.L2Operator

private noncomputable def Cfun (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) / 2)

private lemma Cfun_one : Cfun 1 = 1 := by
  unfold Cfun; norm_num

private lemma Cfun_lt {n : ℕ} (hn : 1 < n) : Cfun n < (n : ℝ) := by
  unfold Cfun
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

private lemma Cfun_sq (n : ℕ) : Cfun n ^ 2 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  unfold Cfun
  exact Real.sq_sqrt (by positivity)

private lemma re_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma re_star_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_mul_star]

private lemma sum_tri_eq (n : ℕ) :
    (∑ j : Fin n, ((n : ℝ) - (j : ℕ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hnat : 2 * ∑ j : Fin n, (n - (j : ℕ)) = n * (n + 1) := by
    have h1 : (∑ j : Fin n, (n - (j : ℕ))) = ∑ k ∈ Finset.range n, (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => n - k)]
      rw [← Finset.sum_range_reflect (fun k => k + 1) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      omega
    rw [h1]
    clear h1
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, mul_add, ihm]
      ring
  have hcast : ∑ j : Fin n, ((n : ℝ) - (j : ℕ)) = ((∑ j : Fin n, (n - (j : ℕ)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (le_of_lt j.isLt)]
  rw [hcast]
  have hnat' : (2 : ℝ) * ((∑ j : Fin n, (n - (j : ℕ)) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

/-- Schur triangularization on any finite-dimensional complex inner product space:
there is an orthonormal basis in which `T` is upper triangular. -/
private lemma exists_orthonormalBasis_upperTriangular :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n →
      ∀ (T : E →ₗ[ℂ] E),
        ∃ v : OrthonormalBasis (Fin n) ℂ E,
          ∀ i j : Fin n, j < i → inner ℂ (v i) (T (v j)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ hfin T
    haveI : Subsingleton E := Module.finrank_zero_iff.mp hfin
    refine ⟨OrthonormalBasis.mk (v := fun i : Fin 0 => Fin.elim0 i) ?_ ?_, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro x _
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]; exact Submodule.zero_mem _
  | succ n ih =>
    intro E _ _ _ hfin T
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨u0, hu0_mem, hu0_ne⟩ := hμ.exists_hasEigenvector
    have hu0_eq : T u0 = μ • u0 := by
      have := (Module.End.mem_eigenspace_iff).mp hu0_mem
      exact this
    have hu0_norm_pos : (0 : ℝ) < ‖u0‖ := norm_pos_iff.mpr hu0_ne
    let u : E := ((‖u0‖ : ℂ)⁻¹) • u0
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_norm_pos,
        inv_mul_cancel₀ hu0_norm_pos.ne']
    have hu_eig : T u = μ • u := by
      dsimp only [u]
      rw [map_smul, hu0_eq, smul_comm]
    let L : Submodule ℂ E := Submodule.span ℂ {u}
    let K : Submodule ℂ E := Lᗮ
    haveI : CompleteSpace L := FiniteDimensional.complete ℂ L
    haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
    have hL_dim : Module.finrank ℂ L = 1 := by
      refine finrank_span_singleton ?_
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hK_dim : Module.finrank ℂ K = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      change Module.finrank ℂ ↥Lᗮ = n
      omega
    let S : K →ₗ[ℂ] K :=
      (K.orthogonalProjection : E →ₗ[ℂ] K).comp (T.comp K.subtype)
    obtain ⟨w, hw⟩ := ih hK_dim S
    let bfun : Fin (n + 1) → E := Fin.cons u (fun i => (w i : E))
    have hbfun_orth : Orthonormal ℂ bfun := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bfun, inner_self_eq_norm_sq_to_K, hu_norm]
      · simp only [bfun, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j').symm]
        have hjK : (w j' : E) ∈ K := (w j').2
        have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
        exact (Submodule.mem_orthogonal L _).mp hjK u huL
      · simp only [bfun, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hiK : (w i' : E) ∈ K := (w i').2
        have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
        have h0 := (Submodule.mem_orthogonal L _).mp hiK u huL
        rw [← inner_conj_symm, h0, map_zero]
      · simp only [bfun, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp w.orthonormal) i' j'
    have hbfun_span : ⊤ ≤ Submodule.span ℂ (Set.range bfun) := by
      have hli : LinearIndependent ℂ bfun := hbfun_orth.linearIndependent
      have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ E := by simp [hfin]
      have htop := LinearIndependent.span_eq_top_of_card_eq_finrank hli hcard
      rw [htop]
    refine ⟨OrthonormalBasis.mk hbfun_orth hbfun_span, ?_⟩
    intro i j hji
    simp only [OrthonormalBasis.coe_mk]
    revert hji
    refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun i' => ?_) i <;> intro hji
    · exact absurd hji (lt_irrefl _)
    · simp only [bfun, Fin.cons_zero, Fin.cons_succ, hu_eig, inner_smul_right]
      have hiK : (w i' : E) ∈ K := (w i').2
      have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
      have h0 := (Submodule.mem_orthogonal L _).mp hiK u huL
      rw [← inner_conj_symm, h0, map_zero, mul_zero]
    · exact absurd hji (Fin.not_lt_zero _)
    · simp only [bfun, Fin.cons_succ]
      have hji' : j' < i' := Fin.succ_lt_succ_iff.mp hji
      have hproj : inner ℂ (w i' : E) (T (w j' : E)) = inner ℂ (w i') (S (w j')) := by
        have h0 : inner ℂ (T (w j' : E) - K.starProjection (T (w j' : E))) (w i' : E) = 0 :=
          Submodule.starProjection_inner_eq_zero (K := K) (T (w j' : E)) (w i' : E) (w i').2
        rw [inner_sub_left, sub_eq_zero] at h0
        have h1 : inner ℂ (w i' : E) (T (w j' : E)) =
            inner ℂ (w i' : E) (K.starProjection (T (w j' : E))) := by
          rw [← inner_conj_symm, h0, inner_conj_symm]
        exact h1
      rw [hproj]
      exact hw i' j' hji'

/-- Unitary matrix whose columns are an orthonormal basis of `EuclideanSpace ℂ (Fin n)`. -/
private noncomputable def basisMatrix {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (v j).ofLp i

private lemma basisMatrix_conjTranspose_mul {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    (basisMatrix v)ᴴ * basisMatrix v = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : inner ℂ (v i) (v j) =
      ∑ k : Fin n, star ((v i).ofLp k) * (v j).ofLp k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.inner, mul_comm]
  have horth := (orthonormal_iff_ite.mp v.orthonormal) i j
  simpa [basisMatrix, Matrix.conjTranspose_apply, hinner] using horth

private lemma basisMatrix_mul_conjTranspose {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    basisMatrix v * (basisMatrix v)ᴴ = 1 :=
  mul_eq_one_comm.mp (basisMatrix_conjTranspose_mul v)

private lemma basisMatrix_conj_apply {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ((basisMatrix v)ᴴ * A * basisMatrix v) i j =
      inner ℂ (v i) ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) A (v j)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, basisMatrix, Matrix.mul_apply,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp [Complex.inner, mul_comm, basisMatrix]

private lemma exists_unitary_upperTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ i j : Fin n, j < i → (Vᴴ * A * V) i j = 0 := by
  obtain ⟨v, hv⟩ := exists_orthonormalBasis_upperTriangular n
    (E := EuclideanSpace ℂ (Fin n)) (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n))
    (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) A :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).toLinearMap)
  refine ⟨basisMatrix v, basisMatrix_conjTranspose_mul v, basisMatrix_mul_conjTranspose v,
    fun i j hji => ?_⟩
  rw [basisMatrix_conj_apply]
  exact hv i j hji

private lemma normal_weighted_offDiag_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M * Mᴴ = Mᴴ * M) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i < j then ((j : ℕ) - (i : ℕ) : ℝ) * ‖M i j‖ ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖M i j‖ ^ 2 else 0 := by
  have hrowcol : ∀ i : Fin n, (∑ j : Fin n, ‖M i j‖ ^ 2) = ∑ j : Fin n, ‖M j i‖ ^ 2 := by
    intro i
    have hdiag : (M * Mᴴ) i i = (Mᴴ * M) i i := by rw [hM]
    have hL : ((M * Mᴴ) i i).re = ∑ j : Fin n, ‖M i j‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, re_mul_star]
    have hR : ((Mᴴ * M) i i).re = ∑ j : Fin n, ‖M j i‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, re_star_mul]
    rw [← hL, ← hR, hdiag]
  have hcut : ∀ k : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) := by
    intro k
    have hsum_eq :
        (∑ i : Fin n, if (i : ℕ) < k then ∑ j : Fin n, ‖M i j‖ ^ 2 else 0) =
        (∑ j : Fin n, if (j : ℕ) < k then ∑ i : Fin n, ‖M i j‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact hrowcol i
      · rfl
    have hLsplit :
        (∑ i : Fin n, if (i : ℕ) < k then ∑ j : Fin n, ‖M i j‖ ^ 2 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      by_cases hi : (i : ℕ) < k
      · simp only [if_pos hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < k
        · have hj2 : ¬ k ≤ (j : ℕ) := by omega
          simp [hi, hj, hj2]
        · have hj2 : k ≤ (j : ℕ) := by omega
          simp [hi, hj, hj2]
      · simp [hi]
    have hRsplit :
        (∑ j : Fin n, if (j : ℕ) < k then ∑ i : Fin n, ‖M i j‖ ^ 2 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i j : Fin n) => if (i : ℕ) < k ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0)]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i j : Fin n) => if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      by_cases hj : (j : ℕ) < k
      · simp only [if_pos hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : (i : ℕ) < k
        · have hi2 : ¬ k ≤ (i : ℕ) := by omega
          simp [hj, hi, hi2]
        · have hi2 : k ≤ (i : ℕ) := by omega
          simp [hj, hi, hi2]
      · simp [hj]
    linarith
  have hsum_k :
      (∑ k ∈ Finset.range n,
        ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) =
      (∑ k ∈ Finset.range n,
        ∑ i : Fin n, ∑ j : Fin n, if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) :=
    Finset.sum_congr rfl fun k _ => hcut k
  have hcount : ∀ a b : Fin n,
      (∑ k ∈ Finset.range n, if (a : ℕ) < k ∧ k ≤ (b : ℕ) then (1 : ℝ) else 0) =
      if a < b then ((b : ℕ) - (a : ℕ) : ℝ) else 0 := by
    intro a b
    rw [Finset.sum_boole]
    have hfilt : (Finset.range n).filter (fun k => (a : ℕ) < k ∧ k ≤ (b : ℕ)) =
        Finset.Ioc (a : ℕ) (b : ℕ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_le_of_lt h.2 b.isLt, h⟩
    rw [hfilt, Nat.card_Ioc]
    by_cases hab : a < b
    · rw [if_pos hab]
      have hle : (a : ℕ) ≤ (b : ℕ) := le_of_lt hab
      rw [Nat.cast_sub hle]
    · rw [if_neg hab]
      have hle : (b : ℕ) ≤ (a : ℕ) := not_lt.mp hab
      simp [Nat.sub_eq_zero_of_le hle]
  have hLHS :
      (∑ k ∈ Finset.range n,
        ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ((j : ℕ) - (i : ℕ) : ℝ) * ‖M i j‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac :
        (∑ k ∈ Finset.range n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) =
        (∑ k ∈ Finset.range n, if (i : ℕ) < k ∧ k ≤ (j : ℕ) then (1 : ℝ) else 0) * ‖M i j‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hfac, hcount i j]
    split_ifs <;> ring
  have hRHS :
      (∑ k ∈ Finset.range n,
        ∑ i : Fin n, ∑ j : Fin n, if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖M i j‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac :
        (∑ k ∈ Finset.range n, if k ≤ (i : ℕ) ∧ (j : ℕ) < k then ‖M i j‖ ^ 2 else 0) =
        (∑ k ∈ Finset.range n, if (j : ℕ) < k ∧ k ≤ (i : ℕ) then (1 : ℝ) else 0) * ‖M i j‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k ≤ (i : ℕ) ∧ (j : ℕ) < k
      · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, one_mul]
      · have h2 : ¬ ((j : ℕ) < k ∧ k ≤ (i : ℕ)) := fun h => h1 ⟨h.2, h.1⟩
        rw [if_neg h1, if_neg h2, zero_mul]
    rw [hfac, hcount j i]
    split_ifs <;> ring
  linarith

private lemma exists_unitary_diagonal_of_normal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M * Mᴴ = Mᴴ * M) :
    ∃ (W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ M = W * Matrix.diagonal d * Wᴴ := by
  obtain ⟨W, hW1, hW2, htri⟩ := exists_unitary_upperTriangular M
  let D := Wᴴ * M * W
  have hD_norm : D * Dᴴ = Dᴴ * D := by
    have hD_adj : Dᴴ = Wᴴ * Mᴴ * W := by
      simp [D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc D * Dᴴ = Wᴴ * M * (W * Wᴴ) * Mᴴ * W := by simp [D, hD_adj, Matrix.mul_assoc]
      _ = Wᴴ * (M * Mᴴ) * W := by rw [hW2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Wᴴ * (Mᴴ * M) * W := by rw [hM]
      _ = Wᴴ * Mᴴ * (W * Wᴴ) * M * W := by rw [hW2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Dᴴ * D := by simp [D, hD_adj, Matrix.mul_assoc]
  have hwt := normal_weighted_offDiag_eq hD_norm
  have hR0 : (∑ i : Fin n, ∑ j : Fin n,
      if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖D i j‖ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hji
    · simp [D, htri i j hji]
    · rfl
  rw [hR0] at hwt
  have hupper0 : ∀ i j : Fin n, i < j → D i j = 0 := by
    intro i j hij
    have hnn : ∀ a : Fin n, 0 ≤ ∑ b : Fin n,
        if a < b then ((b : ℕ) - (a : ℕ) : ℝ) * ‖D a b‖ ^ 2 else 0 := fun a =>
      Finset.sum_nonneg fun b _ => by
        split_ifs with hab
        · have : (a : ℕ) ≤ (b : ℕ) := le_of_lt hab
          have : (0 : ℝ) ≤ (b : ℕ) - (a : ℕ) := by
            have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          positivity
        · exact le_rfl
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn a)).mp hwt i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
      split_ifs with hab
      · have : (0 : ℝ) ≤ ((b : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
          have : ((i : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast le_of_lt hab
          linarith
        positivity
      · exact le_rfl)).mp hi0 j (Finset.mem_univ j)
    rw [if_pos hij] at hj0
    have hpos : (0 : ℝ) < ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
      linarith
    have hsq0 : ‖D i j‖ ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hD_diag : D = Matrix.diagonal (fun i => D i i) := by
    ext i j
    rw [Matrix.diagonal_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [if_neg hij.ne]; exact hupper0 i j hij
    · rw [if_pos rfl]
    · rw [if_neg hji.ne']; exact htri i j hji
  refine ⟨W, fun i => D i i, hW1, hW2, ?_⟩
  calc M = (W * Wᴴ) * M * (W * Wᴴ) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
    _ = W * D * Wᴴ := by simp [D, Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun i => D i i) * Wᴴ := by
      conv_lhs => rw [hD_diag]

private lemma charpoly_unitary_conj {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℂ}
    (hV2 : V * Vᴴ = 1) : (Vᴴ * A * V).charpoly = A.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hV2, Matrix.mul_one]

private lemma perm_of_prod_X_sub_C_eq {n : ℕ} {a d : Fin n → ℂ}
    (h : (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, a (π i) = d i := by
  have hroots : (Finset.univ.val.map a) = (Finset.univ.val.map d) := by
    have hprod_eq : ∀ f : Fin n → ℂ,
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))) =
        ((Finset.univ.val.map f).map fun r => Polynomial.X - Polynomial.C r).prod := by
      intro f
      rw [Multiset.map_map]
      rfl
    have hr1 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).roots = Finset.univ.val.map a := by
      rw [hprod_eq a]; exact Polynomial.roots_multiset_prod_X_sub_C _
    have hr2 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
      rw [hprod_eq d]; exact Polynomial.roots_multiset_prod_X_sub_C _
    rw [← hr1, ← hr2, h]
  have hcard : ∀ z : ℂ,
      (Finset.univ.filter (fun i : Fin n => a i = z)).card =
      (Finset.univ.filter (fun i : Fin n => d i = z)).card := by
    intro z
    have hcnt : ∀ f : Fin n → ℂ,
        Multiset.count z (Finset.univ.val.map f) =
        (Finset.univ.filter (fun i : Fin n => f i = z)).card := by
      intro f
      rw [Multiset.count_map]
      change Multiset.card (Finset.univ.val.filter fun i => z = f i) =
        Multiset.card (Finset.univ.val.filter fun i => f i = z)
      simp only [eq_comm]
    rw [← hcnt a, ← hcnt d, hroots]
  have hfib : ∀ z : ℂ,
      Nonempty ({i : Fin n // d i = z} ≃ {i : Fin n // a i = z}) := by
    intro z
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_subtype]
    exact (hcard z).symm
  let πFun : Fin n → Fin n := fun i => (Classical.choice (hfib (d i)) ⟨i, rfl⟩).1
  have hπ_eq : ∀ i, a (πFun i) = d i := fun i => (Classical.choice (hfib (d i)) ⟨i, rfl⟩).2
  have hcast : ∀ (z₁ z₂ : ℂ) (heq : z₁ = z₂) (x : {k : Fin n // d k = z₁}),
      (Classical.choice (hfib z₁) x).1 = (Classical.choice (hfib z₂) ⟨x.1, x.2.trans heq⟩).1 := by
    rintro z _ rfl x
    rfl
  have hπ_inj : Function.Injective πFun := by
    intro i j hij
    have hd : d i = d j := by rw [← hπ_eq i, ← hπ_eq j, hij]
    have hsub : Classical.choice (hfib (d i)) ⟨i, rfl⟩ =
        Classical.choice (hfib (d i)) ⟨j, hd.symm⟩ := by
      apply Subtype.ext
      have hj_eq : πFun j = (Classical.choice (hfib (d i)) ⟨j, hd.symm⟩).1 :=
        hcast (d j) (d i) hd.symm ⟨j, rfl⟩
      rw [← hj_eq]
      exact hij
    have := (Classical.choice (hfib (d i))).injective hsub
    exact congr_arg Subtype.val this
  exact ⟨Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj), hπ_eq⟩

private lemma frobenius_unitary_left {n : ℕ} {W X : Matrix (Fin n) (Fin n) ℂ}
    (hW2 : W * Wᴴ = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ‖(Wᴴ * X) i j‖ ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by
  have htr : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      (∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖ ^ 2) = (Matrix.trace (Yᴴ * Y)).re := by
    intro Y
    simp only [Matrix.trace, Matrix.diag]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, re_star_mul]
  rw [htr (Wᴴ * X), htr X]
  have hmul : (Wᴴ * X)ᴴ * (Wᴴ * X) = Xᴴ * X := by
    calc (Wᴴ * X)ᴴ * (Wᴴ * X) = Xᴴ * (W * Wᴴ) * X := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [hW2, Matrix.mul_one]
  rw [hmul]

private lemma unitary_norm_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL : (∑ i : Fin n, ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U x).ofLp i‖ ^ 2) =
        (∑ i : Fin n, star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.ofLp_toEuclideanCLM, re_star_mul]
    have hR : (∑ i : Fin n, ‖x.ofLp i‖ ^ 2) =
        (∑ i : Fin n, star (x.ofLp i) * x.ofLp i).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [re_star_mul]
    rw [hL, hR]
    congr 1
    have hexp : ∀ i : Fin n,
        star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i =
        ∑ j : Fin n, ∑ k : Fin n, (star (U i j) * U i k) * (star (x.ofLp j) * x.ofLp k) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        (∑ i : Fin n, (star (U i j) * U i k) * (star (x.ofLp j) * x.ofLp k)) =
        (Uᴴ * U) j k * (star (x.ofLp j) * x.ofLp k) := by
      intro k
      rw [← Finset.sum_mul, Matrix.mul_apply]
      congr 1
    simp_rw [hinner, hU, Matrix.one_apply]
    simp
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U x), norm_nonneg x]

private lemma unitary_l2OpNorm_conj {n : ℕ} {E V : Matrix (Fin n) (Fin n) ℂ}
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    ‖Vᴴ * E * V‖ ≤ ‖E‖ := by
  have hV_norm : ‖V‖ ≤ 1 := unitary_norm_le_one hV1
  have hVh_norm : ‖Vᴴ‖ ≤ 1 := unitary_norm_le_one (by simpa using hV2)
  calc ‖Vᴴ * E * V‖ ≤ ‖Vᴴ * E‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ (‖Vᴴ‖ * ‖E‖) * ‖V‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg V)
    _ ≤ (1 * ‖E‖) * 1 := by
      have h1 : ‖Vᴴ‖ * ‖E‖ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right hVh_norm (norm_nonneg E)
      exact mul_le_mul h1 hV_norm (norm_nonneg V) (by linarith [norm_nonneg E])
    _ = ‖E‖ := by ring

private lemma col_norm_sq_le_l2OpNorm_sq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (∑ i : Fin n, ‖F i j‖ ^ 2) ≤ ‖F‖ ^ 2 := by
  let ej : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
  have hej : ‖ej‖ = 1 := by
    simp [ej]
  have hcol : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) F ej‖ ^ 2 = ∑ i : Fin n, ‖F i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.ofLp_toEuclideanCLM]
    have hmv : (F *ᵥ ej.ofLp) i = F i j := by
      simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    rw [hmv]
  have hle : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) F ej‖ ≤ ‖F‖ * ‖ej‖ := by
    exact ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) F).le_opNorm ej
  rw [hej, mul_one] at hle
  rw [← hcol]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma exists_perm_of_doublyStochastic_bound {n : ℕ}
    (dA dB : Fin n → ℂ) (P : Fin n → Fin n → ℝ) (R : ℝ)
    (hR : 0 ≤ R)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin n, P i j = 1)
    (hP_col : ∀ j, ∑ i : Fin n, P i j = 1)
    (hbd : (∑ i : Fin n, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * P i j) ≤ R ^ 2) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, ‖dA i - dB (τ i)‖ ≤ R := by
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => ‖dA i - dB j‖ ≤ R)
  have hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    by_contra hlt
    push Not at hlt
    let N : Finset (Fin n) := S.biUnion t
    have hdiff_ge : (1 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ Nᶜ, P i j := by
      have h1 : (∑ i ∈ S, ∑ j : Fin n, P i j) = (S.card : ℝ) := by
        simp [hP_row]
      have h2 : (∑ i ∈ S, ∑ j ∈ N, P i j) ≤ (N.card : ℝ) := by
        calc (∑ i ∈ S, ∑ j ∈ N, P i j)
            = ∑ j ∈ N, ∑ i ∈ S, P i j := Finset.sum_comm
          _ ≤ ∑ j ∈ N, ∑ i : Fin n, P i j :=
              Finset.sum_le_sum fun j _ =>
                Finset.sum_le_univ_sum_of_nonneg (fun i => hP_nn i j)
          _ = (N.card : ℝ) := by simp [hP_col]
      have hsplit : (∑ i ∈ S, ∑ j : Fin n, P i j) =
          (∑ i ∈ S, ∑ j ∈ N, P i j) + (∑ i ∈ S, ∑ j ∈ Nᶜ, P i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_add_sum_compl N (fun j => P i j)).symm
      have hcard_ge : (N.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hlt
      linarith
    have hgt_pair : ∀ i ∈ S, ∀ j ∈ Nᶜ, R ^ 2 < ‖dA i - dB j‖ ^ 2 := by
      intro i hiS j hjNc
      have hjnot : j ∉ t i := fun h => (Finset.mem_compl.mp hjNc) (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
      have hgt : R < ‖dA i - dB j‖ := by
        simpa [t] using hjnot
      exact pow_lt_pow_left₀ hgt hR (by norm_num)
    have hstrict : R ^ 2 * (∑ i ∈ S, ∑ j ∈ Nᶜ, P i j) <
        ∑ i ∈ S, ∑ j ∈ Nᶜ, ‖dA i - dB j‖ ^ 2 * P i j := by
      rw [Finset.mul_sum]
      have hex_pos : ∃ i ∈ S, ∃ j ∈ Nᶜ, 0 < P i j := by
        by_contra hall
        push Not at hall
        have hzero : (∑ i ∈ S, ∑ j ∈ Nᶜ, P i j) = 0 := by
          refine Finset.sum_eq_zero fun i hiS => Finset.sum_eq_zero fun j hjNc => ?_
          exact le_antisymm (hall i hiS j hjNc) (hP_nn i j)
        linarith
      obtain ⟨i₀, hi₀S, j₀, hj₀Nc, hPpos⟩ := hex_pos
      refine Finset.sum_lt_sum (fun i hiS => ?_) ⟨i₀, hi₀S, ?_⟩
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hjNc =>
          mul_le_mul_of_nonneg_right (le_of_lt (hgt_pair i hiS j hjNc)) (hP_nn i j)
      · rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun j hjNc =>
            mul_le_mul_of_nonneg_right (le_of_lt (hgt_pair i₀ hi₀S j hjNc)) (hP_nn i₀ j))
          ⟨j₀, hj₀Nc, mul_lt_mul_of_pos_right (hgt_pair i₀ hi₀S j₀ hj₀Nc) hPpos⟩
    have hsub_le : (∑ i ∈ S, ∑ j ∈ Nᶜ, ‖dA i - dB j‖ ^ 2 * P i j) ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * P i j := by
      calc (∑ i ∈ S, ∑ j ∈ Nᶜ, ‖dA i - dB j‖ ^ 2 * P i j)
          ≤ ∑ i ∈ S, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * P i j :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (hP_nn i j)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * P i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hP_nn i j)
    have hRle : R ^ 2 ≤ R ^ 2 * (∑ i ∈ S, ∑ j ∈ Nᶜ, P i j) := by
      nlinarith [sq_nonneg R]
    linarith
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), fun i => ?_⟩
  simpa [t] using hf_mem i

end OMA.Mo396971Proof

theorem OMA.solution : type_of% @OMA.S_mo_396971.main := by
  open scoped BigOperators Matrix Matrix.Norms.L2Operator in
  open OMA.Mo396971Proof in
  refine ⟨Cfun, Cfun_one, fun n hn => Cfun_lt hn, ?_⟩
  intro n _ A B hAnorm a b hAchar hBchar
  obtain ⟨V, hV1, hV2, hTtri⟩ := exists_unitary_upperTriangular B
  let T := Vᴴ * B * V
  let M := Vᴴ * A * V
  let F := Vᴴ * (A - B) * V
  have hMnorm : M * Mᴴ = Mᴴ * M := by
    have hMadj : Mᴴ = Vᴴ * Aᴴ * V := by
      simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc M * Mᴴ = Vᴴ * A * (V * Vᴴ) * Aᴴ * V := by simp [M, hMadj, Matrix.mul_assoc]
      _ = Vᴴ * (A * Aᴴ) * V := by rw [hV2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Vᴴ * (Aᴴ * A) * V := by rw [hAnorm]
      _ = Vᴴ * Aᴴ * (V * Vᴴ) * A * V := by rw [hV2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Mᴴ * M := by simp [M, hMadj, Matrix.mul_assoc]
  have hF_eq : F = M - T := by
    simp [F, M, T, Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨W, dA, hW1, hW2, hMW⟩ := exists_unitary_diagonal_of_normal hMnorm
  let dB : Fin n → ℂ := fun i => T i i
  -- Match charpolys of A with dA and B with dB
  have hcharA_eq : (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (dA i)) := by
    rw [← hAchar, ← charpoly_unitary_conj hV2]
    change M.charpoly = _
    rw [hMW, show (W * Matrix.diagonal dA * Wᴴ).charpoly = (Matrix.diagonal dA).charpoly by
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]]
    exact Matrix.charpoly_diagonal dA
  have hcharB_eq : (∏ i : Fin n, (Polynomial.X - Polynomial.C (b i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (dB i)) := by
    rw [← hBchar, ← charpoly_unitary_conj hV2]
    change T.charpoly = _
    have hbt : T.BlockTriangular id := fun i j hji => hTtri i j hji
    exact Matrix.charpoly_of_upperTriangular T hbt
  obtain ⟨πA, hπA⟩ := perm_of_prod_X_sub_C_eq hcharA_eq
  obtain ⟨πB, hπB⟩ := perm_of_prod_X_sub_C_eq hcharB_eq
  -- Frobenius norm bound on M - diag(dB)
  have hfrob_bd : (∑ i : Fin n, ∑ j : Fin n, ‖(M - Matrix.diagonal dB) i j‖ ^ 2) ≤
      (Cfun n * ‖A - B‖) ^ 2 := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, ‖(M - Matrix.diagonal dB) i j‖ ^ 2) =
        (∑ i : Fin n, ‖F i i‖ ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then ‖M i j‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then ‖F i j‖ ^ 2 else 0) := by
      have htri_sum :
          (∑ i : Fin n, ∑ j : Fin n, ‖(M - Matrix.diagonal dB) i j‖ ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, if i = j then ‖F i i‖ ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then ‖M i j‖ ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then ‖F i j‖ ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hne : i ≠ j := hij.ne
          have hnot : ¬ j < i := not_lt_of_gt hij
          simp [hne, hij, hnot, Matrix.diagonal_apply]
        · simp [hF_eq, dB]
        · have hne : i ≠ j := hji.ne'
          have hnot : ¬ i < j := not_lt_of_gt hji
          have hT0 : T i j = 0 := hTtri i j hji
          have hMij : M i j = F i j := by
            have := congr_fun (congr_fun hF_eq i) j
            simp [hT0] at this
            exact this.symm
          simp [hne, hnot, hji, Matrix.diagonal_apply, hMij]
      rw [htri_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hupper_le :
        (∑ i : Fin n, ∑ j : Fin n, if i < j then ‖M i j‖ ^ 2 else 0) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖F i j‖ ^ 2 else 0) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, if i < j then ‖M i j‖ ^ 2 else 0) ≤
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j then ((j : ℕ) - (i : ℕ) : ℝ) * ‖M i j‖ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with hij
        · have hge1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
            have : (i : ℕ) + 1 ≤ (j : ℕ) := hij
            have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          nlinarith [sq_nonneg ‖M i j‖]
        · exact le_rfl
      rw [normal_weighted_offDiag_eq hMnorm] at h1
      refine le_trans h1 (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hji
      · have hT0 : T i j = 0 := hTtri i j hji
        have hMij : M i j = F i j := by
          have := congr_fun (congr_fun hF_eq i) j
          simp [hT0] at this
          exact this.symm
        rw [hMij]
      · rfl
    have hcol_wt :
        (∑ i : Fin n, ‖F i i‖ ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖F i j‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then ‖F i j‖ ^ 2 else 0) ≤
        ∑ j : Fin n, ((n : ℝ) - (j : ℕ)) * (∑ i : Fin n, ‖F i j‖ ^ 2) := by
      have hdiag : (∑ i : Fin n, ‖F i i‖ ^ 2) =
          ∑ j : Fin n, ∑ i : Fin n, if i = j then ‖F i j‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hdiag,
        Finset.sum_comm (f := fun (i j : Fin n) => if j < i then ((i : ℕ) - (j : ℕ) : ℝ) * ‖F i j‖ ^ 2 else 0),
        Finset.sum_comm (f := fun (i j : Fin n) => if j < i then ‖F i j‖ ^ 2 else 0),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hjlt : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      have hilt : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hne : i ≠ j := hij.ne
        have hnot : ¬ j < i := not_lt_of_gt hij
        simp only [if_neg hne, if_neg hnot, add_zero]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · simp only [if_pos rfl, lt_irrefl, ↓reduceIte, add_zero]
        nlinarith [sq_nonneg ‖F i i‖]
      · have hne : i ≠ j := hji.ne'
        simp only [if_neg hne, if_pos hji, zero_add]
        nlinarith [sq_nonneg ‖F i j‖]
    have hsum_tri : (∑ j : Fin n, ((n : ℝ) - (j : ℕ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
      sum_tri_eq n
    have hF_op : ‖F‖ ≤ ‖A - B‖ := unitary_l2OpNorm_conj hV1 hV2
    have hcol_all :
        (∑ j : Fin n, ((n : ℝ) - (j : ℕ)) * (∑ i : Fin n, ‖F i j‖ ^ 2)) ≤
        ((n : ℝ) * ((n : ℝ) + 1) / 2) * ‖A - B‖ ^ 2 := by
      calc (∑ j : Fin n, ((n : ℝ) - (j : ℕ)) * (∑ i : Fin n, ‖F i j‖ ^ 2))
          ≤ ∑ j : Fin n, ((n : ℝ) - (j : ℕ)) * ‖F‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hnn : (0 : ℝ) ≤ (n : ℝ) - (j : ℕ) := by
              have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt j.isLt
              linarith
            exact mul_le_mul_of_nonneg_left (col_norm_sq_le_l2OpNorm_sq F j) hnn
        _ = (∑ j : Fin n, ((n : ℝ) - (j : ℕ))) * ‖F‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ((n : ℝ) * ((n : ℝ) + 1) / 2) * ‖F‖ ^ 2 := by rw [hsum_tri]
        _ ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) * ‖A - B‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg F) hF_op 2) (by positivity)
    rw [mul_pow, Cfun_sq]
    linarith
  -- Transform Frobenius norm via Wᴴ into doubly stochastic quadratic form
  have hds_bd :
      (∑ i : Fin n, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * ‖Wᴴ i j‖ ^ 2) ≤
      (Cfun n * ‖A - B‖) ^ 2 := by
    have heq : (∑ i : Fin n, ∑ j : Fin n, ‖dA i - dB j‖ ^ 2 * ‖Wᴴ i j‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ‖(Wᴴ * (M - Matrix.diagonal dB)) i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hentry : (Wᴴ * (M - Matrix.diagonal dB)) i j = (dA i - dB j) * Wᴴ i j := by
        have hWM : Wᴴ * M = Matrix.diagonal dA * Wᴴ := by
          rw [hMW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
        rw [Matrix.mul_sub, hWM, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        ring
      rw [hentry, norm_mul, mul_pow]
    rw [heq, frobenius_unitary_left hW2]
    exact hfrob_bd
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, ‖Wᴴ i j‖ ^ 2 = 1 := by
    intro i
    have hdiag : ((Wᴴ * W) i i).re = 1 := by simp [hW1]
    rw [Matrix.mul_apply, Complex.re_sum] at hdiag
    refine Eq.trans ?_ hdiag
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj : W j i = star (Wᴴ i j) := by simp [Matrix.conjTranspose_apply]
    rw [hconj, re_mul_star]
  have hP_col : ∀ j : Fin n, ∑ i : Fin n, ‖Wᴴ i j‖ ^ 2 = 1 := by
    intro j
    have hdiag : ((W * Wᴴ) j j).re = 1 := by simp [hW2]
    rw [Matrix.mul_apply, Complex.re_sum] at hdiag
    refine Eq.trans ?_ hdiag
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconj : W j i = star (Wᴴ i j) := by simp [Matrix.conjTranspose_apply]
    rw [hconj, re_star_mul]
  obtain ⟨τ, hτ⟩ := exists_perm_of_doublyStochastic_bound dA dB (fun i j => ‖Wᴴ i j‖ ^ 2)
    (Cfun n * ‖A - B‖) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun i j => sq_nonneg _) hP_row hP_col hds_bd
  refine ⟨πA.symm.trans (τ.trans πB), fun i => ?_⟩
  have ha_eq : a i = dA (πA.symm i) := by
    have := hπA (πA.symm i)
    simpa using this
  have hb_eq : b ((πA.symm.trans (τ.trans πB)) i) = dB (τ (πA.symm i)) := by
    exact hπB (τ (πA.symm i))
  rw [ha_eq, hb_eq]
  exact hτ (πA.symm i)
