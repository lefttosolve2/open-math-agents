import OMAStatements.S_mo_92846
import Mathlib

/-!
Proof of the normal form of real skew-symmetric matrices (mo-92846).

Plan. A skew-adjoint operator `T` on a finite-dimensional real inner product space has `T ∘ T`
symmetric. If `T ≠ 0` the spectral theorem gives a unit eigenvector `x` of `T ∘ T` with a nonzero
eigenvalue; then `y = T x / ‖T x‖` is a unit vector orthogonal to `x`, the plane spanned by `x, y`
is `T`-invariant, and so is its orthogonal complement. Induction on the dimension produces an
orthonormal family in which `T` has the block form. The rows of the orthogonal matrix are that
family; a diagonal sign flip repairs the determinant when it is `-1`.
-/

namespace OMA.P_mo_92846
open OMA.S_mo_92846
open scoped InnerProductSpace
open Matrix

/-- The entry formula of the block form, on natural-number indices. -/
def F (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + 1 = j ∧ Even i then a (i / 2) else if j + 1 = i ∧ Even j then -a (j / 2) else 0

/-- Prepending one block shifts every index by two. -/
lemma F_shift (c : ℝ) (a : ℕ → ℝ) (i j : ℕ) :
    F (fun k => if k = 0 then c else a (k - 1)) (i + 2) (j + 2) = F a i j := by
  have h1 : (i + 2) / 2 = i / 2 + 1 := by omega
  have h2 : (j + 2) / 2 = j / 2 + 1 := by omega
  have h3 : (i + 2 + 1 = j + 2) ↔ (i + 1 = j) := by omega
  have h4 : (j + 2 + 1 = i + 2) ↔ (j + 1 = i) := by omega
  have h5 : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
  have h6 : Even (j + 2) ↔ Even j := by simp [Nat.even_add]
  simp only [F, h1, h2, h3, h4, h5, h6, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
    Nat.add_sub_cancel]

/-- The abstract normal form: a skew-adjoint operator on an `n`-dimensional real inner product
space has an orthonormal family `v 0, …, v (n-1)` in which its matrix is the block form. -/
theorem abstract_form : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V), Module.finrank ℝ V = n →
    (∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) →
    ∃ v : ℕ → V, (∀ i < n, ∀ j < n, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0) ∧
      ∃ a : ℕ → ℝ, ∀ i < n, ∀ j < n, ⟪v i, T (v j)⟫_ℝ = F a i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ T hn hT
  by_cases hT0 : T = 0
  · subst hT0
    subst hn
    refine ⟨fun i => if h : i < Module.finrank ℝ V then stdOrthonormalBasis ℝ V ⟨i, h⟩ else 0,
      ?_, fun _ => 0, ?_⟩
    · intro i hi j hj
      simp only [dif_pos hi, dif_pos hj]
      rw [orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ V).orthonormal]
      simp [Fin.ext_iff]
    · intro i hi j hj
      simp [F]
  · have hskew0 : ∀ z, ⟪z, T z⟫_ℝ = 0 := by
      intro z
      have h1 := hT z z
      have h2 := real_inner_comm (T z) z
      linarith
    have hS : (T ∘ₗ T).IsSymmetric := by
      intro x y
      simp only [LinearMap.comp_apply]
      rw [hT, hT, neg_neg]
    have hS0 : T ∘ₗ T ≠ 0 := by
      intro h
      apply hT0
      ext x
      have h1 : ⟪T (T x), x⟫_ℝ = 0 := by
        have h2 := LinearMap.congr_fun h x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2
        rw [h2, inner_zero_left]
      rw [hT] at h1
      have h3 : ⟪T x, T x⟫_ℝ = 0 := by linarith
      simpa using h3
    obtain ⟨i, hi⟩ : ∃ i, hS.eigenvalues hn i ≠ 0 := by
      by_contra hcon0
      have hcon : ∀ i, hS.eigenvalues hn i = 0 := fun i => by_contra fun h => hcon0 ⟨i, h⟩
      apply hS0
      apply (hS.eigenvectorBasis hn).toBasis.ext
      intro i
      have h1 := hS.apply_eigenvectorBasis hn i
      rw [hcon i] at h1
      simpa using h1
    obtain ⟨x, hx⟩ : ∃ x, x = hS.eigenvectorBasis hn i := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = hS.eigenvalues hn i := ⟨_, rfl⟩
    have hSx : T (T x) = μ • x := by
      have h1 := hS.apply_eigenvectorBasis hn i
      rw [hx, hμ]
      exact h1
    have hxn : ‖x‖ = 1 := by
      rw [hx]
      exact (hS.eigenvectorBasis hn).orthonormal.1 i
    have hTx : T x ≠ 0 := by
      intro h
      rw [h, map_zero] at hSx
      rcases smul_eq_zero.1 hSx.symm with h1 | h1
      · exact hi (hμ ▸ h1)
      · rw [h1, norm_zero] at hxn
        exact zero_ne_one hxn
    obtain ⟨r, hr⟩ : ∃ r, r = ‖T x‖ := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by
      rw [hr]
      exact norm_ne_zero_iff.2 hTx
    obtain ⟨y, hy⟩ : ∃ y, y = r⁻¹ • T x := ⟨_, rfl⟩
    have hTx' : T x = r • y := by
      rw [hy, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have hTy : T y = (r⁻¹ * μ) • x := by
      rw [hy, map_smul, hSx, smul_smul]
    have hxx : ⟪x, x⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hxn]
      norm_num
    have hxy : ⟪x, y⟫_ℝ = 0 := by
      rw [hy, inner_smul_right, hskew0, mul_zero]
    have hyx : ⟪y, x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hxy
    have hyy : ⟪y, y⟫_ℝ = 1 := by
      rw [hy, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hr]
      field_simp
    -- the plane and its orthogonal complement
    obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ V, U = Submodule.span ℝ (Set.range ![x, y]) := ⟨_, rfl⟩
    have hU' : U = Submodule.span ℝ {x, y} := by
      rw [hU, Matrix.range_cons_cons_empty]
    have hon : Orthonormal ℝ ![x, y] := by
      rw [orthonormal_iff_ite]
      intro p q
      fin_cases p <;> fin_cases q
      · simpa using hxx
      · simpa using hxy
      · simpa using hyx
      · simpa using hyy
    have hU2 : Module.finrank ℝ U = 2 := by
      rw [hU, finrank_span_eq_card hon.linearIndependent]
      simp
    have hmemW : ∀ w : V, w ∈ Uᗮ ↔ ⟪x, w⟫_ℝ = 0 ∧ ⟪y, w⟫_ℝ = 0 := by
      intro w
      constructor
      · intro hw
        rw [Submodule.mem_orthogonal] at hw
        refine ⟨hw x ?_, hw y ?_⟩
        · rw [hU']
          exact Submodule.subset_span (by simp)
        · rw [hU']
          exact Submodule.subset_span (by simp)
      · rintro ⟨h1, h2⟩
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [hU'] at hu
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hu
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
        simp
    have hinv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ := by
      intro w hw
      obtain ⟨h1, h2⟩ := (hmemW w).1 hw
      rw [hmemW]
      constructor
      · have h3 := hT x w
        rw [hTx', real_inner_smul_left, h2] at h3
        linarith
      · have h3 := hT y w
        rw [hTy, real_inner_smul_left, h1] at h3
        linarith
    have hW : Module.finrank ℝ Uᗮ = n - 2 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal U
      omega
    have hn2 : 2 ≤ n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal U
      omega
    have hT' : ∀ w w' : Uᗮ, ⟪(T.restrict hinv) w, w'⟫_ℝ = -⟪w, (T.restrict hinv) w'⟫_ℝ := by
      intro w w'
      exact hT (w : V) (w' : V)
    obtain ⟨v', hv', a', ha'⟩ := ih (n - 2) (by omega) Uᗮ (T.restrict hinv) hW hT'
    have hvx : ∀ k, ⟪x, (v' k : V)⟫_ℝ = 0 := fun k => ((hmemW _).1 (v' k).2).1
    have hvy : ∀ k, ⟪y, (v' k : V)⟫_ℝ = 0 := fun k => ((hmemW _).1 (v' k).2).2
    have hxv : ∀ k, ⟪(v' k : V), x⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact hvx k
    have hyv : ∀ k, ⟪(v' k : V), y⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact hvy k
    have hTvx : ∀ k, ⟪x, T (v' k : V)⟫_ℝ = 0 := fun k => ((hmemW _).1 (hinv _ (v' k).2)).1
    have hTvy : ∀ k, ⟪y, T (v' k : V)⟫_ℝ = 0 := fun k => ((hmemW _).1 (hinv _ (v' k).2)).2
    have hvTx : ∀ k, ⟪(v' k : V), T x⟫_ℝ = 0 := fun k => by
      rw [hTx', real_inner_smul_right, hyv, mul_zero]
    have hvTy : ∀ k, ⟪(v' k : V), T y⟫_ℝ = 0 := fun k => by
      rw [hTy, real_inner_smul_right, hxv, mul_zero]
    have hyTx : ⟪y, T x⟫_ℝ = -⟪x, T y⟫_ℝ := by
      have h1 := hT y x
      have h2 := real_inner_comm (T y) x
      linarith
    refine ⟨fun k => if k = 0 then x else if k = 1 then y else (v' (k - 2) : V), ?_,
      fun k => if k = 0 then ⟪x, T y⟫_ℝ else a' (k - 1), ?_⟩
    · intro p hp q hq
      rcases p with _ | _ | p <;> rcases q with _ | _ | q
      · simpa using hxx
      · simpa using hxy
      · simpa using hvx q
      · simpa using hyx
      · simpa using hyy
      · simpa using hvy q
      · simpa using hxv p
      · simpa using hyv p
      · have h1 := hv' p (by omega) q (by omega)
        simpa using h1
    · intro p hp q hq
      rcases p with _ | _ | p <;> rcases q with _ | _ | q
      · simpa [F] using hskew0 x
      · simp [F]
      · simpa [F] using hTvx q
      · simpa [F] using hyTx
      · simpa [F] using hskew0 y
      · simpa [F] using hTvy q
      · simpa [F] using hvTx p
      · simpa [F] using hvTy p
      · have h1 := ha' p (by omega) q (by omega)
        rw [F_shift]
        simpa using h1

/-- The diagonal sign matrix with `-1` in position `0` and `1` elsewhere. -/
noncomputable def signD (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if (i : ℕ) = 0 then -1 else 1

lemma signD_mul_transpose (n : ℕ) : signD n * (signD n).transpose = 1 := by
  rw [signD, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  split_ifs <;> norm_num

lemma signD_det (m : ℕ) : (signD (m + 1)).det = -1 := by
  rw [signD, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- Conjugating the block form by the sign matrix flips the sign of the first block. -/
lemma signD_conj (n : ℕ) (a : ℕ → ℝ) :
    signD n * skewBlockDiagonal n a * (signD n).transpose =
      skewBlockDiagonal n (fun k => if k = 0 then -a 0 else a k) := by
  have hne : ∀ k : ℕ, Even k → k ≠ 0 → k / 2 ≠ 0 := by
    rintro k ⟨l, hl⟩ hk
    omega
  ext i j
  rw [signD, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [skewBlockDiagonal, Matrix.of_apply]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · simp [hi, hj]
  · simp only [hi, hj, if_true, if_false]
    by_cases h1 : 0 + 1 = (j : ℕ)
    · simp [← h1]
    · have h2 : ¬ ((j : ℕ) + 1 = 0 ∧ Even (j : ℕ)) := by omega
      simp [h1]
  · simp only [hi, hj, if_true, if_false]
    by_cases h1 : 0 + 1 = (i : ℕ)
    · simp [← h1]
    · have h2 : ¬ ((i : ℕ) + 1 = 0 ∧ Even (i : ℕ)) := by omega
      simp [h1]
  · simp only [hi, hj, if_false, one_mul, mul_one]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ)
    · rw [if_pos h1, if_pos h1, if_neg (hne _ h1.2 hi)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ)
      · rw [if_pos h2, if_pos h2, if_neg (hne _ h2.2 hj)]
      · rw [if_neg h2, if_neg h2]

/-- The orthogonal version: an orthogonal `O` with `O * A * Oᵀ` in block form. -/
theorem orthogonal_form (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    ∃ O : Matrix (Fin n) (Fin n) ℝ, O * O.transpose = 1 ∧ ∃ a : ℕ → ℝ,
      O * A * O.transpose = skewBlockDiagonal n a := by
  have hinner : ∀ u w : EuclideanSpace ℝ (Fin n),
      ⟪u, w⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp w := by
    intro u w
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hTapp : ∀ u : EuclideanSpace ℝ (Fin n),
      WithLp.ofLp (Matrix.toLpLin 2 2 A u) = A *ᵥ WithLp.ofLp u := fun u => rfl
  have hskew : ∀ u w : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toLpLin 2 2 A u, w⟫_ℝ = -⟪u, Matrix.toLpLin 2 2 A w⟫_ℝ := by
    intro u w
    rw [hinner, hinner, hTapp, hTapp, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  obtain ⟨v, hv, a, ha⟩ := abstract_form n (EuclideanSpace ℝ (Fin n)) (Matrix.toLpLin 2 2 A)
    finrank_euclideanSpace_fin hskew
  refine ⟨Matrix.of fun i j => WithLp.ofLp (v i) j, ?_, a, ?_⟩
  · ext i j
    have h1 := hv i i.2 j j.2
    rw [hinner] at h1
    rw [Matrix.one_apply]
    simp only [Fin.ext_iff]
    rw [← h1]
    rfl
  · ext i j
    have h1 := ha i i.2 j j.2
    rw [hinner, hTapp] at h1
    rw [Matrix.mul_assoc]
    simp only [skewBlockDiagonal, Matrix.of_apply]
    change _ = F a i j
    rw [← h1]
    rfl

end OMA.P_mo_92846

open OMA.S_mo_92846 OMA.P_mo_92846 in
theorem OMA.solution : type_of% @OMA.S_mo_92846.main := by
  intro n A hA
  obtain ⟨O, hO, a, hOA⟩ := orthogonal_form n A hA
  by_cases hdet : O.det = 1
  · exact ⟨O, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 hO, hdet⟩,
      a, hOA⟩
  · have hdet2 : O.det * O.det = 1 := by
      have h1 := congrArg Matrix.det hO
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact h1
    have hdet' : O.det = -1 := by
      rcases mul_self_eq_one_iff.1 hdet2 with h | h
      · exact absurd h hdet
      · exact h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · exact absurd Matrix.det_isEmpty hdet
      · exact ⟨m, rfl⟩
    refine ⟨signD (m + 1) * O, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩, fun k => if k = 0 then -a 0 else a k, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, hO, Matrix.one_mul,
        signD_mul_transpose]
    · rw [Matrix.det_mul, signD_det, hdet']
      norm_num
    · rw [Matrix.transpose_mul, ← signD_conj, ← hOA]
      simp only [Matrix.mul_assoc]
