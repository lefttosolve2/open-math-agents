import OMAStatements.S_mo_465882
import Mathlib

-- Problem: compressing a real Laplacian using its nullspace (MathOverflow 465882)
-- Proof: T = toEuclideanLin L is symmetric, so ker T and its orthogonal complement P are
-- invariant; T is conjugate to 0 ⊕ T|P, giving charpoly L = X^n * charpoly (T|P), and C is the
-- matrix of T|P in an orthonormal basis of P; T|P is injective, so det C ≠ 0.

open scoped InnerProductSpace

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  intro k n a b A B L T kb
  have hL : L.IsHermitian := by
    have h1 : (A * A.transpose).IsHermitian := by
      have := Matrix.isHermitian_mul_conjTranspose_self A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have h2 : (B.transpose * B).IsHermitian := by
      have := Matrix.isHermitian_mul_conjTranspose_self B.transpose
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at this
    exact h1.add h2
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set K := LinearMap.ker T with hKdef
  set P := Kᗮ with hPdef
  have hK : ∀ x ∈ K, T x ∈ K := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hx, map_zero]
  have hP : ∀ x ∈ P, T x ∈ P := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← hT u x]
    rw [LinearMap.mem_ker] at hu
    rw [hu, inner_zero_left]
  have hKr : finrank ℝ K = n := by
    rw [finrank_eq_card_basis kb, Fintype.card_fin]
  have hPr : finrank ℝ P = k - n := by
    have h3 : n + finrank ℝ P = k := by
      rw [← hKr]; simpa using K.finrank_add_finrank_orthogonal
    omega
  let U : OrthonormalBasis (Fin (k - n)) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hPr)
  let TP : P →ₗ[ℝ] P := T.restrict hP
  let TK : K →ₗ[ℝ] K := T.restrict hK
  have hTK : TK = 0 := by
    ext x
    simp [TK, LinearMap.restrict_apply]
  have hCmat : (fun i j => ⟪(U i : EuclideanSpace ℝ (Fin k)), T (U j)⟫_ℝ) =
      LinearMap.toMatrix U.toBasis U.toBasis TP := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  refine ⟨U, ?_⟩
  intro C
  have hC : C = LinearMap.toMatrix U.toBasis U.toBasis TP := hCmat
  constructor
  · rw [hC, LinearMap.det_toMatrix]
    intro h0
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff] at hlt
    obtain ⟨x, hx, hx0⟩ := hlt
    apply hx0
    have hxK : (x : EuclideanSpace ℝ (Fin k)) ∈ K := by
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg Subtype.val hx
      simpa [TP, LinearMap.restrict_apply] using this
    have : (x : EuclideanSpace ℝ (Fin k)) = 0 := by
      have h2 := x.2
      exact (Submodule.mem_orthogonal' K _).mp h2 _ hxK |> fun h => by
        simpa using h
    exact Subtype.ext this
  · have e1 : L.charpoly = T.charpoly := by
      rw [← LinearMap.charpoly_toMatrix T (EuclideanSpace.basisFun (Fin k) ℝ).toBasis]
      congr 1
      simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    let e := Submodule.prodEquivOfIsCompl K P K.isCompl_orthogonal
    have e2 : e.symm.conj T = TK.prodMap TP := by
      apply LinearMap.ext
      intro z
      obtain ⟨u, v⟩ := z
      simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearEquiv.symm_symm, LinearMap.prodMap_apply]
      rw [Submodule.coe_prodEquivOfIsCompl', map_add]
      have hu : T u = 0 := LinearMap.mem_ker.mp u.2
      rw [hu, zero_add, hTK, LinearMap.zero_apply]
      have := Submodule.prodEquivOfIsCompl_symm_apply_right K P K.isCompl_orthogonal (TP v)
      exact this
    have e3 : T.charpoly = Polynomial.X ^ n * TP.charpoly := by
      rw [← LinearEquiv.charpoly_conj e.symm T, e2, LinearMap.charpoly_prodMap, hTK,
        LinearMap.charpoly_zero, hKr]
    rw [e1, e3, hC, LinearMap.charpoly_toMatrix]
