import OMAStatements.S_mo_482481

open Matrix Polynomial Module
open scoped BigOperators

namespace OMA
namespace CommutatorSpectrum

private theorem stdBasis_coordinate {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (p : ι × ι) :
    (Matrix.stdBasis K ι ι).repr M p = M p.1 p.2 := by
  simp [Matrix.stdBasis, Pi.basis_repr, Pi.basisFun_repr]

private theorem commutator_entry {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) (p q : ι × ι) :
    LinearMap.toMatrix (Matrix.stdBasis K ι ι) (Matrix.stdBasis K ι ι)
      (LinearMap.mulLeft K A - LinearMap.mulRight K A) p q =
      (if p.2 = q.2 then A p.1 q.1 else 0) -
        (if p.1 = q.1 then A q.2 p.2 else 0) := by
  rw [LinearMap.toMatrix_apply, stdBasis_coordinate, Matrix.stdBasis_eq_single]
  change (A * Matrix.single q.1 q.2 (1 : K)) p.1 p.2 -
    (Matrix.single q.1 q.2 (1 : K) * A) p.1 p.2 = _
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [h₁, h₂]

private theorem commutator_base_change (F K : Type*) [Field F] [Field K] [Algebra F K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    (LinearMap.mulLeft F A - LinearMap.mulRight F A).charpoly.map (algebraMap F K) =
      (LinearMap.mulLeft K (A.map (algebraMap F K)) -
        LinearMap.mulRight K (A.map (algebraMap F K))).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F ι ι), ← Matrix.charpoly_map,
    ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis K ι ι)]
  congr 1
  ext p q : 1
  rw [Matrix.map_apply, commutator_entry, commutator_entry, map_sub]
  split_ifs <;> simp only [Matrix.map_apply, map_zero]

private theorem commutator_charpoly_equiv {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [Module.Finite K A] [Module.Finite K B] (e : A ≃ₐ[K] B) (x : A) :
    (LinearMap.mulLeft K (e x) - LinearMap.mulRight K (e x)).charpoly =
      (LinearMap.mulLeft K x - LinearMap.mulRight K x).charpoly := by
  simpa using e.toLinearEquiv.charpoly_conj
    (LinearMap.mulLeft K x - LinearMap.mulRight K x)

-- Order the matrix units by increasing row and decreasing column.
private def lexMatrixIndex (ι : Type*) : ι × ι ≃ (ι ×ₗ ιᵒᵈ) :=
  (Equiv.prodCongr (Equiv.refl ι) OrderDual.toDual).trans toLex

private theorem commutator_charpoly_triangular {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (A : Matrix ι ι K) (hA : A.IsUpperTriangular) :
    (LinearMap.mulLeft K A - LinearMap.mulRight K A).charpoly =
      ∏ i, ∏ j, (X - C (A i i - A j j)) := by
  let D := LinearMap.toMatrix (Matrix.stdBasis K ι ι) (Matrix.stdBasis K ι ι)
    (LinearMap.mulLeft K A - LinearMap.mulRight K A)
  let e := lexMatrixIndex ι
  have hD : (Matrix.reindex e e D).IsUpperTriangular := by
    change (Matrix.reindex e e D).BlockTriangular id
    rw [Matrix.blockTriangular_reindex_iff]
    intro p q hpq
    dsimp only [D]
    rw [commutator_entry]
    change toLex (q.1, OrderDual.toDual q.2) < toLex (p.1, OrderDual.toDual p.2) at hpq
    rcases Prod.Lex.toLex_lt_toLex.mp hpq with hpq | ⟨hpq, hqp⟩
    · simp [hA hpq, hpq.ne']
    · have hpq₂ : p.2 < q.2 := hqp
      simp [hpq₂.ne, hA hpq₂]
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis K ι ι)]
  change D.charpoly = _
  rw [← Matrix.charpoly_reindex e D, Matrix.charpoly_of_isUpperTriangular _ hD,
    ← e.prod_comp, ← Finset.prod_product']
  exact Finset.prod_congr rfl fun p _ => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    dsimp only [D]
    rw [commutator_entry]
    simp

private def splitIndex (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv p := by
    cases p with
    | inl i => cases i; rfl
    | inr i => simp
  right_inv p := by
    cases p using Fin.cases <;> simp

@[simp] private theorem splitIndex_zero (n : ℕ) :
    (splitIndex n).symm 0 = Sum.inl () := rfl

@[simp] private theorem splitIndex_succ (n : ℕ) (i : Fin n) :
    (splitIndex n).symm i.succ = Sum.inr i := by
  simp [splitIndex]

-- The induced operator on the quotient, in coordinates from a complement.
private def lowerBlock {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : Module.End K (K × V)) : Module.End K V :=
  (LinearMap.snd K K V).comp (g.comp (LinearMap.inr K K V))

private theorem eigenline_blocks {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (g : Module.End K (K × V)) (a : K)
    (hg : g (1, 0) = (a, 0)) :
    ∃ B : Matrix Unit (Fin n) K,
      LinearMap.toMatrix ((Basis.singleton Unit K).prod b) ((Basis.singleton Unit K).prod b) g =
        Matrix.fromBlocks (Matrix.diagonal (fun _ : Unit => a)) B 0
          (LinearMap.toMatrix b b (lowerBlock g)) := by
  let c := (Basis.singleton Unit K).prod b
  let M := LinearMap.toMatrix c c g
  refine ⟨M.toBlocks₁₂, ?_⟩
  change M = _
  ext i j : 1
  rcases i with i | i <;> rcases j with j | j
  · cases i; cases j
    simp [M, c, LinearMap.toMatrix_apply, hg]
  · rfl
  · cases j
    simp [M, c, LinearMap.toMatrix_apply, hg]
  · simp [M, c, LinearMap.toMatrix_apply, lowerBlock]

private theorem triangular_basis {K : Type*} [Field K] (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V],
      Module.finrank K V = n → ∀ (f : Module.End K V) (ev : Fin n → K),
      f.charpoly = ∏ i, (X - C (ev i)) →
      ∃ b : Basis (Fin n) K V, (LinearMap.toMatrix b b f).IsUpperTriangular ∧
        ∀ i, LinearMap.toMatrix b b f i i = ev i := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ hn f ev h
    exact ⟨Module.finBasisOfFinrankEq K V hn, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hn f ev h
    have hroot : f.charpoly.IsRoot (ev 0) := by
      rw [h, Fin.prod_univ_succ, Polynomial.IsRoot, Polynomial.eval_mul]
      simp
    obtain ⟨v, hv⟩ := ((f.hasEigenvalue_iff_isRoot_charpoly (ev 0)).2 hroot).exists_hasEigenvector
    let P : Submodule K V := K ∙ v
    obtain ⟨Q, hQ⟩ := P.exists_isCompl
    let es : K ≃ₗ[K] P := LinearEquiv.toSpanNonzeroSingleton K V v hv.2
    let e : (K × Q) ≃ₗ[K] V :=
      (es.prodCongr (LinearEquiv.refl K Q)).trans (P.prodEquivOfIsCompl Q hQ)
    have he : e (1, 0) = v := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
      exact congrArg Subtype.val (LinearEquiv.toSpanNonzeroSingleton_one K V v hv.2)
    let g := e.symm.conj f
    have hg : g (1, 0) = (ev 0, 0) := by
      change e.symm (f (e (1, 0))) = _
      rw [he, hv.apply_eq_smul, ← he, ← e.map_smul, e.symm_apply_apply]
      simp [smul_eq_mul]
    have hQn : Module.finrank K Q = n := by
      have hd := Submodule.finrank_add_eq_of_isCompl hQ
      have hP : Module.finrank K P = 1 := by
        rw [← es.finrank_eq]; simp
      omega
    let c := Module.finBasisOfFinrankEq K Q hQn
    obtain ⟨B, hB⟩ := eigenline_blocks c g (ev 0) hg
    -- Cancel the factor for the eigenline before applying induction.
    have ht : (lowerBlock g).charpoly = ∏ i : Fin n, (X - C (ev i.succ)) := by
      have hc : g.charpoly = f.charpoly := e.symm.charpoly_conj f
      rw [← LinearMap.charpoly_toMatrix g ((Basis.singleton Unit K).prod c), hB,
        Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal, Fintype.prod_unique,
        LinearMap.charpoly_toMatrix, h, Fin.prod_univ_succ] at hc
      exact mul_left_cancel₀ (X_sub_C_ne_zero _) hc
    obtain ⟨c', hc', hdiag⟩ := ih hQn (lowerBlock g) (fun i => ev i.succ) ht
    let bs := (Basis.singleton Unit K).prod c'
    let b := (bs.map e).reindex (splitIndex n)
    obtain ⟨D, hD⟩ := eigenline_blocks c' g (ev 0) hg
    have hb : LinearMap.toMatrix b b f =
        Matrix.reindex (splitIndex n) (splitIndex n)
          (Matrix.fromBlocks (Matrix.diagonal (fun _ : Unit => ev 0)) D 0
            (LinearMap.toMatrix c' c' (lowerBlock g))) := by
      rw [← hD]
      ext i j : 1
      simp only [b, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.map_apply,
        Basis.repr_reindex_apply, Basis.map_repr, LinearEquiv.trans_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rfl
    refine ⟨b, ?_, ?_⟩
    · intro i j hji
      change j < i at hji
      rw [hb]
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hji).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [Matrix.reindex_apply]
        | succ j =>
          simpa [Matrix.reindex_apply] using hc' (Fin.succ_lt_succ_iff.mp hji)
    · intro i
      rw [hb]
      cases i using Fin.cases with
      | zero => simp [Matrix.reindex_apply]
      | succ i => simpa [Matrix.reindex_apply] using hdiag i

private theorem commutator_charpoly_split {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) :
    (LinearMap.mulLeft K A - LinearMap.mulRight K A).charpoly =
      ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  let b₀ := Pi.basisFun K (Fin n)
  let f := Matrix.toLinAlgEquiv b₀ A
  have hf : f.charpoly = A.charpoly := by
    rw [← LinearMap.charpoly_toMatrix f b₀]
    exact congrArg Matrix.charpoly (LinearMap.toMatrixAlgEquiv_toLinAlgEquiv b₀ A)
  obtain ⟨b, hb, hdiag⟩ := triangular_basis n (Module.finrank_fin_fun K) f ev (hf.trans h)
  let e := (Matrix.toLinAlgEquiv b₀).trans (LinearMap.toMatrixAlgEquiv b)
  rw [← commutator_charpoly_equiv e A]
  change (LinearMap.mulLeft K (LinearMap.toMatrix b b f) -
    LinearMap.mulRight K (LinearMap.toMatrix b b f)).charpoly = _
  rw [commutator_charpoly_triangular _ hb]
  simp only [hdiag]

end CommutatorSpectrum
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  rw [← Matrix.charpoly_map] at h
  rw [OMA.CommutatorSpectrum.commutator_base_change]
  exact OMA.CommutatorSpectrum.commutator_charpoly_split _ ev h
