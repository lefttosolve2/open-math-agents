import OMAStatements.S_arxiv_2503_18827

namespace OMA.X_arxiv_2503_18827

open Finset

private def AS (p : ℕ) (F : Type) [Fact p.Prime] [Field F] [CharP F p]
    [Algebra (ZMod p) F] : F →ₗ[ZMod p] F where
  toFun x := x ^ p - x
  map_add' x y := by rw [add_pow_char]; ring
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    rw [ZMod.pow_card, mul_sub]

end OMA.X_arxiv_2503_18827

open OMA.X_arxiv_2503_18827 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p hp K L ι _ _ _ _ _ _ _ _ _ a α hα
  classical
  let F := AS p L
  let A := algebraMap K L
  have hc (c : ι → ZMod p) :
      F (∑ i, c i • α i) = A (∑ i, c i • a i) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, show F (α i) = A (a i) from hα i, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply (ZMod p) K L]
  have hA (x : K) : F (A x) = A (x ^ p - x) := by change A x ^ p - A x = _; rw [map_sub, map_pow]
  constructor
  · intro H c ⟨x, hx⟩
    change x ^ p - x = ∑ i, c i • a i at hx
    apply H c
    have hz : F ((∑ i, c i • α i) - A x) = 0 := by
      rw [map_sub, hc, hA, hx, sub_self]
    let y := (∑ i, c i • α i) - A x
    have hy : y ^ p = y := sub_eq_zero.mp hz
    let R : (ZMod p)[X] := X ^ p - X
    have hR : R ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.out.one_lt
    let ιL := algebraMap (ZMod p) L
    have hy' : y ∈ (R.map ιL).roots := by
      apply (mem_roots (Polynomial.map_ne_zero hR)).mpr
      simp [R, IsRoot, hy]
    have hmap : (R.map ιL).roots = R.roots.map ιL :=
      (GaloisField.splits_zmod_X_pow_sub_X p).roots_map ιL
    rw [hmap] at hy'
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hy' 
    refine ⟨algebraMap (ZMod p) K r + x, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply, hr]
    exact sub_add_cancel _ _
  · intro H c ⟨x, hx⟩
    apply H c
    refine ⟨x, A.injective ?_⟩
    rw [← hA, hx, hc]
