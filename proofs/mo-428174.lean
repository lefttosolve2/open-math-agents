import OMAStatements.S_mo_428174

open scoped nonZeroDivisors NumberField
open Module

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n v hv I b e
  classical
  dsimp only
  let d := Module.finrank ℚ K
  let coeff (c : Fin n × Fin d → ℤ) (i : Fin n) : I i :=
    (b i).equivFun.symm (fun j => c (i,j))
  let Z : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ :=
    fun r p => e.repr ((b p.1 p.2 : K) * v p.1 r.1) r.2
  have row (c : Fin n × Fin d → ℤ) (r : Fin m × Fin d) :
      (Z.mulVec (fun p => (c p : ℚ))) r =
        e.repr ((∑ i, (coeff c i : K) • v i) r.1) r.2 := by
    have expand (i : Fin n) : (coeff c i : K) =
        ∑ j, (c (i,j)) • (b i j : K) := by
      change (((I i : Submodule (𝓞 K) K).subtype) ((b i).equivFun.symm _)) = _
      rw [Basis.equivFun_symm_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact map_zsmul _ _ _
    simp only [Z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, expand, Finset.sum_mul, smul_mul_assoc, map_sum,
      Finsupp.finset_sum_apply, map_zsmul, Finsupp.smul_apply]
    simp only [zsmul_eq_mul, mul_comm]
  have coord (c : Fin n × Fin d → ℤ) (y : Fin m → K) :
      (∀ r : Fin m × Fin d, (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (y r.1) r.2) ↔
      ∑ i, (coeff c i : K) • v i = y := by
    constructor
    · intro h
      funext u
      apply e.repr.injective
      ext j
      exact (row c (u,j)).symm.trans (h (u,j))
    · intro h r
      rw [row, h]
  intro y
  constructor
  · rintro ⟨a, ha⟩
    let c : Fin n × Fin d → ℤ := fun p => (b p.1).equivFun (a p.1) p.2
    have hc (i : Fin n) : coeff c i = a i := (b i).equivFun.symm_apply_apply (a i)
    refine ⟨c, (coord c y).mpr (by simpa only [hc] using ha), ?_⟩
    intro t ht
    have h := Fintype.linearIndependent_iffₛ.mp hv _ _ (((coord t y).mp ht).trans ha.symm)
    funext p
    have hi : coeff t p.1 = a p.1 := Subtype.ext (h p.1)
    have hh := congrArg (fun x : I p.1 => (b p.1).equivFun x p.2) hi
    simpa only [coeff, LinearEquiv.apply_symm_apply] using hh
  · rintro ⟨c, hc, _⟩
    exact ⟨coeff c, (coord c y).mp hc⟩
