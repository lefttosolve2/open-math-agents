import OMAStatements.S_mo_285676
open OMA.S_mo_285676
theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q h f hf x
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let D := fderiv ℝ f (q.symm x)
  let G := LinearMap.toContinuousLinearMap ((ρ (g : CliffordAlgebra _)).restrictScalars ℝ)
  let Q := q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : HasFDerivAt f D (q.symm x) := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc := (G.hasFDerivAt (x := f (q.symm x))).comp x (hd.comp x (Q.hasFDerivAt (x := x)))
  let C := ρ.toLinearMap.comp (CliffordAlgebra.ι (euclideanQuadratic n))
  change (∑ j, C (b j) (fderiv ℝ (fun y => G (f (Q y))) x (b j))) = G (∑ k, C (b k) (D (b k)))
  rw [show fderiv ℝ (fun y => G (f (Q y))) x = _ from hc.fderiv]
  change (∑ j, C (b j) (G (D (q.symm (b j))))) = _
  let a := fun (j k : Fin n) => (b.repr (q.symm (b j))) k
  have ha (j) : ∑ k, a j k • b k = q.symm (b j) := b.sum_repr _
  have hb (k) : ∑ j, a j k • b j = q (b k) := by
    convert b.sum_repr (q (b k)) using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    dsimp only [a]
    rw [b.repr_apply_apply, b.repr_apply_apply, ← q.inner_map_map, q.apply_symm_apply, real_inner_comm]
  have step (j) : C (b j) (G (D (q.symm (b j)))) = ∑ k, a j k • C (b j) (G (D (b k))) := by
    rw [← ha]
    change ((C (b j)).restrictScalars ℝ) _ = _
    simp only [map_sum, map_smul, LinearMap.restrictScalars_apply]
  simp_rw [step]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hk := congrArg (fun t => ρ t (D (b k))) (h (b k))
  simp only [map_mul, Module.End.mul_apply] at hk
  apply Eq.trans _ hk
  change _ = C (q (b k)) (G (D (b k)))
  rw [← hb]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
