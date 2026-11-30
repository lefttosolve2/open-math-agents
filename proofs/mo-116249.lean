import OMAStatements.S_mo_116249

open OMA.S_mo_116249

namespace OMA

private theorem determinant_exchange {R : Type*} [CommRing R] {d : ℕ}
    (u v : Fin d → Fin d → R) (j : Fin d) (x : Fin d → R) :
    (Matrix.of v).det * (Matrix.of (Function.update u j x)).det =
      ∑ i, (Matrix.of (Function.update v i x)).det *
        (Matrix.of (Function.update u j (v i))).det := by
  let A := (Matrix.of v).transpose
  let a := (Pi.basisFun R (Fin d)).det
  have hc (i : Fin d) : A.cramer x i = (Matrix.of (Function.update v i x)).det := by
    rw [Matrix.cramer_transpose_apply]
    congr 1
  have hsum : (∑ i, A.cramer x i • v i) = (Matrix.of v).det • x := by
    ext l
    have h := congrFun (Matrix.mulVec_cramer A x) l
    simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
  simp_rw [← hc, ← Pi.basisFun_det_apply]
  change a v • a (Function.update u j x) =
    ∑ i, A.cramer x i • a (Function.update u j (v i))
  simp_rw [← a.map_update_smul]
  rw [← a.map_update_sum, hsum]
  exact congrArg (fun c : R => a (Function.update u j (c • x))) (Pi.basisFun_det_apply v)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_116249.main := by
  classical
  intro R M _ _ _ d p v hv
  constructor
  · intro hp
    let e := Pi.basisFun R (Fin d)
    let q : M →ₗ[R] (Fin d → R) :=
      LinearMap.pi fun i => p.toMultilinearMap.toLinearMap v i
    have hq (x : M) (i : Fin d) : q x i = p (Function.update v i x) := rfl
    let L : (Fin d → R) →ₗ[R] M := e.constr R v
    have hL (i : Fin d) : L (e i) = v i := e.constr_basis R v i
    have hqv (i : Fin d) : q (v i) = e i := by
      ext j
      rw [hq, Pi.basisFun_apply, Pi.single_apply]
      by_cases h : j = i
      · subst j
        simp [hv]
      · simp [h, p.map_update_self v h]
    have hqL : q.comp L = LinearMap.id := by
      apply e.ext
      intro i
      exact (congrArg q (hL i)).trans (hqv i)
    refine ⟨q, fun x => ⟨L x, LinearMap.congr_fun hqL x⟩, ?_⟩
    have hexchange (u : Fin d → M) (j : Fin d) (x : M) :
        p (Function.update u j x) = p (Function.update u j (L (q x))) := by
      have h := hp u v j x
      rw [hv, one_mul] at h
      rw [show L (q x) = ∑ i, q x i • v i by
        simp [L, e, Module.Basis.constr_apply_fintype]]
      rw [p.map_update_sum]
      simpa only [p.map_update_smul, hq, smul_eq_mul] using h
    have hdet : p.compLinearMap L = e.det := by
      have hv' : (p.compLinearMap L) e = 1 := by
        rw [AlternatingMap.compLinearMap_apply, show (fun i => L (e i)) = v from funext hL, hv]
      rw [(p.compLinearMap L).eq_smul_basis_det e, hv', one_smul]
    intro w
    let w' (s : Finset (Fin d)) (i : Fin d) := if i ∈ s then L (q (w i)) else w i
    have hw' (s : Finset (Fin d)) : p (w' s) = p w := by
      induction s using Finset.induction_on with
      | empty => simp [w']
      | insert i s hi ih =>
        have h₁ : Function.update (w' s) i (w i) = w' s := by
          apply Function.update_eq_self_iff.mpr
          simp [w', hi]
        have h₂ : Function.update (w' s) i (L (q (w i))) = w' (insert i s) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [w']
          · simp [w', hj, Function.update_of_ne]
        rw [← h₂, ← hexchange, h₁, ih]
    calc
      p w = p (w' Finset.univ) := (hw' _).symm
      _ = (p.compLinearMap L) (q ∘ w) := by simp [w', AlternatingMap.compLinearMap_apply]
      _ = (Matrix.of (q ∘ w)).det := by rw [hdet, Pi.basisFun_det_apply]
  · rintro ⟨q, _, hq⟩ u w j x
    have hupdate (t : Fin d → M) (i : Fin d) (m : M) :
        q ∘ Function.update t i m = Function.update (q ∘ t) i (q m) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp
      · simp [Function.update_of_ne, hk]
    simp_rw [hq, hupdate]
    exact determinant_exchange (q ∘ u) (q ∘ w) j (q x)
