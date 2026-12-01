import OMAStatements.S_mo_328687

namespace PolytopeProduct

open Set Function OMA.S_mo_328687

def blocks (m t : ℕ) : Vec (m * t) ≃ₗ[ℝ] (Fin m → Vec t) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv x := by
    funext i j
    change x (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = x i j
    rw [finProdFinEquiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma combine (m t v h : ℕ) (hv : 0 < v) (P : Fin m → Set (Vec t))
    (hP : ∀ i, Polytope (P i) ∧ ((P i).extremePoints ℝ).encard = v ∧
      HalfspaceDescription (P i) h) :
    ∃ (d q : ℕ) (Q : Set (Vec d))
      (assemble : (Fin m → Vec t) →ₗ[ℝ] Vec d),
      d ≤ 1 * t * m ∧ q ≤ 1 * h * v * m ∧
      Polytope Q ∧ HalfspaceDescription Q q ∧
      (v : ℝ) ^ (1 * (m : ℝ)) ≤ ((Q.extremePoints ℝ).ncard : ℝ) ∧
      Injective assemble ∧
      ∀ x ∈ Q, ∃ y : Fin m → Vec t, assemble y = x ∧ ∀ i, y i ∈ P i := by
  classical
  let L := blocks m t
  let Q := L.symm '' univ.pi P
  choose V hV using fun i => (hP i).1.2
  choose y hy using fun i => (hP i).1.1
  let W := univ.pi fun i => (V i : Set (Vec t))
  have hW : W.Finite := Set.Finite.pi (fun i => (V i).finite_toSet)
  have hHull : convexHull ℝ W = univ.pi P :=
    (convexHull_pi univ _).trans
      (congrArg (fun S : Fin m → Set (Vec t) => univ.pi S) (funext hV).symm)
  have hPoly : Polytope Q := by
    refine ⟨⟨L.symm y, mem_image_of_mem _ (mem_univ_pi.mpr hy)⟩, (hW.image L.symm).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    change L.symm '' univ.pi P = convexHull ℝ (L.symm '' W)
    exact (congrArg (fun S => L.symm '' S) hHull.symm).trans
      (L.symm.toLinearMap.image_convexHull W)
  have hVert : ((Q.extremePoints ℝ).ncard) = v ^ m := by
    rw [ncard_def]
    unfold Q
    rw [← image_extremePoints L.symm, L.symm.injective.encard_image, extremePoints_pi,
      encard_pi_eq_prod_encard]
    simp only [fun i => (hP i).2.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
  have hDesc : HalfspaceDescription Q (m * h) := by
    choose a b hab using fun i => (hP i).2.2
    let e : Fin (m * h) ≃ Fin m × Fin h := finProdFinEquiv.symm
    refine ⟨fun k => (a (e k).1 (e k).2).comp
      ((LinearMap.proj (e k).1).comp L.toLinearMap), fun k => b (e k).1 (e k).2, ?_⟩
    ext x
    change x ∈ L.symm '' univ.pi P ↔ ∀ k, a (e k).1 (e k).2 (L x (e k).1) ≤ b (e k).1 (e k).2
    constructor
    · rintro ⟨z, hz, rfl⟩ k
      have hpz := mem_univ_pi.mp hz (e k).1
      rw [hab (e k).1] at hpz
      simpa only [LinearEquiv.apply_symm_apply] using hpz (e k).2
    · intro hx
      refine ⟨L x, mem_univ_pi.mpr ?_, L.symm_apply_apply x⟩
      intro i
      rw [hab i]
      intro j
      simpa only [Equiv.apply_symm_apply] using hx (e.symm (i, j))
  refine ⟨m * t, m * h, Q, L.symm.toLinearMap, ?_, ?_, hPoly, hDesc, ?_,
    L.symm.injective, ?_⟩
  · simp [mul_comm]
  · calc
      m*h = h*m := mul_comm _ _
      _ ≤ (1*h*v)*m := by
        have hh : h ≤ h * v := by
          simpa only [mul_one] using Nat.mul_le_mul_left h (show 1 ≤ v from hv)
        simpa only [one_mul] using Nat.mul_le_mul_right m hh
  · rw [hVert, one_mul, Real.rpow_natCast, Nat.cast_pow]
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨z, rfl, mem_univ_pi.mp hz⟩

end PolytopeProduct

theorem OMA.solution : type_of% @OMA.S_mo_328687.main := by
  refine ⟨1, 1, 1, 1, by norm_num, by decide, by decide, ?_⟩
  intro m t v h _ hv P hP
  exact PolytopeProduct.combine m t v h hv P hP
