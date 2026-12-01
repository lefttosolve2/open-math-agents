import OMAStatements.S_mo_328687

/-!
Independent verification of the standard Cartesian-product construction.
The product strategy is already stated by @joaonevess in PR106070.
Source: VS., MathOverflow328687 (CC BY-SA, unrefereed, no DOI).
No mathematical novelty or copying of an external Lean proof is claimed.
The output has dimension m*t, m*h halfspaces and exactly v^m extreme points.
Mathlib convex-hull and extreme-point ingredients are credited in the PR body.
-/

namespace D8Polytope
open OMA.S_mo_328687 Set

noncomputable def assembly (m t : ℕ) : (Fin m → Vec t) ≃ₗ[ℝ] Vec (m*t) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Vec,Module.finrank_pi_fintype,Module.finrank_pi])

lemma product_polytope (m t : ℕ) (P : Fin m → Set (Vec t))
    (hP : ∀ i, Polytope (P i)) :
    Polytope (assembly m t '' univ.pi P) := by
  classical
  choose p hp using fun i => (hP i).1
  choose V hV using fun i => (hP i).2
  refine ⟨⟨assembly m t p,⟨p,by simpa using hp,rfl⟩⟩,?_⟩
  let W := Fintype.piFinset V
  refine ⟨W.image (assembly m t),?_⟩
  have hprod : univ.pi P=convexHull ℝ (W : Set (Fin m → Vec t)) := by
    rw [Fintype.coe_piFinset,convexHull_pi]
    simp_rw [← hV]
  rw [hprod,Finset.coe_image]
  exact (assembly m t).toLinearMap.image_convexHull _

lemma product_extreme_card (m t v : ℕ) (P : Fin m → Set (Vec t))
    (hv : ∀ i, ((P i).extremePoints ℝ).encard=v) :
    ((assembly m t '' univ.pi P).extremePoints ℝ).ncard=v^m := by
  have hc : ((assembly m t '' univ.pi P).extremePoints ℝ).encard=(v : ℕ∞)^m := by
    rw [← image_extremePoints (assembly m t),
      (assembly m t).injective.encard_image,extremePoints_pi,encard_pi_eq_prod_encard]
    simp_rw [hv]
    simp
  rw [ncard_def,hc,← Nat.cast_pow,ENat.toNat_natCast]

end D8Polytope

namespace D8Polytope
open OMA.S_mo_328687 Set

lemma product_halfspaces (m t h : ℕ) (P : Fin m → Set (Vec t))
    (hP : ∀ i, HalfspaceDescription (P i) h) :
    HalfspaceDescription (assembly m t '' univ.pi P) (m*h) := by
  classical
  choose a b hab using hP
  let e : Fin (m*h) ≃ Fin m × Fin h := finProdFinEquiv.symm
  refine ⟨fun k => (a (e k).1 (e k).2).comp
      ((LinearMap.proj (e k).1).comp (assembly m t).symm.toLinearMap),
    fun k => b (e k).1 (e k).2,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ k
    have hi := hy (e k).1 (mem_univ _)
    rw [hab (e k).1] at hi
    change a (e k).1 (e k).2 ((assembly m t).symm (assembly m t y) (e k).1) ≤
      b (e k).1 (e k).2
    rw [LinearEquiv.symm_apply_apply]
    exact hi (e k).2
  · intro hx
    change ∀ k, a (e k).1 (e k).2 ((assembly m t).symm x (e k).1) ≤
      b (e k).1 (e k).2 at hx
    refine ⟨(assembly m t).symm x,?_,(assembly m t).apply_symm_apply x⟩
    intro i hi
    rw [hab i]
    intro j
    simpa only [Equiv.apply_symm_apply] using hx (e.symm (i,j))

lemma full :
    ∃ (c : ℝ) (A B m₀ : ℕ), 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (m t v h : ℕ), m₀ ≤ m → 0 < v →
        ∀ P : Fin m → Set (Vec t),
          (∀ i, Polytope (P i) ∧ ((P i).extremePoints ℝ).encard = v ∧
            HalfspaceDescription (P i) h) →
          ∃ (d q : ℕ) (Q : Set (Vec d))
            (assemble : (Fin m → Vec t) →ₗ[ℝ] Vec d),
            d ≤ B * t * m ∧ q ≤ A * h * v * m ∧
            Polytope Q ∧ HalfspaceDescription Q q ∧
            (v : ℝ) ^ (c * (m : ℝ)) ≤ ((Q.extremePoints ℝ).ncard : ℝ) ∧
            Function.Injective assemble ∧
            ∀ x ∈ Q, ∃ y : Fin m → Vec t, assemble y = x ∧ ∀ i, y i ∈ P i
    := by
  refine ⟨1,1,1,0,by norm_num,by norm_num,by norm_num,?_⟩
  intro m t v h hm hv P hP
  refine ⟨m*t,m*h,assembly m t '' univ.pi P,(assembly m t).toLinearMap,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Nat.mul_comm]
  · have hv1 : 1≤v := by omega
    calc
      m*h = (h*m)*1 := by ring
      _ ≤ (h*m)*v := Nat.mul_le_mul_left _ hv1
      _ = 1*h*v*m := by ring
  · exact product_polytope m t P (fun i => (hP i).1)
  · exact product_halfspaces m t h P (fun i => (hP i).2.2)
  · rw [product_extreme_card m t v P (fun i => (hP i).2.1)]
    simp [Real.rpow_natCast]
  · exact (assembly m t).injective
  · rintro x ⟨y,hy,rfl⟩
    exact ⟨y,rfl,fun i => hy i (mem_univ i)⟩

end D8Polytope


theorem OMA.solution : type_of% @OMA.S_mo_328687.main := by
  exact D8Polytope.full
