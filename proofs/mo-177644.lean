import OMAStatements.S_mo_177644
import Mathlib

-- Problem: mo-177644
-- Upstream: https://mathoverflow.net/questions/177644
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_177644

open OMA.S_mo_177644 MvPolynomial

lemma twist_inverse {k : Type*} [Field k] (sigma : k ≃+* k) {m : Nat}
    (f : MvPolynomial (Fin m) k) :
    twistPoly m sigma (twistPoly m sigma.symm f) = f :=
  MvPolynomial.map_leftInverse (f := (sigma : k →+* k))
    (g := (sigma.symm : k →+* k)) sigma.apply_symm_apply f

lemma eval_twist {k : Type*} [Field k] (sigma : k ≃+* k) {m : Nat}
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    sigma (eval P (twistPoly m sigma.symm f)) = eval (sigma ∘ P) f := by
  change (sigma : k →+* k) (eval P (twistPoly m sigma.symm f)) = _
  rw [twistPoly, eval_map, eval₂_comp_right]
  change eval₂ (sigma : k →+* k) (sigma ∘ P) (twistPoly m sigma.symm f) = _
  rw [eval₂_eq_eval_map]
  exact congrArg (eval (sigma ∘ P)) (twist_inverse sigma f)

lemma eval_twist_eq_zero {k : Type*} [Field k] (sigma : k ≃+* k) {m : Nat}
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    eval P (twistPoly m sigma.symm f) = 0 ↔ eval (sigma ∘ P) f = 0 := by
  rw [← eval_twist]
  simp

lemma comap_point {k : Type*} [Field k] (sigma : k ≃+* k) {m : Nat}
    (P : Fin m → k) :
    Ideal.comap (twistPoly m sigma.symm) (pointIdeal P) = pointIdeal (sigma ∘ P) := by
  ext f
  simp only [pointIdeal, Ideal.mem_comap, RingHom.mem_ker]
  exact eval_twist_eq_zero sigma f P

lemma proj_equiv_image {k : Type*} [Field k] (sigma : k ≃+* k) {m : Nat}
    {P Q : Fin m → k} (h : ProjEquiv P Q) : ProjEquiv (sigma ∘ P) (sigma ∘ Q) := by
  obtain ⟨lam, hne, hmul⟩ := h
  refine ⟨sigma lam, by simpa using hne, fun i => ?_⟩
  simp [Function.comp_apply, hmul i, map_mul]

end OMA.Aux_mo_177644

open OMA.S_mo_177644 OMA.Aux_mo_177644 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ sigma m
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨eval_twist sigma, ?_, ?_, ?_⟩,
    ⟨comap_point sigma, ?_, ?_⟩, comap_point sigma.symm⟩
  · intro f
    exact ⟨twist_inverse sigma f, twist_inverse sigma.symm f⟩
  · intro c
    exact map_C _ c
  · intro i
    exact map_X _ i
  · intro f d
    exact ⟨fun h => h.map _, IsHomogeneous.of_map sigma.symm.injective⟩
  · intro idx F P
    change (∀ j, eval P (twistPoly m sigma.symm (F j)) = 0) ↔
      (∀ j, eval (sigma ∘ P) (F j) = 0)
    exact forall_congr' fun j => eval_twist_eq_zero sigma (F j) P
  · intro P
    simp [Function.comp_apply]
  · intro P Q
    refine ⟨proj_equiv_image sigma, fun h => ?_⟩
    simpa [Function.comp_def] using proj_equiv_image sigma.symm h
  · intro P i
    simp [twistPoly, map_sub, map_C]
  · intro idx F
    rw [Set.range_comp' (twistPoly m sigma.symm), ← Ideal.map_span]
    exact Ideal.comap_map_of_bijective (twistPoly m sigma.symm)
      ⟨MvPolynomial.map_injective (sigma.symm : k →+* k) sigma.symm.injective,
        MvPolynomial.map_surjective (sigma.symm : k →+* k) sigma.symm.surjective⟩
