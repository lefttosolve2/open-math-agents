import OMAStatements.S_mo_177644
import Mathlib.RingTheory.Ideal.Maps

open OMA.S_mo_177644

namespace OMA.P_mo_177644

theorem eval_twist {k : Type*} [Field k] {m : Nat} (s : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    s (MvPolynomial.eval P (twistPoly m s.symm f)) = MvPolynomial.eval (s ∘ P) f := by
  change (s : k →+* k) (MvPolynomial.eval P (MvPolynomial.map (s.symm : k →+* k) f)) = _
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_map, RingEquiv.comp_symm]
  rfl

theorem eval_twist_zero {k : Type*} [Field k] {m : Nat} (s : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    MvPolynomial.eval P (twistPoly m s.symm f) = 0 ↔ MvPolynomial.eval (s ∘ P) f = 0 := by
  rw [← eval_twist s f P]
  constructor
  · intro h
    exact (congrArg s h).trans s.map_zero
  · intro h
    exact s.injective (h.trans s.map_zero.symm)

theorem comap_point {k : Type*} [Field k] {m : Nat} (s : k ≃+* k) (P : Fin m → k) :
    Ideal.comap (twistPoly m s.symm) (pointIdeal P) = pointIdeal (s ∘ P) := by
  ext f
  rw [Ideal.mem_comap, pointIdeal, pointIdeal, RingHom.mem_ker, RingHom.mem_ker]
  exact eval_twist_zero s f P

end OMA.P_mo_177644

open OMA.P_mo_177644

theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ sigma m
  have hleft : Function.LeftInverse (twistPoly m sigma) (twistPoly m sigma.symm) := by
    intro f
    simp only [twistPoly, MvPolynomial.map_map, RingEquiv.comp_symm, MvPolynomial.map_id]
  have hright : Function.RightInverse (twistPoly m sigma) (twistPoly m sigma.symm) := by
    intro f
    simp only [twistPoly, MvPolynomial.map_map, RingEquiv.symm_comp, MvPolynomial.map_id]
  refine ⟨⟨fun f => ⟨hleft f, hright f⟩, ?_, ?_, ?_⟩,
    ⟨eval_twist sigma, ?_, ?_, ?_⟩, ⟨comap_point sigma, ?_, ?_⟩, ?_⟩
  · intro c
    simp [twistPoly]
  · intro i
    simp [twistPoly]
  · intro f d
    exact ⟨fun h => h.map (sigma.symm : k →+* k),
      MvPolynomial.IsHomogeneous.of_map sigma.symm.injective⟩
  · intro idx F P
    change (∀ j, MvPolynomial.eval P (twistPoly m sigma.symm (F j)) = 0) ↔
      (∀ j, MvPolynomial.eval (sigma ∘ P) (F j) = 0)
    exact forall_congr' (fun j => eval_twist_zero sigma (F j) P)
  · intro P
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, fun h => hi (sigma.injective (h.trans sigma.map_zero.symm))⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, fun h => hi ((congrArg sigma h).trans sigma.map_zero)⟩
  · intro P Q
    constructor
    · rintro ⟨a, ha, heq⟩
      refine ⟨sigma a, fun h => ha (sigma.injective (h.trans sigma.map_zero.symm)), ?_⟩
      intro i
      simp [Function.comp_apply, heq i, map_mul]
    · rintro ⟨a, ha, heq⟩
      refine ⟨sigma.symm a, fun h => ha (sigma.symm.injective (h.trans sigma.symm.map_zero.symm)), ?_⟩
      intro i
      simpa only [Function.comp_apply, map_mul, RingEquiv.symm_apply_apply] using
        congrArg sigma.symm (heq i)
  · intro P i
    simp [twistPoly]
  · intro idx F
    have hbij : Function.Bijective (twistPoly m sigma.symm) :=
      ⟨hleft.injective, hright.surjective⟩
    have hmap : Ideal.map (twistPoly m sigma.symm) (Ideal.span (Set.range F)) =
        Ideal.span (Set.range (fun j => twistPoly m sigma.symm (F j))) := by
      rw [Ideal.map_span]
      congr 1
      ext f
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨F j, ⟨j, rfl⟩, rfl⟩
    rw [← hmap, Ideal.comap_map_of_bijective _ hbij]
  · intro P
    simpa only [RingEquiv.symm_symm] using comap_point sigma.symm P
