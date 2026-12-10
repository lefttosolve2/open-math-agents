import OMAStatements.S_mo_329982
import Mathlib

-- Problem: mo-329982
-- Upstream: https://mathoverflow.net/questions/329982
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_329982

open TensorProduct Module

theorem first : OMA.S_mo_329982.part1_pid_fg_projective_tensor_free := by
  intro R P _ _ _ _ _ _ _ _
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := P)
  refine ⟨R, inferInstance, inferInstance, n, inferInstance, inferInstance, ?_, ⟨TensorProduct.rid R P ≪≫ₗ b.equivFun⟩⟩
  by_contra h
  have hn : n = 0 := by omega
  subst n
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  exact hpq (b.equivFun.injective (Subsingleton.elim _ _))

theorem second : OMA.S_mo_329982.part2_tensor_rank_one_fg_projective := by
  intro R P Q _ _ _ _ _ ⟨e⟩
  let : Module.Invertible R P := Module.Invertible.left (e ≪≫ₗ LinearEquiv.funUnique (Fin 1) R R)
  exact ⟨inferInstance, inferInstance⟩

theorem third : OMA.S_mo_329982.part3_domain_rank_divisibility := by
  intro R P Q _ _ _ _ _ _ d hd ⟨e⟩
  let K := FractionRing R
  let f : ((K ⊗[R] P) ⊗[K] (K ⊗[R] Q)) ≃ₗ[K] (Fin d → K) :=
    AlgebraTensorModule.cancelBaseChange R K K (K ⊗[R] P) Q ≪≫ₗ
    AlgebraTensorModule.assoc R R K K P Q ≪≫ₗ
    e.baseChange R K _ _ ≪≫ₗ TensorProduct.piScalarRight R K K (Fin d)
  have hf := f.finrank_eq
  simpa using hf

variable {R : Type} [CommRing R]

noncomputable def idealPrincipalEquiv (I : Ideal R) (a : R)
    (h : I = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) : R ≃ₗ[R] I := by
  have hmem : a ∈ I := by rw [h]; exact Ideal.subset_span (Set.mem_singleton a)
  let f : R →ₗ[R] I :=
    { toFun := fun r => r • (⟨a, hmem⟩ : I)
      map_add' := fun x y => add_smul x y _
      map_smul' := fun x y => mul_smul x y _ }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have he : x * a = y * a := congrArg Subtype.val hxy
    have hz : (x - y) * a = 0 := by rw [sub_mul, he, sub_self]
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp ha _ hz)
  · intro z
    have hz : (z : R) ∈ Ideal.span {a} := h ▸ z.property
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨w, Subtype.ext (by change w * a = (z : R); rw [mul_comm, ← hw])⟩

noncomputable def idealTensorEquiv (I J : Ideal R) (x : I) (y : J)
    (hxy : (x : R) + (y : R) = 1) : (I ⊗[R] J) ≃ₗ[R] ↥(I * J) := by
  let m : I →ₗ[R] J →ₗ[R] ↥(I * J) :=
    { toFun := fun i =>
        { toFun := fun j => ⟨(i : R) * (j : R), Ideal.mul_mem_mul i.property j.property⟩
          map_add' := by intro j k; apply Subtype.ext; exact mul_add _ _ _
          map_smul' := by intro r j; apply Subtype.ext; change _ * (r * _) = r * (_ * _); ring }
      map_add' := by intro i k; ext j; exact add_mul _ _ _
      map_smul' := by intro r i; ext j; change (r * _) * _ = r * (_ * _); ring }
  let f := TensorProduct.lift m
  let l : ↥(I * J) →ₗ[R] I := (I * J).subtype.codRestrict I (fun z => Ideal.mul_le_left z.property)
  let r : ↥(I * J) →ₗ[R] J := (I * J).subtype.codRestrict J (fun z => Ideal.mul_le_right z.property)
  let g : ↥(I * J) →ₗ[R] (I ⊗[R] J) :=
    (TensorProduct.mk R I J x).comp r +
      (TensorProduct.comm R J I).toLinearMap.comp ((TensorProduct.mk R J I y).comp l)
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · ext z
    change (x : R) * (z : R) + (z : R) * (y : R) = (z : R)
    linear_combination (z : R) * hxy
  · ext i j
    change x ⊗ₜ[R] (⟨(i : R) * (j : R), _⟩ : J) + (⟨(i : R) * (j : R), _⟩ : I) ⊗ₜ[R] y = i ⊗ₜ[R] j
    have h₁ : (⟨(i : R) * (j : R), Ideal.mul_le_right (Ideal.mul_mem_mul i.property j.property)⟩ : J) = (i : R) • j := rfl
    have h₂ : (⟨(i : R) * (j : R), Ideal.mul_le_left (Ideal.mul_mem_mul i.property j.property)⟩ : I) = (j : R) • i := Subtype.ext (mul_comm _ _)
    rw [h₁, h₂, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul (j : R)]
    have h₃ : (i : R) • x = (x : R) • i := Subtype.ext (mul_comm _ _)
    have h₄ : (j : R) • y = (y : R) • j := Subtype.ext (mul_comm _ _)
    rw [h₃, h₄, TensorProduct.smul_tmul, ← TensorProduct.tmul_add, ← add_smul, hxy, one_smul]


noncomputable def idealPairEquiv (I J : Ideal R) (x : I) (y : J)
    (hxy : (x : R) + (y : R) = 1) : (I × J) ≃ₗ[R] (R × ↥(I * J)) := by
  let f : I × J →ₗ[R] R × ↥(I * J) :=
    { toFun := fun p => ((p.1 : R) + (p.2 : R),
        ⟨(p.1 : R) * (y : R) - (x : R) * (p.2 : R),
          (I * J).sub_mem (Ideal.mul_mem_mul p.1.property y.property)
            (Ideal.mul_mem_mul x.property p.2.property)⟩)
      map_add' := by
        intro p q
        apply Prod.ext
        · change (p.1 : R) + (q.1 : R) + ((p.2 : R) + (q.2 : R)) =
            (p.1 : R) + (p.2 : R) + ((q.1 : R) + (q.2 : R))
          ring
        · apply Subtype.ext
          change ((p.1 : R) + (q.1 : R)) * (y : R) -
            (x : R) * ((p.2 : R) + (q.2 : R)) =
            (p.1 : R) * (y : R) - (x : R) * (p.2 : R) +
              ((q.1 : R) * (y : R) - (x : R) * (q.2 : R))
          ring
      map_smul' := by
        intro r p
        apply Prod.ext
        · change r * (p.1 : R) + r * (p.2 : R) = r * ((p.1 : R) + (p.2 : R))
          ring
        · apply Subtype.ext
          change (r * (p.1 : R)) * (y : R) - (x : R) * (r * (p.2 : R)) =
            r * ((p.1 : R) * (y : R) - (x : R) * (p.2 : R))
          ring }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have h₁ : (p.1 : R) + (p.2 : R) = (q.1 : R) + (q.2 : R) := congrArg Prod.fst hpq
    have h₂ : (p.1 : R) * (y : R) - (x : R) * (p.2 : R) =
        (q.1 : R) * (y : R) - (x : R) * (q.2 : R) := congrArg (fun z => (z.2 : R)) hpq
    apply Prod.ext
    · apply Subtype.ext
      linear_combination (x : R) * h₁ + h₂ - ((p.1 : R) - (q.1 : R)) * hxy
    · apply Subtype.ext
      linear_combination (y : R) * h₁ - h₂ - ((p.2 : R) - (q.2 : R)) * hxy
  · intro ⟨r, z⟩
    let p : I := r • x + ⟨z, Ideal.mul_le_left z.property⟩
    let q : J := r • y - ⟨z, Ideal.mul_le_right z.property⟩
    refine ⟨(p, q), Prod.ext ?_ ?_⟩
    · change r * (x : R) + (z : R) + (r * (y : R) - (z : R)) = r
      linear_combination r * hxy
    · apply Subtype.ext
      change (r * (x : R) + (z : R)) * (y : R) -
        (x : R) * (r * (y : R) - (z : R)) = (z : R)
      linear_combination (z : R) * hxy

noncomputable def fourEquiv : (R × (R × R) × R) ≃ₗ[R] (Fin 4 → R) where
  toFun := fun p => ![p.1, p.2.1.1, p.2.1.2, p.2.2]
  invFun := fun f => (f 0, (f 1, f 2), f 3)
  left_inv := by intro p; simp
  right_inv := by intro f; funext i; fin_cases i <;> rfl
  map_add' := by intro p q; funext i; fin_cases i <;> rfl
  map_smul' := by intro r p; funext i; fin_cases i <;> rfl

theorem fourth : OMA.S_mo_329982.part4_higher_rank_comaximal_invertible := by
  intro R _ I J a hsup hmul ha
  have hone : (1 : R) ∈ I ⊔ J := by rw [hsup]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hone
  let xI : I := ⟨x, hx⟩
  let yJ : J := ⟨y, hy⟩
  let e := idealPrincipalEquiv (I * J) a hmul ha
  let e' := idealPrincipalEquiv (J * I) a (by rwa [mul_comm]) ha
  let f : (I ⊗[R] J) ≃ₗ[R] R := idealTensorEquiv I J xI yJ hxy ≪≫ₗ e.symm
  let g : (J × I) ≃ₗ[R] (R × R) :=
    idealPairEquiv J I yJ xI (by simpa [add_comm] using hxy) ≪≫ₗ
      (LinearEquiv.refl R R).prodCongr e'.symm
  refine ⟨TensorProduct.prodLeft R R R I (R × J) ≪≫ₗ
    (TensorProduct.prodRight R R R R J).prodCongr (TensorProduct.prodRight R R I R J) ≪≫ₗ
    ((TensorProduct.lid R R).prodCongr (TensorProduct.lid R J)).prodCongr
      ((TensorProduct.rid R I).prodCongr f) ≪≫ₗ
    LinearEquiv.prodAssoc R R J (I × R) ≪≫ₗ
    (LinearEquiv.refl R R).prodCongr (LinearEquiv.prodAssoc R J I R).symm ≪≫ₗ
    (LinearEquiv.refl R R).prodCongr (g.prodCongr (LinearEquiv.refl R R)) ≪≫ₗ
    fourEquiv⟩

end OMA.Aux_mo_329982

theorem OMA.solution : type_of% @OMA.S_mo_329982.main := by
  exact ⟨OMA.Aux_mo_329982.first, OMA.Aux_mo_329982.second,
    OMA.Aux_mo_329982.third, OMA.Aux_mo_329982.fourth⟩
