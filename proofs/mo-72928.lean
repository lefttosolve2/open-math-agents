import OMAStatements.S_mo_72928

open OMA.S_mo_72928 in
theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  classical
  intro G _
  let A := Additive (Abelianization G)
  let R := MonoidAlgebra ℤ G
  let I := AugIdeal G
  let Q := I ⧸ augSquare G
  let o := MonoidAlgebra.of ℤ G
  let ε := augmentation G
  let d (g : G) : A := Additive.ofMul (Abelianization.of g)
  let D : R →ₗ[ℤ] A := (Finsupp.linearCombination ℤ d).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have Do (g : G) : D (o g)=d g := by
    change Finsupp.linearCombination ℤ d (Finsupp.single g 1) = _
    simp
  have eo (g : G) : ε (o g)=1 := by simp [ε,o,augmentation]
  have D1 : D 1=0 := by rw [← o.map_one,Do]; change Abelianization.of (1:G) = 1; rw [map_one]
  have prod (x y : R) : D (x*y) = ε x • D y + ε y • D x := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      induction y using MonoidAlgebra.induction_on with
      | of h =>
        change D (o g * o h) = ε (o g) • D (o h) + ε (o h) • D (o g)
        rw [← map_mul,Do,Do,Do,eo,eo,one_smul,one_smul]
        simp [d,add_comm]
      | add x y hx hy =>
        simp only [mul_add,map_add,hx,hy,add_smul,smul_add]
        abel
      | smul n y ih =>
        rw [mul_smul_comm,map_smul,ih,map_smul,map_smul,smul_add,smul_smul,smul_smul]
        simp [smul_eq_mul,mul_comm,smul_smul]
    | add x y hx hy =>
      simp only [add_mul,map_add,hx,hy,add_smul,smul_add]
      abel
    | smul n x ih =>
      rw [smul_mul_assoc,map_smul,ih,map_smul,map_smul,smul_add,smul_smul,smul_smul]
      simp [smul_eq_mul,mul_comm,smul_smul]
  let K := augSquare G
  let π := K.mkQ
  let F : Q →ₗ[ℤ] A := K.liftQ (D.comp (AugIdeal G).subtype) (by
    apply Submodule.span_le.mpr
    rintro z ⟨a,b,he⟩
    change D z.val=0
    rw [he,prod,show ε a.val=0 from a.property,show ε b.val=0 from b.property]
    simp)
  have Fd (g : G) : F (π (delta G g)) = d g := by
    change D (o g - 1)=_
    rw [map_sub,D1,sub_zero,Do]
  let H : G →* Multiplicative Q := {
    toFun := fun g => Multiplicative.ofAdd (π (delta G g))
    map_one' := by
      apply Multiplicative.toAdd.injective
      change π (delta G 1)=0
      rw [show delta G 1=0 by apply Subtype.ext; change o 1 - 1 = 0; rw [map_one,sub_self],map_zero]
    map_mul' := fun g h => by
      apply Multiplicative.toAdd.injective
      change π (delta G (g*h)) = π (delta G g)+π (delta G h)
      rw [← map_add,← sub_eq_zero,← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply Submodule.subset_span
      refine ⟨delta G g,delta G h,?_⟩
      change o (g*h)-1-((o g-1)+(o h-1))=(o g-1)*(o h-1)
      rw [map_mul]
      noncomm_ring }
  let B : A →+ Q := MonoidHom.toAdditiveLeft (Abelianization.lift H)
  have Bd (g : G) : B (d g)=π (delta G g) := rfl
  have rightInv (a : A) : F (B a)=a := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (commutator G) (Additive.toMul a)
    change Abelianization.of g = Additive.toMul a at hg
    rw [show a=d g from congrArg Additive.ofMul hg.symm,Bd,Fd]
  let P : R →ₗ[ℤ] I := ((LinearMap.id : R →ₗ[ℤ] R) -
    ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (1:R)).comp ε.toLinearMap).codRestrict _ (by
      intro x
      change ε (x-ε x • (1:R))=0
      simp)
  have Bo (g : G) : P (o g)=delta G g := by
    apply Subtype.ext
    change o g-ε (o g) • (1:R)=o g-1
    rw [eo,one_smul]
  have BD (x : R) : B (D x)=π (P x) := by
    induction x using MonoidAlgebra.induction_on with
    | of g => change B (D (o g))=π (P (o g)); rw [Do,Bo,Bd]
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul n x ih => simp only [map_smul,map_zsmul,ih]
  have leftInv (x : Q) : B (F x)=x := by
    obtain ⟨a,rfl⟩ := K.mkQ_surjective x
    change B (D a.val)=π a
    rw [BD]
    congr 1
    apply Subtype.ext
    change a.val-ε a.val • (1:R)=a.val
    rw [show ε a.val=0 from a.property,zero_smul,sub_zero]
  exact ⟨{F.toAddMonoidHom with invFun := B, left_inv := leftInv, right_inv := rightInv},Fd⟩
