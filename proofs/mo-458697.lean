import OMAStatements.S_mo_458697

open CategoryTheory Opposite OMA.S_mo_458697
open scoped ComplexConjugate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  intro h
  let A := CommRingCat.of ℂ
  have hs (B : FP) : Subsingleton (A ⟶ ι.obj B) := by
    have hb : Algebra.FinitePresentation ℤ (ι.obj B) := B.property
    letI : Algebra.FinitePresentation ℤ (ι.obj B) := hb
    have hft : Algebra.FiniteType ℤ (ι.obj B) := inferInstance
    obtain ⟨n,φ,hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
    letI : Countable (Fin n →₀ ℕ) :=
      (Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ (Fin n → ℕ)).injective.countable
    letI : Countable (MvPolynomial (Fin n) ℤ) :=
      ((Finsupp.graph_injective (Fin n →₀ ℕ) ℤ).comp AddMonoidAlgebra.coeff_injective).countable
    letI : Countable (ι.obj B) := hφ.countable
    constructor
    intro f g
    rcases subsingleton_or_nontrivial (ι.obj B) with hf | hf
    · exact CommRingCat.hom_ext (RingHom.ext fun x => hf.elim _ _)
    · haveI := hf
      exact (not_countable_complex (Set.countable_univ_iff.mpr
        (f.hom.injective.countable))).elim
  let c : A ⟶ A := CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom
  have he : F.map (𝟙 (op A)) = F.map c.op := by
    apply NatTrans.ext
    funext B
    apply ConcreteCategory.hom_ext (CC := fun X : Type => X)
    intro f
    exact (hs B).elim _ _
  have hc := h.2.map_injective he
  have hi := congrArg (fun (g : op A ⟶ op A) => g.unop.hom Complex.I) hc
  have hII : Complex.I = -Complex.I := by simpa [c,A] using hi
  have hIm := congrArg Complex.im hII
  norm_num at hIm
