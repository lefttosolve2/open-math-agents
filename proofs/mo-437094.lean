import OMAStatements.S_mo_437094
import Mathlib

abbrev OMAPn (K G : Type) [CommRing K] := MvPolynomial (G × Fin 2 × Fin 2) K

noncomputable def OMAMx (K G : Type) [CommRing K] (g : G) :
    Matrix (Fin 2) (Fin 2) (OMAPn K G) :=
  Matrix.of fun i j => MvPolynomial.X (g, i, j)

noncomputable def OMARel (K G : Type) [CommRing K] [Group G] : Ideal (OMAPn K G) :=
  Ideal.span ({q | ∃ i j, q = OMAMx K G 1 i j -
      (1 : Matrix (Fin 2) (Fin 2) (OMAPn K G)) i j} ∪
    {q | ∃ g h i j, q = OMAMx K G (g * h) i j - (OMAMx K G g * OMAMx K G h) i j})

lemma omaMapMul {P A F : Type} [CommRing P] [CommRing A] [FunLike F P A] [RingHomClass F P A]
    (f : F) (M N : Matrix (Fin 2) (Fin 2) P) (i j : Fin 2) :
    f ((M * N) i j) = (M.map f * N.map f) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma omaMapOne {P A F : Type} [CommRing P] [CommRing A] [FunLike F P A] [RingHomClass F P A]
    (f : F) (i j : Fin 2) :
    f ((1 : Matrix (Fin 2) (Fin 2) P) i j) = (1 : Matrix (Fin 2) (Fin 2) A) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma omaR1 (K G : Type) [CommRing K] [Group G] (i j : Fin 2) :
    OMAMx K G 1 i j - (1 : Matrix (Fin 2) (Fin 2) (OMAPn K G)) i j ∈ OMARel K G := by
  unfold OMARel
  exact Ideal.subset_span (Set.mem_union_left _ ⟨i, j, rfl⟩)

lemma omaR2 (K G : Type) [CommRing K] [Group G] (g h : G) (i j : Fin 2) :
    OMAMx K G (g * h) i j - (OMAMx K G g * OMAMx K G h) i j ∈ OMARel K G := by
  unfold OMARel
  exact Ideal.subset_span (Set.mem_union_right _ ⟨g, h, i, j, rfl⟩)

lemma omaAux (K : Type) [CommRing K] (G : Type) [Group G] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R),
      ∀ (A : Type) [CommRing A] [Algebra K A] (σ : G →* Matrix.GeneralLinearGroup (Fin 2) A),
        ∃! f : R →ₐ[K] A, ∀ (g : G) (i j : Fin 2),
          f ((ρ g : Matrix (Fin 2) (Fin 2) R) i j) = (σ g : Matrix (Fin 2) (Fin 2) A) i j := by
  have e1 : ∀ i j, Ideal.Quotient.mk (OMARel K G) (OMAMx K G 1 i j) =
      Ideal.Quotient.mk (OMARel K G) ((1 : Matrix (Fin 2) (Fin 2) (OMAPn K G)) i j) :=
    fun i j => Ideal.Quotient.eq.2 (omaR1 K G i j)
  have e2 : ∀ g h i j, Ideal.Quotient.mk (OMARel K G) (OMAMx K G (g * h) i j) =
      Ideal.Quotient.mk (OMARel K G) ((OMAMx K G g * OMAMx K G h) i j) :=
    fun g h i j => Ideal.Quotient.eq.2 (omaR2 K G g h i j)
  let N : G →* Matrix (Fin 2) (Fin 2) (OMAPn K G ⧸ OMARel K G) :=
    { toFun := fun g => (OMAMx K G g).map (Ideal.Quotient.mk (OMARel K G))
      map_one' := Matrix.ext fun i j =>
        (e1 i j).trans (omaMapOne (Ideal.Quotient.mk (OMARel K G)) i j)
      map_mul' := fun g h => Matrix.ext fun i j =>
        (e2 g h i j).trans (omaMapMul (Ideal.Quotient.mk (OMARel K G)) _ _ i j) }
  refine ⟨OMAPn K G ⧸ OMARel K G, inferInstance, inferInstance, MonoidHom.toHomUnits N, ?_⟩
  intro A _ _ σ
  let f₀ : OMAPn K G →ₐ[K] A := MvPolynomial.aeval fun t =>
    ((σ t.1 : Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) t.2.1 t.2.2
  have hX : ∀ g i j, f₀ (OMAMx K G g i j) = (σ g : Matrix (Fin 2) (Fin 2) A) i j :=
    fun g i j => by first | exact MvPolynomial.aeval_X _ _ | simp [f₀, OMAMx]
  have hm : ∀ g, (OMAMx K G g).map f₀ = (σ g : Matrix (Fin 2) (Fin 2) A) :=
    fun g => Matrix.ext fun i j => hX g i j
  have hI : OMARel K G ≤ RingHom.ker f₀ := by
    refine Ideal.span_le.2 ?_
    rintro q (⟨i, j, rfl⟩ | ⟨g, h, i, j, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hX, omaMapOne f₀ i j]
      simp
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hX, omaMapMul f₀, sub_eq_zero]
      simp only [hm, map_mul, Units.val_mul]
  let F := Ideal.Quotient.liftₐ (OMARel K G) f₀ (fun a ha => RingHom.mem_ker.1 (hI ha))
  refine ⟨F, fun g i j => ?_, fun f' hf' => ?_⟩
  · have hF : ∀ x, F (Ideal.Quotient.mk (OMARel K G) x) = f₀ x := fun x => by
      first | rfl | simp [F]
    exact (hF _).trans (hX g i j)
  · have this : f'.comp (Ideal.Quotient.mkₐ K (OMARel K G)) = f₀ :=
      MvPolynomial.algHom_ext fun t => by
        obtain ⟨g, i, j⟩ := t
        exact (hf' g i j).trans (hX g i j).symm
    refine AlgHom.ext fun x => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun this p

theorem OMA.solution : type_of% @OMA.S_mo_437094.main := by
  intro p _
  exact omaAux ℚ_[p] _
