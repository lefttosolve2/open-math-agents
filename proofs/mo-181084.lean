import OMAStatements.S_mo_181084

open OMA.S_mo_181084
open scoped BigOperators TensorProduct Polynomial

namespace OMA.P_mo_181084

theorem project_mul {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {n : ℕ} (x : Tensor k A n) (a : symmetric k A n) :
    project k A n (x * a) = project k A n x * a := by
  apply Subtype.ext
  have ha (σ) : permute k A n σ a = (a : Tensor k A n) := a.property σ
  change average k A n (x * a) = average k A n x * a
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_mul, ha, smul_mul_assoc, Finset.sum_mul]

theorem contract {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {n : ℕ} (I : Ideal (symmetric k A n)) (hI : I.IsMaximal) :
    ∃ J : Ideal (Tensor k A n), J.IsMaximal ∧
      J.comap (symmetric k A n).val.toRingHom = I := by
  classical
  let K : Ideal (Tensor k A n) :=
    { carrier := {x | ∀ y, project k A n (y * x) ∈ I}
      zero_mem' := by simp
      add_mem' := by
        intro x z hx hz y
        rw [mul_add, map_add]
        exact I.add_mem (hx y) (hz y)
      smul_mem' := by
        intro r x hx y
        simpa only [smul_eq_mul, mul_assoc] using hx (y * r) }
  have hp : project k A n 1 = 1 := by
    apply Subtype.ext
    change average k A n 1 = 1
    have hc : (Fintype.card (Equiv.Perm (Fin n)) : k) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [average, weight]
    rw [Algebra.smul_def, ← map_natCast (algebraMap k (Tensor k A n)),
      ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hK : K ≠ ⊤ := by
    intro h
    have h1 : (1 : Tensor k A n) ∈ K := h ▸ trivial
    have hh : project k A n (1 * 1) ∈ I := h1 1
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (by simpa only [one_mul, hp] using hh))
  obtain ⟨J, hJ, hKJ⟩ := K.exists_le_maximal hK
  refine ⟨J, hJ, (hI.eq_of_le (Ideal.comap_ne_top _ hJ.ne_top) ?_).symm⟩
  intro a ha
  apply hKJ
  intro y
  change project k A n (y * (a : Tensor k A n)) ∈ I
  rw [project_mul]
  exact I.mul_mem_left _ ha

noncomputable def localEval {F : Type*} [Field F] [Algebra ℚ F] (z : F)
    (hz : ∀ p : ℚ[X], p ∉ atZero → Polynomial.aeval z p ≠ 0) :
    LocalPolynomial →ₐ[ℚ] F :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl)
    (f := Polynomial.aeval z) fun p ↦ isUnit_iff_ne_zero.mpr
      (hz p (Ideal.mem_primeCompl_iff.mp p.property))

theorem localEval_poly {F : Type*} [Field F] [Algebra ℚ F] (z : F) (hz) (p : ℚ[X]) :
    localEval z hz (algebraMap ℚ[X] LocalPolynomial p) = Polynomial.aeval z p :=
  IsLocalization.lift_eq _ _

noncomputable def atOrigin : LocalPolynomial →ₐ[ℚ] ℚ :=
  localEval 0 fun p hp h ↦ hp (RingHom.mem_ker.mpr h)

theorem algToRat_surj {B : Type*} [Semiring B] [Algebra ℚ B] (f : B →ₐ[ℚ] ℚ) :
    Function.Surjective f := fun r ↦ ⟨algebraMap ℚ B r, by simpa using f.commutes r⟩

theorem local_simple (V : Type*) [AddCommGroup V] [Module ℚ V] [Module LocalPolynomial V]
    [IsScalarTower ℚ LocalPolynomial V] :
    IsSimpleModule LocalPolynomial V ↔
      ∃ e : V ≃ₗ[ℚ] ℚ, ∀ a v, e (a • v) = atOrigin a * e v := by
  constructor
  · intro h
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp h
    have hi : I = RingHom.ker atOrigin :=
      (IsLocalRing.eq_maximalIdeal hI).trans
        (IsLocalRing.ker_eq_maximalIdeal _ (algToRat_surj atOrigin)).symm
    subst I
    let f := Ideal.quotientKerAlgEquivOfSurjective (algToRat_surj atOrigin)
    refine ⟨(e.restrictScalars ℚ).trans f.toLinearEquiv, ?_⟩
    intro a v
    change f (e (a • v)) = _
    rw [map_smul]
    change f (Ideal.Quotient.mk _ a * e v) = _
    rw [map_mul, Ideal.quotientKerAlgEquivOfSurjective_mk]
    rfl
  · rintro ⟨e, he⟩
    letI : RingHomSurjective atOrigin.toRingHom := ⟨algToRat_surj atOrigin⟩
    let f : V →ₛₗ[atOrigin.toRingHom] ℚ := ⟨e.toAddMonoidHom, he⟩
    exact (f.isSimpleModule_iff_of_bijective e.bijective).mpr inferInstance

noncomputable def tensorEval {F : Type*} [Field F] [Algebra ℚ F]
    (q : Fin 2 → LocalPolynomial →ₐ[ℚ] F) : Tensor ℚ LocalPolynomial 2 →ₐ[ℚ] F :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) F).compLinearMap fun i ↦ (q i).toLinearMap)
    (by simp [MultilinearMap.mkPiAlgebra_apply])
    (by intros; simp [MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

theorem tensorEval_tprod {F : Type*} [Field F] [Algebra ℚ F]
    (q : Fin 2 → LocalPolynomial →ₐ[ℚ] F) (x : LocalPolynomial) :
    tensorEval q (PiTensorProduct.tprod ℚ fun _ ↦ x) = q 0 x * q 1 x := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ _) = _
  rw [PiTensorProduct.lift.tprod]
  simp [tensorEval, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

theorem eval_ne_zero {F : Type*} [Field F] [Algebra ℚ F] {z : F} (hz : Transcendental ℚ z)
    (p : ℚ[X]) (hp : p ∉ atZero) : Polynomial.aeval z p ≠ 0 := by
  intro h
  have : p = 0 := (transcendental_iff_injective.mp hz) (h.trans (map_zero _).symm)
  exact hp (this ▸ Ideal.zero_mem atZero)

theorem two_ideals : ∃ I J : Ideal (symmetric ℚ LocalPolynomial 2),
    I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  classical
  let q := (tensorEval (fun _ ↦ atOrigin)).comp (symmetric ℚ LocalPolynomial 2).val
  letI : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let u : RatFunc ℚ := RatFunc.X
  have hu : Transcendental ℚ u := RatFunc.transcendental_X
  have hui : Transcendental ℚ u⁻¹ := fun h ↦ hu (by simpa using h.inv)
  let r := (tensorEval (fun i ↦ if i = 0 then localEval u (eval_ne_zero hu)
    else localEval u⁻¹ (eval_ne_zero hui))).comp (symmetric ℚ LocalPolynomial 2).val
  let x := algebraMap ℚ[X] LocalPolynomial Polynomial.X
  let t : symmetric ℚ LocalPolynomial 2 :=
    ⟨PiTensorProduct.tprod ℚ (fun _ ↦ x), fun σ ↦
      PiTensorProduct.reindex_tprod σ (fun _ ↦ x)⟩
  have hq : q t = 0 := by
    change tensorEval _ (PiTensorProduct.tprod ℚ fun _ ↦ x) = 0
    simp [tensorEval_tprod, atOrigin, x, localEval_poly]
  have hr : r t = 1 := by
    change tensorEval (fun i ↦ if i = 0 then localEval u (eval_ne_zero hu)
      else localEval u⁻¹ (eval_ne_zero hui)) (PiTensorProduct.tprod ℚ fun _ ↦ x) = 1
    simp [tensorEval_tprod, x, localEval_poly, u, RatFunc.X_ne_zero]
  obtain ⟨J, hJ, hRJ⟩ := (RingHom.ker r.toRingHom).exists_le_maximal (RingHom.ker_ne_top _)
  refine ⟨RingHom.ker q.toRingHom, J,
    RingHom.ker_isMaximal_of_surjective (f := q.toRingHom) (algToRat_surj q), hJ, ?_⟩
  intro h
  have ht : t - 1 ∈ RingHom.ker q.toRingHom :=
    h ▸ hRJ (RingHom.mem_ker.mpr (by simp [hr]))
  simpa [hq] using RingHom.mem_ker.mp ht

theorem rat_unique : ∃! I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal := by
  let f := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℚ).toAlgHom.comp (symmetric ℚ ℚ 2).val
  have hf : Function.Bijective f :=
    ⟨(PiTensorProduct.constantBaseRingEquiv (Fin 2) ℚ).injective.comp Subtype.val_injective,
      algToRat_surj f⟩
  let e := (AlgEquiv.ofBijective f hf).toRingEquiv.idealComapOrderIso
  refine ⟨e ⊥, Ideal.isMaximal_def.mpr ((e.isCoatom_iff _).mpr (Ideal.isMaximal_def.mp inferInstance)), ?_⟩
  intro I hI
  have h := (e.isCoatom_iff _).mp (Ideal.isMaximal_def.mp (show (e (e.symm I)).IsMaximal from by simpa))
  rcases Ideal.eq_bot_or_top (e.symm I) with hbot | htop
  · simpa using congrArg e hbot
  · exact (h.1 htop).elim

end OMA.P_mo_181084

open OMA.P_mo_181084

theorem OMA.solution : type_of% @OMA.S_mo_181084.main := by
  intro k A _ _ _ n _
  exact ⟨contract, atOrigin, algToRat_surj atOrigin, local_simple, two_ideals, rat_unique⟩
