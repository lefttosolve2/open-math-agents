import OMAStatements.S_mo_477425

/-!
# Counterexample to Wedderburn-Malcev for graded-finite algebras in characteristic 2

We take the imperfect base field `k = FractionRing (Polynomial (ZMod 2))` (universe-lifted
to `ULift.{u_1} k`) with `t = algebraMap (Polynomial (ZMod 2)) k X`, and the 4-dimensional
commutative local `k`-algebra `A = AdjoinRoot ((X ^ 2 - C t) ^ 2)` (universe-lifted to
`ULift.{u_2} A`) concentrated in degree `0`. Its graded Jacobson radical is the maximal
ideal `J = (α ^ 2 - t)`, which admits no `k`-subalgebra complement `S`.
-/

namespace OMA.P_mo_477425

open OMA.S_mo_477425

private abbrev R2 := Polynomial (ZMod 2)
private abbrev K2 := FractionRing R2

private lemma char2_K2 : (2 : K2) = 0 := by
  have h2R : (2 : R2) = 0 := by
    rw [← map_ofNat (Polynomial.C (R := ZMod 2)) 2]
    have hz : (2 : ZMod 2) = 0 := by decide
    simp [hz]
  rw [← map_ofNat (algebraMap R2 K2) 2, h2R, map_zero]

private noncomputable def tElem : K2 :=
  algebraMap R2 K2 Polynomial.X

private lemma not_isSquare_tElem (a : K2) : a ^ 2 ≠ tElem := by
  intro ha
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R2) a
  have hq0 : (q : R2) ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqa : algebraMap R2 K2 (q : R2) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R2 K2) (IsFractionRing.injective R2 K2)).mpr hq0
  have hcross : algebraMap R2 K2 p ^ 2 =
      algebraMap R2 K2 Polynomial.X * algebraMap R2 K2 (q : R2) ^ 2 := by
    rw [div_pow] at ha
    exact (div_eq_iff (pow_ne_zero 2 hqa)).mp ha
  have hpoly : p ^ 2 = Polynomial.X * (q : R2) ^ 2 := by
    apply IsFractionRing.injective R2 K2
    simpa [map_pow, map_mul] using hcross
  have hp0 : p ≠ 0 := by
    intro hpz
    rw [hpz, zero_pow two_ne_zero] at hpoly
    have hxq : Polynomial.X * (q : R2) ^ 2 ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq0)
    exact hxq hpoly.symm
  have hdeg : (p ^ 2).natDegree = (Polynomial.X * (q : R2) ^ 2).natDegree :=
    congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private noncomputable def qPoly : Polynomial K2 :=
  Polynomial.X ^ 2 - Polynomial.C tElem

private noncomputable def pPoly : Polynomial K2 :=
  qPoly ^ 2

private lemma qPoly_monic : qPoly.Monic :=
  Polynomial.monic_X_pow_sub_C tElem (by norm_num)

private lemma qPoly_natDegree : qPoly.natDegree = 2 := by
  unfold qPoly
  rw [Polynomial.natDegree_X_pow_sub_C]

private lemma pPoly_monic : pPoly.Monic :=
  qPoly_monic.pow 2

private lemma pPoly_natDegree : pPoly.natDegree = 4 := by
  unfold pPoly
  rw [Polynomial.natDegree_pow, qPoly_natDegree]

private lemma qPoly_irreducible : Irreducible qPoly := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [qPoly_natDegree] at hdeg
    omega
  · by_cases hua : IsUnit a
    · exact Or.inl hua
    · by_cases hub : IsUnit b
      · exact Or.inr hub
      · exfalso
        have hq0 : qPoly ≠ 0 := qPoly_monic.ne_zero
        have ha0 : a ≠ 0 := fun ha => by subst ha; simp at hab; exact hq0 hab
        have hb0 : b ≠ 0 := fun hb => by subst hb; simp at hab; exact hq0 hab
        have ha_pos : 1 ≤ a.natDegree := by
          by_contra! h
          have ha_z : a.natDegree = 0 := by omega
          have hac := Polynomial.eq_C_of_natDegree_eq_zero ha_z
          have hc0 : a.coeff 0 ≠ 0 := fun hc => by rw [hc, map_zero] at hac; exact ha0 hac
          exact hua (hac ▸ IsUnit.map Polynomial.C (Ne.isUnit hc0))
        have hb_pos : 1 ≤ b.natDegree := by
          by_contra! h
          have hb_z : b.natDegree = 0 := by omega
          have hbc := Polynomial.eq_C_of_natDegree_eq_zero hb_z
          have hc0 : b.coeff 0 ≠ 0 := fun hc => by rw [hc, map_zero] at hbc; exact hb0 hbc
          exact hub (hbc ▸ IsUnit.map Polynomial.C (Ne.isUnit hc0))
        have hsum : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, qPoly_natDegree]
        have ha1 : a.natDegree = 1 := by omega
        have hac1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · have hlt : a.natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        let c : K2 := -(a.coeff 0) / a.coeff 1
        have ha_eval : a.eval c = 0 := by
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, c]
          field_simp [hac1]
          ring
        have hq_eval : qPoly.eval c = 0 := by
          rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
        unfold qPoly at hq_eval
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hq_eval
        exact not_isSquare_tElem c (sub_eq_zero.mp hq_eval)

private abbrev AlgA := AdjoinRoot pPoly

private noncomputable def rElem : AlgA :=
  AdjoinRoot.mk pPoly qPoly

private noncomputable def jIdeal : Ideal AlgA :=
  Ideal.span {rElem}

private lemma rElem_eq : rElem = AdjoinRoot.root pPoly ^ 2 - algebraMap K2 AlgA tElem := by
  unfold rElem qPoly
  simp [AdjoinRoot.mk_X, AdjoinRoot.mk_C]

private lemma rElem_sq : rElem ^ 2 = 0 := by
  unfold rElem
  rw [← map_pow]
  exact AdjoinRoot.mk_self

private lemma isUnit_of_not_mem_jIdeal {x : AlgA} (hx : x ∉ jIdeal) : IsUnit x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hndvd : ¬ qPoly ∣ f := by
    rintro ⟨g, rfl⟩
    apply hx
    rw [map_mul]
    exact Ideal.mul_mem_right (AdjoinRoot.mk pPoly g) jIdeal
      (Ideal.subset_span (Set.mem_singleton rElem))
  have hcop : IsCoprime f qPoly :=
    (qPoly_irreducible.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop2 : IsCoprime f pPoly := hcop.pow_right
  obtain ⟨u, v, huv⟩ := hcop2
  have hmap : AdjoinRoot.mk pPoly f * AdjoinRoot.mk pPoly u = 1 := by
    have h1 := congrArg (AdjoinRoot.mk pPoly) huv
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h1
    simpa [mul_comm] using h1
  exact IsUnit.of_mul_eq_one _ hmap

private lemma jIdeal_ne_top : jIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : AlgA) ∈ jIdeal := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
  have hπ_zero : Polynomial.eval₂ (Algebra.ofId K2 (AdjoinRoot qPoly) : K2 →+* AdjoinRoot qPoly)
      (AdjoinRoot.root qPoly) pPoly = 0 := by
    change Polynomial.eval₂ (algebraMap K2 (AdjoinRoot qPoly)) (AdjoinRoot.root qPoly) pPoly = 0
    rw [← Polynomial.aeval_def]
    unfold pPoly
    rw [map_pow, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_pow two_ne_zero]
  let π : AlgA →ₐ[K2] AdjoinRoot qPoly :=
    AdjoinRoot.liftAlgHom pPoly (Algebra.ofId K2 (AdjoinRoot qPoly)) (AdjoinRoot.root qPoly) hπ_zero
  have hπr : π rElem = 0 := by
    rw [rElem_eq, map_sub, map_pow]
    change (AdjoinRoot.liftAlgHom pPoly (Algebra.ofId K2 (AdjoinRoot qPoly))
        (AdjoinRoot.root qPoly) hπ_zero) (AdjoinRoot.root pPoly) ^ 2 -
      (AdjoinRoot.liftAlgHom pPoly (Algebra.ofId K2 (AdjoinRoot qPoly))
        (AdjoinRoot.root qPoly) hπ_zero) (algebraMap K2 AlgA tElem) = 0
    rw [AdjoinRoot.liftAlgHom_root, AlgHom.commutes]
    change (AdjoinRoot.root qPoly) ^ 2 - (AdjoinRoot.of qPoly) tElem = 0
    rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  have h1eq : π 1 = π (rElem * c) := congrArg π hc
  rw [map_one, map_mul, hπr, zero_mul] at h1eq
  have hq_not_unit : ¬ qPoly ∣ (1 : Polynomial K2) := by
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [qPoly_natDegree, Polynomial.natDegree_one] at hdeg
    omega
  have h1_ne : (1 : AdjoinRoot qPoly) ≠ 0 := by
    intro h0
    rw [← map_one (AdjoinRoot.mk qPoly), AdjoinRoot.mk_eq_zero] at h0
    exact hq_not_unit h0
  exact h1_ne h1eq

section Lifted

universe u₁ u₂

private abbrev KU := ULift.{u₁} K2
private abbrev AU := ULift.{u₂} AlgA

private noncomputable instance algebraU : Algebra KU AU :=
  Algebra.ofModule
    (fun c x y => by ext; exact smul_mul_assoc c.down x.down y.down)
    (fun c x y => by ext; exact mul_smul_comm c.down x.down y.down)

private lemma smulU_down (c : KU) (x : AU) : (c • x).down = c.down • x.down := rfl

private lemma down_algebraMapU (c : KU.{u₁}) :
    (algebraMap KU.{u₁} AU.{u₂} c).down = algebraMap K2 AlgA c.down := by
  rw [Algebra.algebraMap_eq_smul_one, smulU_down, Algebra.smul_def]
  change (algebraMap K2 AlgA c.down) * (1 : AlgA) = algebraMap K2 AlgA c.down
  rw [mul_one]

private lemma down_sub_algebraMapU (x : AU.{u₂}) (c : KU.{u₁}) :
    (x - algebraMap KU.{u₁} AU.{u₂} c).down = x.down - algebraMap K2 AlgA c.down := by
  change x.down - (algebraMap KU.{u₁} AU.{u₂} c).down = _
  rw [down_algebraMapU]

private noncomputable def gradingU : ℤ → Submodule KU AU :=
  fun i => if i = 0 then ⊤ else ⊥

private lemma gradingU_zero : gradingU 0 = ⊤ := if_pos rfl

private lemma gradingU_ne {i : ℤ} (hi : i ≠ 0) : gradingU i = ⊥ := if_neg hi

private noncomputable instance gradedMonoidU : SetLike.GradedMonoid gradingU where
  one_mem := by simp [gradingU]
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp [gradingU]
      · have hy0 : y = 0 := by simpa [gradingU_ne hj] using hy
        subst hy0; simp
    · have hx0 : x = 0 := by simpa [gradingU_ne hi] using hx
      subst hx0; simp

private noncomputable def decomposeHomU : AU →+ DirectSum ℤ (fun i => gradingU i) :=
  (DirectSum.of (fun i => gradingU i) 0).comp
    { toFun := fun x => ⟨x, by simp [gradingU]⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private noncomputable instance decompU : DirectSum.Decomposition gradingU where
  decompose' := decomposeHomU
  left_inv x := by
    dsimp [decomposeHomU]
    simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      by_cases hi : i = 0
      · subst hi
        rcases y with ⟨y, hy⟩
        dsimp [decomposeHomU]
        simp
      · have hy0 : y = 0 := by
          have hy' := y.2
          simpa [gradingU_ne hi] using hy'
        subst hy0
        simp
    | add x y ihx ihy =>
      rw [map_add, map_add, ihx, ihy]

private noncomputable instance gradedAlgebraU : GradedAlgebra gradingU where

private lemma gradingU_finite (i : ℤ) : FiniteDimensional KU.{u₁} (gradingU.{u₁, u₂} i) := by
  by_cases hi : i = 0
  · subst hi
    let pb := AdjoinRoot.powerBasis pPoly_monic.ne_zero
    let b := pb.basis
    let φ : (Fin pb.dim → KU.{u₁}) →ₗ[KU.{u₁}] gradingU.{u₁, u₂} 0 :=
      { toFun := fun v => ⟨(ULift.up (∑ j, (v j).down • b j) : AU.{u₂}), by simp [gradingU_zero]⟩
        map_add' := fun v w => by
          ext
          change (∑ j, (v j + w j).down • b j) =
            (∑ j, (v j).down • b j) + (∑ j, (w j).down • b j)
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext
          change (∑ j, (c * v j).down • b j) =
            (c • (ULift.up (∑ j, (v j).down • b j) : AU.{u₂})).down
          rw [smulU_down]
          simp [mul_smul, Finset.smul_sum] }
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      refine ⟨fun j => (ULift.up (b.repr y.down j) : KU.{u₁}), ?_⟩
      ext
      change (∑ j, b.repr y.down j • b j) = y.down
      exact b.sum_repr y.down
    exact Module.Finite.of_surjective φ hsurj
  · rw [gradingU_ne hi]
    infer_instance

private noncomputable def rElemU : AU := ULift.up rElem

private noncomputable def jIdealU : Ideal AU := Ideal.span {rElemU}

private lemma ideal_isHomogeneous_allU (I : Ideal AU) :
    Ideal.IsHomogeneous gradingU I := by
  intro i x hx
  by_cases hi : i = 0
  · subst hi
    change ((decomposeHomU x) 0 : AU) ∈ I
    dsimp [decomposeHomU]
    simp [hx]
  · change ((decomposeHomU x) i : AU) ∈ I
    dsimp [decomposeHomU]
    have hbot : gradingU i = ⊥ := gradingU_ne hi
    have hm : (((DirectSum.of (fun j => ↥(gradingU j)) 0) ⟨x, by simp [gradingU]⟩) i : AU) ∈
        (⊥ : Submodule KU AU) :=
      hbot ▸ (((DirectSum.of (fun j => ↥(gradingU j)) 0) ⟨x, by simp [gradingU]⟩) i).2
    rw [(Submodule.mem_bot KU).mp hm]
    exact I.zero_mem

private lemma isUnit_of_not_mem_jIdealU {x : AU} (hx : x ∉ jIdealU) : IsUnit x := by
  have hx' : x.down ∉ jIdeal := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    apply hx
    rw [show x = rElemU * ULift.up c from by ext; exact hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton rElemU))
  obtain ⟨v, hv⟩ := (isUnit_of_not_mem_jIdeal hx').exists_right_inv
  exact IsUnit.of_mul_eq_one (ULift.up v) (by ext; exact hv)

private lemma jIdealU_ne_top : jIdealU ≠ ⊤ := by
  intro htop
  have h1 : (1 : AU) ∈ jIdealU := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
  have h1' : (1 : AlgA) = rElem * c.down := congrArg ULift.down hc
  apply jIdeal_ne_top
  rw [Ideal.eq_top_iff_one, h1']
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton rElem))

private lemma gradedJacobsonRadical_eq_jIdealU :
    gradedJacobsonRadical gradingU = jIdealU := by
  unfold gradedJacobsonRadical
  have hj_mem : jIdealU ∈ {I : Ideal AU | Ideal.IsHomogeneous gradingU I ∧ I ≠ ⊤ ∧
      ∀ L : Ideal AU, Ideal.IsHomogeneous gradingU L → I < L → L = ⊤} := by
    refine ⟨ideal_isHomogeneous_allU jIdealU, jIdealU_ne_top, fun L _ hJL => ?_⟩
    obtain ⟨y, hyL, hyJ⟩ := SetLike.exists_of_lt hJL
    exact Ideal.eq_top_of_isUnit_mem L hyL (isUnit_of_not_mem_jIdealU hyJ)
  have hset : {I : Ideal AU | Ideal.IsHomogeneous gradingU I ∧ I ≠ ⊤ ∧
      ∀ L : Ideal AU, Ideal.IsHomogeneous gradingU L → I < L → L = ⊤} = {jIdealU} := by
    ext I
    constructor
    · rintro ⟨_, hI_ne, hI_max⟩
      have hIJ : I ≤ jIdealU := by
        intro x hxI
        by_contra hxJ
        exact hI_ne (Ideal.eq_top_of_isUnit_mem I hxI (isUnit_of_not_mem_jIdealU hxJ))
      rcases eq_or_lt_of_le hIJ with rfl | hlt
      · rfl
      · exfalso
        exact jIdealU_ne_top (hI_max jIdealU (ideal_isHomogeneous_allU jIdealU) hlt)
    · rintro rfl
      exact hj_mem
  rw [hset, sInf_singleton]

end Lifted

end OMA.P_mo_477425

open OMA.S_mo_477425 OMA.P_mo_477425

/-- The graded Wedderburn-Malcev theorem fails over the imperfect field `F_2(t)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  intro hmain
  obtain ⟨S, hcompl⟩ := hmain KU AU gradingU gradingU_finite
  rw [gradedJacobsonRadical_eq_jIdealU] at hcompl
  let α : AlgA := AdjoinRoot.root pPoly
  let αU : AU := ULift.up α
  have hα_mem : αU ∈ S.toSubmodule ⊔ (jIdealU : Submodule AU AU).restrictScalars KU := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.mp hα_mem
  change j ∈ jIdealU at hj
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hj
  have h2A : (2 : AlgA) = 0 := by
    rw [← map_ofNat (algebraMap K2 AlgA) 2, char2_K2, map_zero]
  have hr_eq : rElem = s.down ^ 2 - algebraMap K2 AlgA tElem := by
    have hsj_down : s.down + rElem * c.down = α := congrArg ULift.down hsj
    have hsq : (s.down + rElem * c.down) ^ 2 = α ^ 2 := congrArg (· ^ 2) hsj_down
    have hexp : (s.down + rElem * c.down) ^ 2 =
        s.down ^ 2 + (2 : AlgA) * (s.down * (rElem * c.down)) + (rElem * c.down) ^ 2 := by
      ring
    have hj_sq : (rElem * c.down) ^ 2 = 0 := by rw [mul_pow, rElem_sq, zero_mul]
    rw [hexp, h2A, zero_mul, add_zero, hj_sq, add_zero] at hsq
    rw [hsq, rElem_eq]
  have hr_in_S : rElemU ∈ S.toSubmodule := by
    have hmem := S.sub_mem (S.pow_mem hs 2) (S.algebraMap_mem (ULift.up tElem))
    convert hmem using 1
    refine iff_of_eq (congrArg (· ∈ S.toSubmodule) ?_)
    ext
    rw [down_sub_algebraMapU]
    exact hr_eq
  have hr_zero : rElemU = 0 := by
    have hinf : rElemU ∈ S.toSubmodule ⊓ (jIdealU : Submodule AU AU).restrictScalars _ :=
      ⟨hr_in_S, Ideal.subset_span (Set.mem_singleton rElemU)⟩
    rw [hcompl.disjoint.eq_bot] at hinf
    exact (Submodule.mem_bot _).mp hinf
  have hr_down : rElem = 0 := congrArg ULift.down hr_zero
  have hdvd : pPoly ∣ qPoly := AdjoinRoot.mk_eq_zero.mp hr_down
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd qPoly_monic.ne_zero
  rw [pPoly_natDegree, qPoly_natDegree] at hdeg
  omega
