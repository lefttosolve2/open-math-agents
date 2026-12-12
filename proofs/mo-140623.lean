import OMAStatements.S_mo_140623

namespace OMA_mo_140623_Proof

open LaurentPolynomial CategoryTheory DirectSum OMA.S_mo_140623
open scoped Polynomial

noncomputable section

abbrev LR : Type := LaurentPolynomial ℂ

lemma lr_finiteType : Algebra.FiniteType ℂ LR := by
  let S : Set LR := (({T 1, T (-1)} : Finset LR) : Set LR)
  have hmem : ∀ f : LR, f ∈ Algebra.adjoin ℂ S := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact (Algebra.adjoin ℂ S).add_mem hp hq
    | C_mul_T n a =>
      have hTn : ∀ m : ℤ, T m ∈ Algebra.adjoin ℂ S := by
        intro m
        induction m using Int.induction_on with
        | zero =>
          rw [T_zero]
          exact (Algebra.adjoin ℂ S).one_mem
        | succ k ih =>
          rw [T_add]
          exact (Algebra.adjoin ℂ S).mul_mem ih
            (Algebra.subset_adjoin (by simp [S]))
        | pred k ih =>
          rw [sub_eq_add_neg, T_add]
          exact (Algebra.adjoin ℂ S).mul_mem ih
            (Algebra.subset_adjoin (by simp [S]))
      rw [← smul_eq_C_mul]
      exact (Algebra.adjoin ℂ S).smul_mem (hTn n) a
  exact ⟨⟨{T 1, T (-1)}, eq_top_iff.mpr fun f _ => hmem f⟩⟩

lemma lr_smooth : Algebra.Smooth ℂ LR := by
  have : IsScalarTower ℂ ℂ[X] LR := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => by simp)
  have hpoly : Algebra.Smooth ℂ ℂ[X] := {}
  have hloc : Algebra.Smooth ℂ[X] LR :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : ℂ[X])
  exact Algebra.Smooth.comp ℂ ℂ[X] LR

/-- The ℂ-derivation `f ↦ ∑ n, n * (coeff n f) * T n` (`t * d/dt`) on `ℂ[T;T⁻¹]`. -/
def logDerivFun (f : LR) : LR :=
  f.coeff.sum (fun n r => C ((n : ℂ) * r) * T n)

lemma logDerivFun_single (n : ℤ) (r : ℂ) :
    logDerivFun (C r * T n) = C ((n : ℂ) * r) * T n := by
  unfold logDerivFun
  rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

def logDeriv : Derivation ℂ LR LR where
  toFun := logDerivFun
  map_add' f g := by
    unfold logDerivFun
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ => by simp) fun n _ b₁ b₂ => by
      simp [mul_add, map_add, add_mul]
  map_smul' c f := by
    unfold logDerivFun
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
    rw [smul_eq_C_mul, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun n _ => ?_
    simp only [smul_eq_mul, map_mul]
    ring
  map_one_eq_zero' := by
    change logDerivFun 1 = 0
    have h1 : (1 : LR) = C 1 * T 0 := by simp [T_zero]
    rw [h1, logDerivFun_single]
    simp
  leibniz' f g := by
    change logDerivFun (f * g) = f • logDerivFun g + g • logDerivFun f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      have hp' : logDerivFun (p * g) = p • logDerivFun g + g • logDerivFun p := hp
      have hq' : logDerivFun (q * g) = q • logDerivFun g + g • logDerivFun q := hq
      have hfg : logDerivFun ((p + q) * g) = logDerivFun (p * g) + logDerivFun (q * g) := by
        rw [add_mul]
        unfold logDerivFun
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index (fun _ _ => by simp) fun n _ b₁ b₂ => by
          simp [mul_add, map_add, add_mul]
      have hfadd : logDerivFun (p + q) = logDerivFun p + logDerivFun q := by
        unfold logDerivFun
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index (fun _ _ => by simp) fun n _ b₁ b₂ => by
          simp [mul_add, map_add, add_mul]
      rw [hfg, hfadd, hp', hq', add_smul, smul_add]
      abel
    | C_mul_T n a =>
      induction g using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        have hgp : logDerivFun (C a * T n * (p + q)) =
            logDerivFun (C a * T n * p) + logDerivFun (C a * T n * q) := by
          rw [mul_add]
          unfold logDerivFun
          rw [AddMonoidAlgebra.coeff_add]
          exact Finsupp.sum_add_index (fun _ _ => by simp) fun k _ b₁ b₂ => by
            simp [mul_add, map_add, add_mul]
        have hpq : logDerivFun (p + q) = logDerivFun p + logDerivFun q := by
          unfold logDerivFun
          rw [AddMonoidAlgebra.coeff_add]
          exact Finsupp.sum_add_index (fun _ _ => by simp) fun k _ b₁ b₂ => by
            simp [mul_add, map_add, add_mul]
        rw [hgp, hpq, hp, hq, smul_add, add_smul]
        abel
      | C_mul_T m b =>
        have hmul : (C a * T n) * (C b * T m) = C (a * b) * T (n + m) := by
          rw [mul_mul_mul_comm, ← map_mul, ← T_add]
        rw [hmul, logDerivFun_single, logDerivFun_single, logDerivFun_single]
        simp only [smul_eq_mul]
        rw [mul_mul_mul_comm (C a), ← map_mul, ← T_add]
        rw [mul_mul_mul_comm (C b), ← map_mul, ← T_add, add_comm m n]
        simp only [Int.cast_add, add_mul, map_add, map_mul]
        ring

lemma logDeriv_C_mul_T (n : ℤ) (r : ℂ) :
    logDeriv (C r * T n) = C ((n : ℂ) * r) * T n :=
  logDerivFun_single n r

lemma logDeriv_T (n : ℤ) : logDeriv (T n) = C (n : ℂ) * T n := by
  simpa using logDeriv_C_mul_T n 1

lemma kaehler_D_T_eq (n : ℤ) :
    KaehlerDifferential.D ℂ LR (T n) = (C (n : ℂ) * T (n - 1)) • KaehlerDifferential.D ℂ LR (T 1) := by
  have h1m1 : KaehlerDifferential.D ℂ LR (T (-1)) = -((T (-2) : LR) • KaehlerDifferential.D ℂ LR (T 1)) := by
    have hzero : KaehlerDifferential.D ℂ LR ((T 1 : LR) * T (-1)) = 0 := by
      rw [← T_add, add_neg_cancel, T_zero, (KaehlerDifferential.D ℂ LR).map_one_eq_zero]
    rw [(KaehlerDifferential.D ℂ LR).leibniz] at hzero
    have hsub : (T 1 : LR) • KaehlerDifferential.D ℂ LR (T (-1)) =
        -((T (-1) : LR) • KaehlerDifferential.D ℂ LR (T 1)) := eq_neg_of_add_eq_zero_left hzero
    have hmul := congr_arg (fun x => (T (-1) : LR) • x) hsub
    simp only [smul_smul, ← T_add] at hmul
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, T_zero, one_smul, smul_neg, smul_smul, ← T_add,
      show (-1 : ℤ) + (-1) = -2 by norm_num] at hmul
    exact hmul
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [T_add, (KaehlerDifferential.D ℂ LR).leibniz, ih]
    simp only [smul_smul, add_sub_cancel_right]
    rw [← add_smul]
    congr 1
    rw [mul_left_comm (T 1), ← T_add, show (1 : ℤ) + ((k : ℤ) - 1) = k by ring]
    push_cast
    simp only [map_add, map_one]
    ring
  | pred k ih =>
    have hpred : (-(k : ℤ) - 1) = -(k : ℤ) + (-1) := by ring
    rw [hpred, T_add, (KaehlerDifferential.D ℂ LR).leibniz, ih, h1m1]
    simp only [smul_neg, smul_smul]
    rw [← neg_smul, ← add_smul]
    congr 1
    have h1 : (-(k : ℤ)) + (-2 : ℤ) = (-(k : ℤ) - 1) - 1 := by ring
    have h2 : (-1 : ℤ) + (-(k : ℤ) - 1) = (-(k : ℤ) - 1) - 1 := by ring
    rw [← T_add, h1, mul_left_comm, ← T_add, h2]
    push_cast
    rw [map_add C, map_neg C, map_neg C, map_one C,
      show (-↑k + -1 - 1 : ℤ) = (-↑k - 1 - 1) by ring]
    ring

def kaehlerEquiv : Ω[LR⁄ℂ] ≃ₗ[LR] LR :=
  { logDeriv.liftKaehlerDifferential with
    invFun := fun r => (r * T (-1)) • KaehlerDifferential.D ℂ LR (T 1)
    left_inv := by
      let f : Ω[LR⁄ℂ] →ₗ[LR] Ω[LR⁄ℂ] :=
        { toFun := fun x => (logDeriv.liftKaehlerDifferential x * T (-1)) • KaehlerDifferential.D ℂ LR (T 1)
          map_add' := fun x y => by simp [add_mul, add_smul]
          map_smul' := fun r x => by simp [smul_eq_mul, mul_assoc, mul_smul] }
      intro x
      change f x = x
      have hf : f = LinearMap.id := by
        apply Derivation.liftKaehlerDifferential_unique
        ext p
        induction p using LaurentPolynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | C_mul_T n a =>
          change f (KaehlerDifferential.D ℂ LR (C a * T n)) = KaehlerDifferential.D ℂ LR (C a * T n)
          dsimp [f]
          rw [Derivation.liftKaehlerDifferential_comp_D, logDeriv_C_mul_T]
          have hCa : KaehlerDifferential.D ℂ LR (C a : LR) = 0 := by
            rw [C_eq_algebraMap, (KaehlerDifferential.D ℂ LR).map_algebraMap]
          change ((C ((n : ℂ) * a) * T n) * T (-1)) • KaehlerDifferential.D ℂ LR (T 1) =
            KaehlerDifferential.D ℂ LR ((C a : LR) * T n)
          rw [(KaehlerDifferential.D ℂ LR).leibniz, hCa, smul_zero, add_zero]
          rw [kaehler_D_T_eq n, smul_smul]
          congr 1
          rw [mul_assoc (C ((n : ℂ) * a)), ← T_sub, mul_comm (C a), mul_assoc (C (n : ℂ)),
            map_mul C]
          ring
      exact LinearMap.congr_fun hf x
    right_inv := fun r => by
      simp only [LinearMap.toFun_eq_coe]
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, logDeriv_T]
      simp only [Int.cast_one, map_one, one_mul, smul_eq_mul]
      rw [mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one] }

lemma lr_calabiYau : IsCalabiYauAffine ℂ LR := by
  refine ⟨1, Nat.zero_lt_one, ⟨?_⟩⟩
  let e := kaehlerEquiv
  refine
    { toFun := fun ω => ω (fun _ => e.symm 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun r =>
        { toFun := fun v => r * e (v 0)
          map_update_add' := fun m i x y => by
            fin_cases i
            simp [map_add, mul_add]
          map_update_smul' := fun m i c x => by
            fin_cases i
            simp [map_smul, smul_eq_mul, mul_left_comm]
          map_eq_zero_of_eq' := fun v i j _ hij => by
            exfalso; exact hij (Subsingleton.elim i j) }
      left_inv := fun ω => by
        apply AlternatingMap.ext
        intro v
        have hv : v = Function.update (fun _ : Fin 1 => e.symm 1) 0 (e (v 0) • e.symm 1) := by
          ext i
          rw [Fin.eq_zero i]
          simp [← map_smul]
        change (ω (fun _ => e.symm 1)) * e (v 0) = ω v
        conv_rhs => rw [hv]
        rw [ω.map_update_smul]
        simp [smul_eq_mul, mul_comm]
      right_inv := fun r => by
        simp }

lemma lr_isPrincipalIdealRing : IsPrincipalIdealRing LR := by
  refine ⟨fun I => ?_⟩
  let f : ℂ[X] →+* LR := algebraMap ℂ[X] LR
  have hmc : Ideal.map f (Ideal.comap f I) = I :=
    IsLocalization.map_under (Submonoid.powers (Polynomial.X : ℂ[X])) LR I
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.comap f I)
  refine ⟨f g, ?_⟩
  rw [← hmc, hg, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton, Ideal.submodule_span_eq]

def lr_end_ringEquiv : Module.End LR LR ≃+* LR where
  toFun φ := φ 1
  invFun r := LinearMap.lsmul LR LR r
  left_inv φ := by
    apply LinearMap.ext
    intro x
    change φ 1 * x = φ x
    calc φ 1 * x = x • φ 1 := by rw [smul_eq_mul, mul_comm]
    _ = φ (x • 1) := (φ.map_smul x 1).symm
    _ = φ x := by simp
  right_inv r := by simp
  map_mul' φ ψ := by
    change φ (ψ 1) = φ 1 * ψ 1
    calc φ (ψ 1) = φ (ψ 1 • 1) := by simp
    _ = ψ 1 • φ 1 := φ.map_smul _ _
    _ = φ 1 * ψ 1 := by rw [smul_eq_mul, mul_comm]
  map_add' φ ψ := rfl

lemma lr_fg_resolution (M : ModuleCat.{0} LR) [Module.Finite LR M] :
    ∃ (n m : ℕ) (S : ShortComplex (ModuleCat.{0} LR)),
      S.ShortExact ∧ Nonempty (S.X₁ ≃ₗ[LR] (Fin m → LR)) ∧
      Nonempty (S.X₂ ≃ₗ[LR] (Fin n → LR)) ∧ S.X₃ = M := by
  let _ : IsPrincipalIdealRing LR := lr_isPrincipalIdealRing
  obtain ⟨s, hs⟩ := ‹Module.Finite LR M›.fg_top
  let n : ℕ := s.card
  let eFin : Fin n ≃ s := s.equivFin.symm
  let g : (Fin n → LR) →ₗ[LR] M :=
    Fintype.linearCombination LR (fun i => ((eFin i : s) : M))
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    intro m hm
    refine ⟨Pi.single (eFin.symm ⟨m, hm⟩) 1, ?_⟩
    simp [g]
  have hS : g.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hg
  let bstd : Module.Basis (Fin n) LR (Fin n → LR) := Pi.basisFun LR (Fin n)
  obtain ⟨m, ⟨bm⟩⟩ := (LinearMap.ker g).nonempty_basis_of_pid bstd
  exact ⟨n, m, g.shortComplexKer, hS, ⟨bm.equivFun⟩, ⟨LinearEquiv.refl LR (Fin n → LR)⟩, rfl⟩

lemma lr_mod_pdim_le_one (M : ModuleCat.{0} LR) [Module.Finite LR M] :
    HasProjectiveDimensionLE M 1 := by
  obtain ⟨n, m, S, hS, ⟨e₁⟩, ⟨e₂⟩, rfl⟩ := lr_fg_resolution M
  have : Module.Projective LR S.X₁ :=
    Module.Projective.of_basis ((Pi.basisFun LR (Fin m)).map e₁.symm)
  have : Projective S.X₁ := @ModuleCat.projective_of_categoryTheory_projective LR _ S.X₁ _
  have : Module.Projective LR S.X₂ :=
    Module.Projective.of_basis ((Pi.basisFun LR (Fin n)).map e₂.symm)
  have : Projective S.X₂ := @ModuleCat.projective_of_categoryTheory_projective LR _ S.X₂ _
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

lemma lr_tilting : IsTiltingModule LR LR := by
  let _ : IsPrincipalIdealRing LR := lr_isPrincipalIdealRing
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have : Projective (ModuleCat.of LR LR) :=
      @ModuleCat.projective_of_categoryTheory_projective LR _ (ModuleCat.of LR LR) _
    exact CategoryTheory.Abelian.Ext.subsingleton_of_projective _ _ k
  · refine ⟨1, fun M hM => ?_⟩
    let e : LR ≃+* Module.End LR LR := lr_end_ringEquiv.symm
    let _ : Module LR (↥M) := Module.compHom (↥M) e.toRingHom
    have hM' : Module.Finite LR (↥M) := by
      obtain ⟨s, hs⟩ := hM.fg_top
      refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
      have hx : x ∈ Submodule.span (Module.End LR LR) (s : Set M) := hs.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun r y _ hy => ?_) hx
      have hsm : lr_end_ringEquiv r • y ∈ Submodule.span LR (s : Set M) :=
        Submodule.smul_mem _ (lr_end_ringEquiv r) hy
      have heq : (lr_end_ringEquiv r • y : M) = r • y := by
        change e (lr_end_ringEquiv r) • y = r • y
        rw [lr_end_ringEquiv.symm_apply_apply]
      rwa [← heq]
    let M' : ModuleCat.{0} LR := ModuleCat.of LR (↥M)
    have hdim : HasProjectiveDimensionLE M' 1 := lr_mod_pdim_le_one M'
    let _ : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
      RingHomInvPair.of_ringEquiv e
    let _ : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
      RingHomInvPair.of_ringEquiv e.symm
    let e' : M' ≃ₛₗ[RingHomClass.toRingHom e] M :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' 1
  · intro M hM
    obtain ⟨n, m, S, hS, ⟨e₁⟩, ⟨e₂⟩, rfl⟩ := lr_fg_resolution M
    have h₁ : GeneratedByAdd LR LR S.X₁ := by
      refine GeneratedByAdd.of_summand m S.X₁ (ModuleCat.of LR PUnit) ⟨?_⟩
      exact
        { toFun := fun p => e₁ p.1
          invFun := fun v => (e₁.symm v, PUnit.unit)
          left_inv := fun p => by cases p.2; simp
          right_inv := fun v => by simp
          map_add' := fun p q => e₁.map_add p.1 q.1
          map_smul' := fun r p => e₁.map_smul r p.1 }
    have h₂ : GeneratedByAdd LR LR S.X₂ := by
      refine GeneratedByAdd.of_summand n S.X₂ (ModuleCat.of LR PUnit) ⟨?_⟩
      exact
        { toFun := fun p => e₂ p.1
          invFun := fun v => (e₂.symm v, PUnit.unit)
          left_inv := fun p => by cases p.2; simp
          right_inv := fun v => by simp
          map_add' := fun p q => e₂.map_add p.1 q.1
          map_smul' := fun r p => e₂.map_smul r p.1 }
    exact GeneratedByAdd.of_coker hS h₁ h₂

def lr_end_algEquiv : Module.End LR LR ≃ₐ[ℂ] LR :=
  { lr_end_ringEquiv with
    commutes' := fun c => by
      change (algebraMap ℂ (Module.End LR LR) c) 1 = algebraMap ℂ LR c
      simp [Module.algebraMap_end_apply, Algebra.smul_def] }

lemma graded_domain_unit_mem_zero {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℂ R] (ℬ : ℕ → Submodule ℂ R) [GradedAlgebra ℬ]
    {u v : R} (huv : u * v = 1) : u ∈ ℬ 0 := by
  have := Classical.decEq R
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hsu : (DirectSum.decompose ℬ u).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [DFinsupp.support_eq_empty] at h
    exact hu0 ((DirectSum.decompose ℬ).injective (by simp [h]))
  have hsv : (DirectSum.decompose ℬ v).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [DFinsupp.support_eq_empty] at h
    exact hv0 ((DirectSum.decompose ℬ).injective (by simp [h]))
  let p := (DirectSum.decompose ℬ u).support.max' hsu
  let q := (DirectSum.decompose ℬ v).support.max' hsv
  have hp_mem : p ∈ (DirectSum.decompose ℬ u).support := Finset.max'_mem _ hsu
  have hq_mem : q ∈ (DirectSum.decompose ℬ v).support := Finset.max'_mem _ hsv
  have hup_ne : (DirectSum.decompose ℬ u p : R) ≠ 0 := by
    rw [DFinsupp.mem_support_iff] at hp_mem
    exact mt (fun h => Subtype.ext h) hp_mem
  have hvq_ne : (DirectSum.decompose ℬ v q : R) ≠ 0 := by
    rw [DFinsupp.mem_support_iff] at hq_mem
    exact mt (fun h => Subtype.ext h) hq_mem
  have hcomp : ((DirectSum.decompose ℬ (u * v) (p + q) : ℬ (p + q)) : R) =
      (DirectSum.decompose ℬ u p : R) * (DirectSum.decompose ℬ v q : R) := by
    rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_dfinsuppSum]
    rw [DFinsupp.sum, Finset.sum_eq_single p]
    · rw [DFinsupp.sum, Finset.sum_eq_single q]
      · simp
      · intro j hj hne
        have hne' : p + j ≠ p + q := fun h => hne (add_left_cancel h)
        rw [if_neg hne']
      · intro hq'; exact absurd hq_mem hq'
    · intro i hi hne
      rw [DFinsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hip : i ≤ p := Finset.le_max' _ i hi
      have hjq : j ≤ q := Finset.le_max' _ j hj
      have hij : i + j ≠ p + q := by
        intro heq
        have : i = p := by omega
        exact hne this
      rw [if_neg hij]
    · intro hp'; exact absurd hp_mem hp'
  have hprod_ne : ((DirectSum.decompose ℬ (u * v) (p + q) : ℬ (p + q)) : R) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero hup_ne hvq_ne
  have hpq : p + q = 0 := by
    by_contra hne
    rw [huv, DirectSum.decompose_one] at hprod_ne
    have : ((1 : ⨁ i, ℬ i) (p + q) : R) = 0 := by
      rw [DirectSum.one_def, DirectSum.of_eq_of_ne 0 (p + q) _ hne]
      rfl
    exact hprod_ne this
  have hp0 : p = 0 := by omega
  have hsupp_zero : ∀ i ∈ (DirectSum.decompose ℬ u).support, i = 0 := by
    intro i hi
    have hip : i ≤ p := Finset.le_max' _ i hi
    omega
  have hu_eq : u = (DirectSum.decompose ℬ u 0 : R) := by
    conv_lhs => rw [← (DirectSum.decompose ℬ).symm_apply_apply u]
    have hdec : DirectSum.decompose ℬ u = DirectSum.of _ 0 (DirectSum.decompose ℬ u 0) := by
      refine DFinsupp.ext fun i => ?_
      by_cases hi : i = 0
      · subst hi
        exact (DirectSum.of_eq_same (β := fun i => ↥(ℬ i)) 0 (DirectSum.decompose ℬ u 0)).symm
      · rw [DirectSum.of_eq_of_ne 0 i _ hi]
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        by_contra hmem
        exact hi (hsupp_zero i (DFinsupp.mem_support_iff.mpr fun h0 => hmem (congrArg Subtype.val h0)))
    conv_lhs => rw [hdec, DirectSum.decompose_symm_of]
  rw [hu_eq]
  exact (DirectSum.decompose ℬ u 0).2

lemma lr_not_semisimple : ¬ IsSemisimpleRing LR := by
  intro hss
  let I : Ideal LR := Ideal.span {T 1 - 1}
  obtain ⟨e, he_idem, hIe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have he01 : e = 0 ∨ e = 1 := by
    have : e * (e - 1) = 0 := by
      calc e * (e - 1) = e * e - e := by ring
      _ = e - e := by rw [he_idem]
      _ = 0 := sub_self e
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases he01 with rfl | rfl
  · have hmem : T 1 - 1 ∈ I := Ideal.subset_span rfl
    rw [hIe, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, sub_eq_zero] at hmem
    let eval2 : LR →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)
    have hev := congr_arg eval2 hmem
    simp [eval2] at hev
  · have h1 : (1 : LR) ∈ I := by rw [hIe]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    let eval1 : LR →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) 1
    have hev := congr_arg eval1 hq
    simp [eval1] at hev

lemma lr_not_koszul : ¬ HasKoszulGrading ℂ (Module.End LR LR) := by
  rintro ⟨𝒜, hG, hSemi, _⟩
  let e : Module.End LR LR ≃ₐ[ℂ] LR := lr_end_algEquiv
  let ℬ : ℕ → Submodule ℂ LR := fun i => (𝒜 i).map e.toLinearMap
  have h1mem : (1 : Module.End LR LR) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hmulmem : ∀ {i j} {a b : Module.End LR LR}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j) :=
    fun ha hb => SetLike.GradedMul.mul_mem ha hb
  let hGrM : SetLike.GradedMonoid ℬ :=
    { one_mem := ⟨1, h1mem, map_one e⟩
      mul_mem := fun {i j} a b ⟨a', ha', hae⟩ ⟨b', hb', hbe⟩ =>
        ⟨a' * b', hmulmem ha' hb', by simp [← hae, ← hbe, map_mul]⟩ }
  let _ : SetLike.GradedMonoid ℬ := hGrM
  let φ (i : ℕ) : 𝒜 i →ₗ[ℂ] ℬ i :=
    { toFun := fun x => ⟨e.toLinearMap x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add e.toLinearMap x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul e.toLinearMap c x.1) }
  let decMap : (⨁ i, 𝒜 i) →ₐ[ℂ] (⨁ i, ℬ i) :=
    DirectSum.toAlgebra ℂ (fun i => 𝒜 i)
      (fun i => (DirectSum.lof ℂ ℕ (fun i => ℬ i) i).comp (φ i))
      (by
        simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.one_def]
        exact congrArg (DirectSum.of (fun i => ↥(ℬ i)) 0)
          (Subtype.ext (show e.toLinearMap (1 : Module.End LR LR) = 1 from map_one e)))
      (fun {i j} ai aj => by
        simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of (fun i => ↥(ℬ i)) (i + j))
          (Subtype.ext (show e.toLinearMap (ai.1 * aj.1) = e.toLinearMap ai.1 * e.toLinearMap aj.1 from
            map_mul e ai.1 aj.1)))
  let decAlg : LR →ₐ[ℂ] (⨁ i, ℬ i) :=
    decMap.comp ((DirectSum.decomposeAlgEquiv 𝒜).toAlgHom.comp e.symm.toAlgHom)
  have hdecMap_of : ∀ (i : ℕ) (x : 𝒜 i),
      decMap (DirectSum.of _ i x) = DirectSum.of (fun j => ↥(ℬ j)) i (φ i x) := by
    intro i x
    change DirectSum.toAddMonoid (fun i => ((DirectSum.lof ℂ ℕ (fun i => ℬ i) i).comp (φ i)).toAddMonoidHom)
      (DirectSum.of (fun i => ↥(𝒜 i)) i x) = _
    rw [DirectSum.toAddMonoid_of]
    simp [DirectSum.lof_eq_of]
  have hcoe_dec : ∀ d : ⨁ i, 𝒜 i,
      DirectSum.coeAlgHom ℬ (decMap d) = e (DirectSum.coeAlgHom 𝒜 d) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [hdecMap_of, DirectSum.coeAlgHom_of, DirectSum.coeAlgHom_of]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hcoe_self : ∀ d : ⨁ i, 𝒜 i, DirectSum.coeAlgHom 𝒜 d = (DirectSum.decompose 𝒜).symm d := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i x => simp
    | add x y hx hy => simp [map_add, hx, hy]
  let hGrA : GradedAlgebra ℬ := GradedAlgebra.ofAlgHom ℬ decAlg
    (by
      ext x
      simp only [AlgHom.comp_apply, AlgHom.id_apply, decAlg]
      rw [hcoe_dec, hcoe_self]
      simp)
    (by
      rintro i ⟨b, a, ha, rfl⟩
      simp only [decAlg, AlgHom.comp_apply]
      have he : (e.symm : LR →ₐ[ℂ] Module.End LR LR) (e.toLinearMap a) = a :=
        e.symm_apply_apply a
      rw [he]
      change decMap (DirectSum.decomposeAlgEquiv 𝒜 a) =
        DirectSum.of (fun j => ↥(ℬ j)) i ⟨e.toLinearMap a, a, ha, rfl⟩
      rw [DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_coe 𝒜 (⟨a, ha⟩ : 𝒜 i), hdecMap_of]
      rfl)
  let _ : GradedAlgebra ℬ := hGrA
  have hB0_top : ∀ f : LR, f ∈ ℬ 0 := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact (ℬ 0).add_mem hp hq
    | C_mul_T n a =>
      have hTn : T n ∈ ℬ 0 :=
        graded_domain_unit_mem_zero ℬ (show T n * T (-n) = 1 by rw [← T_add, add_neg_cancel, T_zero])
      rw [← smul_eq_C_mul]
      exact (ℬ 0).smul_mem a hTn
  let e0 : 𝒜 0 ≃+* ℬ 0 :=
    { toFun := fun x => ⟨e x.1, x.1, x.2, AlgEquiv.toLinearMap_apply e x.1⟩
      invFun := fun y => ⟨e.symm y.1, by
        obtain ⟨a, ha, hae⟩ := y.2
        rw [← hae]
        change e.symm (e a) ∈ 𝒜 0
        rwa [e.symm_apply_apply]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  have hB0_semi : IsSemisimpleRing (ℬ 0) :=
    @RingEquiv.isSemisimpleRing (𝒜 0) (ℬ 0) _ _ e0 hSemi
  let eLR : ℬ 0 ≃+* LR :=
    RingEquiv.ofBijective (SetLike.GradeZero.subring ℬ).subtype
      ⟨Subtype.val_injective, fun f => ⟨⟨f, hB0_top f⟩, rfl⟩⟩
  have hLR_semi : IsSemisimpleRing LR :=
    @RingEquiv.isSemisimpleRing (ℬ 0) LR _ _ eLR hB0_semi
  exact lr_not_semisimple hLR_semi

end
end OMA_mo_140623_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140623.main) := by
  intro h
  have hCY := OMA_mo_140623_Proof.lr_calabiYau
  have hTilt := OMA_mo_140623_Proof.lr_tilting
  have hFT := OMA_mo_140623_Proof.lr_finiteType
  have hSm := OMA_mo_140623_Proof.lr_smooth
  exact OMA_mo_140623_Proof.lr_not_koszul (h ℂ OMA_mo_140623_Proof.LR hCY OMA_mo_140623_Proof.LR hTilt)
