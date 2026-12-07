import OMAStatements.S_mo_126899

open scoped BigOperators Polynomial Pointwise
open CategoryTheory Abelian OMA.S_mo_126899

namespace Mo126899

open MvPolynomial Ideal
open scoped Matrix
open OMA.S_mo_126899

/-! ### Part 1A: Degree bounds and translation invariance -/

lemma totalDegree_le_of_coeff_eq_zero {R : Type*} [CommSemiring R] {ι : Type*}
    {f : MvPolynomial ι R} {d : ℕ}
    (h : ∀ m : ι →₀ ℕ, d < m.sum (fun _ e => e) → MvPolynomial.coeff m f = 0) :
    f.totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  by_contra hlt
  push Not at hlt
  exact (MvPolynomial.mem_support_iff.mp hm) (h m hlt)

lemma totalDegree_pderiv_le {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n)
    (f : MvPolynomial (Fin n) R) :
    (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  refine totalDegree_le_of_coeff_eq_zero fun m hm => ?_
  rw [MvPolynomial.coeff_pderiv]
  have hge : f.totalDegree < (m + Finsupp.single i 1).sum fun _ e => e := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  have hcz : MvPolynomial.coeff (m + Finsupp.single i 1) f = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt hge
  simp [hcz]

lemma totalDegree_eval₂Hom_le_of_le_one {R S : Type*} [CommSemiring R] [CommSemiring S]
    {ι σ : Type*} (φ : R →+* MvPolynomial σ S) (hφ : ∀ r, (φ r).totalDegree = 0)
    (g : ι → MvPolynomial σ S) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial ι R) :
    (MvPolynomial.eval₂Hom φ g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (g i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hg i)
    _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs

lemma totalDegree_chartEquation_le {n d : ℕ} (F : CoordinateRing (n + 1))
    (σ : Equiv.Perm (Fin (n + 1))) (hF : F.IsHomogeneous d) :
    (chartEquation F σ).totalDegree ≤ d := by
  unfold chartEquation
  refine (totalDegree_eval₂Hom_le_of_le_one _ (fun r => MvPolynomial.totalDegree_C r)
    _ (fun i => ?_) _).trans ?_
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [MvPolynomial.totalDegree_X]
  · refine (MvPolynomial.totalDegree_rename_le (⇑σ) F).trans hF.totalDegree_le

/-- Translation algebra equivalence `X i ↦ X i + C (p i)` on `CoordinateRing n`. -/
noncomputable def translateEquiv {n : ℕ} (p : Fin n → ℂ) :
    CoordinateRing n ≃ₐ[ℂ] CoordinateRing n :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (p i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (p i))
    (by ext i; simp)
    (by ext i; simp)

lemma translateEquiv_apply {n : ℕ} (p : Fin n → ℂ) (f : CoordinateRing n) :
    translateEquiv p f = MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (p i)) f :=
  rfl

lemma eval_zero_translateEquiv {n : ℕ} (p : Fin n → ℂ) (f : CoordinateRing n) :
    MvPolynomial.eval 0 (translateEquiv p f) = MvPolynomial.eval p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [translateEquiv_apply]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, translateEquiv_apply, MvPolynomial.aeval_X,
      map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add,
      MvPolynomial.eval_X]

lemma totalDegree_translateEquiv_le {n : ℕ} (p : Fin n → ℂ) (f : CoordinateRing n) :
    (translateEquiv p f).totalDegree ≤ f.totalDegree := by
  rw [translateEquiv_apply, MvPolynomial.aeval_eq_eval₂Hom]
  refine totalDegree_eval₂Hom_le_of_le_one _ (fun r => MvPolynomial.totalDegree_C r)
    _ (fun i => ?_) f
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

lemma pderiv_translateEquiv {n : ℕ} (p : Fin n → ℂ) (i : Fin n) (f : CoordinateRing n) :
    MvPolynomial.pderiv i (translateEquiv p f) = translateEquiv p (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [translateEquiv_apply]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, (MvPolynomial.pderiv i).leibniz, (MvPolynomial.pderiv i).leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hf]
    have hX : MvPolynomial.pderiv i (translateEquiv p (MvPolynomial.X j)) =
        translateEquiv p (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [translateEquiv_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.pderiv_C, add_zero,
        MvPolynomial.pderiv_X]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [hX]

/-- Localization equivalence induced by `translateEquiv p`. -/
noncomputable def localizeTranslateEquiv {n : ℕ} (p : Fin n → ℂ) :
    LocalRingAt p ≃ₐ[ℂ] LocalRingAt (0 : Fin n → ℂ) := by
  let e : CoordinateRing n ≃ₐ[ℂ] CoordinateRing n := translateEquiv p
  let f1 : CoordinateRing n →ₐ[ℂ] LocalRingAt (0 : Fin n → ℂ) :=
    (IsScalarTower.toAlgHom ℂ (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ))).comp e.toAlgHom
  let f2 : CoordinateRing n →ₐ[ℂ] LocalRingAt p :=
    (IsScalarTower.toAlgHom ℂ (CoordinateRing n) (LocalRingAt p)).comp e.symm.toAlgHom
  have h1 : ∀ y : (pointIdeal p).primeCompl, IsUnit (f1 y) := by
    rintro ⟨y, hy⟩
    have hy0 : e y ∈ (pointIdeal (0 : Fin n → ℂ)).primeCompl := by
      change MvPolynomial.eval 0 (translateEquiv p y) ≠ 0
      rw [eval_zero_translateEquiv]
      exact hy
    exact IsLocalization.map_units (LocalRingAt (0 : Fin n → ℂ)) ⟨e y, hy0⟩
  have h2 : ∀ y : (pointIdeal (0 : Fin n → ℂ)).primeCompl, IsUnit (f2 y) := by
    rintro ⟨y, hy⟩
    have hyp : e.symm y ∈ (pointIdeal p).primeCompl := by
      change MvPolynomial.eval p (e.symm y) ≠ 0
      rw [← eval_zero_translateEquiv p, e.apply_symm_apply y]
      exact hy
    exact IsLocalization.map_units (LocalRingAt p) ⟨e.symm y, hyp⟩
  let g1 : LocalRingAt p →ₐ[ℂ] LocalRingAt (0 : Fin n → ℂ) :=
    IsLocalization.liftAlgHom (M := (pointIdeal p).primeCompl) h1
  let g2 : LocalRingAt (0 : Fin n → ℂ) →ₐ[ℂ] LocalRingAt p :=
    IsLocalization.liftAlgHom (M := (pointIdeal (0 : Fin n → ℂ)).primeCompl) h2
  have h12 : g1.comp g2 = AlgHom.id ℂ (LocalRingAt (0 : Fin n → ℂ)) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (pointIdeal (0 : Fin n → ℂ)).primeCompl
    apply RingHom.ext
    intro x
    change g1 (g2 (algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ)) x)) =
      algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ)) x
    simp [g1, g2, f1, f2, e]
  have h21 : g2.comp g1 = AlgHom.id ℂ (LocalRingAt p) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (pointIdeal p).primeCompl
    apply RingHom.ext
    intro x
    change g2 (g1 (algebraMap (CoordinateRing n) (LocalRingAt p) x)) =
      algebraMap (CoordinateRing n) (LocalRingAt p) x
    simp [g1, g2, f1, f2, e]
  exact AlgEquiv.ofAlgHom g1 g2 h12 h21

/-- Translation induces a `ℂ`-linear equivalence on the local Jacobian algebras. -/
noncomputable def localJacobianEquivZero {n : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ) :
    (LocalRingAt p ⧸ localJacobian f p) ≃ₗ[ℂ]
      (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian (translateEquiv p f) 0) := by
  let eLoc := localizeTranslateEquiv p
  have hcomp : eLoc.toRingHom.comp (algebraMap (CoordinateRing n) (LocalRingAt p)) =
      (algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ))).comp (translateEquiv p).toRingHom := by
    apply RingHom.ext
    intro x
    change localizeTranslateEquiv p (algebraMap (CoordinateRing n) (LocalRingAt p) x) = _
    unfold localizeTranslateEquiv
    simp
  have hJ : (localJacobian f p).map eLoc.toRingHom = localJacobian (translateEquiv p f) 0 := by
    unfold localJacobian
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, Ideal.map_span]
    congr 1
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, pderiv_translateEquiv p i f⟩
    · rintro ⟨i, rfl⟩
      exact ⟨MvPolynomial.pderiv i f, ⟨i, rfl⟩, (pderiv_translateEquiv p i f).symm⟩
  exact (Ideal.quotientEquivAlg (localJacobian f p) (localJacobian (translateEquiv p f) 0) eLoc
    hJ.symm).toLinearEquiv

lemma milnorBound_iff_zero {n d : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ) :
    milnorBound f p d ↔ milnorBound (translateEquiv p f) 0 d := by
  unfold milnorBound
  have h1 : MvPolynomial.eval 0 (translateEquiv p f) = MvPolynomial.eval p f :=
    eval_zero_translateEquiv p f
  have h2 : ∀ i, MvPolynomial.eval 0 (MvPolynomial.pderiv i (translateEquiv p f)) =
      MvPolynomial.eval p (MvPolynomial.pderiv i f) := fun i => by
    rw [pderiv_translateEquiv, eval_zero_translateEquiv]
  let eqv := localJacobianEquivZero f p
  have hfin : Module.Finite ℂ (LocalRingAt p ⧸ localJacobian f p) ↔
      Module.Finite ℂ (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian (translateEquiv p f) 0) :=
    ⟨fun _ => Module.Finite.equiv eqv, fun _ => Module.Finite.equiv eqv.symm⟩
  have hdim : Module.finrank ℂ (LocalRingAt p ⧸ localJacobian f p) =
      Module.finrank ℂ (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian (translateEquiv p f) 0) :=
    eqv.finrank_eq
  simp only [h1, h2, hfin, hdim]

/-! ### Part 1B: Edge cases `n = 0` and `d = 1` -/

lemma milnorBound_zero_dim (d : ℕ) (f : CoordinateRing 0) (p : Fin 0 → ℂ) :
    milnorBound f p d := by
  intro _ _ _
  have hfin1 : Module.finrank ℂ (LocalRingAt p) ≤ 1 := by
    let eC : CoordinateRing 0 ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have hsurj : Function.Surjective (Algebra.linearMap ℂ (LocalRingAt p)) := by
      intro x
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (pointIdeal p).primeCompl x
      have hx' : x * algebraMap (CoordinateRing 0) (LocalRingAt p) b =
          algebraMap (CoordinateRing 0) (LocalRingAt p) a := hx
      have ha : a = MvPolynomial.C (eC a) := by
        simpa [eC] using (eC.symm_apply_apply a).symm
      have hb' : b = MvPolynomial.C (eC b) := by
        simpa [eC] using (eC.symm_apply_apply b).symm
      have hbnz : eC b ≠ 0 := by
        intro h0
        apply hb
        change MvPolynomial.eval p b = 0
        rw [hb', h0, map_zero, map_zero]
      refine ⟨eC a / eC b, ?_⟩
      change algebraMap ℂ (LocalRingAt p) (eC a / eC b) = x
      have hbu : IsUnit (algebraMap (CoordinateRing 0) (LocalRingAt p) b) :=
        IsLocalization.map_units (LocalRingAt p) ⟨b, hb⟩
      apply hbu.mul_right_cancel
      rw [hx']
      have hmul_eq : algebraMap ℂ (LocalRingAt p) (eC a / eC b) *
          algebraMap (CoordinateRing 0) (LocalRingAt p) (MvPolynomial.C (eC b)) =
          algebraMap (CoordinateRing 0) (LocalRingAt p) (MvPolynomial.C (eC a)) := by
        change algebraMap ℂ (LocalRingAt p) (eC a / eC b) *
          algebraMap (CoordinateRing 0) (LocalRingAt p) (algebraMap ℂ (CoordinateRing 0) (eC b)) =
          algebraMap (CoordinateRing 0) (LocalRingAt p) (algebraMap ℂ (CoordinateRing 0) (eC a))
        rw [← IsScalarTower.algebraMap_apply ℂ (CoordinateRing 0) (LocalRingAt p),
          ← IsScalarTower.algebraMap_apply ℂ (CoordinateRing 0) (LocalRingAt p),
          ← map_mul, div_mul_cancel₀ _ hbnz]
      rwa [← ha, ← hb'] at hmul_eq
    have : Module.Finite ℂ (LocalRingAt p) :=
      Module.Finite.of_surjective (Algebra.linearMap ℂ (LocalRingAt p)) hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa using hle
  have : Module.Finite ℂ (LocalRingAt p) := by
    let eC : CoordinateRing 0 ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have hsurj : Function.Surjective (Algebra.linearMap ℂ (LocalRingAt p)) := by
      intro x
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (pointIdeal p).primeCompl x
      have ha : a = MvPolynomial.C (eC a) := by simpa [eC] using (eC.symm_apply_apply a).symm
      have hb' : b = MvPolynomial.C (eC b) := by simpa [eC] using (eC.symm_apply_apply b).symm
      have hbnz : eC b ≠ 0 := by
        intro h0; apply hb; change MvPolynomial.eval p b = 0; rw [hb', h0, map_zero, map_zero]
      refine ⟨eC a / eC b, ?_⟩
      change algebraMap ℂ (LocalRingAt p) (eC a / eC b) = x
      apply (IsLocalization.map_units (LocalRingAt p) ⟨b, hb⟩).mul_right_cancel
      rw [show x * algebraMap (CoordinateRing 0) (LocalRingAt p) b =
        algebraMap (CoordinateRing 0) (LocalRingAt p) a from hx]
      have hmul_eq : algebraMap ℂ (LocalRingAt p) (eC a / eC b) *
          algebraMap (CoordinateRing 0) (LocalRingAt p) (MvPolynomial.C (eC b)) =
          algebraMap (CoordinateRing 0) (LocalRingAt p) (MvPolynomial.C (eC a)) := by
        change algebraMap ℂ (LocalRingAt p) (eC a / eC b) *
          algebraMap (CoordinateRing 0) (LocalRingAt p) (algebraMap ℂ (CoordinateRing 0) (eC b)) =
          algebraMap (CoordinateRing 0) (LocalRingAt p) (algebraMap ℂ (CoordinateRing 0) (eC a))
        rw [← IsScalarTower.algebraMap_apply ℂ (CoordinateRing 0) (LocalRingAt p),
          ← IsScalarTower.algebraMap_apply ℂ (CoordinateRing 0) (LocalRingAt p),
          ← map_mul, div_mul_cancel₀ _ hbnz]
      rwa [← ha, ← hb'] at hmul_eq
    exact Module.Finite.of_surjective (Algebra.linearMap ℂ (LocalRingAt p)) hsurj
  have hq : Module.finrank ℂ (LocalRingAt p ⧸ localJacobian f p) ≤ Module.finrank ℂ (LocalRingAt p) := by
    let π : LocalRingAt p →ₗ[ℂ] LocalRingAt p ⧸ localJacobian f p :=
      (Ideal.Quotient.mkₐ ℂ (localJacobian f p)).toLinearMap
    exact LinearMap.finrank_le_finrank_of_surjective (f := π) Ideal.Quotient.mk_surjective
  simpa using hq.trans hfin1

lemma milnorBound_deg_one {n : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ)
    (hf : f.totalDegree ≤ 1) : milnorBound f p 1 := by
  by_cases hn : n = 0
  · subst hn; exact milnorBound_zero_dim 1 f p
  rw [milnorBound_iff_zero]
  set f0 := translateEquiv p f
  have hf0 : f0.totalDegree ≤ 1 := (totalDegree_translateEquiv_le p f).trans hf
  intro _ hderiv hfin
  exfalso
  have hnz : (pointIdeal (0 : Fin n → ℂ)).primeCompl ≤ nonZeroDivisors (CoordinateRing n) :=
    le_nonZeroDivisors_of_noZeroDivisors (fun h => h (Ideal.zero_mem _))
  have hinj : Function.Injective (algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ))) :=
    IsLocalization.injective (LocalRingAt (0 : Fin n → ℂ)) hnz
  have hJbot : localJacobian f0 0 = ⊥ := by
    unfold localJacobian
    have hspan : Ideal.span (Set.range fun i : Fin n => MvPolynomial.pderiv i f0) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      have hd0 : (MvPolynomial.pderiv i f0).totalDegree = 0 := by
        have := totalDegree_pderiv_le i f0
        omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
      have hev := hderiv i
      rw [hd0, MvPolynomial.eval_C] at hev
      dsimp only
      rw [hd0, hev, map_zero]
    rw [hspan, Ideal.map_bot]
  have hfinLoc : Module.Finite ℂ (LocalRingAt (0 : Fin n → ℂ)) := by
    have eqv : (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian f0 0) ≃ₗ[ℂ]
        LocalRingAt (0 : Fin n → ℂ) := by
      rw [hJbot]
      exact Submodule.quotEquivOfEqBot ⊥ rfl
    exact Module.Finite.equiv eqv
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let N := Module.finrank ℂ (LocalRingAt (0 : Fin n → ℂ)) + 1
  have hli : LinearIndependent ℂ (fun k : Fin N =>
      algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ)) (MvPolynomial.X i0 ^ k.val)) := by
    have hlin : LinearIndependent ℂ (fun k : Fin N => (MvPolynomial.X i0 ^ k.val : CoordinateRing n)) := by
      rw [linearIndependent_iff']
      intro s c hc k hk
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i0 k.val)) hc
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_zero] at hcoeff
      have hterm : ∀ j ∈ s, c j * MvPolynomial.coeff (Finsupp.single i0 k.val) (MvPolynomial.X i0 ^ j.val) =
          if j = k then c k else 0 := by
        intro j _
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl, mul_one, if_pos rfl]
        · have hne : Finsupp.single i0 j.val ≠ Finsupp.single i0 k.val := fun h =>
            hjk (Fin.ext (by simpa using congrArg (fun f : Fin n →₀ ℕ => f i0) h))
          rw [if_neg hne, mul_zero, if_neg hjk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s k, if_pos hk] at hcoeff
      exact hcoeff
    exact hlin.map' (IsScalarTower.toAlgHom ℂ (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ))).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-! ### Part 1C: Degree-filtration Bézout bound over `RatFunc ℂ` -/

/-- Monomials in `n` variables of exact total degree `k`. -/
noncomputable def DegMonoms (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (k + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm f) |>.filter (fun m => m.sum (fun _ e => e) = k)

lemma mem_degMonoms {n k : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ DegMonoms n k ↔ m.sum (fun _ e => e) = k := by
  simp only [DegMonoms, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hm
  refine ⟨fun i => m i, fun i => ?_, ?_⟩
  · have hle : m i ≤ m.sum (fun _ e => e) := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    dsimp only
    omega
  · ext i; simp

/-- Monomials with all exponents strictly less than `e`. -/
noncomputable def BoxMonoms (n e : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range e)).image
    (fun f => Finsupp.equivFunOnFinite.symm f)

lemma mem_boxMonoms {n e : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ BoxMonoms n e ↔ ∀ i, m i < e := by
  simp only [BoxMonoms, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro hm
    exact ⟨fun i => m i, hm, by ext i; simp⟩

lemma card_boxMonoms (n e : ℕ) : (BoxMonoms n e).card = e ^ n := by
  unfold BoxMonoms
  rw [Finset.card_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
    Fintype.card_piFinset]
  simp

/-- Top degree-`e` homogeneous part of a polynomial `g`. -/
noncomputable def topPart {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  MvPolynomial.homogeneousComponent e g

lemma totalDegree_sub_topPart_lt {n e : ℕ} (he : 0 < e) (g : MvPolynomial (Fin n) ℂ)
    (hg : g.totalDegree ≤ e) :
    (g - topPart e g).totalDegree < e := by
  classical
  have hle : (g - topPart e g).totalDegree ≤ e - 1 := by
    refine totalDegree_le_of_coeff_eq_zero fun m hm => ?_
    rw [MvPolynomial.coeff_sub, topPart, MvPolynomial.coeff_homogeneousComponent]
    change MvPolynomial.coeff m g - (if m.sum (fun _ a => a) = e then MvPolynomial.coeff m g else 0) = 0
    by_cases hsum : m.sum (fun _ a => a) = e
    · rw [if_pos hsum, sub_self]
    · have hgt : g.totalDegree < m.sum (fun _ a => a) := by omega
      rw [if_neg hsum, sub_zero, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt]
  omega

/-- A transcendental element `s` over `ℂ` in a field `K` (e.g. `s = (RatFunc.X)⁻¹`). -/
def IsTranscOverC {K : Type*} [Field K] [Algebra ℂ K] (s : K) : Prop :=
  ∀ P : Polynomial ℂ, P ≠ 0 → Polynomial.aeval s P ≠ 0

lemma inv_ratFuncX_isTransc : IsTranscOverC ((RatFunc.X : RatFunc ℂ)⁻¹) := by
  intro P hP hev
  let n := P.natDegree
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  let Q : Polynomial ℂ := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) (P.coeff k)
  have hQ_eval : Polynomial.aeval (RatFunc.X : RatFunc ℂ) Q =
      (RatFunc.X : RatFunc ℂ) ^ n * Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) P := by
    simp only [Q, map_sum, Polynomial.aeval_monomial]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk' : k ≤ n := by omega
    have hpow : (RatFunc.X : RatFunc ℂ) ^ n * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ k =
        (RatFunc.X : RatFunc ℂ) ^ (n - k) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hXne), ← pow_add,
        Nat.sub_add_cancel hk']
    rw [mul_left_comm, hpow]
  rw [hev, mul_zero] at hQ_eval
  have hQ0 : Q = 0 := by
    have hinj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    apply hinj
    rw [map_zero]
    have haev : Polynomial.aeval (RatFunc.X : RatFunc ℂ) Q = algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial k a => simp [Polynomial.aeval_monomial]
    rwa [← haev]
  have hlead : Q.coeff 0 = P.leadingCoeff := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, if_pos rfl]; rfl
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn'
  rw [hQ0, Polynomial.coeff_zero] at hlead
  exact Polynomial.leadingCoeff_ne_zero.mpr hP hlead.symm

/-- Helper: `monomial m c` is homogeneous of degree `m.sum (fun _ a => a)`. -/
lemma isHomogeneous_monomial_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (m : ι →₀ ℕ) (c : R) (k : ℕ) (hm : m.sum (fun _ a => a) = k) :
    (MvPolynomial.monomial m c).IsHomogeneous k := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  by_cases hmd : m = d
  · subst hmd
    simpa [Finsupp.weight_apply] using hm
  · exact absurd (if_neg hmd) hd

/-- The key degree-`k` homogeneous decomposition step over any field `K` containing a
transcendental element `s` over `ℂ`. -/
lemma homogeneous_decomp_step {K : Type*} [Field K] [Algebra ℂ K] {s : K}
    (hs : IsTranscOverC s) {n e : ℕ}
    (g : Fin n → MvPolynomial (Fin n) ℂ) (k : ℕ)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous k) :
    ∃ (b : MvPolynomial (Fin n) K) (q : Fin n → MvPolynomial (Fin n) K),
      (∀ m ∈ b.support, ∀ i, m i < e) ∧
      (∀ i, (q i).totalDegree + e ≤ k ∨ q i = 0) ∧
      p = b + ∑ i : Fin n, q i *
        (MvPolynomial.X i ^ e + MvPolynomial.C s *
          MvPolynomial.map (algebraMap ℂ K) (topPart e (g i))) := by
  classical
  let ι := {m // m ∈ DegMonoms n k}
  let chooseIdx (α : ι) : Option (Fin n) :=
    if h : ∃ i : Fin n, e ≤ α.1 i then some (Classical.choose h) else none
  let colPoly (α : ι) : MvPolynomial (Fin n) (Polynomial ℂ) :=
    match chooseIdx α with
    | none => MvPolynomial.monomial α.1 1
    | some i =>
      let β := α.1 - Finsupp.single i e
      MvPolynomial.monomial β 1 *
        (MvPolynomial.X i ^ e +
          MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (topPart e (g i)))
  let M : Matrix ι ι (Polynomial ℂ) := Matrix.of fun γ α => MvPolynomial.coeff γ.1 (colPoly α)
  have hM0 : M.map (Polynomial.evalRingHom 0) = 1 := by
    ext γ α
    simp only [Matrix.map_apply, Matrix.of_apply, M, Matrix.one_apply]
    dsimp only [colPoly]
    cases hch : chooseIdx α with
    | none =>
      dsimp only
      simp only [MvPolynomial.coeff_monomial]
      by_cases h : α.1 = γ.1
      · have heq : γ = α := Subtype.ext h.symm
        simp [h, heq]
      · have hne : γ ≠ α := fun heq => h (congrArg Subtype.val heq).symm
        simp [h, hne]
    | some i =>
      dsimp only
      have hi : e ≤ α.1 i := by
        dsimp only [chooseIdx] at hch
        split_ifs at hch with hex
        · cases hch; exact Classical.choose_spec hex
      have hadd : (α.1 - Finsupp.single i e) + Finsupp.single i e = α.1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [mul_add, MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        mul_one, hadd, MvPolynomial.coeff_monomial]
      have hzero : Polynomial.evalRingHom 0
          (MvPolynomial.coeff γ.1
            (MvPolynomial.monomial (α.1 - Finsupp.single i e) 1 *
              (MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (topPart e (g i))))) = 0 := by
        rw [← mul_assoc, mul_comm (MvPolynomial.monomial _ 1), mul_assoc,
          MvPolynomial.coeff_C_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X, zero_mul]
      rw [map_add, hzero, add_zero]
      by_cases h : α.1 = γ.1
      · have heq : γ = α := Subtype.ext h.symm
        simp [h, heq]
      · have hne : γ ≠ α := fun heq => h (congrArg Subtype.val heq).symm
        simp [h, hne]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.evalRingHom 0) h0
    rw [RingHom.map_det, map_zero] at h1
    have hmap_eq : (Polynomial.evalRingHom 0).mapMatrix M = M.map (Polynomial.evalRingHom 0) := rfl
    rw [hmap_eq, hM0, Matrix.det_one] at h1
    exact one_ne_zero h1
  let φ : Polynomial ℂ →+* K := (Polynomial.aeval s).toRingHom
  let MK : Matrix ι ι K := M.map φ
  have hdetK : MK.det ≠ 0 := by
    have hmd : MK.det = φ M.det := (RingHom.map_det φ M).symm
    rw [hmd]
    exact hs M.det hdet_ne
  have hUnit : IsUnit MK.det := isUnit_iff_ne_zero.mpr hdetK
  let rhs : ι → K := fun γ => MvPolynomial.coeff γ.1 p
  let c : ι → K := MK⁻¹ *ᵥ rhs
  have hsol : MK *ᵥ c = rhs := by
    simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MK hUnit]
  let colK (α : ι) : MvPolynomial (Fin n) K :=
    MvPolynomial.map φ (colPoly α)
  have hcolK_hom : ∀ α : ι, (colK α).IsHomogeneous k := by
    intro α
    dsimp only [colK, colPoly]
    cases hch : chooseIdx α with
    | none =>
      dsimp only
      rw [MvPolynomial.map_monomial, map_one]
      exact isHomogeneous_monomial_sum α.1 (1 : K) k (mem_degMonoms.mp α.2)
    | some i =>
      dsimp only
      have hi : e ≤ α.1 i := by
        dsimp only [chooseIdx] at hch
        split_ifs at hch with hex
        · cases hch; exact Classical.choose_spec hex
      have hβ : (α.1 - Finsupp.single i e).sum (fun _ a => a) = k - e := by
        have hadd : (α.1 - Finsupp.single i e) + Finsupp.single i e = α.1 := by
          ext j; by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [hj]
        have hsum := congrArg (fun m : Fin n →₀ ℕ => m.sum fun _ a => a) hadd
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, mem_degMonoms.mp α.2] at hsum
        omega
      have hkge : e ≤ k := by
        have hle : α.1 i ≤ α.1.sum (fun _ a => a) := by
          by_cases hmem : i ∈ α.1.support
          · exact Finset.single_le_sum (f := fun j => α.1 j) (fun _ _ => Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        rw [mem_degMonoms.mp α.2] at hle
        omega
      rw [map_mul, map_add, MvPolynomial.map_monomial, map_one, map_pow, MvPolynomial.map_X,
        map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
      have h1 : (MvPolynomial.monomial (α.1 - Finsupp.single i e) (1 : K)).IsHomogeneous (k - e) :=
        isHomogeneous_monomial_sum _ _ _ hβ
      have h2 : (MvPolynomial.X i ^ e : MvPolynomial (Fin n) K).IsHomogeneous e := by
        simpa using (MvPolynomial.isHomogeneous_X K i).pow e
      have h3 : (MvPolynomial.C (φ Polynomial.X) *
          MvPolynomial.map (φ.comp Polynomial.C) (topPart e (g i))).IsHomogeneous e := by
        have ht : (topPart e (g i)).IsHomogeneous e := MvPolynomial.homogeneousComponent_isHomogeneous e (g i)
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (ht.map _)
      simpa [Nat.sub_add_cancel hkge] using h1.mul (h2.add h3)
  have hp_eq : p = ∑ α : ι, MvPolynomial.C (c α) * colK α := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ DegMonoms n k
    · have hrow := congrFun hsol ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, MK, Matrix.map_apply, M, Matrix.of_apply, rhs] at hrow
      rw [← hrow]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [colK]
      rw [mul_comm, MvPolynomial.coeff_map]
    · have hpm : MvPolynomial.coeff m p = 0 := by
        by_contra hne
        exact hm (mem_degMonoms.mpr (by simpa [Finsupp.weight_apply] using hp hne))
      rw [hpm]
      symm
      refine Finset.sum_eq_zero fun α _ => ?_
      have hcm : MvPolynomial.coeff m (colK α) = 0 := by
        by_contra hne
        exact hm (mem_degMonoms.mpr (by simpa [Finsupp.weight_apply] using hcolK_hom α hne))
      simp [hcm]
  let b : MvPolynomial (Fin n) K :=
    ∑ α : ι, if chooseIdx α = none then MvPolynomial.C (c α) * MvPolynomial.monomial α.1 1 else 0
  let q (i : Fin n) : MvPolynomial (Fin n) K :=
    ∑ α : ι, if chooseIdx α = some i then
      MvPolynomial.C (c α) * MvPolynomial.monomial (α.1 - Finsupp.single i e) 1 else 0
  refine ⟨b, q, ?_, ?_, ?_⟩
  · intro m hm i
    have hmem : m ∈ (Finset.univ : Finset ι).biUnion (fun α =>
        (if chooseIdx α = none then MvPolynomial.C (c α) * MvPolynomial.monomial α.1 (1 : K) else 0).support) :=
      MvPolynomial.support_sum hm
    rcases Finset.mem_biUnion.mp hmem with ⟨α, _, hαm⟩
    by_cases hch : chooseIdx α = none
    · rw [if_pos hch] at hαm
      have hmα : m = α.1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one] at hαm
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hαm)
      subst hmα
      dsimp only [chooseIdx] at hch
      split_ifs at hch with hex
      push Not at hex
      exact hex i
    · simp [hch] at hαm
  · intro i
    by_cases hq0 : q i = 0
    · exact Or.inr hq0
    · left
      have hle : (q i).totalDegree ≤ k - e := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
        by_cases hch : chooseIdx α = some i
        · rw [if_pos hch, MvPolynomial.C_mul_monomial, mul_one]
          refine (MvPolynomial.totalDegree_monomial_le (α.1 - Finsupp.single i e) (c α)).trans ?_
          have hi : e ≤ α.1 i := by
            dsimp only [chooseIdx] at hch
            split_ifs at hch with hex
            · cases hch; exact Classical.choose_spec hex
          have hadd : (α.1 - Finsupp.single i e) + Finsupp.single i e = α.1 := by
            ext j; by_cases hj : j = i
            · subst hj; simp [hi]
            · simp [hj]
          have hsum := congrArg (fun m : Fin n →₀ ℕ => m.sum fun _ a => a) hadd
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, mem_degMonoms.mp α.2] at hsum
          change ((α.1 - Finsupp.single i e).sum fun _ a => a) ≤ k - e
          omega
        · simp [hch]
      have hke : e ≤ k := by
        by_contra hlt
        apply hq0
        refine Finset.sum_eq_zero fun α _ => ?_
        have hch : chooseIdx α ≠ some i := by
          intro heq
          have hi : e ≤ α.1 i := by
            dsimp only [chooseIdx] at heq
            split_ifs at heq with hex
            · cases heq; exact Classical.choose_spec hex
          have hle' : α.1 i ≤ α.1.sum (fun _ a => a) := by
            by_cases hmem : i ∈ α.1.support
            · exact Finset.single_le_sum (f := fun j => α.1 j) (fun _ _ => Nat.zero_le _) hmem
            · simp [Finsupp.notMem_support_iff.mp hmem]
          rw [mem_degMonoms.mp α.2] at hle'
          omega
        simp [hch]
      omega
  · rw [hp_eq]
    have hφX : φ Polynomial.X = s := by simp [φ]
    have hφC : φ.comp Polynomial.C = algebraMap ℂ K := by ext z; simp [φ]
    have hsum_q : (∑ i : Fin n, q i *
        (MvPolynomial.X i ^ e + MvPolynomial.C s *
          MvPolynomial.map (algebraMap ℂ K) (topPart e (g i)))) =
        ∑ α : ι, match chooseIdx α with
          | none => 0
          | some i => MvPolynomial.C (c α) * colK α := by
      simp_rw [q, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      cases hch : chooseIdx α with
      | none => simp
      | some i =>
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
          dsimp only [colK, colPoly]
          rw [hch]
          dsimp only
          rw [map_mul, map_add, MvPolynomial.map_monomial, map_one (f := φ), map_pow,
            MvPolynomial.map_X, map_mul, MvPolynomial.map_C, MvPolynomial.map_map,
            hφX, hφC, mul_assoc]
        · intro j _ hji
          rw [if_neg (by intro heq; exact hji (Option.some.inj heq).symm), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_q, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    cases hch : chooseIdx α with
    | none =>
      dsimp only [colK, colPoly]
      rw [hch]
      dsimp only
      rw [if_pos rfl, MvPolynomial.map_monomial, map_one, add_zero]
    | some i => simp

/-- **Global Bézout dimension bound over `K`**: `dim_K (K[x_1..x_n] / (x_i^e + s * g_i)) ≤ e^n`. -/
theorem bezout_transc_bound {K : Type*} [Field K] [Algebra ℂ K] {s : K}
    (hs : IsTranscOverC s) {n e : ℕ} (he : 0 < e)
    (g : Fin n → MvPolynomial (Fin n) ℂ) (hg : ∀ i, (g i).totalDegree ≤ e) :
    let h : Fin n → MvPolynomial (Fin n) K :=
      fun i => MvPolynomial.X i ^ e + MvPolynomial.C s * MvPolynomial.map (algebraMap ℂ K) (g i)
    Module.Finite K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range h)) ∧
    Module.finrank K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range h)) ≤ e ^ n := by
  classical
  intro h
  set I := Ideal.span (Set.range h)
  let genSet : Finset (MvPolynomial (Fin n) K ⧸ I) :=
    (BoxMonoms n e).image (fun m => Ideal.Quotient.mk I (MvPolynomial.monomial m 1))
  have hspan : Submodule.span K (genSet : Set (MvPolynomial (Fin n) K ⧸ I)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using Submodule.Quotient.induction_on with | _ p =>
    suffices ∀ d : ℕ, ∀ p : MvPolynomial (Fin n) K, p.totalDegree ≤ d →
        Ideal.Quotient.mk I p ∈ Submodule.span K (genSet : Set (MvPolynomial (Fin n) K ⧸ I)) by
      exact this p.totalDegree p le_rfl
    intro d
    induction d using Nat.strong_induction_on with | h d ih =>
    intro p hpd
    by_cases hd0 : d = 0
    · subst hd0
      have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero hpd
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
      rw [hp0]
      have h0mem : (0 : Fin n →₀ ℕ) ∈ BoxMonoms n e := mem_boxMonoms.mpr fun _ => he
      have hC : (MvPolynomial.C (MvPolynomial.coeff 0 p) : MvPolynomial (Fin n) K) =
          MvPolynomial.coeff 0 p • (MvPolynomial.monomial (0 : Fin n →₀ ℕ) (1 : K)) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.C_apply]
      rw [hC, show Ideal.Quotient.mk I _ = Ideal.Quotient.mkₐ K I _ from rfl, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0mem, rfl⟩)))
    · set ptop := MvPolynomial.homogeneousComponent d p
      set plow := p - ptop
      have hptop_hom : ptop.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d p
      have hplow_deg : plow.totalDegree ≤ d - 1 := by
        refine totalDegree_le_of_coeff_eq_zero fun m hm => ?_
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
        change MvPolynomial.coeff m p - (if m.sum (fun _ a => a) = d then MvPolynomial.coeff m p else 0) = 0
        by_cases hsum : m.sum (fun _ a => a) = d
        · rw [if_pos hsum, sub_self]
        · have hgt : p.totalDegree < m.sum (fun _ a => a) := by omega
          rw [if_neg hsum, sub_zero, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt]
      obtain ⟨b, q, hb, hq, heq⟩ := homogeneous_decomp_step hs g d ptop hptop_hom
      set S1 := ∑ i : Fin n, q i * (MvPolynomial.X i ^ e + MvPolynomial.C s *
        MvPolynomial.map (algebraMap ℂ K) (topPart e (g i)))
      set S2 := ∑ i : Fin n, q i * h i
      set S3 := ∑ i : Fin n, q i * (MvPolynomial.C s *
        MvPolynomial.map (algebraMap ℂ K) (g i - topPart e (g i)))
      have hS : S2 = S1 + S3 := by
        simp only [S1, S2, S3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_add]
        congr 1
        simp only [h, map_sub, mul_sub]
        ring
      have hdiff : p - (b + S2) = plow - S3 := by
        have hp_split : p = ptop + plow := (add_sub_cancel ptop p).symm
        rw [hp_split, heq, hS]
        ring
      have hrem_deg : (plow - S3).totalDegree ≤ d - 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hplow_deg ?_)
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        rcases hq i with hqle | hq0
        · have h1 := MvPolynomial.totalDegree_mul (q i)
            (MvPolynomial.C s * MvPolynomial.map (algebraMap ℂ K) (g i - topPart e (g i)))
          have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C s)
            (MvPolynomial.map (algebraMap ℂ K) (g i - topPart e (g i)))
          rw [MvPolynomial.totalDegree_C, zero_add] at h2
          have hlt := totalDegree_sub_topPart_lt he (g i) (hg i)
          have hmap : (MvPolynomial.map (algebraMap ℂ K) (g i - topPart e (g i))).totalDegree ≤
              (g i - topPart e (g i)).totalDegree := by
            refine totalDegree_le_of_coeff_eq_zero fun m hm => ?_
            rw [MvPolynomial.coeff_map, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hm, map_zero]
          omega
        · simp [hq0]
      have hrem_mem := ih (d - 1) (by omega) _ hrem_deg
      rw [← hdiff] at hrem_mem
      have hI_mem : Ideal.Quotient.mk I S2 = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.sum_mem I fun i _ => Ideal.mul_mem_left I (q i)
          (Ideal.subset_span (Set.mem_range_self i))
      have hb_mem : Ideal.Quotient.mk I b ∈
          Submodule.span K (genSet : Set (MvPolynomial (Fin n) K ⧸ I)) := by
        rw [b.as_sum, map_sum]
        refine Submodule.sum_mem _ fun m hm => ?_
        have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m b) =
            MvPolynomial.coeff m b • MvPolynomial.monomial m (1 : K) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon, show Ideal.Quotient.mk I _ = Ideal.Quotient.mkₐ K I _ from rfl, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, mem_boxMonoms.mpr (hb m hm), rfl⟩)))
      have hsum_mem := Submodule.add_mem _ hrem_mem hb_mem
      rw [map_sub, map_add, hI_mem, add_zero, sub_add_cancel] at hsum_mem
      exact hsum_mem
  have hfin_K : Module.Finite K (MvPolynomial (Fin n) K ⧸ I) :=
    ⟨⟨genSet, hspan⟩⟩
  have hle1 : Module.finrank K (MvPolynomial (Fin n) K ⧸ I) ≤ genSet.card := by
    rw [← finrank_top K (MvPolynomial (Fin n) K ⧸ I), ← hspan]
    simpa using finrank_span_le_card (genSet : Set (MvPolynomial (Fin n) K ⧸ I))
  exact ⟨hfin_K, hle1.trans (Finset.card_image_le.trans (le_of_eq (card_boxMonoms n e)))⟩

end Mo126899

namespace MO126899B2

/-! ### Helper lemmas for quotients and maximal ideals -/

lemma ideal_map_mk_isMaximal {R : Type*} [CommRing R] {I m : Ideal R}
    [hm : m.IsMaximal] (hle : I ≤ m) :
    (m.map (Ideal.Quotient.mk I)).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hf : IsField (R ⧸ m) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm
  exact (DoubleQuot.quotQuotEquivQuotOfLE hle).toMulEquiv.isField hf

lemma ideal_map_ringEquiv_isMaximal {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m : Ideal R} [hm : m.IsMaximal] :
    (m.map e.toRingHom).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hf : IsField (R ⧸ m) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm
  exact (Ideal.quotientEquiv m (m.map e.toRingHom) e rfl).symm.toMulEquiv.isField hf

lemma pointIdeal_isMaximal {n : ℕ} (p : Fin n → ℂ) : (pointIdeal p).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hsurj : Function.Surjective (MvPolynomial.eval p : CoordinateRing n →+* ℂ) :=
    fun z => ⟨MvPolynomial.C z, MvPolynomial.eval_C z⟩
  let e : (CoordinateRing n ⧸ pointIdeal p) ≃+* ℂ :=
    RingHom.quotientKerEquivOfSurjective hsurj
  exact e.toMulEquiv.isField (Field.toIsField ℂ)

/-! ### Part 2A: Regular local rings are domains and admit a regular system of parameters -/

/-- If `R` is a Noetherian local ring and `x ∈ m \ m^2`, then the maximal ideal of `R ⧸ (x)` has
    `spanFinrank` at most `m.spanFinrank - 1`. -/
lemma spanFinrank_maximalIdeal_quot_span_singleton_le
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))] :
    (IsLocalRing.maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank + 1 ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
  set m := IsLocalRing.maximalIdeal R
  set I := Ideal.span ({x} : Set R)
  have hI_le : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  set π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hm_quot : IsLocalRing.maximalIdeal (R ⧸ I) = m.map π :=
    (IsLocalRing.eq_maximalIdeal (ideal_map_mk_isMaximal hI_le)).symm
  have htx_ne : m.toCotangent ⟨x, hx⟩ ≠ 0 := by
    rw [ne_eq, Ideal.toCotangent_eq_zero]
    exact hx2
  set k := IsLocalRing.ResidueField R
  set V := IsLocalRing.CotangentSpace R
  have : Module.Finite k V := inferInstance
  set v0 : V := m.toCotangent ⟨x, hx⟩
  have hv0 : v0 ≠ 0 := htx_ne
  -- Complement `k ∙ v0` in `V`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span k ({v0} : Set V))
  have : Module.Finite k W := inferInstance
  let bW : Module.Basis (Fin (Module.finrank k W)) k W := Module.finBasis k W
  have hfin_add : Module.finrank k (Submodule.span k ({v0} : Set V)) + Module.finrank k W =
      Module.finrank k V := Submodule.finrank_add_eq_of_isCompl hW
  have hfin_v0 : Module.finrank k (Submodule.span k ({v0} : Set V)) = 1 :=
    finrank_span_singleton hv0
  have hfin_W : Module.finrank k W + 1 = Module.finrank k V := by omega
  -- Lift each basis vector `bW i` of `W` to an element `g i ∈ m`.
  have hlift : ∀ i : Fin (Module.finrank k W), ∃ y : m, m.toCotangent y = (bW i : V) :=
    fun i => m.toCotangent_surjective (bW i : V)
  choose g hg using hlift
  set S : Set m := insert ⟨x, hx⟩ (Set.range g)
  have hspan_V : Submodule.span k (m.toCotangent '' S) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw_sup : w ∈ Submodule.span k ({v0} : Set V) ⊔ W := by
      rw [hW.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hw_sup with ⟨u, hu, z, hz, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      exact Submodule.smul_mem _ c
        (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_insert _ _, rfl⟩)
    · have hz_span : (⟨z, hz⟩ : W) ∈ Submodule.span k (Set.range bW) := by
        rw [bW.span_eq]; trivial
      have hmem_W : ∀ (y : W), y ∈ Submodule.span k (Set.range bW) →
          (y : V) ∈ Submodule.span k (m.toCotangent '' S) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨i, rfl⟩
          exact Submodule.subset_span ⟨g i, Set.mem_insert_of_mem _ (Set.mem_range_self i), hg i⟩
        | zero => exact Submodule.zero_mem _
        | add u1 u2 _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
        | smul c u _ ih => exact Submodule.smul_mem _ c ih
      exact hmem_W ⟨z, hz⟩ hz_span
  have hspan_m : Submodule.span R S = ⊤ :=
    (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspan_V
  set T_set : Set (R ⧸ I) := Set.range (fun i : Fin (Module.finrank k W) => π (g i).1)
  have hT_fin : T_set.Finite := Set.finite_range _
  have hT_card : T_set.ncard ≤ Module.finrank k W := by
    calc T_set.ncard
        = ((fun i : Fin (Module.finrank k W) => π (g i).1) '' Set.univ).ncard := by
            simp [T_set]
      _ ≤ (Set.univ : Set (Fin (Module.finrank k W))).ncard := Set.ncard_image_le
      _ = Module.finrank k W := by simp
  have hT_span : Ideal.span T_set = IsLocalRing.maximalIdeal (R ⧸ I) := by
    rw [hm_quot]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem π (g i).2
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      have hy_m : (⟨y, hy⟩ : m) ∈ Submodule.span R S := by rw [hspan_m]; trivial
      have hmem : ∀ z : m, z ∈ Submodule.span R S → π z.1 ∈ Ideal.span T_set := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          rcases hu with rfl | ⟨i, rfl⟩
          · have : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.subset_span (Set.mem_singleton x))
            simp [this]
          · exact Ideal.subset_span ⟨i, rfl⟩
        | zero => exact (Ideal.span T_set).zero_mem
        | add u1 u2 _ _ ih1 ih2 =>
          simpa [map_add] using (Ideal.span T_set).add_mem ih1 ih2
        | smul r u _ ih =>
          have : π (r • u).1 = π r * π u.1 := by simp [map_mul]
          rw [this]
          exact Ideal.mul_mem_left _ _ ih
      exact hmem ⟨y, hy⟩ hy_m
  have hle_T : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank ≤ T_set.ncard := by
    rw [← hT_span]
    exact Submodule.spanFinrank_span_le_ncard_of_finite hT_fin
  have hfin_eq : (IsLocalRing.maximalIdeal R).spanFinrank = Module.finrank k V := by
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  change (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank + 1 ≤
    (IsLocalRing.maximalIdeal R).spanFinrank
  omega

/-- Every regular local ring `R` with `(maximalIdeal R).spanFinrank = d` is an integral domain and
    admits an `R`-regular sequence of length `d` generating `maximalIdeal R`. -/
theorem isDomain_and_exists_regular_seq_of_isRegularLocalRing :
    ∀ (d : ℕ) {R : Type*} [CommRing R] [IsRegularLocalRing R],
      (IsLocalRing.maximalIdeal R).spanFinrank = d →
      IsDomain R ∧ ∃ rs : List R, rs.length = d ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal R ∧ RingTheory.Sequence.IsRegular R rs
  | 0, R, _, hreg, hd => by
    have hcot0 : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = 0 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      exact hd
    have hfield : IsField R := IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp hcot0
    let : Field R := hfield.toField
    have hm_bot : IsLocalRing.maximalIdeal R = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    refine ⟨inferInstance, [], rfl, by simp [hm_bot], RingTheory.Sequence.IsRegular.nil R R⟩
  | d + 1, R, _, hreg, hd => by
    set m := IsLocalRing.maximalIdeal R
    have hdim : ringKrullDim R = (d + 1 : ℕ) := by
      have := hreg.spanFinrank_maximalIdeal
      rw [hd] at this
      exact this.symm
    set minP : Set (Ideal R) := (⊥ : Ideal R).minimalPrimes
    have hminP_fin : minP.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)
    set S : Set (Ideal R) := insert (m ^ 2) minP
    have hS_fin : S.Finite := hminP_fin.insert _
    have hx_exists : ∃ x ∈ m, x ∉ m ^ 2 ∧ ∀ p ∈ minP, x ∉ p := by
      by_contra hall
      push Not at hall
      have hsub : (m : Set R) ⊆ ⋃ I ∈ S, (I : Set R) := by
        intro x hx
        by_cases hx2 : x ∈ m ^ 2
        · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
        · obtain ⟨p, hp, hxp⟩ := hall x hx hx2
          exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
      have hp_prime : ∀ I ∈ S, I ≠ m ^ 2 → I ≠ m ^ 2 → I.IsPrime := by
        intro I hI hne _
        rcases Set.mem_insert_iff.mp hI with rfl | hIp
        · exact absurd rfl hne
        · exact hIp.1.1
      obtain ⟨I, hI_mem, hm_le⟩ :=
        (Ideal.subset_union_prime_finite hS_fin (m ^ 2) (m ^ 2) hp_prime).mp hsub
      rcases Set.mem_insert_iff.mp hI_mem with rfl | hI_min
      · have hm_le_smul : m ≤ m • m := by rwa [smul_eq_mul, ← pow_two]
        have hm_bot : m = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian _) hm_le_smul
            (IsLocalRing.maximalIdeal_le_jacobson _)
        have : m.spanFinrank = 0 := by rw [hm_bot]; simp
        omega
      · have hm_eq : m = I := (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hI_min.1.1.ne_top hm_le
        have : I.IsPrime := hI_min.1.1
        have hm_ht0 : m.height = 0 := by
          rw [hm_eq]
          exact Ideal.height_eq_zero_iff.mpr hI_min
        have hdim0 : ringKrullDim R = 0 := by
          rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hm_ht0]
          rfl
        rw [hdim] at hdim0
        have : (d + 1 : ℕ) = 0 := by exact_mod_cast hdim0
        omega
    obtain ⟨x, hx, hx2, hx_min⟩ := hx_exists
    set I := Ideal.span ({x} : Set R)
    have hI_le : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hI_ne_top : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hI_le
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
    have : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hann_bot : Module.annihilator R R = ⊥ := by
      ext r
      simp only [Module.mem_annihilator, Submodule.mem_bot]
      exact ⟨fun h => by simpa using h 1, fun h y => by rw [h, zero_smul]⟩
    have hdim_quot_succ : ringKrullDim (R ⧸ I) + 1 = ringKrullDim R := by
      have hI_eq : I = x • (⊤ : Ideal R) := by
        simp [I, ← Submodule.ideal_span_singleton_smul]
      rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R hI_eq).toRingEquiv,
        ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
      exact Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
        (R := R) (M := R) (x := x) (fun q hq => hx_min q (by rwa [hann_bot] at hq)) hx
    have hdim_quot : ringKrullDim (R ⧸ I) = (d : ℕ) := by
      rw [hdim] at hdim_quot_succ
      cases hq : ringKrullDim (R ⧸ I) with
      | bot =>
        rw [hq] at hdim_quot_succ
        simp at hdim_quot_succ
        exact absurd hdim_quot_succ WithBot.bot_ne_coe
      | coe a =>
        rw [hq] at hdim_quot_succ
        cases a with
        | top =>
          have htop1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
            have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := rfl
            rw [h1, ← WithBot.coe_add, top_add]
          rw [htop1] at hdim_quot_succ
          have htop : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_injective (by
            simpa using hdim_quot_succ)
          exact absurd htop (ENat.top_ne_natCast (d + 1))
        | coe k =>
          have hk : k + 1 = d + 1 := by exact_mod_cast hdim_quot_succ
          have : k = d := by omega
          subst this; rfl
    have hsf_le : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank ≤ d := by
      have h : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank + 1 ≤ m.spanFinrank :=
        spanFinrank_maximalIdeal_quot_span_singleton_le hx hx2
      omega
    have hreg_quot : IsRegularLocalRing (R ⧸ I) :=
      IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
        (by rw [hdim_quot]; exact_mod_cast hsf_le)
    have hsf_eq : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank = d := by
      have := hreg_quot.spanFinrank_maximalIdeal
      rw [hdim_quot] at this
      exact_mod_cast this
    obtain ⟨hdom_quot, rs', hrs'_len, hrs'_gen, hrs'_reg⟩ :=
      isDomain_and_exists_regular_seq_of_isRegularLocalRing d hsf_eq
    have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_quot
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ I)
    have : p.IsPrime := hp_min.1.1
    have hxp : x ∉ p := hx_min p hp_min
    have hp_le_smul : p ≤ m • p := by
      intro a ha
      have haI : a ∈ I := hp_le ha
      rw [Ideal.mem_span_singleton] at haI
      obtain ⟨b, rfl⟩ := haI
      have hb : b ∈ p := (‹p.IsPrime›.mul_mem_iff_mem_or_mem.mp ha).resolve_left hxp
      rw [smul_eq_mul]
      exact Ideal.mul_mem_mul hx hb
    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m p (IsNoetherian.noetherian _) hp_le_smul
        (IsLocalRing.maximalIdeal_le_jacobson _)
    have hbot_prime : (⊥ : Ideal R).IsPrime := hp_bot ▸ ‹p.IsPrime›
    have hdom_R : IsDomain R :=
      (RingEquiv.quotientBot R).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime ⊥).mpr hbot_prime)
    have hx_ne : x ≠ 0 := by
      intro h0
      subst h0
      exact hxp p.zero_mem
    have hx_reg : IsSMulRegular R x := fun a b hab => mul_left_cancel₀ hx_ne hab
    have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
    let liftEl : (R ⧸ I) → R := fun y => (hsurj y).choose
    have hlift_spec : ∀ y, Ideal.Quotient.mk I (liftEl y) = y := fun y => (hsurj y).choose_spec
    let rs0 : List R := rs'.map liftEl
    have hrs0_map : rs0.map (Ideal.Quotient.mk I) = rs' := by
      simp [rs0, List.map_map, Function.comp_def, hlift_spec]
    refine ⟨hdom_R, x :: rs0, by simp [rs0, hrs'_len], ?_, ?_⟩
    · have hm_quot : IsLocalRing.maximalIdeal (R ⧸ I) = m.map (Ideal.Quotient.mk I) :=
        (IsLocalRing.eq_maximalIdeal (ideal_map_mk_isMaximal hI_le)).symm
      have hof_map : (Ideal.ofList rs0).map (Ideal.Quotient.mk I) = Ideal.ofList rs' := by
        simp only [Ideal.ofList, Ideal.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, ← hrs0_map, List.mem_map]
      have hcomap_eq : (Ideal.ofList rs0).map (Ideal.Quotient.mk I) = m.map (Ideal.Quotient.mk I) := by
        rw [hof_map, hrs'_gen, hm_quot]
      have hsup : I ⊔ Ideal.ofList rs0 = m := by
        have := congrArg (Ideal.comap (Ideal.Quotient.mk I)) hcomap_eq
        rw [Ideal.comap_map_of_surjective' _ hsurj, Ideal.comap_map_of_surjective' _ hsurj,
          Ideal.mk_ker, sup_comm _ I, sup_comm _ I, sup_eq_right.mpr hI_le] at this
        exact this
      have hcons : Ideal.ofList (x :: rs0) = I ⊔ Ideal.ofList rs0 := by
        simp only [Ideal.ofList, I]
        have hset : ({r : R | r ∈ x :: rs0} : Set R) = insert x {r : R | r ∈ rs0} := by
          ext r; simp
        rw [hset, Ideal.span_insert]
      rw [hcons, hsup]
    · rw [RingTheory.Sequence.isRegular_cons_iff]
      refine ⟨hx_reg, ?_⟩
      let e : QuotSMulTop x R ≃ₗ[R] (R ⧸ I) :=
        Submodule.quotEquivOfEq (x • (⊤ : Submodule R R)) I (by
          simp [I, ← Submodule.ideal_span_singleton_smul])
      rw [LinearEquiv.isRegular_congr e rs0]
      have hrel : List.Forall₂ (fun (r : R) (s : R ⧸ I) =>
          ∀ y : R ⧸ I, (AddEquiv.refl (R ⧸ I)) (r • y) = s • (AddEquiv.refl (R ⧸ I)) y) rs0 rs' := by
        rw [← hrs0_map, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun r _ y => rfl
      exact (AddEquiv.isRegular_congr (e := AddEquiv.refl (R ⧸ I)) hrel).mpr hrs'_reg

lemma isDomain_of_isRegularLocalRing {R : Type*} [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  (isDomain_and_exists_regular_seq_of_isRegularLocalRing
    (IsLocalRing.maximalIdeal R).spanFinrank rfl).1

lemma exists_regular_seq_maximalIdeal_of_isRegularLocalRing
    {R : Type*} [CommRing R] [IsRegularLocalRing R] :
    ∃ rs : List R, (rs.length : WithBot ℕ∞) = ringKrullDim R ∧
      Ideal.ofList rs = IsLocalRing.maximalIdeal R ∧ RingTheory.Sequence.IsRegular R rs := by
  obtain ⟨_, rs, hlen, hgen, hreg⟩ :=
    isDomain_and_exists_regular_seq_of_isRegularLocalRing
      (IsLocalRing.maximalIdeal R).spanFinrank rfl
  refine ⟨rs, ?_, hgen, hreg⟩
  rw [hlen]
  exact IsRegularLocalRing.spanFinrank_maximalIdeal

/-! ### Part 2B: Catenarity of `MvPolynomial (Fin n) k` and `LocalRingAt 0` -/

/-- An injective integral ring extension preserves `ringKrullDim`. -/
lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  by_cases hR : Nontrivial R
  · have : Nontrivial S := Function.Injective.nontrivial hinj
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    have hneR : Nonempty (PrimeSpectrum R) := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal R
      exact ⟨⟨m, hm.isPrime⟩⟩
    have hneS : Nonempty (PrimeSpectrum S) := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal S
      exact ⟨⟨m, hm.isPrime⟩⟩
    apply le_antisymm
    · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun p => ?_)
      have hbuild : ∀ (k : ℕ) (hk : k ≤ p.length),
          ∃ q : Fin (k + 1) → PrimeSpectrum S,
            (∀ i : Fin (k + 1), (q i).asIdeal.LiesOver (p ⟨i.1, by omega⟩).asIdeal) ∧
            StrictMono q := by
        intro k
        induction k with
        | zero =>
          intro hk
          obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (p ⟨0, by omega⟩).asIdeal
              (⊥ : Ideal S) (by
                intro x hx
                have hx0 : x = 0 := hinj (by simpa using hx)
                subst hx0; exact (p ⟨0, by omega⟩).asIdeal.zero_mem)
          refine ⟨fun _ => ⟨Q, hQ_prime⟩, fun i => ?_, fun a b hab => by omega⟩
          have hi0 : i.1 = 0 := by omega
          have hlo : Q.LiesOver (p ⟨0, by omega⟩).asIdeal := ⟨hQ_over.symm⟩
          simpa [hi0] using hlo
        | succ k ih =>
          intro hk
          obtain ⟨q, hq_over, hq_mono⟩ := ih (by omega)
          have hlt : (p ⟨k, by omega⟩).asIdeal < (p ⟨k + 1, by omega⟩).asIdeal :=
            p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          have hunder : (q ⟨k, by omega⟩).asIdeal.comap (algebraMap R S) =
              (p ⟨k, by omega⟩).asIdeal := (hq_over ⟨k, by omega⟩).over.symm
          obtain ⟨Q, hQ_le, hQ_prime, hQ_over⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (S := S)
              (p ⟨k + 1, by omega⟩).asIdeal (q ⟨k, by omega⟩).asIdeal
              (by rw [hunder]; exact hlt.le)
          have hQ_lt : q ⟨k, by omega⟩ < ⟨Q, hQ_prime⟩ := by
            refine lt_of_le_of_ne hQ_le ?_
            intro heq
            have h1 : (q ⟨k, by omega⟩).asIdeal = Q := congrArg PrimeSpectrum.asIdeal heq
            have h2 : (p ⟨k, by omega⟩).asIdeal = (p ⟨k + 1, by omega⟩).asIdeal := by
              rw [← hunder, h1, hQ_over]
            exact hlt.ne h2
          let q' : Fin (k + 2) → PrimeSpectrum S := fun i =>
            if h : i.1 < k + 1 then q ⟨i.1, h⟩ else ⟨Q, hQ_prime⟩
          refine ⟨q', fun i => ?_, fun a b hab => ?_⟩
          · by_cases h : i.1 < k + 1
            · simp only [q', dif_pos h]; exact hq_over ⟨i.1, h⟩
            · have hi : i.1 = k + 1 := by omega
              simp only [q', dif_neg h]
              have hlo : Q.LiesOver (p ⟨k + 1, by omega⟩).asIdeal := ⟨hQ_over.symm⟩
              simpa [hi] using hlo
          · by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
            · simp only [q', dif_pos ha, dif_pos hb]
              exact hq_mono (Fin.mk_lt_mk.mpr hab)
            · simp only [q', dif_pos ha, dif_neg hb]
              have ha_le : (⟨a.1, ha⟩ : Fin (k + 1)) ≤ ⟨k, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
              exact lt_of_le_of_lt (hq_mono.monotone ha_le) hQ_lt
            · omega
            · omega
      obtain ⟨q, _, hq_mono⟩ := hbuild p.length le_rfl
      let qS : LTSeries (PrimeSpectrum S) :=
        ⟨p.length, q, fun _ => hq_mono Fin.castSucc_lt_succ⟩
      exact le_iSup_of_le qS le_rfl
    · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun q => ?_)
      let p : LTSeries (PrimeSpectrum R) :=
        ⟨q.length, fun i => PrimeSpectrum.comap (algebraMap R S) (q i), fun i =>
          Ideal.IsIntegral.comap_lt_comap (R := R) (q.step i)⟩
      exact le_iSup_of_le p le_rfl
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hS : Subsingleton S :=
      RingHom.codomain_trivial (algebraMap R S)
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]

/-- Every maximal ideal of `MvPolynomial (Fin s) k` over a field `k` has height `s`. -/
lemma height_isMaximal_mvPolynomial {k : Type*} [Field k] :
    ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) k)) [m.IsMaximal], m.height = s
  | 0, m, hm => by
    let e := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    have hf : IsField (MvPolynomial (Fin 0) k) := e.toMulEquiv.isField (Field.toIsField k)
    let : Field (MvPolynomial (Fin 0) k) := hf.toField
    have hm_bot : m = ⊥ := (Ideal.eq_bot_or_top m).resolve_right hm.ne_top
    simp [hm_bot]
  | s + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv k s).toRingEquiv
    set M := m.map e.toRingHom
    have hM_max : M.IsMaximal := ideal_map_ringEquiv_isMaximal e
    have : IsJacobsonRing (MvPolynomial (Fin s) k) :=
      isJacobsonRing_of_finiteType (A := k) (B := MvPolynomial (Fin s) k)
    set p := M.comap (Polynomial.C : MvPolynomial (Fin s) k →+* Polynomial (MvPolynomial (Fin s) k))
    have hp_max : p.IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing (R := MvPolynomial (Fin s) k) (P := M)
    have : M.LiesOver p := ⟨rfl⟩
    have hM_ht : M.height = p.height + 1 := Polynomial.height_eq_height_add_one p M
    have hp_ht : p.height = s := height_isMaximal_mvPolynomial s p
    have hm_eq : m.height = M.height := (e.height_map m).symm
    rw [hm_eq, hM_ht, hp_ht]
    norm_cast

/-- Every maximal ideal of an affine domain `MvPolynomial (Fin n) k ⧸ Q` has height equal to
    `ringKrullDim (MvPolynomial (Fin n) k ⧸ Q)`. -/
lemma height_isMaximal_quotient_eq_ringKrullDim {k : Type*} [Field k] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime]
    (M : Ideal (MvPolynomial (Fin n) k ⧸ Q)) [M.IsMaximal] :
    (M.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) := by
  set D := MvPolynomial (Fin n) k ⧸ Q
  have : IsDomain D := (Ideal.Quotient.isDomain_iff_prime Q).mpr inferInstance
  obtain ⟨s, _, g, hinj, hint⟩ :=
    exists_integral_inj_algHom_of_quotient Q ‹Q.IsPrime›.ne_top
  set B := MvPolynomial (Fin s) k
  let : Algebra B D := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B D := by
    rw [Algebra.isIntegral_def]
    exact hint
  have : FaithfulSMul B D := (faithfulSMul_iff_algebraMap_injective B D).mpr hinj
  have hdim_D : ringKrullDim D = (s : ℕ) := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := B) (S := D) hinj,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
    simp
  have hle : (M.height : WithBot ℕ∞) ≤ ringKrullDim D :=
    Ideal.height_le_ringKrullDim_of_isPrime
  refine le_antisymm hle ?_
  rw [hdim_D]
  set m := M.under B
  have hm_max : m.IsMaximal := Ideal.IsMaximal.under B M
  have : M.LiesOver m := ⟨rfl⟩
  have hm_ht : m.height = s := height_isMaximal_mvPolynomial s m
  have hM_eq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m M
  have hs_le : (s : ℕ∞) ≤ M.height := by
    rw [hM_eq, hm_ht]
    exact le_self_add
  exact_mod_cast hs_le

lemma ringKrullDim_localization_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  by_cases hnt : Nontrivial S
  · have : Nontrivial R := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact not_subsingleton S (RingHom.codomain_trivial (algebraMap R S))
    have hneR : Nonempty (PrimeSpectrum R) := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal R
      exact ⟨⟨m, hm.isPrime⟩⟩
    have hneS : Nonempty (PrimeSpectrum S) := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal S
      exact ⟨⟨m, hm.isPrime⟩⟩
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have hinj_c : Function.Injective (PrimeSpectrum.comap (algebraMap R S)) := by
      intro x y hxy
      apply PrimeSpectrum.ext
      have h1 : x.asIdeal.under R = y.asIdeal.under R := congrArg PrimeSpectrum.asIdeal hxy
      have h2 := congrArg (Ideal.map (algebraMap R S)) h1
      rwa [IsLocalization.map_under M S, IsLocalization.map_under M S] at h2
    let l' : LTSeries (PrimeSpectrum R) :=
      ⟨l.length, fun i => PrimeSpectrum.comap (algebraMap R S) (l i),
        fun i => lt_of_le_of_ne
          (Ideal.comap_mono (l.step i).le)
          (fun heq => (l.step i).ne (hinj_c (PrimeSpectrum.ext heq)))⟩
    exact le_iSup_of_le l' le_rfl
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-- For an affine domain `D = MvPolynomial (Fin n) k ⧸ Q` and a prime `P` of `D` with `P.height = 1`,
    `ringKrullDim (D ⧸ P) + 1 = ringKrullDim D`. -/
lemma ringKrullDim_quotient_height_one {k : Type*} [Field k] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime]
    (P : Ideal (MvPolynomial (Fin n) k ⧸ Q)) [P.IsPrime] (hP1 : P.height = 1) :
    ringKrullDim ((MvPolynomial (Fin n) k ⧸ Q) ⧸ P) + 1 =
      ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) := by
  set D := MvPolynomial (Fin n) k ⧸ Q
  have : IsDomain D := (Ideal.Quotient.isDomain_iff_prime Q).mpr inferInstance
  obtain ⟨s, _, g, hinj, hint⟩ :=
    exists_integral_inj_algHom_of_quotient Q ‹Q.IsPrime›.ne_top
  set B := MvPolynomial (Fin s) k
  let : Algebra B D := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B D := by
    rw [Algebra.isIntegral_def]
    exact hint
  have : FaithfulSMul B D := (faithfulSMul_iff_algebraMap_injective B D).mpr hinj
  have hdim_B : ringKrullDim B = (s : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
    simp
  have hdim_D : ringKrullDim D = (s : ℕ) := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := B) (S := D) hinj, hdim_B]
  set p := P.under B
  have : p.IsPrime := Ideal.IsPrime.under B P
  have : P.LiesOver p := ⟨rfl⟩
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hP1
  have hp_ne_bot : p ≠ ⊥ := Ideal.under_ne_bot B hP_ne_bot
  have hp_pos : 1 ≤ p.height := by
    have h0 : p.height ≠ 0 := by rwa [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
  have hp_le1 : p.height ≤ 1 := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
    rw [hP1] at h
    exact le_trans le_self_add h.symm.le
  have hp1 : p.height = 1 := le_antisymm hp_le1 hp_pos
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne_bot
  have hfactors_prod := UniqueFactorizationMonoid.factors_prod ha_ne
  have hmem_prod : (UniqueFactorizationMonoid.factors a).prod ∈ p := by
    obtain ⟨u, hu⟩ := hfactors_prod
    have hprod_eq : (UniqueFactorizationMonoid.factors a).prod = a * (u⁻¹ : Bˣ) := by
      calc (UniqueFactorizationMonoid.factors a).prod
          = (UniqueFactorizationMonoid.factors a).prod * (u : B) * (u⁻¹ : Bˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = a * (u⁻¹ : Bˣ) := by rw [hu]
    rw [hprod_eq]
    exact Ideal.mul_mem_right _ p ha_mem
  obtain ⟨q, hq_mem_f, hq_mem_p⟩ :=
    (‹p.IsPrime›.multiset_prod_mem_iff_exists_mem (UniqueFactorizationMonoid.factors a)).mp hmem_prod
  have hq_prime : Prime q := UniqueFactorizationMonoid.prime_of_factor q hq_mem_f
  have hp_eq : p = Ideal.span {q} := Ideal.eq_span_singleton_of_height_eq_one hp1 hq_mem_p hq_prime
  have hdim_Bp_le : ringKrullDim (B ⧸ p) + 1 ≤ ringKrullDim B := by
    rw [hp_eq]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq_prime.ne_zero)
  obtain ⟨m, hm_max, hp_le_m⟩ := Ideal.exists_le_maximal p ‹p.IsPrime›.ne_top
  set Bm := Localization.AtPrime m
  have hdim_Bm : ringKrullDim Bm = (s : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m Bm, height_isMaximal_mvPolynomial s m]
    norm_cast
  have hq_mem_max : algebraMap B Bm q ∈ IsLocalRing.maximalIdeal Bm := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hp_le_m hq_mem_p)
  have hq_nzd : algebraMap B Bm q ∈ nonZeroDivisors Bm := by
    have hq_ne : algebraMap B Bm q ≠ 0 := by
      intro h0
      exact hq_prime.ne_zero (IsLocalization.injective Bm m.primeCompl_le_nonZeroDivisors
        (by simpa using h0))
    exact mem_nonZeroDivisors_of_ne_zero hq_ne
  have hdim_Bm_q : ringKrullDim (Bm ⧸ Ideal.span {algebraMap B Bm q}) + 1 = ringKrullDim Bm :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hq_nzd hq_mem_max
  have hmap_p : p.map (algebraMap B Bm) = Ideal.span {algebraMap B Bm q} := by
    rw [hp_eq, Ideal.map_span, Set.image_singleton]
  have hdim_loc_le : ringKrullDim (Bm ⧸ p.map (algebraMap B Bm)) ≤ ringKrullDim (B ⧸ p) :=
    ringKrullDim_localization_le (S := Bm ⧸ p.map (algebraMap B Bm))
      (Algebra.algebraMapSubmonoid (B ⧸ p) m.primeCompl)
  have hdim_Bp_ge : ringKrullDim B ≤ ringKrullDim (B ⧸ p) + 1 := by
    rw [hdim_B, ← hdim_Bm, ← hdim_Bm_q, ← hmap_p]
    gcongr
  have hdim_Bp : ringKrullDim (B ⧸ p) + 1 = ringKrullDim B := le_antisymm hdim_Bp_le hdim_Bp_ge
  let alg : Algebra (B ⧸ p) (D ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (‹P.LiesOver p›.over))
  have hint_quot : @Algebra.IsIntegral (B ⧸ p) (D ⧸ P) _ _ alg :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver (A := B) (B := D) P p
  have hquot_inj : Function.Injective (@algebraMap (B ⧸ p) (D ⧸ P) _ _ alg) := by
    intro x y hxy
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    have hxy' : Ideal.Quotient.mk P (algebraMap B D x0) = Ideal.Quotient.mk P (algebraMap B D y0) :=
      hxy
    rw [Ideal.Quotient.eq, ← map_sub] at hxy'
    exact hxy'
  have hdim_DP : ringKrullDim (D ⧸ P) = ringKrullDim (B ⧸ p) :=
    (@ringKrullDim_eq_of_isIntegral_of_injective (B ⧸ p) (D ⧸ P) _ _ alg hint_quot hquot_inj).symm
  rw [hdim_DP, hdim_Bp, hdim_B, hdim_D]

/-- Catenarity of polynomial rings over a field: for every prime `P` of `MvPolynomial (Fin n) k`,
    `P.height + ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = n`. -/
theorem height_add_ringKrullDim_quotient_mvPolynomial {k : Type*} [Field k] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = (n : ℕ) := by
  set A := MvPolynomial (Fin n) k
  have hdim_A : ringKrullDim A = (n : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
    simp
  have hP_fin : P.FiniteHeight := by
    rw [Ideal.finiteHeight_iff]
    right
    have hle : (P.height : WithBot ℕ∞) ≤ (n : ℕ) := by
      rw [← hdim_A]; exact Ideal.height_le_ringKrullDim_of_isPrime
    have : P.height ≤ (n : ℕ∞) := by exact_mod_cast hle
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) this
  obtain ⟨l, hl_last, hl_len⟩ := Ideal.exists_ltSeries_length_eq_height P
  have hl0 : (l 0).asIdeal = ⊥ := by
    by_contra hne
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < l 0 :=
      lt_of_le_of_ne bot_le (fun h => hne (congrArg PrimeSpectrum.asIdeal h.symm))
    let l' : LTSeries (PrimeSpectrum A) :=
      ⟨l.length + 1,
        fun j => if h : j.1 = 0 then ⟨⊥, Ideal.isPrime_bot⟩ else l ⟨j.1 - 1, by omega⟩,
        fun j => by
          dsimp only [Set.mem_ofPred_eq]
          have hc : j.castSucc.1 = j.1 := Fin.val_castSucc j
          have hs : j.succ.1 = j.1 + 1 := Fin.val_succ j
          have hsucc_ne : j.succ.1 ≠ 0 := by omega
          rw [dif_neg hsucc_ne]
          by_cases hj : j.castSucc.1 = 0
          · rw [dif_pos hj]
            have h0 : j.succ.1 - 1 = 0 := by omega
            have heq : (⟨j.succ.1 - 1, by omega⟩ : Fin (l.length + 1)) = 0 := Fin.ext h0
            rw [heq]; exact hbot_lt
          · rw [dif_neg hj]
            exact l.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
    have hlast' : l'.last = ⟨P, inferInstance⟩ := by
      simp only [l', RelSeries.last]
      exact hl_last
    have hle : (l'.length : ℕ∞) ≤ P.height := by
      have hord : P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum A) :=
        PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩
      rw [hord, Order.height]
      exact le_iSup₂_of_le l' hlast'.le le_rfl
    have hlen' : (l'.length : ℕ∞) = (l.length : ℕ∞) + 1 := rfl
    rw [hlen', hl_len] at hle
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top ‹P.IsPrime›.ne_top)
    rw [← hh] at hle
    have : h + 1 ≤ h := by exact_mod_cast hle
    omega
  have hstep : ∀ (i : ℕ) (hi : i < l.length),
      ringKrullDim (A ⧸ (l ⟨i + 1, by omega⟩).asIdeal) + 1 =
        ringKrullDim (A ⧸ (l ⟨i, by omega⟩).asIdeal) := by
    intro i hi
    set Qi := (l ⟨i, by omega⟩).asIdeal
    set Qi1 := (l ⟨i + 1, by omega⟩).asIdeal
    have : Qi.IsPrime := (l ⟨i, by omega⟩).isPrime
    have : Qi1.IsPrime := (l ⟨i + 1, by omega⟩).isPrime
    have hlt : Qi < Qi1 := l.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    set Pbar := Qi1.map (Ideal.Quotient.mk Qi)
    have : Pbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hlt.le)
    have hPbar_ne_bot : Pbar ≠ ⊥ := by
      intro h0
      have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk Qi)) h0
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hlt.le, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
      exact hlt.ne hcomap.symm
    have hPbar_ht1 : Pbar.height = 1 := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hPbar_fin : Pbar.FiniteHeight := by
          rw [Ideal.finiteHeight_iff]
          right
          have h1 : (Pbar.height : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Qi) :=
            Ideal.height_le_ringKrullDim_of_isPrime
          have h2 : ringKrullDim (A ⧸ Qi) ≤ ringKrullDim A := ringKrullDim_quotient_le Qi
          rw [hdim_A] at h2
          have h3 : Pbar.height ≤ (n : ℕ∞) := by exact_mod_cast le_trans h1 h2
          exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) h3
        obtain ⟨m, hm_last, hm_len⟩ := Ideal.exists_ltSeries_length_eq_height Pbar
        have hm_ge2 : 2 ≤ m.length := by
          have : (1 : ℕ∞) < (m.length : ℕ∞) := hm_len.symm ▸ hgt
          have : 1 < m.length := by exact_mod_cast this
          omega
        have hm0_le : ⊥ ≤ (m ⟨0, by omega⟩).asIdeal := bot_le
        have hm1_lt : (m ⟨1, by omega⟩).asIdeal < Pbar := by
          have hlt_m : m ⟨1, by omega⟩ < m ⟨m.length, by omega⟩ :=
            m.strictMono (Fin.mk_lt_mk.mpr (show 1 < m.length by omega))
          have hlast_eq : (m ⟨m.length, by omega⟩).asIdeal = Pbar :=
            congrArg PrimeSpectrum.asIdeal hm_last
          exact hlast_eq ▸ hlt_m
        have hm1_gt : ⊥ < (m ⟨1, by omega⟩).asIdeal :=
          lt_of_le_of_lt hm0_le (m.strictMono (Fin.mk_lt_mk.mpr (by omega : 0 < 1)))
        set R := (m ⟨1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk Qi)
        have : R.IsPrime := Ideal.IsPrime.comap _
        have hQi_lt_R : Qi < R := by
          refine lt_of_le_of_ne (by
            rw [← Ideal.mk_ker (I := Qi)]
            exact Ideal.comap_mono bot_le) ?_
          intro heq
          have hmap := congrArg (Ideal.map (Ideal.Quotient.mk Qi)) heq
          rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.map_quotient_self] at hmap
          exact hm1_gt.ne hmap
        have hR_lt_Qi1 : R < Qi1 := by
          have hle : R ≤ Qi1 := by
            have := Ideal.comap_mono (f := Ideal.Quotient.mk Qi) hm1_lt.le
            rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
              sup_eq_left.mpr hlt.le] at this
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hmap := congrArg (Ideal.map (Ideal.Quotient.mk Qi)) heq
          rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
          exact hm1_lt.ne hmap
        let l' : LTSeries (PrimeSpectrum A) :=
          ⟨l.length + 1,
            fun j =>
              if h1 : j.1 ≤ i then l ⟨j.1, by omega⟩
              else if h2 : j.1 = i + 1 then ⟨R, inferInstance⟩
              else l ⟨j.1 - 1, by omega⟩,
            fun j => by
              dsimp only [Set.mem_ofPred_eq]
              have hc : j.castSucc.1 = j.1 := Fin.val_castSucc j
              have hs : j.succ.1 = j.1 + 1 := Fin.val_succ j
              by_cases hj1 : j.1 < i
              · have ha : j.castSucc.1 ≤ i := by omega
                have hb : j.succ.1 ≤ i := by omega
                rw [dif_pos ha, dif_pos hb]
                exact l.strictMono (Fin.mk_lt_mk.mpr (by omega))
              · by_cases hj2 : j.1 = i
                · have ha : j.castSucc.1 ≤ i := by omega
                  have hb1 : ¬ (j.succ.1 ≤ i) := by omega
                  have hb2 : j.succ.1 = i + 1 := by omega
                  rw [dif_pos ha, dif_neg hb1, dif_pos hb2]
                  have heq : (⟨j.castSucc.1, by omega⟩ : Fin (l.length + 1)) = ⟨i, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [heq]; exact hQi_lt_R
                · by_cases hj3 : j.1 = i + 1
                  · have ha1 : ¬ (j.castSucc.1 ≤ i) := by omega
                    have ha2 : j.castSucc.1 = i + 1 := by omega
                    have hb1 : ¬ (j.succ.1 ≤ i) := by omega
                    have hb2 : j.succ.1 ≠ i + 1 := by omega
                    rw [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2]
                    have heq : (⟨j.succ.1 - 1, by omega⟩ : Fin (l.length + 1)) = ⟨i + 1, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [heq]; exact hR_lt_Qi1
                  · have ha1 : ¬ (j.castSucc.1 ≤ i) := by omega
                    have ha2 : j.castSucc.1 ≠ i + 1 := by omega
                    have hb1 : ¬ (j.succ.1 ≤ i) := by omega
                    have hb2 : j.succ.1 ≠ i + 1 := by omega
                    rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2]
                    exact l.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
        have hlast' : l'.last = ⟨P, inferInstance⟩ := by
          have h1 : ¬ (l.length + 1 ≤ i) := by omega
          have h2 : l.length + 1 ≠ i + 1 := by omega
          change (if h1 : l.length + 1 ≤ i then _ else if h2 : l.length + 1 = i + 1 then _ else _) = _
          rw [dif_neg h1, dif_neg h2]
          exact hl_last
        have hle : (l'.length : ℕ∞) ≤ P.height := by
          have hord : P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum A) :=
            PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩
          rw [hord, Order.height]
          exact le_iSup₂_of_le l' hlast'.le le_rfl
        have hlen' : (l'.length : ℕ∞) = (l.length : ℕ∞) + 1 := rfl
        rw [hlen', hl_len] at hle
        obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top ‹P.IsPrime›.ne_top)
        rw [← hh] at hle
        have : h + 1 ≤ h := by exact_mod_cast hle
        omega
      · have : IsDomain (A ⧸ Qi) := (Ideal.Quotient.isDomain_iff_prime Qi).mpr inferInstance
        have h0 : Pbar.height ≠ 0 := by rwa [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
        exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
    have hdrop := ringKrullDim_quotient_height_one Qi Pbar hPbar_ht1
    let e := DoubleQuot.quotQuotEquivQuotOfLE hlt.le
    rw [ringKrullDim_eq_of_ringEquiv e.symm]
    exact hdrop
  have hsum : ∀ (k : ℕ) (hk : k ≤ l.length),
      (k : WithBot ℕ∞) + ringKrullDim (A ⧸ (l ⟨k, by omega⟩).asIdeal) = (n : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (0 : WithBot ℕ∞) + ringKrullDim (A ⧸ (l 0).asIdeal) = (n : ℕ)
      rw [zero_add, hl0, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), hdim_A]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have hcast : ((k + 1 : ℕ) : WithBot ℕ∞) = (k : WithBot ℕ∞) + 1 := by norm_cast
      rw [hcast, add_assoc, add_comm (1 : WithBot ℕ∞), h2, h1]
  have hfinal := hsum l.length le_rfl
  have hlast_as : (l ⟨l.length, by omega⟩).asIdeal = P := congrArg PrimeSpectrum.asIdeal hl_last
  rw [hlast_as] at hfinal
  have hlen_cast : (P.height : WithBot ℕ∞) = (l.length : WithBot ℕ∞) := by
    rw [← hl_len]; rfl
  rw [hlen_cast]
  exact hfinal

/-- Catenarity of `LocalRingAt (0 : Fin n → ℂ)`: for every prime `p`,
    `p.height + ringKrullDim (LocalRingAt 0 ⧸ p) = n`. -/
theorem height_add_ringKrullDim_quotient_localRingAt_zero {n : ℕ}
    (p : Ideal (LocalRingAt (0 : Fin n → ℂ))) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (LocalRingAt (0 : Fin n → ℂ) ⧸ p) = (n : ℕ) := by
  set A := CoordinateRing n
  set M0 := pointIdeal (0 : Fin n → ℂ)
  have hM0_max : M0.IsMaximal := pointIdeal_isMaximal (0 : Fin n → ℂ)
  set R := LocalRingAt (0 : Fin n → ℂ)
  set P := p.under A
  have : P.IsPrime := Ideal.IsPrime.under A p
  have hp_ht : p.height = P.height := (IsLocalization.height_under M0.primeCompl p).symm
  have hP_le_M0 : P ≤ M0 := by
    have hp_le := IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top
    intro x hx
    have hmx : algebraMap A R x ∈ IsLocalRing.maximalIdeal R := hp_le hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R M0 x).mp hmx
  have hp_eq_map : p = P.map (algebraMap A R) :=
    (IsLocalization.map_under M0.primeCompl R p).symm
  set M0bar := M0.map (Ideal.Quotient.mk P)
  have hM0bar_max : M0bar.IsMaximal := ideal_map_mk_isMaximal hP_le_M0
  have hsubmon_eq : Algebra.algebraMapSubmonoid (A ⧸ P) M0.primeCompl = M0bar.primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff,
      M0bar, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
      have hab : a - b ∈ P := Ideal.Quotient.eq.mp (hax.trans hbx.symm)
      have haM : a ∈ M0 := by
        have := M0.add_mem (hP_le_M0 hab) hb
        simpa using this
      exact ha haM
    · intro hx
      refine ⟨x, fun hxM => hx ⟨x, hxM, rfl⟩, rfl⟩
  have hloc_map : IsLocalization M0bar.primeCompl (R ⧸ P.map (algebraMap A R)) := by
    rw [← hsubmon_eq]
    infer_instance
  have hdim_quot : ringKrullDim (R ⧸ p) = ringKrullDim (A ⧸ P) := by
    have heq_dim : ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ P.map (algebraMap A R)) := by
      rw [hp_eq_map]
    rw [heq_dim, IsLocalization.AtPrime.ringKrullDim_eq_height M0bar (R ⧸ P.map (algebraMap A R))]
    exact height_isMaximal_quotient_eq_ringKrullDim P M0bar
  rw [hp_ht, hdim_quot]
  exact height_add_ringKrullDim_quotient_mvPolynomial P

end MO126899B2

namespace MO126899B3

/-! ### Part 3A: Ext vanishing for regular sequences in the annihilator -/

/-- If `x` is `M`-regular and annihilates `N`, then `Hom(N, M)` is subsingleton. -/
lemma subsingleton_hom_of_isSMulRegular_ann {R : Type} [CommRing R]
    (N M : ModuleCat.{0} R) {x : R} (reg : IsSMulRegular M x)
    (hx : x ∈ Module.annihilator R N) :
    Subsingleton (N ⟶ M) := by
  refine ⟨fun f g => ?_⟩
  ext a
  have h0 : x • (f a) = x • (g a) := by
    have hfa : x • f a = f (x • a) := (map_smul f.hom x a).symm
    have hga : x • g a = g (x • a) := (map_smul g.hom x a).symm
    have hxa : x • a = 0 := Module.mem_annihilator.mp hx a
    rw [hfa, hga, hxa, map_zero, map_zero]
  exact reg h0

/-- If `x ∈ Module.annihilator R N`, then `x • 𝟙 N = 0` in `ModuleCat R`. -/
lemma smul_id_eq_zero_of_mem_ann {R : Type} [CommRing R] (N : ModuleCat.{0} R)
    {x : R} (hx : x ∈ Module.annihilator R N) :
    x • (𝟙 N : N ⟶ N) = 0 := by
  ext a
  exact Module.mem_annihilator.mp hx a

/-- If `x ∈ Module.annihilator R N`, then `x • α = 0` for every `α : Ext N M i`. -/
lemma smul_ext_eq_zero_of_mem_ann {R : Type} [CommRing R] (N M : ModuleCat.{0} R)
    {x : R} (hx : x ∈ Module.annihilator R N) {i : ℕ} (α : Ext N M i) :
    x • α = 0 := by
  have h1 : x • α = (x • Ext.mk₀ (𝟙 N)).comp α (zero_add i) := by
    rw [Ext.smul_comp, Ext.mk₀_id_comp]
  have h2 : x • Ext.mk₀ (𝟙 N) = 0 := by
    rw [← Ext.mk₀_smul, smul_id_eq_zero_of_mem_ann N hx, Ext.mk₀_zero]
  rw [h1, h2, Ext.zero_comp]

/-- Rees vanishing: if `rs` is weakly `M`-regular and every `r ∈ rs` annihilates `N`,
    then `Ext^i(N, M)` is subsingleton for all `i < rs.length`. -/
lemma subsingleton_ext_of_isWeaklyRegular_ann {R : Type} [CommRing R]
    (N : ModuleCat.{0} R) :
    ∀ (rs : List R) (M : ModuleCat.{0} R),
      RingTheory.Sequence.IsWeaklyRegular M rs →
      (∀ r ∈ rs, r ∈ Module.annihilator R N) →
      ∀ i < rs.length, Subsingleton (Ext N M i)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: rs', M, hreg, hann, i, hi => by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    have hx : x ∈ Module.annihilator R N := hann x List.mem_cons_self
    have hann' : ∀ r ∈ rs', r ∈ Module.annihilator R N :=
      fun r hr => hann r (List.mem_cons_of_mem x hr)
    cases i with
    | zero =>
      have hhom : Subsingleton (N ⟶ M) := subsingleton_hom_of_isSMulRegular_ann N M hreg.1 hx
      exact Ext.homEquiv₀.subsingleton_congr.mpr hhom
    | succ j =>
      have hj : j < rs'.length := Nat.lt_of_succ_lt_succ hi
      have hsub_q : Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) j) :=
        subsingleton_ext_of_isWeaklyRegular_ann N rs' (ModuleCat.of R (QuotSMulTop x M))
          hreg.2 hann' j hj
      let S := M.smulShortComplex x
      have hS : S.ShortExact := hreg.1.smulShortComplex_shortExact
      refine ⟨fun α β => ?_⟩
      have hzero : ∀ γ : Ext N M (j + 1), γ = 0 := by
        intro γ
        have hcomp : γ.comp (Ext.mk₀ S.f) (add_zero (j + 1)) = 0 := by
          change γ.comp (Ext.mk₀ (x • 𝟙 M)) (add_zero (j + 1)) = 0
          rw [Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
          exact smul_ext_eq_zero_of_mem_ann N M hx γ
        obtain ⟨x3, hx3⟩ := Ext.covariant_sequence_exact₁ N hS γ hcomp rfl
        have hx30 : x3 = 0 := @Subsingleton.elim _ hsub_q x3 0
        rw [← hx3, hx30, Ext.zero_comp]
        rfl
      rw [hzero α, hzero β]

/-- Quotient shift for Ext vanishing: if `Ext^i(N, M) = 0` for all `i < d` and `gs` is
    weakly `M`-regular, then `Ext^i(N, M / gs M) = 0` for all `i + gs.length < d`. -/
lemma subsingleton_ext_quot_of_isWeaklyRegular {R : Type} [CommRing R]
    (N : ModuleCat.{0} R) :
    ∀ (gs : List R) (M : ModuleCat.{0} R) (d : ℕ),
      RingTheory.Sequence.IsWeaklyRegular M gs →
      (∀ i < d, Subsingleton (Ext N M i)) →
      ∀ i, i + gs.length < d →
        Subsingleton (Ext N (ModuleCat.of R (M ⧸ Ideal.ofList gs • (⊤ : Submodule R M))) i)
  | [], M, d, _, hvan, i, hi => by
    have hi' : i < d := by simpa using hi
    have hsub : Subsingleton (Ext N M i) := hvan i hi'
    let e : (M ⧸ Ideal.ofList ([] : List R) • (⊤ : Submodule R M)) ≃ₗ[R] M :=
      (Submodule.quotEquivOfEq _ ⊥ (by simp)).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
    refine ⟨fun α β => ?_⟩
    have hzero : ∀ γ : Ext N (ModuleCat.of R (M ⧸ Ideal.ofList ([] : List R) • (⊤ : Submodule R M))) i,
        γ = 0 := by
      intro γ
      have h1 : γ.comp (Ext.mk₀ e.toModuleIso.hom) (add_zero i) = 0 := Subsingleton.elim _ 0
      have h2 := congrArg (fun t => t.comp (Ext.mk₀ e.toModuleIso.inv) (add_zero i)) h1
      rw [Ext.comp_assoc _ _ _ (add_zero i) (add_zero 0) (add_zero i),
        Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id, Ext.zero_comp] at h2
      exact h2
    rw [hzero α, hzero β]
  | x :: gs', M, d, hreg, hvan, i, hi => by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    have hd_pos : 0 < d := by simp at hi; omega
    let S := M.smulShortComplex x
    have hS : S.ShortExact := hreg.1.smulShortComplex_shortExact
    have hvan_q : ∀ j < d - 1, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) j) := by
      intro j hj
      have hj1 : j + 1 < d := by omega
      have hj0 : j < d := by omega
      have hsub1 : Subsingleton (Ext N S.X₁ (j + 1)) := hvan (j + 1) hj1
      have hsub2 : Subsingleton (Ext N S.X₂ j) := hvan j hj0
      refine ⟨fun α β => ?_⟩
      have hzero : ∀ γ : Ext N S.X₃ j, γ = 0 := by
        intro γ
        have hcomp : γ.comp hS.extClass rfl = 0 := Subsingleton.elim _ 0
        obtain ⟨x2, hx2⟩ := Ext.covariant_sequence_exact₃ N hS γ rfl hcomp
        have hx20 : x2 = 0 := Subsingleton.elim x2 0
        rw [← hx2, hx20, Ext.zero_comp]
      rw [hzero α, hzero β]
    have hi' : i + gs'.length < d - 1 := by simp at hi; omega
    have hsub_ih := subsingleton_ext_quot_of_isWeaklyRegular N gs'
      (ModuleCat.of R (QuotSMulTop x M)) (d - 1) hreg.2 hvan_q i hi'
    let e := (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x gs').toModuleIso
    refine ⟨fun α β => ?_⟩
    have hzero : ∀ γ : Ext N (ModuleCat.of R (M ⧸ Ideal.ofList (x :: gs') • (⊤ : Submodule R M))) i,
        γ = 0 := by
      intro γ
      have h1 : γ.comp (Ext.mk₀ e.hom) (add_zero i) = 0 := Subsingleton.elim _ 0
      have h2 := congrArg (fun t => t.comp (Ext.mk₀ e.inv) (add_zero i)) h1
      rw [Ext.comp_assoc _ _ _ (add_zero i) (add_zero 0) (add_zero i),
        Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id, Ext.zero_comp] at h2
      exact h2
    rw [hzero α, hzero β]

/-- Depth bound in a regular local ring: if `rs` is `S`-regular generating `maximalIdeal S`,
    `gs` is `S`-regular, and `maximalIdeal S ∈ associatedPrimes S (S ⧸ ofList gs)`,
    then `rs.length ≤ gs.length`. -/
lemma length_le_of_isRegular_of_mem_associatedPrimes {S : Type} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S]
    (rs gs : List S) (hrs_gen : Ideal.ofList rs = IsLocalRing.maximalIdeal S)
    (hrs_reg : RingTheory.Sequence.IsRegular S rs)
    (hgs_reg : RingTheory.Sequence.IsRegular S gs)
    (hass : IsLocalRing.maximalIdeal S ∈ associatedPrimes S (S ⧸ Ideal.ofList gs)) :
    rs.length ≤ gs.length := by
  by_contra hlt
  push Not at hlt
  set m := IsLocalRing.maximalIdeal S
  set N := ModuleCat.of S (S ⧸ m)
  have hann : ∀ r ∈ rs, r ∈ Module.annihilator S N := by
    intro r hr
    have hrm : r ∈ m := by
      rw [← hrs_gen]
      exact Ideal.subset_span hr
    rw [Module.mem_annihilator]
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk m (r * s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right s m hrm
  have hvan : ∀ i < rs.length, Subsingleton (Ext N (ModuleCat.of S S) i) :=
    subsingleton_ext_of_isWeaklyRegular_ann N rs (ModuleCat.of S S) hrs_reg.1 hann
  have hsub_ext0 :
      Subsingleton (Ext N (ModuleCat.of S (S ⧸ Ideal.ofList gs • (⊤ : Submodule S S))) 0) :=
    subsingleton_ext_quot_of_isWeaklyRegular N gs (ModuleCat.of S S) rs.length hgs_reg.1 hvan 0
      (by simpa using hlt)
  have hsub_hom : Subsingleton (N ⟶ ModuleCat.of S (S ⧸ Ideal.ofList gs • (⊤ : Submodule S S))) :=
    Ext.homEquiv₀.subsingleton_congr.mp hsub_ext0
  obtain ⟨_, φ, hφ_inj⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap m (S ⧸ Ideal.ofList gs)).mp hass
  have hmul : Ideal.ofList gs = Ideal.ofList gs • (⊤ : Submodule S S) := by simp
  let e : (S ⧸ Ideal.ofList gs) ≃ₗ[S] (S ⧸ Ideal.ofList gs • (⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq (Ideal.ofList gs) (Ideal.ofList gs • (⊤ : Submodule S S)) hmul
  let f : N ⟶ ModuleCat.of S (S ⧸ Ideal.ofList gs • (⊤ : Submodule S S)) :=
    ModuleCat.ofHom (e.toLinearMap.comp φ)
  have hf0 : f = 0 := Subsingleton.elim f 0
  have h10 : (1 : S ⧸ m) = 0 := by
    apply hφ_inj
    apply e.injective
    have := congrArg (fun (g : N ⟶ ModuleCat.of S (S ⧸ Ideal.ofList gs • (⊤ : Submodule S S))) =>
      g (1 : S ⧸ m)) hf0
    simpa [f] using this
  have hnt : Nontrivial (S ⧸ m) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  exact zero_ne_one h10.symm

/-! ### Part 3B: Regularity of the local Jacobian partial derivatives -/

/-- The quotient of a `ℂ`-finite ring by any ideal has `ringKrullDim ≤ 0`. -/
lemma ringKrullDim_le_zero_of_finite_complex {A : Type*} [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] : ringKrullDim A ≤ 0 := by
  have : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  have : Ring.KrullDimLE 0 A := inferInstance
  simpa using Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 0 A›

/-- The localization of `LocalRingAt 0` at a prime `p` is a regular local ring. -/
lemma isRegularLocalRing_localization_localRingAt {n : ℕ}
    (p : Ideal (LocalRingAt (0 : Fin n → ℂ))) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  set A := CoordinateRing n
  set M0 := pointIdeal (0 : Fin n → ℂ)
  have : IsRegularRing A := inferInstance
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M0.primeCompl p
  have : (p.comap (algebraMap A (Localization M0.primeCompl))).IsPrime := Ideal.IsPrime.comap _
  have : IsRegularLocalRing (Localization.AtPrime (p.comap (algebraMap A (Localization M0.primeCompl)))) :=
    IsRegularRing.isRegularLocalRing_localization _
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

/-- Localization of a quotient module `R ⧸ I` at `p` is isomorphic as an `R_p`-module
    to `R_p ⧸ I.map (algebraMap R R_p)`. -/
noncomputable def localizedModuleQuotEquiv {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsPrime] (I : Ideal R) :
    LocalizedModule.AtPrime p (R ⧸ I) ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) := by
  set S := Localization.AtPrime p
  -- `S ⧸ I.map (algebraMap R S)` is a localized module of `R ⧸ I` at `p.primeCompl`!
  let f : (R ⧸ I) →ₗ[R] (S ⧸ I.map (algebraMap R S)) :=
    Submodule.mapQ I ((I.map (algebraMap R S)).restrictScalars R) (Algebra.linearMap R S)
      (by intro x hx; exact Ideal.mem_map_of_mem (algebraMap R S) hx)
  have hloc : IsLocalizedModule p.primeCompl f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      constructor
      · intro x y hxy
        have hsub : (s : R) • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
        obtain ⟨u, hu⟩ := IsLocalization.map_units S s
        have hsmul : (u : S) • (x - y) = 0 := by
          rw [hu, algebraMap_smul S (s : R) (x - y)]
          exact hsub
        have h0 : x - y = 0 := by
          calc x - y = (1 : S) • (x - y) := (one_smul S _).symm
            _ = ((u⁻¹ * u : Sˣ) : S) • (x - y) := by simp
            _ = ((u⁻¹ : Sˣ) : S) • ((u : S) • (x - y)) := by rw [Units.val_mul, mul_smul]
            _ = ((u⁻¹ : Sˣ) : S) • 0 := by rw [hsmul]
            _ = 0 := smul_zero _
        exact sub_eq_zero.mp h0
      · intro y
        obtain ⟨u, hu⟩ := IsLocalization.map_units S s
        refine ⟨((u⁻¹ : Sˣ) : S) • y, ?_⟩
        change (s : R) • (((u⁻¹ : Sˣ) : S) • y) = y
        rw [← algebraMap_smul S (s : R), ← hu, ← mul_smul, ← Units.val_mul]
        simp
    · intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective p.primeCompl z
      rw [← hzs]
      refine ⟨⟨Ideal.Quotient.mk I r, s⟩, ?_⟩
      change (s : R) • Ideal.Quotient.mk (I.map (algebraMap R S)) (IsLocalization.mk' S r s) =
        Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r)
      rw [← algebraMap_smul S (s : R)]
      change Ideal.Quotient.mk _ (algebraMap R S s * IsLocalization.mk' S r s) = _
      rw [mul_comm, IsLocalization.mk'_spec]
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S a) =
        Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S b) at hxy
      rw [Ideal.Quotient.eq, ← map_sub] at hxy
      have hmem : algebraMap R S (a - b) ∈ I.map (algebraMap R S) := hxy
      obtain ⟨c, hc⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).mp hmem
      have hker : algebraMap R S (c.2.1 * (a - b) - c.1.1) = 0 := by
        rw [map_sub, map_mul, mul_comm, hc, sub_self]
      obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl S _).mp hker
      refine ⟨u * c.2, ?_⟩
      change Ideal.Quotient.mk I ((u.1 * c.2.1) * a) = Ideal.Quotient.mk I ((u.1 * c.2.1) * b)
      rw [Ideal.Quotient.eq]
      have hdiff : (u.1 * c.2.1) * a - (u.1 * c.2.1) * b = u.1 * c.1.1 := by
        have h1 : u.1 * (c.2.1 * (a - b)) = u.1 * c.1.1 :=
          sub_eq_zero.mp (by simpa [mul_sub] using hu)
        calc (u.1 * c.2.1) * a - (u.1 * c.2.1) * b = u.1 * (c.2.1 * (a - b)) := by ring
          _ = u.1 * c.1.1 := h1
      rw [hdiff]
      exact Ideal.mul_mem_left I u.1 c.1.2
  let eR : LocalizedModule.AtPrime p (R ⧸ I) ≃ₗ[R] (S ⧸ I.map (algebraMap R S)) :=
    IsLocalizedModule.iso p.primeCompl f
  refine {
    toLinearMap := {
      toFun := eR
      map_add' := eR.map_add
      map_smul' := fun s x => by
        obtain ⟨⟨r, t⟩, hst⟩ := IsLocalization.mk'_surjective p.primeCompl s
        rw [← hst]
        obtain ⟨u, hu⟩ := IsLocalization.map_units S t
        have hmul_eq : (u : S) • eR ((IsLocalization.mk' S r t) • x) =
            (u : S) • ((IsLocalization.mk' S r t) • eR x) := by
          rw [hu, algebraMap_smul S (t : R), ← map_smul, ← algebraMap_smul S (t : R), ← smul_assoc,
            smul_eq_mul, mul_comm (algebraMap R S t), IsLocalization.mk'_spec, algebraMap_smul S r,
            map_smul]
          rw [algebraMap_smul S (t : R), ← algebraMap_smul S (t : R), ← smul_assoc, smul_eq_mul,
            mul_comm (algebraMap R S t), IsLocalization.mk'_spec, algebraMap_smul S r]
        calc eR ((IsLocalization.mk' S r t) • x)
            = (1 : S) • eR ((IsLocalization.mk' S r t) • x) := (one_smul S _).symm
          _ = ((u⁻¹ * u : Sˣ) : S) • eR ((IsLocalization.mk' S r t) • x) := by simp
          _ = ((u⁻¹ : Sˣ) : S) • ((u : S) • eR ((IsLocalization.mk' S r t) • x)) := by
              rw [Units.val_mul, mul_smul]
          _ = ((u⁻¹ : Sˣ) : S) • ((u : S) • ((IsLocalization.mk' S r t) • eR x)) := by rw [hmul_eq]
          _ = ((u⁻¹ * u : Sˣ) : S) • ((IsLocalization.mk' S r t) • eR x) := by
              rw [Units.val_mul, mul_smul]
          _ = (IsLocalization.mk' S r t) • eR x := by simp
    }
    invFun := eR.symm
    left_inv := eR.left_inv
    right_inv := eR.right_inv
  }

/-- If `R ⧸ J` is finite-dimensional over `ℂ` and `Tfin` in `Ring.jacobson (R ⧸ p)` contains the
    image of `J`, then `ringKrullDim (R ⧸ p) ≤ Tfin.card`. -/
lemma ringKrullDim_quot_le_card_of_finite_quot {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Algebra ℂ R]
    (J p : Ideal R) [Module.Finite ℂ (R ⧸ J)]
    (Tfin : Finset (R ⧸ p)) (hsub : (Tfin : Set (R ⧸ p)) ⊆ Ring.jacobson (R ⧸ p))
    (hle : J ≤ (Ideal.span (Tfin : Set (R ⧸ p))).comap (Ideal.Quotient.mk p)) :
    ringKrullDim (R ⧸ p) ≤ (Tfin.card : ℕ) := by
  let I : Ideal (R ⧸ p) := Ideal.span (Tfin : Set (R ⧸ p))
  let proj : R →ₐ[ℂ] ((R ⧸ p) ⧸ I) :=
    (Ideal.Quotient.mkₐ ℂ I).comp (Ideal.Quotient.mkₐ ℂ p)
  have hproj_surj : Function.Surjective proj :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker_le : J ≤ RingHom.ker proj.toRingHom := by
    intro x hx
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)
  let liftQ : (R ⧸ J) →ₐ[ℂ] ((R ⧸ p) ⧸ I) :=
    Ideal.Quotient.liftₐ J proj (fun a ha => hker_le ha)
  have hliftQ_surj : Function.Surjective liftQ := by
    intro q
    obtain ⟨r, rfl⟩ := hproj_surj q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have : Module.Finite ℂ ((R ⧸ p) ⧸ I) :=
    Module.Finite.of_surjective liftQ.toLinearMap hliftQ_surj
  have hdim_Q : ringKrullDim ((R ⧸ p) ⧸ I) ≤ 0 := ringKrullDim_le_zero_of_finite_complex
  calc ringKrullDim (R ⧸ p)
      ≤ ringKrullDim ((R ⧸ p) ⧸ I) + Tfin.card :=
        ringKrullDim_le_ringKrullDim_quotient_add_card Tfin hsub
    _ ≤ 0 + (Tfin.card : WithBot ℕ∞) := by gcongr
    _ = (Tfin.card : ℕ) := zero_add _

/-- Localizing a quotient `R ⧸ ofList gs` at an associated prime `p` whose localization is a
    regular local ring yields `p.height ≤ gs.length`. -/
lemma height_le_length_of_mem_associatedPrimes_ofList
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (hreg_seq : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S],
      ∃ rs : List S, (rs.length : WithBot ℕ∞) = ringKrullDim S ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal S ∧ RingTheory.Sequence.IsRegular S rs)
    (gs : List R) (hreg : RingTheory.Sequence.IsRegular R gs)
    (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)]
    (hass : p ∈ associatedPrimes R (R ⧸ Ideal.ofList gs)) :
    (p.height : WithBot ℕ∞) ≤ (gs.length : ℕ) := by
  have hIk_le_p : Ideal.ofList gs ≤ p := by
    have hann := hass.annihilator_le
    intro r hr
    apply hann
    rw [Submodule.mem_annihilator]
    intro y _
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk (Ideal.ofList gs) (r * s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right s (Ideal.ofList gs) hr
  have hgs_mem_p : ∀ r ∈ gs, r ∈ p := fun r hr => hIk_le_p (Ideal.subset_span hr)
  have hgs_reg_S : RingTheory.Sequence.IsRegular (Localization.AtPrime p)
      (gs.map (algebraMap R (Localization.AtPrime p))) :=
    hreg.1.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p hgs_mem_p
  have hass_loc : IsLocalRing.maximalIdeal (Localization.AtPrime p) ∈
      associatedPrimes (Localization.AtPrime p) (LocalizedModule.AtPrime p (R ⧸ Ideal.ofList gs)) :=
    Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hass
  have hmap_Ik : (Ideal.ofList gs).map (algebraMap R (Localization.AtPrime p)) =
      Ideal.ofList (gs.map (algebraMap R (Localization.AtPrime p))) := by
    simp only [Ideal.ofList, Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  let eLoc : LocalizedModule.AtPrime p (R ⧸ Ideal.ofList gs) ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime p ⧸ Ideal.ofList (gs.map (algebraMap R (Localization.AtPrime p)))) :=
    (localizedModuleQuotEquiv p (Ideal.ofList gs)).trans
      (Submodule.quotEquivOfEq ((Ideal.ofList gs).map (algebraMap R (Localization.AtPrime p))) _ hmap_Ik)
  have hass_S : IsLocalRing.maximalIdeal (Localization.AtPrime p) ∈
      associatedPrimes (Localization.AtPrime p)
        (Localization.AtPrime p ⧸ Ideal.ofList (gs.map (algebraMap R (Localization.AtPrime p)))) := by
    rwa [← LinearEquiv.AssociatedPrimes.eq eLoc]
  obtain ⟨rs, hrs_dim, hrs_gen, hrs_reg⟩ := hreg_seq (Localization.AtPrime p)
  have hlen_le : rs.length ≤ (gs.map (algebraMap R (Localization.AtPrime p))).length :=
    length_le_of_isRegular_of_mem_associatedPrimes rs
      (gs.map (algebraMap R (Localization.AtPrime p)))
      hrs_gen hrs_reg hgs_reg_S hass_S
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), ← hrs_dim]
  rw [List.length_map] at hlen_le
  exact_mod_cast hlen_le

/-- Main theorem of Block 3: if `LocalRingAt 0 ⧸ localJacobian f 0` is finite over `ℂ` and
    every partial derivative vanishes at `0`, then the partial derivatives form a regular
    sequence in `LocalRingAt 0`. -/
theorem localJacobian_isRegular
    (hreg_seq : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S],
      ∃ rs : List S, (rs.length : WithBot ℕ∞) = ringKrullDim S ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal S ∧ RingTheory.Sequence.IsRegular S rs)
    (hcat : ∀ {n : ℕ} (p : Ideal (LocalRingAt (0 : Fin n → ℂ))) [p.IsPrime],
      (p.height : WithBot ℕ∞) + ringKrullDim (LocalRingAt (0 : Fin n → ℂ) ⧸ p) = (n : ℕ))
    {n : ℕ} (f : CoordinateRing n)
    (hgrad : ∀ i, MvPolynomial.eval 0 (MvPolynomial.pderiv i f) = 0)
    (hfin : Module.Finite ℂ (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian f 0)) :
    RingTheory.Sequence.IsRegular (LocalRingAt (0 : Fin n → ℂ))
      (List.ofFn fun i : Fin n =>
        algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ)) (MvPolynomial.pderiv i f)) := by
  set R := LocalRingAt (0 : Fin n → ℂ)
  set g : Fin n → R := fun i => algebraMap (CoordinateRing n) R (MvPolynomial.pderiv i f)
  have hg_mem : ∀ i : Fin n, g i ∈ IsLocalRing.maximalIdeal R := by
    intro i
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (pointIdeal 0)]
    exact hgrad i
  suffices htake : ∀ k ≤ n, RingTheory.Sequence.IsRegular R ((List.ofFn g).take k) by
    have hfull := htake n le_rfl
    rwa [List.take_of_length_le (by simp)] at hfull
  intro k
  induction k with
  | zero =>
    intro _
    simpa using RingTheory.Sequence.IsRegular.nil R R
  | succ k ih =>
    intro hk
    have hreg_k : RingTheory.Sequence.IsRegular R ((List.ofFn g).take k) := ih (by omega)
    set gs := (List.ofFn g).take k
    set gk := g ⟨k, by omega⟩
    have htake_eq : (List.ofFn g).take (k + 1) = gs ++ [gk] := by
      have hlen : k < (List.ofFn g).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [gs, gk]
    rw [htake_eq]
    refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (R := R) (L := R) ?_ ?_
    swap
    · rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
      refine ⟨hreg_k.1, ?_⟩
      rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      set Ik := Ideal.ofList gs
      have hIk_eq : Ik • (⊤ : Submodule R R) = Ik := by simp
      let eIk : (R ⧸ Ik • (⊤ : Submodule R R)) ≃ₗ[R] (R ⧸ Ik) :=
        Submodule.quotEquivOfEq (Ik • (⊤ : Submodule R R)) Ik hIk_eq
      suffices hsmul : IsSMulRegular (R ⧸ Ik) gk by
        intro x y hxy
        apply eIk.injective
        apply hsmul
        change gk • eIk x = gk • eIk y
        rw [← map_smul, ← map_smul]
        exact congrArg eIk hxy
      by_contra hnotreg
      have hzd : ∃ x : R ⧸ Ik, x ≠ 0 ∧ gk • x = 0 := by
        by_contra hall
        push Not at hall
        apply hnotreg
        intro a b hab
        by_contra hne
        change gk • a = gk • b at hab
        have hdiff : gk • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
        exact hall (a - b) (sub_ne_zero.mpr hne) hdiff
      have hmem_bi : gk ∈ ⋃ p ∈ associatedPrimes R (R ⧸ Ik), (p : Set R) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors R (R ⧸ Ik)]
        exact hzd
      rcases Set.mem_iUnion₂.mp hmem_bi with ⟨p, hp_ass, hgk_p⟩
      have hp_prime : p.IsPrime := hp_ass.1
      have hIk_le_p : Ik ≤ p := by
        have hann := hp_ass.annihilator_le
        intro r hr
        apply hann
        rw [Submodule.mem_annihilator]
        intro y _
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk Ik (r * s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right s Ik hr
      have : IsRegularLocalRing (Localization.AtPrime p) :=
        isRegularLocalRing_localization_localRingAt p
      have hgs_len : gs.length = k := by
        simp [gs, Nat.min_eq_left (show k ≤ n by omega)]
      have hp_ht_le : (p.height : WithBot ℕ∞) ≤ (k : ℕ) := by
        have h := height_le_length_of_mem_associatedPrimes_ofList hreg_seq gs hreg_k p hp_ass
        rwa [hgs_len] at h
      set tailIdx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k < j.1)
      have htail_card : tailIdx.card = n - k - 1 := by
        have hcard_le : (Finset.univ.filter (fun j : Fin n => j.1 ≤ k)).card = k + 1 := by
          let f_inj : Fin (k + 1) ↪ Fin n := Fin.castLEEmb (by omega : k + 1 ≤ n)
          have heq : Finset.univ.filter (fun j : Fin n => j.1 ≤ k) = Finset.univ.map f_inj := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_inj,
              Fin.castLEEmb_apply]
            constructor
            · intro hj; exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩; simp; omega
          rw [heq, Finset.card_map, Finset.card_fin]
        have hdisj : Disjoint tailIdx (Finset.univ.filter (fun j : Fin n => j.1 ≤ k)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        have hunion : tailIdx ∪ Finset.univ.filter (fun j : Fin n => j.1 ≤ k) = Finset.univ := by
          ext j
          simp only [tailIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_le] at hsum
        omega
      classical
      let Tfin : Finset (R ⧸ p) := tailIdx.image (fun j => Ideal.Quotient.mk p (g j))
      have hTfin_card : Tfin.card ≤ n - k - 1 := by
        calc Tfin.card ≤ tailIdx.card := Finset.card_image_le
          _ = n - k - 1 := htail_card
      have hTfin_sub_jac : (Tfin : Set (R ⧸ p)) ⊆ Ring.jacobson (R ⧸ p) := by
        have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
        have : IsLocalRing (R ⧸ p) :=
          IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
        have hjac_eq : Ring.jacobson (R ⧸ p) = IsLocalRing.maximalIdeal (R ⧸ p) :=
          IsLocalRing.ringJacobson_eq_maximalIdeal (R ⧸ p)
        rw [hjac_eq]
        rintro y hy
        simp only [Finset.mem_coe, Tfin, Finset.mem_image] at hy
        rcases hy with ⟨j, -, rfl⟩
        have hgj_max : g j ∈ IsLocalRing.maximalIdeal R := hg_mem j
        rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ p)ˣ).val
        have h1 : Ideal.Quotient.mk p (g j * a - 1) = 0 := by
          rw [map_sub, map_mul, map_one, ← hu_eq, ha, Units.mul_inv, sub_self]
        rw [Ideal.Quotient.eq_zero_iff_mem] at h1
        have hp_le_m : p ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hp_prime.ne_top
        have h1_mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have hga : g j * a ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right a _ hgj_max
          have hsub : g j * a - (g j * a - 1) ∈ IsLocalRing.maximalIdeal R :=
            (IsLocalRing.maximalIdeal R).sub_mem hga (hp_le_m h1)
          simp only [sub_sub_cancel] at hsub
          exact hsub
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          ((Ideal.eq_top_iff_one _).mpr h1_mem)
      have hjac_le : localJacobian f 0 ≤ (Ideal.span (Tfin : Set (R ⧸ p))).comap (Ideal.Quotient.mk p) := by
        unfold localJacobian
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        change Ideal.Quotient.mk p (g j) ∈ Ideal.span (Tfin : Set (R ⧸ p))
        by_cases hj : j.1 < k
        · have hgj_gs : g j ∈ gs := by
            have hidx : j.1 < gs.length := by rw [hgs_len]; exact hj
            have hget : gs[j.1]'hidx = g j := by simp [gs]
            rw [← hget]
            exact List.getElem_mem hidx
          have hgj_p : g j ∈ p := hIk_le_p (Ideal.subset_span hgj_gs)
          have h0 : Ideal.Quotient.mk p (g j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hgj_p
          rw [h0]
          exact Ideal.zero_mem _
        · by_cases hjk : j.1 = k
          · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
            have h0 : Ideal.Quotient.mk p (g j) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hj_eq]; exact hgk_p)
            rw [h0]
            exact Ideal.zero_mem _
          · have hj_gt : k < j.1 := by omega
            exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt⟩, rfl⟩))
      have hdim_Rp : ringKrullDim (R ⧸ p) ≤ ((n - k - 1 : ℕ) : WithBot ℕ∞) := by
        calc ringKrullDim (R ⧸ p)
            ≤ (Tfin.card : ℕ) :=
              ringKrullDim_quot_le_card_of_finite_quot (localJacobian f 0) p Tfin hTfin_sub_jac hjac_le
          _ ≤ ((n - k - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hTfin_card
      have hcat_p := hcat p
      have hsum_le : ((n : ℕ) : WithBot ℕ∞) ≤ ((k + (n - k - 1) : ℕ) : WithBot ℕ∞) := by
        rw [← hcat_p]
        have hadd_cast : ((k + (n - k - 1) : ℕ) : WithBot ℕ∞) =
            ((k : ℕ) : WithBot ℕ∞) + ((n - k - 1 : ℕ) : WithBot ℕ∞) := by norm_cast
        rw [hadd_cast]
        exact add_le_add hp_ht_le hdim_Rp
      have hn_le : n ≤ k + (n - k - 1) := by exact_mod_cast hsum_le
      omega
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · have hr' : r ∈ List.ofFn g := List.mem_of_mem_take hr
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr'
        exact hg_mem i
      · exact hg_mem ⟨k, by omega⟩

end MO126899B3

namespace MO126899B4

/-! ### Part 4A: Skew-symmetric double sum cancellation & Koszul syzygy lemma -/

/-- For any skew-symmetric matrix `M` over a commutative ring `R`, `∑ i, ∑ j, M i j * x j * x i = 0`. -/
lemma sum_skew_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Fin n → Fin n → R) (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M i j = - M j i)
    (x : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, M i j * x j * x i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    have h0 : M 0 0 * x 0 * x 0 = 0 := by rw [hdiag 0, zero_mul, zero_mul]
    have hcross : (∑ j : Fin n, M 0 j.succ * x j.succ * x 0) +
        (∑ i : Fin n, M i.succ 0 * x 0 * x i.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [hskew 0 i.succ]
      ring
    have hrest : ∑ i : Fin n, ∑ j : Fin n, M i.succ j.succ * x j.succ * x i.succ = 0 :=
      ih (fun i j => M i.succ j.succ) (fun i => hdiag i.succ) (fun i j => hskew i.succ j.succ)
        (fun i => x i.succ)
    rw [Finset.sum_add_distrib, h0, zero_add, add_left_comm, hrest, add_zero, add_comm, hcross]

/-- Koszul syzygy lemma: if `g : Fin n → R` is a weakly regular sequence in a commutative ring `R`,
    then every syzygy `∑ i, a i * g i = 0` is generated by the Koszul syzygies `g j e_i - g i e_j`,
    i.e. `a i = ∑ j, M i j * g j` for a skew-symmetric matrix `M` with zero diagonal. -/
theorem syzygy_of_isWeaklyRegular :
    ∀ (n : ℕ) {R : Type*} [CommRing R] (g a : Fin n → R),
      RingTheory.Sequence.IsWeaklyRegular R (List.ofFn g) →
      ∑ i : Fin n, a i * g i = 0 →
      ∃ M : Fin n → Fin n → R, (∀ i, M i i = 0) ∧ (∀ i j, M i j = - M j i) ∧
        ∀ i, a i = ∑ j : Fin n, M i j * g j
  | 0, R, _, _, _, _, _ => ⟨fun i _ => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | n + 1, R, _, g, a, hreg, hsum => by
    have hlist : List.ofFn g = g 0 :: List.ofFn (fun i : Fin n => g i.succ) := List.ofFn_succ
    rw [hlist, RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    set g0 : R := g 0
    set g' : Fin n → R := fun i => g i.succ
    set a0 : R := a 0
    set a' : Fin n → R := fun i => a i.succ
    set I0 : Ideal R := Ideal.span ({g0} : Set R)
    set Rbar := R ⧸ I0
    set π : R →+* Rbar := Ideal.Quotient.mk I0
    -- Transfer weak regularity of `g'` from `QuotSMulTop g0 R` to `Rbar`.
    let e0 : QuotSMulTop g0 R ≃ₗ[R] Rbar :=
      Submodule.quotEquivOfEq (g0 • (⊤ : Submodule R R)) I0 (by
        simp [I0, ← Submodule.ideal_span_singleton_smul])
    have hreg_Rbar_R : RingTheory.Sequence.IsWeaklyRegular Rbar (List.ofFn g') :=
      (LinearEquiv.isWeaklyRegular_congr e0 (List.ofFn g')).mp hreg.2
    have hrel : List.Forall₂ (fun (r : R) (s : Rbar) =>
        ∀ y : Rbar, (AddEquiv.refl Rbar) (r • y) = s • (AddEquiv.refl Rbar) y)
        (List.ofFn g') (List.ofFn (fun i => π (g' i))) := by
      have hmap : (List.ofFn g').map π = List.ofFn (fun i => π (g' i)) := by
        simp [List.map_ofFn, Function.comp_def]
      rw [← hmap, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun r _ y => rfl
    have hreg_Rbar : RingTheory.Sequence.IsWeaklyRegular Rbar (List.ofFn (fun i => π (g' i))) :=
      (AddEquiv.isWeaklyRegular_congr (e := AddEquiv.refl Rbar) hrel).mp hreg_Rbar_R
    have hsum_Rbar : ∑ i : Fin n, π (a' i) * π (g' i) = 0 := by
      have h1 : a0 * g0 + ∑ i : Fin n, a' i * g' i = 0 := by
        simpa [Fin.sum_univ_succ, a0, g0, a', g'] using hsum
      have h2 := congrArg π h1
      rw [map_add, map_mul, map_sum, map_zero] at h2
      have hg0_zero : π g0 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton g0))
      simpa [hg0_zero, map_mul] using h2
    obtain ⟨Mbar, hMbar_diag, hMbar_skew, hMbar_eq⟩ :=
      syzygy_of_isWeaklyRegular n (fun i => π (g' i)) (fun i => π (a' i)) hreg_Rbar hsum_Rbar
    -- Lift `Mbar` to a skew-symmetric matrix `M' : Fin n → Fin n → R` with zero diagonal.
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let L : Fin n → Fin n → R := fun i j => (hsurj (Mbar i j)).choose
    have hL_spec : ∀ i j, π (L i j) = Mbar i j := fun i j => (hsurj (Mbar i j)).choose_spec
    let M' : Fin n → Fin n → R := fun i j =>
      if i < j then L i j else if j < i then - L j i else 0
    have hM'_diag : ∀ i, M' i i = 0 := fun i => by simp [M']
    have hM'_skew : ∀ i j, M' i j = - M' j i := by
      intro i j
      by_cases h1 : i < j
      · have h2 : ¬ (j < i) := lt_asymm h1
        simp [M', h1, h2]
      · by_cases h2 : j < i
        · simp [M', h1, h2]
        · simp [M', h1, h2]
    have hM'_π : ∀ i j, π (M' i j) = Mbar i j := by
      intro i j
      by_cases h1 : i < j
      · simp [M', h1, hL_spec]
      · by_cases h2 : j < i
        · simp [M', h1, h2, hL_spec, ← hMbar_skew i j]
        · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst hij
          simp [M', hMbar_diag]
    -- For each `i : Fin n`, `a' i - ∑ j, M' i j * g' j ∈ I0 = span {g0}`.
    have hex_b : ∀ i : Fin n, ∃ b : R, a' i - ∑ j : Fin n, M' i j * g' j = b * g0 := by
      intro i
      have hmem : a' i - ∑ j : Fin n, M' i j * g' j ∈ I0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change π (a' i - ∑ j : Fin n, M' i j * g' j) = 0
        rw [map_sub, map_sum, sub_eq_zero]
        simp_rw [map_mul, hM'_π]
        exact hMbar_eq i
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨b, hb⟩ := hmem
      exact ⟨b, by rw [hb, mul_comm]⟩
    choose b hb using hex_b
    have ha'_eq : ∀ i : Fin n, a' i = b i * g0 + ∑ j : Fin n, M' i j * g' j :=
      fun i => eq_add_of_sub_eq (hb i)
    -- Substitute into `hsum` and cancel `g0` using `hreg.1 : IsSMulRegular R g0`.
    have hg0_mul : g0 * (a0 + ∑ i : Fin n, b i * g' i) = 0 := by
      have h1 : a0 * g0 + ∑ i : Fin n, a' i * g' i = 0 := by
        simpa [Fin.sum_univ_succ, a0, g0, a', g'] using hsum
      have h2 : ∑ i : Fin n, a' i * g' i =
          (∑ i : Fin n, b i * g' i) * g0 + ∑ i : Fin n, ∑ j : Fin n, M' i j * g' j * g' i := by
        calc ∑ i : Fin n, a' i * g' i
            = ∑ i : Fin n, (b i * g0 + ∑ j : Fin n, M' i j * g' j) * g' i := by
                congr 1; ext i; rw [ha'_eq i]
          _ = (∑ i : Fin n, b i * g0 * g' i) +
                ∑ i : Fin n, ∑ j : Fin n, M' i j * g' j * g' i := by
                simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
          _ = (∑ i : Fin n, b i * g' i) * g0 +
                ∑ i : Fin n, ∑ j : Fin n, M' i j * g' j * g' i := by
                congr 1
                rw [Finset.sum_mul]
                congr 1; ext i; ring
      rw [h2, sum_skew_mul_eq_zero M' hM'_diag hM'_skew g', add_zero] at h1
      calc g0 * (a0 + ∑ i : Fin n, b i * g' i)
          = a0 * g0 + (∑ i : Fin n, b i * g' i) * g0 := by ring
        _ = 0 := h1
    have ha0_eq : a0 = ∑ i : Fin n, (- b i) * g' i := by
      have h0 : a0 + ∑ i : Fin n, b i * g' i = 0 := by
        apply hreg.1
        simpa [smul_eq_mul] using hg0_mul
      have : a0 = - ∑ i : Fin n, b i * g' i := eq_neg_of_add_eq_zero_left h0
      rw [this, ← Finset.sum_neg_distrib]
      congr 1; ext i; ring
    -- Assemble the `(n + 1) × (n + 1)` skew-symmetric matrix `M`.
    let M : Fin (n + 1) → Fin (n + 1) → R :=
      Fin.cases (Fin.cases 0 (fun j => - b j)) (fun i => Fin.cases (b i) (fun j => M' i j))
    refine ⟨M, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [M]
      · intro i'; simp [M, hM'_diag]
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [M]
      · intro j'; simp [M]
      · intro i'; simp [M]
      · intro i' j'
        change M' j' i' = - M' i' j'
        exact hM'_skew j' i'
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.sum_univ_succ, M, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        exact ha0_eq
      · intro i'
        simp only [Fin.sum_univ_succ, M, Fin.cases_zero, Fin.cases_succ]
        exact ha'_eq i'

/-! ### Part 4B: Specialization & linear independence lifting to `RatFunc ℂ` -/

/-- Clearing denominators of a finite family of elements of `RatFunc ℂ`. -/
lemma exists_common_denom_ratFunc {ι : Type*} [Fintype ι] (c : ι → RatFunc ℂ) :
    ∃ (D : ℂ[X]) (_ : D ≠ 0) (num : ι → ℂ[X]),
      ∀ i, algebraMap ℂ[X] (RatFunc ℂ) D * c i = algebraMap ℂ[X] (RatFunc ℂ) (num i) := by
  have hex : ∀ i : ι, ∃ p q : ℂ[X], q ≠ 0 ∧
      algebraMap ℂ[X] (RatFunc ℂ) q * c i = algebraMap ℂ[X] (RatFunc ℂ) p := by
    intro i
    obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℂ[X]) (c i)
    refine ⟨p, q.1, mem_nonZeroDivisors_iff_ne_zero.mp q.2, ?_⟩
    rw [← hq, mul_comm, IsLocalization.mk'_spec]
  choose p q hq_ne hq_eq using hex
  classical
  refine ⟨∏ i : ι, q i, Finset.prod_ne_zero_iff.mpr fun i _ => hq_ne i,
    fun i => (∏ j ∈ Finset.univ.erase i, q j) * p i, ?_⟩
  intro i
  have hprod : ∏ j : ι, q j = (∏ j ∈ Finset.univ.erase i, q j) * q i := by
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [hprod, map_mul, mul_assoc, hq_eq i, ← map_mul]

/-- Clearing denominators of a finite family of multivariate polynomials over `RatFunc ℂ`. -/
lemma exists_common_denom_mvPoly_ratFunc {n : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin n) (RatFunc ℂ)) :
    ∃ (D : ℂ[X]) (_ : D ≠ 0) (Q : ι → MvPolynomial (Fin n) ℂ[X]),
      ∀ i, MvPolynomial.C (algebraMap ℂ[X] (RatFunc ℂ) D) * P i =
        MvPolynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) (Q i) := by
  classical
  set S : Finset (ι × (Fin n →₀ ℕ)) :=
    Finset.univ.biUnion fun i => (P i).support.image (fun m => (i, m))
  obtain ⟨D, hD_ne, num, hnum⟩ :=
    exists_common_denom_ratFunc (fun x : S => MvPolynomial.coeff x.1.2 (P x.1.1))
  let Q : ι → MvPolynomial (Fin n) ℂ[X] := fun i =>
    ∑ m ∈ (P i).support,
      MvPolynomial.monomial m
        (if h : (i, m) ∈ S then num ⟨(i, m), h⟩ else 0)
  refine ⟨D, hD_ne, Q, fun i => ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ (P i).support
  · have hmem : (i, m) ∈ S :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, dif_pos hmem]
      exact hnum ⟨(i, m), hmem⟩
    · intro b _ hbm; simp [hbm]
    · intro hnot; exact absurd hm hnot
  · have hc0 : MvPolynomial.coeff m (P i) = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hc0, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]

/-- Strong-induction descent in `R[X]`: if `rg` is weakly `R`-regular and the images of `rQ`
    in `R ⧸ J` (with `rg i ∈ J`) are `ℂ`-linearly independent, then there is no nontrivial
    relation `∑ j, (cp j).map (algebraMap ℂ R) * C (rQ j) = ∑ i, Ap i * (C (rg i) + X * C (rx i))`. -/
lemma no_nontrivial_relation_in_poly_ring
    {R : Type*} [CommRing R] [Algebra ℂ R] {n μ : ℕ}
    (J : Ideal R) (rg rx : Fin n → R) (rQ : Fin μ → R)
    (hrg_J : ∀ i, rg i ∈ J)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn rg))
    (hQ_li : LinearIndependent ℂ (fun j : Fin μ => Ideal.Quotient.mk J (rQ j))) :
    ∀ (N : ℕ) (cp : Fin μ → ℂ[X]) (Ap : Fin n → R[X]),
      (∃ j, cp j ≠ 0) →
      ∑ j : Fin μ, (cp j).natDegree ≤ N →
      (∑ j : Fin μ, (cp j).map (algebraMap ℂ R) * Polynomial.C (rQ j) =
        ∑ i : Fin n, Ap i * (Polynomial.C (rg i) + Polynomial.X * Polynomial.C (rx i))) →
      False := by
  let H : Fin n → R[X] := fun i => Polynomial.C (rg i) + Polynomial.X * Polynomial.C (rx i)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro cp Ap hnz hdeg_le heq
    have hcoeff0 : ∑ j : Fin μ, algebraMap ℂ R ((cp j).coeff 0) * rQ j =
        ∑ i : Fin n, (Ap i).coeff 0 * rg i := by
      have h0 := congrArg (fun p : R[X] => p.coeff 0) heq
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
        Polynomial.coeff_map] at h0
      have hH0 : ∀ i : Fin n, (Ap i * H i).coeff 0 = (Ap i).coeff 0 * rg i := by
        intro i
        simp only [H, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
        have : (Ap i * (Polynomial.X * Polynomial.C (rx i))).coeff 0 = 0 := by
          rw [← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero, zero_mul]
        rw [this, add_zero]
      simpa [hH0] using h0
    have hcp0 : ∀ j : Fin μ, (cp j).coeff 0 = 0 := by
      have hmk : ∑ j : Fin μ, (cp j).coeff 0 • Ideal.Quotient.mk J (rQ j) = 0 := by
        have h1 := congrArg (Ideal.Quotient.mk J) hcoeff0
        rw [map_sum, map_sum] at h1
        have hRHS0 : ∑ i : Fin n, Ideal.Quotient.mk J ((Ap i).coeff 0 * rg i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_left J _ (hrg_J i)
        rw [hRHS0] at h1
        convert h1 using 1
        congr 1; ext j
        rw [← Algebra.smul_def]
        rfl
      exact (Fintype.linearIndependent_iff.mp hQ_li) (fun j => (cp j).coeff 0) hmk
    have hsyz : ∑ i : Fin n, (Ap i).coeff 0 * rg i = 0 := by
      rw [← hcoeff0]
      apply Finset.sum_eq_zero
      intro j _
      rw [hcp0 j, map_zero, zero_mul]
    obtain ⟨M, hM_diag, hM_skew, hM_eq⟩ :=
      syzygy_of_isWeaklyRegular n rg (fun i => (Ap i).coeff 0) hreg hsyz
    let Ap' : Fin n → R[X] := fun i => Ap i - ∑ k : Fin n, Polynomial.C (M i k) * H k
    have hAp'_sum : ∑ i : Fin n, Ap' i * H i = ∑ i : Fin n, Ap i * H i := by
      have hzero : ∑ i : Fin n, ∑ k : Fin n, Polynomial.C (M i k) * H k * H i = 0 :=
        sum_skew_mul_eq_zero (fun i k => Polynomial.C (M i k))
          (fun i => by rw [hM_diag i, map_zero])
          (fun i k => by rw [hM_skew i k, map_neg]) H
      calc ∑ i : Fin n, Ap' i * H i
          = (∑ i : Fin n, Ap i * H i) -
              ∑ i : Fin n, ∑ k : Fin n, Polynomial.C (M i k) * H k * H i := by
              simp_rw [Ap', sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ i : Fin n, Ap i * H i := by rw [hzero, sub_zero]
    have hAp'0 : ∀ i : Fin n, (Ap' i).coeff 0 = 0 := by
      intro i
      simp only [Ap', Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul]
      have hH_c0 : ∀ k : Fin n, (H k).coeff 0 = rg k := by
        intro k
        simp [H]
      simp_rw [hH_c0]
      rw [hM_eq i, sub_self]
    let cp' : Fin μ → ℂ[X] := fun j => Polynomial.divX (cp j)
    let Ap'' : Fin n → R[X] := fun i => Polynomial.divX (Ap' i)
    have hcp_div : ∀ j : Fin μ, Polynomial.X * cp' j = cp j := fun j => by
      have := Polynomial.X_mul_divX_add (cp j)
      rw [hcp0 j, map_zero, add_zero] at this
      exact this
    have hAp'_div : ∀ i : Fin n, Polynomial.X * Ap'' i = Ap' i := fun i => by
      have := Polynomial.X_mul_divX_add (Ap' i)
      rw [hAp'0 i, map_zero, add_zero] at this
      exact this
    have hX_eq : Polynomial.X *
        (∑ j : Fin μ, (cp' j).map (algebraMap ℂ R) * Polynomial.C (rQ j)) =
        Polynomial.X * (∑ i : Fin n, Ap'' i * H i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j : Fin μ, Polynomial.X * ((cp' j).map (algebraMap ℂ R) * Polynomial.C (rQ j))
          = ∑ j : Fin μ, (cp j).map (algebraMap ℂ R) * Polynomial.C (rQ j) := by
              congr 1; ext j
              rw [← mul_assoc, ← Polynomial.map_X (algebraMap ℂ R), ← Polynomial.map_mul,
                hcp_div j]
        _ = ∑ i : Fin n, Ap' i * H i := by rw [heq, hAp'_sum]
        _ = ∑ i : Fin n, Polynomial.X * (Ap'' i * H i) := by
              congr 1; ext i; rw [← mul_assoc, hAp'_div i]
    have hnew_eq : ∑ j : Fin μ, (cp' j).map (algebraMap ℂ R) * Polynomial.C (rQ j) =
        ∑ i : Fin n, Ap'' i * H i := by
      ext k
      have hk := congrArg (fun p : R[X] => p.coeff (k + 1)) hX_eq
      simpa [Polynomial.coeff_X_mul] using hk
    obtain ⟨j0, hj0⟩ := hnz
    have hcp'_nz : ∃ j : Fin μ, cp' j ≠ 0 := by
      refine ⟨j0, fun h0 => hj0 ?_⟩
      rw [← hcp_div j0, h0, mul_zero]
    have hdeg_lt : ∑ j : Fin μ, (cp' j).natDegree < ∑ j : Fin μ, (cp j).natDegree := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h0 : cp' j = 0
        · simp [h0]
        · rw [← hcp_div j, Polynomial.natDegree_X_mul h0]; omega
      · refine ⟨j0, Finset.mem_univ j0, ?_⟩
        have hj0' : cp' j0 ≠ 0 := fun h0 => hj0 (by rw [← hcp_div j0, h0, mul_zero])
        rw [← hcp_div j0, Polynomial.natDegree_X_mul hj0']; omega
    exact ih (∑ j : Fin μ, (cp' j).natDegree) (lt_of_lt_of_le hdeg_lt hdeg_le)
      cp' Ap'' hcp'_nz le_rfl hnew_eq

/-- Core specialization theorem: if the local Jacobian partial derivatives form a regular sequence
    in `LocalRingAt 0` and the transcendental Bézout quotient over `RatFunc ℂ` has dimension `≤ e^n`,
    then `Module.finrank ℂ (LocalRingAt 0 ⧸ localJacobian f 0) ≤ e ^ n`. -/
theorem finrank_le_of_isRegular_and_bezout
    {n e : ℕ} (f : CoordinateRing n)
    (hfin : Module.Finite ℂ (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian f 0))
    (hreg : RingTheory.Sequence.IsRegular (LocalRingAt (0 : Fin n → ℂ))
      (List.ofFn fun i : Fin n =>
        algebraMap (CoordinateRing n) (LocalRingAt (0 : Fin n → ℂ)) (MvPolynomial.pderiv i f)))
    (hfin_bez : Module.Finite (RatFunc ℂ)
      (MvPolynomial (Fin n) (RatFunc ℂ) ⧸ Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.X i ^ e +
          MvPolynomial.C ((RatFunc.X : RatFunc ℂ)⁻¹) *
            MvPolynomial.map (algebraMap ℂ (RatFunc ℂ)) (MvPolynomial.pderiv i f))))
    (hbez : Module.finrank (RatFunc ℂ)
      (MvPolynomial (Fin n) (RatFunc ℂ) ⧸ Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.X i ^ e +
          MvPolynomial.C ((RatFunc.X : RatFunc ℂ)⁻¹) *
            MvPolynomial.map (algebraMap ℂ (RatFunc ℂ)) (MvPolynomial.pderiv i f))) ≤ e ^ n) :
    Module.finrank ℂ (LocalRingAt (0 : Fin n → ℂ) ⧸ localJacobian f 0) ≤ e ^ n := by
  let R := LocalRingAt (0 : Fin n → ℂ)
  let J := localJacobian f 0
  let μ := Module.finrank ℂ (R ⧸ J)
  let K := RatFunc ℂ
  let t : K := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  let b : Module.Basis (Fin μ) ℂ (R ⧸ J) := Module.finBasis ℂ (R ⧸ J)
  have hlift_R : ∀ j : Fin μ, ∃ r : R, Ideal.Quotient.mk J r = b j :=
    fun j => Ideal.Quotient.mk_surjective (b j)
  choose u hu using hlift_R
  have hfrac : ∀ j : Fin μ, ∃ (P : CoordinateRing n) (S : (pointIdeal (0 : Fin n → ℂ)).primeCompl),
      IsLocalization.mk' R P S = u j :=
    fun j => by
      obtain ⟨⟨P, S⟩, h⟩ := IsLocalization.mk'_surjective (pointIdeal (0 : Fin n → ℂ)).primeCompl (u j)
      exact ⟨P, S, h⟩
  choose P S hPS using hfrac
  let Sall : (pointIdeal (0 : Fin n → ℂ)).primeCompl := ∏ j : Fin μ, S j
  obtain ⟨U, hU⟩ := IsLocalization.map_units R Sall
  let Q : Fin μ → CoordinateRing n := fun j => P j * ∏ k ∈ Finset.univ.erase j, (S k : CoordinateRing n)
  have hUQ : ∀ j : Fin μ, (U : R) * u j = algebraMap (CoordinateRing n) R (Q j) := by
    intro j
    rw [hU, ← hPS j]
    have hprod : (Sall : CoordinateRing n) =
        (∏ k ∈ Finset.univ.erase j, (S k : CoordinateRing n)) * (S j : CoordinateRing n) := by
      simp only [Sall, Submonoid.coe_finsetProd]
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun i => (S i : CoordinateRing n))
        (Finset.mem_univ j)).symm
    rw [hprod, map_mul, mul_assoc, mul_comm (algebraMap (CoordinateRing n) R (S j : CoordinateRing n)),
      IsLocalization.mk'_spec, ← map_mul, mul_comm]
  have hQ_li : LinearIndependent ℂ
      (fun j : Fin μ => Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (Q j))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hU_mul : (U : R) • ∑ j : Fin μ, c j • b j = 0 := by
      rw [Finset.smul_sum]
      have hterm : ∀ j : Fin μ, (U : R) • (c j • b j) =
          c j • Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (Q j)) := by
        intro j
        rw [smul_comm, ← hu j, ← hUQ j]
        rfl
      simp_rw [hterm]
      exact hc
    have hsum0 : ∑ j : Fin μ, c j • b j = 0 := by
      calc ∑ j : Fin μ, c j • b j
          = (1 : R) • ∑ j : Fin μ, c j • b j := (one_smul R _).symm
        _ = ((U⁻¹ * U : Rˣ) : R) • ∑ j : Fin μ, c j • b j := by simp
        _ = ((U⁻¹ : Rˣ) : R) • ((U : R) • ∑ j : Fin μ, c j • b j) := by
            rw [Units.val_mul, mul_smul]
        _ = ((U⁻¹ : Rˣ) : R) • 0 := by rw [hU_mul]
        _ = 0 := smul_zero _
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hsum0
  let g_poly : Fin n → CoordinateRing n := fun i => MvPolynomial.pderiv i f
  let h_s : Fin n → MvPolynomial (Fin n) K := fun i =>
    MvPolynomial.X i ^ e + MvPolynomial.C t⁻¹ * MvPolynomial.map (algebraMap ℂ K) (g_poly i)
  let h_t : Fin n → MvPolynomial (Fin n) K := fun i =>
    MvPolynomial.map (algebraMap ℂ K) (g_poly i) + MvPolynomial.C t * MvPolynomial.X i ^ e
  have hI_eq : Ideal.span (Set.range h_t) = Ideal.span (Set.range h_s) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hrel : h_t i = MvPolynomial.C t * h_s i := by
        simp only [h_t, h_s, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht_ne, map_one,
          one_mul, add_comm]
      rw [hrel]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hrel : h_s i = MvPolynomial.C t⁻¹ * h_t i := by
        simp only [h_t, h_s, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht_ne, map_one,
          one_mul, add_comm]
      rw [hrel]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  let I_K : Ideal (MvPolynomial (Fin n) K) := Ideal.span (Set.range h_t)
  let e_K : (MvPolynomial (Fin n) K ⧸ I_K) ≃ₗ[K]
      (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range h_s)) :=
    (Ideal.quotientEquivAlgOfEq K hI_eq).toLinearEquiv
  have hbez_t : Module.finrank K (MvPolynomial (Fin n) K ⧸ I_K) ≤ e ^ n := by
    rw [e_K.finrank_eq]
    exact hbez
  -- Step 3: Prove `fun j => Ideal.Quotient.mk I_K (map (algebraMap ℂ K) (Q j))` is `K`-linearly independent!
  have hK_li : LinearIndependent K
      (fun j : Fin μ => Ideal.Quotient.mk I_K (MvPolynomial.map (algebraMap ℂ K) (Q j))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    -- Extract ideal membership `∑ j, C (c j) * map (algebraMap ℂ K) (Q j) = ∑ i, a i * h_t i`.
    have hmem_IK : ∑ j : Fin μ, MvPolynomial.C (c j) * MvPolynomial.map (algebraMap ℂ K) (Q j) ∈ I_K := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hsum_mk : Ideal.Quotient.mk I_K
          (∑ j : Fin μ, MvPolynomial.C (c j) * MvPolynomial.map (algebraMap ℂ K) (Q j)) =
          ∑ j : Fin μ, c j • Ideal.Quotient.mk I_K (MvPolynomial.map (algebraMap ℂ K) (Q j)) := by
        rw [map_sum]
        congr 1; ext j
        rw [← MvPolynomial.smul_eq_C_mul]
        change Ideal.Quotient.mkₐ K I_K
          (c j • MvPolynomial.map (algebraMap ℂ K) (Q j)) = _
        rw [map_smul]
        rfl
      rw [hsum_mk]; exact hc
    -- Express membership in `Ideal.span (Set.range h_t)` as a finite sum `∑ i : Fin n, a i * h_t i`.
    have hex_a : ∃ a : Fin n → MvPolynomial (Fin n) K,
        ∑ j : Fin μ, MvPolynomial.C (c j) * MvPolynomial.map (algebraMap ℂ K) (Q j) =
          ∑ i : Fin n, a i * h_t i := by
      rw [Ideal.mem_span_range_iff_exists_fun] at hmem_IK
      obtain ⟨a, ha⟩ := hmem_IK
      exact ⟨a, by simpa [smul_eq_mul] using ha.symm⟩
    obtain ⟨a, ha⟩ := hex_a
    -- Clear denominators of `c` and `a` over `ℂ[X]`.
    obtain ⟨D1, hD1_ne, c1, hc1⟩ := exists_common_denom_ratFunc c
    obtain ⟨D2, hD2_ne, a2, ha2⟩ := exists_common_denom_mvPoly_ratFunc a
    set D : ℂ[X] := D1 * D2
    have hD_ne : D ≠ 0 := mul_ne_zero hD1_ne hD2_ne
    let c_poly : Fin μ → ℂ[X] := fun j => D2 * c1 j
    let a_poly : Fin n → MvPolynomial (Fin n) ℂ[X] := fun i => MvPolynomial.C D1 * a2 i
    have hc_poly_nz : ∃ j : Fin μ, c_poly j ≠ 0 := by
      obtain ⟨j, hj⟩ := hne
      refine ⟨j, ?_⟩
      intro h0
      have h1 : algebraMap ℂ[X] K D * c j = 0 := by
        calc algebraMap ℂ[X] K D * c j
            = algebraMap ℂ[X] K D2 * (algebraMap ℂ[X] K D1 * c j) := by
                simp only [D, map_mul]; ring
          _ = algebraMap ℂ[X] K D2 * algebraMap ℂ[X] K (c1 j) := by rw [hc1 j]
          _ = algebraMap ℂ[X] K (c_poly j) := by rw [← map_mul]
          _ = 0 := by rw [h0, map_zero]
      have hD_K : algebraMap ℂ[X] K D ≠ 0 :=
        fun h => hD_ne (IsFractionRing.injective ℂ[X] K (by simpa using h))
      exact hj ((mul_eq_zero.mp h1).resolve_left hD_K)
    -- Identity in `MvPolynomial (Fin n) ℂ[X]` (via injectivity of `MvPolynomial.map (algebraMap ℂ[X] K)`).
    have hpoly_eq :
        ∑ j : Fin μ, MvPolynomial.C (c_poly j) * MvPolynomial.map Polynomial.C (Q j) =
          ∑ i : Fin n, a_poly i *
            (MvPolynomial.map Polynomial.C (g_poly i) +
              MvPolynomial.C Polynomial.X * MvPolynomial.X i ^ e) := by
      apply MvPolynomial.map_injective (algebraMap ℂ[X] K) (IsFractionRing.injective ℂ[X] K)
      simp only [map_sum, map_mul, map_add, MvPolynomial.map_C, MvPolynomial.map_X, map_pow,
        MvPolynomial.map_map]
      have hcomp_C : (algebraMap ℂ[X] K).comp Polynomial.C = algebraMap ℂ K := by
        ext z
        exact (IsScalarTower.algebraMap_apply ℂ ℂ[X] K z).symm
      have hX_eq : algebraMap ℂ[X] K Polynomial.X = t := rfl
      simp_rw [hcomp_C, hX_eq]
      have hLHS : ∑ j : Fin μ, MvPolynomial.C (algebraMap ℂ[X] K (c_poly j)) *
          MvPolynomial.map (algebraMap ℂ K) (Q j) =
          MvPolynomial.C (algebraMap ℂ[X] K D) *
            ∑ j : Fin μ, MvPolynomial.C (c j) * MvPolynomial.map (algebraMap ℂ K) (Q j) := by
        rw [Finset.mul_sum]
        congr 1; ext j
        have hcD : algebraMap ℂ[X] K (c_poly j) = algebraMap ℂ[X] K D * c j := by
          calc algebraMap ℂ[X] K (c_poly j)
              = algebraMap ℂ[X] K D2 * algebraMap ℂ[X] K (c1 j) := map_mul _ _ _
            _ = algebraMap ℂ[X] K D2 * (algebraMap ℂ[X] K D1 * c j) := by rw [hc1 j]
            _ = algebraMap ℂ[X] K D * c j := by simp only [D, map_mul]; ring
        rw [hcD, map_mul, mul_assoc]
      have hRHS : ∑ i : Fin n, MvPolynomial.map (algebraMap ℂ[X] K) (a_poly i) * h_t i =
          MvPolynomial.C (algebraMap ℂ[X] K D) * ∑ i : Fin n, a i * h_t i := by
        rw [Finset.mul_sum]
        congr 1; ext i
        have haD : MvPolynomial.map (algebraMap ℂ[X] K) (a_poly i) =
            MvPolynomial.C (algebraMap ℂ[X] K D) * a i := by
          calc MvPolynomial.map (algebraMap ℂ[X] K) (a_poly i)
              = MvPolynomial.C (algebraMap ℂ[X] K D1) *
                  MvPolynomial.map (algebraMap ℂ[X] K) (a2 i) := by
                    simp [a_poly]
            _ = MvPolynomial.C (algebraMap ℂ[X] K D1) *
                  (MvPolynomial.C (algebraMap ℂ[X] K D2) * a i) := by rw [ha2 i]
            _ = MvPolynomial.C (algebraMap ℂ[X] K D) * a i := by
                  simp only [D, map_mul, mul_assoc]
        rw [haD, mul_assoc]
      rw [hLHS, ha, ← hRHS]
    -- Map `hpoly_eq` to `Polynomial R` via `Φ : MvPolynomial (Fin n) ℂ[X] →+* R[X]`.
    let Φ : MvPolynomial (Fin n) ℂ[X] →+* R[X] :=
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap ℂ R))
        (fun i => Polynomial.C (algebraMap (CoordinateRing n) R (MvPolynomial.X i)))
    have hΦ_mapC : ∀ p : CoordinateRing n, Φ (MvPolynomial.map Polynomial.C p) =
        Polynomial.C (algebraMap (CoordinateRing n) R p) := by
      intro p
      have h1 : Φ.comp (MvPolynomial.map Polynomial.C) =
          Polynomial.C.comp (algebraMap (CoordinateRing n) R) := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp only [RingHom.comp_apply, MvPolynomial.map_C, Φ, MvPolynomial.eval₂Hom_C,
            Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (IsScalarTower.algebraMap_apply ℂ (CoordinateRing n) R z)
        · intro i
          simp [Φ]
      exact RingHom.congr_fun h1 p
    let rQ : Fin μ → R := fun j => algebraMap (CoordinateRing n) R (Q j)
    let rg : Fin n → R := fun i => algebraMap (CoordinateRing n) R (g_poly i)
    let rx : Fin n → R := fun i => algebraMap (CoordinateRing n) R (MvPolynomial.X i ^ e)
    let H : Fin n → R[X] := fun i => Polynomial.C (rg i) + Polynomial.X * Polynomial.C (rx i)
    have hRpoly : ∑ j : Fin μ, (c_poly j).map (algebraMap ℂ R) * Polynomial.C (rQ j) =
        ∑ i : Fin n, Φ (a_poly i) * H i := by
      have h := congrArg Φ hpoly_eq
      simp only [map_sum, map_mul, map_add, map_pow, hΦ_mapC] at h
      have hC_apply : ∀ p : ℂ[X], Φ (MvPolynomial.C p) = p.map (algebraMap ℂ R) := fun p => by
        simp [Φ, Polynomial.coe_mapRingHom]
      have hX_pow : ∀ i : Fin n, Φ (MvPolynomial.X i) ^ e = Polynomial.C (rx i) := fun i => by
        simp [Φ, rx, ← map_pow]
      simpa [hC_apply, hX_pow, H, rQ, rg, Polynomial.map_X] using h
    have hrg_J : ∀ i : Fin n, rg i ∈ J := fun i =>
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    exact no_nontrivial_relation_in_poly_ring J rg rx rQ hrg_J hreg.1 hQ_li
      (∑ j : Fin μ, (c_poly j).natDegree) c_poly (fun i => Φ (a_poly i))
      hc_poly_nz le_rfl hRpoly
  -- Step 4: Conclude `μ ≤ Module.finrank K (MvPolynomial (Fin n) K ⧸ I_K) ≤ e ^ n`!
  have hfin_K : Module.Finite K (MvPolynomial (Fin n) K ⧸ I_K) :=
    Module.Finite.equiv e_K.symm
  have hle : μ ≤ Module.finrank K (MvPolynomial (Fin n) K ⧸ I_K) := by
    simpa using hK_li.fintype_card_le_finrank
  exact le_trans hle hbez_t

end MO126899B4

namespace MO126899Final

theorem milnorBound_of_totalDegree_le (n d : ℕ) (f : CoordinateRing n) (p : Fin n → ℂ)
    (hd : 0 < d) (hdeg : f.totalDegree ≤ d) : milnorBound f p d := by
  rw [Mo126899.milnorBound_iff_zero]
  set f0 := Mo126899.translateEquiv p f
  have hdeg0 : f0.totalDegree ≤ d :=
    le_trans (Mo126899.totalDegree_translateEquiv_le p f) hdeg
  by_cases hd1 : d = 1
  · subst hd1
    exact Mo126899.milnorBound_deg_one f0 0 hdeg0
  · have he : 0 < d - 1 := by omega
    intro _ hgrad hfin
    have hpdeg : ∀ i : Fin n, (MvPolynomial.pderiv i f0).totalDegree ≤ d - 1 := fun i =>
      le_trans (Mo126899.totalDegree_pderiv_le i f0) (Nat.sub_le_sub_right hdeg0 1)
    have hreg := MO126899B3.localJacobian_isRegular
      (fun S _ _ => MO126899B2.exists_regular_seq_maximalIdeal_of_isRegularLocalRing (R := S))
      (fun q _ => MO126899B2.height_add_ringKrullDim_quotient_localRingAt_zero q)
      f0 hgrad hfin
    obtain ⟨hfin_bez, hbez⟩ := Mo126899.bezout_transc_bound Mo126899.inv_ratFuncX_isTransc
      he (fun i => MvPolynomial.pderiv i f0) hpdeg
    exact MO126899B4.finrank_le_of_isRegular_and_bezout f0 hfin hreg hfin_bez hbez

end MO126899Final

theorem OMA.solution : type_of% @OMA.S_mo_126899.main := by
  refine ⟨fun n d f p hd hdeg => MO126899Final.milnorBound_of_totalDegree_le n d f p hd hdeg, ?_⟩
  intro n d F σ p hd _ hhom
  exact MO126899Final.milnorBound_of_totalDegree_le n d (chartEquation F σ) p hd
    (Mo126899.totalDegree_chartEquation_le F σ hhom)
