import OMAStatements.S_mo_365126

namespace OMA.S_mo_365126

section Helpers

lemma truncPolyMk_X_ne_zero (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    truncPolyMk k n Polynomial.X ≠ 0 := by
  intro h0
  have hmem : Polynomial.X ∈ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k)) :=
    (Ideal.Quotient.eq_zero_iff_mem).mp h0
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact Polynomial.X_ne_zero hq
  have hdeg := congr_arg Polynomial.natDegree hq
  rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hq0,
    Polynomial.natDegree_X_pow] at hdeg
  omega

lemma truncPoly_algHom_X_eq_zero {k L : Type*} [Field k] [Field L] [Algebra k L]
    {n : ℕ} (x : TruncPoly k n →ₐ[k] L) :
    x (truncPolyMk k n Polynomial.X) = 0 := by
  have hpow : x (truncPolyMk k n Polynomial.X) ^ n = 0 := by
    rw [← map_pow, ← map_pow]
    have h0 : truncPolyMk k n (Polynomial.X ^ n) = 0 := by
      change Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k))) (Polynomial.X ^ n) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [h0, map_zero]
  exact eq_zero_of_pow_eq_zero hpow

lemma part1_reduced_field_points :
    ∀ (k : Type) [Field k] (A B : Type) [CommRing A] [Algebra k A] [IsReduced A]
      [CommRing B] [Algebra k B] (φ ψ : B →ₐ[k] A),
      φ = ψ ↔ ∀ (L : Type) [Field L] [Algebra k L] (x : A →ₐ[k] L), x.comp φ = x.comp ψ := by
  intro k _ A B _ _ _ _ _ φ ψ
  constructor
  · rintro rfl _ _ _ _; rfl
  · intro h
    ext b
    set a : A := φ b - ψ b
    have hrad : a ∈ (⊥ : Ideal A).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr ?_
      rintro P ⟨_, hP⟩
      have : P.IsPrime := hP
      let L := FractionRing (A ⧸ P)
      let : Algebra k L :=
        ((algebraMap (A ⧸ P) L).comp (algebraMap k (A ⧸ P))).toAlgebra
      let x : A →ₐ[k] L :=
        { toFun := fun r => algebraMap (A ⧸ P) L (Ideal.Quotient.mk P r)
          map_one' := by simp
          map_mul' := fun r s => by simp
          map_zero' := by simp
          map_add' := fun r s => by simp
          commutes' := fun c => rfl }
      have hx := AlgHom.congr_fun (h L x) b
      have hxa : x a = 0 := by
        change x (φ b - ψ b) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hx
      have hmk : Ideal.Quotient.mk P a = 0 :=
        IsFractionRing.injective (A ⧸ P) L (by simpa [x] using hxa)
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
    rcases hrad with ⟨n, hn⟩
    have ha0 : a = 0 := IsReduced.eq_zero a ⟨n, by simpa using hn⟩
    exact sub_eq_zero.mp ha0

lemma eq_zero_of_forall_algHom_algClosed {k K : Type} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra k A]
    [IsReduced A] [Algebra.FiniteType k A] (a : A)
    (ha : ∀ x : A →ₐ[k] K, x a = 0) : a = 0 := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out
  let π : MvPolynomial s k →ₐ[k] A := MvPolynomial.aeval (Subtype.val : s → A)
  have hπ_surj : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    rw [← hs]
    refine Algebra.adjoin_le ?_
    intro y hy
    exact ⟨MvPolynomial.X ⟨y, hy⟩, by simp [π]⟩
  obtain ⟨p, hp⟩ := hπ_surj a
  let I : Ideal (MvPolynomial s k) := RingHom.ker π.toRingHom
  have hvan : p ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus K I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    let e : (MvPolynomial s k ⧸ I) ≃ₐ[k] A :=
      Ideal.quotientKerAlgEquivOfSurjective hπ_surj
    let y : (MvPolynomial s k ⧸ I) →ₐ[k] K :=
      Ideal.Quotient.liftₐ I (MvPolynomial.aeval v) (fun q hq => hv q hq)
    let x : A →ₐ[k] K := y.comp e.symm.toAlgHom
    have hcomp : ∀ q : MvPolynomial s k, x (π q) = MvPolynomial.aeval v q := by
      intro q
      change y (e.symm (π q)) = MvPolynomial.aeval v q
      have he : e (Ideal.Quotient.mk I q) = π q := rfl
      rw [← he, e.symm_apply_apply]
      rfl
    have hx := ha x
    rw [← hp, hcomp p] at hx
    exact hx
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  rcases hvan with ⟨m, hm⟩
  have hpow : a ^ m = 0 := by
    rw [← hp, ← map_pow]
    exact hm
  exact IsReduced.eq_zero a ⟨m, hpow⟩

lemma part2_reduced_finiteType_K_points :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
      (A B : Type) [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
      [CommRing B] [Algebra k B] (φ ψ : B →ₐ[k] A),
      φ = ψ ↔ ∀ (x : A →ₐ[k] K), x.comp φ = x.comp ψ := by
  intro k K _ _ _ _ A B _ _ _ _ _ _ φ ψ
  constructor
  · rintro rfl _; rfl
  · intro h
    ext b
    have h0 : φ b - ψ b = 0 :=
      eq_zero_of_forall_algHom_algClosed (K := K) (φ b - ψ b) (fun x => by
        rw [map_sub]
        exact sub_eq_zero.mpr (AlgHom.congr_fun (h x) b))
    exact sub_eq_zero.mp h0

lemma part3_scheme_theoretic_image_eq_zariski_closure :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
      (A B : Type) [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
      [CommRing B] [Algebra k B] (φ : B →ₐ[k] A),
      (∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ b ∈ RingHom.ker φ.toRingHom) ∧
      (∀ y : B →ₐ[k] K,
        (RingHom.ker φ.toRingHom ≤ RingHom.ker y.toRingHom) ↔
        ∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) → y b = 0) := by
  intro k K _ _ _ _ A B _ _ _ _ _ _ φ
  have h1 : ∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ b ∈ RingHom.ker φ.toRingHom := by
    intro b
    constructor
    · intro h
      exact eq_zero_of_forall_algHom_algClosed (K := K) (φ b) h
    · intro hb x
      have hφb : φ b = 0 := hb
      rw [hφb, map_zero]
  refine ⟨h1, fun y => ?_⟩
  constructor
  · intro hle b hb
    exact hle ((h1 b).mp hb)
  · intro hy b hb
    exact hy b ((h1 b).mpr hb)

lemma part4a_alpha_p :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      let hp : 1 ≤ p := Nat.Prime.one_le (Fact.out : p.Prime)
      AlgHom.id k (TruncPoly k p) ≠ truncPolyTrivial k hp ∧
      (∀ (L : Type) [Field L] [Algebra k L] (x : TruncPoly k p →ₐ[k] L),
        x.comp (AlgHom.id k (TruncPoly k p)) = x.comp (truncPolyTrivial k hp)) := by
  intro k _ p _ _
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hp1 : 1 ≤ p := Nat.Prime.one_le (Fact.out : p.Prime)
  refine ⟨?_, ?_⟩
  · intro heq
    have hX := AlgHom.congr_fun heq (truncPolyMk k p Polynomial.X)
    have htriv : truncPolyTrivial k hp1 (truncPolyMk k p Polynomial.X) = 0 := by
      simp [truncPolyTrivial, truncPolyCounit, truncPolyMk]
    rw [AlgHom.id_apply, htriv] at hX
    exact truncPolyMk_X_ne_zero k hp2 hX
  · intro L _ _ x
    apply AlgHom.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H f =>
      change x (truncPolyMk k p f) = x (truncPolyTrivial k hp1 (truncPolyMk k p f))
      have hX0 : x (truncPolyMk k p Polynomial.X) = 0 := truncPoly_algHom_X_eq_zero x
      have h1 : x (truncPolyMk k p f) = algebraMap k L (Polynomial.aeval (0 : k) f) := by
        have hcomp : x.comp (truncPolyMk k p) = (Algebra.ofId k L).comp (Polynomial.aeval (0 : k)) := by
          apply Polynomial.algHom_ext
          simp [hX0]
        exact AlgHom.congr_fun hcomp f
      have h2 : truncPolyTrivial k hp1 (truncPolyMk k p f) =
          algebraMap k (TruncPoly k p) (Polynomial.aeval (0 : k) f) := by
        simp [truncPolyTrivial, truncPolyCounit, truncPolyMk]
      rw [h1, h2, AlgHom.commutes]

lemma part4b_dual_numbers :
    ∀ (k : Type) [Field k],
      let φ₀ : Polynomial k →ₐ[k] TruncPoly k 2 :=
        (Algebra.ofId k (TruncPoly k 2)).comp (Polynomial.aeval (0 : k))
      let φ₁ : Polynomial k →ₐ[k] TruncPoly k 2 := truncPolyMk k 2
      φ₀ ≠ φ₁ ∧
      (∀ (L : Type) [Field L] [Algebra k L] (x : TruncPoly k 2 →ₐ[k] L),
        x.comp φ₀ = x.comp φ₁) := by
  intro k _
  refine ⟨?_, ?_⟩
  · intro heq
    have hX := AlgHom.congr_fun heq Polynomial.X
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at hX
    exact truncPolyMk_X_ne_zero k le_rfl hX.symm
  · intro L _ _ x
    apply Polynomial.algHom_ext
    have hX0 : x (truncPolyMk k 2 Polynomial.X) = 0 := truncPoly_algHom_X_eq_zero x
    simp [hX0]

lemma part4c_non_finiteType_reduced :
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      IsEmpty (FractionRing (Polynomial k) →ₐ[k] k) ∧
      ∃ φ ψ : Polynomial k →ₐ[k] FractionRing (Polynomial k),
        φ ≠ ψ ∧ ∀ x : FractionRing (Polynomial k) →ₐ[k] k, x.comp φ = x.comp ψ := by
  intro k _ _
  have hempty : IsEmpty (FractionRing (Polynomial k) →ₐ[k] k) := by
    refine ⟨fun x => ?_⟩
    let c : k := x (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X)
    let p : Polynomial k := Polynomial.X - Polynomial.C c
    have hp_ne : p ≠ 0 := (Polynomial.monic_X_sub_C c).ne_zero
    let u : FractionRing (Polynomial k) := algebraMap (Polynomial k) (FractionRing (Polynomial k)) p
    have hu_ne : u ≠ 0 := by
      intro h0
      exact hp_ne (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) (by simpa [u] using h0))
    have hu_unit : IsUnit u := isUnit_iff_ne_zero.mpr hu_ne
    have hxu : x u = 0 := by
      dsimp only [u, p]
      rw [map_sub, map_sub]
      have hCc : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c) =
          algebraMap k (FractionRing (Polynomial k)) c := rfl
      rw [hCc, AlgHom.commutes]
      exact sub_self c
    have h10 : (1 : k) = 0 := by
      rcases hu_unit with ⟨⟨u', v', huv, _⟩, rfl⟩
      have := congr_arg x huv
      rw [map_mul, map_one, hxu, zero_mul] at this
      exact this.symm
    exact one_ne_zero h10
  refine ⟨hempty, (Algebra.ofId k (FractionRing (Polynomial k))).comp (Polynomial.aeval (0 : k)),
    IsScalarTower.toAlgHom k (Polynomial k) (FractionRing (Polynomial k)), ?_, ?_⟩
  · intro heq
    have hX := AlgHom.congr_fun heq Polynomial.X
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero, IsScalarTower.coe_toAlgHom'] at hX
    exact Polynomial.X_ne_zero
      (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) (by simpa using hX.symm))
  · intro x
    exact hempty.elim x

lemma part5_frobenius_Ga :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
      (∀ (R : Type) [CommRing R] [Algebra k R] (x y : Polynomial k →ₐ[k] R),
        gaPointVal (x.comp (frobGaComorphism k p)) + gaPointVal (y.comp (frobGaComorphism k p)) =
          (gaPointVal x + gaPointVal y) ^ p) ∧
      Function.Bijective (fun x : Polynomial k →ₐ[k] k => x.comp (frobGaComorphism k p)) ∧
      ¬ Function.Surjective (frobGaComorphism k p) ∧
      ¬ Function.Injective
        (fun x : Polynomial k →ₐ[k] TruncPoly k p => x.comp (frobGaComorphism k p)) := by
  intro k _ _ p _ _
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ x y
    by_cases hnt : Nontrivial R
    · have : CharP R p := ⟨fun n => by
        rw [← map_natCast (algebraMap k R), map_eq_zero_iff (algebraMap k R) (algebraMap k R).injective,
          CharP.cast_eq_zero_iff k p]⟩
      dsimp only [gaPointVal, frobGaComorphism]
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_pow]
      exact (add_pow_char (x Polynomial.X) (y Polynomial.X) p).symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  · constructor
    · intro x₁ x₂ h
      apply Polynomial.algHom_ext
      have hpow : x₁ Polynomial.X ^ p = x₂ Polynomial.X ^ p := by
        have hx := AlgHom.congr_fun h Polynomial.X
        simpa [frobGaComorphism] using hx
      have hsub : (x₁ Polynomial.X - x₂ Polynomial.X) ^ p = 0 := by
        rw [sub_pow_char, hpow, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    · intro y
      let c : k := y Polynomial.X
      let q : Polynomial k := Polynomial.X ^ p - Polynomial.C c
      have hdeg : q.degree ≠ 0 := by
        have hnd : q.natDegree = p := by
          dsimp only [q]
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow p
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
            omega
        rw [Polynomial.degree_eq_natDegree (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
        exact Nat.cast_ne_zero.mpr hp_prime.ne_zero
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
      have hrp : r ^ p = c := by
        have hev : (Polynomial.X ^ p - Polynomial.C c).eval r = 0 := hr
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hev
        exact sub_eq_zero.mp hev
      refine ⟨Polynomial.aeval r, ?_⟩
      apply Polynomial.algHom_ext
      simp [frobGaComorphism, hrp, c]
  · intro hsurj
    obtain ⟨q, hq⟩ := hsurj Polynomial.X
    have hcomp : ∀ r : Polynomial k, frobGaComorphism k p r = r.comp (Polynomial.X ^ p) := by
      intro r
      dsimp only [frobGaComorphism]
      induction r using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, Polynomial.add_comp, hf, hg]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.monomial_comp]
        rfl
    rw [hcomp q] at hq
    have hdeg := congr_arg Polynomial.natDegree hq
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    have h1 : p ∣ 1 := ⟨q.natDegree, by rw [mul_comm]; exact hdeg.symm⟩
    exact Nat.Prime.not_dvd_one hp_prime h1
  · intro hinj
    let x₀ : Polynomial k →ₐ[k] TruncPoly k p :=
      (Algebra.ofId k (TruncPoly k p)).comp (Polynomial.aeval (0 : k))
    let x₁ : Polynomial k →ₐ[k] TruncPoly k p := truncPolyMk k p
    have hcomp_eq : x₀.comp (frobGaComorphism k p) = x₁.comp (frobGaComorphism k p) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, frobGaComorphism, Polynomial.aeval_X, map_pow, x₀, x₁]
      rw [map_zero, zero_pow hp_prime.ne_zero]
      have h0 : truncPolyMk k p (Polynomial.X ^ p) = 0 := by
        change Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ p} : Set (Polynomial k))) (Polynomial.X ^ p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [← map_pow, h0]
    have hx_eq := hinj hcomp_eq
    have hX := AlgHom.congr_fun hx_eq Polynomial.X
    simp only [x₀, x₁, AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at hX
    exact truncPolyMk_X_ne_zero k hp2 hX.symm

end Helpers

end OMA.S_mo_365126

theorem OMA.solution : type_of% @OMA.S_mo_365126.main :=
  ⟨OMA.S_mo_365126.part1_reduced_field_points,
   OMA.S_mo_365126.part2_reduced_finiteType_K_points,
   OMA.S_mo_365126.part3_scheme_theoretic_image_eq_zariski_closure,
   OMA.S_mo_365126.part4a_alpha_p,
   OMA.S_mo_365126.part4b_dual_numbers,
   OMA.S_mo_365126.part4c_non_finiteType_reduced,
   OMA.S_mo_365126.part5_frobenius_Ga⟩
