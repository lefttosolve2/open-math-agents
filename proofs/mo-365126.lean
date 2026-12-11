import OMAStatements.S_mo_365126
import Mathlib

-- Problem: mo-365126
-- Upstream: https://mathoverflow.net/questions/365126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_365126

open OMA.S_mo_365126 Polynomial

theorem field_points_zero (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [IsReduced A] (a : A)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : A →ₐ[k] L), x a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    let : P.IsPrime := hP.2
    let : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
    let x : A →ₐ[k] FractionRing (A ⧸ P) :=
      (IsScalarTower.toAlgHom k (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mkₐ k P)
    have hx := h (FractionRing (A ⧸ P)) x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))
    simpa [x] using hx
  rwa [Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at ha

theorem algclosed_points_zero (k K A : Type) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
    (a : A) (h : ∀ (x : A →ₐ[k] K), x a = 0) : a = 0 := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have ha : a ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro M hM
    let : M.IsMaximal := hM.2
    let : Field (A ⧸ M) := Ideal.Quotient.field M
    let : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
    let : Algebra.IsAlgebraic k (A ⧸ M) := Algebra.IsAlgebraic.of_finite k (A ⧸ M)
    let f : (A ⧸ M) →ₐ[k] K := IsAlgClosed.lift
    have hf := h (f.comp (Ideal.Quotient.mkₐ k M))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply RingHom.injective f.toRingHom
    simpa using hf
  rwa [Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at ha

theorem trunc_pow_zero (k : Type) [Field k] (n : ℕ) :
    (truncPolyMk k n X) ^ n = 0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

theorem trunc_X_ne_zero (k : Type) [Field k] (n : ℕ) (hn : 1 < n) :
    truncPolyMk k n X ≠ 0 := by
  intro h
  have hd : (X ^ n : Polynomial k) ∣ X :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdeg := Polynomial.natDegree_le_of_dvd hd Polynomial.X_ne_zero
  simp at hdeg
  omega

theorem trunc_point_zero (k L : Type) [Field k] [Field L] [Algebra k L]
    (n : ℕ) (x : TruncPoly k n →ₐ[k] L) : x (truncPolyMk k n X) = 0 := by
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow, trunc_pow_zero, map_zero]

theorem counit_X (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    truncPolyCounit k hn (truncPolyMk k n X) = 0 := by
  change Polynomial.aeval (0 : k) X = 0
  simp

theorem frob_point_X (k R : Type) [Field k] [CommRing R] [Algebra k R] (p : ℕ)
    (x : Polynomial k →ₐ[k] R) :
    (x.comp (frobGaComorphism k p)) X = (x X) ^ p := by
  simp [frobGaComorphism]

end OMA.Aux_mo_365126

open OMA.S_mo_365126 OMA.Aux_mo_365126 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_365126.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B _ _ _ _ _ φ ψ
    constructor
    · rintro rfl L _ _ x
      rfl
    · intro h
      ext b
      apply sub_eq_zero.mp
      apply field_points_zero k A
      intro L _ _ x
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun (h L x) b
  · intro k K _ _ _ _ A B _ _ _ _ _ _ φ ψ
    constructor
    · rintro rfl x
      rfl
    · intro h
      ext b
      apply sub_eq_zero.mp
      apply algclosed_points_zero k K A
      intro x
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun (h x) b
  · intro k K _ _ _ _ A B _ _ _ _ _ _ φ
    have h (b : B) : (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ b ∈ RingHom.ker φ.toRingHom := by
      rw [RingHom.mem_ker]
      constructor
      · exact algclosed_points_zero k K A (φ b)
      · intro hb x
        change φ b = 0 at hb
        rw [hb, map_zero]
    refine ⟨h, ?_⟩
    intro y
    simp only [h, SetLike.le_def, RingHom.mem_ker]
    rfl
  · intro k _ p _ _
    dsimp only
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    constructor
    · intro h
      have hh := AlgHom.congr_fun h (truncPolyMk k p X)
      apply trunc_X_ne_zero k p hp
      simpa [truncPolyTrivial, counit_X] using hh
    · intro L _ _ x
      have hs := Ideal.Quotient.mkₐ_surjective k
        (Ideal.span ({X ^ p} : Set (Polynomial k)))
      have heq : (x.comp (AlgHom.id k (TruncPoly k p))).comp (truncPolyMk k p) =
          (x.comp (truncPolyTrivial k (Nat.le_of_lt hp))).comp (truncPolyMk k p) := by
        apply Polynomial.algHom_ext
        simp [truncPolyTrivial, counit_X, trunc_point_zero k L p x]
      ext a
      obtain ⟨b, rfl⟩ := hs a
      exact AlgHom.congr_fun heq b
  · intro k _
    dsimp only
    constructor
    · intro h
      have hh := AlgHom.congr_fun h (X : Polynomial k)
      apply trunc_X_ne_zero k 2 (by omega)
      simpa using hh.symm
    · intro L _ _ x
      apply Polynomial.algHom_ext
      simp [trunc_point_zero k L 2 x]
  · intro k _ _
    let F := FractionRing (Polynomial k)
    let i : Polynomial k →ₐ[k] F := IsScalarTower.toAlgHom k (Polynomial k) F
    have hi : Function.Injective i := IsFractionRing.injective (Polynomial k) F
    have no (x : F →ₐ[k] k) : False := by
      let a := x (i X)
      have he : x (i (X - C a)) = 0 := by
        simp [a, show (C a : Polynomial k) = algebraMap k (Polynomial k) a from rfl]
      have hz : i (X - C a) = 0 := RingHom.injective x.toRingHom (he.trans (map_zero x).symm)
      exact Polynomial.X_sub_C_ne_zero a (hi (hz.trans (map_zero i).symm))
    refine ⟨⟨no⟩, Polynomial.aeval (0 : F), i, ?_, ?_⟩
    · intro h
      have hh := AlgHom.congr_fun h (X : Polynomial k)
      apply Polynomial.X_ne_zero (R := k)
      apply hi
      simpa using hh.symm
    · intro x
      exact (no x).elim
  · intro k _ _ p _ _
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro R _ _ x y
      simp only [gaPointVal, frob_point_X]
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Subsingleton.elim _ _
      · let : CharP R p := charP_of_injective_algebraMap
          (RingHom.injective (algebraMap k R)) p
        exact (add_pow_char (x X) (y X) p).symm
    · intro x y h
      apply Polynomial.algHom_ext
      apply frobenius_inj k p
      change (x X) ^ p = (y X) ^ p
      simpa only [frob_point_X] using AlgHom.congr_fun h (X : Polynomial k)
    · intro x
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x X) (Nat.zero_lt_of_lt hp)
      refine ⟨Polynomial.aeval a, ?_⟩
      apply Polynomial.algHom_ext
      simpa only [frob_point_X, Polynomial.aeval_X] using ha
    · intro hs
      obtain ⟨q, hq⟩ := hs (X : Polynomial k)
      have hd := congrArg Polynomial.natDegree hq
      rw [frobGaComorphism, ← Polynomial.comp_eq_aeval, Polynomial.natDegree_comp,
        Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hd
      have he := Nat.eq_one_of_dvd_one (show p ∣ 1 from ⟨q.natDegree, hd.symm.trans (Nat.mul_comm _ _)⟩)
      omega
    · intro hi
      let f : Polynomial k →ₐ[k] TruncPoly k p := Polynomial.aeval (0 : TruncPoly k p)
      let g := truncPolyMk k p
      have h : f.comp (frobGaComorphism k p) = g.comp (frobGaComorphism k p) := by
        apply Polynomial.algHom_ext
        simp [f, g, frob_point_X, trunc_pow_zero, zero_pow (by omega : p ≠ 0)]
      have hh := AlgHom.congr_fun (hi h) (X : Polynomial k)
      apply trunc_X_ne_zero k p hp
      simpa [f, g] using hh.symm
