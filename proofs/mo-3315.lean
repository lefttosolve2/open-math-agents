import OMAStatements.S_mo_3315
import Mathlib

/-!
Every element of R ⧸ (t) is killed by t. Hence (0, 1) is a nonzero torsion element of
M t = R × R ⧸ (t), so M t is not free (free modules over a domain are torsion-free).
Every linear form φ on M t vanishes on (0, x) since t * φ (0, x) = φ (0, t • x) = 0 and R is a
domain, so φ ↦ φ (1, 0) identifies the dual with R. A basis of the dual indexed by Unit gives
SymmetricAlgebra R (Dual) ≃ MvPolynomial Unit R ≃ R[X].
The statement has instance binders that overlap, and the overlapping-instances linter reports
them on every declaration whose expected type shows them. The proof term is therefore given
through a type ascription to `id` of the same proposition; the theorem itself is unchanged.
-/

theorem OMA.solution : type_of% @OMA.S_mo_3315.main := (by
  intro R _ _ _ t ht hu
  have tkill : ∀ x : OMA.S_mo_3315.T t, t • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : t • Ideal.Quotient.mk (Ideal.span {t}) y =
        Ideal.Quotient.mk (Ideal.span {t}) (t * y) := rfl
    rw [hs, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right t y
  refine ⟨fun hfree => ?_, ?_⟩
  · have h1 : t • (((0 : R), (1 : OMA.S_mo_3315.T t)) : OMA.S_mo_3315.M t) = 0 :=
      Prod.ext (smul_zero t) (tkill 1)
    have hm := (smul_eq_zero_iff_right ht).mp h1
    have h3 : (1 : OMA.S_mo_3315.T t) = 0 := congrArg Prod.snd hm
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t})), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h3
    exact hu (isUnit_of_dvd_one h3)
  · have key : ∀ (φ : Module.Dual R (OMA.S_mo_3315.M t)) (x : OMA.S_mo_3315.T t),
        φ (0, x) = 0 := by
      intro φ x
      have h2 : t * φ (0, x) = 0 := by
        rw [← smul_eq_mul, ← φ.map_smul]
        have h0 : t • (((0 : R), x) : OMA.S_mo_3315.M t) = 0 := Prod.ext (smul_zero t) (tkill x)
        rw [h0, map_zero]
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h ht
      · exact h
    have hφ : ∀ (φ : Module.Dual R (OMA.S_mo_3315.M t)) (a : R) (x : OMA.S_mo_3315.T t),
        φ (a, x) = a * φ (1, 0) := by
      intro φ a x
      have hd : ((a, x) : OMA.S_mo_3315.M t) =
          a • ((1 : R), (0 : OMA.S_mo_3315.T t)) + ((0 : R), x) :=
        Prod.ext (by simp) (by simp)
      rw [hd, map_add, map_smul, key, add_zero, smul_eq_mul]
    let E : Module.Dual R (OMA.S_mo_3315.M t) ≃ₗ[R] R :=
      { toFun := fun φ => φ (1, 0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun r => r • LinearMap.fst R R (OMA.S_mo_3315.T t)
        left_inv := by
          intro φ
          apply LinearMap.ext
          rintro ⟨a, x⟩
          rw [hφ φ a x, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_comm]
        right_inv := by
          intro r
          simp }
    let b : Module.Basis Unit R (Module.Dual R (OMA.S_mo_3315.M t)) :=
      Module.Basis.ofRepr (E.trans (Finsupp.uniqueLinearEquiv R R ()).symm)
    exact ⟨(SymmetricAlgebra.equivMvPolynomial b).trans (MvPolynomial.uniqueAlgEquiv R Unit)⟩
  : id (type_of% @OMA.S_mo_3315.main))
