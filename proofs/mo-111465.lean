import OMAStatements.S_mo_111465
import Mathlib

/-!
The group algebra `ℚ[C₃]` (the coordinate ring of the group scheme `μ₃` over `ℚ`, Cartier dual to
the constant group `C₃`) is a finite commutative Hopf algebra over `ℚ`.  It is étale: it is
unramified, since for a group element `g` with `g ^ 3 = 1` we get `3 g² dg = 0`, hence `dg = 0`,
so the Kähler differentials vanish; over a field this gives étale.  It is not split: in `ℚ ^ n`
the only cube root of unity is `1`, while the generator of `C₃` is a cube root of unity `≠ 1`.
-/

private lemma c3_pow (g : Multiplicative (ZMod 3)) : g ^ 3 = 1 := by
  revert g; decide

private lemma kd_zero :
    Subsingleton Ω[MonoidAlgebra ℚ (Multiplicative (ZMod 3))⁄ℚ] := by
  have hD : ∀ g : Multiplicative (ZMod 3),
      KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
        (MonoidAlgebra.of ℚ _ g) = 0 := by
    intro g
    set x := MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) g with hx
    have hg3 : g ^ 3 = 1 := c3_pow g
    have h3 : x ^ 3 = 1 := by rw [hx, ← map_pow, hg3, map_one]
    have h := (KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))).leibniz_pow x 3
    rw [h3, Derivation.map_one_eq_zero] at h
    have h' := congrArg (fun ω => x • ω) h
    simp only [smul_zero, smul_comm x (3 : ℕ), smul_smul] at h'
    have e : x * x ^ (3 - 1) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 by rfl, ← pow_succ']; exact h3
    rw [e, one_smul] at h'
    have h'' : (3 : ℚ) • KaehlerDifferential.D ℚ _ x = 0 := by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
      exact h'.symm
    rcases smul_eq_zero.1 h'' with h0 | h0
    · norm_num at h0
    · exact h0
  have hall : ∀ a : MonoidAlgebra ℚ (Multiplicative (ZMod 3)),
      KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) a = 0 := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => exact hD g
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a ha => rw [Derivation.map_smul, ha, smul_zero]
  constructor
  intro ω₁ ω₂
  have key : ∀ ω : Ω[MonoidAlgebra ℚ (Multiplicative (ZMod 3))⁄ℚ], ω = 0 := by
    intro ω
    have hω : ω ∈ Submodule.span (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
        (Set.range (KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    have hle : Submodule.span (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
        (Set.range (KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))))) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [hall a]
    simpa using hle hω
  rw [key ω₁, key ω₂]

theorem OMA.solution : type_of% @OMA.S_mo_111465.main := by
  refine ⟨ℚ, inferInstance, MonoidAlgebra ℚ (Multiplicative (ZMod 3)), inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · have : Algebra.FormallyUnramified ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) := ⟨kd_zero⟩
    have h1 : Algebra.FormallyEtale ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
      Algebra.FormallyEtale.of_formallyUnramified_of_field ℚ _
    have h2 : Algebra.FinitePresentation ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    exact ⟨h1, h2⟩
  · rintro n ⟨e⟩
    set g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1 with hg
    have hg3 : g ^ 3 = 1 := c3_pow g
    have hg1 : g ≠ 1 := by decide
    set x := MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) g with hx
    have h3 : x ^ 3 = 1 := by rw [hx, ← map_pow, hg3, map_one]
    have hex : e x = 1 := by
      have he3 : (e x) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
      funext i
      have hi : (e x i) ^ 3 = 1 := by
        have := congrFun he3 i
        simpa using this
      have : (e x i - 1) * ((e x i) ^ 2 + e x i + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · simp only [Pi.one_apply]; linarith
      · nlinarith [sq_nonneg (e x i + 1/2)]
    have hx1 : x = 1 := by
      apply e.injective
      rw [hex, map_one]
    have : MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) g =
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) 1 := by
      rw [← hx, hx1, map_one]
    exact hg1 (MonoidAlgebra.of_injective this)
