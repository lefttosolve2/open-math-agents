import OMAStatements.S_mo_435102
import Mathlib

/-!
In `ℚ[X]/(X^3)` the substitutions `x ↦ x + x^2` and `x ↦ x - x^2` are inverse algebra maps,
since `x^3 = 0`. The first one, `σ`, satisfies `σ z - z ∈ (x^2)` because `p(a) - p(b)` is divisible
by `a - b`, hence `x^2 σ z = x^2 z`. If `y = x + w x^2` then `σ y = y + x^2 ≠ y`.
-/

open Polynomial OMA.S_mo_435102 in
theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  have h3 : x ^ 3 = 0 := by
    rw [show x = AdjoinRoot.mk ((X : ℚ[X]) ^ 3) X from rfl, ← map_pow]
    exact AdjoinRoot.mk_self
  have hmk : ∀ p : ℚ[X], AdjoinRoot.mk ((X : ℚ[X]) ^ 3) p = p.eval₂ (algebraMap ℚ Jet) x :=
    fun p => (AdjoinRoot.aeval_eq p).symm.trans (Polynomial.aeval_def _ _)
  obtain ⟨s, hs_root, hs_mk⟩ : ∃ s : Jet →ₐ[ℚ] Jet, s x = x + x ^ 2 ∧
      ∀ p : ℚ[X], s (AdjoinRoot.mk ((X : ℚ[X]) ^ 3) p) = p.eval₂ (algebraMap ℚ Jet) (x + x ^ 2) :=
    ⟨AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet) (x + x ^ 2)
      (by rw [Polynomial.eval₂_X_pow]; linear_combination (1 + x) ^ 3 * h3),
      AdjoinRoot.liftAlgHom_root _ _ _ _, fun p => AdjoinRoot.liftAlgHom_mk _ _ _ _ p⟩
  obtain ⟨t, ht_root⟩ : ∃ t : Jet →ₐ[ℚ] Jet, t x = x - x ^ 2 :=
    ⟨AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet) (x - x ^ 2)
      (by rw [Polynomial.eval₂_X_pow]; linear_combination (1 - x) ^ 3 * h3),
      AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  have st : s.comp t = AlgHom.id ℚ Jet := by
    refine AdjoinRoot.algHom_ext ?_
    show s (t x) = x
    rw [ht_root, map_sub, map_pow, hs_root]
    linear_combination (-(2 + x)) * h3
  have ts : t.comp s = AlgHom.id ℚ Jet := by
    refine AdjoinRoot.algHom_ext ?_
    show t (s x) = x
    rw [hs_root, map_add, map_pow, ht_root]
    linear_combination (x - 2) * h3
  have hfix : ∀ z : Jet, x ^ 2 * s z = x ^ 2 * z := by
    intro z
    refine AdjoinRoot.induction_on _ z fun p => ?_
    rw [hs_mk, hmk p, Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (x + x ^ 2) x (p.map (algebraMap ℚ Jet))
    linear_combination x ^ 2 * hq + x * q * h3
  have hx2 : x ^ 2 ≠ 0 := by
    rw [show x = AdjoinRoot.mk ((X : ℚ[X]) ^ 3) X from rfl, ← map_pow]
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt (Polynomial.monic_X_pow 3)
      (pow_ne_zero 2 Polynomial.X_ne_zero) ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    norm_num
  refine ⟨AlgEquiv.ofAlgHom s t st ts, hs_root, hfix, ?_⟩
  intro y hy
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
  obtain ⟨w, hw⟩ := hy
  have E1 := congrArg s hw
  rw [map_mul, map_pow, map_sub, hs_root] at E1
  have E3 := hfix w
  intro E4
  change s y = y at E4
  apply hx2
  linear_combination E1 + E4 - hw - E3 - s w * (2 + x) * h3
