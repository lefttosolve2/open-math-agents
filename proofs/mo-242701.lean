import OMAStatements.S_mo_242701
import Mathlib

-- Problem: mo-242701
-- Upstream: https://mathoverflow.net/questions/242701
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_242701
open Polynomial

theorem transcend {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) (p : Polynomial ℤ)
    (hz : eval₂ (Int.castRingHom R) a p = 0) : p = 0 := by
  have ha1 : 1 < a := by simpa using ha 1
  have bound (q : Polynomial ℤ) (hq : q ≠ 0) :
      1 ≤ |eval₂ (Int.castRingHom R) a q| ∧
      (q.coeff 0 = 0 → a ≤ |eval₂ (Int.castRingHom R) a q|) := by
    induction q using Polynomial.recOnHorner with
    | M0 => contradiction
    | MC q c hq0 hc ih =>
      refine ⟨?_, by simp [hq0, hc]⟩
      rw [eval₂_add, eval₂_C, Int.coe_castRingHom]
      by_cases h : q = 0
      · simp only [h, eval₂_zero, zero_add, ← Int.cast_abs]
        exact_mod_cast (show 1 ≤ |c| by have := abs_pos.mpr hc; omega)
      have big := (ih h).2 hq0
      have small : |(c : R)| + 1 < a := by
        simpa using ha (c.natAbs + 1)
      have tri := abs_sub (eval₂ (Int.castRingHom R) a q + (c : R)) (c : R)
      rw [add_sub_cancel_right] at tri
      linarith
    | MX q h ih =>
      rw [eval₂_mul, eval₂_X, abs_mul, abs_of_pos (zero_lt_one.trans ha1)]
      have b := le_mul_of_one_le_left (zero_lt_one.trans ha1).le (ih h).1
      exact ⟨ha1.le.trans b, fun _ => b⟩
  by_contra h
  have b := (bound p h).1
  simp [hz] at b
  exact not_lt_of_ge b zero_lt_one

end OMA.Aux_mo_242701

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  refine ⟨OMA.Aux_mo_242701.transcend, ?_⟩
  intro R _ _ _ disc a ha d hd
  let S := (eval₂RingHom (Int.castRingHom R) (a ^ d)).range
  have ha1 : 1 < a := by simpa using ha 1
  have hab : a < a ^ d := by
    simpa using pow_lt_pow_right₀ ha1 (show 1 < d by omega)
  refine ⟨{x : R | 0 ≤ x ∧ x ∈ S}, fun _ h => h.1, ⟨le_rfl, S.zero_mem⟩,
    ⟨zero_le_one, S.one_mem⟩, ?_, ?_, ?_, fun n => ⟨Nat.cast_nonneg n, natCast_mem S n⟩,
    ?_, ⟨a ^ d, ⟨(zero_lt_one.trans (ha1.trans hab)).le, ⟨X, by simp⟩⟩, hab⟩⟩
  · intro x hx y hy
    exact ⟨⟨add_nonneg hx.1 hy.1, S.add_mem hx.2 hy.2⟩,
      ⟨mul_nonneg hx.1 hy.1, S.mul_mem hx.2 hy.2⟩⟩
  · intro x hx y hy h
    exact ⟨y - x, ⟨sub_nonneg.mpr h, S.sub_mem hy.2 hx.2⟩, add_sub_cancel _ _⟩
  · intro x hx
    by_cases h : x = 0
    · exact Or.inl h
    exact Or.inr ⟨x - 1, ⟨sub_nonneg.mpr (disc x (lt_of_le_of_ne hx.1 (Ne.symm h))),
      S.sub_mem hx.2 S.one_mem⟩, sub_add_cancel _ _⟩
  · rintro ⟨_, p, hp⟩
    change eval₂ (Int.castRingHom R) (a ^ d) p = a at hp
    have e := OMA.Aux_mo_242701.transcend a ha (p.comp (X ^ d) - X) (by
      rw [eval₂_sub, eval₂_comp, eval₂_pow, eval₂_X, hp, sub_self])
    have deg := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_comp, natDegree_X_pow, natDegree_X] at deg
    exact (show d ≠ 1 by omega) (Nat.eq_one_of_mul_eq_one_left deg)
