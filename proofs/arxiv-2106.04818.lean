import OMAStatements.S_arxiv_2106_04818
import Mathlib

open OMA.S_arxiv_2106_04818

namespace OMA.P_arxiv_2106_04818

lemma xm_pow {F : Type*} [Field F] (ζ : F) (k : ℕ) : xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, xm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]

lemma xz_sq {F : Type*} [Field F] (ζ : F) :
    (xm ζ * zm) ^ 2 = algebraMap F (Matrix (Fin 2) (Fin 2) F) ζ := by
  rw [Algebra.algebraMap_eq_smul_one, pow_two, xm, zm]
  ext i j; fin_cases i <;> fin_cases j <;> simp

end OMA.P_arxiv_2106_04818

open OMA.P_arxiv_2106_04818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hdvd hndvd hord
  -- n ≥ 1
  have hn : 1 ≤ n := by
    rcases Nat.lt_or_ge n 1 with h | h
    · exfalso; apply hndvd
      have : n = 0 := by omega
      subst this
      have : 4 ∣ Fintype.card F - 1 := by omega
      exact (Nat.dvd_trans ⟨2, rfl⟩ this)
    · exact h
  -- w = ζ ^ (2 ^ (n - 1)) = -1
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hw1 : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hord, hpow]; have : 0 < 2 ^ (n - 1) := by positivity
    omega
  have hw : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : ζ ^ (2 ^ (n - 1)) * ζ ^ (2 ^ (n - 1)) = 1 := by
      rw [← pow_add, ← two_mul, mul_comm, ← hpow, ← hord, pow_orderOf_eq_one]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h hw1
    · exact h
  have hm1 : (-1 : F) ≠ 1 := by rw [← hw]; exact hw1
  have h2 : (2 : F) ≠ 0 := by
    intro h; apply hm1
    linear_combination -h
  have hz1 : (ζ ^ (2 ^ n)) = 1 := by rw [← hord]; exact pow_orderOf_eq_one ζ
  -- powers of xz
  have hxz_pow : ∀ m : ℕ, (xm ζ * zm) ^ (2 * m) =
      algebraMap F (Matrix (Fin 2) (Fin 2) F) (ζ ^ m) := by
    intro m; rw [pow_mul, xz_sq, map_pow]
  have hA : (xm ζ * zm) ^ (2 ^ n) = -1 := by
    rw [hpow, mul_comm, hxz_pow, hw, map_neg, map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [xm, ym]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨⟨!![1, -1; 1, 1], !![1 / 2, 1 / 2; -1 / 2, 1 / 2], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · rw [xm_pow, hw, zm]
      simp only [Units.inv_mk]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · have := Fact.mk Nat.prime_two
    apply orderOf_eq_prime_pow
    · rw [hA]
      intro h
      have := congrFun (congrFun h 0) 0
      simp at this
      exact hm1 (by linear_combination this)
    · rw [pow_succ, mul_comm, hxz_pow, hz1, map_one]
  · rw [pow_succ, hA]; simp
  · refine ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [xm, zm]
      simp only [Units.inv_mk]
      ext i j; fin_cases i <;> fin_cases j <;> simp
