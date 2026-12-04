import OMAStatements.S_mo_48705
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  open Polynomial IntermediateField in
  intro h
  let K := ZMod 7
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply h 0 2
  have h₅ : (-(5 : K)) = 2 := by decide
  have h₆ : Irreducible (X ^ (3 * 2) - C (5 : K)) := by
    refine X_pow_mul_sub_C_irreducible ?_ ?_
    · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
      exact (by decide : ∀ b : ZMod 7, b ^ 2 ≠ 5)
    · intro E _ _ x hx
      let F := K⟮x⟯
      let a : F := AdjoinSimple.gen K x
      have hi : IsIntegral K x := minpoly.ne_zero_iff.mp
        (hx.symm ▸ X_pow_sub_C_ne_zero (by decide : 0 < 2) (5 : K))
      letI : FiniteDimensional K F := adjoin.finiteDimensional hi
      letI : Finite F := Module.finite_of_finite K
      letI : Fintype F := Fintype.ofFinite F
      have hcard : Fintype.card F = 49 := by
        rw [Module.card_eq_pow_finrank (K := K), adjoin.finrank hi, hx,
          natDegree_X_pow_sub_C, ZMod.card]
        norm_num
      have hs : a ^ 2 = algebraMap K F 5 := by
        have hh := aeval_gen_minpoly K x
        rw [hx] at hh
        exact sub_eq_zero.mp (by simpa [a] using hh)
      have hm : (5 : K) ^ 8 ≠ 1 := by decide
      apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
      intro b hb
      change b ^ 3 = a at hb
      have hbb : b ≠ 0 := by
        intro hz
        simp [hz] at hb
        have hs' : (0 : F) = algebraMap K F 5 := by simpa [← hb] using hs
        exact (by decide : (0 : K) ≠ 5)
          ((algebraMap K F).injective (by simpa using hs'))
      have hf := FiniteField.pow_card_sub_one_eq_one b hbb
      rw [hcard] at hf
      have hn : a ^ 16 = 1 := by
        rw [← hb, ← pow_mul]
        exact hf
      have hm' : algebraMap K F ((5 : K)^8) = algebraMap K F 1 := by
        rw [map_pow, ← hs, ← pow_mul, map_one]
        exact hn
      exact hm ((algebraMap K F).injective hm')
  simpa [sub_eq_add_neg, ← map_neg, h₅] using h₆
