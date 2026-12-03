import OMAStatements.S_arxiv_2005_07736
import Mathlib

/-!
Write M0 = 1 + N0 with N0 ^ 4 = 0 and M1 = 1 + N1 with N1 ^ 2 = 0. Over ZMod q (q prime), matrices
have characteristic q, so (1 + N) ^ (q ^ k) = 1 + N ^ (q ^ k) (freshman's dream for commuting
elements), and N ^ (q ^ k) = 0 as soon as q ^ k is at least the nilpotency index. This gives
the four claims with q ^ k = p, 2 ^ 2, 3 ^ 2 and p.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  have gen : ∀ (q k : ℕ), q.Prime → ∀ (N : Matrix (Fin 4) (Fin 4) ℤ) (j : ℕ), N ^ j = 0 →
      j ≤ q ^ k → ((1 + N) ^ (q ^ k)).map (Int.cast : ℤ → ZMod q) = 1 := by
    intro q k hq N j hN hj
    have := Fact.mk hq
    show (Int.castRingHom (ZMod q)).mapMatrix ((1 + N) ^ (q ^ k)) = 1
    rw [map_pow, map_add, map_one, add_pow_char_pow_of_commute q k (Commute.one_left _), one_pow,
      ← map_pow, pow_eq_zero_of_le hj hN, map_zero, add_zero]
  have hM0 : OMA.S_arxiv_2005_07736.M0 = 1 + !![0, 1, 0, 0; 0, 0, 0, 0; 5, 5, 0, 0; 0, -5, -1, 0] := by
    decide +kernel
  have hN0 : (!![0, 1, 0, 0; 0, 0, 0, 0; 5, 5, 0, 0; 0, -5, -1, 0] : Matrix (Fin 4) (Fin 4) ℤ) ^ 4
      = 0 := by
    decide +kernel
  have hM1 : OMA.S_arxiv_2005_07736.M1 = 1 + !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
    decide +kernel
  have hN1 : (!![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) ^ 2
      = 0 := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h2 h3
    have h4 : p ≠ 4 := by
      rintro rfl
      norm_num at hp
    have h5 := hp.two_le
    have := gen p 1 hp _ 4 hN0 (by rw [pow_one]; omega)
    rw [pow_one] at this
    rw [hM0]
    exact this
  · rw [hM0]
    exact gen 2 2 Nat.prime_two _ 4 hN0 (by norm_num)
  · rw [hM0]
    exact gen 3 2 Nat.prime_three _ 4 hN0 (by norm_num)
  · intro p hp
    have := gen p 1 hp _ 2 hN1 (by rw [pow_one]; exact hp.two_le)
    rw [pow_one] at this
    rw [hM1]
    exact this
