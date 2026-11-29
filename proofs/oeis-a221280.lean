import OMAStatements.S_oeis_a221280
import Mathlib

namespace OMA.P_oeis_a221280

open OMA.S_oeis_a221280

theorem lam_two_mul (k : ℕ) (hk : k ≠ 0) : lam (2 * k) = - lam k := by
  unfold lam
  rw [ArithmeticFunction.cardFactors_mul (by norm_num) hk,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, pow_add, pow_one]
  ring

theorem lam_cases (k : ℕ) : lam k = 1 ∨ lam k = -1 := neg_one_pow_eq_or ℤ _

theorem triple (k : ℕ) (hk : 1 ≤ k) : k ∈ S ∨ 2 * k ∈ S ∨ 2 * k + 1 ∈ S := by
  have e1 := lam_two_mul k (by omega)
  have e2 := lam_two_mul (k + 1) (by omega)
  have e3 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e3] at e2
  have a := lam_cases k
  have b := lam_cases (k + 1)
  have c := lam_cases (2 * k + 1)
  simp only [S, Set.mem_setOf_eq]
  generalize lam k = x at *
  generalize lam (k + 1) = y at *
  generalize lam (2 * k + 1) = z at *
  generalize lam (2 * k) = u at *
  generalize lam (2 * k + 1 + 1) = v at *
  omega

theorem count_mono {M N : ℕ} (h : M ≤ N) : count M ≤ count N := by
  unfold count
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc le_rfl h

theorem half (N : ℕ) : N ≤ 2 * count (2 * N + 1) := by
  set A := (Finset.Icc 1 (2 * N + 1)).filter fun m => lam m = lam (m + 1) with hA
  have hsub : Finset.Icc 1 N ⊆ A ∪ A.image (· / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union, Finset.mem_image]
    rcases triple k hk.1 with h | h | h
    · left
      rw [hA, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, h.2⟩
    · right
      refine ⟨2 * k, ?_, by omega⟩
      rw [hA, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, h.2⟩
    · right
      refine ⟨2 * k + 1, ?_, by omega⟩
      rw [hA, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, h.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A (A.image (· / 2))
  have h3 : (A.image (· / 2)).card ≤ A.card := Finset.card_image_le
  have h4 : count (2 * N + 1) = A.card := rfl
  rw [Nat.card_Icc] at h1
  omega

theorem quarter (M : ℕ) : M ≤ 4 * count M + 2 := by
  have h1 := half ((M - 1) / 2)
  rcases Nat.eq_zero_or_pos M with h | h
  · omega
  have h2 : count (2 * ((M - 1) / 2) + 1) ≤ count M := count_mono (by omega)
  omega

end OMA.P_oeis_a221280

theorem OMA.solution : type_of% @OMA.S_oeis_a221280.main := by
  refine ⟨?_, OMA.P_oeis_a221280.triple, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    rcases OMA.P_oeis_a221280.triple (a + 1) (by omega) with h | h | h
    · exact ⟨_, h, by omega⟩
    · exact ⟨_, h, by omega⟩
    · exact ⟨_, h, by omega⟩
  · intro ε hε
    refine ⟨⌈1 / ε⌉₊, fun N hN => ?_⟩
    have h1 : (1 / ε : ℝ) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 : 1 ≤ ε * N := by
      rw [div_le_iff₀ hε] at h1
      linarith
    have h3 : (N : ℝ) ≤ 4 * (OMA.S_oeis_a221280.count N : ℝ) + 2 := by
      exact_mod_cast OMA.P_oeis_a221280.quarter N
    linarith
