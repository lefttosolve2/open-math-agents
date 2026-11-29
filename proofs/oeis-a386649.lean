import OMAStatements.S_oeis_a386649
import Mathlib

/-!
# Proof of OEIS A386649

For `n >= 1`, we prove `A214589 n = a n + 2`, where `a n = Product_{k = 0..n} A002426(k)`
is the product of central trinomial coefficients and `A214589 n` counts `n × n × n`
triangular `0..2` arrays whose horizontal rows all have the same average value.
-/

namespace OMA.A386649Proof

open OMA.S_oeis_a386649

private lemma card_fin_sum_eq_coeff (m s : ℕ) :
    ((Finset.univ : Finset (Fin m → Fin 3)).filter
      fun r => ∑ j : Fin m, (r j).1 = s).card =
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m).coeff s := by
  have hpoly : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m =
      ∑ r : Fin m → Fin 3, (Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin m, (r j).1) := by
    have h1 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
        ∑ c : Fin 3, (Polynomial.X : Polynomial ℕ) ^ c.1 := by
      simp [Fin.sum_univ_three]
    calc (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m
        = ∏ _j : Fin m, ∑ c : Fin 3, (Polynomial.X : Polynomial ℕ) ^ c.1 := by
          rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ r : Fin m → Fin 3, ∏ j : Fin m, (Polynomial.X : Polynomial ℕ) ^ (r j).1 := by
          rw [Fintype.prod_sum]
      _ = ∑ r : Fin m → Fin 3, (Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin m, (r j).1) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.prod_pow_eq_pow_sum]
  rw [hpoly, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs with h1 h2 <;> simp_all

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → A214589 n = a n + 2 := by
  intro n hn
  let z0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin (z0.1 + 1) := ⟨0, by omega⟩
  have hsum_z0 : ∀ T : (k : Fin n) → Fin (k.1 + 1) → Fin 3,
      ∑ j : Fin (z0.1 + 1), (T z0 j).1 = (T z0 j0).1 := by
    intro T
    have h1 : (Finset.univ : Finset (Fin (z0.1 + 1))) = {j0} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := j.2; dsimp [z0, j0] at *; omega)
    rw [h1, Finset.sum_singleton]
  let S := Finset.univ.filter fun T : (k : Fin n) → Fin (k.1 + 1) → Fin 3 =>
    ∀ k1 k2 : Fin n,
      (k2.1 + 1) * (∑ j : Fin (k1.1 + 1), (T k1 j).1) =
        (k1.1 + 1) * (∑ j : Fin (k2.1 + 1), (T k2 j).1)
  let S0 := Finset.univ.filter fun T : (k : Fin n) → Fin (k.1 + 1) → Fin 3 =>
    ∀ k : Fin n, ∑ j : Fin (k.1 + 1), (T k j).1 = 0
  let S1 := Finset.univ.filter fun T : (k : Fin n) → Fin (k.1 + 1) → Fin 3 =>
    ∀ k : Fin n, ∑ j : Fin (k.1 + 1), (T k j).1 = k.1 + 1
  let S2 := Finset.univ.filter fun T : (k : Fin n) → Fin (k.1 + 1) → Fin 3 =>
    ∀ k : Fin n, ∑ j : Fin (k.1 + 1), (T k j).1 = 2 * (k.1 + 1)
  have hS_eq : S = S1 ∪ (S0 ∪ S2) := by
    ext T
    simp only [S, S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hT
      have hc : ∀ k : Fin n, ∑ j : Fin (k.1 + 1), (T k j).1 = (k.1 + 1) * (T z0 j0).1 := by
        intro k
        have h := hT k z0
        rw [hsum_z0] at h
        simpa [z0] using h
      have hlt : (T z0 j0).1 < 3 := (T z0 j0).2
      interval_cases hval : (T z0 j0).1
      · right; left; intro k; simpa using hc k
      · left; intro k; simpa using hc k
      · right; right; intro k; have := hc k; linarith
    · rintro (h | h | h) k1 k2
      · rw [h k1, h k2]; ring
      · rw [h k1, h k2]; ring
      · rw [h k1, h k2]; ring
  have hdisj1 : Disjoint S1 (S0 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro T h1 h02
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h02
    have hz1 := h1 z0
    rw [hsum_z0] at hz1
    have hz0v : z0.1 = 0 := rfl
    rcases h02 with h0 | h2
    · have hz0 := h0 z0; rw [hsum_z0] at hz0; omega
    · have hz2 := h2 z0; rw [hsum_z0] at hz2; omega
  have hdisj02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro T h0 h2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
    have hz0 := h0 z0; rw [hsum_z0] at hz0
    have hz2 := h2 z0; rw [hsum_z0] at hz2
    have hz0v : z0.1 = 0 := rfl
    omega
  have hcard0 : S0.card = 1 := by
    have h0 : S0 = {fun _ _ => (0 : Fin 3)} := by
      ext T
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        funext k j
        have hk := h k
        rw [Finset.sum_eq_zero_iff] at hk
        exact Fin.ext (hk j (Finset.mem_univ j))
      · rintro rfl k
        simp
    rw [h0, Finset.card_singleton]
  have hcard2 : S2.card = 1 := by
    have h2 : S2 = {fun _ _ => (2 : Fin 3)} := by
      ext T
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        funext k j
        have hk := h k
        by_contra hne
        have hlt : (T k j).1 < 2 := by
          have := (T k j).2
          have : (T k j).1 ≠ 2 := fun heq => hne (Fin.ext heq)
          omega
        have hsum_lt : ∑ i : Fin (k.1 + 1), (T k i).1 < ∑ _i : Fin (k.1 + 1), 2 := by
          exact Finset.sum_lt_sum (fun i _ => by have := (T k i).2; omega)
            ⟨j, Finset.mem_univ j, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
        omega
      · rintro rfl k
        simp [mul_comm]
    rw [h2, Finset.card_singleton]
  have hcard1 : S1.card = a n := by
    have hpi : S1 = Fintype.piFinset (fun k : Fin n =>
        (Finset.univ : Finset (Fin (k.1 + 1) → Fin 3)).filter
          fun r => ∑ j : Fin (k.1 + 1), (r j).1 = k.1 + 1) := by
      ext T
      simp [S1, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    have hprod : (∏ k : Fin n,
        ((Finset.univ : Finset (Fin (k.1 + 1) → Fin 3)).filter
          fun r => ∑ j : Fin (k.1 + 1), (r j).1 = k.1 + 1).card) =
        ∏ k : Fin n, centralTrinomial (k.1 + 1) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [card_fin_sum_eq_coeff, centralTrinomial]
    rw [hprod, Fin.prod_univ_eq_prod_range (fun k => centralTrinomial (k + 1))]
    rw [a, Finset.prod_range_succ']
    have hct0 : centralTrinomial 0 = 1 := by
      simp [centralTrinomial]
    rw [hct0, mul_one]
  change S.card = a n + 2
  rw [hS_eq, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj02,
    hcard1, hcard0, hcard2]

end OMA.A386649Proof

open OMA.A386649Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a386649.main :=
  main_proof
