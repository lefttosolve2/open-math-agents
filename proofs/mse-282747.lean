import OMAStatements.S_mse_282747

open scoped BigOperators

namespace OMA.S_mse_282747

private lemma prefixProduct_ne_zero {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    prefixProduct a n ≠ 0 :=
  Nat.ne_of_gt (Finset.prod_pos fun i _ => ha i)

private lemma sum_range_superadditive (m n : ℕ) :
    (∑ i ∈ Finset.range m, i) + (∑ i ∈ Finset.range n, i) ≤
      ∑ i ∈ Finset.range (m + n), i := by
  rw [Finset.sum_range_add]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.le_add_left i m) _

end OMA.S_mse_282747

theorem OMA.solution : type_of% @OMA.S_mse_282747.main := by
  constructor
  · intro a ha
    constructor
    · intro h p m n
      have hm : OMA.S_mse_282747.prefixProduct a m ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha m
      have hn : OMA.S_mse_282747.prefixProduct a n ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha n
      have hmn : OMA.S_mse_282747.prefixProduct a (m + n) ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha (m + n)
      have hmul : OMA.S_mse_282747.prefixProduct a m * OMA.S_mse_282747.prefixProduct a n ≠ 0 :=
        mul_ne_zero hm hn
      have hle := (Nat.factorization_le_iff_dvd hmul hmn).2 (h m n) p
      simpa [Nat.factorization_mul hm hn] using hle
    · intro h m n
      have hm : OMA.S_mse_282747.prefixProduct a m ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha m
      have hn : OMA.S_mse_282747.prefixProduct a n ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha n
      have hmn : OMA.S_mse_282747.prefixProduct a (m + n) ≠ 0 :=
        OMA.S_mse_282747.prefixProduct_ne_zero ha (m + n)
      have hmul : OMA.S_mse_282747.prefixProduct a m * OMA.S_mse_282747.prefixProduct a n ≠ 0 :=
        mul_ne_zero hm hn
      refine (Nat.factorization_le_iff_dvd hmul hmn).1 ?_
      intro p
      simpa [Nat.factorization_mul hm hn] using h p m n
  · intro b hb
    constructor
    · intro m n
      unfold OMA.S_mse_282747.prefixProduct
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum, ← pow_add]
      exact pow_dvd_pow b (OMA.S_mse_282747.sum_range_superadditive m n)
    · intro hsd
      have h23 := hsd 2 3 (by decide) (by decide)
      have hgcd : (b ^ (2 - 1)).gcd (b ^ (3 - 1)) = b := by
        simpa using Nat.gcd_eq_left (⟨b, by ring⟩ : b ∣ b ^ 2)
      have h1 : b = 1 := by
        simpa [hgcd] using h23
      omega
