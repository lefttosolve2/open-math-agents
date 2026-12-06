import OMAReductions.R_oeis_a272175_R1
import Mathlib

open scoped BigOperators

private theorem factorCons {p e n : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hn : n ≠ 0) (hS : n.primeFactors = S) :
    (p ^ e * n).primeFactors = insert p S := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hn, Nat.primeFactors_prime_pow he hp, hS] <;> simp

set_option maxRecDepth 8192 in
private theorem witness_1 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 2 := by
  refine ⟨13, by decide, ?_⟩
  have hf : (170 : ℕ).primeFactors = (insert 2 (insert 5 (insert 17 (∅ : Finset ℕ)))) := by
    rw [show (170 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 17 (∅ : Finset ℕ)))), q) = 24 := by decide +kernel
  rw [show (13 : ℕ) ^ 2 + 1 = 170 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_2 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 3 := by
  refine ⟨3, by decide, ?_⟩
  have hf : (10 : ℕ).primeFactors = (insert 2 (insert 5 (∅ : Finset ℕ))) := by
    rw [show (10 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 5 (∅ : Finset ℕ))), q) = 7 := by decide +kernel
  rw [show (3 : ℕ) ^ 2 + 1 = 10 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_3 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 5 := by
  refine ⟨68, by decide, ?_⟩
  have hf : (4625 : ℕ).primeFactors = (insert 5 (insert 37 (∅ : Finset ℕ))) := by
    rw [show (4625 : ℕ) = ((5: ℕ) ^ 3 * ((37: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 3) (n := ((37: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 37 (∅ : Finset ℕ))), q) = 42 := by decide +kernel
  rw [show (68 : ℕ) ^ 2 + 1 = 4625 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_4 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 7 := by
  refine ⟨182, by decide, ?_⟩
  have hf : (33125 : ℕ).primeFactors = (insert 5 (insert 53 (∅ : Finset ℕ))) := by
    rw [show (33125 : ℕ) = ((5: ℕ) ^ 4 * ((53: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 4) (n := ((53: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 53 (∅ : Finset ℕ))), q) = 58 := by decide +kernel
  rw [show (182 : ℕ) ^ 2 + 1 = 33125 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_5 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 11 := by
  refine ⟨5, by decide, ?_⟩
  have hf : (26 : ℕ).primeFactors = (insert 2 (insert 13 (∅ : Finset ℕ))) := by
    rw [show (26 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 13 (∅ : Finset ℕ))), q) = 15 := by decide +kernel
  rw [show (5 : ℕ) ^ 2 + 1 = 26 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_6 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 13 := by
  refine ⟨32, by decide, ?_⟩
  have hf : (1025 : ℕ).primeFactors = (insert 5 (insert 41 (∅ : Finset ℕ))) := by
    rw [show (1025 : ℕ) = ((5: ℕ) ^ 2 * ((41: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((41: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 41 (∅ : Finset ℕ))), q) = 46 := by decide +kernel
  rw [show (32 : ℕ) ^ 2 + 1 = 1025 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_7 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 17 := by
  refine ⟨191, by decide, ?_⟩
  have hf : (36482 : ℕ).primeFactors = (insert 2 (insert 17 (insert 29 (insert 37 (∅ : Finset ℕ))))) := by
    rw [show (36482 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((37: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 29 (insert 37 (∅ : Finset ℕ))))), q) = 85 := by decide +kernel
  rw [show (191 : ℕ) ^ 2 + 1 = 36482 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_8 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 19 := by
  refine ⟨333, by decide, ?_⟩
  have hf : (110890 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 853 (∅ : Finset ℕ))))) := by
    rw [show (110890 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((853: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 853) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 853 (∅ : Finset ℕ))))), q) = 873 := by decide +kernel
  rw [show (333 : ℕ) ^ 2 + 1 = 110890 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_9 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 23 := by
  refine ⟨73, by decide, ?_⟩
  have hf : (5330 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 41 (∅ : Finset ℕ))))) := by
    rw [show (5330 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((41: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 41 (∅ : Finset ℕ))))), q) = 61 := by decide +kernel
  rw [show (73 : ℕ) ^ 2 + 1 = 5330 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_10 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 29 := by
  refine ⟨70, by decide, ?_⟩
  have hf : (4901 : ℕ).primeFactors = (insert 13 (insert 29 (∅ : Finset ℕ))) := by
    rw [show (4901 : ℕ) = ((13: ℕ) ^ 2 * ((29: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 13) (e := 2) (n := ((29: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 13 (insert 29 (∅ : Finset ℕ))), q) = 42 := by decide +kernel
  rw [show (70 : ℕ) ^ 2 + 1 = 4901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_11 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 31 := by
  refine ⟨1068, by decide, ?_⟩
  have hf : (1140625 : ℕ).primeFactors = (insert 5 (insert 73 (∅ : Finset ℕ))) := by
    rw [show (1140625 : ℕ) = ((5: ℕ) ^ 6 * ((73: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 6) (n := ((73: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 73 (∅ : Finset ℕ))), q) = 78 := by decide +kernel
  rw [show (1068 : ℕ) ^ 2 + 1 = 1140625 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_12 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 37 := by
  refine ⟨132, by decide, ?_⟩
  have hf : (17425 : ℕ).primeFactors = (insert 5 (insert 17 (insert 41 (∅ : Finset ℕ)))) := by
    rw [show (17425 : ℕ) = ((5: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((41: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 41 (∅ : Finset ℕ)))), q) = 63 := by decide +kernel
  rw [show (132 : ℕ) ^ 2 + 1 = 17425 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_13 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 41 := by
  refine ⟨507, by decide, ?_⟩
  have hf : (257050 : ℕ).primeFactors = (insert 2 (insert 5 (insert 53 (insert 97 (∅ : Finset ℕ))))) := by
    rw [show (257050 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((53: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((53: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((53: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((97: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 53 (insert 97 (∅ : Finset ℕ))))), q) = 157 := by decide +kernel
  rw [show (507 : ℕ) ^ 2 + 1 = 257050 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_14 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 43 := by
  refine ⟨173, by decide, ?_⟩
  have hf : (29930 : ℕ).primeFactors = (insert 2 (insert 5 (insert 41 (insert 73 (∅ : Finset ℕ))))) := by
    rw [show (29930 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((73: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((73: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((41: ℕ) ^ 1 * ((73: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((73: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 41 (insert 73 (∅ : Finset ℕ))))), q) = 121 := by decide +kernel
  rw [show (173 : ℕ) ^ 2 + 1 = 29930 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_15 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 47 := by
  refine ⟨774, by decide, ?_⟩
  have hf : (599077 : ℕ).primeFactors = (insert 197 (insert 3041 (∅ : Finset ℕ))) := by
    rw [show (599077 : ℕ) = ((197: ℕ) ^ 1 * ((3041: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 197) (e := 1) (n := ((3041: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3041) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 197 (insert 3041 (∅ : Finset ℕ))), q) = 3238 := by decide +kernel
  rw [show (774 : ℕ) ^ 2 + 1 = 599077 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_16 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 53 := by
  refine ⟨50, by decide, ?_⟩
  have hf : (2501 : ℕ).primeFactors = (insert 41 (insert 61 (∅ : Finset ℕ))) := by
    rw [show (2501 : ℕ) = ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 41) (e := 1) (n := ((61: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 41 (insert 61 (∅ : Finset ℕ))), q) = 102 := by decide +kernel
  rw [show (50 : ℕ) ^ 2 + 1 = 2501 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_17 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 59 := by
  refine ⟨11, by decide, ?_⟩
  have hf : (122 : ℕ).primeFactors = (insert 2 (insert 61 (∅ : Finset ℕ))) := by
    rw [show (122 : ℕ) = ((2: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((61: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 61 (∅ : Finset ℕ))), q) = 63 := by decide +kernel
  rw [show (11 : ℕ) ^ 2 + 1 = 122 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_18 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 61 := by
  refine ⟨30, by decide, ?_⟩
  have hf : (901 : ℕ).primeFactors = (insert 17 (insert 53 (∅ : Finset ℕ))) := by
    rw [show (901 : ℕ) = ((17: ℕ) ^ 1 * ((53: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((53: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 17 (insert 53 (∅ : Finset ℕ))), q) = 70 := by decide +kernel
  rw [show (30 : ℕ) ^ 2 + 1 = 901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_19 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 67 := by
  refine ⟨1553, by decide, ?_⟩
  have hf : (2411810 : ℕ).primeFactors = (insert 2 (insert 5 (insert 433 (insert 557 (∅ : Finset ℕ))))) := by
    rw [show (2411810 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((433: ℕ) ^ 1 * ((557: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((433: ℕ) ^ 1 * ((557: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((433: ℕ) ^ 1 * ((557: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 433) (e := 1) (n := ((557: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 557) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 433 (insert 557 (∅ : Finset ℕ))))), q) = 997 := by decide +kernel
  rw [show (1553 : ℕ) ^ 2 + 1 = 2411810 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_20 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 71 := by
  refine ⟨3990, by decide, ?_⟩
  have hf : (15920101 : ℕ).primeFactors = (insert 29 (insert 37 (insert 401 (∅ : Finset ℕ)))) := by
    rw [show (15920101 : ℕ) = ((29: ℕ) ^ 1 * ((37: ℕ) ^ 2 * ((401: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 29) (e := 1) (n := ((37: ℕ) ^ 2 * ((401: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 2) (n := ((401: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 401) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 29 (insert 37 (insert 401 (∅ : Finset ℕ)))), q) = 467 := by decide +kernel
  rw [show (3990 : ℕ) ^ 2 + 1 = 15920101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_21 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 73 := by
  refine ⟨338, by decide, ?_⟩
  have hf : (114245 : ℕ).primeFactors = (insert 5 (insert 73 (insert 313 (∅ : Finset ℕ)))) := by
    rw [show (114245 : ℕ) = ((5: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((73: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((313: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 73 (insert 313 (∅ : Finset ℕ)))), q) = 391 := by decide +kernel
  rw [show (338 : ℕ) ^ 2 + 1 = 114245 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_22 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 79 := by
  refine ⟨2307, by decide, ?_⟩
  have hf : (5322250 : ℕ).primeFactors = (insert 2 (insert 5 (insert 61 (insert 349 (∅ : Finset ℕ))))) := by
    rw [show (5322250 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 3 * ((61: ℕ) ^ 1 * ((349: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 3 * ((61: ℕ) ^ 1 * ((349: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 3) (n := ((61: ℕ) ^ 1 * ((349: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((349: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 349) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 61 (insert 349 (∅ : Finset ℕ))))), q) = 417 := by decide +kernel
  rw [show (2307 : ℕ) ^ 2 + 1 = 5322250 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_23 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 83 := by
  refine ⟨246, by decide, ?_⟩
  have hf : (60517 : ℕ).primeFactors = (insert 73 (insert 829 (∅ : Finset ℕ))) := by
    rw [show (60517 : ℕ) = ((73: ℕ) ^ 1 * ((829: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 73) (e := 1) (n := ((829: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 829) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 73 (insert 829 (∅ : Finset ℕ))), q) = 902 := by decide +kernel
  rw [show (246 : ℕ) ^ 2 + 1 = 60517 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_24 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 89 := by
  refine ⟨2917, by decide, ?_⟩
  have hf : (8508890 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 29 (insert 37 (insert 61 (∅ : Finset ℕ))))))) := by
    rw [show (8508890 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((37: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((61: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 29 (insert 37 (insert 61 (∅ : Finset ℕ))))))), q) = 147 := by decide +kernel
  rw [show (2917 : ℕ) ^ 2 + 1 = 8508890 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_25 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 97 := by
  refine ⟨1228, by decide, ?_⟩
  have hf : (1507985 : ℕ).primeFactors = (insert 5 (insert 17 (insert 113 (insert 157 (∅ : Finset ℕ))))) := by
    rw [show (1507985 : ℕ) = ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((113: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((157: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 157) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 113 (insert 157 (∅ : Finset ℕ))))), q) = 292 := by decide +kernel
  rw [show (1228 : ℕ) ^ 2 + 1 = 1507985 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_26 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 101 := by
  refine ⟨80, by decide, ?_⟩
  have hf : (6401 : ℕ).primeFactors = (insert 37 (insert 173 (∅ : Finset ℕ))) := by
    rw [show (6401 : ℕ) = ((37: ℕ) ^ 1 * ((173: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 37) (e := 1) (n := ((173: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 37 (insert 173 (∅ : Finset ℕ))), q) = 210 := by decide +kernel
  rw [show (80 : ℕ) ^ 2 + 1 = 6401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_27 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 103 := by
  refine ⟨14369, by decide, ?_⟩
  have hf : (206468162 : ℕ).primeFactors = (insert 2 (insert 17 (insert 1601 (insert 3793 (∅ : Finset ℕ))))) := by
    rw [show (206468162 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((1601: ℕ) ^ 1 * ((3793: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((1601: ℕ) ^ 1 * ((3793: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((1601: ℕ) ^ 1 * ((3793: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1601) (e := 1) (n := ((3793: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3793) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 1601 (insert 3793 (∅ : Finset ℕ))))), q) = 5413 := by decide +kernel
  rw [show (14369 : ℕ) ^ 2 + 1 = 206468162 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_28 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 107 := by
  refine ⟨76, by decide, ?_⟩
  have hf : (5777 : ℕ).primeFactors = (insert 53 (insert 109 (∅ : Finset ℕ))) := by
    rw [show (5777 : ℕ) = ((53: ℕ) ^ 1 * ((109: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 53) (e := 1) (n := ((109: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 53 (insert 109 (∅ : Finset ℕ))), q) = 162 := by decide +kernel
  rw [show (76 : ℕ) ^ 2 + 1 = 5777 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_29 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 109 := by
  refine ⟨114, by decide, ?_⟩
  have hf : (12997 : ℕ).primeFactors = (insert 41 (insert 317 (∅ : Finset ℕ))) := by
    rw [show (12997 : ℕ) = ((41: ℕ) ^ 1 * ((317: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 41) (e := 1) (n := ((317: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 317) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 41 (insert 317 (∅ : Finset ℕ))), q) = 358 := by decide +kernel
  rw [show (114 : ℕ) ^ 2 + 1 = 12997 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_30 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 113 := by
  refine ⟨1590, by decide, ?_⟩
  have hf : (2528101 : ℕ).primeFactors = (insert 41 (insert 197 (insert 313 (∅ : Finset ℕ)))) := by
    rw [show (2528101 : ℕ) = ((41: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 41) (e := 1) (n := ((197: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 197) (e := 1) (n := ((313: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 41 (insert 197 (insert 313 (∅ : Finset ℕ)))), q) = 551 := by decide +kernel
  rw [show (1590 : ℕ) ^ 2 + 1 = 2528101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_31 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 127 := by
  refine ⟨2529, by decide, ?_⟩
  have hf : (6395842 : ℕ).primeFactors = (insert 2 (insert 17 (insert 313 (insert 601 (∅ : Finset ℕ))))) := by
    rw [show (6395842 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((313: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := ((601: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 601) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 313 (insert 601 (∅ : Finset ℕ))))), q) = 933 := by decide +kernel
  rw [show (2529 : ℕ) ^ 2 + 1 = 6395842 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_32 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 131 := by
  refine ⟨100, by decide, ?_⟩
  have hf : (10001 : ℕ).primeFactors = (insert 73 (insert 137 (∅ : Finset ℕ))) := by
    rw [show (10001 : ℕ) = ((73: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 73) (e := 1) (n := ((137: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 137) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 73 (insert 137 (∅ : Finset ℕ))), q) = 210 := by decide +kernel
  rw [show (100 : ℕ) ^ 2 + 1 = 10001 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_33 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 137 := by
  refine ⟨28, by decide, ?_⟩
  have hf : (785 : ℕ).primeFactors = (insert 5 (insert 157 (∅ : Finset ℕ))) := by
    rw [show (785 : ℕ) = ((5: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((157: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 157) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 157 (∅ : Finset ℕ))), q) = 162 := by decide +kernel
  rw [show (28 : ℕ) ^ 2 + 1 = 785 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_34 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 139 := by
  refine ⟨4952, by decide, ?_⟩
  have hf : (24522305 : ℕ).primeFactors = (insert 5 (insert 37 (insert 41 (insert 53 (insert 61 (∅ : Finset ℕ)))))) := by
    rw [show (24522305 : ℕ) = ((5: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((53: ℕ) ^ 1 * ((61: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((61: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 37 (insert 41 (insert 53 (insert 61 (∅ : Finset ℕ)))))), q) = 197 := by decide +kernel
  rw [show (4952 : ℕ) ^ 2 + 1 = 24522305 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_35 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 149 := by
  refine ⟨82, by decide, ?_⟩
  have hf : (6725 : ℕ).primeFactors = (insert 5 (insert 269 (∅ : Finset ℕ))) := by
    rw [show (6725 : ℕ) = ((5: ℕ) ^ 2 * ((269: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((269: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 269) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 269 (∅ : Finset ℕ))), q) = 274 := by decide +kernel
  rw [show (82 : ℕ) ^ 2 + 1 = 6725 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_36 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 151 := by
  refine ⟨659, by decide, ?_⟩
  have hf : (434282 : ℕ).primeFactors = (insert 2 (insert 17 (insert 53 (insert 241 (∅ : Finset ℕ))))) := by
    rw [show (434282 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((53: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((241: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 53 (insert 241 (∅ : Finset ℕ))))), q) = 313 := by decide +kernel
  rw [show (659 : ℕ) ^ 2 + 1 = 434282 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_37 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 157 := by
  refine ⟨948, by decide, ?_⟩
  have hf : (898705 : ℕ).primeFactors = (insert 5 (insert 17 (insert 97 (insert 109 (∅ : Finset ℕ))))) := by
    rw [show (898705 : ℕ) = ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((109: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((109: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((97: ℕ) ^ 1 * ((109: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((109: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 97 (insert 109 (∅ : Finset ℕ))))), q) = 228 := by decide +kernel
  rw [show (948 : ℕ) ^ 2 + 1 = 898705 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_38 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 163 := by
  refine ⟨7083, by decide, ?_⟩
  have hf : (50168890 : ℕ).primeFactors = (insert 2 (insert 5 (insert 397 (insert 12637 (∅ : Finset ℕ))))) := by
    rw [show (50168890 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((397: ℕ) ^ 1 * ((12637: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((397: ℕ) ^ 1 * ((12637: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((397: ℕ) ^ 1 * ((12637: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 397) (e := 1) (n := ((12637: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 12637) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 397 (insert 12637 (∅ : Finset ℕ))))), q) = 13041 := by decide +kernel
  rw [show (7083 : ℕ) ^ 2 + 1 = 50168890 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_39 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 167 := by
  refine ⟨2190, by decide, ?_⟩
  have hf : (4796101 : ℕ).primeFactors = (insert 569 (insert 8429 (∅ : Finset ℕ))) := by
    rw [show (4796101 : ℕ) = ((569: ℕ) ^ 1 * ((8429: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 569) (e := 1) (n := ((8429: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 8429) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 569 (insert 8429 (∅ : Finset ℕ))), q) = 8998 := by decide +kernel
  rw [show (2190 : ℕ) ^ 2 + 1 = 4796101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_40 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 173 := by
  refine ⟨8938, by decide, ?_⟩
  have hf : (79887845 : ℕ).primeFactors = (insert 5 (insert 17 (insert 349 (insert 2693 (∅ : Finset ℕ))))) := by
    rw [show (79887845 : ℕ) = ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((349: ℕ) ^ 1 * ((2693: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((349: ℕ) ^ 1 * ((2693: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((349: ℕ) ^ 1 * ((2693: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 349) (e := 1) (n := ((2693: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2693) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 349 (insert 2693 (∅ : Finset ℕ))))), q) = 3064 := by decide +kernel
  rw [show (8938 : ℕ) ^ 2 + 1 = 79887845 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_41 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 179 := by
  refine ⟨19, by decide, ?_⟩
  have hf : (362 : ℕ).primeFactors = (insert 2 (insert 181 (∅ : Finset ℕ))) := by
    rw [show (362 : ℕ) = ((2: ℕ) ^ 1 * ((181: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((181: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 181) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 181 (∅ : Finset ℕ))), q) = 183 := by decide +kernel
  rw [show (19 : ℕ) ^ 2 + 1 = 362 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_42 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 181 := by
  refine ⟨489, by decide, ?_⟩
  have hf : (239122 : ℕ).primeFactors = (insert 2 (insert 13 (insert 17 (insert 541 (∅ : Finset ℕ))))) := by
    rw [show (239122 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((17: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((541: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 541) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 17 (insert 541 (∅ : Finset ℕ))))), q) = 573 := by decide +kernel
  rw [show (489 : ℕ) ^ 2 + 1 = 239122 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_43 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 191 := by
  refine ⟨11393, by decide, ?_⟩
  have hf : (129800450 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 15361 (∅ : Finset ℕ))))) := by
    rw [show (129800450 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((13: ℕ) ^ 2 * ((15361: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((13: ℕ) ^ 2 * ((15361: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((13: ℕ) ^ 2 * ((15361: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 2) (n := ((15361: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 15361) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 15361 (∅ : Finset ℕ))))), q) = 15381 := by decide +kernel
  rw [show (11393 : ℕ) ^ 2 + 1 = 129800450 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_44 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 193 := by
  refine ⟨1968, by decide, ?_⟩
  have hf : (3873025 : ℕ).primeFactors = (insert 5 (insert 13 (insert 17 (insert 701 (∅ : Finset ℕ))))) := by
    rw [show (3873025 : ℕ) = ((5: ℕ) ^ 2 * ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((701: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((701: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((17: ℕ) ^ 1 * ((701: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((701: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 701) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 17 (insert 701 (∅ : Finset ℕ))))), q) = 736 := by decide +kernel
  rw [show (1968 : ℕ) ^ 2 + 1 = 3873025 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_45 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 197 := by
  refine ⟨2941, by decide, ?_⟩
  have hf : (8649482 : ℕ).primeFactors = (insert 2 (insert 29 (insert 197 (insert 757 (∅ : Finset ℕ))))) := by
    rw [show (8649482 : ℕ) = ((2: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((29: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((197: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 197) (e := 1) (n := ((757: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 757) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 29 (insert 197 (insert 757 (∅ : Finset ℕ))))), q) = 985 := by decide +kernel
  rw [show (2941 : ℕ) ^ 2 + 1 = 8649482 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_46 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 199 := by
  refine ⟨21124, by decide, ?_⟩
  have hf : (446223377 : ℕ).primeFactors = (insert 29 (insert 41 (insert 53 (insert 73 (insert 97 (∅ : Finset ℕ)))))) := by
    rw [show (446223377 : ℕ) = ((29: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 29) (e := 1) (n := ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((73: ℕ) ^ 1 * ((97: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((97: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 29 (insert 41 (insert 53 (insert 73 (insert 97 (∅ : Finset ℕ)))))), q) = 293 := by decide +kernel
  rw [show (21124 : ℕ) ^ 2 + 1 = 446223377 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_47 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 211 := by
  refine ⟨3549, by decide, ?_⟩
  have hf : (12595402 : ℕ).primeFactors = (insert 2 (insert 17 (insert 61 (insert 6073 (∅ : Finset ℕ))))) := by
    rw [show (12595402 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((6073: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((6073: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((61: ℕ) ^ 1 * ((6073: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((6073: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 6073) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 61 (insert 6073 (∅ : Finset ℕ))))), q) = 6153 := by decide +kernel
  rw [show (3549 : ℕ) ^ 2 + 1 = 12595402 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_48 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 223 := by
  refine ⟨1725, by decide, ?_⟩
  have hf : (2975626 : ℕ).primeFactors = (insert 2 (insert 73 (insert 89 (insert 229 (∅ : Finset ℕ))))) := by
    rw [show (2975626 : ℕ) = ((2: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((229: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((73: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((229: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((89: ℕ) ^ 1 * ((229: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 89) (e := 1) (n := ((229: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 229) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 73 (insert 89 (insert 229 (∅ : Finset ℕ))))), q) = 393 := by decide +kernel
  rw [show (1725 : ℕ) ^ 2 + 1 = 2975626 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_49 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 227 := by
  refine ⟨64, by decide, ?_⟩
  have hf : (4097 : ℕ).primeFactors = (insert 17 (insert 241 (∅ : Finset ℕ))) := by
    rw [show (4097 : ℕ) = ((17: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((241: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 17 (insert 241 (∅ : Finset ℕ))), q) = 258 := by decide +kernel
  rw [show (64 : ℕ) ^ 2 + 1 = 4097 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_50 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 229 := by
  refine ⟨1382, by decide, ?_⟩
  have hf : (1909925 : ℕ).primeFactors = (insert 5 (insert 241 (insert 317 (∅ : Finset ℕ)))) := by
    rw [show (1909925 : ℕ) = ((5: ℕ) ^ 2 * ((241: ℕ) ^ 1 * ((317: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((241: ℕ) ^ 1 * ((317: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := ((317: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 317) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 241 (insert 317 (∅ : Finset ℕ)))), q) = 563 := by decide +kernel
  rw [show (1382 : ℕ) ^ 2 + 1 = 1909925 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_51 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 233 := by
  refine ⟨2540, by decide, ?_⟩
  have hf : (6451601 : ℕ).primeFactors = (insert 13 (insert 29 (insert 109 (insert 157 (∅ : Finset ℕ))))) := by
    rw [show (6451601 : ℕ) = ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((29: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((109: ℕ) ^ 1 * ((157: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := ((157: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 157) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 13 (insert 29 (insert 109 (insert 157 (∅ : Finset ℕ))))), q) = 308 := by decide +kernel
  rw [show (2540 : ℕ) ^ 2 + 1 = 6451601 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_52 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 239 := by
  refine ⟨52571, by decide, ?_⟩
  have hf : (2763710042 : ℕ).primeFactors = (insert 2 (insert 37 (insert 41 (insert 61 (insert 109 (insert 137 (∅ : Finset ℕ))))))) := by
    rw [show (2763710042 : ℕ) = ((2: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((61: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((109: ℕ) ^ 1 * ((137: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := ((137: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 137) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 37 (insert 41 (insert 61 (insert 109 (insert 137 (∅ : Finset ℕ))))))), q) = 387 := by decide +kernel
  rw [show (52571 : ℕ) ^ 2 + 1 = 2763710042 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_53 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 241 := by
  refine ⟨476, by decide, ?_⟩
  have hf : (226577 : ℕ).primeFactors = (insert 13 (insert 29 (insert 601 (∅ : Finset ℕ)))) := by
    rw [show (226577 : ℕ) = ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((29: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((601: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 601) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 13 (insert 29 (insert 601 (∅ : Finset ℕ)))), q) = 643 := by decide +kernel
  rw [show (476 : ℕ) ^ 2 + 1 = 226577 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_54 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 251 := by
  refine ⟨380, by decide, ?_⟩
  have hf : (144401 : ℕ).primeFactors = (insert 197 (insert 733 (∅ : Finset ℕ))) := by
    rw [show (144401 : ℕ) = ((197: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 197) (e := 1) (n := ((733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 197 (insert 733 (∅ : Finset ℕ))), q) = 930 := by decide +kernel
  rw [show (380 : ℕ) ^ 2 + 1 = 144401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_55 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 257 := by
  refine ⟨614, by decide, ?_⟩
  have hf : (376997 : ℕ).primeFactors = (insert 277 (insert 1361 (∅ : Finset ℕ))) := by
    rw [show (376997 : ℕ) = ((277: ℕ) ^ 1 * ((1361: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 277) (e := 1) (n := ((1361: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1361) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 277 (insert 1361 (∅ : Finset ℕ))), q) = 1638 := by decide +kernel
  rw [show (614 : ℕ) ^ 2 + 1 = 376997 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_56 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 263 := by
  refine ⟨18442, by decide, ?_⟩
  have hf : (340107365 : ℕ).primeFactors = (insert 5 (insert 13 (insert 73 (insert 229 (insert 313 (∅ : Finset ℕ)))))) := by
    rw [show (340107365 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((229: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((229: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((73: ℕ) ^ 1 * ((229: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((229: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 229) (e := 1) (n := ((313: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 73 (insert 229 (insert 313 (∅ : Finset ℕ)))))), q) = 633 := by decide +kernel
  rw [show (18442 : ℕ) ^ 2 + 1 = 340107365 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_57 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 269 := by
  refine ⟨4280, by decide, ?_⟩
  have hf : (18318401 : ℕ).primeFactors = (insert 17 (insert 29 (insert 73 (insert 509 (∅ : Finset ℕ))))) := by
    rw [show (18318401 : ℕ) = ((17: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((509: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((29: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((509: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((73: ℕ) ^ 1 * ((509: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((509: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 509) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 17 (insert 29 (insert 73 (insert 509 (∅ : Finset ℕ))))), q) = 628 := by decide +kernel
  rw [show (4280 : ℕ) ^ 2 + 1 = 18318401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_58 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 271 := by
  refine ⟨1723, by decide, ?_⟩
  have hf : (2968730 : ℕ).primeFactors = (insert 2 (insert 5 (insert 29 (insert 353 (∅ : Finset ℕ))))) := by
    rw [show (2968730 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((29: ℕ) ^ 2 * ((353: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((29: ℕ) ^ 2 * ((353: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 2 * ((353: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 2) (n := ((353: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 353) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 29 (insert 353 (∅ : Finset ℕ))))), q) = 389 := by decide +kernel
  rw [show (1723 : ℕ) ^ 2 + 1 = 2968730 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_59 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 277 := by
  refine ⟨1449, by decide, ?_⟩
  have hf : (2099602 : ℕ).primeFactors = (insert 2 (insert 17 (insert 37 (insert 1669 (∅ : Finset ℕ))))) := by
    rw [show (2099602 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((37: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((1669: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1669) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 37 (insert 1669 (∅ : Finset ℕ))))), q) = 1725 := by decide +kernel
  rw [show (1449 : ℕ) ^ 2 + 1 = 2099602 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_60 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 281 := by
  refine ⟨4060, by decide, ?_⟩
  have hf : (16483601 : ℕ).primeFactors = (insert 89 (insert 2081 (∅ : Finset ℕ))) := by
    rw [show (16483601 : ℕ) = ((89: ℕ) ^ 2 * ((2081: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 89) (e := 2) (n := ((2081: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2081) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 89 (insert 2081 (∅ : Finset ℕ))), q) = 2170 := by decide +kernel
  rw [show (4060 : ℕ) ^ 2 + 1 = 16483601 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_61 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 283 := by
  refine ⟨12238, by decide, ?_⟩
  have hf : (149768645 : ℕ).primeFactors = (insert 5 (insert 13 (insert 421 (∅ : Finset ℕ)))) := by
    rw [show (149768645 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 2 * ((421: ℕ) ^ 2 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 2 * ((421: ℕ) ^ 2 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 2) (n := ((421: ℕ) ^ 2 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 421) (e := 2) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 421 (∅ : Finset ℕ)))), q) = 439 := by decide +kernel
  rw [show (12238 : ℕ) ^ 2 + 1 = 149768645 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_62 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 293 := by
  refine ⟨1084, by decide, ?_⟩
  have hf : (1175057 : ℕ).primeFactors = (insert 13 (insert 17 (insert 409 (∅ : Finset ℕ)))) := by
    rw [show (1175057 : ℕ) = ((13: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 13) (e := 2) (n := ((17: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((409: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 13 (insert 17 (insert 409 (∅ : Finset ℕ)))), q) = 439 := by decide +kernel
  rw [show (1084 : ℕ) ^ 2 + 1 = 1175057 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_63 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 307 := by
  refine ⟨1254, by decide, ?_⟩
  have hf : (1572517 : ℕ).primeFactors = (insert 17 (insert 233 (insert 397 (∅ : Finset ℕ)))) := by
    rw [show (1572517 : ℕ) = ((17: ℕ) ^ 1 * ((233: ℕ) ^ 1 * ((397: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((233: ℕ) ^ 1 * ((397: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 233) (e := 1) (n := ((397: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 397) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 17 (insert 233 (insert 397 (∅ : Finset ℕ)))), q) = 647 := by decide +kernel
  rw [show (1254 : ℕ) ^ 2 + 1 = 1572517 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_64 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 311 := by
  refine ⟨25, by decide, ?_⟩
  have hf : (626 : ℕ).primeFactors = (insert 2 (insert 313 (∅ : Finset ℕ))) := by
    rw [show (626 : ℕ) = ((2: ℕ) ^ 1 * ((313: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((313: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 313 (∅ : Finset ℕ))), q) = 315 := by decide +kernel
  rw [show (25 : ℕ) ^ 2 + 1 = 626 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_65 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 313 := by
  refine ⟨1992, by decide, ?_⟩
  have hf : (3968065 : ℕ).primeFactors = (insert 5 (insert 37 (insert 89 (insert 241 (∅ : Finset ℕ))))) := by
    rw [show (3968065 : ℕ) = ((5: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((37: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((89: ℕ) ^ 1 * ((241: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 89) (e := 1) (n := ((241: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 37 (insert 89 (insert 241 (∅ : Finset ℕ))))), q) = 372 := by decide +kernel
  rw [show (1992 : ℕ) ^ 2 + 1 = 3968065 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_66 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 317 := by
  refine ⟨2410, by decide, ?_⟩
  have hf : (5808101 : ℕ).primeFactors = (insert 13 (insert 17 (insert 41 (insert 641 (∅ : Finset ℕ))))) := by
    rw [show (5808101 : ℕ) = ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((641: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((641: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((41: ℕ) ^ 1 * ((641: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((641: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 641) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 13 (insert 17 (insert 41 (insert 641 (∅ : Finset ℕ))))), q) = 712 := by decide +kernel
  rw [show (2410 : ℕ) ^ 2 + 1 = 5808101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_67 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 331 := by
  refine ⟨5118, by decide, ?_⟩
  have hf : (26193925 : ℕ).primeFactors = (insert 5 (insert 53 (insert 373 (∅ : Finset ℕ)))) := by
    rw [show (26193925 : ℕ) = ((5: ℕ) ^ 2 * ((53: ℕ) ^ 2 * ((373: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((53: ℕ) ^ 2 * ((373: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 2) (n := ((373: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 373) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 53 (insert 373 (∅ : Finset ℕ)))), q) = 431 := by decide +kernel
  rw [show (5118 : ℕ) ^ 2 + 1 = 26193925 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_68 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 337 := by
  refine ⟨5992, by decide, ?_⟩
  have hf : (35904065 : ℕ).primeFactors = (insert 5 (insert 97 (insert 181 (insert 409 (∅ : Finset ℕ))))) := by
    rw [show (35904065 : ℕ) = ((5: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((97: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((181: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 181) (e := 1) (n := ((409: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 97 (insert 181 (insert 409 (∅ : Finset ℕ))))), q) = 692 := by decide +kernel
  rw [show (5992 : ℕ) ^ 2 + 1 = 35904065 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_69 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 347 := by
  refine ⟨194, by decide, ?_⟩
  have hf : (37637 : ℕ).primeFactors = (insert 61 (insert 617 (∅ : Finset ℕ))) := by
    rw [show (37637 : ℕ) = ((61: ℕ) ^ 1 * ((617: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 61) (e := 1) (n := ((617: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 617) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 61 (insert 617 (∅ : Finset ℕ))), q) = 678 := by decide +kernel
  rw [show (194 : ℕ) ^ 2 + 1 = 37637 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_70 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 349 := by
  refine ⟨1542, by decide, ?_⟩
  have hf : (2377765 : ℕ).primeFactors = (insert 5 (insert 13 (insert 157 (insert 233 (∅ : Finset ℕ))))) := by
    rw [show (2377765 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((157: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((157: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((157: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 157) (e := 1) (n := ((233: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 233) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 157 (insert 233 (∅ : Finset ℕ))))), q) = 408 := by decide +kernel
  rw [show (1542 : ℕ) ^ 2 + 1 = 2377765 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_71 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 353 := by
  refine ⟨8020, by decide, ?_⟩
  have hf : (64320401 : ℕ).primeFactors = (insert 17 (insert 1097 (insert 3449 (∅ : Finset ℕ)))) := by
    rw [show (64320401 : ℕ) = ((17: ℕ) ^ 1 * ((1097: ℕ) ^ 1 * ((3449: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((1097: ℕ) ^ 1 * ((3449: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1097) (e := 1) (n := ((3449: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3449) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 17 (insert 1097 (insert 3449 (∅ : Finset ℕ)))), q) = 4563 := by decide +kernel
  rw [show (8020 : ℕ) ^ 2 + 1 = 64320401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_72 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 359 := by
  refine ⟨3066, by decide, ?_⟩
  have hf : (9400357 : ℕ).primeFactors = (insert 41 (insert 113 (insert 2029 (∅ : Finset ℕ)))) := by
    rw [show (9400357 : ℕ) = ((41: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((2029: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 41) (e := 1) (n := ((113: ℕ) ^ 1 * ((2029: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((2029: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2029) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 41 (insert 113 (insert 2029 (∅ : Finset ℕ)))), q) = 2183 := by decide +kernel
  rw [show (3066 : ℕ) ^ 2 + 1 = 9400357 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_73 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 367 := by
  refine ⟨5111, by decide, ?_⟩
  have hf : (26122322 : ℕ).primeFactors = (insert 2 (insert 53 (insert 281 (insert 877 (∅ : Finset ℕ))))) := by
    rw [show (26122322 : ℕ) = ((2: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((281: ℕ) ^ 1 * ((877: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((53: ℕ) ^ 1 * ((281: ℕ) ^ 1 * ((877: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((281: ℕ) ^ 1 * ((877: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 281) (e := 1) (n := ((877: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 877) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 53 (insert 281 (insert 877 (∅ : Finset ℕ))))), q) = 1213 := by decide +kernel
  rw [show (5111 : ℕ) ^ 2 + 1 = 26122322 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_74 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 373 := by
  refine ⟨6135, by decide, ?_⟩
  have hf : (37638226 : ℕ).primeFactors = (insert 2 (insert 173 (insert 181 (insert 601 (∅ : Finset ℕ))))) := by
    rw [show (37638226 : ℕ) = ((2: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((173: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((181: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 181) (e := 1) (n := ((601: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 601) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 173 (insert 181 (insert 601 (∅ : Finset ℕ))))), q) = 957 := by decide +kernel
  rw [show (6135 : ℕ) ^ 2 + 1 = 37638226 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_75 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 379 := by
  refine ⟨687, by decide, ?_⟩
  have hf : (471970 : ℕ).primeFactors = (insert 2 (insert 5 (insert 109 (insert 433 (∅ : Finset ℕ))))) := by
    rw [show (471970 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((109: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := ((433: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 433) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 109 (insert 433 (∅ : Finset ℕ))))), q) = 549 := by decide +kernel
  rw [show (687 : ℕ) ^ 2 + 1 = 471970 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_76 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 383 := by
  refine ⟨756, by decide, ?_⟩
  have hf : (571537 : ℕ).primeFactors = (insert 521 (insert 1097 (∅ : Finset ℕ))) := by
    rw [show (571537 : ℕ) = ((521: ℕ) ^ 1 * ((1097: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 521) (e := 1) (n := ((1097: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1097) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 521 (insert 1097 (∅ : Finset ℕ))), q) = 1618 := by decide +kernel
  rw [show (756 : ℕ) ^ 2 + 1 = 571537 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_77 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 389 := by
  refine ⟨106, by decide, ?_⟩
  have hf : (11237 : ℕ).primeFactors = (insert 17 (insert 661 (∅ : Finset ℕ))) := by
    rw [show (11237 : ℕ) = ((17: ℕ) ^ 1 * ((661: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((661: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 661) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 17 (insert 661 (∅ : Finset ℕ))), q) = 678 := by decide +kernel
  rw [show (106 : ℕ) ^ 2 + 1 = 11237 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_78 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 397 := by
  refine ⟨1902, by decide, ?_⟩
  have hf : (3617605 : ℕ).primeFactors = (insert 5 (insert 29 (insert 61 (insert 409 (∅ : Finset ℕ))))) := by
    rw [show (3617605 : ℕ) = ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((61: ℕ) ^ 1 * ((409: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((409: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 29 (insert 61 (insert 409 (∅ : Finset ℕ))))), q) = 504 := by decide +kernel
  rw [show (1902 : ℕ) ^ 2 + 1 = 3617605 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_79 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 401 := by
  refine ⟨856, by decide, ?_⟩
  have hf : (732737 : ℕ).primeFactors = (insert 89 (insert 8233 (∅ : Finset ℕ))) := by
    rw [show (732737 : ℕ) = ((89: ℕ) ^ 1 * ((8233: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 89) (e := 1) (n := ((8233: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 8233) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 89 (insert 8233 (∅ : Finset ℕ))), q) = 8322 := by decide +kernel
  rw [show (856 : ℕ) ^ 2 + 1 = 732737 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_80 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 409 := by
  refine ⟨2892, by decide, ?_⟩
  have hf : (8363665 : ℕ).primeFactors = (insert 5 (insert 37 (insert 53 (insert 853 (∅ : Finset ℕ))))) := by
    rw [show (8363665 : ℕ) = ((5: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((37: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((53: ℕ) ^ 1 * ((853: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((853: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 853) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 37 (insert 53 (insert 853 (∅ : Finset ℕ))))), q) = 948 := by decide +kernel
  rw [show (2892 : ℕ) ^ 2 + 1 = 8363665 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_81 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 419 := by
  refine ⟨29, by decide, ?_⟩
  have hf : (842 : ℕ).primeFactors = (insert 2 (insert 421 (∅ : Finset ℕ))) := by
    rw [show (842 : ℕ) = ((2: ℕ) ^ 1 * ((421: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((421: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 421) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2 (insert 421 (∅ : Finset ℕ))), q) = 423 := by decide +kernel
  rw [show (29 : ℕ) ^ 2 + 1 = 842 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_82 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 421 := by
  refine ⟨5270, by decide, ?_⟩
  have hf : (27772901 : ℕ).primeFactors = (insert 13 (insert 53 (insert 173 (insert 233 (∅ : Finset ℕ))))) := by
    rw [show (27772901 : ℕ) = ((13: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((53: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((173: ℕ) ^ 1 * ((233: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((233: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 233) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 13 (insert 53 (insert 173 (insert 233 (∅ : Finset ℕ))))), q) = 472 := by decide +kernel
  rw [show (5270 : ℕ) ^ 2 + 1 = 27772901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_83 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 431 := by
  refine ⟨1234, by decide, ?_⟩
  have hf : (1522757 : ℕ).primeFactors = (insert 421 (insert 3617 (∅ : Finset ℕ))) := by
    rw [show (1522757 : ℕ) = ((421: ℕ) ^ 1 * ((3617: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 421) (e := 1) (n := ((3617: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3617) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 421 (insert 3617 (∅ : Finset ℕ))), q) = 4038 := by decide +kernel
  rw [show (1234 : ℕ) ^ 2 + 1 = 1522757 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_84 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 433 := by
  refine ⟨2448, by decide, ?_⟩
  have hf : (5992705 : ℕ).primeFactors = (insert 5 (insert 29 (insert 37 (insert 1117 (∅ : Finset ℕ))))) := by
    rw [show (5992705 : ℕ) = ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((37: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((1117: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1117) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 29 (insert 37 (insert 1117 (∅ : Finset ℕ))))), q) = 1188 := by decide +kernel
  rw [show (2448 : ℕ) ^ 2 + 1 = 5992705 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_85 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 439 := by
  refine ⟨23252, by decide, ?_⟩
  have hf : (540655505 : ℕ).primeFactors = (insert 5 (insert 13 (insert 17 (insert 61 (insert 617 (∅ : Finset ℕ)))))) := by
    rw [show (540655505 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((617: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((617: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 2) (n := ((17: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((617: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((61: ℕ) ^ 1 * ((617: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((617: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 617) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 17 (insert 61 (insert 617 (∅ : Finset ℕ)))))), q) = 713 := by decide +kernel
  rw [show (23252 : ℕ) ^ 2 + 1 = 540655505 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_86 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 443 := by
  refine ⟨38303, by decide, ?_⟩
  have hf : (1467119810 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 41 (insert 409 (insert 673 (∅ : Finset ℕ))))))) := by
    rw [show (1467119810 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((41: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((409: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := ((673: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 673) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 41 (insert 409 (insert 673 (∅ : Finset ℕ))))))), q) = 1143 := by decide +kernel
  rw [show (38303 : ℕ) ^ 2 + 1 = 1467119810 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_87 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 449 := by
  refine ⟨10418, by decide, ?_⟩
  have hf : (108534725 : ℕ).primeFactors = (insert 5 (insert 13 (insert 53 (insert 6301 (∅ : Finset ℕ))))) := by
    rw [show (108534725 : ℕ) = ((5: ℕ) ^ 2 * ((13: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((6301: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((13: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((6301: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((53: ℕ) ^ 1 * ((6301: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((6301: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 6301) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 53 (insert 6301 (∅ : Finset ℕ))))), q) = 6372 := by decide +kernel
  rw [show (10418 : ℕ) ^ 2 + 1 = 108534725 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_88 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 457 := by
  refine ⟨7259, by decide, ?_⟩
  have hf : (52693082 : ℕ).primeFactors = (insert 2 (insert 13 (insert 181 (insert 11197 (∅ : Finset ℕ))))) := by
    rw [show (52693082 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((11197: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((11197: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((181: ℕ) ^ 1 * ((11197: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 181) (e := 1) (n := ((11197: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 11197) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 181 (insert 11197 (∅ : Finset ℕ))))), q) = 11393 := by decide +kernel
  rw [show (7259 : ℕ) ^ 2 + 1 = 52693082 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_89 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 461 := by
  refine ⟨4393, by decide, ?_⟩
  have hf : (19298450 : ℕ).primeFactors = (insert 2 (insert 5 (insert 109 (insert 3541 (∅ : Finset ℕ))))) := by
    rw [show (19298450 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((109: ℕ) ^ 1 * ((3541: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((109: ℕ) ^ 1 * ((3541: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((109: ℕ) ^ 1 * ((3541: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := ((3541: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3541) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 109 (insert 3541 (∅ : Finset ℕ))))), q) = 3657 := by decide +kernel
  rw [show (4393 : ℕ) ^ 2 + 1 = 19298450 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_90 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 463 := by
  refine ⟨2779, by decide, ?_⟩
  have hf : (7722842 : ℕ).primeFactors = (insert 2 (insert 41 (insert 53 (insert 1777 (∅ : Finset ℕ))))) := by
    rw [show (7722842 : ℕ) = ((2: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((1777: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((1777: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((53: ℕ) ^ 1 * ((1777: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((1777: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1777) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 41 (insert 53 (insert 1777 (∅ : Finset ℕ))))), q) = 1873 := by decide +kernel
  rw [show (2779 : ℕ) ^ 2 + 1 = 7722842 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_91 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 467 := by
  refine ⟨1258, by decide, ?_⟩
  have hf : (1582565 : ℕ).primeFactors = (insert 5 (insert 113 (insert 2801 (∅ : Finset ℕ)))) := by
    rw [show (1582565 : ℕ) = ((5: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((2801: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((113: ℕ) ^ 1 * ((2801: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((2801: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2801) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 113 (insert 2801 (∅ : Finset ℕ)))), q) = 2919 := by decide +kernel
  rw [show (1258 : ℕ) ^ 2 + 1 = 1582565 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_92 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 479 := by
  refine ⟨44986, by decide, ?_⟩
  have hf : (2023740197 : ℕ).primeFactors = (insert 17 (insert 37 (insert 41 (insert 97 (insert 809 (∅ : Finset ℕ)))))) := by
    rw [show (2023740197 : ℕ) = ((17: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((41: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((97: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((809: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 809) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 17 (insert 37 (insert 41 (insert 97 (insert 809 (∅ : Finset ℕ)))))), q) = 1001 := by decide +kernel
  rw [show (44986 : ℕ) ^ 2 + 1 = 2023740197 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_93 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 487 := by
  refine ⟨2451, by decide, ?_⟩
  have hf : (6007402 : ℕ).primeFactors = (insert 2 (insert 41 (insert 61 (insert 1201 (∅ : Finset ℕ))))) := by
    rw [show (6007402 : ℕ) = ((2: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((41: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((61: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((1201: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1201) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 41 (insert 61 (insert 1201 (∅ : Finset ℕ))))), q) = 1305 := by decide +kernel
  rw [show (2451 : ℕ) ^ 2 + 1 = 6007402 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_94 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 491 := by
  refine ⟨583, by decide, ?_⟩
  have hf : (339890 : ℕ).primeFactors = (insert 2 (insert 5 (insert 41 (insert 829 (∅ : Finset ℕ))))) := by
    rw [show (339890 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((829: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((829: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((41: ℕ) ^ 1 * ((829: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((829: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 829) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 41 (insert 829 (∅ : Finset ℕ))))), q) = 877 := by decide +kernel
  rw [show (583 : ℕ) ^ 2 + 1 = 339890 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_95 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 499 := by
  refine ⟨4769, by decide, ?_⟩
  have hf : (22743362 : ℕ).primeFactors = (insert 2 (insert 61 (insert 277 (insert 673 (∅ : Finset ℕ))))) := by
    rw [show (22743362 : ℕ) = ((2: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((277: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((61: ℕ) ^ 1 * ((277: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((277: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 277) (e := 1) (n := ((673: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 673) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 61 (insert 277 (insert 673 (∅ : Finset ℕ))))), q) = 1013 := by decide +kernel
  rw [show (4769 : ℕ) ^ 2 + 1 = 22743362 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_96 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 503 := by
  refine ⟨12145, by decide, ?_⟩
  have hf : (147501026 : ℕ).primeFactors = (insert 2 (insert 41 (insert 73 (insert 601 (∅ : Finset ℕ))))) := by
    rw [show (147501026 : ℕ) = ((2: ℕ) ^ 1 * ((41: ℕ) ^ 2 * ((73: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((41: ℕ) ^ 2 * ((73: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 2) (n := ((73: ℕ) ^ 1 * ((601: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((601: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 601) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 41 (insert 73 (insert 601 (∅ : Finset ℕ))))), q) = 717 := by decide +kernel
  rw [show (12145 : ℕ) ^ 2 + 1 = 147501026 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_97 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 509 := by
  refine ⟨11298, by decide, ?_⟩
  have hf : (127644805 : ℕ).primeFactors = (insert 5 (insert 29 (insert 317 (insert 2777 (∅ : Finset ℕ))))) := by
    rw [show (127644805 : ℕ) = ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((317: ℕ) ^ 1 * ((2777: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 1 * ((317: ℕ) ^ 1 * ((2777: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((317: ℕ) ^ 1 * ((2777: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 317) (e := 1) (n := ((2777: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2777) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 29 (insert 317 (insert 2777 (∅ : Finset ℕ))))), q) = 3128 := by decide +kernel
  rw [show (11298 : ℕ) ^ 2 + 1 = 127644805 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_98 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 521 := by
  refine ⟨52, by decide, ?_⟩
  have hf : (2705 : ℕ).primeFactors = (insert 5 (insert 541 (∅ : Finset ℕ))) := by
    rw [show (2705 : ℕ) = ((5: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((541: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 541) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 541 (∅ : Finset ℕ))), q) = 546 := by decide +kernel
  rw [show (52 : ℕ) ^ 2 + 1 = 2705 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_99 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 523 := by
  refine ⟨2253, by decide, ?_⟩
  have hf : (5076010 : ℕ).primeFactors = (insert 2 (insert 5 (insert 97 (insert 5233 (∅ : Finset ℕ))))) := by
    rw [show (5076010 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((5233: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((5233: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((97: ℕ) ^ 1 * ((5233: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((5233: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5233) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 97 (insert 5233 (∅ : Finset ℕ))))), q) = 5337 := by decide +kernel
  rw [show (2253 : ℕ) ^ 2 + 1 = 5076010 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_100 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 541 := by
  refine ⟨1268, by decide, ?_⟩
  have hf : (1607825 : ℕ).primeFactors = (insert 5 (insert 73 (insert 881 (∅ : Finset ℕ)))) := by
    rw [show (1607825 : ℕ) = ((5: ℕ) ^ 2 * ((73: ℕ) ^ 1 * ((881: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((73: ℕ) ^ 1 * ((881: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((881: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 881) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 73 (insert 881 (∅ : Finset ℕ)))), q) = 959 := by decide +kernel
  rw [show (1268 : ℕ) ^ 2 + 1 = 1607825 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_101 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 547 := by
  refine ⟨516, by decide, ?_⟩
  have hf : (266257 : ℕ).primeFactors = (insert 449 (insert 593 (∅ : Finset ℕ))) := by
    rw [show (266257 : ℕ) = ((449: ℕ) ^ 1 * ((593: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 449) (e := 1) (n := ((593: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 593) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 449 (insert 593 (∅ : Finset ℕ))), q) = 1042 := by decide +kernel
  rw [show (516 : ℕ) ^ 2 + 1 = 266257 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_102 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 557 := by
  refine ⟨3648, by decide, ?_⟩
  have hf : (13307905 : ℕ).primeFactors = (insert 5 (insert 13 (insert 15749 (∅ : Finset ℕ)))) := by
    rw [show (13307905 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 2 * ((15749: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 2 * ((15749: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 2) (n := ((15749: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 15749) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 15749 (∅ : Finset ℕ)))), q) = 15767 := by decide +kernel
  rw [show (3648 : ℕ) ^ 2 + 1 = 13307905 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_103 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 563 := by
  refine ⟨5609, by decide, ?_⟩
  have hf : (31460882 : ℕ).primeFactors = (insert 2 (insert 29 (insert 313 (insert 1733 (∅ : Finset ℕ))))) := by
    rw [show (31460882 : ℕ) = ((2: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((29: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((313: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := ((1733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 29 (insert 313 (insert 1733 (∅ : Finset ℕ))))), q) = 2077 := by decide +kernel
  rw [show (5609 : ℕ) ^ 2 + 1 = 31460882 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_104 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 569 := by
  refine ⟨1226, by decide, ?_⟩
  have hf : (1503077 : ℕ).primeFactors = (insert 509 (insert 2953 (∅ : Finset ℕ))) := by
    rw [show (1503077 : ℕ) = ((509: ℕ) ^ 1 * ((2953: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 509) (e := 1) (n := ((2953: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2953) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 509 (insert 2953 (∅ : Finset ℕ))), q) = 3462 := by decide +kernel
  rw [show (1226 : ℕ) ^ 2 + 1 = 1503077 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_105 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 571 := by
  refine ⟨32512, by decide, ?_⟩
  have hf : (1057030145 : ℕ).primeFactors = (insert 5 (insert 53 (insert 73 (insert 101 (insert 541 (∅ : Finset ℕ)))))) := by
    rw [show (1057030145 : ℕ) = ((5: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((73: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((101: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 101) (e := 1) (n := ((541: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 541) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 53 (insert 73 (insert 101 (insert 541 (∅ : Finset ℕ)))))), q) = 773 := by decide +kernel
  rw [show (32512 : ℕ) ^ 2 + 1 = 1057030145 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_106 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 577 := by
  refine ⟨2143, by decide, ?_⟩
  have hf : (4592450 : ℕ).primeFactors = (insert 2 (insert 5 (insert 53 (insert 1733 (∅ : Finset ℕ))))) := by
    rw [show (4592450 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((53: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((53: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((53: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((1733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 53 (insert 1733 (∅ : Finset ℕ))))), q) = 1793 := by decide +kernel
  rw [show (2143 : ℕ) ^ 2 + 1 = 4592450 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_107 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 587 := by
  refine ⟨414, by decide, ?_⟩
  have hf : (171397 : ℕ).primeFactors = (insert 101 (insert 1697 (∅ : Finset ℕ))) := by
    rw [show (171397 : ℕ) = ((101: ℕ) ^ 1 * ((1697: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 101) (e := 1) (n := ((1697: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1697) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 101 (insert 1697 (∅ : Finset ℕ))), q) = 1798 := by decide +kernel
  rw [show (414 : ℕ) ^ 2 + 1 = 171397 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_108 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 593 := by
  refine ⟨3769, by decide, ?_⟩
  have hf : (14205362 : ℕ).primeFactors = (insert 2 (insert 73 (insert 149 (insert 653 (∅ : Finset ℕ))))) := by
    rw [show (14205362 : ℕ) = ((2: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((149: ℕ) ^ 1 * ((653: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((73: ℕ) ^ 1 * ((149: ℕ) ^ 1 * ((653: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((149: ℕ) ^ 1 * ((653: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 149) (e := 1) (n := ((653: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 653) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 73 (insert 149 (insert 653 (∅ : Finset ℕ))))), q) = 877 := by decide +kernel
  rw [show (3769 : ℕ) ^ 2 + 1 = 14205362 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_109 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 599 := by
  refine ⟨5630, by decide, ?_⟩
  have hf : (31696901 : ℕ).primeFactors = (insert 37 (insert 181 (insert 4733 (∅ : Finset ℕ)))) := by
    rw [show (31696901 : ℕ) = ((37: ℕ) ^ 1 * ((181: ℕ) ^ 1 * ((4733: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 37) (e := 1) (n := ((181: ℕ) ^ 1 * ((4733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 181) (e := 1) (n := ((4733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 37 (insert 181 (insert 4733 (∅ : Finset ℕ)))), q) = 4951 := by decide +kernel
  rw [show (5630 : ℕ) ^ 2 + 1 = 31696901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_110 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 601 := by
  refine ⟨45360, by decide, ?_⟩
  have hf : (2057529601 : ℕ).primeFactors = (insert 17 (insert 73 (insert 313 (insert 5297 (∅ : Finset ℕ))))) := by
    rw [show (2057529601 : ℕ) = ((17: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((5297: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((73: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((5297: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((313: ℕ) ^ 1 * ((5297: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := ((5297: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5297) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 17 (insert 73 (insert 313 (insert 5297 (∅ : Finset ℕ))))), q) = 5700 := by decide +kernel
  rw [show (45360 : ℕ) ^ 2 + 1 = 2057529601 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_111 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 607 := by
  refine ⟨17684, by decide, ?_⟩
  have hf : (312723857 : ℕ).primeFactors = (insert 17 (insert 4289 (∅ : Finset ℕ))) := by
    rw [show (312723857 : ℕ) = ((17: ℕ) ^ 1 * ((4289: ℕ) ^ 2 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((4289: ℕ) ^ 2 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4289) (e := 2) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 17 (insert 4289 (∅ : Finset ℕ))), q) = 4306 := by decide +kernel
  rw [show (17684 : ℕ) ^ 2 + 1 = 312723857 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_112 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 613 := by
  refine ⟨5478, by decide, ?_⟩
  have hf : (30008485 : ℕ).primeFactors = (insert 5 (insert 13 (insert 17 (insert 2089 (∅ : Finset ℕ))))) := by
    rw [show (30008485 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((2089: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 2 * ((17: ℕ) ^ 1 * ((2089: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 2) (n := ((17: ℕ) ^ 1 * ((2089: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((2089: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2089) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 17 (insert 2089 (∅ : Finset ℕ))))), q) = 2124 := by decide +kernel
  rw [show (5478 : ℕ) ^ 2 + 1 = 30008485 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_113 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 617 := by
  refine ⟨3872, by decide, ?_⟩
  have hf : (14992385 : ℕ).primeFactors = (insert 5 (insert 17 (insert 233 (insert 757 (∅ : Finset ℕ))))) := by
    rw [show (14992385 : ℕ) = ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((233: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((233: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((233: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 233) (e := 1) (n := ((757: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 757) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 233 (insert 757 (∅ : Finset ℕ))))), q) = 1012 := by decide +kernel
  rw [show (3872 : ℕ) ^ 2 + 1 = 14992385 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_114 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 619 := by
  refine ⟨174922, by decide, ?_⟩
  have hf : (30597706085 : ℕ).primeFactors = (insert 5 (insert 101 (insert 197 (insert 457 (insert 673 (∅ : Finset ℕ)))))) := by
    rw [show (30597706085 : ℕ) = ((5: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((457: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((101: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((457: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 101) (e := 1) (n := ((197: ℕ) ^ 1 * ((457: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 197) (e := 1) (n := ((457: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 457) (e := 1) (n := ((673: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 673) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 101 (insert 197 (insert 457 (insert 673 (∅ : Finset ℕ)))))), q) = 1433 := by decide +kernel
  rw [show (174922 : ℕ) ^ 2 + 1 = 30597706085 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_115 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 631 := by
  refine ⟨647, by decide, ?_⟩
  have hf : (418610 : ℕ).primeFactors = (insert 2 (insert 5 (insert 41 (insert 1021 (∅ : Finset ℕ))))) := by
    rw [show (418610 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((41: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((1021: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1021) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 41 (insert 1021 (∅ : Finset ℕ))))), q) = 1069 := by decide +kernel
  rw [show (647 : ℕ) ^ 2 + 1 = 418610 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_116 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 641 := by
  refine ⟨3839, by decide, ?_⟩
  have hf : (14737922 : ℕ).primeFactors = (insert 2 (insert 53 (insert 257 (insert 541 (∅ : Finset ℕ))))) := by
    rw [show (14737922 : ℕ) = ((2: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((257: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((53: ℕ) ^ 1 * ((257: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((257: ℕ) ^ 1 * ((541: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 257) (e := 1) (n := ((541: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 541) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 53 (insert 257 (insert 541 (∅ : Finset ℕ))))), q) = 853 := by decide +kernel
  rw [show (3839 : ℕ) ^ 2 + 1 = 14737922 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_117 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 643 := by
  refine ⟨48490, by decide, ?_⟩
  have hf : (2351280101 : ℕ).primeFactors = (insert 101 (insert 313 (insert 74377 (∅ : Finset ℕ)))) := by
    rw [show (2351280101 : ℕ) = ((101: ℕ) ^ 1 * ((313: ℕ) ^ 1 * ((74377: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 101) (e := 1) (n := ((313: ℕ) ^ 1 * ((74377: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 313) (e := 1) (n := ((74377: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 74377) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 101 (insert 313 (insert 74377 (∅ : Finset ℕ)))), q) = 74791 := by decide +kernel
  rw [show (48490 : ℕ) ^ 2 + 1 = 2351280101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_118 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 647 := by
  refine ⟨2449, by decide, ?_⟩
  have hf : (5997602 : ℕ).primeFactors = (insert 2 (insert 13 (insert 389 (insert 593 (∅ : Finset ℕ))))) := by
    rw [show (5997602 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((593: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((593: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((389: ℕ) ^ 1 * ((593: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 389) (e := 1) (n := ((593: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 593) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 389 (insert 593 (∅ : Finset ℕ))))), q) = 997 := by decide +kernel
  rw [show (2449 : ℕ) ^ 2 + 1 = 5997602 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_119 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 653 := by
  refine ⟨58, by decide, ?_⟩
  have hf : (3365 : ℕ).primeFactors = (insert 5 (insert 673 (∅ : Finset ℕ))) := by
    rw [show (3365 : ℕ) = ((5: ℕ) ^ 1 * ((673: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((673: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 673) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 673 (∅ : Finset ℕ))), q) = 678 := by decide +kernel
  rw [show (58 : ℕ) ^ 2 + 1 = 3365 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_120 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 659 := by
  refine ⟨12376, by decide, ?_⟩
  have hf : (153165377 : ℕ).primeFactors = (insert 173 (insert 593 (insert 1493 (∅ : Finset ℕ)))) := by
    rw [show (153165377 : ℕ) = ((173: ℕ) ^ 1 * ((593: ℕ) ^ 1 * ((1493: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 173) (e := 1) (n := ((593: ℕ) ^ 1 * ((1493: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 593) (e := 1) (n := ((1493: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1493) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 173 (insert 593 (insert 1493 (∅ : Finset ℕ)))), q) = 2259 := by decide +kernel
  rw [show (12376 : ℕ) ^ 2 + 1 = 153165377 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_121 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 661 := by
  refine ⟨6950, by decide, ?_⟩
  have hf : (48302501 : ℕ).primeFactors = (insert 13 (insert 37 (insert 137 (insert 733 (∅ : Finset ℕ))))) := by
    rw [show (48302501 : ℕ) = ((13: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((37: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((137: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 137) (e := 1) (n := ((733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 13 (insert 37 (insert 137 (insert 733 (∅ : Finset ℕ))))), q) = 920 := by decide +kernel
  rw [show (6950 : ℕ) ^ 2 + 1 = 48302501 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_122 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 673 := by
  refine ⟨354, by decide, ?_⟩
  have hf : (125317 : ℕ).primeFactors = (insert 113 (insert 1109 (∅ : Finset ℕ))) := by
    rw [show (125317 : ℕ) = ((113: ℕ) ^ 1 * ((1109: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 113) (e := 1) (n := ((1109: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1109) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 113 (insert 1109 (∅ : Finset ℕ))), q) = 1222 := by decide +kernel
  rw [show (354 : ℕ) ^ 2 + 1 = 125317 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_123 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 677 := by
  refine ⟨897, by decide, ?_⟩
  have hf : (804610 : ℕ).primeFactors = (insert 2 (insert 5 (insert 17 (insert 4733 (∅ : Finset ℕ))))) := by
    rw [show (804610 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((4733: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((4733: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((4733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((4733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 17 (insert 4733 (∅ : Finset ℕ))))), q) = 4757 := by decide +kernel
  rw [show (897 : ℕ) ^ 2 + 1 = 804610 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_124 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 683 := by
  refine ⟨18139, by decide, ?_⟩
  have hf : (329023322 : ℕ).primeFactors = (insert 2 (insert 241 (insert 409 (insert 1669 (∅ : Finset ℕ))))) := by
    rw [show (329023322 : ℕ) = ((2: ℕ) ^ 1 * ((241: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((241: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := ((409: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := ((1669: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1669) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 241 (insert 409 (insert 1669 (∅ : Finset ℕ))))), q) = 2321 := by decide +kernel
  rw [show (18139 : ℕ) ^ 2 + 1 = 329023322 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_125 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 691 := by
  refine ⟨4757, by decide, ?_⟩
  have hf : (22629050 : ℕ).primeFactors = (insert 2 (insert 5 (insert 101 (insert 4481 (∅ : Finset ℕ))))) := by
    rw [show (22629050 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((101: ℕ) ^ 1 * ((4481: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((101: ℕ) ^ 1 * ((4481: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((101: ℕ) ^ 1 * ((4481: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 101) (e := 1) (n := ((4481: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4481) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 101 (insert 4481 (∅ : Finset ℕ))))), q) = 4589 := by decide +kernel
  rw [show (4757 : ℕ) ^ 2 + 1 = 22629050 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_126 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 701 := by
  refine ⟨670, by decide, ?_⟩
  have hf : (448901 : ℕ).primeFactors = (insert 593 (insert 757 (∅ : Finset ℕ))) := by
    rw [show (448901 : ℕ) = ((593: ℕ) ^ 1 * ((757: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 593) (e := 1) (n := ((757: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 757) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 593 (insert 757 (∅ : Finset ℕ))), q) = 1350 := by decide +kernel
  rw [show (670 : ℕ) ^ 2 + 1 = 448901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_127 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 709 := by
  refine ⟨6404, by decide, ?_⟩
  have hf : (41011217 : ℕ).primeFactors = (insert 13 (insert 1493 (insert 2113 (∅ : Finset ℕ)))) := by
    rw [show (41011217 : ℕ) = ((13: ℕ) ^ 1 * ((1493: ℕ) ^ 1 * ((2113: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((1493: ℕ) ^ 1 * ((2113: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1493) (e := 1) (n := ((2113: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2113) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 13 (insert 1493 (insert 2113 (∅ : Finset ℕ)))), q) = 3619 := by decide +kernel
  rw [show (6404 : ℕ) ^ 2 + 1 = 41011217 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_128 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 719 := by
  refine ⟨5042, by decide, ?_⟩
  have hf : (25421765 : ℕ).primeFactors = (insert 5 (insert 701 (insert 7253 (∅ : Finset ℕ)))) := by
    rw [show (25421765 : ℕ) = ((5: ℕ) ^ 1 * ((701: ℕ) ^ 1 * ((7253: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((701: ℕ) ^ 1 * ((7253: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 701) (e := 1) (n := ((7253: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 7253) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 701 (insert 7253 (∅ : Finset ℕ)))), q) = 7959 := by decide +kernel
  rw [show (5042 : ℕ) ^ 2 + 1 = 25421765 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_129 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 727 := by
  refine ⟨4229, by decide, ?_⟩
  have hf : (17884442 : ℕ).primeFactors = (insert 2 (insert 17 (insert 229 (insert 2297 (∅ : Finset ℕ))))) := by
    rw [show (17884442 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((229: ℕ) ^ 1 * ((2297: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((229: ℕ) ^ 1 * ((2297: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((229: ℕ) ^ 1 * ((2297: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 229) (e := 1) (n := ((2297: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2297) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 229 (insert 2297 (∅ : Finset ℕ))))), q) = 2545 := by decide +kernel
  rw [show (4229 : ℕ) ^ 2 + 1 = 17884442 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_130 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 733 := by
  refine ⟨8612, by decide, ?_⟩
  have hf : (74166545 : ℕ).primeFactors = (insert 5 (insert 61 (insert 241 (insert 1009 (∅ : Finset ℕ))))) := by
    rw [show (74166545 : ℕ) = ((5: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((241: ℕ) ^ 1 * ((1009: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((61: ℕ) ^ 1 * ((241: ℕ) ^ 1 * ((1009: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((241: ℕ) ^ 1 * ((1009: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 241) (e := 1) (n := ((1009: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1009) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 61 (insert 241 (insert 1009 (∅ : Finset ℕ))))), q) = 1316 := by decide +kernel
  rw [show (8612 : ℕ) ^ 2 + 1 = 74166545 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_131 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 739 := by
  refine ⟨23170, by decide, ?_⟩
  have hf : (536848901 : ℕ).primeFactors = (insert 349 (insert 409 (insert 3761 (∅ : Finset ℕ)))) := by
    rw [show (536848901 : ℕ) = ((349: ℕ) ^ 1 * ((409: ℕ) ^ 1 * ((3761: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 349) (e := 1) (n := ((409: ℕ) ^ 1 * ((3761: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 409) (e := 1) (n := ((3761: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3761) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 349 (insert 409 (insert 3761 (∅ : Finset ℕ)))), q) = 4519 := by decide +kernel
  rw [show (23170 : ℕ) ^ 2 + 1 = 536848901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_132 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 743 := by
  refine ⟨50692, by decide, ?_⟩
  have hf : (2569678865 : ℕ).primeFactors = (insert 5 (insert 13 (insert 101 (insert 509 (insert 769 (∅ : Finset ℕ)))))) := by
    rw [show (2569678865 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((509: ℕ) ^ 1 * ((769: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((509: ℕ) ^ 1 * ((769: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((101: ℕ) ^ 1 * ((509: ℕ) ^ 1 * ((769: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 101) (e := 1) (n := ((509: ℕ) ^ 1 * ((769: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 509) (e := 1) (n := ((769: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 769) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 101 (insert 509 (insert 769 (∅ : Finset ℕ)))))), q) = 1397 := by decide +kernel
  rw [show (50692 : ℕ) ^ 2 + 1 = 2569678865 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_133 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 751 := by
  refine ⟨121872, by decide, ?_⟩
  have hf : (14852784385 : ℕ).primeFactors = (insert 5 (insert 37 (insert 173 (insert 389 (insert 1193 (∅ : Finset ℕ)))))) := by
    rw [show (14852784385 : ℕ) = ((5: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((1193: ℕ) ^ 1 * (1 : ℕ)))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((37: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((1193: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((173: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((1193: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((389: ℕ) ^ 1 * ((1193: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 389) (e := 1) (n := ((1193: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1193) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))))
  have hs : (∑ q ∈ (insert 5 (insert 37 (insert 173 (insert 389 (insert 1193 (∅ : Finset ℕ)))))), q) = 1797 := by decide +kernel
  rw [show (121872 : ℕ) ^ 2 + 1 = 14852784385 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_134 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 757 := by
  refine ⟨9090, by decide, ?_⟩
  have hf : (82628101 : ℕ).primeFactors = (insert 4621 (insert 17881 (∅ : Finset ℕ))) := by
    rw [show (82628101 : ℕ) = ((4621: ℕ) ^ 1 * ((17881: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 4621) (e := 1) (n := ((17881: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17881) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 4621 (insert 17881 (∅ : Finset ℕ))), q) = 22502 := by decide +kernel
  rw [show (9090 : ℕ) ^ 2 + 1 = 82628101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_135 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 761 := by
  refine ⟨3400, by decide, ?_⟩
  have hf : (11560001 : ℕ).primeFactors = (insert 2797 (insert 4133 (∅ : Finset ℕ))) := by
    rw [show (11560001 : ℕ) = ((2797: ℕ) ^ 1 * ((4133: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 2797) (e := 1) (n := ((4133: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4133) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 2797 (insert 4133 (∅ : Finset ℕ))), q) = 6930 := by decide +kernel
  rw [show (3400 : ℕ) ^ 2 + 1 = 11560001 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_136 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 769 := by
  refine ⟨2861, by decide, ?_⟩
  have hf : (8185322 : ℕ).primeFactors = (insert 2 (insert 41 (insert 173 (insert 577 (∅ : Finset ℕ))))) := by
    rw [show (8185322 : ℕ) = ((2: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((577: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((577: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((173: ℕ) ^ 1 * ((577: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((577: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 577) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 41 (insert 173 (insert 577 (∅ : Finset ℕ))))), q) = 793 := by decide +kernel
  rw [show (2861 : ℕ) ^ 2 + 1 = 8185322 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_137 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 773 := by
  refine ⟨472, by decide, ?_⟩
  have hf : (222785 : ℕ).primeFactors = (insert 5 (insert 17 (insert 2621 (∅ : Finset ℕ)))) := by
    rw [show (222785 : ℕ) = ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((2621: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((2621: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((2621: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2621) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 2621 (∅ : Finset ℕ)))), q) = 2643 := by decide +kernel
  rw [show (472 : ℕ) ^ 2 + 1 = 222785 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_138 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 787 := by
  refine ⟨8804, by decide, ?_⟩
  have hf : (77510417 : ℕ).primeFactors = (insert 29 (insert 277 (insert 9649 (∅ : Finset ℕ)))) := by
    rw [show (77510417 : ℕ) = ((29: ℕ) ^ 1 * ((277: ℕ) ^ 1 * ((9649: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 29) (e := 1) (n := ((277: ℕ) ^ 1 * ((9649: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 277) (e := 1) (n := ((9649: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 9649) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 29 (insert 277 (insert 9649 (∅ : Finset ℕ)))), q) = 9955 := by decide +kernel
  rw [show (8804 : ℕ) ^ 2 + 1 = 77510417 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_139 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 797 := by
  refine ⟨5594, by decide, ?_⟩
  have hf : (31292837 : ℕ).primeFactors = (insert 73 (insert 401 (insert 1069 (∅ : Finset ℕ)))) := by
    rw [show (31292837 : ℕ) = ((73: ℕ) ^ 1 * ((401: ℕ) ^ 1 * ((1069: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 73) (e := 1) (n := ((401: ℕ) ^ 1 * ((1069: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 401) (e := 1) (n := ((1069: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1069) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 73 (insert 401 (insert 1069 (∅ : Finset ℕ)))), q) = 1543 := by decide +kernel
  rw [show (5594 : ℕ) ^ 2 + 1 = 31292837 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_140 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 809 := by
  refine ⟨97643, by decide, ?_⟩
  have hf : (9534155450 : ℕ).primeFactors = (insert 2 (insert 5 (insert 421 (insert 673 (∅ : Finset ℕ))))) := by
    rw [show (9534155450 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 2 * ((421: ℕ) ^ 1 * ((673: ℕ) ^ 2 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 2 * ((421: ℕ) ^ 1 * ((673: ℕ) ^ 2 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 2) (n := ((421: ℕ) ^ 1 * ((673: ℕ) ^ 2 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 421) (e := 1) (n := ((673: ℕ) ^ 2 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 673) (e := 2) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 421 (insert 673 (∅ : Finset ℕ))))), q) = 1101 := by decide +kernel
  rw [show (97643 : ℕ) ^ 2 + 1 = 9534155450 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_141 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 811 := by
  refine ⟨504, by decide, ?_⟩
  have hf : (254017 : ℕ).primeFactors = (insert 389 (insert 653 (∅ : Finset ℕ))) := by
    rw [show (254017 : ℕ) = ((389: ℕ) ^ 1 * ((653: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 389) (e := 1) (n := ((653: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 653) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 389 (insert 653 (∅ : Finset ℕ))), q) = 1042 := by decide +kernel
  rw [show (504 : ℕ) ^ 2 + 1 = 254017 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_142 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 821 := by
  refine ⟨17744, by decide, ?_⟩
  have hf : (314849537 : ℕ).primeFactors = (insert 17 (insert 41 (insert 197 (insert 2293 (∅ : Finset ℕ))))) := by
    rw [show (314849537 : ℕ) = ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((2293: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((41: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((2293: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((197: ℕ) ^ 1 * ((2293: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 197) (e := 1) (n := ((2293: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2293) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 17 (insert 41 (insert 197 (insert 2293 (∅ : Finset ℕ))))), q) = 2548 := by decide +kernel
  rw [show (17744 : ℕ) ^ 2 + 1 = 314849537 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_143 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 823 := by
  refine ⟨82923, by decide, ?_⟩
  have hf : (6876223930 : ℕ).primeFactors = (insert 2 (insert 5 (insert 29 (insert 37 (insert 197 (insert 3253 (∅ : Finset ℕ))))))) := by
    rw [show (6876223930 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((3253: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((3253: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((3253: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((37: ℕ) ^ 1 * ((197: ℕ) ^ 1 * ((3253: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((197: ℕ) ^ 1 * ((3253: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 197) (e := 1) (n := ((3253: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3253) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 29 (insert 37 (insert 197 (insert 3253 (∅ : Finset ℕ))))))), q) = 3523 := by decide +kernel
  rw [show (82923 : ℕ) ^ 2 + 1 = 6876223930 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_144 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 827 := by
  refine ⟨8799, by decide, ?_⟩
  have hf : (77422402 : ℕ).primeFactors = (insert 2 (insert 29 (insert 113 (insert 11813 (∅ : Finset ℕ))))) := by
    rw [show (77422402 : ℕ) = ((2: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((11813: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((29: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((11813: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((113: ℕ) ^ 1 * ((11813: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((11813: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 11813) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 29 (insert 113 (insert 11813 (∅ : Finset ℕ))))), q) = 11957 := by decide +kernel
  rw [show (8799 : ℕ) ^ 2 + 1 = 77422402 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_145 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 829 := by
  refine ⟨4942, by decide, ?_⟩
  have hf : (24423365 : ℕ).primeFactors = (insert 5 (insert 29 (insert 389 (insert 433 (∅ : Finset ℕ))))) := by
    rw [show (24423365 : ℕ) = ((5: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((29: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((389: ℕ) ^ 1 * ((433: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 389) (e := 1) (n := ((433: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 433) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 29 (insert 389 (insert 433 (∅ : Finset ℕ))))), q) = 856 := by decide +kernel
  rw [show (4942 : ℕ) ^ 2 + 1 = 24423365 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_146 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 839 := by
  refine ⟨4088, by decide, ?_⟩
  have hf : (16711745 : ℕ).primeFactors = (insert 5 (insert 677 (insert 4937 (∅ : Finset ℕ)))) := by
    rw [show (16711745 : ℕ) = ((5: ℕ) ^ 1 * ((677: ℕ) ^ 1 * ((4937: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((677: ℕ) ^ 1 * ((4937: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 677) (e := 1) (n := ((4937: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4937) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 677 (insert 4937 (∅ : Finset ℕ)))), q) = 5619 := by decide +kernel
  rw [show (4088 : ℕ) ^ 2 + 1 = 16711745 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_147 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 853 := by
  refine ⟨14938, by decide, ?_⟩
  have hf : (223143845 : ℕ).primeFactors = (insert 5 (insert 73 (insert 101 (insert 6053 (∅ : Finset ℕ))))) := by
    rw [show (223143845 : ℕ) = ((5: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((6053: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((73: ℕ) ^ 1 * ((101: ℕ) ^ 1 * ((6053: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((101: ℕ) ^ 1 * ((6053: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 101) (e := 1) (n := ((6053: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 6053) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 73 (insert 101 (insert 6053 (∅ : Finset ℕ))))), q) = 6232 := by decide +kernel
  rw [show (14938 : ℕ) ^ 2 + 1 = 223143845 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_148 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 857 := by
  refine ⟨220, by decide, ?_⟩
  have hf : (48401 : ℕ).primeFactors = (insert 29 (insert 1669 (∅ : Finset ℕ))) := by
    rw [show (48401 : ℕ) = ((29: ℕ) ^ 1 * ((1669: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 29) (e := 1) (n := ((1669: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1669) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 29 (insert 1669 (∅ : Finset ℕ))), q) = 1698 := by decide +kernel
  rw [show (220 : ℕ) ^ 2 + 1 = 48401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_149 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 859 := by
  refine ⟨105303, by decide, ?_⟩
  have hf : (11088721810 : ℕ).primeFactors = (insert 2 (insert 5 (insert 1733 (insert 639857 (∅ : Finset ℕ))))) := by
    rw [show (11088721810 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * ((639857: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((1733: ℕ) ^ 1 * ((639857: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((1733: ℕ) ^ 1 * ((639857: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1733) (e := 1) (n := ((639857: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 639857) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 1733 (insert 639857 (∅ : Finset ℕ))))), q) = 641597 := by decide +kernel
  rw [show (105303 : ℕ) ^ 2 + 1 = 11088721810 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_150 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 863 := by
  refine ⟨17347, by decide, ?_⟩
  have hf : (300918410 : ℕ).primeFactors = (insert 2 (insert 5 (insert 13 (insert 37 (insert 73 (insert 857 (∅ : Finset ℕ))))))) := by
    rw [show (300918410 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((857: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((857: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((857: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((37: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((857: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((73: ℕ) ^ 1 * ((857: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((857: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 857) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 13 (insert 37 (insert 73 (insert 857 (∅ : Finset ℕ))))))), q) = 987 := by decide +kernel
  rw [show (17347 : ℕ) ^ 2 + 1 = 300918410 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_151 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 877 := by
  refine ⟨1152, by decide, ?_⟩
  have hf : (1327105 : ℕ).primeFactors = (insert 5 (insert 13 (insert 17 (insert 1201 (∅ : Finset ℕ))))) := by
    rw [show (1327105 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((17: ℕ) ^ 1 * ((1201: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((1201: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1201) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 17 (insert 1201 (∅ : Finset ℕ))))), q) = 1236 := by decide +kernel
  rw [show (1152 : ℕ) ^ 2 + 1 = 1327105 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_152 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 881 := by
  refine ⟨140, by decide, ?_⟩
  have hf : (19601 : ℕ).primeFactors = (insert 17 (insert 1153 (∅ : Finset ℕ))) := by
    rw [show (19601 : ℕ) = ((17: ℕ) ^ 1 * ((1153: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((1153: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1153) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 17 (insert 1153 (∅ : Finset ℕ))), q) = 1170 := by decide +kernel
  rw [show (140 : ℕ) ^ 2 + 1 = 19601 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_153 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 883 := by
  refine ⟨2319, by decide, ?_⟩
  have hf : (5377762 : ℕ).primeFactors = (insert 2 (insert 13 (insert 397 (insert 521 (∅ : Finset ℕ))))) := by
    rw [show (5377762 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((397: ℕ) ^ 1 * ((521: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((397: ℕ) ^ 1 * ((521: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((397: ℕ) ^ 1 * ((521: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 397) (e := 1) (n := ((521: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 521) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 397 (insert 521 (∅ : Finset ℕ))))), q) = 933 := by decide +kernel
  rw [show (2319 : ℕ) ^ 2 + 1 = 5377762 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_154 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 887 := by
  refine ⟨32461, by decide, ?_⟩
  have hf : (1053716522 : ℕ).primeFactors = (insert 2 (insert 401 (insert 1013 (insert 1297 (∅ : Finset ℕ))))) := by
    rw [show (1053716522 : ℕ) = ((2: ℕ) ^ 1 * ((401: ℕ) ^ 1 * ((1013: ℕ) ^ 1 * ((1297: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((401: ℕ) ^ 1 * ((1013: ℕ) ^ 1 * ((1297: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 401) (e := 1) (n := ((1013: ℕ) ^ 1 * ((1297: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1013) (e := 1) (n := ((1297: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1297) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 401 (insert 1013 (insert 1297 (∅ : Finset ℕ))))), q) = 2713 := by decide +kernel
  rw [show (32461 : ℕ) ^ 2 + 1 = 1053716522 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_155 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 907 := by
  refine ⟨11709, by decide, ?_⟩
  have hf : (137100682 : ℕ).primeFactors = (insert 2 (insert 17 (insert 1297 (insert 3109 (∅ : Finset ℕ))))) := by
    rw [show (137100682 : ℕ) = ((2: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((1297: ℕ) ^ 1 * ((3109: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((17: ℕ) ^ 1 * ((1297: ℕ) ^ 1 * ((3109: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((1297: ℕ) ^ 1 * ((3109: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1297) (e := 1) (n := ((3109: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3109) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 17 (insert 1297 (insert 3109 (∅ : Finset ℕ))))), q) = 4425 := by decide +kernel
  rw [show (11709 : ℕ) ^ 2 + 1 = 137100682 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_156 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 911 := by
  refine ⟨1846, by decide, ?_⟩
  have hf : (3407717 : ℕ).primeFactors = (insert 733 (insert 4649 (∅ : Finset ℕ))) := by
    rw [show (3407717 : ℕ) = ((733: ℕ) ^ 1 * ((4649: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 733) (e := 1) (n := ((4649: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4649) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 733 (insert 4649 (∅ : Finset ℕ))), q) = 5382 := by decide +kernel
  rw [show (1846 : ℕ) ^ 2 + 1 = 3407717 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_157 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 919 := by
  refine ⟨4751, by decide, ?_⟩
  have hf : (22572002 : ℕ).primeFactors = (insert 2 (insert 89 (insert 173 (insert 733 (∅ : Finset ℕ))))) := by
    rw [show (22572002 : ℕ) = ((2: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((89: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 89) (e := 1) (n := ((173: ℕ) ^ 1 * ((733: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((733: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 733) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 89 (insert 173 (insert 733 (∅ : Finset ℕ))))), q) = 997 := by decide +kernel
  rw [show (4751 : ℕ) ^ 2 + 1 = 22572002 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_158 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 929 := by
  refine ⟨884, by decide, ?_⟩
  have hf : (781457 : ℕ).primeFactors = (insert 193 (insert 4049 (∅ : Finset ℕ))) := by
    rw [show (781457 : ℕ) = ((193: ℕ) ^ 1 * ((4049: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 193) (e := 1) (n := ((4049: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4049) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 193 (insert 4049 (∅ : Finset ℕ))), q) = 4242 := by decide +kernel
  rw [show (884 : ℕ) ^ 2 + 1 = 781457 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_159 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 937 := by
  refine ⟨366, by decide, ?_⟩
  have hf : (133957 : ℕ).primeFactors = (insert 97 (insert 1381 (∅ : Finset ℕ))) := by
    rw [show (133957 : ℕ) = ((97: ℕ) ^ 1 * ((1381: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 97) (e := 1) (n := ((1381: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1381) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 97 (insert 1381 (∅ : Finset ℕ))), q) = 1478 := by decide +kernel
  rw [show (366 : ℕ) ^ 2 + 1 = 133957 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_160 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 941 := by
  refine ⟨290, by decide, ?_⟩
  have hf : (84101 : ℕ).primeFactors = (insert 37 (insert 2273 (∅ : Finset ℕ))) := by
    rw [show (84101 : ℕ) = ((37: ℕ) ^ 1 * ((2273: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 37) (e := 1) (n := ((2273: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2273) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 37 (insert 2273 (∅ : Finset ℕ))), q) = 2310 := by decide +kernel
  rw [show (290 : ℕ) ^ 2 + 1 = 84101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_161 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 947 := by
  refine ⟨1914, by decide, ?_⟩
  have hf : (3663397 : ℕ).primeFactors = (insert 281 (insert 13037 (∅ : Finset ℕ))) := by
    rw [show (3663397 : ℕ) = ((281: ℕ) ^ 1 * ((13037: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 281) (e := 1) (n := ((13037: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13037) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 281 (insert 13037 (∅ : Finset ℕ))), q) = 13318 := by decide +kernel
  rw [show (1914 : ℕ) ^ 2 + 1 = 3663397 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_162 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 953 := by
  refine ⟨8372, by decide, ?_⟩
  have hf : (70090385 : ℕ).primeFactors = (insert 5 (insert 941 (insert 14897 (∅ : Finset ℕ)))) := by
    rw [show (70090385 : ℕ) = ((5: ℕ) ^ 1 * ((941: ℕ) ^ 1 * ((14897: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((941: ℕ) ^ 1 * ((14897: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 941) (e := 1) (n := ((14897: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 14897) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 941 (insert 14897 (∅ : Finset ℕ)))), q) = 15843 := by decide +kernel
  rw [show (8372 : ℕ) ^ 2 + 1 = 70090385 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_163 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 967 := by
  refine ⟨31233, by decide, ?_⟩
  have hf : (975500290 : ℕ).primeFactors = (insert 2 (insert 5 (insert 17 (insert 41 (insert 173 (insert 809 (∅ : Finset ℕ))))))) := by
    rw [show (975500290 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 1 * ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 1) (n := ((17: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((41: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((173: ℕ) ^ 1 * ((809: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((809: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 809) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 17 (insert 41 (insert 173 (insert 809 (∅ : Finset ℕ))))))), q) = 1047 := by decide +kernel
  rw [show (31233 : ℕ) ^ 2 + 1 = 975500290 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_164 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 971 := by
  refine ⟨16214, by decide, ?_⟩
  have hf : (262893797 : ℕ).primeFactors = (insert 17 (insert 397 (insert 38953 (∅ : Finset ℕ)))) := by
    rw [show (262893797 : ℕ) = ((17: ℕ) ^ 1 * ((397: ℕ) ^ 1 * ((38953: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((397: ℕ) ^ 1 * ((38953: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 397) (e := 1) (n := ((38953: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 38953) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 17 (insert 397 (insert 38953 (∅ : Finset ℕ)))), q) = 39367 := by decide +kernel
  rw [show (16214 : ℕ) ^ 2 + 1 = 262893797 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_165 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 977 := by
  refine ⟨372, by decide, ?_⟩
  have hf : (138385 : ℕ).primeFactors = (insert 5 (insert 13 (insert 2129 (∅ : Finset ℕ)))) := by
    rw [show (138385 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((2129: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((2129: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((2129: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2129) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 2129 (∅ : Finset ℕ)))), q) = 2147 := by decide +kernel
  rw [show (372 : ℕ) ^ 2 + 1 = 138385 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_166 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 983 := by
  refine ⟨640, by decide, ?_⟩
  have hf : (409601 : ℕ).primeFactors = (insert 149 (insert 2749 (∅ : Finset ℕ))) := by
    rw [show (409601 : ℕ) = ((149: ℕ) ^ 1 * ((2749: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 149) (e := 1) (n := ((2749: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2749) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 149 (insert 2749 (∅ : Finset ℕ))), q) = 2898 := by decide +kernel
  rw [show (640 : ℕ) ^ 2 + 1 = 409601 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_167 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 991 := by
  refine ⟨6616, by decide, ?_⟩
  have hf : (43771457 : ℕ).primeFactors = (insert 73 (insert 109 (insert 5501 (∅ : Finset ℕ)))) := by
    rw [show (43771457 : ℕ) = ((73: ℕ) ^ 1 * ((109: ℕ) ^ 1 * ((5501: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 73) (e := 1) (n := ((109: ℕ) ^ 1 * ((5501: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 109) (e := 1) (n := ((5501: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5501) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 73 (insert 109 (insert 5501 (∅ : Finset ℕ)))), q) = 5683 := by decide +kernel
  rw [show (6616 : ℕ) ^ 2 + 1 = 43771457 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_168 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 997 := by
  refine ⟨5408, by decide, ?_⟩
  have hf : (29246465 : ℕ).primeFactors = (insert 5 (insert 37 (insert 149 (insert 1061 (∅ : Finset ℕ))))) := by
    rw [show (29246465 : ℕ) = ((5: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((149: ℕ) ^ 1 * ((1061: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((37: ℕ) ^ 1 * ((149: ℕ) ^ 1 * ((1061: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((149: ℕ) ^ 1 * ((1061: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 149) (e := 1) (n := ((1061: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1061) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 37 (insert 149 (insert 1061 (∅ : Finset ℕ))))), q) = 1252 := by decide +kernel
  rw [show (5408 : ℕ) ^ 2 + 1 = 29246465 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_169 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1009 := by
  refine ⟨168, by decide, ?_⟩
  have hf : (28225 : ℕ).primeFactors = (insert 5 (insert 1129 (∅ : Finset ℕ))) := by
    rw [show (28225 : ℕ) = ((5: ℕ) ^ 2 * ((1129: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((1129: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1129) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 5 (insert 1129 (∅ : Finset ℕ))), q) = 1134 := by decide +kernel
  rw [show (168 : ℕ) ^ 2 + 1 = 28225 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_170 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1013 := by
  refine ⟨31406, by decide, ?_⟩
  have hf : (986336837 : ℕ).primeFactors = (insert 53 (insert 97 (insert 173 (insert 1109 (∅ : Finset ℕ))))) := by
    rw [show (986336837 : ℕ) = ((53: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((1109: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 53) (e := 1) (n := ((97: ℕ) ^ 1 * ((173: ℕ) ^ 1 * ((1109: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((173: ℕ) ^ 1 * ((1109: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((1109: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1109) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 53 (insert 97 (insert 173 (insert 1109 (∅ : Finset ℕ))))), q) = 1432 := by decide +kernel
  rw [show (31406 : ℕ) ^ 2 + 1 = 986336837 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_171 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1019 := by
  refine ⟨836, by decide, ?_⟩
  have hf : (698897 : ℕ).primeFactors = (insert 701 (insert 997 (∅ : Finset ℕ))) := by
    rw [show (698897 : ℕ) = ((701: ℕ) ^ 1 * ((997: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 701) (e := 1) (n := ((997: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 997) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 701 (insert 997 (∅ : Finset ℕ))), q) = 1698 := by decide +kernel
  rw [show (836 : ℕ) ^ 2 + 1 = 698897 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_172 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1021 := by
  refine ⟨7895, by decide, ?_⟩
  have hf : (62331026 : ℕ).primeFactors = (insert 2 (insert 113 (insert 389 (insert 709 (∅ : Finset ℕ))))) := by
    rw [show (62331026 : ℕ) = ((2: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((709: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((113: ℕ) ^ 1 * ((389: ℕ) ^ 1 * ((709: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((389: ℕ) ^ 1 * ((709: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 389) (e := 1) (n := ((709: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 709) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 113 (insert 389 (insert 709 (∅ : Finset ℕ))))), q) = 1213 := by decide +kernel
  rw [show (7895 : ℕ) ^ 2 + 1 = 62331026 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_173 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1031 := by
  refine ⟨1834, by decide, ?_⟩
  have hf : (3363557 : ℕ).primeFactors = (insert 1249 (insert 2693 (∅ : Finset ℕ))) := by
    rw [show (3363557 : ℕ) = ((1249: ℕ) ^ 1 * ((2693: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 1249) (e := 1) (n := ((2693: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2693) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 1249 (insert 2693 (∅ : Finset ℕ))), q) = 3942 := by decide +kernel
  rw [show (1834 : ℕ) ^ 2 + 1 = 3363557 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_174 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1033 := by
  refine ⟨6856, by decide, ?_⟩
  have hf : (47004737 : ℕ).primeFactors = (insert 13 (insert 29 (insert 41 (insert 3041 (∅ : Finset ℕ))))) := by
    rw [show (47004737 : ℕ) = ((13: ℕ) ^ 1 * ((29: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((3041: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 13) (e := 1) (n := ((29: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((3041: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 29) (e := 1) (n := ((41: ℕ) ^ 1 * ((3041: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((3041: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3041) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 13 (insert 29 (insert 41 (insert 3041 (∅ : Finset ℕ))))), q) = 3124 := by decide +kernel
  rw [show (6856 : ℕ) ^ 2 + 1 = 47004737 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_175 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1039 := by
  refine ⟨546, by decide, ?_⟩
  have hf : (298117 : ℕ).primeFactors = (insert 241 (insert 1237 (∅ : Finset ℕ))) := by
    rw [show (298117 : ℕ) = ((241: ℕ) ^ 1 * ((1237: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 241) (e := 1) (n := ((1237: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1237) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 241 (insert 1237 (∅ : Finset ℕ))), q) = 1478 := by decide +kernel
  rw [show (546 : ℕ) ^ 2 + 1 = 298117 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_176 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1049 := by
  refine ⟨15692, by decide, ?_⟩
  have hf : (246238865 : ℕ).primeFactors = (insert 5 (insert 97 (insert 113 (insert 4493 (∅ : Finset ℕ))))) := by
    rw [show (246238865 : ℕ) = ((5: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((4493: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((97: ℕ) ^ 1 * ((113: ℕ) ^ 1 * ((4493: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((113: ℕ) ^ 1 * ((4493: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 113) (e := 1) (n := ((4493: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4493) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 97 (insert 113 (insert 4493 (∅ : Finset ℕ))))), q) = 4708 := by decide +kernel
  rw [show (15692 : ℕ) ^ 2 + 1 = 246238865 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_177 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1051 := by
  refine ⟨27294, by decide, ?_⟩
  have hf : (744962437 : ℕ).primeFactors = (insert 193 (insert 1613 (insert 2393 (∅ : Finset ℕ)))) := by
    rw [show (744962437 : ℕ) = ((193: ℕ) ^ 1 * ((1613: ℕ) ^ 1 * ((2393: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 193) (e := 1) (n := ((1613: ℕ) ^ 1 * ((2393: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1613) (e := 1) (n := ((2393: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2393) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 193 (insert 1613 (insert 2393 (∅ : Finset ℕ)))), q) = 4199 := by decide +kernel
  rw [show (27294 : ℕ) ^ 2 + 1 = 744962437 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_178 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1061 := by
  refine ⟨8557, by decide, ?_⟩
  have hf : (73222250 : ℕ).primeFactors = (insert 2 (insert 5 (insert 173 (insert 1693 (∅ : Finset ℕ))))) := by
    rw [show (73222250 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 3 * ((173: ℕ) ^ 1 * ((1693: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 3 * ((173: ℕ) ^ 1 * ((1693: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 3) (n := ((173: ℕ) ^ 1 * ((1693: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 173) (e := 1) (n := ((1693: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1693) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 173 (insert 1693 (∅ : Finset ℕ))))), q) = 1873 := by decide +kernel
  rw [show (8557 : ℕ) ^ 2 + 1 = 73222250 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_179 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1063 := by
  refine ⟨126435, by decide, ?_⟩
  have hf : (15985809226 : ℕ).primeFactors = (insert 2 (insert 37 (insert 41 (insert 53 (insert 89 (insert 1117 (∅ : Finset ℕ))))))) := by
    rw [show (15985809226 : ℕ) = ((2: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ))))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((37: ℕ) ^ 1 * ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ))))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((41: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ)))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 41) (e := 1) (n := ((53: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((89: ℕ) ^ 1 * ((1117: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 89) (e := 1) (n := ((1117: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1117) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))))
  have hs : (∑ q ∈ (insert 2 (insert 37 (insert 41 (insert 53 (insert 89 (insert 1117 (∅ : Finset ℕ))))))), q) = 1339 := by decide +kernel
  rw [show (126435 : ℕ) ^ 2 + 1 = 15985809226 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_180 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1069 := by
  refine ⟨390, by decide, ?_⟩
  have hf : (152101 : ℕ).primeFactors = (insert 89 (insert 1709 (∅ : Finset ℕ))) := by
    rw [show (152101 : ℕ) = ((89: ℕ) ^ 1 * ((1709: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 89) (e := 1) (n := ((1709: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1709) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 89 (insert 1709 (∅ : Finset ℕ))), q) = 1798 := by decide +kernel
  rw [show (390 : ℕ) ^ 2 + 1 = 152101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_181 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1087 := by
  refine ⟨10725, by decide, ?_⟩
  have hf : (115025626 : ℕ).primeFactors = (insert 2 (insert 61 (insert 569 (insert 1657 (∅ : Finset ℕ))))) := by
    rw [show (115025626 : ℕ) = ((2: ℕ) ^ 1 * ((61: ℕ) ^ 1 * ((569: ℕ) ^ 1 * ((1657: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((61: ℕ) ^ 1 * ((569: ℕ) ^ 1 * ((1657: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 61) (e := 1) (n := ((569: ℕ) ^ 1 * ((1657: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 569) (e := 1) (n := ((1657: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1657) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 61 (insert 569 (insert 1657 (∅ : Finset ℕ))))), q) = 2289 := by decide +kernel
  rw [show (10725 : ℕ) ^ 2 + 1 = 115025626 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_182 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1091 := by
  refine ⟨21800, by decide, ?_⟩
  have hf : (475240001 : ℕ).primeFactors = (insert 73 (insert 829 (insert 7853 (∅ : Finset ℕ)))) := by
    rw [show (475240001 : ℕ) = ((73: ℕ) ^ 1 * ((829: ℕ) ^ 1 * ((7853: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 73) (e := 1) (n := ((829: ℕ) ^ 1 * ((7853: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 829) (e := 1) (n := ((7853: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 7853) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 73 (insert 829 (insert 7853 (∅ : Finset ℕ)))), q) = 8755 := by decide +kernel
  rw [show (21800 : ℕ) ^ 2 + 1 = 475240001 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_183 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1093 := by
  refine ⟨37130, by decide, ?_⟩
  have hf : (1378636901 : ℕ).primeFactors = (insert 53 (insert 73 (insert 349 (insert 1021 (∅ : Finset ℕ))))) := by
    rw [show (1378636901 : ℕ) = ((53: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((349: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 53) (e := 1) (n := ((73: ℕ) ^ 1 * ((349: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((349: ℕ) ^ 1 * ((1021: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 349) (e := 1) (n := ((1021: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1021) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 53 (insert 73 (insert 349 (insert 1021 (∅ : Finset ℕ))))), q) = 1496 := by decide +kernel
  rw [show (37130 : ℕ) ^ 2 + 1 = 1378636901 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_184 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1097 := by
  refine ⟨22118, by decide, ?_⟩
  have hf : (489205925 : ℕ).primeFactors = (insert 5 (insert 13 (insert 257 (insert 5857 (∅ : Finset ℕ))))) := by
    rw [show (489205925 : ℕ) = ((5: ℕ) ^ 2 * ((13: ℕ) ^ 1 * ((257: ℕ) ^ 1 * ((5857: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 2) (n := ((13: ℕ) ^ 1 * ((257: ℕ) ^ 1 * ((5857: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((257: ℕ) ^ 1 * ((5857: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 257) (e := 1) (n := ((5857: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5857) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 257 (insert 5857 (∅ : Finset ℕ))))), q) = 6132 := by decide +kernel
  rw [show (22118 : ℕ) ^ 2 + 1 = 489205925 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_185 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1103 := by
  refine ⟨790, by decide, ?_⟩
  have hf : (624101 : ℕ).primeFactors = (insert 281 (insert 2221 (∅ : Finset ℕ))) := by
    rw [show (624101 : ℕ) = ((281: ℕ) ^ 1 * ((2221: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 281) (e := 1) (n := ((2221: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2221) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 281 (insert 2221 (∅ : Finset ℕ))), q) = 2502 := by decide +kernel
  rw [show (790 : ℕ) ^ 2 + 1 = 624101 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_186 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1109 := by
  refine ⟨32432, by decide, ?_⟩
  have hf : (1051834625 : ℕ).primeFactors = (insert 5 (insert 17 (insert 137 (insert 3613 (∅ : Finset ℕ))))) := by
    rw [show (1051834625 : ℕ) = ((5: ℕ) ^ 3 * ((17: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((3613: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 3) (n := ((17: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((3613: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 17) (e := 1) (n := ((137: ℕ) ^ 1 * ((3613: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 137) (e := 1) (n := ((3613: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3613) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 17 (insert 137 (insert 3613 (∅ : Finset ℕ))))), q) = 3772 := by decide +kernel
  rw [show (32432 : ℕ) ^ 2 + 1 = 1051834625 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_187 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1117 := by
  refine ⟨4969, by decide, ?_⟩
  have hf : (24690962 : ℕ).primeFactors = (insert 2 (insert 97 (insert 137 (insert 929 (∅ : Finset ℕ))))) := by
    rw [show (24690962 : ℕ) = ((2: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((929: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((97: ℕ) ^ 1 * ((137: ℕ) ^ 1 * ((929: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((137: ℕ) ^ 1 * ((929: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 137) (e := 1) (n := ((929: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 929) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 97 (insert 137 (insert 929 (∅ : Finset ℕ))))), q) = 1165 := by decide +kernel
  rw [show (4969 : ℕ) ^ 2 + 1 = 24690962 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_188 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1123 := by
  refine ⟨15771, by decide, ?_⟩
  have hf : (248724442 : ℕ).primeFactors = (insert 2 (insert 53 (insert 1373 (insert 1709 (∅ : Finset ℕ))))) := by
    rw [show (248724442 : ℕ) = ((2: ℕ) ^ 1 * ((53: ℕ) ^ 1 * ((1373: ℕ) ^ 1 * ((1709: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((53: ℕ) ^ 1 * ((1373: ℕ) ^ 1 * ((1709: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 53) (e := 1) (n := ((1373: ℕ) ^ 1 * ((1709: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1373) (e := 1) (n := ((1709: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1709) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 53 (insert 1373 (insert 1709 (∅ : Finset ℕ))))), q) = 3137 := by decide +kernel
  rw [show (15771 : ℕ) ^ 2 + 1 = 248724442 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_189 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1129 := by
  refine ⟨10648, by decide, ?_⟩
  have hf : (113379905 : ℕ).primeFactors = (insert 5 (insert 97 (insert 157 (insert 1489 (∅ : Finset ℕ))))) := by
    rw [show (113379905 : ℕ) = ((5: ℕ) ^ 1 * ((97: ℕ) ^ 1 * ((157: ℕ) ^ 1 * ((1489: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((97: ℕ) ^ 1 * ((157: ℕ) ^ 1 * ((1489: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 97) (e := 1) (n := ((157: ℕ) ^ 1 * ((1489: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 157) (e := 1) (n := ((1489: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1489) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 97 (insert 157 (insert 1489 (∅ : Finset ℕ))))), q) = 1748 := by decide +kernel
  rw [show (10648 : ℕ) ^ 2 + 1 = 113379905 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_190 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1151 := by
  refine ⟨1480, by decide, ?_⟩
  have hf : (2190401 : ℕ).primeFactors = (insert 457 (insert 4793 (∅ : Finset ℕ))) := by
    rw [show (2190401 : ℕ) = ((457: ℕ) ^ 1 * ((4793: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 457) (e := 1) (n := ((4793: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 4793) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 457 (insert 4793 (∅ : Finset ℕ))), q) = 5250 := by decide +kernel
  rw [show (1480 : ℕ) ^ 2 + 1 = 2190401 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_191 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1153 := by
  refine ⟨17307, by decide, ?_⟩
  have hf : (299532250 : ℕ).primeFactors = (insert 2 (insert 5 (insert 809 (insert 1481 (∅ : Finset ℕ))))) := by
    rw [show (299532250 : ℕ) = ((2: ℕ) ^ 1 * ((5: ℕ) ^ 3 * ((809: ℕ) ^ 1 * ((1481: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((5: ℕ) ^ 3 * ((809: ℕ) ^ 1 * ((1481: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 5) (e := 3) (n := ((809: ℕ) ^ 1 * ((1481: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 809) (e := 1) (n := ((1481: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1481) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 5 (insert 809 (insert 1481 (∅ : Finset ℕ))))), q) = 2297 := by decide +kernel
  rw [show (17307 : ℕ) ^ 2 + 1 = 299532250 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_192 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1163 := by
  refine ⟨3584, by decide, ?_⟩
  have hf : (12845057 : ℕ).primeFactors = (insert 29 (insert 233 (insert 1901 (∅ : Finset ℕ)))) := by
    rw [show (12845057 : ℕ) = ((29: ℕ) ^ 1 * ((233: ℕ) ^ 1 * ((1901: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 29) (e := 1) (n := ((233: ℕ) ^ 1 * ((1901: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 233) (e := 1) (n := ((1901: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1901) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 29 (insert 233 (insert 1901 (∅ : Finset ℕ)))), q) = 2163 := by decide +kernel
  rw [show (3584 : ℕ) ^ 2 + 1 = 12845057 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_193 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1171 := by
  refine ⟨3541, by decide, ?_⟩
  have hf : (12538682 : ℕ).primeFactors = (insert 2 (insert 13 (insert 277 (insert 1741 (∅ : Finset ℕ))))) := by
    rw [show (12538682 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((277: ℕ) ^ 1 * ((1741: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((277: ℕ) ^ 1 * ((1741: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((277: ℕ) ^ 1 * ((1741: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 277) (e := 1) (n := ((1741: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1741) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 277 (insert 1741 (∅ : Finset ℕ))))), q) = 2033 := by decide +kernel
  rw [show (3541 : ℕ) ^ 2 + 1 = 12538682 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_194 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1181 := by
  refine ⟨550, by decide, ?_⟩
  have hf : (302501 : ℕ).primeFactors = (insert 113 (insert 2677 (∅ : Finset ℕ))) := by
    rw [show (302501 : ℕ) = ((113: ℕ) ^ 1 * ((2677: ℕ) ^ 1 * (1 : ℕ))) by norm_num]
    exact (factorCons (p := 113) (e := 1) (n := ((2677: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2677) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))
  have hs : (∑ q ∈ (insert 113 (insert 2677 (∅ : Finset ℕ))), q) = 2790 := by decide +kernel
  rw [show (550 : ℕ) ^ 2 + 1 = 302501 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_195 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1187 := by
  refine ⟨5581, by decide, ?_⟩
  have hf : (31147562 : ℕ).primeFactors = (insert 2 (insert 37 (insert 337 (insert 1249 (∅ : Finset ℕ))))) := by
    rw [show (31147562 : ℕ) = ((2: ℕ) ^ 1 * ((37: ℕ) ^ 1 * ((337: ℕ) ^ 1 * ((1249: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((37: ℕ) ^ 1 * ((337: ℕ) ^ 1 * ((1249: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 37) (e := 1) (n := ((337: ℕ) ^ 1 * ((1249: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 337) (e := 1) (n := ((1249: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 1249) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 37 (insert 337 (insert 1249 (∅ : Finset ℕ))))), q) = 1625 := by decide +kernel
  rw [show (5581 : ℕ) ^ 2 + 1 = 31147562 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_196 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1193 := by
  refine ⟨2725, by decide, ?_⟩
  have hf : (7425626 : ℕ).primeFactors = (insert 2 (insert 13 (insert 89 (insert 3209 (∅ : Finset ℕ))))) := by
    rw [show (7425626 : ℕ) = ((2: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((3209: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 2) (e := 1) (n := ((13: ℕ) ^ 1 * ((89: ℕ) ^ 1 * ((3209: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((89: ℕ) ^ 1 * ((3209: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 89) (e := 1) (n := ((3209: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 3209) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 2 (insert 13 (insert 89 (insert 3209 (∅ : Finset ℕ))))), q) = 3313 := by decide +kernel
  rw [show (2725 : ℕ) ^ 2 + 1 = 7425626 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_197 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1201 := by
  refine ⟨6042, by decide, ?_⟩
  have hf : (36505765 : ℕ).primeFactors = (insert 5 (insert 821 (insert 8893 (∅ : Finset ℕ)))) := by
    rw [show (36505765 : ℕ) = ((5: ℕ) ^ 1 * ((821: ℕ) ^ 1 * ((8893: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((821: ℕ) ^ 1 * ((8893: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 821) (e := 1) (n := ((8893: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 8893) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 5 (insert 821 (insert 8893 (∅ : Finset ℕ)))), q) = 9719 := by decide +kernel
  rw [show (6042 : ℕ) ^ 2 + 1 = 36505765 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_198 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1213 := by
  refine ⟨3258, by decide, ?_⟩
  have hf : (10614565 : ℕ).primeFactors = (insert 5 (insert 13 (insert 73 (insert 2237 (∅ : Finset ℕ))))) := by
    rw [show (10614565 : ℕ) = ((5: ℕ) ^ 1 * ((13: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((2237: ℕ) ^ 1 * (1 : ℕ))))) by norm_num]
    exact (factorCons (p := 5) (e := 1) (n := ((13: ℕ) ^ 1 * ((73: ℕ) ^ 1 * ((2237: ℕ) ^ 1 * (1 : ℕ))))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 13) (e := 1) (n := ((73: ℕ) ^ 1 * ((2237: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 73) (e := 1) (n := ((2237: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2237) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅)))))
  have hs : (∑ q ∈ (insert 5 (insert 13 (insert 73 (insert 2237 (∅ : Finset ℕ))))), q) = 2328 := by decide +kernel
  rw [show (3258 : ℕ) ^ 2 + 1 = 10614565 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_199 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1217 := by
  refine ⟨8844, by decide, ?_⟩
  have hf : (78216337 : ℕ).primeFactors = (insert 17 (insert 2137 (insert 2153 (∅ : Finset ℕ)))) := by
    rw [show (78216337 : ℕ) = ((17: ℕ) ^ 1 * ((2137: ℕ) ^ 1 * ((2153: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 17) (e := 1) (n := ((2137: ℕ) ^ 1 * ((2153: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2137) (e := 1) (n := ((2153: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2153) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 17 (insert 2137 (insert 2153 (∅ : Finset ℕ)))), q) = 4307 := by decide +kernel
  rw [show (8844 : ℕ) ^ 2 + 1 = 78216337 by norm_num, hf, hs]

set_option maxRecDepth 8192 in
private theorem witness_200 : ∃ k : ℕ, 0 < k ∧
    (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = 1223 := by
  refine ⟨16546, by decide, ?_⟩
  have hf : (273770117 : ℕ).primeFactors = (insert 293 (insert 449 (insert 2081 (∅ : Finset ℕ)))) := by
    rw [show (273770117 : ℕ) = ((293: ℕ) ^ 1 * ((449: ℕ) ^ 1 * ((2081: ℕ) ^ 1 * (1 : ℕ)))) by norm_num]
    exact (factorCons (p := 293) (e := 1) (n := ((449: ℕ) ^ 1 * ((2081: ℕ) ^ 1 * (1 : ℕ)))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 449) (e := 1) (n := ((2081: ℕ) ^ 1 * (1 : ℕ))) (by norm_num) (by decide) (by norm_num) (factorCons (p := 2081) (e := 1) (n := (1 : ℕ)) (by norm_num) (by decide) (by norm_num) (by simp : (1 : ℕ).primeFactors = ∅))))
  have hs : (∑ q ∈ (insert 293 (insert 449 (insert 2081 (∅ : Finset ℕ)))), q) = 2823 := by decide +kernel
  rw [show (16546 : ℕ) ^ 2 + 1 = 273770117 by norm_num, hf, hs]

open OMA.S_oeis_a272175

private theorem primeRankStep {a b i : ℕ}
    (h : Nat.count Nat.Prime a = i)
    (hgap : Nat.count (fun t => Nat.Prime (a + t)) b = 1) :
    Nat.count Nat.Prime (a + b) = i + 1 := by
  rw [Nat.count_add, h, hgap]

private theorem countAt_1 : Nat.count Nat.Prime 2 = 0 := by decide +kernel

private theorem countAt_2 : Nat.count Nat.Prime 3 = 1 :=
  primeRankStep (a := 2) (b := 1) (i := 0) countAt_1 (by decide +kernel)

private theorem countAt_3 : Nat.count Nat.Prime 5 = 2 :=
  primeRankStep (a := 3) (b := 2) (i := 1) countAt_2 (by decide +kernel)

private theorem countAt_4 : Nat.count Nat.Prime 7 = 3 :=
  primeRankStep (a := 5) (b := 2) (i := 2) countAt_3 (by decide +kernel)

private theorem countAt_5 : Nat.count Nat.Prime 11 = 4 :=
  primeRankStep (a := 7) (b := 4) (i := 3) countAt_4 (by decide +kernel)

private theorem countAt_6 : Nat.count Nat.Prime 13 = 5 :=
  primeRankStep (a := 11) (b := 2) (i := 4) countAt_5 (by decide +kernel)

private theorem countAt_7 : Nat.count Nat.Prime 17 = 6 :=
  primeRankStep (a := 13) (b := 4) (i := 5) countAt_6 (by decide +kernel)

private theorem countAt_8 : Nat.count Nat.Prime 19 = 7 :=
  primeRankStep (a := 17) (b := 2) (i := 6) countAt_7 (by decide +kernel)

private theorem countAt_9 : Nat.count Nat.Prime 23 = 8 :=
  primeRankStep (a := 19) (b := 4) (i := 7) countAt_8 (by decide +kernel)

private theorem countAt_10 : Nat.count Nat.Prime 29 = 9 :=
  primeRankStep (a := 23) (b := 6) (i := 8) countAt_9 (by decide +kernel)

private theorem countAt_11 : Nat.count Nat.Prime 31 = 10 :=
  primeRankStep (a := 29) (b := 2) (i := 9) countAt_10 (by decide +kernel)

private theorem countAt_12 : Nat.count Nat.Prime 37 = 11 :=
  primeRankStep (a := 31) (b := 6) (i := 10) countAt_11 (by decide +kernel)

private theorem countAt_13 : Nat.count Nat.Prime 41 = 12 :=
  primeRankStep (a := 37) (b := 4) (i := 11) countAt_12 (by decide +kernel)

private theorem countAt_14 : Nat.count Nat.Prime 43 = 13 :=
  primeRankStep (a := 41) (b := 2) (i := 12) countAt_13 (by decide +kernel)

private theorem countAt_15 : Nat.count Nat.Prime 47 = 14 :=
  primeRankStep (a := 43) (b := 4) (i := 13) countAt_14 (by decide +kernel)

private theorem countAt_16 : Nat.count Nat.Prime 53 = 15 :=
  primeRankStep (a := 47) (b := 6) (i := 14) countAt_15 (by decide +kernel)

private theorem countAt_17 : Nat.count Nat.Prime 59 = 16 :=
  primeRankStep (a := 53) (b := 6) (i := 15) countAt_16 (by decide +kernel)

private theorem countAt_18 : Nat.count Nat.Prime 61 = 17 :=
  primeRankStep (a := 59) (b := 2) (i := 16) countAt_17 (by decide +kernel)

private theorem countAt_19 : Nat.count Nat.Prime 67 = 18 :=
  primeRankStep (a := 61) (b := 6) (i := 17) countAt_18 (by decide +kernel)

private theorem countAt_20 : Nat.count Nat.Prime 71 = 19 :=
  primeRankStep (a := 67) (b := 4) (i := 18) countAt_19 (by decide +kernel)

private theorem countAt_21 : Nat.count Nat.Prime 73 = 20 :=
  primeRankStep (a := 71) (b := 2) (i := 19) countAt_20 (by decide +kernel)

private theorem countAt_22 : Nat.count Nat.Prime 79 = 21 :=
  primeRankStep (a := 73) (b := 6) (i := 20) countAt_21 (by decide +kernel)

private theorem countAt_23 : Nat.count Nat.Prime 83 = 22 :=
  primeRankStep (a := 79) (b := 4) (i := 21) countAt_22 (by decide +kernel)

private theorem countAt_24 : Nat.count Nat.Prime 89 = 23 :=
  primeRankStep (a := 83) (b := 6) (i := 22) countAt_23 (by decide +kernel)

private theorem countAt_25 : Nat.count Nat.Prime 97 = 24 :=
  primeRankStep (a := 89) (b := 8) (i := 23) countAt_24 (by decide +kernel)

private theorem countAt_26 : Nat.count Nat.Prime 101 = 25 :=
  primeRankStep (a := 97) (b := 4) (i := 24) countAt_25 (by decide +kernel)

private theorem countAt_27 : Nat.count Nat.Prime 103 = 26 :=
  primeRankStep (a := 101) (b := 2) (i := 25) countAt_26 (by decide +kernel)

private theorem countAt_28 : Nat.count Nat.Prime 107 = 27 :=
  primeRankStep (a := 103) (b := 4) (i := 26) countAt_27 (by decide +kernel)

private theorem countAt_29 : Nat.count Nat.Prime 109 = 28 :=
  primeRankStep (a := 107) (b := 2) (i := 27) countAt_28 (by decide +kernel)

private theorem countAt_30 : Nat.count Nat.Prime 113 = 29 :=
  primeRankStep (a := 109) (b := 4) (i := 28) countAt_29 (by decide +kernel)

private theorem countAt_31 : Nat.count Nat.Prime 127 = 30 :=
  primeRankStep (a := 113) (b := 14) (i := 29) countAt_30 (by decide +kernel)

private theorem countAt_32 : Nat.count Nat.Prime 131 = 31 :=
  primeRankStep (a := 127) (b := 4) (i := 30) countAt_31 (by decide +kernel)

private theorem countAt_33 : Nat.count Nat.Prime 137 = 32 :=
  primeRankStep (a := 131) (b := 6) (i := 31) countAt_32 (by decide +kernel)

private theorem countAt_34 : Nat.count Nat.Prime 139 = 33 :=
  primeRankStep (a := 137) (b := 2) (i := 32) countAt_33 (by decide +kernel)

private theorem countAt_35 : Nat.count Nat.Prime 149 = 34 :=
  primeRankStep (a := 139) (b := 10) (i := 33) countAt_34 (by decide +kernel)

private theorem countAt_36 : Nat.count Nat.Prime 151 = 35 :=
  primeRankStep (a := 149) (b := 2) (i := 34) countAt_35 (by decide +kernel)

private theorem countAt_37 : Nat.count Nat.Prime 157 = 36 :=
  primeRankStep (a := 151) (b := 6) (i := 35) countAt_36 (by decide +kernel)

private theorem countAt_38 : Nat.count Nat.Prime 163 = 37 :=
  primeRankStep (a := 157) (b := 6) (i := 36) countAt_37 (by decide +kernel)

private theorem countAt_39 : Nat.count Nat.Prime 167 = 38 :=
  primeRankStep (a := 163) (b := 4) (i := 37) countAt_38 (by decide +kernel)

private theorem countAt_40 : Nat.count Nat.Prime 173 = 39 :=
  primeRankStep (a := 167) (b := 6) (i := 38) countAt_39 (by decide +kernel)

private theorem countAt_41 : Nat.count Nat.Prime 179 = 40 :=
  primeRankStep (a := 173) (b := 6) (i := 39) countAt_40 (by decide +kernel)

private theorem countAt_42 : Nat.count Nat.Prime 181 = 41 :=
  primeRankStep (a := 179) (b := 2) (i := 40) countAt_41 (by decide +kernel)

private theorem countAt_43 : Nat.count Nat.Prime 191 = 42 :=
  primeRankStep (a := 181) (b := 10) (i := 41) countAt_42 (by decide +kernel)

private theorem countAt_44 : Nat.count Nat.Prime 193 = 43 :=
  primeRankStep (a := 191) (b := 2) (i := 42) countAt_43 (by decide +kernel)

private theorem countAt_45 : Nat.count Nat.Prime 197 = 44 :=
  primeRankStep (a := 193) (b := 4) (i := 43) countAt_44 (by decide +kernel)

private theorem countAt_46 : Nat.count Nat.Prime 199 = 45 :=
  primeRankStep (a := 197) (b := 2) (i := 44) countAt_45 (by decide +kernel)

private theorem countAt_47 : Nat.count Nat.Prime 211 = 46 :=
  primeRankStep (a := 199) (b := 12) (i := 45) countAt_46 (by decide +kernel)

private theorem countAt_48 : Nat.count Nat.Prime 223 = 47 :=
  primeRankStep (a := 211) (b := 12) (i := 46) countAt_47 (by decide +kernel)

private theorem countAt_49 : Nat.count Nat.Prime 227 = 48 :=
  primeRankStep (a := 223) (b := 4) (i := 47) countAt_48 (by decide +kernel)

private theorem countAt_50 : Nat.count Nat.Prime 229 = 49 :=
  primeRankStep (a := 227) (b := 2) (i := 48) countAt_49 (by decide +kernel)

private theorem countAt_51 : Nat.count Nat.Prime 233 = 50 :=
  primeRankStep (a := 229) (b := 4) (i := 49) countAt_50 (by decide +kernel)

private theorem countAt_52 : Nat.count Nat.Prime 239 = 51 :=
  primeRankStep (a := 233) (b := 6) (i := 50) countAt_51 (by decide +kernel)

private theorem countAt_53 : Nat.count Nat.Prime 241 = 52 :=
  primeRankStep (a := 239) (b := 2) (i := 51) countAt_52 (by decide +kernel)

private theorem countAt_54 : Nat.count Nat.Prime 251 = 53 :=
  primeRankStep (a := 241) (b := 10) (i := 52) countAt_53 (by decide +kernel)

private theorem countAt_55 : Nat.count Nat.Prime 257 = 54 :=
  primeRankStep (a := 251) (b := 6) (i := 53) countAt_54 (by decide +kernel)

private theorem countAt_56 : Nat.count Nat.Prime 263 = 55 :=
  primeRankStep (a := 257) (b := 6) (i := 54) countAt_55 (by decide +kernel)

private theorem countAt_57 : Nat.count Nat.Prime 269 = 56 :=
  primeRankStep (a := 263) (b := 6) (i := 55) countAt_56 (by decide +kernel)

private theorem countAt_58 : Nat.count Nat.Prime 271 = 57 :=
  primeRankStep (a := 269) (b := 2) (i := 56) countAt_57 (by decide +kernel)

private theorem countAt_59 : Nat.count Nat.Prime 277 = 58 :=
  primeRankStep (a := 271) (b := 6) (i := 57) countAt_58 (by decide +kernel)

private theorem countAt_60 : Nat.count Nat.Prime 281 = 59 :=
  primeRankStep (a := 277) (b := 4) (i := 58) countAt_59 (by decide +kernel)

private theorem countAt_61 : Nat.count Nat.Prime 283 = 60 :=
  primeRankStep (a := 281) (b := 2) (i := 59) countAt_60 (by decide +kernel)

private theorem countAt_62 : Nat.count Nat.Prime 293 = 61 :=
  primeRankStep (a := 283) (b := 10) (i := 60) countAt_61 (by decide +kernel)

private theorem countAt_63 : Nat.count Nat.Prime 307 = 62 :=
  primeRankStep (a := 293) (b := 14) (i := 61) countAt_62 (by decide +kernel)

private theorem countAt_64 : Nat.count Nat.Prime 311 = 63 :=
  primeRankStep (a := 307) (b := 4) (i := 62) countAt_63 (by decide +kernel)

private theorem countAt_65 : Nat.count Nat.Prime 313 = 64 :=
  primeRankStep (a := 311) (b := 2) (i := 63) countAt_64 (by decide +kernel)

private theorem countAt_66 : Nat.count Nat.Prime 317 = 65 :=
  primeRankStep (a := 313) (b := 4) (i := 64) countAt_65 (by decide +kernel)

private theorem countAt_67 : Nat.count Nat.Prime 331 = 66 :=
  primeRankStep (a := 317) (b := 14) (i := 65) countAt_66 (by decide +kernel)

private theorem countAt_68 : Nat.count Nat.Prime 337 = 67 :=
  primeRankStep (a := 331) (b := 6) (i := 66) countAt_67 (by decide +kernel)

private theorem countAt_69 : Nat.count Nat.Prime 347 = 68 :=
  primeRankStep (a := 337) (b := 10) (i := 67) countAt_68 (by decide +kernel)

private theorem countAt_70 : Nat.count Nat.Prime 349 = 69 :=
  primeRankStep (a := 347) (b := 2) (i := 68) countAt_69 (by decide +kernel)

private theorem countAt_71 : Nat.count Nat.Prime 353 = 70 :=
  primeRankStep (a := 349) (b := 4) (i := 69) countAt_70 (by decide +kernel)

private theorem countAt_72 : Nat.count Nat.Prime 359 = 71 :=
  primeRankStep (a := 353) (b := 6) (i := 70) countAt_71 (by decide +kernel)

private theorem countAt_73 : Nat.count Nat.Prime 367 = 72 :=
  primeRankStep (a := 359) (b := 8) (i := 71) countAt_72 (by decide +kernel)

private theorem countAt_74 : Nat.count Nat.Prime 373 = 73 :=
  primeRankStep (a := 367) (b := 6) (i := 72) countAt_73 (by decide +kernel)

private theorem countAt_75 : Nat.count Nat.Prime 379 = 74 :=
  primeRankStep (a := 373) (b := 6) (i := 73) countAt_74 (by decide +kernel)

private theorem countAt_76 : Nat.count Nat.Prime 383 = 75 :=
  primeRankStep (a := 379) (b := 4) (i := 74) countAt_75 (by decide +kernel)

private theorem countAt_77 : Nat.count Nat.Prime 389 = 76 :=
  primeRankStep (a := 383) (b := 6) (i := 75) countAt_76 (by decide +kernel)

private theorem countAt_78 : Nat.count Nat.Prime 397 = 77 :=
  primeRankStep (a := 389) (b := 8) (i := 76) countAt_77 (by decide +kernel)

private theorem countAt_79 : Nat.count Nat.Prime 401 = 78 :=
  primeRankStep (a := 397) (b := 4) (i := 77) countAt_78 (by decide +kernel)

private theorem countAt_80 : Nat.count Nat.Prime 409 = 79 :=
  primeRankStep (a := 401) (b := 8) (i := 78) countAt_79 (by decide +kernel)

private theorem countAt_81 : Nat.count Nat.Prime 419 = 80 :=
  primeRankStep (a := 409) (b := 10) (i := 79) countAt_80 (by decide +kernel)

private theorem countAt_82 : Nat.count Nat.Prime 421 = 81 :=
  primeRankStep (a := 419) (b := 2) (i := 80) countAt_81 (by decide +kernel)

private theorem countAt_83 : Nat.count Nat.Prime 431 = 82 :=
  primeRankStep (a := 421) (b := 10) (i := 81) countAt_82 (by decide +kernel)

private theorem countAt_84 : Nat.count Nat.Prime 433 = 83 :=
  primeRankStep (a := 431) (b := 2) (i := 82) countAt_83 (by decide +kernel)

private theorem countAt_85 : Nat.count Nat.Prime 439 = 84 :=
  primeRankStep (a := 433) (b := 6) (i := 83) countAt_84 (by decide +kernel)

private theorem countAt_86 : Nat.count Nat.Prime 443 = 85 :=
  primeRankStep (a := 439) (b := 4) (i := 84) countAt_85 (by decide +kernel)

private theorem countAt_87 : Nat.count Nat.Prime 449 = 86 :=
  primeRankStep (a := 443) (b := 6) (i := 85) countAt_86 (by decide +kernel)

private theorem countAt_88 : Nat.count Nat.Prime 457 = 87 :=
  primeRankStep (a := 449) (b := 8) (i := 86) countAt_87 (by decide +kernel)

private theorem countAt_89 : Nat.count Nat.Prime 461 = 88 :=
  primeRankStep (a := 457) (b := 4) (i := 87) countAt_88 (by decide +kernel)

private theorem countAt_90 : Nat.count Nat.Prime 463 = 89 :=
  primeRankStep (a := 461) (b := 2) (i := 88) countAt_89 (by decide +kernel)

private theorem countAt_91 : Nat.count Nat.Prime 467 = 90 :=
  primeRankStep (a := 463) (b := 4) (i := 89) countAt_90 (by decide +kernel)

private theorem countAt_92 : Nat.count Nat.Prime 479 = 91 :=
  primeRankStep (a := 467) (b := 12) (i := 90) countAt_91 (by decide +kernel)

private theorem countAt_93 : Nat.count Nat.Prime 487 = 92 :=
  primeRankStep (a := 479) (b := 8) (i := 91) countAt_92 (by decide +kernel)

private theorem countAt_94 : Nat.count Nat.Prime 491 = 93 :=
  primeRankStep (a := 487) (b := 4) (i := 92) countAt_93 (by decide +kernel)

private theorem countAt_95 : Nat.count Nat.Prime 499 = 94 :=
  primeRankStep (a := 491) (b := 8) (i := 93) countAt_94 (by decide +kernel)

private theorem countAt_96 : Nat.count Nat.Prime 503 = 95 :=
  primeRankStep (a := 499) (b := 4) (i := 94) countAt_95 (by decide +kernel)

private theorem countAt_97 : Nat.count Nat.Prime 509 = 96 :=
  primeRankStep (a := 503) (b := 6) (i := 95) countAt_96 (by decide +kernel)

private theorem countAt_98 : Nat.count Nat.Prime 521 = 97 :=
  primeRankStep (a := 509) (b := 12) (i := 96) countAt_97 (by decide +kernel)

private theorem countAt_99 : Nat.count Nat.Prime 523 = 98 :=
  primeRankStep (a := 521) (b := 2) (i := 97) countAt_98 (by decide +kernel)

private theorem countAt_100 : Nat.count Nat.Prime 541 = 99 :=
  primeRankStep (a := 523) (b := 18) (i := 98) countAt_99 (by decide +kernel)

private theorem countAt_101 : Nat.count Nat.Prime 547 = 100 :=
  primeRankStep (a := 541) (b := 6) (i := 99) countAt_100 (by decide +kernel)

private theorem countAt_102 : Nat.count Nat.Prime 557 = 101 :=
  primeRankStep (a := 547) (b := 10) (i := 100) countAt_101 (by decide +kernel)

private theorem countAt_103 : Nat.count Nat.Prime 563 = 102 :=
  primeRankStep (a := 557) (b := 6) (i := 101) countAt_102 (by decide +kernel)

private theorem countAt_104 : Nat.count Nat.Prime 569 = 103 :=
  primeRankStep (a := 563) (b := 6) (i := 102) countAt_103 (by decide +kernel)

private theorem countAt_105 : Nat.count Nat.Prime 571 = 104 :=
  primeRankStep (a := 569) (b := 2) (i := 103) countAt_104 (by decide +kernel)

private theorem countAt_106 : Nat.count Nat.Prime 577 = 105 :=
  primeRankStep (a := 571) (b := 6) (i := 104) countAt_105 (by decide +kernel)

private theorem countAt_107 : Nat.count Nat.Prime 587 = 106 :=
  primeRankStep (a := 577) (b := 10) (i := 105) countAt_106 (by decide +kernel)

private theorem countAt_108 : Nat.count Nat.Prime 593 = 107 :=
  primeRankStep (a := 587) (b := 6) (i := 106) countAt_107 (by decide +kernel)

private theorem countAt_109 : Nat.count Nat.Prime 599 = 108 :=
  primeRankStep (a := 593) (b := 6) (i := 107) countAt_108 (by decide +kernel)

private theorem countAt_110 : Nat.count Nat.Prime 601 = 109 :=
  primeRankStep (a := 599) (b := 2) (i := 108) countAt_109 (by decide +kernel)

private theorem countAt_111 : Nat.count Nat.Prime 607 = 110 :=
  primeRankStep (a := 601) (b := 6) (i := 109) countAt_110 (by decide +kernel)

private theorem countAt_112 : Nat.count Nat.Prime 613 = 111 :=
  primeRankStep (a := 607) (b := 6) (i := 110) countAt_111 (by decide +kernel)

private theorem countAt_113 : Nat.count Nat.Prime 617 = 112 :=
  primeRankStep (a := 613) (b := 4) (i := 111) countAt_112 (by decide +kernel)

private theorem countAt_114 : Nat.count Nat.Prime 619 = 113 :=
  primeRankStep (a := 617) (b := 2) (i := 112) countAt_113 (by decide +kernel)

private theorem countAt_115 : Nat.count Nat.Prime 631 = 114 :=
  primeRankStep (a := 619) (b := 12) (i := 113) countAt_114 (by decide +kernel)

private theorem countAt_116 : Nat.count Nat.Prime 641 = 115 :=
  primeRankStep (a := 631) (b := 10) (i := 114) countAt_115 (by decide +kernel)

private theorem countAt_117 : Nat.count Nat.Prime 643 = 116 :=
  primeRankStep (a := 641) (b := 2) (i := 115) countAt_116 (by decide +kernel)

private theorem countAt_118 : Nat.count Nat.Prime 647 = 117 :=
  primeRankStep (a := 643) (b := 4) (i := 116) countAt_117 (by decide +kernel)

private theorem countAt_119 : Nat.count Nat.Prime 653 = 118 :=
  primeRankStep (a := 647) (b := 6) (i := 117) countAt_118 (by decide +kernel)

private theorem countAt_120 : Nat.count Nat.Prime 659 = 119 :=
  primeRankStep (a := 653) (b := 6) (i := 118) countAt_119 (by decide +kernel)

private theorem countAt_121 : Nat.count Nat.Prime 661 = 120 :=
  primeRankStep (a := 659) (b := 2) (i := 119) countAt_120 (by decide +kernel)

private theorem countAt_122 : Nat.count Nat.Prime 673 = 121 :=
  primeRankStep (a := 661) (b := 12) (i := 120) countAt_121 (by decide +kernel)

private theorem countAt_123 : Nat.count Nat.Prime 677 = 122 :=
  primeRankStep (a := 673) (b := 4) (i := 121) countAt_122 (by decide +kernel)

private theorem countAt_124 : Nat.count Nat.Prime 683 = 123 :=
  primeRankStep (a := 677) (b := 6) (i := 122) countAt_123 (by decide +kernel)

private theorem countAt_125 : Nat.count Nat.Prime 691 = 124 :=
  primeRankStep (a := 683) (b := 8) (i := 123) countAt_124 (by decide +kernel)

private theorem countAt_126 : Nat.count Nat.Prime 701 = 125 :=
  primeRankStep (a := 691) (b := 10) (i := 124) countAt_125 (by decide +kernel)

private theorem countAt_127 : Nat.count Nat.Prime 709 = 126 :=
  primeRankStep (a := 701) (b := 8) (i := 125) countAt_126 (by decide +kernel)

private theorem countAt_128 : Nat.count Nat.Prime 719 = 127 :=
  primeRankStep (a := 709) (b := 10) (i := 126) countAt_127 (by decide +kernel)

private theorem countAt_129 : Nat.count Nat.Prime 727 = 128 :=
  primeRankStep (a := 719) (b := 8) (i := 127) countAt_128 (by decide +kernel)

private theorem countAt_130 : Nat.count Nat.Prime 733 = 129 :=
  primeRankStep (a := 727) (b := 6) (i := 128) countAt_129 (by decide +kernel)

private theorem countAt_131 : Nat.count Nat.Prime 739 = 130 :=
  primeRankStep (a := 733) (b := 6) (i := 129) countAt_130 (by decide +kernel)

private theorem countAt_132 : Nat.count Nat.Prime 743 = 131 :=
  primeRankStep (a := 739) (b := 4) (i := 130) countAt_131 (by decide +kernel)

private theorem countAt_133 : Nat.count Nat.Prime 751 = 132 :=
  primeRankStep (a := 743) (b := 8) (i := 131) countAt_132 (by decide +kernel)

private theorem countAt_134 : Nat.count Nat.Prime 757 = 133 :=
  primeRankStep (a := 751) (b := 6) (i := 132) countAt_133 (by decide +kernel)

private theorem countAt_135 : Nat.count Nat.Prime 761 = 134 :=
  primeRankStep (a := 757) (b := 4) (i := 133) countAt_134 (by decide +kernel)

private theorem countAt_136 : Nat.count Nat.Prime 769 = 135 :=
  primeRankStep (a := 761) (b := 8) (i := 134) countAt_135 (by decide +kernel)

private theorem countAt_137 : Nat.count Nat.Prime 773 = 136 :=
  primeRankStep (a := 769) (b := 4) (i := 135) countAt_136 (by decide +kernel)

private theorem countAt_138 : Nat.count Nat.Prime 787 = 137 :=
  primeRankStep (a := 773) (b := 14) (i := 136) countAt_137 (by decide +kernel)

private theorem countAt_139 : Nat.count Nat.Prime 797 = 138 :=
  primeRankStep (a := 787) (b := 10) (i := 137) countAt_138 (by decide +kernel)

private theorem countAt_140 : Nat.count Nat.Prime 809 = 139 :=
  primeRankStep (a := 797) (b := 12) (i := 138) countAt_139 (by decide +kernel)

private theorem countAt_141 : Nat.count Nat.Prime 811 = 140 :=
  primeRankStep (a := 809) (b := 2) (i := 139) countAt_140 (by decide +kernel)

private theorem countAt_142 : Nat.count Nat.Prime 821 = 141 :=
  primeRankStep (a := 811) (b := 10) (i := 140) countAt_141 (by decide +kernel)

private theorem countAt_143 : Nat.count Nat.Prime 823 = 142 :=
  primeRankStep (a := 821) (b := 2) (i := 141) countAt_142 (by decide +kernel)

private theorem countAt_144 : Nat.count Nat.Prime 827 = 143 :=
  primeRankStep (a := 823) (b := 4) (i := 142) countAt_143 (by decide +kernel)

private theorem countAt_145 : Nat.count Nat.Prime 829 = 144 :=
  primeRankStep (a := 827) (b := 2) (i := 143) countAt_144 (by decide +kernel)

private theorem countAt_146 : Nat.count Nat.Prime 839 = 145 :=
  primeRankStep (a := 829) (b := 10) (i := 144) countAt_145 (by decide +kernel)

private theorem countAt_147 : Nat.count Nat.Prime 853 = 146 :=
  primeRankStep (a := 839) (b := 14) (i := 145) countAt_146 (by decide +kernel)

private theorem countAt_148 : Nat.count Nat.Prime 857 = 147 :=
  primeRankStep (a := 853) (b := 4) (i := 146) countAt_147 (by decide +kernel)

private theorem countAt_149 : Nat.count Nat.Prime 859 = 148 :=
  primeRankStep (a := 857) (b := 2) (i := 147) countAt_148 (by decide +kernel)

private theorem countAt_150 : Nat.count Nat.Prime 863 = 149 :=
  primeRankStep (a := 859) (b := 4) (i := 148) countAt_149 (by decide +kernel)

private theorem countAt_151 : Nat.count Nat.Prime 877 = 150 :=
  primeRankStep (a := 863) (b := 14) (i := 149) countAt_150 (by decide +kernel)

private theorem countAt_152 : Nat.count Nat.Prime 881 = 151 :=
  primeRankStep (a := 877) (b := 4) (i := 150) countAt_151 (by decide +kernel)

private theorem countAt_153 : Nat.count Nat.Prime 883 = 152 :=
  primeRankStep (a := 881) (b := 2) (i := 151) countAt_152 (by decide +kernel)

private theorem countAt_154 : Nat.count Nat.Prime 887 = 153 :=
  primeRankStep (a := 883) (b := 4) (i := 152) countAt_153 (by decide +kernel)

private theorem countAt_155 : Nat.count Nat.Prime 907 = 154 :=
  primeRankStep (a := 887) (b := 20) (i := 153) countAt_154 (by decide +kernel)

private theorem countAt_156 : Nat.count Nat.Prime 911 = 155 :=
  primeRankStep (a := 907) (b := 4) (i := 154) countAt_155 (by decide +kernel)

private theorem countAt_157 : Nat.count Nat.Prime 919 = 156 :=
  primeRankStep (a := 911) (b := 8) (i := 155) countAt_156 (by decide +kernel)

private theorem countAt_158 : Nat.count Nat.Prime 929 = 157 :=
  primeRankStep (a := 919) (b := 10) (i := 156) countAt_157 (by decide +kernel)

private theorem countAt_159 : Nat.count Nat.Prime 937 = 158 :=
  primeRankStep (a := 929) (b := 8) (i := 157) countAt_158 (by decide +kernel)

private theorem countAt_160 : Nat.count Nat.Prime 941 = 159 :=
  primeRankStep (a := 937) (b := 4) (i := 158) countAt_159 (by decide +kernel)

private theorem countAt_161 : Nat.count Nat.Prime 947 = 160 :=
  primeRankStep (a := 941) (b := 6) (i := 159) countAt_160 (by decide +kernel)

private theorem countAt_162 : Nat.count Nat.Prime 953 = 161 :=
  primeRankStep (a := 947) (b := 6) (i := 160) countAt_161 (by decide +kernel)

private theorem countAt_163 : Nat.count Nat.Prime 967 = 162 :=
  primeRankStep (a := 953) (b := 14) (i := 161) countAt_162 (by decide +kernel)

private theorem countAt_164 : Nat.count Nat.Prime 971 = 163 :=
  primeRankStep (a := 967) (b := 4) (i := 162) countAt_163 (by decide +kernel)

private theorem countAt_165 : Nat.count Nat.Prime 977 = 164 :=
  primeRankStep (a := 971) (b := 6) (i := 163) countAt_164 (by decide +kernel)

private theorem countAt_166 : Nat.count Nat.Prime 983 = 165 :=
  primeRankStep (a := 977) (b := 6) (i := 164) countAt_165 (by decide +kernel)

private theorem countAt_167 : Nat.count Nat.Prime 991 = 166 :=
  primeRankStep (a := 983) (b := 8) (i := 165) countAt_166 (by decide +kernel)

private theorem countAt_168 : Nat.count Nat.Prime 997 = 167 :=
  primeRankStep (a := 991) (b := 6) (i := 166) countAt_167 (by decide +kernel)

private theorem countAt_169 : Nat.count Nat.Prime 1009 = 168 :=
  primeRankStep (a := 997) (b := 12) (i := 167) countAt_168 (by decide +kernel)

private theorem countAt_170 : Nat.count Nat.Prime 1013 = 169 :=
  primeRankStep (a := 1009) (b := 4) (i := 168) countAt_169 (by decide +kernel)

private theorem countAt_171 : Nat.count Nat.Prime 1019 = 170 :=
  primeRankStep (a := 1013) (b := 6) (i := 169) countAt_170 (by decide +kernel)

private theorem countAt_172 : Nat.count Nat.Prime 1021 = 171 :=
  primeRankStep (a := 1019) (b := 2) (i := 170) countAt_171 (by decide +kernel)

private theorem countAt_173 : Nat.count Nat.Prime 1031 = 172 :=
  primeRankStep (a := 1021) (b := 10) (i := 171) countAt_172 (by decide +kernel)

private theorem countAt_174 : Nat.count Nat.Prime 1033 = 173 :=
  primeRankStep (a := 1031) (b := 2) (i := 172) countAt_173 (by decide +kernel)

private theorem countAt_175 : Nat.count Nat.Prime 1039 = 174 :=
  primeRankStep (a := 1033) (b := 6) (i := 173) countAt_174 (by decide +kernel)

private theorem countAt_176 : Nat.count Nat.Prime 1049 = 175 :=
  primeRankStep (a := 1039) (b := 10) (i := 174) countAt_175 (by decide +kernel)

private theorem countAt_177 : Nat.count Nat.Prime 1051 = 176 :=
  primeRankStep (a := 1049) (b := 2) (i := 175) countAt_176 (by decide +kernel)

private theorem countAt_178 : Nat.count Nat.Prime 1061 = 177 :=
  primeRankStep (a := 1051) (b := 10) (i := 176) countAt_177 (by decide +kernel)

private theorem countAt_179 : Nat.count Nat.Prime 1063 = 178 :=
  primeRankStep (a := 1061) (b := 2) (i := 177) countAt_178 (by decide +kernel)

private theorem countAt_180 : Nat.count Nat.Prime 1069 = 179 :=
  primeRankStep (a := 1063) (b := 6) (i := 178) countAt_179 (by decide +kernel)

private theorem countAt_181 : Nat.count Nat.Prime 1087 = 180 :=
  primeRankStep (a := 1069) (b := 18) (i := 179) countAt_180 (by decide +kernel)

private theorem countAt_182 : Nat.count Nat.Prime 1091 = 181 :=
  primeRankStep (a := 1087) (b := 4) (i := 180) countAt_181 (by decide +kernel)

private theorem countAt_183 : Nat.count Nat.Prime 1093 = 182 :=
  primeRankStep (a := 1091) (b := 2) (i := 181) countAt_182 (by decide +kernel)

private theorem countAt_184 : Nat.count Nat.Prime 1097 = 183 :=
  primeRankStep (a := 1093) (b := 4) (i := 182) countAt_183 (by decide +kernel)

private theorem countAt_185 : Nat.count Nat.Prime 1103 = 184 :=
  primeRankStep (a := 1097) (b := 6) (i := 183) countAt_184 (by decide +kernel)

private theorem countAt_186 : Nat.count Nat.Prime 1109 = 185 :=
  primeRankStep (a := 1103) (b := 6) (i := 184) countAt_185 (by decide +kernel)

private theorem countAt_187 : Nat.count Nat.Prime 1117 = 186 :=
  primeRankStep (a := 1109) (b := 8) (i := 185) countAt_186 (by decide +kernel)

private theorem countAt_188 : Nat.count Nat.Prime 1123 = 187 :=
  primeRankStep (a := 1117) (b := 6) (i := 186) countAt_187 (by decide +kernel)

private theorem countAt_189 : Nat.count Nat.Prime 1129 = 188 :=
  primeRankStep (a := 1123) (b := 6) (i := 187) countAt_188 (by decide +kernel)

private theorem countAt_190 : Nat.count Nat.Prime 1151 = 189 :=
  primeRankStep (a := 1129) (b := 22) (i := 188) countAt_189 (by decide +kernel)

private theorem countAt_191 : Nat.count Nat.Prime 1153 = 190 :=
  primeRankStep (a := 1151) (b := 2) (i := 189) countAt_190 (by decide +kernel)

private theorem countAt_192 : Nat.count Nat.Prime 1163 = 191 :=
  primeRankStep (a := 1153) (b := 10) (i := 190) countAt_191 (by decide +kernel)

private theorem countAt_193 : Nat.count Nat.Prime 1171 = 192 :=
  primeRankStep (a := 1163) (b := 8) (i := 191) countAt_192 (by decide +kernel)

private theorem countAt_194 : Nat.count Nat.Prime 1181 = 193 :=
  primeRankStep (a := 1171) (b := 10) (i := 192) countAt_193 (by decide +kernel)

private theorem countAt_195 : Nat.count Nat.Prime 1187 = 194 :=
  primeRankStep (a := 1181) (b := 6) (i := 193) countAt_194 (by decide +kernel)

private theorem countAt_196 : Nat.count Nat.Prime 1193 = 195 :=
  primeRankStep (a := 1187) (b := 6) (i := 194) countAt_195 (by decide +kernel)

private theorem countAt_197 : Nat.count Nat.Prime 1201 = 196 :=
  primeRankStep (a := 1193) (b := 8) (i := 195) countAt_196 (by decide +kernel)

private theorem countAt_198 : Nat.count Nat.Prime 1213 = 197 :=
  primeRankStep (a := 1201) (b := 12) (i := 196) countAt_197 (by decide +kernel)

private theorem countAt_199 : Nat.count Nat.Prime 1217 = 198 :=
  primeRankStep (a := 1213) (b := 4) (i := 197) countAt_198 (by decide +kernel)

private theorem countAt_200 : Nat.count Nat.Prime 1223 = 199 :=
  primeRankStep (a := 1217) (b := 6) (i := 198) countAt_199 (by decide +kernel)

private theorem primeAt_1 : pr 1 = 2 := by
  change Nat.nth Nat.Prime (1 - 1) = 2
  simpa only [countAt_1] using (Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num))

private theorem primeAt_2 : pr 2 = 3 := by
  change Nat.nth Nat.Prime (2 - 1) = 3
  simpa only [countAt_2] using (Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num))

private theorem primeAt_3 : pr 3 = 5 := by
  change Nat.nth Nat.Prime (3 - 1) = 5
  simpa only [countAt_3] using (Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num))

private theorem primeAt_4 : pr 4 = 7 := by
  change Nat.nth Nat.Prime (4 - 1) = 7
  simpa only [countAt_4] using (Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num))

private theorem primeAt_5 : pr 5 = 11 := by
  change Nat.nth Nat.Prime (5 - 1) = 11
  simpa only [countAt_5] using (Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num))

private theorem primeAt_6 : pr 6 = 13 := by
  change Nat.nth Nat.Prime (6 - 1) = 13
  simpa only [countAt_6] using (Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num))

private theorem primeAt_7 : pr 7 = 17 := by
  change Nat.nth Nat.Prime (7 - 1) = 17
  simpa only [countAt_7] using (Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num))

private theorem primeAt_8 : pr 8 = 19 := by
  change Nat.nth Nat.Prime (8 - 1) = 19
  simpa only [countAt_8] using (Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num))

private theorem primeAt_9 : pr 9 = 23 := by
  change Nat.nth Nat.Prime (9 - 1) = 23
  simpa only [countAt_9] using (Nat.nth_count (p := Nat.Prime) (n := 23) (by norm_num))

private theorem primeAt_10 : pr 10 = 29 := by
  change Nat.nth Nat.Prime (10 - 1) = 29
  simpa only [countAt_10] using (Nat.nth_count (p := Nat.Prime) (n := 29) (by norm_num))

private theorem primeAt_11 : pr 11 = 31 := by
  change Nat.nth Nat.Prime (11 - 1) = 31
  simpa only [countAt_11] using (Nat.nth_count (p := Nat.Prime) (n := 31) (by norm_num))

private theorem primeAt_12 : pr 12 = 37 := by
  change Nat.nth Nat.Prime (12 - 1) = 37
  simpa only [countAt_12] using (Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num))

private theorem primeAt_13 : pr 13 = 41 := by
  change Nat.nth Nat.Prime (13 - 1) = 41
  simpa only [countAt_13] using (Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num))

private theorem primeAt_14 : pr 14 = 43 := by
  change Nat.nth Nat.Prime (14 - 1) = 43
  simpa only [countAt_14] using (Nat.nth_count (p := Nat.Prime) (n := 43) (by norm_num))

private theorem primeAt_15 : pr 15 = 47 := by
  change Nat.nth Nat.Prime (15 - 1) = 47
  simpa only [countAt_15] using (Nat.nth_count (p := Nat.Prime) (n := 47) (by norm_num))

private theorem primeAt_16 : pr 16 = 53 := by
  change Nat.nth Nat.Prime (16 - 1) = 53
  simpa only [countAt_16] using (Nat.nth_count (p := Nat.Prime) (n := 53) (by norm_num))

private theorem primeAt_17 : pr 17 = 59 := by
  change Nat.nth Nat.Prime (17 - 1) = 59
  simpa only [countAt_17] using (Nat.nth_count (p := Nat.Prime) (n := 59) (by norm_num))

private theorem primeAt_18 : pr 18 = 61 := by
  change Nat.nth Nat.Prime (18 - 1) = 61
  simpa only [countAt_18] using (Nat.nth_count (p := Nat.Prime) (n := 61) (by norm_num))

private theorem primeAt_19 : pr 19 = 67 := by
  change Nat.nth Nat.Prime (19 - 1) = 67
  simpa only [countAt_19] using (Nat.nth_count (p := Nat.Prime) (n := 67) (by norm_num))

private theorem primeAt_20 : pr 20 = 71 := by
  change Nat.nth Nat.Prime (20 - 1) = 71
  simpa only [countAt_20] using (Nat.nth_count (p := Nat.Prime) (n := 71) (by norm_num))

private theorem primeAt_21 : pr 21 = 73 := by
  change Nat.nth Nat.Prime (21 - 1) = 73
  simpa only [countAt_21] using (Nat.nth_count (p := Nat.Prime) (n := 73) (by norm_num))

private theorem primeAt_22 : pr 22 = 79 := by
  change Nat.nth Nat.Prime (22 - 1) = 79
  simpa only [countAt_22] using (Nat.nth_count (p := Nat.Prime) (n := 79) (by norm_num))

private theorem primeAt_23 : pr 23 = 83 := by
  change Nat.nth Nat.Prime (23 - 1) = 83
  simpa only [countAt_23] using (Nat.nth_count (p := Nat.Prime) (n := 83) (by norm_num))

private theorem primeAt_24 : pr 24 = 89 := by
  change Nat.nth Nat.Prime (24 - 1) = 89
  simpa only [countAt_24] using (Nat.nth_count (p := Nat.Prime) (n := 89) (by norm_num))

private theorem primeAt_25 : pr 25 = 97 := by
  change Nat.nth Nat.Prime (25 - 1) = 97
  simpa only [countAt_25] using (Nat.nth_count (p := Nat.Prime) (n := 97) (by norm_num))

private theorem primeAt_26 : pr 26 = 101 := by
  change Nat.nth Nat.Prime (26 - 1) = 101
  simpa only [countAt_26] using (Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num))

private theorem primeAt_27 : pr 27 = 103 := by
  change Nat.nth Nat.Prime (27 - 1) = 103
  simpa only [countAt_27] using (Nat.nth_count (p := Nat.Prime) (n := 103) (by norm_num))

private theorem primeAt_28 : pr 28 = 107 := by
  change Nat.nth Nat.Prime (28 - 1) = 107
  simpa only [countAt_28] using (Nat.nth_count (p := Nat.Prime) (n := 107) (by norm_num))

private theorem primeAt_29 : pr 29 = 109 := by
  change Nat.nth Nat.Prime (29 - 1) = 109
  simpa only [countAt_29] using (Nat.nth_count (p := Nat.Prime) (n := 109) (by norm_num))

private theorem primeAt_30 : pr 30 = 113 := by
  change Nat.nth Nat.Prime (30 - 1) = 113
  simpa only [countAt_30] using (Nat.nth_count (p := Nat.Prime) (n := 113) (by norm_num))

private theorem primeAt_31 : pr 31 = 127 := by
  change Nat.nth Nat.Prime (31 - 1) = 127
  simpa only [countAt_31] using (Nat.nth_count (p := Nat.Prime) (n := 127) (by norm_num))

private theorem primeAt_32 : pr 32 = 131 := by
  change Nat.nth Nat.Prime (32 - 1) = 131
  simpa only [countAt_32] using (Nat.nth_count (p := Nat.Prime) (n := 131) (by norm_num))

private theorem primeAt_33 : pr 33 = 137 := by
  change Nat.nth Nat.Prime (33 - 1) = 137
  simpa only [countAt_33] using (Nat.nth_count (p := Nat.Prime) (n := 137) (by norm_num))

private theorem primeAt_34 : pr 34 = 139 := by
  change Nat.nth Nat.Prime (34 - 1) = 139
  simpa only [countAt_34] using (Nat.nth_count (p := Nat.Prime) (n := 139) (by norm_num))

private theorem primeAt_35 : pr 35 = 149 := by
  change Nat.nth Nat.Prime (35 - 1) = 149
  simpa only [countAt_35] using (Nat.nth_count (p := Nat.Prime) (n := 149) (by norm_num))

private theorem primeAt_36 : pr 36 = 151 := by
  change Nat.nth Nat.Prime (36 - 1) = 151
  simpa only [countAt_36] using (Nat.nth_count (p := Nat.Prime) (n := 151) (by norm_num))

private theorem primeAt_37 : pr 37 = 157 := by
  change Nat.nth Nat.Prime (37 - 1) = 157
  simpa only [countAt_37] using (Nat.nth_count (p := Nat.Prime) (n := 157) (by norm_num))

private theorem primeAt_38 : pr 38 = 163 := by
  change Nat.nth Nat.Prime (38 - 1) = 163
  simpa only [countAt_38] using (Nat.nth_count (p := Nat.Prime) (n := 163) (by norm_num))

private theorem primeAt_39 : pr 39 = 167 := by
  change Nat.nth Nat.Prime (39 - 1) = 167
  simpa only [countAt_39] using (Nat.nth_count (p := Nat.Prime) (n := 167) (by norm_num))

private theorem primeAt_40 : pr 40 = 173 := by
  change Nat.nth Nat.Prime (40 - 1) = 173
  simpa only [countAt_40] using (Nat.nth_count (p := Nat.Prime) (n := 173) (by norm_num))

private theorem primeAt_41 : pr 41 = 179 := by
  change Nat.nth Nat.Prime (41 - 1) = 179
  simpa only [countAt_41] using (Nat.nth_count (p := Nat.Prime) (n := 179) (by norm_num))

private theorem primeAt_42 : pr 42 = 181 := by
  change Nat.nth Nat.Prime (42 - 1) = 181
  simpa only [countAt_42] using (Nat.nth_count (p := Nat.Prime) (n := 181) (by norm_num))

private theorem primeAt_43 : pr 43 = 191 := by
  change Nat.nth Nat.Prime (43 - 1) = 191
  simpa only [countAt_43] using (Nat.nth_count (p := Nat.Prime) (n := 191) (by norm_num))

private theorem primeAt_44 : pr 44 = 193 := by
  change Nat.nth Nat.Prime (44 - 1) = 193
  simpa only [countAt_44] using (Nat.nth_count (p := Nat.Prime) (n := 193) (by norm_num))

private theorem primeAt_45 : pr 45 = 197 := by
  change Nat.nth Nat.Prime (45 - 1) = 197
  simpa only [countAt_45] using (Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num))

private theorem primeAt_46 : pr 46 = 199 := by
  change Nat.nth Nat.Prime (46 - 1) = 199
  simpa only [countAt_46] using (Nat.nth_count (p := Nat.Prime) (n := 199) (by norm_num))

private theorem primeAt_47 : pr 47 = 211 := by
  change Nat.nth Nat.Prime (47 - 1) = 211
  simpa only [countAt_47] using (Nat.nth_count (p := Nat.Prime) (n := 211) (by norm_num))

private theorem primeAt_48 : pr 48 = 223 := by
  change Nat.nth Nat.Prime (48 - 1) = 223
  simpa only [countAt_48] using (Nat.nth_count (p := Nat.Prime) (n := 223) (by norm_num))

private theorem primeAt_49 : pr 49 = 227 := by
  change Nat.nth Nat.Prime (49 - 1) = 227
  simpa only [countAt_49] using (Nat.nth_count (p := Nat.Prime) (n := 227) (by norm_num))

private theorem primeAt_50 : pr 50 = 229 := by
  change Nat.nth Nat.Prime (50 - 1) = 229
  simpa only [countAt_50] using (Nat.nth_count (p := Nat.Prime) (n := 229) (by norm_num))

private theorem primeAt_51 : pr 51 = 233 := by
  change Nat.nth Nat.Prime (51 - 1) = 233
  simpa only [countAt_51] using (Nat.nth_count (p := Nat.Prime) (n := 233) (by norm_num))

private theorem primeAt_52 : pr 52 = 239 := by
  change Nat.nth Nat.Prime (52 - 1) = 239
  simpa only [countAt_52] using (Nat.nth_count (p := Nat.Prime) (n := 239) (by norm_num))

private theorem primeAt_53 : pr 53 = 241 := by
  change Nat.nth Nat.Prime (53 - 1) = 241
  simpa only [countAt_53] using (Nat.nth_count (p := Nat.Prime) (n := 241) (by norm_num))

private theorem primeAt_54 : pr 54 = 251 := by
  change Nat.nth Nat.Prime (54 - 1) = 251
  simpa only [countAt_54] using (Nat.nth_count (p := Nat.Prime) (n := 251) (by norm_num))

private theorem primeAt_55 : pr 55 = 257 := by
  change Nat.nth Nat.Prime (55 - 1) = 257
  simpa only [countAt_55] using (Nat.nth_count (p := Nat.Prime) (n := 257) (by norm_num))

private theorem primeAt_56 : pr 56 = 263 := by
  change Nat.nth Nat.Prime (56 - 1) = 263
  simpa only [countAt_56] using (Nat.nth_count (p := Nat.Prime) (n := 263) (by norm_num))

private theorem primeAt_57 : pr 57 = 269 := by
  change Nat.nth Nat.Prime (57 - 1) = 269
  simpa only [countAt_57] using (Nat.nth_count (p := Nat.Prime) (n := 269) (by norm_num))

private theorem primeAt_58 : pr 58 = 271 := by
  change Nat.nth Nat.Prime (58 - 1) = 271
  simpa only [countAt_58] using (Nat.nth_count (p := Nat.Prime) (n := 271) (by norm_num))

private theorem primeAt_59 : pr 59 = 277 := by
  change Nat.nth Nat.Prime (59 - 1) = 277
  simpa only [countAt_59] using (Nat.nth_count (p := Nat.Prime) (n := 277) (by norm_num))

private theorem primeAt_60 : pr 60 = 281 := by
  change Nat.nth Nat.Prime (60 - 1) = 281
  simpa only [countAt_60] using (Nat.nth_count (p := Nat.Prime) (n := 281) (by norm_num))

private theorem primeAt_61 : pr 61 = 283 := by
  change Nat.nth Nat.Prime (61 - 1) = 283
  simpa only [countAt_61] using (Nat.nth_count (p := Nat.Prime) (n := 283) (by norm_num))

private theorem primeAt_62 : pr 62 = 293 := by
  change Nat.nth Nat.Prime (62 - 1) = 293
  simpa only [countAt_62] using (Nat.nth_count (p := Nat.Prime) (n := 293) (by norm_num))

private theorem primeAt_63 : pr 63 = 307 := by
  change Nat.nth Nat.Prime (63 - 1) = 307
  simpa only [countAt_63] using (Nat.nth_count (p := Nat.Prime) (n := 307) (by norm_num))

private theorem primeAt_64 : pr 64 = 311 := by
  change Nat.nth Nat.Prime (64 - 1) = 311
  simpa only [countAt_64] using (Nat.nth_count (p := Nat.Prime) (n := 311) (by norm_num))

private theorem primeAt_65 : pr 65 = 313 := by
  change Nat.nth Nat.Prime (65 - 1) = 313
  simpa only [countAt_65] using (Nat.nth_count (p := Nat.Prime) (n := 313) (by norm_num))

private theorem primeAt_66 : pr 66 = 317 := by
  change Nat.nth Nat.Prime (66 - 1) = 317
  simpa only [countAt_66] using (Nat.nth_count (p := Nat.Prime) (n := 317) (by norm_num))

private theorem primeAt_67 : pr 67 = 331 := by
  change Nat.nth Nat.Prime (67 - 1) = 331
  simpa only [countAt_67] using (Nat.nth_count (p := Nat.Prime) (n := 331) (by norm_num))

private theorem primeAt_68 : pr 68 = 337 := by
  change Nat.nth Nat.Prime (68 - 1) = 337
  simpa only [countAt_68] using (Nat.nth_count (p := Nat.Prime) (n := 337) (by norm_num))

private theorem primeAt_69 : pr 69 = 347 := by
  change Nat.nth Nat.Prime (69 - 1) = 347
  simpa only [countAt_69] using (Nat.nth_count (p := Nat.Prime) (n := 347) (by norm_num))

private theorem primeAt_70 : pr 70 = 349 := by
  change Nat.nth Nat.Prime (70 - 1) = 349
  simpa only [countAt_70] using (Nat.nth_count (p := Nat.Prime) (n := 349) (by norm_num))

private theorem primeAt_71 : pr 71 = 353 := by
  change Nat.nth Nat.Prime (71 - 1) = 353
  simpa only [countAt_71] using (Nat.nth_count (p := Nat.Prime) (n := 353) (by norm_num))

private theorem primeAt_72 : pr 72 = 359 := by
  change Nat.nth Nat.Prime (72 - 1) = 359
  simpa only [countAt_72] using (Nat.nth_count (p := Nat.Prime) (n := 359) (by norm_num))

private theorem primeAt_73 : pr 73 = 367 := by
  change Nat.nth Nat.Prime (73 - 1) = 367
  simpa only [countAt_73] using (Nat.nth_count (p := Nat.Prime) (n := 367) (by norm_num))

private theorem primeAt_74 : pr 74 = 373 := by
  change Nat.nth Nat.Prime (74 - 1) = 373
  simpa only [countAt_74] using (Nat.nth_count (p := Nat.Prime) (n := 373) (by norm_num))

private theorem primeAt_75 : pr 75 = 379 := by
  change Nat.nth Nat.Prime (75 - 1) = 379
  simpa only [countAt_75] using (Nat.nth_count (p := Nat.Prime) (n := 379) (by norm_num))

private theorem primeAt_76 : pr 76 = 383 := by
  change Nat.nth Nat.Prime (76 - 1) = 383
  simpa only [countAt_76] using (Nat.nth_count (p := Nat.Prime) (n := 383) (by norm_num))

private theorem primeAt_77 : pr 77 = 389 := by
  change Nat.nth Nat.Prime (77 - 1) = 389
  simpa only [countAt_77] using (Nat.nth_count (p := Nat.Prime) (n := 389) (by norm_num))

private theorem primeAt_78 : pr 78 = 397 := by
  change Nat.nth Nat.Prime (78 - 1) = 397
  simpa only [countAt_78] using (Nat.nth_count (p := Nat.Prime) (n := 397) (by norm_num))

private theorem primeAt_79 : pr 79 = 401 := by
  change Nat.nth Nat.Prime (79 - 1) = 401
  simpa only [countAt_79] using (Nat.nth_count (p := Nat.Prime) (n := 401) (by norm_num))

private theorem primeAt_80 : pr 80 = 409 := by
  change Nat.nth Nat.Prime (80 - 1) = 409
  simpa only [countAt_80] using (Nat.nth_count (p := Nat.Prime) (n := 409) (by norm_num))

private theorem primeAt_81 : pr 81 = 419 := by
  change Nat.nth Nat.Prime (81 - 1) = 419
  simpa only [countAt_81] using (Nat.nth_count (p := Nat.Prime) (n := 419) (by norm_num))

private theorem primeAt_82 : pr 82 = 421 := by
  change Nat.nth Nat.Prime (82 - 1) = 421
  simpa only [countAt_82] using (Nat.nth_count (p := Nat.Prime) (n := 421) (by norm_num))

private theorem primeAt_83 : pr 83 = 431 := by
  change Nat.nth Nat.Prime (83 - 1) = 431
  simpa only [countAt_83] using (Nat.nth_count (p := Nat.Prime) (n := 431) (by norm_num))

private theorem primeAt_84 : pr 84 = 433 := by
  change Nat.nth Nat.Prime (84 - 1) = 433
  simpa only [countAt_84] using (Nat.nth_count (p := Nat.Prime) (n := 433) (by norm_num))

private theorem primeAt_85 : pr 85 = 439 := by
  change Nat.nth Nat.Prime (85 - 1) = 439
  simpa only [countAt_85] using (Nat.nth_count (p := Nat.Prime) (n := 439) (by norm_num))

private theorem primeAt_86 : pr 86 = 443 := by
  change Nat.nth Nat.Prime (86 - 1) = 443
  simpa only [countAt_86] using (Nat.nth_count (p := Nat.Prime) (n := 443) (by norm_num))

private theorem primeAt_87 : pr 87 = 449 := by
  change Nat.nth Nat.Prime (87 - 1) = 449
  simpa only [countAt_87] using (Nat.nth_count (p := Nat.Prime) (n := 449) (by norm_num))

private theorem primeAt_88 : pr 88 = 457 := by
  change Nat.nth Nat.Prime (88 - 1) = 457
  simpa only [countAt_88] using (Nat.nth_count (p := Nat.Prime) (n := 457) (by norm_num))

private theorem primeAt_89 : pr 89 = 461 := by
  change Nat.nth Nat.Prime (89 - 1) = 461
  simpa only [countAt_89] using (Nat.nth_count (p := Nat.Prime) (n := 461) (by norm_num))

private theorem primeAt_90 : pr 90 = 463 := by
  change Nat.nth Nat.Prime (90 - 1) = 463
  simpa only [countAt_90] using (Nat.nth_count (p := Nat.Prime) (n := 463) (by norm_num))

private theorem primeAt_91 : pr 91 = 467 := by
  change Nat.nth Nat.Prime (91 - 1) = 467
  simpa only [countAt_91] using (Nat.nth_count (p := Nat.Prime) (n := 467) (by norm_num))

private theorem primeAt_92 : pr 92 = 479 := by
  change Nat.nth Nat.Prime (92 - 1) = 479
  simpa only [countAt_92] using (Nat.nth_count (p := Nat.Prime) (n := 479) (by norm_num))

private theorem primeAt_93 : pr 93 = 487 := by
  change Nat.nth Nat.Prime (93 - 1) = 487
  simpa only [countAt_93] using (Nat.nth_count (p := Nat.Prime) (n := 487) (by norm_num))

private theorem primeAt_94 : pr 94 = 491 := by
  change Nat.nth Nat.Prime (94 - 1) = 491
  simpa only [countAt_94] using (Nat.nth_count (p := Nat.Prime) (n := 491) (by norm_num))

private theorem primeAt_95 : pr 95 = 499 := by
  change Nat.nth Nat.Prime (95 - 1) = 499
  simpa only [countAt_95] using (Nat.nth_count (p := Nat.Prime) (n := 499) (by norm_num))

private theorem primeAt_96 : pr 96 = 503 := by
  change Nat.nth Nat.Prime (96 - 1) = 503
  simpa only [countAt_96] using (Nat.nth_count (p := Nat.Prime) (n := 503) (by norm_num))

private theorem primeAt_97 : pr 97 = 509 := by
  change Nat.nth Nat.Prime (97 - 1) = 509
  simpa only [countAt_97] using (Nat.nth_count (p := Nat.Prime) (n := 509) (by norm_num))

private theorem primeAt_98 : pr 98 = 521 := by
  change Nat.nth Nat.Prime (98 - 1) = 521
  simpa only [countAt_98] using (Nat.nth_count (p := Nat.Prime) (n := 521) (by norm_num))

private theorem primeAt_99 : pr 99 = 523 := by
  change Nat.nth Nat.Prime (99 - 1) = 523
  simpa only [countAt_99] using (Nat.nth_count (p := Nat.Prime) (n := 523) (by norm_num))

private theorem primeAt_100 : pr 100 = 541 := by
  change Nat.nth Nat.Prime (100 - 1) = 541
  simpa only [countAt_100] using (Nat.nth_count (p := Nat.Prime) (n := 541) (by norm_num))

private theorem primeAt_101 : pr 101 = 547 := by
  change Nat.nth Nat.Prime (101 - 1) = 547
  simpa only [countAt_101] using (Nat.nth_count (p := Nat.Prime) (n := 547) (by norm_num))

private theorem primeAt_102 : pr 102 = 557 := by
  change Nat.nth Nat.Prime (102 - 1) = 557
  simpa only [countAt_102] using (Nat.nth_count (p := Nat.Prime) (n := 557) (by norm_num))

private theorem primeAt_103 : pr 103 = 563 := by
  change Nat.nth Nat.Prime (103 - 1) = 563
  simpa only [countAt_103] using (Nat.nth_count (p := Nat.Prime) (n := 563) (by norm_num))

private theorem primeAt_104 : pr 104 = 569 := by
  change Nat.nth Nat.Prime (104 - 1) = 569
  simpa only [countAt_104] using (Nat.nth_count (p := Nat.Prime) (n := 569) (by norm_num))

private theorem primeAt_105 : pr 105 = 571 := by
  change Nat.nth Nat.Prime (105 - 1) = 571
  simpa only [countAt_105] using (Nat.nth_count (p := Nat.Prime) (n := 571) (by norm_num))

private theorem primeAt_106 : pr 106 = 577 := by
  change Nat.nth Nat.Prime (106 - 1) = 577
  simpa only [countAt_106] using (Nat.nth_count (p := Nat.Prime) (n := 577) (by norm_num))

private theorem primeAt_107 : pr 107 = 587 := by
  change Nat.nth Nat.Prime (107 - 1) = 587
  simpa only [countAt_107] using (Nat.nth_count (p := Nat.Prime) (n := 587) (by norm_num))

private theorem primeAt_108 : pr 108 = 593 := by
  change Nat.nth Nat.Prime (108 - 1) = 593
  simpa only [countAt_108] using (Nat.nth_count (p := Nat.Prime) (n := 593) (by norm_num))

private theorem primeAt_109 : pr 109 = 599 := by
  change Nat.nth Nat.Prime (109 - 1) = 599
  simpa only [countAt_109] using (Nat.nth_count (p := Nat.Prime) (n := 599) (by norm_num))

private theorem primeAt_110 : pr 110 = 601 := by
  change Nat.nth Nat.Prime (110 - 1) = 601
  simpa only [countAt_110] using (Nat.nth_count (p := Nat.Prime) (n := 601) (by norm_num))

private theorem primeAt_111 : pr 111 = 607 := by
  change Nat.nth Nat.Prime (111 - 1) = 607
  simpa only [countAt_111] using (Nat.nth_count (p := Nat.Prime) (n := 607) (by norm_num))

private theorem primeAt_112 : pr 112 = 613 := by
  change Nat.nth Nat.Prime (112 - 1) = 613
  simpa only [countAt_112] using (Nat.nth_count (p := Nat.Prime) (n := 613) (by norm_num))

private theorem primeAt_113 : pr 113 = 617 := by
  change Nat.nth Nat.Prime (113 - 1) = 617
  simpa only [countAt_113] using (Nat.nth_count (p := Nat.Prime) (n := 617) (by norm_num))

private theorem primeAt_114 : pr 114 = 619 := by
  change Nat.nth Nat.Prime (114 - 1) = 619
  simpa only [countAt_114] using (Nat.nth_count (p := Nat.Prime) (n := 619) (by norm_num))

private theorem primeAt_115 : pr 115 = 631 := by
  change Nat.nth Nat.Prime (115 - 1) = 631
  simpa only [countAt_115] using (Nat.nth_count (p := Nat.Prime) (n := 631) (by norm_num))

private theorem primeAt_116 : pr 116 = 641 := by
  change Nat.nth Nat.Prime (116 - 1) = 641
  simpa only [countAt_116] using (Nat.nth_count (p := Nat.Prime) (n := 641) (by norm_num))

private theorem primeAt_117 : pr 117 = 643 := by
  change Nat.nth Nat.Prime (117 - 1) = 643
  simpa only [countAt_117] using (Nat.nth_count (p := Nat.Prime) (n := 643) (by norm_num))

private theorem primeAt_118 : pr 118 = 647 := by
  change Nat.nth Nat.Prime (118 - 1) = 647
  simpa only [countAt_118] using (Nat.nth_count (p := Nat.Prime) (n := 647) (by norm_num))

private theorem primeAt_119 : pr 119 = 653 := by
  change Nat.nth Nat.Prime (119 - 1) = 653
  simpa only [countAt_119] using (Nat.nth_count (p := Nat.Prime) (n := 653) (by norm_num))

private theorem primeAt_120 : pr 120 = 659 := by
  change Nat.nth Nat.Prime (120 - 1) = 659
  simpa only [countAt_120] using (Nat.nth_count (p := Nat.Prime) (n := 659) (by norm_num))

private theorem primeAt_121 : pr 121 = 661 := by
  change Nat.nth Nat.Prime (121 - 1) = 661
  simpa only [countAt_121] using (Nat.nth_count (p := Nat.Prime) (n := 661) (by norm_num))

private theorem primeAt_122 : pr 122 = 673 := by
  change Nat.nth Nat.Prime (122 - 1) = 673
  simpa only [countAt_122] using (Nat.nth_count (p := Nat.Prime) (n := 673) (by norm_num))

private theorem primeAt_123 : pr 123 = 677 := by
  change Nat.nth Nat.Prime (123 - 1) = 677
  simpa only [countAt_123] using (Nat.nth_count (p := Nat.Prime) (n := 677) (by norm_num))

private theorem primeAt_124 : pr 124 = 683 := by
  change Nat.nth Nat.Prime (124 - 1) = 683
  simpa only [countAt_124] using (Nat.nth_count (p := Nat.Prime) (n := 683) (by norm_num))

private theorem primeAt_125 : pr 125 = 691 := by
  change Nat.nth Nat.Prime (125 - 1) = 691
  simpa only [countAt_125] using (Nat.nth_count (p := Nat.Prime) (n := 691) (by norm_num))

private theorem primeAt_126 : pr 126 = 701 := by
  change Nat.nth Nat.Prime (126 - 1) = 701
  simpa only [countAt_126] using (Nat.nth_count (p := Nat.Prime) (n := 701) (by norm_num))

private theorem primeAt_127 : pr 127 = 709 := by
  change Nat.nth Nat.Prime (127 - 1) = 709
  simpa only [countAt_127] using (Nat.nth_count (p := Nat.Prime) (n := 709) (by norm_num))

private theorem primeAt_128 : pr 128 = 719 := by
  change Nat.nth Nat.Prime (128 - 1) = 719
  simpa only [countAt_128] using (Nat.nth_count (p := Nat.Prime) (n := 719) (by norm_num))

private theorem primeAt_129 : pr 129 = 727 := by
  change Nat.nth Nat.Prime (129 - 1) = 727
  simpa only [countAt_129] using (Nat.nth_count (p := Nat.Prime) (n := 727) (by norm_num))

private theorem primeAt_130 : pr 130 = 733 := by
  change Nat.nth Nat.Prime (130 - 1) = 733
  simpa only [countAt_130] using (Nat.nth_count (p := Nat.Prime) (n := 733) (by norm_num))

private theorem primeAt_131 : pr 131 = 739 := by
  change Nat.nth Nat.Prime (131 - 1) = 739
  simpa only [countAt_131] using (Nat.nth_count (p := Nat.Prime) (n := 739) (by norm_num))

private theorem primeAt_132 : pr 132 = 743 := by
  change Nat.nth Nat.Prime (132 - 1) = 743
  simpa only [countAt_132] using (Nat.nth_count (p := Nat.Prime) (n := 743) (by norm_num))

private theorem primeAt_133 : pr 133 = 751 := by
  change Nat.nth Nat.Prime (133 - 1) = 751
  simpa only [countAt_133] using (Nat.nth_count (p := Nat.Prime) (n := 751) (by norm_num))

private theorem primeAt_134 : pr 134 = 757 := by
  change Nat.nth Nat.Prime (134 - 1) = 757
  simpa only [countAt_134] using (Nat.nth_count (p := Nat.Prime) (n := 757) (by norm_num))

private theorem primeAt_135 : pr 135 = 761 := by
  change Nat.nth Nat.Prime (135 - 1) = 761
  simpa only [countAt_135] using (Nat.nth_count (p := Nat.Prime) (n := 761) (by norm_num))

private theorem primeAt_136 : pr 136 = 769 := by
  change Nat.nth Nat.Prime (136 - 1) = 769
  simpa only [countAt_136] using (Nat.nth_count (p := Nat.Prime) (n := 769) (by norm_num))

private theorem primeAt_137 : pr 137 = 773 := by
  change Nat.nth Nat.Prime (137 - 1) = 773
  simpa only [countAt_137] using (Nat.nth_count (p := Nat.Prime) (n := 773) (by norm_num))

private theorem primeAt_138 : pr 138 = 787 := by
  change Nat.nth Nat.Prime (138 - 1) = 787
  simpa only [countAt_138] using (Nat.nth_count (p := Nat.Prime) (n := 787) (by norm_num))

private theorem primeAt_139 : pr 139 = 797 := by
  change Nat.nth Nat.Prime (139 - 1) = 797
  simpa only [countAt_139] using (Nat.nth_count (p := Nat.Prime) (n := 797) (by norm_num))

private theorem primeAt_140 : pr 140 = 809 := by
  change Nat.nth Nat.Prime (140 - 1) = 809
  simpa only [countAt_140] using (Nat.nth_count (p := Nat.Prime) (n := 809) (by norm_num))

private theorem primeAt_141 : pr 141 = 811 := by
  change Nat.nth Nat.Prime (141 - 1) = 811
  simpa only [countAt_141] using (Nat.nth_count (p := Nat.Prime) (n := 811) (by norm_num))

private theorem primeAt_142 : pr 142 = 821 := by
  change Nat.nth Nat.Prime (142 - 1) = 821
  simpa only [countAt_142] using (Nat.nth_count (p := Nat.Prime) (n := 821) (by norm_num))

private theorem primeAt_143 : pr 143 = 823 := by
  change Nat.nth Nat.Prime (143 - 1) = 823
  simpa only [countAt_143] using (Nat.nth_count (p := Nat.Prime) (n := 823) (by norm_num))

private theorem primeAt_144 : pr 144 = 827 := by
  change Nat.nth Nat.Prime (144 - 1) = 827
  simpa only [countAt_144] using (Nat.nth_count (p := Nat.Prime) (n := 827) (by norm_num))

private theorem primeAt_145 : pr 145 = 829 := by
  change Nat.nth Nat.Prime (145 - 1) = 829
  simpa only [countAt_145] using (Nat.nth_count (p := Nat.Prime) (n := 829) (by norm_num))

private theorem primeAt_146 : pr 146 = 839 := by
  change Nat.nth Nat.Prime (146 - 1) = 839
  simpa only [countAt_146] using (Nat.nth_count (p := Nat.Prime) (n := 839) (by norm_num))

private theorem primeAt_147 : pr 147 = 853 := by
  change Nat.nth Nat.Prime (147 - 1) = 853
  simpa only [countAt_147] using (Nat.nth_count (p := Nat.Prime) (n := 853) (by norm_num))

private theorem primeAt_148 : pr 148 = 857 := by
  change Nat.nth Nat.Prime (148 - 1) = 857
  simpa only [countAt_148] using (Nat.nth_count (p := Nat.Prime) (n := 857) (by norm_num))

private theorem primeAt_149 : pr 149 = 859 := by
  change Nat.nth Nat.Prime (149 - 1) = 859
  simpa only [countAt_149] using (Nat.nth_count (p := Nat.Prime) (n := 859) (by norm_num))

private theorem primeAt_150 : pr 150 = 863 := by
  change Nat.nth Nat.Prime (150 - 1) = 863
  simpa only [countAt_150] using (Nat.nth_count (p := Nat.Prime) (n := 863) (by norm_num))

private theorem primeAt_151 : pr 151 = 877 := by
  change Nat.nth Nat.Prime (151 - 1) = 877
  simpa only [countAt_151] using (Nat.nth_count (p := Nat.Prime) (n := 877) (by norm_num))

private theorem primeAt_152 : pr 152 = 881 := by
  change Nat.nth Nat.Prime (152 - 1) = 881
  simpa only [countAt_152] using (Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num))

private theorem primeAt_153 : pr 153 = 883 := by
  change Nat.nth Nat.Prime (153 - 1) = 883
  simpa only [countAt_153] using (Nat.nth_count (p := Nat.Prime) (n := 883) (by norm_num))

private theorem primeAt_154 : pr 154 = 887 := by
  change Nat.nth Nat.Prime (154 - 1) = 887
  simpa only [countAt_154] using (Nat.nth_count (p := Nat.Prime) (n := 887) (by norm_num))

private theorem primeAt_155 : pr 155 = 907 := by
  change Nat.nth Nat.Prime (155 - 1) = 907
  simpa only [countAt_155] using (Nat.nth_count (p := Nat.Prime) (n := 907) (by norm_num))

private theorem primeAt_156 : pr 156 = 911 := by
  change Nat.nth Nat.Prime (156 - 1) = 911
  simpa only [countAt_156] using (Nat.nth_count (p := Nat.Prime) (n := 911) (by norm_num))

private theorem primeAt_157 : pr 157 = 919 := by
  change Nat.nth Nat.Prime (157 - 1) = 919
  simpa only [countAt_157] using (Nat.nth_count (p := Nat.Prime) (n := 919) (by norm_num))

private theorem primeAt_158 : pr 158 = 929 := by
  change Nat.nth Nat.Prime (158 - 1) = 929
  simpa only [countAt_158] using (Nat.nth_count (p := Nat.Prime) (n := 929) (by norm_num))

private theorem primeAt_159 : pr 159 = 937 := by
  change Nat.nth Nat.Prime (159 - 1) = 937
  simpa only [countAt_159] using (Nat.nth_count (p := Nat.Prime) (n := 937) (by norm_num))

private theorem primeAt_160 : pr 160 = 941 := by
  change Nat.nth Nat.Prime (160 - 1) = 941
  simpa only [countAt_160] using (Nat.nth_count (p := Nat.Prime) (n := 941) (by norm_num))

private theorem primeAt_161 : pr 161 = 947 := by
  change Nat.nth Nat.Prime (161 - 1) = 947
  simpa only [countAt_161] using (Nat.nth_count (p := Nat.Prime) (n := 947) (by norm_num))

private theorem primeAt_162 : pr 162 = 953 := by
  change Nat.nth Nat.Prime (162 - 1) = 953
  simpa only [countAt_162] using (Nat.nth_count (p := Nat.Prime) (n := 953) (by norm_num))

private theorem primeAt_163 : pr 163 = 967 := by
  change Nat.nth Nat.Prime (163 - 1) = 967
  simpa only [countAt_163] using (Nat.nth_count (p := Nat.Prime) (n := 967) (by norm_num))

private theorem primeAt_164 : pr 164 = 971 := by
  change Nat.nth Nat.Prime (164 - 1) = 971
  simpa only [countAt_164] using (Nat.nth_count (p := Nat.Prime) (n := 971) (by norm_num))

private theorem primeAt_165 : pr 165 = 977 := by
  change Nat.nth Nat.Prime (165 - 1) = 977
  simpa only [countAt_165] using (Nat.nth_count (p := Nat.Prime) (n := 977) (by norm_num))

private theorem primeAt_166 : pr 166 = 983 := by
  change Nat.nth Nat.Prime (166 - 1) = 983
  simpa only [countAt_166] using (Nat.nth_count (p := Nat.Prime) (n := 983) (by norm_num))

private theorem primeAt_167 : pr 167 = 991 := by
  change Nat.nth Nat.Prime (167 - 1) = 991
  simpa only [countAt_167] using (Nat.nth_count (p := Nat.Prime) (n := 991) (by norm_num))

private theorem primeAt_168 : pr 168 = 997 := by
  change Nat.nth Nat.Prime (168 - 1) = 997
  simpa only [countAt_168] using (Nat.nth_count (p := Nat.Prime) (n := 997) (by norm_num))

private theorem primeAt_169 : pr 169 = 1009 := by
  change Nat.nth Nat.Prime (169 - 1) = 1009
  simpa only [countAt_169] using (Nat.nth_count (p := Nat.Prime) (n := 1009) (by norm_num))

private theorem primeAt_170 : pr 170 = 1013 := by
  change Nat.nth Nat.Prime (170 - 1) = 1013
  simpa only [countAt_170] using (Nat.nth_count (p := Nat.Prime) (n := 1013) (by norm_num))

private theorem primeAt_171 : pr 171 = 1019 := by
  change Nat.nth Nat.Prime (171 - 1) = 1019
  simpa only [countAt_171] using (Nat.nth_count (p := Nat.Prime) (n := 1019) (by norm_num))

private theorem primeAt_172 : pr 172 = 1021 := by
  change Nat.nth Nat.Prime (172 - 1) = 1021
  simpa only [countAt_172] using (Nat.nth_count (p := Nat.Prime) (n := 1021) (by norm_num))

private theorem primeAt_173 : pr 173 = 1031 := by
  change Nat.nth Nat.Prime (173 - 1) = 1031
  simpa only [countAt_173] using (Nat.nth_count (p := Nat.Prime) (n := 1031) (by norm_num))

private theorem primeAt_174 : pr 174 = 1033 := by
  change Nat.nth Nat.Prime (174 - 1) = 1033
  simpa only [countAt_174] using (Nat.nth_count (p := Nat.Prime) (n := 1033) (by norm_num))

private theorem primeAt_175 : pr 175 = 1039 := by
  change Nat.nth Nat.Prime (175 - 1) = 1039
  simpa only [countAt_175] using (Nat.nth_count (p := Nat.Prime) (n := 1039) (by norm_num))

private theorem primeAt_176 : pr 176 = 1049 := by
  change Nat.nth Nat.Prime (176 - 1) = 1049
  simpa only [countAt_176] using (Nat.nth_count (p := Nat.Prime) (n := 1049) (by norm_num))

private theorem primeAt_177 : pr 177 = 1051 := by
  change Nat.nth Nat.Prime (177 - 1) = 1051
  simpa only [countAt_177] using (Nat.nth_count (p := Nat.Prime) (n := 1051) (by norm_num))

private theorem primeAt_178 : pr 178 = 1061 := by
  change Nat.nth Nat.Prime (178 - 1) = 1061
  simpa only [countAt_178] using (Nat.nth_count (p := Nat.Prime) (n := 1061) (by norm_num))

private theorem primeAt_179 : pr 179 = 1063 := by
  change Nat.nth Nat.Prime (179 - 1) = 1063
  simpa only [countAt_179] using (Nat.nth_count (p := Nat.Prime) (n := 1063) (by norm_num))

private theorem primeAt_180 : pr 180 = 1069 := by
  change Nat.nth Nat.Prime (180 - 1) = 1069
  simpa only [countAt_180] using (Nat.nth_count (p := Nat.Prime) (n := 1069) (by norm_num))

private theorem primeAt_181 : pr 181 = 1087 := by
  change Nat.nth Nat.Prime (181 - 1) = 1087
  simpa only [countAt_181] using (Nat.nth_count (p := Nat.Prime) (n := 1087) (by norm_num))

private theorem primeAt_182 : pr 182 = 1091 := by
  change Nat.nth Nat.Prime (182 - 1) = 1091
  simpa only [countAt_182] using (Nat.nth_count (p := Nat.Prime) (n := 1091) (by norm_num))

private theorem primeAt_183 : pr 183 = 1093 := by
  change Nat.nth Nat.Prime (183 - 1) = 1093
  simpa only [countAt_183] using (Nat.nth_count (p := Nat.Prime) (n := 1093) (by norm_num))

private theorem primeAt_184 : pr 184 = 1097 := by
  change Nat.nth Nat.Prime (184 - 1) = 1097
  simpa only [countAt_184] using (Nat.nth_count (p := Nat.Prime) (n := 1097) (by norm_num))

private theorem primeAt_185 : pr 185 = 1103 := by
  change Nat.nth Nat.Prime (185 - 1) = 1103
  simpa only [countAt_185] using (Nat.nth_count (p := Nat.Prime) (n := 1103) (by norm_num))

private theorem primeAt_186 : pr 186 = 1109 := by
  change Nat.nth Nat.Prime (186 - 1) = 1109
  simpa only [countAt_186] using (Nat.nth_count (p := Nat.Prime) (n := 1109) (by norm_num))

private theorem primeAt_187 : pr 187 = 1117 := by
  change Nat.nth Nat.Prime (187 - 1) = 1117
  simpa only [countAt_187] using (Nat.nth_count (p := Nat.Prime) (n := 1117) (by norm_num))

private theorem primeAt_188 : pr 188 = 1123 := by
  change Nat.nth Nat.Prime (188 - 1) = 1123
  simpa only [countAt_188] using (Nat.nth_count (p := Nat.Prime) (n := 1123) (by norm_num))

private theorem primeAt_189 : pr 189 = 1129 := by
  change Nat.nth Nat.Prime (189 - 1) = 1129
  simpa only [countAt_189] using (Nat.nth_count (p := Nat.Prime) (n := 1129) (by norm_num))

private theorem primeAt_190 : pr 190 = 1151 := by
  change Nat.nth Nat.Prime (190 - 1) = 1151
  simpa only [countAt_190] using (Nat.nth_count (p := Nat.Prime) (n := 1151) (by norm_num))

private theorem primeAt_191 : pr 191 = 1153 := by
  change Nat.nth Nat.Prime (191 - 1) = 1153
  simpa only [countAt_191] using (Nat.nth_count (p := Nat.Prime) (n := 1153) (by norm_num))

private theorem primeAt_192 : pr 192 = 1163 := by
  change Nat.nth Nat.Prime (192 - 1) = 1163
  simpa only [countAt_192] using (Nat.nth_count (p := Nat.Prime) (n := 1163) (by norm_num))

private theorem primeAt_193 : pr 193 = 1171 := by
  change Nat.nth Nat.Prime (193 - 1) = 1171
  simpa only [countAt_193] using (Nat.nth_count (p := Nat.Prime) (n := 1171) (by norm_num))

private theorem primeAt_194 : pr 194 = 1181 := by
  change Nat.nth Nat.Prime (194 - 1) = 1181
  simpa only [countAt_194] using (Nat.nth_count (p := Nat.Prime) (n := 1181) (by norm_num))

private theorem primeAt_195 : pr 195 = 1187 := by
  change Nat.nth Nat.Prime (195 - 1) = 1187
  simpa only [countAt_195] using (Nat.nth_count (p := Nat.Prime) (n := 1187) (by norm_num))

private theorem primeAt_196 : pr 196 = 1193 := by
  change Nat.nth Nat.Prime (196 - 1) = 1193
  simpa only [countAt_196] using (Nat.nth_count (p := Nat.Prime) (n := 1193) (by norm_num))

private theorem primeAt_197 : pr 197 = 1201 := by
  change Nat.nth Nat.Prime (197 - 1) = 1201
  simpa only [countAt_197] using (Nat.nth_count (p := Nat.Prime) (n := 1201) (by norm_num))

private theorem primeAt_198 : pr 198 = 1213 := by
  change Nat.nth Nat.Prime (198 - 1) = 1213
  simpa only [countAt_198] using (Nat.nth_count (p := Nat.Prime) (n := 1213) (by norm_num))

private theorem primeAt_199 : pr 199 = 1217 := by
  change Nat.nth Nat.Prime (199 - 1) = 1217
  simpa only [countAt_199] using (Nat.nth_count (p := Nat.Prime) (n := 1217) (by norm_num))

private theorem primeAt_200 : pr 200 = 1223 := by
  change Nat.nth Nat.Prime (200 - 1) = 1223
  simpa only [countAt_200] using (Nat.nth_count (p := Nat.Prime) (n := 1223) (by norm_num))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a272175_R1.H1 := by
  intro n hn hN
  interval_cases n
  · simpa only [primeAt_1] using witness_1
  · simpa only [primeAt_2] using witness_2
  · simpa only [primeAt_3] using witness_3
  · simpa only [primeAt_4] using witness_4
  · simpa only [primeAt_5] using witness_5
  · simpa only [primeAt_6] using witness_6
  · simpa only [primeAt_7] using witness_7
  · simpa only [primeAt_8] using witness_8
  · simpa only [primeAt_9] using witness_9
  · simpa only [primeAt_10] using witness_10
  · simpa only [primeAt_11] using witness_11
  · simpa only [primeAt_12] using witness_12
  · simpa only [primeAt_13] using witness_13
  · simpa only [primeAt_14] using witness_14
  · simpa only [primeAt_15] using witness_15
  · simpa only [primeAt_16] using witness_16
  · simpa only [primeAt_17] using witness_17
  · simpa only [primeAt_18] using witness_18
  · simpa only [primeAt_19] using witness_19
  · simpa only [primeAt_20] using witness_20
  · simpa only [primeAt_21] using witness_21
  · simpa only [primeAt_22] using witness_22
  · simpa only [primeAt_23] using witness_23
  · simpa only [primeAt_24] using witness_24
  · simpa only [primeAt_25] using witness_25
  · simpa only [primeAt_26] using witness_26
  · simpa only [primeAt_27] using witness_27
  · simpa only [primeAt_28] using witness_28
  · simpa only [primeAt_29] using witness_29
  · simpa only [primeAt_30] using witness_30
  · simpa only [primeAt_31] using witness_31
  · simpa only [primeAt_32] using witness_32
  · simpa only [primeAt_33] using witness_33
  · simpa only [primeAt_34] using witness_34
  · simpa only [primeAt_35] using witness_35
  · simpa only [primeAt_36] using witness_36
  · simpa only [primeAt_37] using witness_37
  · simpa only [primeAt_38] using witness_38
  · simpa only [primeAt_39] using witness_39
  · simpa only [primeAt_40] using witness_40
  · simpa only [primeAt_41] using witness_41
  · simpa only [primeAt_42] using witness_42
  · simpa only [primeAt_43] using witness_43
  · simpa only [primeAt_44] using witness_44
  · simpa only [primeAt_45] using witness_45
  · simpa only [primeAt_46] using witness_46
  · simpa only [primeAt_47] using witness_47
  · simpa only [primeAt_48] using witness_48
  · simpa only [primeAt_49] using witness_49
  · simpa only [primeAt_50] using witness_50
  · simpa only [primeAt_51] using witness_51
  · simpa only [primeAt_52] using witness_52
  · simpa only [primeAt_53] using witness_53
  · simpa only [primeAt_54] using witness_54
  · simpa only [primeAt_55] using witness_55
  · simpa only [primeAt_56] using witness_56
  · simpa only [primeAt_57] using witness_57
  · simpa only [primeAt_58] using witness_58
  · simpa only [primeAt_59] using witness_59
  · simpa only [primeAt_60] using witness_60
  · simpa only [primeAt_61] using witness_61
  · simpa only [primeAt_62] using witness_62
  · simpa only [primeAt_63] using witness_63
  · simpa only [primeAt_64] using witness_64
  · simpa only [primeAt_65] using witness_65
  · simpa only [primeAt_66] using witness_66
  · simpa only [primeAt_67] using witness_67
  · simpa only [primeAt_68] using witness_68
  · simpa only [primeAt_69] using witness_69
  · simpa only [primeAt_70] using witness_70
  · simpa only [primeAt_71] using witness_71
  · simpa only [primeAt_72] using witness_72
  · simpa only [primeAt_73] using witness_73
  · simpa only [primeAt_74] using witness_74
  · simpa only [primeAt_75] using witness_75
  · simpa only [primeAt_76] using witness_76
  · simpa only [primeAt_77] using witness_77
  · simpa only [primeAt_78] using witness_78
  · simpa only [primeAt_79] using witness_79
  · simpa only [primeAt_80] using witness_80
  · simpa only [primeAt_81] using witness_81
  · simpa only [primeAt_82] using witness_82
  · simpa only [primeAt_83] using witness_83
  · simpa only [primeAt_84] using witness_84
  · simpa only [primeAt_85] using witness_85
  · simpa only [primeAt_86] using witness_86
  · simpa only [primeAt_87] using witness_87
  · simpa only [primeAt_88] using witness_88
  · simpa only [primeAt_89] using witness_89
  · simpa only [primeAt_90] using witness_90
  · simpa only [primeAt_91] using witness_91
  · simpa only [primeAt_92] using witness_92
  · simpa only [primeAt_93] using witness_93
  · simpa only [primeAt_94] using witness_94
  · simpa only [primeAt_95] using witness_95
  · simpa only [primeAt_96] using witness_96
  · simpa only [primeAt_97] using witness_97
  · simpa only [primeAt_98] using witness_98
  · simpa only [primeAt_99] using witness_99
  · simpa only [primeAt_100] using witness_100
  · simpa only [primeAt_101] using witness_101
  · simpa only [primeAt_102] using witness_102
  · simpa only [primeAt_103] using witness_103
  · simpa only [primeAt_104] using witness_104
  · simpa only [primeAt_105] using witness_105
  · simpa only [primeAt_106] using witness_106
  · simpa only [primeAt_107] using witness_107
  · simpa only [primeAt_108] using witness_108
  · simpa only [primeAt_109] using witness_109
  · simpa only [primeAt_110] using witness_110
  · simpa only [primeAt_111] using witness_111
  · simpa only [primeAt_112] using witness_112
  · simpa only [primeAt_113] using witness_113
  · simpa only [primeAt_114] using witness_114
  · simpa only [primeAt_115] using witness_115
  · simpa only [primeAt_116] using witness_116
  · simpa only [primeAt_117] using witness_117
  · simpa only [primeAt_118] using witness_118
  · simpa only [primeAt_119] using witness_119
  · simpa only [primeAt_120] using witness_120
  · simpa only [primeAt_121] using witness_121
  · simpa only [primeAt_122] using witness_122
  · simpa only [primeAt_123] using witness_123
  · simpa only [primeAt_124] using witness_124
  · simpa only [primeAt_125] using witness_125
  · simpa only [primeAt_126] using witness_126
  · simpa only [primeAt_127] using witness_127
  · simpa only [primeAt_128] using witness_128
  · simpa only [primeAt_129] using witness_129
  · simpa only [primeAt_130] using witness_130
  · simpa only [primeAt_131] using witness_131
  · simpa only [primeAt_132] using witness_132
  · simpa only [primeAt_133] using witness_133
  · simpa only [primeAt_134] using witness_134
  · simpa only [primeAt_135] using witness_135
  · simpa only [primeAt_136] using witness_136
  · simpa only [primeAt_137] using witness_137
  · simpa only [primeAt_138] using witness_138
  · simpa only [primeAt_139] using witness_139
  · simpa only [primeAt_140] using witness_140
  · simpa only [primeAt_141] using witness_141
  · simpa only [primeAt_142] using witness_142
  · simpa only [primeAt_143] using witness_143
  · simpa only [primeAt_144] using witness_144
  · simpa only [primeAt_145] using witness_145
  · simpa only [primeAt_146] using witness_146
  · simpa only [primeAt_147] using witness_147
  · simpa only [primeAt_148] using witness_148
  · simpa only [primeAt_149] using witness_149
  · simpa only [primeAt_150] using witness_150
  · simpa only [primeAt_151] using witness_151
  · simpa only [primeAt_152] using witness_152
  · simpa only [primeAt_153] using witness_153
  · simpa only [primeAt_154] using witness_154
  · simpa only [primeAt_155] using witness_155
  · simpa only [primeAt_156] using witness_156
  · simpa only [primeAt_157] using witness_157
  · simpa only [primeAt_158] using witness_158
  · simpa only [primeAt_159] using witness_159
  · simpa only [primeAt_160] using witness_160
  · simpa only [primeAt_161] using witness_161
  · simpa only [primeAt_162] using witness_162
  · simpa only [primeAt_163] using witness_163
  · simpa only [primeAt_164] using witness_164
  · simpa only [primeAt_165] using witness_165
  · simpa only [primeAt_166] using witness_166
  · simpa only [primeAt_167] using witness_167
  · simpa only [primeAt_168] using witness_168
  · simpa only [primeAt_169] using witness_169
  · simpa only [primeAt_170] using witness_170
  · simpa only [primeAt_171] using witness_171
  · simpa only [primeAt_172] using witness_172
  · simpa only [primeAt_173] using witness_173
  · simpa only [primeAt_174] using witness_174
  · simpa only [primeAt_175] using witness_175
  · simpa only [primeAt_176] using witness_176
  · simpa only [primeAt_177] using witness_177
  · simpa only [primeAt_178] using witness_178
  · simpa only [primeAt_179] using witness_179
  · simpa only [primeAt_180] using witness_180
  · simpa only [primeAt_181] using witness_181
  · simpa only [primeAt_182] using witness_182
  · simpa only [primeAt_183] using witness_183
  · simpa only [primeAt_184] using witness_184
  · simpa only [primeAt_185] using witness_185
  · simpa only [primeAt_186] using witness_186
  · simpa only [primeAt_187] using witness_187
  · simpa only [primeAt_188] using witness_188
  · simpa only [primeAt_189] using witness_189
  · simpa only [primeAt_190] using witness_190
  · simpa only [primeAt_191] using witness_191
  · simpa only [primeAt_192] using witness_192
  · simpa only [primeAt_193] using witness_193
  · simpa only [primeAt_194] using witness_194
  · simpa only [primeAt_195] using witness_195
  · simpa only [primeAt_196] using witness_196
  · simpa only [primeAt_197] using witness_197
  · simpa only [primeAt_198] using witness_198
  · simpa only [primeAt_199] using witness_199
  · simpa only [primeAt_200] using witness_200
