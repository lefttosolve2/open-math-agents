import OMAStatements.S_arxiv_2609_30242
import Mathlib

namespace OMA.X_arxiv_2609_30242
open OMA.S_arxiv_2609_30242

variable {R : Type*} [CommRing R] (z q : ℕ → R)

lemma qE_zero_of_lt : ∀ (m : ℕ) (i : ℤ), (m : ℤ) < i → quantumE z q m i = 0
  | 0, i, h => by
    simp only [quantumE]
    rw [if_neg (by push_cast at h; omega)]
  | 1, i, h => by
    simp only [quantumE]
    rw [if_neg (by push_cast at h; omega), if_neg (by push_cast at h; omega)]
  | k + 2, i, h => by
    simp only [quantumE]
    rw [if_pos (by exact_mod_cast h)]

lemma qE_top (k : ℕ) : quantumE z q (k + 2) ((k + 2 : ℕ) : ℤ) =
    z (k + 1) * quantumE z q (k + 1) ((k + 1 : ℕ) : ℤ) + q k * quantumE z q k (k : ℤ) := by
  rw [quantumE, if_neg (by push_cast; omega), qE_zero_of_lt z q (k + 1) _ (by push_cast; omega),
    zero_add]
  congr 3 <;> push_cast <;> ring

def U : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => z (k + 1) * U (k + 1) + q k * U k

lemma casoratian : ∀ k : ℕ,
    quantumE z q (k + 1) ((k + 1 : ℕ) : ℤ) * U z q k - quantumE z q k (k : ℤ) * U z q (k + 1) =
      (-1) ^ (k + 1) * ∏ j ∈ Finset.range k, q j
  | 0 => by simp [quantumE, U]
  | k + 1 => by
    have ih := casoratian k
    rw [qE_top, show U z q (k + 1 + 1) = z (k + 1) * U z q (k + 1) + q k * U z q k from rfl,
      Finset.prod_range_succ]
    have e : (-1 : R) ^ (k + 1 + 1) * ((∏ j ∈ Finset.range k, q j) * q k) =
        - q k * ((-1) ^ (k + 1) * ∏ j ∈ Finset.range k, q j) := by ring
    rw [e, ← ih]
    push_cast
    ring

end OMA.X_arxiv_2609_30242

open OMA.S_arxiv_2609_30242 OMA.X_arxiv_2609_30242 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set mk := Ideal.Quotient.mk (relations (m + 1)) with hmk
  have hcas := casoratian (coord (n := m + 1) Variable.z) (coord (n := m + 1) Variable.q) m
  have hEn : mk (E (m + 1) (m + 1) ((m + 1 : ℕ) : ℤ)) = 0 := by
    rw [hmk, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.subset_span
    left; left
    exact Set.mem_insert _ _
  have hq : ∀ j ∈ Finset.range m, IsUnit (mk (coord (n := m + 1) Variable.q j)) := by
    intro j hj
    have hj' : j < m + 1 := by rw [Finset.mem_range] at hj; omega
    have hc : coord (n := m + 1) Variable.q j = MvPolynomial.X (Variable.q ⟨j, hj'⟩) := by
      simp [coord, hj']
    rw [hc]
    refine IsUnit.of_mul_eq_one (mk (MvPolynomial.X (Variable.qInv ⟨j, hj'⟩))) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one mk, ← map_sub, hmk, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.subset_span
    right
    exact ⟨⟨j, hj'⟩, rfl⟩
  have hprod : IsUnit (mk ((-1) ^ (m + 1) * ∏ j ∈ Finset.range m,
      coord (n := m + 1) Variable.q j)) := by
    rw [map_mul, map_prod]
    exact IsUnit.mul ((IsUnit.pow _ isUnit_one.neg).map mk) (IsUnit.prod_iff.mpr hq)
  rw [← hcas, map_sub, map_mul, map_mul] at hprod
  have hEn' : mk (quantumE (coord Variable.z) (coord Variable.q) (m + 1) ((m + 1 : ℕ) : ℤ)) = 0 :=
    hEn
  rw [hEn', zero_mul, zero_sub] at hprod
  have h2 := hprod.neg
  rw [neg_neg] at h2
  have := isUnit_of_mul_isUnit_left h2
  have e : m + 1 - 1 = m := by omega
  rw [e]
  exact this
