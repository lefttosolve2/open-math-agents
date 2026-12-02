import OMAStatements.S_arxiv_2011_09227
import Mathlib

namespace OMA.S_arxiv_2011_09227

private theorem main_proof : ∀ k n : ℕ, 4 ≤ n → 1 ≤ k → 2 * k ≤ n → ∀ x : Fin n → ℤ,
    (∀ a b : Fin n, b.val = a.val + 1 →
      refl k (alpha a b) (fun j => (x j : ℝ)) = fun j => (x (Equiv.swap a b j) : ℝ)) ∧
    refl k (beta k) (fun j => (x j : ℝ)) =
      fun j => if j.val < k then
        (x j : ℝ) + ((∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ))
          - 2 * (1 / (k : ℝ)) * ∑ i, (x i : ℝ))
      else (x j : ℝ) := by
  intro k n hn hk hkn x
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  constructor
  · intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    have hsum_alpha : ∑ i : Fin n, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have hip_aa : ip k (alpha a b) (alpha a b) = 2 := by
      simp only [ip, hsum_alpha, mul_zero, add_zero]
      have hsq : ∀ i : Fin n, alpha a b i * alpha a b i =
          (if i = b then (1 : ℝ) else 0) + (if i = a then (1 : ℝ) else 0) := by
        intro i
        simp only [alpha]
        by_cases h1 : i = b
        · subst h1; simp [hne.symm]
        · by_cases h2 : i = a
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsq]
      simp [Finset.sum_add_distrib]
      norm_num
    have hip_xa : ip k (fun j => (x j : ℝ)) (alpha a b) = (x b : ℝ) - (x a : ℝ) := by
      simp only [ip, hsum_alpha, mul_zero, add_zero]
      simp only [alpha, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext j
    simp only [refl, hip_aa, hip_xa, alpha]
    by_cases h1 : j = b
    · subst h1
      simp only [↓reduceIte, hne.symm, Equiv.swap_apply_right]
      ring
    · by_cases h2 : j = a
      · subst h2
        simp only [h1, ↓reduceIte, Equiv.swap_apply_left]
        ring
      · simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h2 h1]
        ring
  · have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
      have hbij : Finset.univ.filter (fun i : Fin n => i.val < k) =
          (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val, by omega⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hbij, Finset.card_image_of_injective _ (fun i1 i2 h => Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    have hsum_beta : ∑ i : Fin n, beta k i = (k : ℝ) := by
      simp only [beta, Finset.sum_boole, hcard_lt]
    have hip_bb : ip k (beta (n := n) k) (beta (n := n) k) = 2 := by
      have hsq : ∀ i : Fin n, beta (n := n) k i * beta (n := n) k i = beta (n := n) k i := by
        intro i; simp only [beta]; split_ifs <;> ring
      simp only [ip, hsq, hsum_beta]
      field_simp [hk_ne]
      ring
    have hsplit : ∑ i : Fin n, (x i : ℝ) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)
        (fun i => (x i : ℝ))).symm
      rw [h1]
      congr 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hdot_xb : ∑ i : Fin n, (x i : ℝ) * beta k i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ) := by
      simp only [beta, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hip_xb : ip k (fun j => (x j : ℝ)) (beta k) =
        2 * (1 / (k : ℝ)) * (∑ i : Fin n, (x i : ℝ)) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
      simp only [ip, hdot_xb, hsum_beta]
      have hlt_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ) =
          (∑ i : Fin n, (x i : ℝ)) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
        linarith
      rw [hlt_eq]
      field_simp [hk_ne]
      ring
    ext j
    simp only [refl, hip_bb, hip_xb, beta]
    split_ifs <;> ring

end OMA.S_arxiv_2011_09227

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := OMA.S_arxiv_2011_09227.main_proof
