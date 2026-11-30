import OMAStatements.S_arxiv_2403_03754
import Mathlib

-- Direct computation (0-based, w j = X^j (1 - X)). The partial product
-- P_k = ψ(σ₁) ⋯ ψ(σ_k) has first row (w 0, …, w (k-1), X^k, 0, …), row i = e_{i-1} for
-- 1 ≤ i ≤ k and row i = e_i beyond; right multiplication by ψ(σ_{k+1}) only changes columns
-- k and k+1. With D = P_{n-1}, right multiplication by D has two terms per entry, and by
-- induction (D^k)_{ij} = w j + X^n [j + k = n + i] for i < k and [j + k = i] for i ≥ k.
-- At k = n this is w j + X^n [i = j]; on the diagonal 1 - (1 - X) ∑_{m ≠ i} X^m = w i + X^n.

namespace OMA.Proof_arxiv_2403_03754

open Polynomial OMA.S_arxiv_2403_03754

noncomputable def w (j : ℕ) : ℤ[X] := X ^ j * (1 - X)

noncomputable def sF (k i j : ℕ) : ℤ[X] :=
  if i + 1 = k ∧ j + 1 = k then 1 - X
  else if i + 1 = k ∧ j = k then X
  else if i = k ∧ j + 1 = k then 1
  else if i = k ∧ j = k then 0
  else if i = j then 1 else 0

theorem sigma_apply (n k : ℕ) (i j : Fin n) : sigma n k i j = sF k i j := rfl

noncomputable def PF (k i j : ℕ) : ℤ[X] :=
  if i = 0 then (if j < k then w j else if j = k then X ^ k else 0)
  else if i ≤ k then (if j + 1 = i then 1 else 0)
  else (if j = i then 1 else 0)

noncomputable def Pk (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  ((List.range k).map (fun k => sigma n (k + 1))).prod

theorem mul_sigma (n k : ℕ) (hk : k + 1 < n) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (F : ℕ → ℕ → ℤ[X]) (hM : ∀ i j : Fin n, M i j = F i j) (i j : Fin n) :
    (M * sigma n (k + 1)) i j =
      if (j : ℕ) = k then (1 - X) * F i k + F i (k + 1)
      else if (j : ℕ) = k + 1 then X * F i k else F i j := by
  rw [Matrix.mul_apply]
  simp only [hM, sigma_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m => F i m * sF (k + 1) m j) n]
  by_cases h1 : (j : ℕ) = k
  · have hc : ∀ m, sF (k + 1) m j = (if m = k then 1 - X else 0) + (if m = k + 1 then 1 else 0) := by
      intro m; unfold sF; split_ifs <;> first | (exfalso; omega) | simp
    simp only [hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_range, if_pos h1]
    rw [if_pos (by omega), if_pos hk]
    ring
  · by_cases h2 : (j : ℕ) = k + 1
    · have hc : ∀ m, sF (k + 1) m j = if m = k then X else 0 := by
        intro m; unfold sF; split_ifs <;> first | (exfalso; omega) | simp
      simp only [hc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, if_neg h1,
        if_pos h2]
      rw [if_pos (by omega)]
      ring
    · have hc : ∀ m, sF (k + 1) m j = if m = j then 1 else 0 := by
        intro m; unfold sF; split_ifs <;> first | (exfalso; omega) | simp
      simp only [hc, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_range,
        if_neg h1, if_neg h2]
      rw [if_pos j.isLt]

theorem PF_succ (k i j : ℕ) :
    (if j = k then (1 - X) * PF k i k + PF k i (k + 1)
      else if j = k + 1 then X * PF k i k else PF k i j) = PF (k + 1) i j := by
  unfold PF w
  split_ifs <;> first | (exfalso; omega) | (subst_vars; ring) | ring | omega

theorem step1 (n : ℕ) : ∀ k, k + 1 ≤ n → ∀ i j : Fin n, Pk n k i j = PF k i j := by
  intro k
  induction k with
  | zero =>
    intro _ i j
    simp only [Pk, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply, PF]
    by_cases h : i = j
    · subst h
      by_cases h0 : (i : ℕ) = 0 <;> simp [h0]
    · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [if_neg h]
      by_cases h0 : (i : ℕ) = 0
      · simp only [h0, if_true]
        split_ifs <;> first | (exfalso; omega) | rfl
      · simp only [h0, if_false]
        split_ifs <;> first | (exfalso; omega) | rfl
  | succ k ih =>
    intro hk i j
    have e : Pk n (k + 1) = Pk n k * sigma n (k + 1) := by
      simp [Pk, List.range_succ, List.map_append, List.prod_append]
    rw [e, mul_sigma n k (by omega) _ (PF k) (ih (by omega)) i j]
    exact PF_succ k i j

theorem mul_D (m : ℕ) (hm : 1 ≤ m) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X])
    (F : ℕ → ℕ → ℤ[X]) (hM : ∀ i j : Fin (m + 1), M i j = F i j) (i j : Fin (m + 1)) :
    (M * Pk (m + 1) m) i j =
      F i 0 * PF m 0 j + (if (j : ℕ) + 1 < m + 1 then F i ((j : ℕ) + 1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [hM, step1 (m + 1) m (le_refl _)]
  rw [Fin.sum_univ_eq_sum_range (fun a => F i a * PF m a j) (m + 1)]
  have hc : ∀ a ∈ Finset.range (m + 1), F i a * PF m a j =
      (if a = 0 then F i a * PF m 0 j else 0) + (if a = (j : ℕ) + 1 then F i a else 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    unfold PF
    split_ifs <;> first | (exfalso; omega) | (subst_vars; simp) | simp
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.zero_lt_succ, if_true]

noncomputable def DF (n k i j : ℕ) : ℤ[X] :=
  if i < k then w j + (if j + k = n + i then X ^ n else 0) else (if j + k = i then 1 else 0)

theorem DF_succ (m k i j : ℕ) (hk : k + 1 ≤ m + 1) (hi : i < m + 1) (hj : j < m + 1) :
    DF (m + 1) k i 0 * PF m 0 j + (if j + 1 < m + 1 then DF (m + 1) k i (j + 1) else 0) =
      DF (m + 1) (k + 1) i j := by
  unfold DF PF w
  split_ifs <;> first | (exfalso; omega) | (subst_vars; ring) | ring

theorem step2 (m : ℕ) (hm : 1 ≤ m) : ∀ k, k ≤ m + 1 → ∀ i j : Fin (m + 1),
    (Pk (m + 1) m ^ k) i j = DF (m + 1) k i j := by
  intro k
  induction k with
  | zero =>
    intro _ i j
    simp only [pow_zero, Matrix.one_apply, DF]
    by_cases h : i = j
    · subst h; simp
    · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [if_neg h]
      simp only [Nat.not_lt_zero, if_false, add_zero]
      rw [if_neg (fun e => h' e.symm)]
  | succ k ih =>
    intro hk i j
    rw [pow_succ, mul_D m hm _ (DF (m + 1) k) (ih (by omega)) i j]
    exact DF_succ m k i j hk i.isLt j.isLt

theorem main_proof : ∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n,
    fullTwist n i j =
      if i = j then 1 - (1 - X) * ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ)
      else X ^ (j : ℕ) * (1 - X) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro i j
  have e : fullTwist (m + 1) = Pk (m + 1) m ^ (m + 1) := rfl
  rw [e, step2 m (by omega) (m + 1) le_rfl i j]
  unfold DF w
  rw [if_pos i.isLt]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos (by ring)]
    have hs := Finset.add_sum_erase Finset.univ (fun a : Fin (m + 1) => (X : ℤ[X]) ^ (a : ℕ))
      (Finset.mem_univ i)
    rw [Fin.sum_univ_eq_sum_range (fun a => (X : ℤ[X]) ^ a) (m + 1)] at hs
    have hg := mul_neg_geom_sum (X : ℤ[X]) (m + 1)
    linear_combination (1 - X) * hs + hg
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [if_neg h, if_neg (by omega), add_zero]

end OMA.Proof_arxiv_2403_03754

open OMA.Proof_arxiv_2403_03754 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := main_proof
