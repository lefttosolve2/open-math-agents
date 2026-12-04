import OMAStatements.S_arxiv_2011_13987
import Mathlib

open Matrix BigOperators

lemma det_sq_neg_scalar {n : ℕ} (hn : Odd n) (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A * A = (-c) • (1 : Matrix (Fin n) (Fin n) ℝ)) : False := by
  have hd0 := congrArg Matrix.det hA
  have hr : (-(c • (1 : Matrix (Fin n) (Fin n) ℝ))).det = (-c) ^ n := by
    simp [Matrix.det_neg, Matrix.det_smul]
    exact Eq.symm (neg_pow c n)
  have hd : (Matrix.det A) ^ 2 = (-c) ^ n := by
    rw [pow_two, ← Matrix.det_mul]
    simp_all
  rcases hn with ⟨k, rfl⟩
  have hp : 0 ≤ (Matrix.det A) ^ 2 := sq_nonneg _
  have hneg : (-c : ℝ) ^ (2 * k + 1) < 0 := by
    rw [neg_pow]
    have hs : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add]
    rw [hs]
    have hc' : 0 < c ^ (2 * k + 1) := pow_pos hc _
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd₂ J hJ
  by_contra hne
  have hodd : Odd d₁ := Nat.not_even_iff_odd.mp hne
  let μ : Fin d₂ → ℝ := fun _ => 1
  have hμ : μ ≠ 0 := by
    intro h
    let i : Fin d₂ := ⟨0, by omega⟩
    have hi := congrFun h i
    simp [μ] at hi
  have hsum : (∑ i, μ i ^ 2) = (d₂ : ℝ) := by simp [μ]
  have hmat := hJ μ hμ
  rw [hsum] at hmat
  exact det_sq_neg_scalar hodd (d₂ : ℝ) (by exact_mod_cast hd₂) (J μ) hmat
