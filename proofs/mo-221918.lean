import OMAStatements.S_mo_221918
import Mathlib.Tactic

open OMA.S_mo_221918 Matrix
namespace D7Moment221918

lemma all_dimensions (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (C : ℝ) (hc : Valid k C) :
    ((n : ℝ)-1)^(2*k) ≤ 2^n*C := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let A : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹
  have hAt : A.transpose = A := by ext i j; rfl
  have hAA : A*A = A := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _l : Fin n, (n : ℝ)⁻¹*(n : ℝ)⁻¹) = (n : ℝ)⁻¹
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN] <;> ring
  have hAp : A^k = A := (show IsIdempotentElem A from hAA).pow_eq (by omega)
  have htr : A.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, A, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN
  let z : Fin n → Bool := fun _ => false
  let o : Fin n → Bool := fun _ => true
  have hzo : z ≠ o := by
    intro he
    have hh := congrFun he (⟨0, by omega⟩ : Fin n)
    simp [z,o] at hh
  have hqz : quad A z = n := by
    simp [quad, sign, A, z, nsmul_eq_mul] <;> field_simp [hN] <;> ring
  have hqo : quad A o = n := by
    simp [quad, sign, A, o, nsmul_eq_mul] <;> field_simp [hN] <;> ring
  let F : (Fin n → Bool) → ℝ := fun s => |quad A s - A.trace|^(2*k)
  have hsum : F z + F o ≤ ∑ s, F s := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({z,o} : Finset (Fin n → Bool)))
      (fun s _ _ => (pow_nonneg (abs_nonneg (quad A s - A.trace)) (2*k)))
    simpa only [Finset.sum_pair hzo] using hh
  have hnm : 0 ≤ (n : ℝ)-1 := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlow : 2*((n : ℝ)-1)^(2*k) ≤ ∑ s, F s := by
    calc
      _ = F z + F o := by simp only [F, hqz, hqo, htr, abs_of_nonneg hnm]; ring
      _ ≤ _ := hsum
  have hv := hc n A
  rw [hAt, hAA, hAp, htr, one_pow] at hv
  have hlow' := hlow
  simp only [F, htr] at hlow'
  linarith

lemma root : ∀ (k : ℕ) (C : ℝ), 1 ≤ k → Valid k C →
    (((2*k : ℕ) : ℝ)-1)^(2*k) ≤ 2^(2*k)*C := by
  intro k C hk hc
  exact all_dimensions k (2*k) hk (by omega) C hc

end D7Moment221918

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := D7Moment221918.root
