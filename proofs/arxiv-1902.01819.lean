import OMAStatements.S_arxiv_1902_01819
import Mathlib

open Polynomial OMA.S_arxiv_1902_01819

namespace OMA.X_arxiv_1902_01819

private noncomputable def value (q : ℚ) (n : ℕ) (i : Fin 6) : ℚ := aeval q (Coef n i)

private theorem rec_values (q : ℚ) (n : ℕ) :
    value q (n+1) 0 = q^2 * value q n 4 - q*(q-1)*value q n 1 ∧
    value q (n+1) 1 = -(q-1)^2 * value q n 1 - (q-1)*value q n 0 + q^2*value q n 5 ∧
    value q (n+1) 2 = q * value q n 1 ∧
    value q (n+1) 3 = (q-1)*value q n 1 + value q n 0 ∧
    value q (n+1) 4 = -(q-1)*value q n 2 + q*value q n 3 - (q-1)^2*value q n 4 +
      q*(q-1)*value q n 5 ∧
    value q (n+1) 5 = value q n 2 + (q-1)*value q n 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold value <;> rw [Coef] <;> simp

private theorem first_values (q : ℚ) :
    value q 1 0 = 0 ∧ value q 1 1 = -(q-1) ∧ value q 1 2 = 0 ∧
    value q 1 3 = 1 ∧ value q 1 4 = 0 ∧ value q 1 5 = 0 := by
  have h0 (i : Fin 6) : value q 0 i = if i = 0 then 1 else 0 := by
    fin_cases i <;> norm_num [value,Coef,Matrix.cons_val_succ]
  simpa [h0] using rec_values q 0

private theorem sym_values (q : ℚ) (hq : q ≠ 0) (k : ℕ) :
    value q (k+2) 0 = q^(2*k) * q^4 * value q⁻¹ (k+2) 0 ∧
    value q (k+2) 1 = -(q^(2*k) * q^3) * value q⁻¹ (k+2) 1 ∧
    value q (k+2) 2 = -(q^(2*k) * q^3) * value q⁻¹ (k+2) 2 ∧
    value q (k+2) 3 = q^(2*k) * q^2 * value q⁻¹ (k+2) 3 ∧
    value q (k+2) 4 = q^(2*k) * q^2 * value q⁻¹ (k+2) 4 ∧
    value q (k+2) 5 = -(q^(2*k) * q) * value q⁻¹ (k+2) 5 := by
  induction k with
  | zero =>
    obtain ⟨a0,a1,a2,a3,a4,a5⟩ := rec_values q 1
    obtain ⟨b0,b1,b2,b3,b4,b5⟩ := rec_values q⁻¹ 1
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := first_values q
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := first_values q⁻¹
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5,c0,c1,c2,c3,c4,c5,
        d0,d1,d2,d3,d4,d5,Nat.mul_zero,pow_zero,one_mul] <;> field_simp [hq] <;> ring
  | succ k ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ih
    obtain ⟨a0,a1,a2,a3,a4,a5⟩ := rec_values q (k+2)
    obtain ⟨b0,b1,b2,b3,b4,b5⟩ := rec_values q⁻¹ (k+2)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [a0,b0]
      simp only [h1,h4,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring
    · rw [a1,b1]
      simp only [h0,h1,h5,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring
    · rw [a2,b2]
      simp only [h1,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring
    · rw [a3,b3]
      simp only [h0,h1,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring
    · rw [a4,b4]
      simp only [h2,h3,h4,h5,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring
    · rw [a5,b5]
      simp only [h2,h4,Nat.mul_succ,pow_add]
      field_simp [hq] <;> ring

end OMA.X_arxiv_1902_01819

open OMA.X_arxiv_1902_01819 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  by_cases h1 : n = 1
  · subst n
    obtain ⟨c0,c1,c2,c3,c4,_⟩ := first_values q
    obtain ⟨d0,d1,d2,d3,d4,_⟩ := first_values q⁻¹
    change value q 1 0 = q^2 * value q⁻¹ 1 0 ∧ value q 1 1 = -(q^1) * value q⁻¹ 1 1 ∧
      value q 1 2 = -(q^1) * value q⁻¹ 1 2 ∧ value q 1 3 = q^0 * value q⁻¹ 1 3 ∧
      value q 1 4 = q^0 * value q⁻¹ 1 4
    rw [c0,c1,c2,c3,c4,d0,d1,d2,d3,d4]
    refine ⟨by ring,?_,by ring,by ring,by ring⟩
    field_simp [hq] <;> ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [add_comm 2 k]
    rw [show 2*(k+2)-1 = 2*k+3 by omega, show 2*(k+2)-2 = 2*k+2 by omega,
      show 2*(k+2) = 2*k+4 by omega]
    simp only [pow_add]
    obtain ⟨h0,h1,h2,h3,h4,_⟩ := sym_values q hq k
    exact ⟨h0,h1,h2,h3,h4⟩
