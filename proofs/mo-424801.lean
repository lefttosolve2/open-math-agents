import OMAStatements.S_mo_424801
import Mathlib
open OMA.S_mo_424801
private noncomputable def c : ℕ → ℂ → ℂ
| 0, _ => 1
| k+1, z => c k z * (z-k) / (k+1)
private lemma shift (k : ℕ) (z : ℂ) : c (k+1) (z+1) = c (k+1) z + c k z := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    simp only [c, Nat.cast_succ] at ih ⊢
    rw [ih]
    have h1 : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : k+1 ≠ 0)
    have h2 : (k : ℂ)+1+1 ≠ 0 := by exact_mod_cast (by omega : k+1+1 ≠ 0)
    field_simp [h1,h2]
    <;> ring
private lemma diff (k : ℕ) : Differentiable ℂ (c k) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih => exact (ih.mul (differentiable_id.sub (differentiable_const _))).div_const _
private noncomputable def f {n} (N : Mat n) (z : ℂ) : ℕ → Mat n
| 0 => 1
| k+1 => f N z k + c (k+1) z • N^(k+1)
private lemma recF {n} (N : Mat n) (z : ℂ) (k : ℕ) : f N (z+1) k + c k z • N^(k+1) = (1+N)*f N z k := by
  induction k with
  | zero => simp [f,c]
  | succ k ih =>
    rw [show f N z (k+1) = f N z k + c (k+1) z • N^(k+1) from rfl, mul_add, ← ih]
    simp only [f, shift, add_smul, Matrix.mul_smul, add_mul, one_mul, ← pow_succ']
    abel
private lemma factorF {n} (N : Mat n) (z : ℂ) (k : ℕ) : ∃ B : Mat n, Commute N B ∧ f N z k = 1 + N*B := by
  induction k with
  | zero => exact ⟨0, Commute.zero_right _, by simp [f]⟩
  | succ k ih =>
    obtain ⟨B,h,e⟩ := ih
    refine ⟨B + c (k+1) z • N^k, h.add_right (((Commute.refl N).pow_right k).smul_right _), ?_⟩
    simp [f,e,mul_add, ← pow_succ',add_assoc]
private lemma diffF {n} (N : Mat n) (k : ℕ) (i j : Fin n) :
    Differentiable ℂ (fun z => f N z k i j) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih =>
    simp only [f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ih.add ((diff _).mul (differentiable_const _))
theorem OMA.solution : type_of% @OMA.S_mo_424801.main := by
  rintro n T ⟨k, hk⟩
  refine ⟨⟨fun z => f (T - 1) z k, diffF _ k, fun z _ => ?_⟩, fun h => ?_, by rintro rfl; exact ⟨1, fun _ _ => ⟨isUnit_one, by simp⟩⟩⟩
  · obtain ⟨B, h, hB⟩ := factorF (T - 1) z k
    refine ⟨by simp only [hB]; exact IsNilpotent.isUnit_one_add ⟨k, by rw [h.mul_pow, hk, zero_mul]⟩, ?_⟩
    have := recF (T - 1) z k
    rwa [pow_succ, hk, zero_mul, smul_zero, add_zero, add_sub_cancel] at this
  obtain ⟨A, h⟩ := h
  obtain ⟨⟨u, hu⟩, e⟩ := h .I (by simp)
  have := congrArg (· * ((u⁻¹ : (Mat n)ˣ) : Mat n)) e
  simp [← hu, mul_assoc] at this
  exact this.symm
