import OMAStatements.S_mo_221918
import Mathlib

open OMA.S_mo_221918 Matrix

/-!
For n = 2k, test the moment inequality on the orthogonal projection onto
the constant vectors. Both trace terms are one. Each of the two constant
sign patterns gives centered quadratic form n-1.
-/
theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  classical
  intro k C hk valid
  let n := 2*k
  have hn : 0 < n := by dsimp [n]; omega
  have nz : (n:ℝ) ≠ 0 := by positivity
  let A : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n:ℝ)⁻¹
  have sym : A.transpose = A := rfl
  have tr : A.trace = 1 := by
    change (∑ _ : Fin n, (n:ℝ)⁻¹) = 1
    simp [nz]
  have idem : A*A=A := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : Fin n, (n:ℝ)⁻¹*(n:ℝ)⁻¹) = (n:ℝ)⁻¹
    simp [nz]
  have pk : ∀ m : ℕ, A^(m+1)=A := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,ih,idem]
  have Ak : A^k=A := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm]
    exact pk m
  let w (s : Fin n → Bool) := |quad A s - A.trace|^(2*k)
  have val (b : Bool) : w (fun _ => b) = ((n:ℝ)-1)^(2*k) := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    cases b <;> simp [w,quad,sign,A,tr,nz,abs_of_nonneg (sub_nonneg.mpr h1)]
  let u : Fin n → Bool := fun _ => false
  let v : Fin n → Bool := fun _ => true
  have ne : u ≠ v := fun e => Bool.false_ne_true (congrFun e ⟨0,hn⟩)
  have lower : w u + w v ≤ ∑ s, w s := by
    rw [← Finset.sum_pair ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by dsimp [w]; positivity)
  have upper := valid n A
  change (∑ s, w s) ≤ 2^n*C*((A*A.transpose).trace^k+((A*A.transpose)^k).trace) at upper
  rw [sym,idem,Ak,tr,one_pow] at upper
  rw [val false,val true] at lower
  have bound := lower.trans upper
  change ((n:ℝ)-1)^(2*k) ≤ 2^n*C
  linarith
