import OMAStatements.S_mo_339195
import Mathlib

namespace Mo339195

open Matrix

theorem core {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * (M * A - A * M) (σ i) i = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = M * A - A * M := ⟨_, rfl⟩
  rw [← hN]
  have step1 : ∀ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i) = (M.adjugate * N) i i := by
    intro i
    have h1 : (M.updateCol i (fun k => N k i)).det = (M.adjugate * N) i i := by
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
      rfl
    rw [← h1, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateCol_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  have step2 : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
      = ∑ i, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have step3 : (M.adjugate * N).trace = 0 := by
    rw [hN, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (M.adjugate * A) M, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, sub_self]
  rw [step2, Finset.sum_congr rfl (fun i _ => step1 i)]
  exact step3

theorem main' (n : ℕ) (X A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ y > 0, ∀ i j,
      HasDerivAt (fun t => X t i j) (-(A y * X y - X y * A y) i j) y)
    (y₁ : ℝ) (hy₁ : 0 < y₁) (y₂ : ℝ) (hy₂ : 0 < y₂) :
    (X y₁).charpoly = (X y₂).charpoly := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z = Matrix.scalar (Fin n) z := ⟨_, rfl⟩
  rw [← hZ]
  have hZc : ∀ B : Matrix (Fin n) (Fin n) ℂ, Z * B = B * Z := by
    intro B
    have e : Z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hZ, Matrix.smul_one_eq_diagonal]
      rfl
    rw [e, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hderiv : ∀ y > 0, HasDerivAt (fun t => (Z - X t).det) 0 y := by
    intro y hy
    have hent : ∀ i j, HasDerivAt (fun t => (Z - X t) i j)
        (((Z - X y) * A y - A y * (Z - X y)) i j) y := by
      intro i j
      have h := (hX y hy i j).const_sub (Z i j)
      have e : (Z - X y) * A y - A y * (Z - X y) = A y * X y - X y * A y := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hZc (A y)]
        abel
      rw [e]
      have e2 : -(-(A y * X y - X y * A y) i j) = (A y * X y - X y * A y) i j := neg_neg _
      rw [e2] at h
      exact h
    have hprod : ∀ σ : Equiv.Perm (Fin n),
        HasDerivAt (fun t => ∏ j, (Z - X t) (σ j) j)
          (∑ i, (∏ j ∈ Finset.univ.erase i, (Z - X y) (σ j) j) •
            (((Z - X y) * A y - A y * (Z - X y)) (σ i) i)) y := by
      intro σ
      exact HasDerivAt.fun_finsetProd (fun j _ => hent (σ j) j)
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun σ _ => (hprod σ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ)))
    have hval := core (Z - X y) (A y)
    simp only [smul_eq_mul] at hsum
    rw [hval] at hsum
    have hfun : (fun t => (Z - X t).det) = fun t => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, (Z - X t) (σ j) j := by
      funext t
      exact Matrix.det_apply' _
    rw [hfun]
    exact hsum
  have hconst : ∀ a b : ℝ, 0 < a → ∀ x ∈ Set.Icc a b, (Z - X x).det = (Z - X a).det := by
    intro a b ha
    apply constant_of_has_deriv_right_zero (f := fun t => (Z - X t).det)
    · intro x hx
      exact (hderiv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (lt_of_lt_of_le ha hx.1)).hasDerivWithinAt
  have h1 := hconst (min y₁ y₂) (max y₁ y₂) (lt_min hy₁ hy₂) y₁
    ⟨min_le_left _ _, le_max_left _ _⟩
  have h2 := hconst (min y₁ y₂) (max y₁ y₂) (lt_min hy₁ hy₂) y₂
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [h1, h2]

end Mo339195

theorem OMA.solution : type_of% @OMA.S_mo_339195.main := fun n X A hX y₁ hy₁ y₂ hy₂ => Mo339195.main' n X A hX y₁ hy₁ y₂ hy₂
