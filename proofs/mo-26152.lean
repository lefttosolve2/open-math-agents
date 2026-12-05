import OMAStatements.S_mo_26152
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_26152

namespace MO26152

/-! ### Part 1 helpers -/

theorem wedge_sum {m : ℕ} (a b u v : Fin m → ℝ) :
    ∑ i, ∑ j, wedge a b i j * wedge u v i j
      = 2 * (dot a u * dot b v - dot a v * dot b u) := by
  unfold wedge dot
  have h1 : ∀ p q : Fin m → ℝ, (∑ i, p i) * (∑ j, q j) = ∑ i, ∑ j, p i * q j :=
    fun p q => Finset.sum_mul_sum _ _ _ _
  have h2 : ∀ p q : Fin m → ℝ, (∑ i, p i) * (∑ j, q j) = ∑ i, ∑ j, p j * q i := by
    intro p q
    rw [h1, Finset.sum_comm]
  have e : ∀ i j : Fin m, (a i * b j - a j * b i) * (u i * v j - u j * v i)
      = (a i * u i) * (b j * v j) + (a j * u j) * (b i * v i)
        - (a i * v i) * (b j * u j) - (a j * v j) * (b i * u i) := by
    intro i j
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← h1 (fun i => a i * u i) (fun j => b j * v j),
    ← h2 (fun i => a i * u i) (fun j => b j * v j),
    ← h1 (fun i => a i * v i) (fun j => b j * u j),
    ← h2 (fun i => a i * v i) (fun j => b j * u j)]
  ring

theorem loss_lin {m : ℕ} (a b y : Fin m → ℝ) (s t : ℝ) :
    loss (fun i => a i * s + b i * t) y
      = dot a a * s^2 + 2 * dot a b * s * t + dot b b * t^2
        - 2 * dot a y * s - 2 * dot b y * t + dot y y := by
  unfold loss dot
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem psd {m : ℕ} (a b : Fin m → ℝ) (p q : ℝ) :
    0 ≤ dot a a * p^2 + 2 * dot a b * p * q + dot b b * q^2 := by
  have h : dot a a * p^2 + 2 * dot a b * p * q + dot b b * q^2
      = ∑ i, (a i * p + b i * q)^2 := by
    unfold dot
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem quad_min (Paa Pab Pbb Pay Pby Pyy s t : ℝ)
    (hD : 0 < 2 * (Paa * Pbb - Pab * Pab))
    (hpsd : ∀ p q : ℝ, 0 ≤ Paa * p^2 + 2 * Pab * p * q + Pbb * q^2) :
    Paa * ((2 * (Pay * Pbb - Pab * Pby)) / (2 * (Paa * Pbb - Pab * Pab)))^2
      + 2 * Pab * ((2 * (Pay * Pbb - Pab * Pby)) / (2 * (Paa * Pbb - Pab * Pab)))
          * ((2 * (Paa * Pby - Pay * Pab)) / (2 * (Paa * Pbb - Pab * Pab)))
      + Pbb * ((2 * (Paa * Pby - Pay * Pab)) / (2 * (Paa * Pbb - Pab * Pab)))^2
      - 2 * Pay * ((2 * (Pay * Pbb - Pab * Pby)) / (2 * (Paa * Pbb - Pab * Pab)))
      - 2 * Pby * ((2 * (Paa * Pby - Pay * Pab)) / (2 * (Paa * Pbb - Pab * Pab))) + Pyy
    ≤ Paa * s^2 + 2 * Pab * s * t + Pbb * t^2 - 2 * Pay * s - 2 * Pby * t + Pyy := by
  have hD' : Paa * Pbb - Pab * Pab ≠ 0 := by
    intro h
    rw [h] at hD
    simp at hD
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = (2 * (Pay * Pbb - Pab * Pby)) / (2 * (Paa * Pbb - Pab * Pab)) :=
    ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = (2 * (Paa * Pby - Pay * Pab)) / (2 * (Paa * Pbb - Pab * Pab)) :=
    ⟨_, rfl⟩
  rw [← hx1, ← hx2]
  have hx1' : x1 * (2 * (Paa * Pbb - Pab * Pab)) = 2 * (Pay * Pbb - Pab * Pby) := by
    rw [hx1]
    exact div_mul_cancel₀ _ (ne_of_gt hD)
  have hx2' : x2 * (2 * (Paa * Pbb - Pab * Pab)) = 2 * (Paa * Pby - Pay * Pab) := by
    rw [hx2]
    exact div_mul_cancel₀ _ (ne_of_gt hD)
  have h1 : Paa * x1 + Pab * x2 = Pay := by
    apply mul_right_cancel₀ (ne_of_gt hD)
    linear_combination Paa * hx1' + Pab * hx2'
  have h2 : Pab * x1 + Pbb * x2 = Pby := by
    apply mul_right_cancel₀ (ne_of_gt hD)
    linear_combination Pab * hx1' + Pbb * hx2'
  have h3 := hpsd (s - x1) (t - x2)
  have e : (Paa * s^2 + 2 * Pab * s * t + Pbb * t^2 - 2 * Pay * s - 2 * Pby * t + Pyy)
      - (Paa * x1^2 + 2 * Pab * x1 * x2 + Pbb * x2^2 - 2 * Pay * x1 - 2 * Pby * x2 + Pyy)
      = Paa * (s - x1)^2 + 2 * Pab * (s - x1) * (t - x2) + Pbb * (t - x2)^2 := by
    linear_combination (2 * (s - x1)) * h1 + (2 * (t - x2)) * h2
  linarith

theorem part1 (m : ℕ) (a b y : Fin m → ℝ) (hm : 0 < mass a b) (s t : ℝ) :
    loss (fun i => a i * average a b y b + b i * average a b a y) y
      ≤ loss (fun i => a i * s + b i * t) y := by
  have hmass : mass a b = 2 * (dot a a * dot b b - dot a b * dot b a) := by
    rw [← wedge_sum]
    unfold mass
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  have hba : dot b a = dot a b := by
    unfold dot
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hav : ∀ u v : Fin m → ℝ,
      average a b u v = (2 * (dot a u * dot b v - dot a v * dot b u))
        / (2 * (dot a a * dot b b - dot a b * dot a b)) := by
    intro u v
    unfold average
    rw [hmass, hba, ← wedge_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hw : wedge a b i j = 0
    · simp [hw]
    · field_simp
  rw [hmass, hba] at hm
  rw [loss_lin, loss_lin, hav, hav, hba]
  exact quad_min (dot a a) (dot a b) (dot b b) (dot a y) (dot b y) (dot y y) s t hm (psd a b)

/-! ### Part 2 helpers: Cauchy-Binet over all row selections -/

theorem det_tmul {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    (Aᵀ * B).det = ∑ f : Fin d → Fin m, (A.submatrix f id).det * ∏ i, B (f i) i := by
  have hA : ∀ f : Fin d → Fin m, (A.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (f i) (σ i) := by
    intro f
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [hA, Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply,
    Finset.prod_univ_sum, Finset.mul_sum, Finset.sum_mul, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem cb {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    ∑ f : Fin d → Fin m, (A.submatrix f id).det * (B.submatrix f id).det
      = (d.factorial : ℝ) * (Aᵀ * B).det := by
  have hB : ∀ f : Fin d → Fin m, (B.submatrix f id).det =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, B (f (τ i)) i := by
    intro f
    rw [Matrix.det_apply']
    rfl
  have key : ∀ τ : Equiv.Perm (Fin d),
      ∑ f : Fin d → Fin m,
        (A.submatrix f id).det * (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, B (f (τ i)) i)
        = (Aᵀ * B).det := by
    intro τ
    rw [det_tmul]
    refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl _)) _ _ fun f => ?_
    have hp : (A.submatrix (f ∘ τ) id).det
        = ((Equiv.Perm.sign τ : ℤ) : ℝ) * (A.submatrix f id).det :=
      Matrix.det_permute τ (A.submatrix f id)
    have he : (Equiv.arrowCongr τ.symm (Equiv.refl (Fin m))) f = f ∘ τ := by
      ext i
      simp [Equiv.arrowCongr]
    rw [he, hp]
    simp only [Function.comp_apply]
    ring
  simp only [hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun τ _ => key τ)]
  simp [Finset.card_univ, Fintype.card_perm]

theorem inv_cramer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (j : Fin d) :
    M.det ^ 2 * (M⁻¹ *ᵥ b) j = M.det * (M.updateCol j b).det := by
  by_cases h : M.det = 0
  · simp [h]
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul]
    field_simp

theorem part2 (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (hdet : (Aᵀ * A).det ≠ 0) (j : Fin d) :
    ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
        (∑ f : Fin d → Fin m, (A.submatrix f id).det^2 *
            ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) /
          (∑ f : Fin d → Fin m, (A.submatrix f id).det^2) := by
  have hnum : ∀ f : Fin d → Fin m,
      (A.submatrix f id).det^2 * ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j
        = (A.submatrix f id).det * ((A.updateCol j y).submatrix f id).det := by
    intro f
    have hu : (A.submatrix f id).updateCol j (y ∘ f) = (A.updateCol j y).submatrix f id := by
      ext i k
      simp [Matrix.updateCol_apply]
    rw [inv_cramer, hu]
  have hden : ∀ f : Fin d → Fin m,
      (A.submatrix f id).det^2 = (A.submatrix f id).det * (A.submatrix f id).det :=
    fun f => sq _
  rw [Finset.sum_congr rfl (fun f _ => hnum f), Finset.sum_congr rfl (fun f _ => hden f),
    cb, cb, Matrix.mul_updateCol]
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have hL : ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j
      = (Aᵀ * A).det⁻¹ * ((Aᵀ * A).updateCol j (Aᵀ *ᵥ y)).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul]
  rw [hL]
  field_simp

/-! ### Part 3 helpers -/

theorem pred_add {m d : ℕ} (A : Fin m → Fin d → ℝ) (x h : Fin d → ℝ) (i : Fin m) :
    prediction A (x + h) i = prediction A x i + prediction A h i := by
  simp [prediction, dot, mul_add, Finset.sum_add_distrib]

theorem cross {m d : ℕ} (A : Fin m → Fin d → ℝ) (r : Fin m → ℝ) (h : Fin d → ℝ)
    (hr : ∀ j, (∑ i, r i * A i j) = 0) : ∑ i, r i * prediction A h i = 0 := by
  simp only [prediction, dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h0 : ∀ j, ∑ i, r i * (A i j * h j) = 0 := by
    intro j
    have e : ∑ i, r i * (A i j * h j) = (∑ i, r i * A i j) * h j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hr j, zero_mul]
  simp [h0]

theorem part3 (m d : ℕ) (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ)
    (hn : ∀ j, (∑ i, (prediction A x i - y i) * A i j) = 0) (h : Fin d → ℝ) :
    loss (prediction A (x + h)) y
      = loss (prediction A x) y + dot (prediction A h) (prediction A h) := by
  have hc : ∑ i, (prediction A x i - y i) * prediction A h i = 0 :=
    cross A (fun i => prediction A x i - y i) h hn
  unfold loss dot
  have e : ∀ i, (prediction A (x + h) i - y i)^2
      = (prediction A x i - y i)^2 + prediction A h i * prediction A h i
        + 2 * ((prediction A x i - y i) * prediction A h i) := by
    intro i
    rw [pred_add]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
  ring

end MO26152

theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a b y hm x₁ x₂ s t
    exact MO26152.part1 m a b y hm s t
  · intro m d A y hdet j
    exact MO26152.part2 m d A y hdet j
  · intro m d A x y hn h
    have h3 := MO26152.part3 m d A x y hn h
    refine ⟨h3, ?_⟩
    intro k E hk hk2 hE
    rw [le_div_iff₀ hk]
    linarith
