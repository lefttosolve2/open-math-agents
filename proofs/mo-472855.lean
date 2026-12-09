import OMAStatements.S_mo_472855

open OMA.S_mo_472855
open scoped BigOperators

private def A (i j : Fin 12) : ℤ :=
  if i.val = 0 ∨ j.val = 0 then 1
  else if (j.val + 11 - i.val) % 11 ∈ [1, 3, 4, 5, 9] then 1 else -1

private theorem A_sign (i j : Fin 12) : sign (A i j) := by
  unfold A
  split <;> try exact Or.inl rfl
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem A_orth : ∀ i j : Fin 12,
    (∑ a, A i a * A j a) = if i = j then (12 : ℤ) else 0 := by
  decide

private theorem sign_mul' {x y : ℤ} (hx : sign x) (hy : sign y) :
    sign (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem sign_sq' {x : ℤ} (hx : sign x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> decide

private def e : Fin (12 ^ 2) ≃ Fin 12 × Fin 12 := finProdFinEquiv.symm

private def H (i j : Fin (12 ^ 2)) : ℤ :=
  A (e i).1 (e j).1 * A (e i).2 (e j).2

private def u (i : Fin (12 ^ 2)) : ℤ := A (e i).1 (e i).2

private theorem H_had : Hadamard H := by
  refine ⟨fun i j => sign_mul' (A_sign _ _) (A_sign _ _), ?_⟩
  intro i j
  calc
    (∑ a, H i a * H j a) =
        ∑ p : Fin 12 × Fin 12,
          (A (e i).1 p.1 * A (e j).1 p.1) *
            (A (e i).2 p.2 * A (e j).2 p.2) := by
      apply Fintype.sum_equiv e
      intro a
      unfold H
      ring
    _ = (∑ a, A (e i).1 a * A (e j).1 a) *
          (∑ b, A (e i).2 b * A (e j).2 b) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = if i = j then (↑(12 ^ 2 : ℕ) : ℤ) else 0 := by
      rw [A_orth, A_orth]
      by_cases h₁ : (e i).1 = (e j).1 <;>
        by_cases h₂ : (e i).2 = (e j).2
      · have h : i = j := e.injective (Prod.ext h₁ h₂)
        simp [h, h₁, h₂]
      · have h : i ≠ j := fun h => h₂ (congrArg (fun k => (e k).2) h)
        simp [h, h₁, h₂]
      · have h : i ≠ j := fun h => h₁ (congrArg (fun k => (e k).1) h)
        simp [h, h₁, h₂]
      · have h : i ≠ j := fun h => h₁ (congrArg (fun k => (e k).1) h)
        simp [h, h₁, h₂]

private theorem H_eigen (i : Fin (12 ^ 2)) :
    (∑ j, H i j * u j) = (12 : ℤ) * u i := by
  calc
    (∑ j, H i j * u j) =
        ∑ p : Fin 12 × Fin 12,
          A (e i).1 p.1 * (A (e i).2 p.2 * A p.1 p.2) := by
      apply Fintype.sum_equiv e
      intro j
      unfold H u
      ring
    _ = ∑ a : Fin 12, A (e i).1 a *
          (if (e i).2 = a then (12 : ℤ) else 0) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, A_orth]
    _ = (12 : ℤ) * u i := by
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single (e i).2]
      · simp [u, mul_comm]
      · intro b hb hne
        simp [Ne.symm hne]
      · simp

theorem OMA.solution : type_of% @OMA.S_mo_472855.main := by
  refine ⟨12, by decide, ?_, H, H, u, u, H_had, H_had, ?_, ?_, ?_, ?_⟩
  · intro t h
    have hd : 3 ∣ 2 ^ t := h ▸ (by decide : 3 ∣ 12 ^ 2)
    exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  · intro i
    exact ⟨A_sign _ _, A_sign _ _⟩
  · exact H_eigen
  · intro i j
    change H i j = (A (e i).1 (e i).2 * A (e i).1 (e i).2) * H i j
    rw [sign_sq' (A_sign (e i).1 (e i).2), one_mul]
  · exact H_eigen
