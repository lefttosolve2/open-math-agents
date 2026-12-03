import OMAStatements.S_arxiv_1909_03531

namespace OMA.X_arxiv_1909_03531

open OMA.S_arxiv_1909_03531
open Polynomial

private theorem det_derivative_at_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) :
    (derivative M.det).eval 0 =
      ∑ j, ((M.map (fun p => p.eval 0)).updateCol j
        (fun i => (derivative (M i j)).eval 0)).det := by
  let E := evalRingHom (0 : R)
  change E (derivative M.det) =
    ∑ j, ((M.map E).updateCol j (fun i => E (derivative (M i j)))).det
  rw [Matrix.det_apply, derivative_sum, map_sum]
  simp_rw [Units.smul_def, map_zsmul, derivative_prod_finset, map_sum, map_mul, map_prod,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Units.smul_def]
  congr 1
  rw [← Finset.prod_erase_mul _ _ hj]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp [(Finset.mem_erase.mp hk).1]
  · simp

private theorem derivative_power_translate {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (derivative ((C x + X) ^ k)).eval 0 = (k : R) * x ^ (k - 1) := by
  rw [derivative_pow]
  simp

private theorem hook_terms {R : Type*} [CommRing R] {n : ℕ} (x θ : Fin n → R)
    (a j : Fin n) :
    ((hookMatrix x θ a.val).updateCol j (fun i =>
      if j.val = 0 then 0 else (exponent a.val j.val : R) *
        x i ^ (exponent a.val j.val - 1))).det =
      if j.val = a.val + 1 then ((a.val + 1 : ℕ) : R) * (hookMatrix x θ (a.val + 1)).det
      else 0 := by
  by_cases hmain : j.val = a.val + 1
  · rw [if_pos hmain]
    have hj0 : j.val ≠ 0 := by omega
    have he : exponent a.val j.val = a.val + 1 := by
      rw [exponent, if_neg (by omega), hmain]
    have hcol : (fun i => if j.val = 0 then 0 else (exponent a.val j.val : R) *
        x i ^ (exponent a.val j.val - 1)) =
        ((a.val + 1 : ℕ) : R) • (fun i => x i ^ a.val) := by
      funext i
      simp [hj0, he, Pi.smul_apply, smul_eq_mul]
    rw [hcol, Matrix.det_updateCol_smul]
    have hm :
        (hookMatrix x θ a.val).updateCol j (fun i => x i ^ a.val) = hookMatrix x θ (a.val + 1) := by
      ext i k
      by_cases hk : k = j
      · subst k
        simp [hookMatrix, hmain, exponent]
      · have hk' : k.val ≠ a.val + 1 := by
          intro h
          exact hk (Fin.ext (h.trans hmain.symm))
        have hiff : (k.val ≤ a.val) ↔ (k.val ≤ a.val + 1) := by omega
        simp [hk, hookMatrix, exponent, hiff]
    rw [hm]
  · rw [if_neg hmain]
    by_cases hz : j.val = 0 ∨ exponent a.val j.val = 0
    · apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      rcases hz with h | h <;> simp [h]
    · push Not at hz
      obtain ⟨hj0, he0⟩ := hz
      have hj1 : 1 < j.val := by
        by_contra! h
        have h1 : j.val = 1 := by omega
        have ha1 : 1 ≤ a.val := by omega
        exact he0 (by simp [exponent, h1, ha1])
      let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hk0 : k.val ≠ 0 := by dsimp [k]; omega
      have hkj : k ≠ j := by
        intro h
        have := congrArg Fin.val h
        dsimp [k] at this
        omega
      have hex : exponent a.val k.val = exponent a.val j.val - 1 := by
        dsimp [k]
        by_cases h : j.val ≤ a.val
        · rw [exponent, exponent, if_pos (by omega), if_pos h]
        · rw [exponent, exponent, if_neg (by omega), if_neg h]
      have hcol : (fun i => if j.val = 0 then 0 else (exponent a.val j.val : R) *
          x i ^ (exponent a.val j.val - 1)) =
          (exponent a.val j.val : R) • (fun i => hookMatrix x θ a.val i k) := by
        funext i
        simp [hookMatrix, hj0, hk0, hex, Pi.smul_apply, smul_eq_mul]
      rw [hcol, Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero hkj, mul_zero]

theorem solve : type_of% @OMA.S_arxiv_1909_03531.main := by
  classical
  intro n a x θ
  dsimp
  rw [det_derivative_at_zero]
  have heval :
      (hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a.val).map
        (fun p => p.eval 0) = hookMatrix x θ a.val := by
    ext i j
    by_cases h : j.val = 0 <;> simp [hookMatrix, h]
  have hdiff (j : Fin n) :
      (fun i => (derivative (hookMatrix (fun k => C (x k) + X)
        (fun k => C (θ k)) a.val i j)).eval 0) =
      (fun i => if j.val = 0 then 0 else (exponent a.val j.val : _) *
        x i ^ (exponent a.val j.val - 1)) := by
    funext i
    by_cases h : j.val = 0 <;> simp [hookMatrix, h, derivative_power_translate]
  simp only [heval, hdiff, hook_terms]
  split_ifs with h
  · let j : Fin n := ⟨a.val+1, h⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      have : k.val ≠ a.val + 1 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : j.val ≠ a.val + 1 := fun hj => h (hj ▸ j.isLt)
    simp [this]

end OMA.X_arxiv_1909_03531

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main :=
  OMA.X_arxiv_1909_03531.solve
