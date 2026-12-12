import OMAStatements.S_mse_3518696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3518696.main := by
  intro likes _ hodd heven
  let M : Matrix (Fin 100) (Fin 100) (ZMod 2) := Matrix.of fun i j => if likes i j then 1 else 0
  have hMM : M * M.transpose = 1 := by
    ext i k
    have hsum : (M * M.transpose) i k = ((Finset.univ.filter (fun j => likes i j ∧ likes k j)).card : ZMod 2) := by
      rw [Finset.natCast_card_filter]
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h1 : likes i j <;> by_cases h2 : likes k j <;> simp [h1, h2]
    rw [hsum, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      have hf : (Finset.univ.filter (fun j => likes i j ∧ likes i j)) = Finset.univ.filter (fun j => likes i j) := by
        ext j
        simp
      rw [hf]
      exact ZMod.natCast_eq_one_iff_odd.mpr (hodd i)
    · rw [if_neg hik]
      exact ZMod.natCast_eq_zero_iff_even.mpr (heven i k hik)
  have hdet : M.transpose.det ≠ 0 := by
    have h := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  by_contra hno
  push_neg at hno
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨c, hc⟩ := hno σ
  have hp : ∏ i, M.transpose (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) (by simp [M, Matrix.transpose_apply, hc])
  rw [hp, smul_zero]
