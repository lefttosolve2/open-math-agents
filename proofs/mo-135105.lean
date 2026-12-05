import OMAStatements.S_mo_135105
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro h
  have sub : ∀ i j : Fin ((0 : ℂ[X]).natDegree + 1), i = j := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [natDegree_zero] at hi hj
    exact Fin.ext (by omega)
  have inj : Function.Injective (fun _ : Fin ((0 : ℂ[X]).natDegree + 1) => (0 : ℂ)) :=
    fun i j _ => sub i j
  obtain ⟨δ, hδ, H⟩ := h 1 1 0 1 isCoprime_one_left one_ne_zero isCoprime_one_right one_ne_zero
    (by simp) (fun _ => 0) inj (by simp) 1 one_pos
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ‖c‖ = δ / 2 := ⟨((δ / 2 : ℝ) : ℂ), by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (by linarith)⟩
  obtain ⟨P₁, Q₁, _, hP, hQ, _, _, hi⟩ :=
    H (fun _ => c) (by
      rw [Fintype.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin ((0 : ℂ[X]).natDegree + 1))
        (fun j hj => absurd (sub j _) hj)]
      exact lt_of_eq_of_lt (by simp [hc]) (half_lt_self hδ))
  rw [natDegree_one] at hP hQ
  have h0 := (hi ⟨0, Nat.succ_pos _⟩).2
  rw [derivative_of_natDegree_zero hP, derivative_of_natDegree_zero hQ] at h0
  have hc0 : c = 0 := by simpa using h0.symm
  rw [hc0, norm_zero] at hc
  linarith
