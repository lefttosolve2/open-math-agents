import OMAStatements.S_mo_103457
import Mathlib

namespace Aux103457

open OMA.S_mo_103457

lemma coe_zero : ((0 : SchwartzMap ℝ ℝ) : ℝ → ℝ) = fun _ => (0 : ℝ) := by
  funext t
  simp

lemma fhat_zero (m : ℕ) : fhat m (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
  funext ξ
  simp [fhat, radial]

lemma hessian_zero (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    hessian m (fun _ => (0 : ℝ)) ξ i j = 0 := by
  unfold hessian
  rw [fhat_zero, iteratedFDeriv_fun_zero]
  simp

lemma cm_zero : CompletelyMonotone (fun _ => (0 : ℝ)) := by
  intro k t _
  have key : ∀ n : ℕ, iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ, ih]; funext x; simp
  rw [key]
  simp

end Aux103457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103457.main) := by
  intro h
  have h0 := h 0 (fun t => by simp)
  rw [Aux103457.coe_zero] at h0
  have hW := h0.2 Aux103457.cm_zero 1 one_pos (EuclideanSpace.single 0 1) (by simp)
  have hd := hW.diag_pos (i := 0)
  simp [Aux103457.hessian_zero] at hd
